/-
Lifts of a compact piece of a surface, which may repeat itself, off the surface.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Lifts off immersed pieces of surfaces

A map of an open set of the plane into an oriented three-manifold, which is immersive on a compact
set and repeats itself there only by translations of the plane, has a field along the image of the
compact set which is transverse on the positive side. The flow of the field lifts the piece off
the surface by local diffeomorphisms, which repeat themselves as the map does.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_transverse_field`
* `Manifold3.SeifertIsotopy.Thin.exists_lift`
-/

open Set Function Filter Topology Module Manifold
open scoped Manifold ContDiff Bundle

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M]

/-- The coordinates of space. -/
def spaceBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- The differential of a map of the plane, as a linear map into space. -/
def planeDeriv (ψ : ℝ × ℝ → M) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ z

/-- The signed volume of the image of the frame of the plane and a third vector. -/
def sideForm (o : Manifold.Orientation (𝓡 3) M) (ψ : ℝ × ℝ → M) (z : ℝ × ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  o.sign ((spaceBasis.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
    ).orientation) (ψ z) *
    spaceBasis.det ![planeDeriv ψ z (1, 0), planeDeriv ψ z (0, 1), v]

variable {o : Manifold.Orientation (𝓡 3) M} {ψ : ℝ × ℝ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The signed volume is linear in the third vector. -/
theorem sideForm_add_smul (z : ℝ × ℝ) (v w : EuclideanSpace ℝ (Fin 3)) (c d : ℝ) :
    sideForm o ψ z (c • v + d • w) = c * sideForm o ψ z v + d * sideForm o ψ z w := by
  simp only [sideForm]
  generalize planeDeriv ψ z (1, 0) = a
  generalize planeDeriv ψ z (0, 1) = b
  have e : ∀ u, (![a, b, u] : Fin 3 → EuclideanSpace ℝ (Fin 3)) = update ![a, b, 0] 2 u := by
    intro u; funext i; fin_cases i <;> simp [update]
  rw [e (c • v + d • w), e v, e w, spaceBasis.det.map_update_add, spaceBasis.det.map_update_smul,
    spaceBasis.det.map_update_smul, smul_eq_mul, smul_eq_mul]
  ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- At an immersed point some vector has positive signed volume. -/
theorem exists_sideForm_pos {z : ℝ × ℝ} (h : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ z)) :
    ∃ v, 0 < sideForm o ψ z v := by
  have hne : ∃ v, sideForm o ψ z v ≠ 0 := by
    set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := planeDeriv ψ z
    have hli : LinearIndependent ℝ ![L (1, 0), L (0, 1)] := by
      refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      rw [← map_smul, ← map_smul, ← map_add, ← L.map_zero] at hst
      have := h hst
      simp at this
      exact Prod.mk_eq_zero.1 this
    obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span ℝ (range ![L (1, 0), L (0, 1)]) := by
      by_contra hcon
      push Not at hcon
      have h1 := finrank_span_eq_card hli
      rw [Submodule.eq_top_iff'.2 hcon, finrank_top, finrank_euclideanSpace_fin] at h1
      simp at h1
    refine ⟨v, mul_ne_zero ?_ ?_⟩
    · rw [Manifold.Orientation.sign]
      split_ifs <;> norm_num
    · have h3 : LinearIndependent ℝ ![L (1, 0), L (0, 1), v] := by
        rw [show ![L (1, 0), L (0, 1), v] = Fin.snoc ![L (1, 0), L (0, 1)] v from by
          funext i; fin_cases i <;> rfl]
        exact linearIndependent_finSnoc.2 ⟨hli, hv⟩
      exact (spaceBasis.is_basis_iff_det.1 ⟨h3, h3.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero
  obtain ⟨v, hv⟩ := hne
  rcases hv.lt_or_gt with hlt | hgt
  · refine ⟨(-1 : ℝ) • v + (0 : ℝ) • v, ?_⟩
    rw [sideForm_add_smul]
    linarith
  · exact ⟨v, hgt⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A vector with positive signed volume keeps it near the point in a fixed chart. -/
theorem eventually_sideForm_pos {z₀ : ℝ × ℝ} (hψ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ z₀)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < sideForm o ψ z₀ v) :
    ∀ᶠ z in 𝓝 z₀, 0 < sideForm o ψ z (tangentCoordChange (𝓡 3) (ψ z₀) (ψ z) (ψ z) v) := by
  set ori := (spaceBasis.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
    ).orientation
  set D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := inTangentCoordinates 𝓘(ℝ, ℝ × ℝ)
    (𝓡 3) id ψ (fun z => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ z) z₀
  have hD : ContinuousAt D z₀ := (hψ.mfderiv_const (m := 0) (by simp)).continuousAt
  have hsrc := hψ.continuousAt.eventually
    ((chartAt (EuclideanSpace ℝ (Fin 3)) (ψ z₀)).open_source.mem_nhds
      (mem_chart_source _ (ψ z₀)))
  have hDeq : ∀ᶠ z in 𝓝 z₀, ∀ w : ℝ × ℝ, D z w = tangentCoordChange (𝓡 3) (ψ z) (ψ z₀) (ψ z)
      (planeDeriv ψ z w) := hsrc.mono fun z hz w => by
    have hz₀ : z ∈ (chartAt (ℝ × ℝ) z₀).source := by
      rw [chartAt_self_eq]
      exact mem_univ _
    rw [show D z = _ from inTangentCoordinates_eq id ψ _ hz₀ hz]
    simp
    rfl
  set φ : ℝ × ℝ → ℝ := fun z =>
    o.sign ori (ψ z₀) * spaceBasis.det ![D z (1, 0), D z (0, 1), v]
  have hφc : ContinuousAt φ z₀ := by
    refine continuousAt_const.mul ((continuous_basis_det spaceBasis).continuousAt.comp ?_)
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · exact hD.clm_apply continuousAt_const
    · exact hD.clm_apply continuousAt_const
    · exact continuousAt_const
  have hφ0 : φ z₀ = sideForm o ψ z₀ v := by
    have h := hDeq.self_of_nhds
    simp only [φ, sideForm, h]
    rw [tangentCoordChange_self (v := planeDeriv ψ z₀ (1, 0)) (mem_extChartAt_source _),
      tangentCoordChange_self (v := planeDeriv ψ z₀ (0, 1)) (mem_extChartAt_source _)]
  filter_upwards [hDeq, hφc.eventually (lt_mem_nhds (hφ0 ▸ hv)), hsrc,
    hψ.continuousAt.eventually (o.eventually_sign_mul_det_pos ori (ψ z₀))] with z hDz hφz hzs hsgn
  set T := tangentCoordChange (𝓡 3) (ψ z) (ψ z₀) (ψ z)
  set S := tangentCoordChange (𝓡 3) (ψ z₀) (ψ z) (ψ z)
  have hTS : T (S v) = v := (tangentCoordChangeEquiv (I := 𝓡 3) hzs).right_inv v
  have hdet : spaceBasis.det ![D z (1, 0), D z (0, 1), v] = T.det *
      spaceBasis.det ![planeDeriv ψ z (1, 0), planeDeriv ψ z (0, 1), S v] := by
    rw [ContinuousLinearMap.det, ← Basis.det_comp]
    congr 1
    funext i
    fin_cases i
    · exact hDz _
    · exact hDz _
    · exact hTS.symm
  simp only [φ, hdet] at hφz
  simp only [sideForm]
  set s := o.sign ori (ψ z)
  set s₀ := o.sign ori (ψ z₀)
  set d := T.det
  set F := spaceBasis.det ![planeDeriv ψ z (1, 0), planeDeriv ψ z (0, 1), S v]
  have h2 := mul_pos hsgn hφz
  have h3 : 0 < (s * F) * (s₀ * s₀ * (d * d)) := by linarith
  exact pos_of_mul_pos_left h3 (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] in
/-- Maps which agree near a point up to a translation have the same differential there. -/
theorem planeDeriv_eq_of_eventuallyEq {z w : ℝ × ℝ}
    (hw : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ w)
    (h : (fun y => ψ (y + (w - z))) =ᶠ[𝓝 z] ψ) : planeDeriv ψ z = planeDeriv ψ w := by
  have hw' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ ((fun y : ℝ × ℝ => y + (w - z)) z) := by
    simp only [add_sub_cancel]
    exact hw.mdifferentiableAt (by simp)
  have ht : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ × ℝ => y + (w - z)) z
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ((hasFDerivAt_id z).add_const (w - z)).hasMFDerivAt
  have := ((hw'.hasMFDerivAt.comp z ht).congr_of_eventuallyEq h.symm).mfderiv
  refine this.trans (ContinuousLinearMap.ext fun u => ?_)
  show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ (z + (w - z)) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) u =
    planeDeriv ψ w u
  rw [add_sub_cancel]
  rfl

/-- The constant field of a chart is smooth on the chart. -/
theorem contMDiffOn_chartField (x₀ : M) (v : EuclideanSpace ℝ (Fin 3)) :
    ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, tangentCoordChange (𝓡 3) x₀ x x v⟩ : TangentBundle (𝓡 3) M))
      (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source := by
  refine ((trivializationAt (EuclideanSpace ℝ (Fin 3))
    (TangentSpace (𝓡 3)) x₀).contMDiffOn_section_baseSet_iff).2 ?_
  refine (contMDiffOn_const (c := v)).congr fun x hx => ?_
  have hs : x ∈ (extChartAt (𝓡 3) x₀).source := by rw [extChartAt_source]; exact hx
  exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source x⟩, hs⟩).trans
    (tangentCoordChange_self hs)

variable [T2Space M] [CompactSpace M]

/-- **A field transverse to an embedded piece of a surface, on its positive side.** -/
theorem exists_transverse_field {U K : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hcongr : ∀ z ∈ K, ∀ w ∈ K, ψ z = ψ w → (fun y => ψ (y + (w - z))) =ᶠ[𝓝 z] ψ)
    (himm : ∀ z ∈ K, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ z)) :
    ∃ X : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ z ∈ K, 0 < sideForm o ψ z (X (ψ z)) := by
  have hψc : ContinuousOn ψ K := hψ.continuousOn.mono hKU
  let t : (x : M) → Set (TangentSpace (𝓡 3) x) := fun x =>
    {v | ∀ z ∈ K, ψ z = x → 0 < sideForm o ψ z v}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw c d hc hd hcd z hz hzx
    refine lt_of_lt_of_eq ?_ (sideForm_add_smul (o := o) (ψ := ψ) z v w c d).symm
    rcases hc.eq_or_lt with rfl | hc'
    · rw [zero_mul, zero_add, show d = 1 by linarith, one_mul]
      exact hw z hz hzx
    · exact add_pos_of_pos_of_nonneg (mul_pos hc' (hv z hz hzx))
        (mul_nonneg hd (hw z hz hzx).le)
  have hloc : ∀ x₀ : M, ∃ N ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) M)) N ∧
      ∀ y ∈ N, s y ∈ t y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ ψ '' K
    · obtain ⟨z₀, hz₀, rfl⟩ := hx₀
      obtain ⟨v, hv⟩ := exists_sideForm_pos (o := o) (himm z₀ hz₀)
      set Z : Set (ℝ × ℝ) := interior
        {z | 0 < sideForm o ψ z (tangentCoordChange (𝓡 3) (ψ z₀) (ψ z) (ψ z) v)}
      have hZ : ∀ z ∈ Z, 0 < sideForm o ψ z (tangentCoordChange (𝓡 3) (ψ z₀) (ψ z) (ψ z) v) :=
        fun z hz => (interior_subset hz : z ∈ {z' | 0 < sideForm o ψ z'
          (tangentCoordChange (𝓡 3) (ψ z₀) (ψ z') (ψ z') v)})
      have hZo : IsOpen Z := isOpen_interior
      have hzZ : ∀ w ∈ K, ψ w = ψ z₀ → w ∈ Z := fun w hw hwz => by
        have hd := planeDeriv_eq_of_eventuallyEq (hψ.contMDiffAt (hU.mem_nhds (hKU hw)))
          (hcongr z₀ hz₀ w hw hwz.symm)
        have hv' : 0 < sideForm o ψ w v := by
          simp only [sideForm, hwz, ← hd]
          exact hv
        refine mem_interior_iff_mem_nhds.2
          (Filter.mem_of_superset (eventually_sideForm_pos
            (hψ.contMDiffAt (hU.mem_nhds (hKU hw))) hv') fun z hz => ?_)
        simp only [mem_ofPred_eq, hwz] at hz ⊢
        exact hz
      have hrest : IsCompact (ψ '' (K \ Z)) :=
        (hK.diff hZo).image_of_continuousOn (hψc.mono sdiff_subset)
      have hne : ψ z₀ ∉ ψ '' (K \ Z) := by
        rintro ⟨z, hz, he⟩
        exact hz.2 (hzZ z hz.1 he)
      refine ⟨(chartAt (EuclideanSpace ℝ (Fin 3)) (ψ z₀)).source ∩ (ψ '' (K \ Z))ᶜ,
        inter_mem ((chartAt _ _).open_source.mem_nhds (mem_chart_source _ _))
          (hrest.isClosed.isOpen_compl.mem_nhds hne),
        fun x => tangentCoordChange (𝓡 3) (ψ z₀) x x v,
        (contMDiffOn_chartField _ v).mono inter_subset_left, fun y hy z hz hzy => ?_⟩
      subst hzy
      exact hZ z (by_contra fun hc => hy.2 ⟨z, ⟨hz, hc⟩, rfl⟩)
    · refine ⟨(ψ '' K)ᶜ, (hK.image_of_continuousOn hψc).isClosed.isOpen_compl.mem_nhds hx₀,
        fun _ => 0, (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))).contMDiffOn,
        fun y hy z hz hzy => (hy ⟨z, hz, hzy⟩).elim⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (TangentSpace (𝓡 3))
    (n := ⊤) t ht hloc
  exact ⟨fun x => s x, s.contMDiff, fun z hz => hs (ψ z) z hz rfl⟩

/-- **A compact piece of a surface, repeating itself by translations, has a lift.** -/
theorem exists_lift (o : Manifold.Orientation (𝓡 3) M) {U K : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hcongr : ∀ z ∈ K, ∀ w ∈ K, ψ z = ψ w → (fun y => ψ (y + (w - z))) =ᶠ[𝓝 z] ψ)
    (himm : ∀ z ∈ K, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ z)) :
    ∃ Φ : (ℝ × ℝ) × ℝ → M, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ Φ (U ×ˢ univ) ∧
      (∀ z, Φ (z, 0) = ψ z) ∧ (∀ z w r, ψ z = ψ w → Φ (z, r) = Φ (w, r)) ∧
      ∀ z ∈ K, IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ Φ (z, 0) := by
  obtain ⟨X, hX, hXpos⟩ := exists_transverse_field (o := o) hU hψ hK hKU hcongr himm
  obtain ⟨Θ, hΘ, h0, hint, -, -, -, -⟩ := Manifold.exists_contMDiff_flow hX isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  set Φ : (ℝ × ℝ) × ℝ → M := fun p => Θ p.2 (ψ p.1)
  have hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ Φ (U ×ˢ univ) :=
    hΘ.comp_contMDiffOn <| (contDiff_snd.contMDiff.contMDiffOn).prodMk <|
      hψ.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1
  have hUo : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hΦd : ∀ p ∈ U ×ˢ (univ : Set ℝ), MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) Φ p :=
    fun p hp => (hΦ.contMDiffAt (hUo.mem_nhds hp)).mdifferentiableAt (by simp)
  have hloc : ∀ z ∈ K, IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ Φ (z, 0) := fun z hz => by
    have hzU : ((z, 0) : (ℝ × ℝ) × ℝ) ∈ U ×ˢ (univ : Set ℝ) := ⟨hKU hz, mem_univ _⟩
    set L : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) Φ (z, 0)
    set P : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := planeDeriv ψ z
    have h1 : ∀ w : ℝ × ℝ, L (w, 0) = P w := fun w => by
      have hc := mfderiv_comp z (hΦd _ hzU)
        (show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun w : ℝ × ℝ => (w, (0 : ℝ))) z
          from (differentiableAt_id.prodMk (differentiableAt_const 0)).mdifferentiableAt)
      rw [show Φ ∘ (fun w : ℝ × ℝ => (w, (0 : ℝ))) = ψ from funext fun w => h0 (ψ w)] at hc
      refine Eq.symm ((congrArg (fun A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A w) hc).trans ?_)
      refine congrArg L ?_
      have hi : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun w : ℝ × ℝ => (w, (0 : ℝ))) z
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) :=
        ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)).hasMFDerivAt
      exact congrArg (fun A : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ => A w) hi.mfderiv
    have h2 : L (0, 1) = X (ψ z) := by
      have hc := (hΦd _ hzU).hasMFDerivAt.comp 0
        (show HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun s : ℝ => (z, s)) 0 _
          from ((hasFDerivAt_const z (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasMFDerivAt)
      have he := hasMFDerivAt_unique hc (hint (ψ z) 0)
      have := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) he
      refine this.trans ?_
      show ((1 : ℝ →L[ℝ] ℝ) 1) • (X (Θ 0 (ψ z)) : EuclideanSpace ℝ (Fin 3)) = _
      rw [h0]
      simp
    have hdet : spaceBasis.det ![P (1, 0), P (0, 1), (X (ψ z) : EuclideanSpace ℝ (Fin 3))] ≠ 0 :=
      right_ne_zero_of_mul (hXpos z hz).ne'
    have hsurj : Surjective L := by
      intro u
      have hb := spaceBasis.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hdet)
      have hmem : u ∈ Submodule.span ℝ (range ![P (1, 0), P (0, 1),
          (X (ψ z) : EuclideanSpace ℝ (Fin 3))]) := hb.2 ▸ Submodule.mem_top
      have hr : Submodule.span ℝ (range ![P (1, 0), P (0, 1),
          (X (ψ z) : EuclideanSpace ℝ (Fin 3))]) ≤ LinearMap.range L.toLinearMap := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨((1, 0), 0), h1 _⟩
        · exact ⟨((0, 1), 0), h1 _⟩
        · exact ⟨(0, 1), h2⟩
      exact hr hmem
    have hinjL : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).2 hsurj
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (hUo.mem_nhds hzU) fun q hq => hΦ.contMDiffAt (hUo.mem_nhds hq))
      ⟨hinjL, hsurj⟩
  exact ⟨Φ, hΦ, fun z => h0 _, fun z w r h => congrArg (Θ r) h, hloc⟩

end Manifold3.SeifertIsotopy.Thin
