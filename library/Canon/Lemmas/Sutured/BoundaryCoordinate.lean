/-
The coordinate across the annuli on the boundary of a sutured manifold, and the field along it.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Sutured.Profile
import Canon.Sutured.Spinc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# The coordinate across the annuli

On the boundary of a sutured manifold without tori there is a smooth function `T` that is the
collar coordinate near the annuli and lies beyond `±1` on the rest of `R±`, with a smooth field
`τ` that is the velocity of that coordinate on the annuli and along which `T` has the derivative
`Profile.band T`.

## Main results

* `Sutured.SuturedManifold.injective_mfderiv_collar`: the collars are immersions.
* `Sutured.SuturedManifold.isLocalDiffeomorph_collarToBoundary`: they are local diffeomorphisms
  into the boundary.
* `Sutured.SuturedManifold.exists_boundaryCoordinate`: the function and the field.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable (M) in
/-- The restricted charts on the boundary of a 3-manifold. -/
@[instance_reducible] def boundaryCharts :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
  Manifold.BoundaryChart.boundaryChartedSpace 3 M

attribute [local instance] boundaryCharts

variable (M) in
/-- The boundary of a 3-manifold is a smooth surface. -/
theorem isManifold_boundaryCharts : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) :=
  Manifold.BoundaryChart.isManifold_boundary 3 M

attribute [local instance] isManifold_boundaryCharts

/-- The inclusion of the boundary is smooth. -/
theorem contMDiff_boundary_subtypeVal :
    ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : (𝓡∂ 3).boundary M → M) :=
  Manifold.BoundaryChart.contMDiff_subtypeVal (n := 3) _
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)

namespace SuturedManifold

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- The collars are immersions. -/
theorem injective_mfderiv_collar (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) p) := by
  obtain ⟨z, t⟩ := p
  have hb : (𝓡∂ 3).IsBoundaryPoint (γ.collar i (z, t)) := γ.collar_subset i (mem_range_self _)
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing hb
  obtain ⟨b, hb, -⟩ := γ.positive i z t ν hν
  let DD : Circle × ℝ → (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun q => mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) q
  let a : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ)]
  have hc : ∀ {c : ℝ → Circle × ℝ} {s : ℝ}, MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) c s →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun u => γ.collar i (c u)) s (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3)) ∈ range (DD (c s)) := fun {c} {s} h =>
    ⟨mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) c s (1 : ℝ), (DFunLike.congr_fun
      (mfderiv_comp s (((γ.collar i).contMDiff _).mdifferentiableAt (by simp)) h) (1 : ℝ)).symm⟩
  have hc₁ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      fun s : ℝ => ((z * Circle.exp s, t) : Circle × ℝ) :=
    (contMDiff_const.mul contMDiff_circleExp).prodMk contMDiff_const
  have ha : range a ⊆ LinearMap.range (DD (z, t)).toLinearMap := by
    rintro - ⟨k, rfl⟩
    fin_cases k
    · have h := hc (c := fun s : ℝ => ((z * Circle.exp s, t) : Circle × ℝ)) (s := 0)
        ((hc₁ 0).mdifferentiableAt (by simp))
      rw [show DD (z * Circle.exp 0, t) = DD (z, t) by simp] at h
      exact h
    · exact hc (c := fun s : ℝ => ((z, s) : Circle × ℝ))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hli : LinearIndependent ℝ a := by
    have h := b.linearIndependent.comp ![Fin.cast finrank_euclideanSpace_fin.symm 1,
      Fin.cast finrank_euclideanSpace_fin.symm 2] (by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff])
    have e : a = b ∘ ![Fin.cast finrank_euclideanSpace_fin.symm 1,
        Fin.cast finrank_euclideanSpace_fin.symm 2] := by
      funext k
      fin_cases k
      · exact (hb (Fin.cast finrank_euclideanSpace_fin.symm 1)).symm
      · exact (hb (Fin.cast finrank_euclideanSpace_fin.symm 2)).symm
    rw [e]
    exact h
  have hrank := Submodule.finrank_mono (Submodule.span_le.2 ha)
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hrank
  have hker := LinearMap.finrank_range_add_finrank_ker (DD (z, t)).toLinearMap
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 := by simp
  have hinj : Injective (DD (z, t)).toLinearMap :=
    LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))
  exact hinj

/-- A collar as a map into the boundary. -/
def collarToBoundary (i : Fin γ.numAnnuli) (p : Circle × ℝ) : (𝓡∂ 3).boundary M :=
  ⟨γ.collar i p, γ.collar_subset i (mem_range_self p)⟩

theorem injective_collarToBoundary (i : Fin γ.numAnnuli) : Injective (γ.collarToBoundary i) :=
  fun _ _ h => (γ.collar_isEmbedding i).injective (congrArg Subtype.val h)

theorem contMDiff_collarToBoundary (i : Fin γ.numAnnuli) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (γ.collarToBoundary i) := fun p =>
  (Manifold.contMDiffWithinAt_boundary_iff (m := 2) (cs := boundaryCharts M)
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)).2 ((γ.collar i).contMDiff p)

/-- The differential of a collar into the boundary, followed by the inclusion, is that of the
collar. -/
theorem mfderiv_collarToBoundary (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : (𝓡∂ 3).boundary M → M) (γ.collarToBoundary i p)).comp
        (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (γ.collarToBoundary i) p) =
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) p :=
  (mfderiv_comp p ((contMDiff_boundary_subtypeVal _).mdifferentiableAt (by simp))
    ((γ.contMDiff_collarToBoundary i p).mdifferentiableAt (by simp))).symm

/-- A collar is a local diffeomorphism into the boundary. -/
theorem isLocalDiffeomorph_collarToBoundary (i : Fin γ.numAnnuli) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (γ.collarToBoundary i) := fun p => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (.of_forall fun q => γ.contMDiff_collarToBoundary i q) ?_
  have hinj : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (γ.collarToBoundary i) p) :=
    fun v v' h => γ.injective_mfderiv_collar i p <| by
      rw [← γ.mfderiv_collarToBoundary i p]
      exact congrArg (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : (𝓡∂ 3).boundary M → M)
        (γ.collarToBoundary i p)) h
  have : FiniteDimensional ℝ (TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) p) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × ℝ))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) (γ.collarToBoundary i p)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  show finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 2))
  simp

/-- The part `|t| ≤ 5/2` of the collars in the boundary. -/
def collarCore : Set ((𝓡∂ 3).boundary M) :=
  ⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-(5 / 2) : ℝ) (5 / 2))

theorem isClosed_collarCore : IsClosed γ.collarCore :=
  isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod isCompact_Icc).image
    (γ.contMDiff_collarToBoundary i).continuous).isClosed

theorem eq_of_collarToBoundary_eq {i j : Fin γ.numAnnuli} {p q : Circle × ℝ}
    (h : γ.collarToBoundary i p = γ.collarToBoundary j q) : i = j ∧ p = q := by
  have hij : i = j := by
    by_contra hne
    exact (γ.collar_disjoint hne).ne_of_mem (mem_range_self p) (mem_range_self q)
      (congrArg Subtype.val h)
  subst hij
  exact ⟨rfl, γ.injective_collarToBoundary i h⟩

/-- Off the core, a boundary point without tori is in `R₊` or in `R₋`. -/
theorem mem_rPlus_or_rMinus_of_notMem_collarCore (hT : γ.tori = ∅) {y : (𝓡∂ 3).boundary M}
    (hy : y ∉ γ.collarCore) : (y : M) ∈ γ.rPlus ∪ γ.rMinus := by
  have h := γ.boundary_eq.subset y.2
  rw [hT, union_empty] at h
  refine h.resolve_right fun h' => hy ?_
  obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 h'
  exact mem_iUnion.2 ⟨i, p, ⟨mem_univ _, by linarith [hp.1], by linarith [hp.2]⟩, Subtype.ext hpy⟩

open Classical in
/-- The saturated coordinate across the annuli, `±2` on `R±` away from them. -/
def boundaryCoordinate (y : (𝓡∂ 3).boundary M) : ℝ :=
  if h : ∃ (i : Fin γ.numAnnuli) (p : Circle × ℝ), γ.collarToBoundary i p = y then
    Profile.saturate h.choose_spec.choose.2
  else if (y : M) ∈ γ.rPlus then 2 else -2

theorem boundaryCoordinate_apply (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    γ.boundaryCoordinate (γ.collarToBoundary i p) = Profile.saturate p.2 := by
  have h : ∃ (j : Fin γ.numAnnuli) (q : Circle × ℝ),
      γ.collarToBoundary j q = γ.collarToBoundary i p := ⟨i, p, rfl⟩
  rw [boundaryCoordinate, dif_pos h, (γ.eq_of_collarToBoundary_eq h.choose_spec.choose_spec).2]

theorem boundaryCoordinate_of_notMem_collarCore {y : (𝓡∂ 3).boundary M}
    (hy : y ∉ γ.collarCore) :
    ((y : M) ∈ γ.rPlus → γ.boundaryCoordinate y = 2) ∧
      ((y : M) ∈ γ.rMinus → γ.boundaryCoordinate y = -2) := by
  by_cases h : ∃ (i : Fin γ.numAnnuli) (p : Circle × ℝ), γ.collarToBoundary i p = y
  · obtain ⟨i, p, rfl⟩ := h
    rw [boundaryCoordinate_apply]
    refine ⟨fun hp => Profile.saturate_eq_two ?_, fun hm => Profile.saturate_eq_neg_two ?_⟩
    · have := (γ.mem_rPlus_iff i p).1 hp
      by_contra h'
      exact hy (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, by linarith, by linarith⟩, rfl⟩)
    · have := (γ.mem_rMinus_iff i p).1 hm
      by_contra h'
      exact hy (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, by linarith, by linarith⟩, rfl⟩)
  · rw [boundaryCoordinate, dif_neg h]
    refine ⟨fun hp => if_pos hp, fun hm => if_neg fun hp => ?_⟩
    exact γ.disjoint_rPlus_rMinus.ne_of_mem hp hm rfl

theorem contMDiff_boundaryCoordinate (hT : γ.tori = ∅) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ γ.boundaryCoordinate := by
  intro y
  by_cases h : ∃ (i : Fin γ.numAnnuli) (p : Circle × ℝ), γ.collarToBoundary i p = y
  · obtain ⟨i, p, rfl⟩ := h
    have hd := γ.isLocalDiffeomorph_collarToBoundary i p
    have hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        fun q : Circle × ℝ => Profile.saturate q.2 :=
      Profile.contDiff_saturate.contMDiff.comp contMDiff_snd
    refine (hs.contMDiffAt.comp _ hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source] with w hw
    conv_lhs => rw [← hd.localInverse_right_inv hw, γ.boundaryCoordinate_apply]
    rfl
  have hy : y ∉ γ.collarCore := fun hy => by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hy
    exact h ⟨i, p, hp⟩
  have hcl : ∀ {S : Set M}, IsClosed S → IsClosed ((Subtype.val : (𝓡∂ 3).boundary M → M) ⁻¹' S) :=
    fun hS => hS.preimage continuous_subtype_val
  rcases γ.mem_rPlus_or_rMinus_of_notMem_collarCore hT hy with hp | hm
  · refine (contMDiffAt_const (c := (2 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(γ.isClosed_collarCore.union (hcl γ.isClosed_rMinus)).isOpen_compl.mem_nhds
      (fun h' => h'.elim hy fun h'' => γ.disjoint_rPlus_rMinus.ne_of_mem hp h'' rfl)] with w hw
    simp only [mem_compl_iff, mem_union, not_or] at hw
    exact (γ.boundaryCoordinate_of_notMem_collarCore hw.1).1
      ((γ.mem_rPlus_or_rMinus_of_notMem_collarCore hT hw.1).resolve_right hw.2)
  · refine (contMDiffAt_const (c := (-2 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(γ.isClosed_collarCore.union (hcl γ.isClosed_rPlus)).isOpen_compl.mem_nhds
      (fun h' => h'.elim hy fun h'' => γ.disjoint_rPlus_rMinus.ne_of_mem h'' hm rfl)] with w hw
    simp only [mem_compl_iff, mem_union, not_or] at hw
    exact (γ.boundaryCoordinate_of_notMem_collarCore hw.1).2
      ((γ.mem_rPlus_or_rMinus_of_notMem_collarCore hT hw.1).resolve_left hw.2)

/-- The function and the field across the annuli. -/
theorem exists_boundaryCoordinate (hT : γ.tori = ∅) :
    ∃ (T : (𝓡∂ 3).boundary M → ℝ) (τ : ∀ y : (𝓡∂ 3).boundary M, TangentSpace (𝓡 2) y),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ T ∧
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        (fun y => (⟨y, τ y⟩ : TangentBundle (𝓡 2) ((𝓡∂ 3).boundary M))) ∧
      (∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2) ∧
      (∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus \ γ.annuli → 1 < T y) ∧
      (∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus \ γ.annuli → T y < -1) ∧
      (∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus → 1 ≤ T y) ∧
      (∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus → T y ≤ -1) ∧
      (∀ y, |T y| = 1 → ∃ i z, (y : M) = γ.collar i (z, -1) ∨ (y : M) = γ.collar i (z, 1)) ∧
      (∀ y, (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) T y (τ y) : ℝ) = Profile.band (T y)) ∧
      ∀ i (z : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 → τ (γ.collarToBoundary i (z, t)) =
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (γ.collarToBoundary i) (z, t)
          ((0, 1) : EuclideanSpace ℝ (Fin 1) × ℝ) := by
  classical
  let V : ∀ q : Circle × ℝ, TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) q := fun q =>
    show EuclideanSpace ℝ (Fin 1) × ℝ from (0, Profile.band q.2)
  have hV : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)).tangent ∞
      fun q => (⟨q, V q⟩ : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)) := by
    have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1).tangent ∞
        fun q : Circle × ℝ => (⟨q.1, 0⟩ : TangentBundle (𝓡 1) Circle) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))).comp contMDiff_fst
    have h2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
        fun q : Circle × ℝ => (⟨q.2, Profile.band q.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      ((contMDiff_vectorSpace_iff_contDiff
        (V := fun t : ℝ => (Profile.band t : TangentSpace 𝓘(ℝ, ℝ) t))).2
          Profile.contDiff_band).comp contMDiff_snd
    exact contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)
  let K : Set (Circle × ℝ) := univ ×ˢ Icc (-2 : ℝ) 2
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hV0 : ∀ q ∉ K, V q = 0 := by
    intro q hq
    have hb : Profile.band q.2 = 0 := Profile.band_of_le_abs (by
      by_contra h
      obtain ⟨h0, h1⟩ := abs_lt.1 (not_le.1 h)
      exact hq ⟨mem_univ _, by linarith, by linarith⟩)
    show ((0, Profile.band q.2) : EuclideanSpace ℝ (Fin 1) × ℝ) = 0
    rw [hb]
    rfl
  let τ : ∀ y : (𝓡∂ 3).boundary M, TangentSpace (𝓡 2) y := fun y =>
    ∑ i, Manifold.pushFieldZero (γ.collarToBoundary i) V y
  have hτi : ∀ i q, τ (γ.collarToBoundary i q) =
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (γ.collarToBoundary i) q (V q) := fun i q => by
    show ∑ j, _ = _
    rw [Finset.sum_eq_single i (fun j _ hj => Manifold.pushFieldZero_of_notMem_range V
      (by rintro ⟨q', hq'⟩; exact hj (γ.eq_of_collarToBoundary_eq hq').1)) (by simp),
      Manifold.pushFieldZero_apply (γ.injective_collarToBoundary i)]
  refine ⟨γ.boundaryCoordinate, τ, γ.contMDiff_boundaryCoordinate hT, ?_,
    γ.boundaryCoordinate_apply, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContMDiff.sum_section fun i _ => Manifold.contMDiff_pushFieldZero
      (γ.isLocalDiffeomorph_collarToBoundary i) (γ.injective_collarToBoundary i) hV hK hV0
  · rintro y ⟨hy, hya⟩
    by_cases hc : y ∈ γ.collarCore
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hc
      rw [boundaryCoordinate_apply, Profile.one_lt_saturate_iff]
      refine lt_of_le_of_ne ((γ.mem_rPlus_iff i p).1 hy) fun h => hya ?_
      exact mem_iUnion.2 ⟨i, p, ⟨by linarith, h.ge⟩, rfl⟩
    · linarith [(γ.boundaryCoordinate_of_notMem_collarCore hc).1 hy]
  · rintro y ⟨hy, hya⟩
    by_cases hc : y ∈ γ.collarCore
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hc
      rw [boundaryCoordinate_apply, Profile.saturate_lt_neg_one_iff]
      refine lt_of_le_of_ne ((γ.mem_rMinus_iff i p).1 hy) fun h => hya ?_
      exact mem_iUnion.2 ⟨i, p, ⟨h.ge, by linarith⟩, rfl⟩
    · linarith [(γ.boundaryCoordinate_of_notMem_collarCore hc).2 hy]
  · intro y hy
    by_cases hc : y ∈ γ.collarCore
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hc
      rw [boundaryCoordinate_apply]
      have hp := (γ.mem_rPlus_iff i p).1 hy
      rcases eq_or_lt_of_le hp with h | h
      · rw [Profile.saturate_of_abs_le (by rw [← h]; norm_num)]
        exact hp
      · exact (Profile.one_lt_saturate_iff.2 h).le
    · linarith [(γ.boundaryCoordinate_of_notMem_collarCore hc).1 hy]
  · intro y hy
    by_cases hc : y ∈ γ.collarCore
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hc
      rw [boundaryCoordinate_apply]
      have hp := (γ.mem_rMinus_iff i p).1 hy
      rcases eq_or_lt_of_le hp with h | h
      · rw [Profile.saturate_of_abs_le (by rw [h]; norm_num)]
        exact hp
      · exact (Profile.saturate_lt_neg_one_iff.2 h).le
    · linarith [(γ.boundaryCoordinate_of_notMem_collarCore hc).2 hy]
  · intro y hy
    by_cases hc : y ∈ γ.collarCore
    · obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hc
      rw [boundaryCoordinate_apply] at hy
      rw [Profile.eq_of_abs_saturate_le hy.le] at hy
      refine ⟨i, z, ?_⟩
      rcases (abs_eq zero_le_one).1 hy with h | h <;> simp only at h <;> subst h
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rcases γ.mem_rPlus_or_rMinus_of_notMem_collarCore hT hc with h | h
      · rw [(γ.boundaryCoordinate_of_notMem_collarCore hc).1 h] at hy; norm_num at hy
      · rw [(γ.boundaryCoordinate_of_notMem_collarCore hc).2 h] at hy; norm_num at hy
  · intro y
    by_cases h : ∃ (i : Fin γ.numAnnuli) (p : Circle × ℝ), γ.collarToBoundary i p = y
    · obtain ⟨i, p, rfl⟩ := h
      have hcomp : γ.boundaryCoordinate ∘ γ.collarToBoundary i =
          fun q : Circle × ℝ => Profile.saturate q.2 := funext (γ.boundaryCoordinate_apply i)
      have hs : HasDerivAt Profile.saturate (deriv Profile.saturate p.2) p.2 :=
        ((Profile.contDiff_saturate.differentiable (by simp)) _).hasDerivAt
      have hder : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          (fun q : Circle × ℝ => Profile.saturate q.2) p
          (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv Profile.saturate p.2)).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)) :=
        (hasMFDerivAt_iff_hasFDerivAt.2 hs.hasFDerivAt).comp p (hasMFDerivAt_snd p)
      have hchain := mfderiv_comp_apply p
        ((γ.contMDiff_boundaryCoordinate hT _).mdifferentiableAt (by simp))
        ((γ.contMDiff_collarToBoundary i p).mdifferentiableAt (by simp)) (V p)
      rw [hcomp, hder.mfderiv, ← hτi i p] at hchain
      rw [γ.boundaryCoordinate_apply]
      refine hchain.symm.trans ?_
      show Profile.band p.2 * deriv Profile.saturate p.2 = Profile.band (Profile.saturate p.2)
      rcases le_or_gt (3 / 2 : ℝ) |p.2| with hb | hb
      · rw [Profile.band_of_le_abs hb, zero_mul, Profile.band_of_le_abs]
        rcases le_abs.1 hb with h' | h'
        · exact le_abs.2 (Or.inl (Profile.three_halves_le_saturate h'))
        · exact le_abs.2 (Or.inr
            (by linarith [Profile.saturate_le_neg_three_halves (t := p.2) (by linarith)]))
      · have he : Profile.saturate =ᶠ[𝓝 p.2] id :=
          ((continuous_abs.tendsto p.2).eventually (gt_mem_nhds hb)).mono fun u hu =>
            Profile.saturate_of_abs_le hu.le
        rw [he.deriv_eq, deriv_id, mul_one, Profile.saturate_of_abs_le hb.le]
    · have hτ0 : τ y = 0 := Finset.sum_eq_zero fun i _ =>
        Manifold.pushFieldZero_of_notMem_range V fun ⟨q, hq⟩ => h ⟨i, q, hq⟩
      rw [hτ0, map_zero, boundaryCoordinate, dif_neg h]
      split_ifs <;> rw [Profile.band_of_le_abs (by norm_num)] <;> rfl
  · intro i z t ht
    rw [hτi]
    show mfderiv _ _ _ _ ((0, Profile.band t) : EuclideanSpace ℝ (Fin 1) × ℝ) = _
    rw [Profile.band_of_abs_le (abs_le.2 ht)]

end SuturedManifold

end Sutured
