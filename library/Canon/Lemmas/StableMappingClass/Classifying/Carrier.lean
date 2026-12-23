/-
The family of submanifolds swept by a family of embeddings of a surface.
-/
import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Lemmas.StableMappingClass.Classifying.Retraction
import Canon.Lemmas.StableMappingClass.Classifying.SmoothFamilies
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The submanifolds of a family of embeddings

A smooth family over an extended simplex of embeddings of a compact surface in a slab, interior to
interior and boundary to the two levels, sweeps out a family of surfaces over the open slab, whose
vertical tangent spaces are the images of the differentials.

## Main definitions

* `StableMappingClass.Classifying.slabCarrier g`: the image of the interior.

## Main results

* `StableMappingClass.Classifying.isFamily_slabCarrier`
* `StableMappingClass.Classifying.verticalSpace_slabCarrier`
-/

open Set Filter Topology Function HigherBord CobordismProgram
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n l : ℕ}

/-- A vector of `ℝ^n × ℝ` as a vector of `ℝ^n × ℝ^1`. -/
def oneTime (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃L[ℝ] ((Fin n → ℝ) × (Fin 1 → ℝ)) :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm

/-- The point of the total space of a member at a point of the surface. -/
def slabPoint (g : S → ExtSimplex l → (Fin n → ℝ) × ℝ) (z : S × ExtSimplex l) : Total n 1 l :=
  ((oneTime n (g z.1 z.2)).1, (oneTime n (g z.1 z.2)).2, z.2)

/-- The surfaces swept out by the interior. -/
def slabCarrier (g : S → ExtSimplex l → (Fin n → ℝ) × ℝ) : Set (Total n 1 l) :=
  slabPoint g '' {z | z.1 ∉ (𝓡∂ 2).boundary S}

omit [IsManifold (𝓡∂ 2) ∞ S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace S] in
/-- The inclusion of the directions of the extended simplex in coordinates. -/
def directionMap (l : ℕ) : (Fin l → ℝ) →L[ℝ] (Fin (l + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Fin.cons (-∑ i, x i) x
      map_add' := fun x y => funext fun k => by
        refine Fin.cases ?_ (fun i => ?_) k <;> simp [Finset.sum_add_distrib, add_comm]
      map_smul' := fun c x => funext fun k => by
        refine Fin.cases ?_ (fun i => ?_) k <;> simp [Finset.mul_sum] }

/-- The coordinates of the directions. -/
theorem directionMap_apply (x : Fin l → ℝ) : directionMap l x = Fin.cons (-∑ i, x i) x :=
  rfl

/-- The directions lie in the hyperplane of sum zero and exhaust it. -/
theorem mem_simplexDirection_iff_exists {w : Fin (l + 1) → ℝ} :
    w ∈ simplexDirection l ↔ ∃ x, directionMap l x = w := by
  rw [show w ∈ simplexDirection l ↔ ∑ i, w i = 0 by simp [simplexDirection]]
  constructor
  · intro h
    rw [Fin.sum_univ_succ] at h
    refine ⟨Fin.tail w, funext fun k => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) k <;> simp [directionMap_apply, Fin.tail]
    linarith
  · rintro ⟨x, rfl⟩
    simp [directionMap_apply, Fin.sum_univ_succ]

/-- Coordinates on the extended simplex about a point. -/
def simplexChart (s₀ : ExtSimplex l) (x : Fin l → ℝ) : ExtSimplex l :=
  ⟨s₀.1 + directionMap l x, by
    have h : ∑ i, directionMap l x i = 0 := by simp [directionMap_apply, Fin.sum_univ_succ]
    simp [Finset.sum_add_distrib, s₀.2, h]⟩

/-- A family of embeddings of a surface in a slab. -/
structure IsSlabEmbedding (a b : ℝ) (g : S → ExtSimplex l → (Fin n → ℝ) × ℝ) : Prop where
  /-- It is smooth. -/
  smooth : IsSmoothFamily (𝓡∂ 2) g
  /-- Its members are injective. -/
  injective : ∀ s, Injective fun p => g p s
  /-- Its members are immersions. -/
  immersion : ∀ s p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q s) p)
  /-- The interior is between the levels. -/
  mem_Ioo : ∀ p ∉ (𝓡∂ 2).boundary S, ∀ s, (g p s).2 ∈ Ioo a b
  /-- The boundary is not between the levels. -/
  notMem_Ioo : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ s, (g p s).2 ∉ Ioo a b

variable {a b : ℝ} {g : S → ExtSimplex l → (Fin n → ℝ) × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The points form a continuous family. -/
theorem IsSlabEmbedding.continuous_slabPoint (hg : IsSlabEmbedding a b g) :
    Continuous (slabPoint g) := by
  obtain ⟨G, hG, hGg⟩ := hg.smooth
  have h : Continuous fun z : S × ExtSimplex l => oneTime n (g z.1 z.2) :=
    (oneTime n).continuous.comp ((hG.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).congr
      fun z => hGg z.1 z.2)
  exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).prodMk continuous_snd)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The points determine the point of the surface and the parameter. -/
theorem IsSlabEmbedding.injective_slabPoint (hg : IsSlabEmbedding a b g) :
    Injective (slabPoint g) := fun z z' h => by
  have hs : z.2 = z'.2 := congrArg (fun x => x.2.2) h
  refine Prod.ext (hg.injective z'.2 ((oneTime n).injective ?_)) hs
  have h1 : (oneTime n (g z.1 z.2)).1 = (oneTime n (g z'.1 z'.2)).1 := congrArg (fun x => x.1) h
  have h2 : (oneTime n (g z.1 z.2)).2 = (oneTime n (g z'.1 z'.2)).2 := congrArg (fun x => x.2.1) h
  rw [hs] at h1 h2
  exact Prod.ext h1 h2

variable [CompactSpace S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The compact surface gives a closed embedding. -/
theorem IsSlabEmbedding.isClosedEmbedding_slabPoint (hg : IsSlabEmbedding a b g) :
    IsClosedEmbedding (slabPoint g) := by
  refine .of_continuous_injective_isClosedMap hg.continuous_slabPoint hg.injective_slabPoint
    (IsProperMap.isClosedMap (isProperMap_iff_isCompact_preimage.2
      ⟨hg.continuous_slabPoint, fun K hK => ?_⟩))
  refine (isCompact_univ.prod (hK.image (continuous_snd.comp continuous_snd))).of_isClosed_subset
    (hK.isClosed.preimage hg.continuous_slabPoint) fun z hz => ⟨trivial, _, hz, rfl⟩

/-- A local parametrisation of the carrier at an interior point. -/
theorem IsSlabEmbedding.exists_parametrization (hg : IsSlabEmbedding a b g) {p : S}
    (hp : p ∉ (𝓡∂ 2).boundary S) (s : ExtSimplex l) :
    ∃ (U : Set (Fin (2 + l) → ℝ)) (h : (Fin (2 + l) → ℝ) → Ambient n 1 l) (u : Fin (2 + l) → ℝ)
      (W : Set (Ambient n 1 l)) (k : Ambient n 1 l → Fin (2 + l) → ℝ),
      IsOpen U ∧ u ∈ U ∧ ContDiffOn ℝ ∞ h U ∧ Injective (fderiv ℝ h u) ∧ IsOpen W ∧
      h '' U = Total.toAmbient '' slabCarrier g ∩ W ∧ ContinuousOn k (h '' U) ∧
      (∀ x ∈ U, k (h x) = x) ∧ h u = (slabPoint g (p, s)).toAmbient ∧
      ∃ e : (Fin (2 + l) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × (Fin l → ℝ), ∀ w,
        fderiv ℝ h u w = ((oneTime n (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ)
          (fun q => g q s) p (e w).1)).1 + (fderiv ℝ h u (e.symm (0, (e w).2))).1,
          (oneTime n (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q s) p (e w).1)).2 +
            (fderiv ℝ h u (e.symm (0, (e w).2))).2.1, directionMap l (e w).2) := by
  obtain ⟨G, hG, hGg⟩ := hg.smooth
  set c := extChartAt (𝓡∂ 2) p with hc
  have hpi : (𝓡∂ 2).IsInteriorPoint p :=
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p).resolve_right hp
  have hu₀ : c p ∈ interior c.target := ModelWithCorners.isInteriorPoint_iff.1 hpi
  let e : (Fin (2 + l) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × (Fin l → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  set D : Set (EuclideanSpace ℝ (Fin 2)) :=
    interior c.target ∩ c.symm ⁻¹' ((𝓡∂ 2).boundary S)ᶜ with hD
  have hbd : IsClosed ((𝓡∂ 2).boundary S) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)
  have hDo : IsOpen D :=
    ((continuousOn_extChartAt_symm p).mono interior_subset).isOpen_inter_preimage isOpen_interior
      hbd.isOpen_compl
  set γ : EuclideanSpace ℝ (Fin 2) × (Fin l → ℝ) → S × ExtSimplex l :=
    fun z => (c.symm z.1, simplexChart s z.2) with hγ
  set h : (Fin (2 + l) → ℝ) → Ambient n 1 l := fun w =>
    ((oneTime n (G (c.symm (e w).1, s.1 + directionMap l (e w).2))).1,
      (oneTime n (G (c.symm (e w).1, s.1 + directionMap l (e w).2))).2,
      s.1 + directionMap l (e w).2) with hh
  have hhγ : ∀ w, h w = (slabPoint g (γ (e w))).toAmbient := fun w => by
    simp only [hh, hγ, slabPoint, Total.toAmbient, simplexChart, ← hGg]
  set U : Set (Fin (2 + l) → ℝ) := e ⁻¹' (D ×ˢ univ) with hU
  have hUo : IsOpen U := (hDo.prod isOpen_univ).preimage e.continuous
  set u : Fin (2 + l) → ℝ := e.symm (c p, 0) with hu
  have huU : u ∈ U := by
    refine ⟨?_, trivial⟩
    rw [hu, e.apply_symm_apply]
    refine ⟨hu₀, ?_⟩
    rw [mem_preimage, hc, extChartAt_to_inv]
    exact hp
  have hd : ∀ w ∈ U, ContDiffAt ℝ ∞ h w := by
    intro w hw
    have h1 : ContDiffAt ℝ ∞ (fun w => G (c.symm (e w).1, s.1 + directionMap l (e w).2)) w := by
      have h2 : ContDiffAt ℝ ∞ (fun w : Fin (2 + l) → ℝ =>
          ((e w).1, s.1 + directionMap l (e w).2)) w :=
        ((contDiff_fst.comp e.contDiff).prodMk (contDiff_const.add
          ((directionMap l).contDiff.comp (contDiff_snd.comp e.contDiff)))).contDiffAt
      exact ContDiffAt.comp (g := fun z : EuclideanSpace ℝ (Fin 2) × (Fin (l + 1) → ℝ) =>
        G (c.symm z.1, z.2)) w (contDiffAt_comp_extChartAt_symm hG p hw.1.1 _) h2
    have h3 : ContDiffAt ℝ ∞ (fun w : Fin (2 + l) → ℝ => s.1 + directionMap l (e w).2) w :=
      (contDiff_const.add ((directionMap l).contDiff.comp
        (contDiff_snd.comp e.contDiff))).contDiffAt
    have h4 := (oneTime n).contDiff.contDiffAt.comp w h1
    exact h4.fst.prodMk (h4.snd.prodMk h3)
  have hhU : ContDiffOn ℝ ∞ h U := fun w hw => (hd w hw).contDiffWithinAt
  -- the derivative
  have hder : HasFDerivAt h (fderiv ℝ h u) u := ((hd u huU).differentiableAt (by simp)).hasFDerivAt
  set P : Ambient n 1 l →L[ℝ] (Fin n → ℝ) × (Fin 1 → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) with hP
  set Q : Ambient n 1 l →L[ℝ] Fin (l + 1) → ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) with hQ
  have hQd : ∀ w, (fderiv ℝ h u w).2.2 = directionMap l (e w).2 := by
    intro w
    have h1 : HasFDerivAt (fun w => Q (h w)) (Q.comp (fderiv ℝ h u)) u :=
      Q.hasFDerivAt.comp u hder
    have h2 : HasFDerivAt (fun w => Q (h w)) ((directionMap l).comp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (Fin l → ℝ)).comp
            e.toContinuousLinearMap)) u :=
      (((directionMap l).comp
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (Fin l → ℝ)).comp
        e.toContinuousLinearMap)).hasFDerivAt).const_add s.1
    exact congrArg (fun T : (Fin (2 + l) → ℝ) →L[ℝ] Fin (l + 1) → ℝ => T w) (h1.unique h2)
  have hslice : ∀ v : EuclideanSpace ℝ (Fin 2), P (fderiv ℝ h u (e.symm (v, 0))) =
      oneTime n (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q s) p v) := by
    intro v
    have hr : range (𝓡∂ 2) ∈ 𝓝 (c p) :=
      mem_of_superset (mem_interior_iff_mem_nhds.1 hu₀) (extChartAt_target_subset_range p)
    have hgs : (fun q => g q s) = fun q => G (q, s.1) := funext fun q => (hGg q s).symm
    have hmd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q s) p := by
      rw [hgs]
      exact ((hG.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)) p
    have e1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q s) p =
        fderiv ℝ (fun v => G (c.symm v, s.1)) (c p) := by
      rw [hmd.mfderiv, fderivWithin_of_mem_nhds hr]
      simp only [hgs]
      rfl
    have hin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => e.symm (v, (0 : Fin l → ℝ)))
        ((e.symm : EuclideanSpace ℝ (Fin 2) × (Fin l → ℝ) →L[ℝ] Fin (2 + l) → ℝ).comp
          (ContinuousLinearMap.inl ℝ _ _)) (c p) :=
      (e.symm : EuclideanSpace ℝ (Fin 2) × (Fin l → ℝ) →L[ℝ] Fin (2 + l) → ℝ).hasFDerivAt.comp
        (c p) (hasFDerivAt_prodMk_left (c p) (0 : Fin l → ℝ))
    have h1 : HasFDerivAt (fun v => P (h (e.symm (v, 0)))) (P.comp ((fderiv ℝ h u).comp
        ((e.symm : EuclideanSpace ℝ (Fin 2) × (Fin l → ℝ) →L[ℝ] Fin (2 + l) → ℝ).comp
          (ContinuousLinearMap.inl ℝ _ _)))) (c p) :=
      P.hasFDerivAt.comp (c p) (HasFDerivAt.comp (g := h) (c p) hder hin)
    have hG2 : DifferentiableAt ℝ (fun v => G (c.symm v, s.1)) (c p) := by
      have := ((contDiffAt_comp_extChartAt_symm hG p hu₀ s.1).comp (c p)
        ((contDiffAt_id (n := ∞) (𝕜 := ℝ)).prodMk contDiffAt_const))
      exact this.differentiableAt (by simp)
    have h2 : HasFDerivAt (fun v => P (h (e.symm (v, 0))))
        ((oneTime n).toContinuousLinearMap.comp
          (fderiv ℝ (fun v => G (c.symm v, s.1)) (c p))) (c p) := by
      refine ((oneTime n).toContinuousLinearMap.hasFDerivAt.comp (c p)
        hG2.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
      simp [hh, hP]
    rw [e1]
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ => T v) (h1.unique h2)
  have hsplit : ∀ w, fderiv ℝ h u w = ((oneTime n (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ)
      (fun q => g q s) p (e w).1)).1 + (fderiv ℝ h u (e.symm (0, (e w).2))).1,
      (oneTime n (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q s) p (e w).1)).2 +
        (fderiv ℝ h u (e.symm (0, (e w).2))).2.1, directionMap l (e w).2) := by
    intro w
    have hw : w = e.symm ((e w).1, 0) + e.symm (0, (e w).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, e.symm_apply_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (hQd w))
    · conv_lhs => rw [hw, map_add]
      exact congrArg (· + _) (congrArg Prod.fst (hslice (e w).1))
    · conv_lhs => rw [hw, map_add]
      exact congrArg (· + _) (congrArg Prod.snd (hslice (e w).1))
  have hinj : Injective (fderiv ℝ h u) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h2 : (e w).2 = 0 := by
      have := hQd w
      rw [hw] at this
      funext i
      simpa [directionMap_apply] using congrFun this.symm i.succ
    have hw' : w = e.symm ((e w).1, 0) := by
      conv_lhs => rw [← e.symm_apply_apply w, ← Prod.mk.eta (p := e w), h2]
    have h3 := hslice (e w).1
    rw [← hw', hw, map_zero] at h3
    have h4 : (e w).1 = 0 := (injective_iff_map_eq_zero _).1 (hg.immersion s p) _
      ((oneTime n).injective (h3.symm.trans (map_zero _).symm))
    rw [hw', h4]
    exact map_zero _
  -- the image
  have hemb : IsEmbedding fun z => (slabPoint g z).toAmbient := by
    have hcl : IsClosedEmbedding (Total.toAmbient (r := n) (d := 1) (l := l)) :=
      Topology.IsClosedEmbedding.id.prodMap (Topology.IsClosedEmbedding.id.prodMap
        (IsClosed.isClosedEmbedding_subtypeVal
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)))
    exact (hcl.comp hg.isClosedEmbedding_slabPoint).isEmbedding
  set O : Set (S × ExtSimplex l) := (c.source ∩ c ⁻¹' D) ×ˢ univ with hO
  have hOo : IsOpen O :=
    ((continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hDo).prod
      isOpen_univ
  have hγU : γ '' (D ×ˢ univ) = O := by
    ext ⟨q, t⟩
    constructor
    · rintro ⟨⟨v, x⟩, ⟨hv, -⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
      refine ⟨⟨c.map_target (interior_subset hv.1), ?_⟩, trivial⟩
      rw [mem_preimage, c.right_inv (interior_subset hv.1)]
      exact hv
    · rintro ⟨⟨hq, hqD⟩, -⟩
      obtain ⟨x, hx⟩ := mem_simplexDirection_iff_exists.1
        (show t.1 - s.1 ∈ simplexDirection l by
          simp [simplexDirection, Finset.sum_sub_distrib, t.2, s.2])
      exact ⟨(c q, x), ⟨hqD, trivial⟩, Prod.ext (c.left_inv hq)
        (Subtype.ext (by show s.1 + directionMap l x = t.1; rw [hx, add_sub_cancel]))⟩
  have hhU' : h '' U = (fun z => (slabPoint g z).toAmbient) '' O := by
    rw [← hγU, image_image]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e w, hw, (hhγ w).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.symm z, by simpa [hU] using hz, by rw [hhγ, e.apply_symm_apply]⟩
  obtain ⟨W, hW, hWO⟩ := hemb.isInducing.isOpen_iff.1 hOo
  have himg : h '' U = Total.toAmbient '' slabCarrier g ∩ W := by
    rw [hhU', slabCarrier, image_image]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, ?_, rfl⟩, show z ∈ (fun z => (slabPoint g z).toAmbient) ⁻¹' W by
        rw [hWO]; exact hz⟩
      have := hz.1.2.2
      rw [mem_preimage, c.left_inv hz.1.1] at this
      exact this
    · rintro ⟨⟨z, -, rfl⟩, hzW⟩
      exact ⟨z, by rw [← hWO]; exact hzW, rfl⟩
  -- the inverse
  let Z := hemb.toHomeomorph
  classical
  set k : Ambient n 1 l → Fin (2 + l) → ℝ := fun y =>
    if hy : y ∈ range (fun z => (slabPoint g z).toAmbient) then
      e.symm (c (Z.symm ⟨y, hy⟩).1, Fin.tail ((Z.symm ⟨y, hy⟩).2.1 - s.1)) else 0 with hk
  have hkz : ∀ z, k ((slabPoint g z).toAmbient) = e.symm (c z.1, Fin.tail (z.2.1 - s.1)) := by
    intro z
    simp only [hk, dif_pos (mem_range_self z)]
    rw [show Z.symm ⟨(slabPoint g z).toAmbient, mem_range_self z⟩ = z from
      Z.symm_apply_eq.2 (Subtype.ext rfl)]
  refine ⟨U, h, u, W, k, hUo, huU, hhU, hinj, hW, himg, ?_, fun w hw => ?_, ?_, e, hsplit⟩
  · rw [hhU']
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hc1 : Continuous fun y : (fun z => (slabPoint g z).toAmbient) '' O =>
        Z.symm ⟨y.1, image_subset_range _ _ y.2⟩ :=
      Z.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hmem : ∀ y : (fun z => (slabPoint g z).toAmbient) '' O,
        (Z.symm ⟨y.1, image_subset_range _ _ y.2⟩).1 ∈ c.source := fun y => by
      obtain ⟨y, z, hz, rfl⟩ := y
      rw [show Z.symm ⟨(slabPoint g z).toAmbient, _⟩ = z from Z.symm_apply_eq.2 (Subtype.ext rfl)]
      exact hz.1.1
    have h1 : Continuous fun y : (fun z => (slabPoint g z).toAmbient) '' O =>
        c (Z.symm ⟨y.1, image_subset_range _ _ y.2⟩).1 :=
      (continuousOn_extChartAt p).comp_continuous (continuous_fst.comp hc1) hmem
    have h2 : Continuous fun y : (fun z => (slabPoint g z).toAmbient) '' O =>
        Fin.tail ((Z.symm ⟨y.1, image_subset_range _ _ y.2⟩).2.1 - s.1) :=
      continuous_pi fun i => (continuous_apply _).comp
        ((continuous_subtype_val.comp (continuous_snd.comp hc1)).sub continuous_const)
    refine (e.symm.continuous.comp (h1.prodMk h2)).congr fun y => ?_
    simp only [hk, domRestrict_apply, dif_pos (image_subset_range _ _ y.2)]
    rfl
  · rw [hhγ, hkz]
    apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext (c.right_inv (interior_subset hw.1.1)) (funext fun i => ?_)
    simp [hγ, simplexChart, Fin.tail, directionMap_apply]
  · rw [hhγ, hu, e.apply_symm_apply]
    refine congrArg (fun z => (slabPoint g z).toAmbient) (Prod.ext ?_ (Subtype.ext ?_))
    · exact extChartAt_to_inv p
    · simp [hγ, simplexChart]

/-- **The surfaces swept out form a family over the open slab.** -/
theorem isFamily_slabCarrier (hg : IsSlabEmbedding a b g) :
    IsFamily 2 (timeSlab (fun _ : ExtSimplex l => a) fun _ => b) (slabCarrier g) where
  mem_domain := by
    rintro _ ⟨⟨p, s⟩, hp, rfl⟩
    exact hg.mem_Ioo p hp s
  isCompact_inter K hK hKc := by
    have hC : IsCompact (slabPoint g ⁻¹' (Prod.snd ⁻¹' K)) :=
      (isCompact_univ.prod (hKc.image continuous_snd)).of_isClosed_subset
        ((hKc.isClosed.preimage continuous_snd).preimage hg.continuous_slabPoint)
        fun z hz => ⟨trivial, _, hz, rfl⟩
    have e : slabCarrier g ∩ Prod.snd ⁻¹' K =
        slabPoint g '' (slabPoint g ⁻¹' (Prod.snd ⁻¹' K)) := by
      ext x
      constructor
      · rintro ⟨⟨z, -, rfl⟩, hx⟩
        exact ⟨z, hx, rfl⟩
      · rintro ⟨⟨p, s⟩, hz, rfl⟩
        refine ⟨⟨(p, s), fun hp => hg.notMem_Ioo p hp s ?_, rfl⟩, hz⟩
        exact hK hz
    rw [e]
    exact hC.image hg.continuous_slabPoint
  submersion := by
    rintro _ ⟨⟨p, s⟩, hp, rfl⟩
    obtain ⟨U, h, u, W, k, hU, hu, hh, hinj, hW, himg, hk, hkh, hhu, e, he⟩ :=
      hg.exists_parametrization hp s
    obtain ⟨c, F, hc, hF, hker⟩ :=
      exists_isLocalEquation_of_parametrization hU hu hh hinj hW himg hk hkh
    rw [hhu] at hF hker
    refine ⟨⟨_, ⟨(p, s), hp, rfl⟩, rfl⟩, c, F, by simpa using hc, hF, fun v hv => ?_,
      fun w hw => ?_⟩
    · obtain ⟨x, rfl⟩ : v ∈ LinearMap.range (fderiv ℝ h u).toLinearMap := hker ▸ hv
      refine mem_simplexDirection_iff_exists.2 ⟨(e x).2, ?_⟩
      exact (congrArg (fun y => y.2.2) (he x)).symm
    · obtain ⟨x, rfl⟩ := mem_simplexDirection_iff_exists.1 hw
      refine ⟨fderiv ℝ h u (e.symm (0, x)), ?_, ?_⟩
      · have : fderiv ℝ h u (e.symm (0, x)) ∈
            LinearMap.ker (fderiv ℝ F (slabPoint g (p, s)).toAmbient).toLinearMap :=
          hker ▸ ⟨_, rfl⟩
        exact this
      · refine (congrArg (fun y => y.2.2) (he _)).trans ?_
        simp

/-- **The vertical tangent spaces are the images of the differentials.** -/
theorem verticalSpace_slabCarrier (hg : IsSlabEmbedding a b g) {p : S}
    (hp : p ∉ (𝓡∂ 2).boundary S) (s : ExtSimplex l) {v : (Fin n → ℝ) × (Fin 1 → ℝ)} :
    v ∈ verticalSpace (slabCarrier g) (slabPoint g (p, s)) ↔
      ∃ w, oneTime n (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q s) p w) = v := by
  obtain ⟨U, h, u, W, k, hU, hu, hh, hinj, hW, himg, hk, hkh, hhu, e, he⟩ :=
    hg.exists_parametrization hp s
  show (v.1, v.2, (0 : Fin (l + 1) → ℝ)) ∈
    tangentSpace (Total.toAmbient '' slabCarrier g) (slabPoint g (p, s)).toAmbient ↔ _
  rw [← hhu, tangentSpace_eq_range_fderiv_of_parametrization hU hu hh hinj hW himg hk hkh]
  constructor
  · rintro ⟨x, hx⟩
    have h2 : (e x).2 = 0 := by
      have := congrArg (fun y => y.2.2) ((he x).symm.trans hx)
      funext i
      simpa [directionMap_apply] using congrFun this i.succ
    refine ⟨(e x).1, ?_⟩
    have h3 := (he x).symm.trans hx
    simp only [h2, Prod.mk_zero_zero, map_zero, Prod.fst_zero, Prod.snd_zero, add_zero] at h3
    exact Prod.ext (congrArg (fun y => y.1) h3) (congrArg (fun y => y.2.1) h3)
  · rintro ⟨w, rfl⟩
    refine ⟨e.symm (w, 0), (he _).trans ?_⟩
    have hzero : fderiv ℝ h u (e.symm ((0 : EuclideanSpace ℝ (Fin 2)), (0 : Fin l → ℝ))) = 0 := by
      rw [Prod.mk_zero_zero, map_zero]
      exact map_zero _
    simp [hzero]

end StableMappingClass.Classifying
