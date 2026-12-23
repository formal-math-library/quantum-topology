/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Transfer
import Canon.Lemmas.Skein.SummandPair
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Müller's basis of a surface with two complementary summands

The reduced stated skein algebra of a surface with two complementary summands is the tensor
product of those of the summands, a chart at a boundary puncture lying in one of them, and
Müller's basis is the set of the tensor products of the two bases.  So Müller's basis theorem
for the summands gives it for the surface.

## Main statements

* `Skein.IsSummand.isCornerArc_mapEmbedding`, `Skein.StatedTangle.IsCornerArc.boundaryPart_cases`:
  corner arcs in summands.
* `Skein.ReducedStatedSkein.exists_linearEquiv_tmul_boundaryPart`: the tensor product.
* `Skein.ReducedStatedSkein.mullerBasis_basis_of_isCompl`: Müller's basis theorem for the surface
  from the theorem for the two summands.
-/

open Set Function
open Skein.PuncturedBoundary (ne_zero_of_mem_cornerCurve)
open Skein.PuncturedHalfPlane (pt)
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o : Manifold.Orientation I S} {j₁ : S₁ → S} {r₁ : S → S₁} {j₂ : S₂ → S} {r₂ : S → S₂}

/-! ### Bad arcs -/

omit [FiniteDimensional ℝ E] in
/-- The image of a chart of a summand at a boundary puncture is such a chart of the surface. -/
theorem IsSummand.isOrientedCorner_comp (h : IsSummand o₁ o j₁ r₁)
    {ψ : EuclideanHalfSpace 2 → S₁} (hψ : IsOrientedCorner o₁ ψ) :
    IsOrientedCorner o (j₁ ∘ ψ) := by
  have : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨c1, c2, c3, c4, c5⟩ := hψ
  refine ⟨h.contMDiff.comp_contMDiffOn c1, fun x hx => ?_,
    (Topology.IsClosedEmbedding.mk h.isEmbedding h.isClopen_range.1).comp c3,
    fun x hx => h.mem_boundary_iff.trans (c4 x hx), ?_⟩
  · exact (h.preserves (ψ x)).comp (c2 x hx) (h.contMDiff.mdifferentiableAt (by simp))
      ((c1.contMDiffAt (isOpen_compl_singleton.mem_nhds hx)).mdifferentiableAt (by simp))
  · rintro ⟨φ, hφ, himg⟩
    have hmem : φ (pt (1 / 4) 0 (by norm_num)) ∈ range j₁ := by
      have h1 : φ (pt (1 / 4) 0 (by norm_num)) ∈ φ '' cornerCurve :=
        mem_image_of_mem φ pt_mem_cornerCurve
      rw [himg, image_comp] at h1
      exact image_subset_range _ _ h1
    obtain ⟨φ₁, hφ₁, rfl⟩ := h.exists_isOrientedHalfDisc hφ
      (forall_mem_of_isClopen hφ.1.continuous h.isClopen_range (x₀ := pt (1 / 4) 0 (by norm_num))
        hmem 0)
    rw [image_comp, image_comp, h.injective.image_injective.eq_iff] at himg
    exact c5 ⟨φ₁, hφ₁, himg⟩

omit [FiniteDimensional ℝ E] in
/-- A chart at a boundary puncture which meets a summand is, away from the origin, a chart at a
boundary puncture of the summand. -/
theorem IsSummand.isOrientedCorner_retraction_comp (h : IsSummand o₁ o j₁ r₁)
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ)
    (h0 : ψ (pt (1 / 4) 0 (by norm_num)) ∈ range j₁) :
    IsOrientedCorner o₁ (r₁ ∘ ψ) ∧ EqOn (j₁ ∘ (r₁ ∘ ψ)) ψ {0}ᶜ := by
  have : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨c1, c2, c3, c4, c5⟩ := hψ
  have hall : ∀ x ∈ ({0}ᶜ : Set (EuclideanHalfSpace 2)), ψ x ∈ range j₁ := by
    have : PreconnectedSpace ({0}ᶜ : Set (EuclideanHalfSpace 2)) :=
      Subtype.preconnectedSpace TwoPunctures.isPreconnected_compl_zero
    exact fun x hx => forall_mem_of_isClopen c1.continuousOn.domRestrict h.isClopen_range
      (x₀ := ⟨_, pt_ne_zero⟩) h0 ⟨x, hx⟩
  have hJ : EqOn (j₁ ∘ (r₁ ∘ ψ)) ψ {0}ᶜ := fun x hx => by
    obtain ⟨y, hy⟩ := hall x hx
    simp only [comp_apply, ← hy, h.leftInverse]
  refine ⟨⟨h.contMDiff_retraction.comp_contMDiffOn c1, fun x hx => ?_, ?_, fun x hx => ?_, ?_⟩, hJ⟩
  · obtain ⟨y, hy⟩ := hall x hx
    have h1 : o.PreservesAt o₁ r₁ (ψ x) := hy ▸ h.preservesAt_retraction y
    exact h1.comp (c2 x hx) (h.contMDiff_retraction.mdifferentiableAt (by simp))
      ((c1.contMDiffAt (isOpen_compl_singleton.mem_nhds hx)).mdifferentiableAt (by simp))
  · have heq : j₁ ∘ (standardHalfDisc \ {0}).domRestrict (r₁ ∘ ψ) =
        (standardHalfDisc \ {0}).domRestrict ψ := funext fun x => hJ x.2.2
    refine ⟨Topology.IsEmbedding.of_comp
      (h.contMDiff_retraction.continuous.comp c3.continuous)
      h.contMDiff.continuous (heq ▸ c3.isEmbedding), ?_⟩
    have h1 := c3.isClosed_range.preimage h.contMDiff.continuous
    rwa [← heq, range_comp, preimage_image_eq _ h.injective] at h1
  · rw [← h.mem_boundary_iff, show j₁ ((r₁ ∘ ψ) x) = ψ x from hJ hx]
    exact c4 x hx
  · rintro ⟨φ, hφ, himg⟩
    refine c5 ⟨j₁ ∘ φ, hφ.mapEmbedding h.isMarkedEmbedding_boundary, ?_⟩
    rw [image_comp, himg, ← image_comp]
    exact image_congr fun x hx => hJ (ne_zero_of_mem_cornerCurve hx)

/-- The image of a corner arc with the states `-`, `+` of a summand is one. -/
theorem IsSummand.isCornerArc_mapEmbedding (h : IsSummand o₁ o j₁ r₁)
    {T : StatedSurfaceTangle I S₁} (hT : T.IsCornerArc o₁ (-1) 1) :
    (T.mapEmbedding h.isMarkedEmbedding_boundary).IsCornerArc o (-1) 1 := by
  obtain ⟨ψ, f, hψ, hf, hB, he⟩ := hT
  refine ⟨j₁ ∘ ψ, f, h.isOrientedCorner_comp hψ, hf, ?_, funext fun l => ?_⟩
  · rw [StatedTangle.mapEmbedding_fst, hB, image_prodMap_comp]
  · rw [StatedTangle.mapEmbedding_snd, he, image_addEnds, image_prodMap_comp,
      image_prodMap_comp]
    simp only [image_empty]

omit [FiniteDimensional ℝ E] in
/-- A corner arc with the states `-`, `+` whose chart meets a summand is one there, and its
part over a disjoint summand is empty. -/
theorem IsSummand.boundaryPart_of_isCornerArc (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hd : Disjoint (range j₁) (range j₂))
    {T : StatedSurfaceTangle I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : IsOrientedCorner o ψ) (hf : IsHeightChange f) (hB : T.1.1 = Prod.map ψ f '' cornerArc)
    (he : T.1.2 = addEnds (fun _ => ∅) (Prod.map ψ f '' cornerStart) (Prod.map ψ f '' cornerEnd)
      (-1) 1) (h0 : ψ (pt (1 / 4) 0 (by norm_num)) ∈ range j₁) :
    (T.boundaryPart h₁).IsCornerArc o₁ (-1) 1 ∧ T.boundaryPart h₂ = StatedTangle.empty I _ ℤˣ := by
  obtain ⟨hφ, hJ⟩ := h₁.isOrientedCorner_retraction_comp hψ h0
  have himg : ∀ {U : Set (EuclideanHalfSpace 2 × ℝ)}, (∀ p ∈ U, p.1 ∈ cornerCurve) →
      Prod.map ψ f '' U = Prod.map j₁ (id : ℝ → ℝ) '' (Prod.map (r₁ ∘ ψ) f '' U) := by
    intro U hU
    rw [← image_prodMap_comp]
    exact image_congr fun p hp => Prod.ext (hJ (ne_zero_of_mem_cornerCurve (hU p hp))).symm rfl
  have hA : ∀ p ∈ cornerArc, p.1 ∈ cornerCurve := fun p hp => hp.1
  have hU : ∀ p ∈ cornerStart, p.1 ∈ cornerCurve := fun p hp => by
    simp [cornerCurve, hp.1, hp.2.1]
  have hV : ∀ p ∈ cornerEnd, p.1 ∈ cornerCurve := fun p hp => by
    simp [cornerCurve, hp.1, hp.2.1]
  refine ⟨⟨r₁ ∘ ψ, f, hφ, hf, ?_, funext fun l => ?_⟩,
    Subtype.ext (Prod.ext ?_ (funext fun l => ?_))⟩
  · rw [StatedTangle.boundaryPart_fst, hB, himg hA, preimage_image_eq _ h₁.injective_prodMap]
  · rw [StatedTangle.boundaryPart_snd, he, preimage_addEnds, himg hU, himg hV,
      preimage_image_eq _ h₁.injective_prodMap, preimage_image_eq _ h₁.injective_prodMap]
    rfl
  · rw [StatedTangle.boundaryPart_fst, hB, himg hA,
      preimage_prodMap_image_of_disjoint hd.symm]
    rfl
  · rw [StatedTangle.boundaryPart_snd, he, preimage_addEnds, himg hU, himg hV,
      preimage_prodMap_image_of_disjoint hd.symm, preimage_prodMap_image_of_disjoint hd.symm]
    simp [addEnds, StatedTangle.empty]

omit [FiniteDimensional ℝ E] in
/-- **A corner arc with the states `-`, `+` of a surface with two complementary summands lies
over one of them**, where it is one; its part over the other one is empty. -/
theorem StatedTangle.IsCornerArc.boundaryPart_cases (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hc : IsCompl (range j₁) (range j₂))
    {T : StatedSurfaceTangle I S} (hT : T.IsCornerArc o (-1) 1) :
    ((T.boundaryPart h₁).IsCornerArc o₁ (-1) 1 ∧ T.boundaryPart h₂ = StatedTangle.empty I _ ℤˣ) ∨
      ((T.boundaryPart h₂).IsCornerArc o₂ (-1) 1 ∧
        T.boundaryPart h₁ = StatedTangle.empty I _ ℤˣ) := by
  obtain ⟨ψ, f, hψ, hf, hB, he⟩ := hT
  rcases mem_range_or_of_isCompl hc (ψ (pt (1 / 4) 0 (by norm_num))) with ⟨h0, -⟩ | ⟨h0, -⟩
  exacts [Or.inl (h₁.boundaryPart_of_isCornerArc h₂ hc.disjoint hψ hf hB he h0),
    Or.inr (h₂.boundaryPart_of_isCornerArc h₁ hc.disjoint.symm hψ hf hB he h0)]

omit [FiniteDimensional ℝ E] in
/-- The part over a summand of a stack is the stack of the parts. -/
theorem StatedTangle.boundaryPart_stack (h : IsSummand o₁ o j₁ r₁)
    (T T' : StatedSurfaceTangle I S) :
    (T.stack T').boundaryPart h = (T.boundaryPart h).stack (T'.boundaryPart h) := by
  have key : ∀ (g : ℝ → ℝ) (B : Set (S × ℝ)), Prod.map j₁ (id : ℝ → ℝ) ⁻¹' (Prod.map id g '' B) =
      Prod.map id g '' (Prod.map j₁ (id : ℝ → ℝ) ⁻¹' B) := by
    intro g B
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, s⟩, hy, hyx⟩
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hyx
      obtain rfl : y = j₁ x := h1
      exact ⟨(x, s), hy, rfl⟩
    · rintro ⟨⟨y, s⟩, hy, hyx⟩
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hyx
      obtain rfl : y = x := h1
      exact ⟨(j₁ y, s), hy, rfl⟩
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · exact preimage_union.trans (congrArg₂ (· ∪ ·) (key _ _) (key _ _))
  · exact preimage_union.trans (congrArg₂ (· ∪ ·) (key _ _) (key _ _))

/-! ### The tensor product -/

namespace ReducedStatedSkein

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The reduced stated skein algebra of a surface with two complementary summands is the
tensor product** of those of the summands, the class of a stated tangle going to the tensor
product of the classes of its parts. -/
theorem exists_linearEquiv_tmul_boundaryPart (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hc : IsCompl (range j₁) (range j₂)) :
    ∃ e : ReducedStatedSkein o R r ≃ₗ[R]
        ReducedStatedSkein o₁ R r ⊗[R] ReducedStatedSkein o₂ R r,
      ∀ T : StatedSurfaceTangle I S, e (ofStatedSkein o R r (StatedSkein.mk o R r T)) =
        ofStatedSkein o₁ R r (StatedSkein.mk o₁ R r (T.boundaryPart h₁)) ⊗ₜ[R]
          ofStatedSkein o₂ R r (StatedSkein.mk o₂ R r (T.boundaryPart h₂)) := by
  obtain ⟨e, he⟩ := StatedSkein.exists_linearEquiv_tmul_boundaryPart h₁ h₂ hc R r
  -- the map to the tensor product, a homomorphism of algebras
  let P : StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r →ₗ[R]
      ReducedStatedSkein o₁ R r ⊗[R] ReducedStatedSkein o₂ R r :=
    TensorProduct.map (ofStatedSkein o₁ R r).toLinearMap (ofStatedSkein o₂ R r).toLinearMap
  let L := P ∘ₗ e.toLinearMap
  have hL : ∀ T : StatedSurfaceTangle I S, L (StatedSkein.mk o R r T) =
      ofStatedSkein o₁ R r (StatedSkein.mk o₁ R r (T.boundaryPart h₁)) ⊗ₜ[R]
        ofStatedSkein o₂ R r (StatedSkein.mk o₂ R r (T.boundaryPart h₂)) := fun T => by
    change P (e (StatedSkein.mk o R r T)) = _
    rw [he]
    rfl
  have hstack : ∀ (T T' : StatedSurfaceTangle I S),
      (T.stack T').boundaryPart h₁ = (T.boundaryPart h₁).stack (T'.boundaryPart h₁) ∧
      (T.stack T').boundaryPart h₂ = (T.boundaryPart h₂).stack (T'.boundaryPart h₂) :=
    fun T T' => ⟨StatedTangle.boundaryPart_stack h₁ T T', StatedTangle.boundaryPart_stack h₂ T T'⟩
  have hmul : ∀ x y, L (x * y) = L x * L y := by
    have hlin : ∀ T x, L (StatedSkein.mk o R r T * x) = L (StatedSkein.mk o R r T) * L x := by
      intro T x
      refine LinearMap.congr_fun (StatedSkein.linearMap_ext o R r
        (f := L ∘ₗ LinearMap.mulLeft R (StatedSkein.mk o R r T))
        (g := LinearMap.mulLeft R (L (StatedSkein.mk o R r T)) ∘ₗ L) fun T' => ?_) x
      change L (StatedSkein.mk o R r T * StatedSkein.mk o R r T') = _
      rw [StatedSkein.mk_mul_mk, hL, (hstack T T').1, (hstack T T').2,
        ← StatedSkein.mk_mul_mk, ← StatedSkein.mk_mul_mk, map_mul, map_mul]
      change _ = L (StatedSkein.mk o R r T) * L (StatedSkein.mk o R r T')
      rw [hL, hL, Algebra.TensorProduct.tmul_mul_tmul]
    intro x y
    exact LinearMap.congr_fun (StatedSkein.linearMap_ext o R r
      (f := L ∘ₗ LinearMap.mulRight R y) (g := LinearMap.mulRight R (L y) ∘ₗ L)
      fun T => hlin T y) x
  have hone : L 1 = 1 := by
    rw [StatedSkein.one_def, hL, Algebra.TensorProduct.one_def]
    congr 1
  obtain ⟨F, hF⟩ := exists_algHom_comp_eq (AlgHom.ofLinearMap L hone hmul) fun T hT => by
    change L (StatedSkein.mk o R r T) = 0
    rw [hL]
    rcases hT.boundaryPart_cases h₁ h₂ hc with ⟨hb, -⟩ | ⟨hb, -⟩
    · rw [(ofStatedSkein_eq_zero_iff _).2 (TwoSidedIdeal.subset_span ⟨_, hb.isBadArc, rfl⟩),
        TensorProduct.zero_tmul]
    · rw [(ofStatedSkein_eq_zero_iff _).2 (TwoSidedIdeal.subset_span ⟨_, hb.isBadArc, rfl⟩),
        TensorProduct.tmul_zero]
  have hFmk : ∀ T : StatedSurfaceTangle I S, F (ofStatedSkein o R r (StatedSkein.mk o R r T)) =
      ofStatedSkein o₁ R r (StatedSkein.mk o₁ R r (T.boundaryPart h₁)) ⊗ₜ[R]
        ofStatedSkein o₂ R r (StatedSkein.mk o₂ R r (T.boundaryPart h₂)) :=
    fun T => (hF _).trans (hL T)
  -- the map from the tensor product
  obtain ⟨f₁, hf₁⟩ := StatedSkein.exists_algHom_mapEmbedding R r h₁.isMarkedEmbedding_boundary
  obtain ⟨f₂, hf₂⟩ := StatedSkein.exists_algHom_mapEmbedding R r h₂.isMarkedEmbedding_boundary
  obtain ⟨G₁, hG₁⟩ := exists_algHom_comp_eq ((ofStatedSkein o R r).comp f₁) fun T hT => by
    change ofStatedSkein o R r (f₁ _) = 0
    rw [hf₁]
    exact (ofStatedSkein_eq_zero_iff _).2
      (TwoSidedIdeal.subset_span ⟨_, (h₁.isCornerArc_mapEmbedding hT).isBadArc, rfl⟩)
  obtain ⟨G₂, hG₂⟩ := exists_algHom_comp_eq ((ofStatedSkein o R r).comp f₂) fun T hT => by
    change ofStatedSkein o R r (f₂ _) = 0
    rw [hf₂]
    exact (ofStatedSkein_eq_zero_iff _).2
      (TwoSidedIdeal.subset_span ⟨_, (h₂.isCornerArc_mapEmbedding hT).isBadArc, rfl⟩)
  let G := TensorProduct.lift (((LinearMap.mul R (ReducedStatedSkein o R r)).comp
    G₁.toLinearMap).compl₂ G₂.toLinearMap)
  have hG : ∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂),
      G (ofStatedSkein o₁ R r (StatedSkein.mk o₁ R r T₁) ⊗ₜ[R]
          ofStatedSkein o₂ R r (StatedSkein.mk o₂ R r T₂)) =
        ofStatedSkein o R r (StatedSkein.mk o R r
          ((T₁.mapEmbedding h₁.isMarkedEmbedding_boundary).stack
            (T₂.mapEmbedding h₂.isMarkedEmbedding_boundary))) := fun T₁ T₂ => by
    change G₁ _ * G₂ _ = _
    rw [hG₁, hG₂, ← StatedSkein.mk_mul_mk, map_mul, ← hf₁, ← hf₂]
    rfl
  refine ⟨LinearEquiv.ofLinearMap F.toLinearMap G ?_ ?_, hFmk⟩
  · refine TensorProduct.ext' fun a b => ?_
    obtain ⟨a, rfl⟩ := ofStatedSkein_surjective a
    obtain ⟨b, rfl⟩ := ofStatedSkein_surjective b
    have h2 : ((F.toLinearMap ∘ₗ G) ∘ₗ P) = P := by
      refine TensorProduct.ext (StatedSkein.linearMap_ext o₁ R r fun T₁ =>
        StatedSkein.linearMap_ext o₂ R r fun T₂ => ?_)
      change F (G (ofStatedSkein o₁ R r _ ⊗ₜ[R] ofStatedSkein o₂ R r _)) = _
      rw [hG, hFmk, StatedTangle.boundaryPart_stack_mapEmbedding_left h₁ h₂ hc.disjoint,
        StatedTangle.boundaryPart_stack_mapEmbedding_right h₁ h₂ hc.disjoint,
        StatedSkein.mk_eq_of_isotopic (StatedTangle.stack_empty_isotopic T₁),
        StatedSkein.mk_eq_of_isotopic (StatedTangle.empty_stack_isotopic T₂)]
      rfl
    exact LinearMap.congr_fun h2 (a ⊗ₜ[R] b)
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := ofStatedSkein_surjective y
    refine LinearMap.congr_fun (StatedSkein.linearMap_ext o R r
      (f := G ∘ₗ F.toLinearMap ∘ₗ (ofStatedSkein o R r).toLinearMap)
      (g := (ofStatedSkein o R r).toLinearMap) fun T => ?_) x
    change G (F (ofStatedSkein o R r (StatedSkein.mk o R r T))) = _
    rw [hFmk, hG]
    refine congrArg (ofStatedSkein o R r) (StatedSkein.mk_eq_of_isotopic
      (StatedTangle.stack_isotopic_union_of_isClopen h₁.isClopen_range ?_ ?_ ?_))
    · rintro _ ⟨q, -, rfl⟩
      exact ⟨q.1, rfl⟩
    · rintro _ ⟨q, -, rfl⟩ hq
      exact disjoint_left.1 hc.disjoint hq ⟨q.1, rfl⟩
    · exact Prod.ext (image_preimage_prodMap_union hc T.1.1).symm
        (funext fun l => (image_preimage_prodMap_union hc (T.1.2 l)).symm)

variable {R r}

/-- **Müller's basis theorem for a surface with two complementary summands** follows from the
theorem for the summands. -/
theorem mullerBasis_basis_of_isCompl (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hc : IsCompl (range j₁) (range j₂))
    (hb₁ : LinearIndependent R
        (fun x : mullerBasis o₁ R r => (x : ReducedStatedSkein o₁ R r)) ∧
      Submodule.span R (mullerBasis o₁ R r) = ⊤)
    (hb₂ : LinearIndependent R
        (fun x : mullerBasis o₂ R r => (x : ReducedStatedSkein o₂ R r)) ∧
      Submodule.span R (mullerBasis o₂ R r) = ⊤) :
    LinearIndependent R
        (fun x : mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
      Submodule.span R (mullerBasis o R r) = ⊤ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_tmul_boundaryPart R r h₁ h₂ hc
  let b₁ := Module.Basis.mk hb₁.1 (by rw [Subtype.range_coe]; exact hb₁.2.ge)
  let b₂ := Module.Basis.mk hb₂.1 (by rw [Subtype.range_coe]; exact hb₂.2.ge)
  let b := (b₁.tensorProduct b₂).map e.symm
  have hbx : ∀ x, e (b x) = (x.1 : ReducedStatedSkein o₁ R r) ⊗ₜ[R]
      (x.2 : ReducedStatedSkein o₂ R r) := by
    rintro ⟨x₁, x₂⟩
    simp [b, b₁, b₂, Module.Basis.tensorProduct_apply]
  have hrange : range b = mullerBasis o R r := by
    ext y
    constructor
    · rintro ⟨⟨⟨_, T₁, hT₁, rfl⟩, ⟨_, T₂, hT₂, rfl⟩⟩, rfl⟩
      obtain ⟨T, hT, hT'⟩ := StatedTangle.exists_union_of_isSummand h₁ h₂ hc.disjoint T₁ T₂
      obtain ⟨e₁, e₂⟩ := StatedTangle.boundaryPart_eq_of_union h₁ h₂ hc.disjoint hT hT'
      exact ⟨T, StatedTangle.isMullerDiagram_of_boundaryPart h₁ h₂ hc (e₁ ▸ hT₁) (e₂ ▸ hT₂),
        e.injective (by rw [hbx, he, e₁, e₂])⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨(⟨_, _, hT.boundaryPart h₁, rfl⟩, ⟨_, _, hT.boundaryPart h₂, rfl⟩),
        e.injective (by rw [hbx, he])⟩
  rw [← hrange]
  exact ⟨b.linearIndependent.linearIndepOn_id, b.span_eq⟩

end ReducedStatedSkein

end Skein
