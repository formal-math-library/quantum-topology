/-
The homology of a space glued along collared seams.
-/
import Canon.Lemmas.Topology.GluedSpaceCollar
import Canon.Lemmas.SingularHomology.CoverSquareIso

/-!
# The homology of a space glued along a collared seam

If the seam of `GluedSpace a b` is collared in both pieces and is bijective on homology into the
second piece, then the first piece is bijective on homology into the glued space.

Route: the Mayer–Vietoris square of the two pieces thickened by the two-sided collar.

## Main results

* `SingularHomology.bijective_map_of_deformation`: an embedded deformation retract.
* `GluedSpace.bijective_homology_inl`: the first piece has the homology of the glued space.
-/

universe w v t

open CategoryTheory AlgebraicTopology Function Set Topology
open scoped unitInterval NNReal

namespace SingularHomology

variable {W U : Type w} [TopologicalSpace W] [TopologicalSpace U] {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R)

/-- An embedding onto a deformation retract is bijective on singular homology. -/
theorem bijective_map_of_deformation {f : C(W, U)} (hf : IsEmbedding f) (H : C(U × I, U))
    (h0 : ∀ x, H (x, 0) = x) (h1 : ∀ x, H (x, 1) ∈ range f) (hfix : ∀ w t, H (f w, t) = f w)
    (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom f)) := by
  let r : C(U, W) := ⟨fun x => hf.toHomeomorph.symm ⟨H (x, 1), h1 x⟩,
    hf.toHomeomorph.symm.continuous.comp (by fun_prop)⟩
  have hr : ∀ x, f (r x) = H (x, 1) := fun x => by
    exact congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨H (x, 1), h1 x⟩)
  let K : ContinuousMap.Homotopy (ContinuousMap.id U) (f.comp r) :=
    { toFun := fun q => H (q.2, q.1)
      continuous_toFun := by fun_prop
      map_zero_left := h0
      map_one_left := fun x => (hr x).symm }
  have hl : r.comp f = ContinuousMap.id W := ContinuousMap.ext fun w => hf.injective (by
    show f (r (f w)) = f w
    rw [hr, hfix])
  exact (singularHomologyLinearEquivOfHomotopyEquiv M k
    { toFun := f
      invFun := r
      left_inv := by rw [hl]
      right_inv := ⟨K.symm⟩ }).bijective

end SingularHomology

namespace GluedSpace

open SingularHomology

variable {A B N : Type w} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N]
  {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- If the seam is collared on both sides and bijective on homology into the second piece, then
the inclusion of the first piece into the glued space is bijective on homology. -/
theorem bijective_homology_inl {a : C(N, A)} {b : C(N, B)} (ha : IsClosedEmbedding a)
    (hb : IsClosedEmbedding b) {c₁ : C(ℝ≥0 × N, A)} {c₂ : C(ℝ≥0 × N, B)}
    (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂) (h₁ : ∀ y, c₁ (0, y) = a y)
    (h₂ : ∀ y, c₂ (0, y) = b y)
    (hbij : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom b))) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M).map
      (TopCat.ofHom (⟨inl a b, continuous_inl⟩ : C(A, GluedSpace a b)))) := by
  set bc := bicollar a b c₁ c₂ with hbc
  set A' := range (inl a b) ∪ range bc
  set B' := range (inr a b) ∪ range bc
  have hsq : IsCoverSquare (range bc) A' B' univ :=
    ⟨isOpen_inl_thickening ha.injective hb.injective hc₁.injective hc₂ h₁ h₂,
      isOpen_inr_thickening ha.injective hb.injective hc₁ hc₂.injective h₁ h₂,
      inter_thickening ha.injective hb.injective h₁, union_thickening_eq_univ⟩
  have hbce : IsOpenEmbedding bc := isOpenEmbedding_bicollar ha.injective hb.injective hc₁ hc₂ h₁ h₂
  -- the first piece in its thickening
  let fA : C(A, A') := ⟨fun x => ⟨inl a b x, Or.inl (mem_range_self x)⟩,
    continuous_inl.subtype_mk _⟩
  have hfA : ∀ j, Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) j).obj M).map
      (TopCat.ofHom fA)) := by
    obtain ⟨H, h0, h1, hfix⟩ := exists_deformation_inl ha hb hc₁.injective hc₂.isEmbedding h₁ h₂
    refine bijective_map_of_deformation M
      ((isClosedEmbedding_inl ha hb).isEmbedding.codRestrict A'
        fun x => Or.inl (mem_range_self x) : IsEmbedding fA) H h0 (fun x => ?_)
      fun x s => hfix _ s (mem_range_self x)
    obtain ⟨p, hp⟩ := h1 x
    exact ⟨p, Subtype.ext hp⟩
  -- the second piece in its thickening
  let fB : C(B, B') := ⟨fun x => ⟨inr a b x, Or.inl (mem_range_self x)⟩,
    continuous_inr.subtype_mk _⟩
  have hfB : ∀ j, Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) j).obj M).map
      (TopCat.ofHom fB)) := by
    obtain ⟨H, h0, h1, hfix⟩ := exists_deformation_inr ha hb hc₁.isEmbedding hc₂.injective h₁ h₂
    refine bijective_map_of_deformation M
      ((isClosedEmbedding_inr ha hb).isEmbedding.codRestrict B'
        fun x => Or.inl (mem_range_self x) : IsEmbedding fB) H h0 (fun x => ?_)
      fun x s => hfix _ s (mem_range_self x)
    obtain ⟨p, hp⟩ := h1 x
    exact ⟨p, Subtype.ext hp⟩
  -- the seam in the collar
  let fN : C(N, range bc) := ⟨fun y => ⟨bc (0, y), mem_range_self _⟩,
    (hbce.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hfN : ∀ j, Bijective (((singularHomologyFunctor (ModuleCat.{max w t} R) j).obj M).map
      (TopCat.ofHom fN)) := by
    let e : ℝ × N ≃ₜ range bc := hbce.isEmbedding.toHomeomorph
    refine bijective_map_of_deformation M
      (e.isEmbedding.comp (isEmbedding_prodMkRight 0) : IsEmbedding fN)
      ⟨fun q => e ((1 - (q.2 : ℝ)) * (e.symm q.1).1, (e.symm q.1).2), by fun_prop⟩
      (fun x => by simp) (fun x => ⟨(e.symm x).2, by simp; rfl⟩) fun y s => ?_
    show e ((1 - (s : ℝ)) * (e.symm (e (0, y))).1, (e.symm (e (0, y))).2) = e (0, y)
    simp
  -- the collar in the second thickening
  have hQB : ∀ j, Bijective (subspaceHomologyIncl M hsq.subset_right j) := by
    intro j
    have e : TopCat.ofHom fN ≫ subspaceInclusion hsq.subset_right =
        TopCat.ofHom b ≫ TopCat.ofHom fB := by
      ext y
      show bc (0, y) = inr a b (b y)
      rw [hbc, bicollar_zero h₁, inl_seam]
    have h := (hfB j).comp (hbij j)
    rw [← ConcreteCategory.coe_comp, ← Functor.map_comp, ← e, Functor.map_comp,
      ConcreteCategory.coe_comp, Bijective.of_comp_iff _ (hfN j)] at h
    exact h
  have hA := (hsq.bijective_incl_left_subset M hQB k).comp (hfA k)
  have hA' := (univHomologyEquiv M k).bijective.comp hA
  have e : TopCat.ofHom (⟨inl a b, continuous_inl⟩ : C(A, GluedSpace a b)) =
      TopCat.ofHom fA ≫ subspaceInclusion hsq.left_subset ≫
        (TopCat.isoOfHomeo (Homeomorph.Set.univ (GluedSpace a b))).hom := rfl
  rw [e, Functor.map_comp, Functor.map_comp, ConcreteCategory.coe_comp, ConcreteCategory.coe_comp]
  exact hA'

end GluedSpace
