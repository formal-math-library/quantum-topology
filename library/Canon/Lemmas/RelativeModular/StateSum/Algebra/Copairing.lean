/-
Dual vectors of the coloured triangles.
-/
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Vectors
import Canon.Lemmas.TensorCat.Ambidexterity.EdgeReversal
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Dual vectors of coloured triangles

The spaces of two opposite triangles have dual bases for the pairing. Their contraction is one
tensor, independent of the bases: it is unchanged by a change of the first vertex and by the
exchange of the two triangles.

## Main results

* `RelativeModular.copairing_turn`, `RelativeModular.copairing_swap`.
* `RelativeModular.triangleRank_turn`, `RelativeModular.triangleRank_swap`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory StringDiagram
open scoped TensorProduct

universe w₁ w v u

/-- Two dual families that expand each other have the same tensor. -/
theorem TensorProduct.sum_tmul_eq_of_dual {k V ι κ : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] [Fintype ι] [Fintype κ] (P : V →ₗ[k] V →ₗ[k] k) {u v : ι → V} {u' v' : κ → V}
    (hu : ∀ s, u' s = ∑ r, P (u' s) (v r) • u r) (hv : ∀ r, v r = ∑ s, P (u' s) (v r) • v' s) :
    ∑ s, u' s ⊗ₜ[k] v' s = ∑ r, u r ⊗ₜ[k] v r := by
  calc ∑ s, u' s ⊗ₜ[k] v' s = ∑ r, ∑ s, u r ⊗ₜ[k] (P (u' s) (v r) • v' s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv_lhs => rw [hu s, TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun r _ => TensorProduct.smul_tmul _ _ _
    _ = _ := Finset.sum_congr rfl fun r _ => by rw [← TensorProduct.tmul_sum, ← hv r]

namespace FurtherTheory.IsTrivalentAmbidextrous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}
  {h : IsTrivalentAmbidextrous k A d}

/-- Dual bases have as many vectors as the dimension of the dual space. -/
theorem DualBases.card_eq_finrank_out {U P : C} {hU : A U} (D : h.DualBases hU P) :
    D.card = Module.finrank k (P ⟶ U) := by
  have hli : LinearIndependent k D.out := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have h1 := congrArg (fun y => h.value hU (D.into r ≫ y)) hg
    simpa [Preadditive.comp_sum, Linear.comp_smul, D.value_comp] using h1
  have hsp : ⊤ ≤ Submodule.span k (Set.range D.out) := by
    intro g _
    rw [D.expand_out g]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

end FurtherTheory.IsTrivalentAmbidextrous

namespace RelativeModular

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

attribute [local instance] leftDualPairing GenericEnd.pairing GenericEnd.pairing'

variable (hC : IsAmbidextrousSpherical k 𝒞 X d)

include hC in
/-- The spaces of any three generic ends have dual bases. -/
theorem nonempty_dualBases (x y z : GenericEnd k 𝒞 X) :
    Nonempty (hC.isTrivalentAmbidextrous.DualBases (y.flip.isGenericSimple_obj hC)
      (x.obj ⊗ z.obj)) := by
  have hy := y.flip.mem_deg hC
  have hP := hC.grading.tensor_mem (x.mem_deg hC) (z.mem_deg hC)
  have hA := y.flip.isGenericSimple_obj hC
  by_cases hg : y.flip.deg = x.deg + z.deg
  · obtain ⟨n, T, a, b, hT, hab⟩ := hC.splitsThrough (hg ▸ y.flip.deg_notMem hC) hP
    have hz : ∀ U V, IsGenericSimple k 𝒞 X U → IsGenericSimple k 𝒞 X V → IsEmpty (U ≅ V) →
        ∀ f : U ⟶ V, f = 0 := fun U V hU hV he f => by
      by_contra hf
      have := hC.isIso_of_ne_zero hU hV f hf
      exact he.false (asIso f)
    have hp := hC.isTrivalentAmbidextrous.isPerfPair_pairing hz hC.dim_ne_zero hT b a hab hA
    have : FiniteDimensional k (y.flip.obj ⟶ x.obj ⊗ z.obj) := by
      have := fun i => hC.isTrivalentAmbidextrous.finiteDimensional_hom hz hA (hT i)
      refine FiniteDimensional.of_injective
        (LinearMap.pi fun i => Linear.rightComp k y.flip.obj (a i)) fun g g' hgg => ?_
      rw [← Category.comp_id g, ← Category.comp_id g', ← hab]
      simp only [Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun t _ => by
        rw [← Category.assoc, show g ≫ a t = g' ≫ a t from congrFun hgg t, Category.assoc]
    exact FurtherTheory.IsTrivalentAmbidextrous.exists_dualBases _ hA hp
  · exact ⟨{ card := 0
             into := Fin.elim0
             out := Fin.elim0
             value_comp := fun r => r.elim0
             expand_into := fun g => by simp [hC.grading.eq_zero_of_ne hy hP hg g]
             expand_out := fun f => by simp [hC.grading.eq_zero_of_ne hP hy (Ne.symm hg) f] }⟩

/-- A choice of dual bases for three generic ends. -/
noncomputable def triangleBases (x y z : GenericEnd k 𝒞 X) :
    hC.isTrivalentAmbidextrous.DualBases (y.flip.isGenericSimple_obj hC) (x.obj ⊗ z.obj) :=
  (nonempty_dualBases hC x y z).some

/-- The number of dual vectors. -/
noncomputable def triangleRank (x y z : GenericEnd k 𝒞 X) : ℕ :=
  (triangleBases hC x y z).card

/-- The dual vectors of a triangle. -/
noncomputable def triangleVec (x y z : GenericEnd k 𝒞 X) (r : Fin (triangleRank hC x y z)) :
    TriangleVectors k 𝒞 X :=
  singleTriangle x y z ((splitEquiv k y.flip.obj).symm ((triangleBases hC x y z).into r))

/-- The dual vectors of the opposite triangle. -/
noncomputable def triangleCovec (x y z : GenericEnd k 𝒞 X) (r : Fin (triangleRank hC x y z)) :
    TriangleVectors k 𝒞 X :=
  singleTriangle z.flip y.flip x.flip
    ((mergeEquiv k (X := x.obj) (Z := z.obj)).symm ((triangleBases hC x y z).out r))

omit hC in
/-- A family of vectors that vanishes away from one coloured triangle. -/
def IsAtTriangle (x y z : GenericEnd k 𝒞 X) (v : TriangleVectors k 𝒞 X) : Prop :=
  ∀ a b c, ¬(a = x ∧ b = y ∧ c = z) → v a b c = 0

omit hC [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] [AddCommGroup G] in
/-- A vector at one triangle is there. -/
theorem isAtTriangle_single {x y z : GenericEnd k 𝒞 X} (φ : TriangleVector x y z) :
    IsAtTriangle x y z (singleTriangle x y z φ) :=
  fun _ _ _ h => singleTriangle_of_ne φ h

omit hC [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] [AddCommGroup G] in
/-- A family at one triangle is given by its vector there. -/
theorem IsAtTriangle.eq_single {x y z : GenericEnd k 𝒞 X} {v : TriangleVectors k 𝒞 X}
    (hv : IsAtTriangle x y z v) : v = singleTriangle x y z (v x y z) := by
  funext a b c
  by_cases h : a = x ∧ b = y ∧ c = z
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [singleTriangle_self]
  · rw [hv a b c h, singleTriangle_of_ne _ h]

/-- The dual vectors are dual. -/
theorem trianglePairing_vec (x y z : GenericEnd k 𝒞 X) (r s : Fin (triangleRank hC x y z)) :
    trianglePairing hC x y z (triangleVec hC x y z r) (triangleCovec hC x y z s) =
      if r = s then 1 else 0 := by
  rw [trianglePairing_apply, triangleVec, triangleCovec, singleTriangle_self, singleTriangle_self,
    ← hC.isTrivalentAmbidextrous.value_eq_mul_endScalar (y.flip.isGenericSimple_obj hC)]
  rw [show Pivotal.splitLast y.flip.obj ((splitEquiv k y.flip.obj).symm _) = _ from
    (splitEquiv k y.flip.obj).apply_symm_apply _, LinearEquiv.apply_symm_apply]
  exact (triangleBases hC x y z).value_comp r s

/-- The expansion of a family at a triangle. -/
theorem IsAtTriangle.expand {x y z : GenericEnd k 𝒞 X} {u : TriangleVectors k 𝒞 X}
    (hu : IsAtTriangle x y z u) :
    u = ∑ r, trianglePairing hC x y z u (triangleCovec hC x y z r) •
      triangleVec hC x y z r := by
  simp only [triangleVec, ← map_smul, ← map_sum]
  conv_lhs => rw [hu.eq_single]
  congr 1
  apply (splitEquiv k y.flip.obj).injective
  simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, trianglePairing_apply,
    triangleCovec, singleTriangle_self,
    ← hC.isTrivalentAmbidextrous.value_eq_mul_endScalar (y.flip.isGenericSimple_obj hC)]
  exact (triangleBases hC x y z).expand_into _

/-- The expansion of a family at the opposite triangle. -/
theorem IsAtTriangle.expand_flip {x y z : GenericEnd k 𝒞 X} {v : TriangleVectors k 𝒞 X}
    (hv : IsAtTriangle z.flip y.flip x.flip v) :
    v = ∑ r, trianglePairing hC x y z (triangleVec hC x y z r) v •
      triangleCovec hC x y z r := by
  simp only [triangleCovec, ← map_smul, ← map_sum]
  conv_lhs => rw [hv.eq_single]
  congr 1
  apply (mergeEquiv k (X := x.obj) (Z := z.obj)).injective
  simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, trianglePairing_apply,
    triangleVec, singleTriangle_self,
    ← hC.isTrivalentAmbidextrous.value_eq_mul_endScalar (y.flip.isGenericSimple_obj hC)]
  refine ((triangleBases hC x y z).expand_out _).trans (Finset.sum_congr rfl fun r _ => ?_)
  congr 2
  exact congrArg (· ≫ _) ((splitEquiv k y.flip.obj).apply_symm_apply _).symm

/-- The pairing sees only the spans of the dual vectors. -/
theorem trianglePairing_expand (x y z : GenericEnd k 𝒞 X) (u v : TriangleVectors k 𝒞 X) :
    ∑ r, trianglePairing hC x y z u (triangleCovec hC x y z r) *
      trianglePairing hC x y z (triangleVec hC x y z r) v = trianglePairing hC x y z u v := by
  have h : ∀ u' v', trianglePairing hC x y z (singleTriangle x y z (u' x y z)) v' =
      trianglePairing hC x y z u' v' := fun u' v' => by
    simp only [trianglePairing_apply, singleTriangle_self]
  conv_rhs => rw [← h, (isAtTriangle_single (u x y z)).expand hC]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, h]

omit hC [AddCommGroup G] in
/-- The change of the first vertex moves families at a triangle. -/
theorem IsAtTriangle.turn {x y z : GenericEnd k 𝒞 X} {v : TriangleVectors k 𝒞 X}
    (hv : IsAtTriangle x y z v) : IsAtTriangle y z x (turnTriangles k 𝒞 X v) := by
  rw [hv.eq_single, turnTriangles_single]
  exact isAtTriangle_single _

omit hC [AddCommGroup G] in
/-- The change back of the first vertex moves families at a triangle. -/
theorem IsAtTriangle.turn_symm {x y z : GenericEnd k 𝒞 X} {v : TriangleVectors k 𝒞 X}
    (hv : IsAtTriangle x y z v) : IsAtTriangle z x y ((turnTriangles k 𝒞 X).symm v) := by
  rw [hv.eq_single, turnTriangles_symm_single]
  exact isAtTriangle_single _

/-- The contraction does not depend on the first vertex. -/
theorem copairing_turn (x y z : GenericEnd k 𝒞 X) :
    ∑ r, triangleVec hC y z x r ⊗ₜ[k] triangleCovec hC y z x r =
      ∑ r, turnTriangles k 𝒞 X (triangleVec hC x y z r) ⊗ₜ[k]
        (turnTriangles k 𝒞 X).symm (triangleCovec hC x y z r) := by
  refine TensorProduct.sum_tmul_eq_of_dual (trianglePairing hC y z x) (fun s => ?_) fun r => ?_
  · obtain ⟨u, hu⟩ : ∃ u, turnTriangles k 𝒞 X u = triangleVec hC y z x s :=
      ⟨_, LinearEquiv.apply_symm_apply _ _⟩
    have hu' : IsAtTriangle x y z u := by
      rw [← (turnTriangles k 𝒞 X).symm_apply_apply u, hu]
      exact (isAtTriangle_single _).turn_symm
    rw [← hu]
    conv_lhs => rw [hu'.expand hC, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, trianglePairing_turn]
  · exact ((isAtTriangle_single _).turn_symm).expand_flip hC

/-- The contraction does not depend on the side that comes first. -/
theorem copairing_swap (x y z : GenericEnd k 𝒞 X) :
    ∑ r, triangleVec hC z.flip y.flip x.flip r ⊗ₜ[k] triangleCovec hC z.flip y.flip x.flip r =
      ∑ r, triangleCovec hC x y z r ⊗ₜ[k] triangleVec hC x y z r := by
  refine TensorProduct.sum_tmul_eq_of_dual (trianglePairing hC z.flip y.flip x.flip) (fun s => ?_)
    fun r => ?_
  · simp only [trianglePairing_swap]
    exact (isAtTriangle_single _).expand_flip hC
  · refine IsAtTriangle.expand_flip hC ?_
    rw [x.flip_flip, y.flip_flip, z.flip_flip]
    exact isAtTriangle_single _

/-- The number of dual vectors is the dimension of the space. -/
theorem triangleRank_eq_finrank (x y z : GenericEnd k 𝒞 X) :
    triangleRank hC x y z = Module.finrank k (TriangleVector x y z) :=
  (triangleBases hC x y z).card_eq_finrank.trans (splitEquiv k y.flip.obj).finrank_eq.symm

/-- The number of dual vectors does not depend on the first vertex. -/
theorem triangleRank_turn (x y z : GenericEnd k 𝒞 X) :
    triangleRank hC y z x = triangleRank hC x y z := by
  rw [triangleRank_eq_finrank, triangleRank_eq_finrank]
  exact ((turnEquiv k).trans (turnEquiv k)).finrank_eq.symm

/-- The number of dual vectors is the same for the opposite triangle. -/
theorem triangleRank_swap (x y z : GenericEnd k 𝒞 X) :
    triangleRank hC z.flip y.flip x.flip = triangleRank hC x y z := by
  rw [triangleRank_eq_finrank,
    (mergeEquiv k (X := x.obj) (Z := z.obj) (Y' := y.flip.obj)).finrank_eq]
  exact (triangleBases hC x y z).card_eq_finrank_out.symm

/-- The degrees around a triangle with non-zero space add up to zero. -/
theorem deg_add_eq_zero_of_triangleRank_ne_zero {x y z : GenericEnd k 𝒞 X}
    (h : triangleRank hC x y z ≠ 0) : x.deg + y.deg + z.deg = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : y.flip.obj ⟶ x.obj ⊗ z.obj, f ≠ 0 := by
    by_contra hc
    push Not at hc
    have : Subsingleton (y.flip.obj ⟶ x.obj ⊗ z.obj) := ⟨fun a b => (hc a).trans (hc b).symm⟩
    exact h ((triangleBases hC x y z).card_eq_finrank.trans Module.finrank_zero_of_subsingleton)
  have := hC.grading.eq_of_ne_zero (y.flip.mem_deg hC)
    (hC.grading.tensor_mem (x.mem_deg hC) (z.mem_deg hC)) f hf
  rw [GenericEnd.deg_flip, neg_eq_iff_add_eq_zero] at this
  rw [← this]
  abel

end RelativeModular
