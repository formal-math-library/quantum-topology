/-
Class functions of a linearly reductive group are combinations of characters.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.ComoduleAction
import Canon.Lemmas.ClassicalLanglands.Representation.PeterWeyl
import Canon.Lemmas.Hopf.PointTranslation
import Canon.Lemmas.RingTheory.OpenOrbit
import Canon.Lemmas.SatakeCategory.DualGroup.Characters
import Mathlib.LinearAlgebra.Contraction

/-!
# Class functions

Suppose that the comodules of a reduced Hopf algebra `H` of finite type are semisimple, `k`
algebraically closed. A function invariant under conjugation by the points is a combination
of the characters of the simple comodules, by the decomposition of `H` into matrix coefficients
and Schur's lemma. Hence it vanishes as soon as it vanishes on a torus on which these characters
are linearly independent.

## Main results

* `SatakeCategory.classFunctions`: the algebra of conjugation-invariant functions.
* `SatakeCategory.mem_span_character_of_mem_classFunctions`: they are combinations of characters.
* `SatakeCategory.eq_zero_of_mem_classFunctions`: restriction to the torus is injective on them.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra CategoryTheory HopfAlgebra WithConv

universe u v w

namespace SatakeCategory

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The functions invariant under conjugation by all points. -/
def classFunctions : Subalgebra k H :=
  ⨅ g : H →ₐ[k] k, AlgHom.equalizer (pointConjugation g) (AlgHom.id k H)

/-- Membership in the class functions. -/
theorem mem_classFunctions {f : H} :
    f ∈ classFunctions k H ↔ ∀ g : H →ₐ[k] k, pointConjugation g f = f := by
  simp [classFunctions, Algebra.mem_iInf]

/-- The action of a product of points. -/
theorem act_toLinearMap_mul (M : FDComod k H) (g h : WithConv (H →ₐ[k] k)) :
    FDComod.act (g * h).ofConv.toLinearMap M =
      FDComod.act g.ofConv.toLinearMap M ∘ₗ FDComod.act h.ofConv.toLinearMap M := by
  change M.toRightComodule.convAction (toConv (g * h).ofConv.toLinearMap) =
    M.toRightComodule.convAction (toConv g.ofConv.toLinearMap) *
      M.toRightComodule.convAction (toConv h.ofConv.toLinearMap)
  rw [← map_mul, AlgHom.toLinearMap_convMul]

/-- Conjugation of a matrix coefficient. -/
theorem pointConjugation_coeffMap [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]
    (g : H →ₐ[k] k) (M : FDComod k H) (ξ : M →ₗ[k] k) (v : M) :
    pointConjugation g (FDComod.coeffMap M ξ v) =
      FDComod.coeffMap M (ξ ∘ₗ FDComod.act g.toLinearMap M)
        (FDComod.act (pointInv g).toLinearMap M v) := by
  refine sub_eq_zero.1 (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun h => ?_)
  rw [map_sub, sub_eq_zero]
  have hconj : h (pointConjugation g (FDComod.coeffMap M ξ v)) =
      (toConv g * toConv h * toConv (pointInv g)).ofConv (FDComod.coeffMap M ξ v) := by
    rw [pointConjugation, AlgHom.comp_apply, apply_leftShift]
    exact apply_rightShift (pointInv g) (toConv g * toConv h).ofConv _
  rw [hconj, ← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply, ← FDComod.apply_act,
    ← FDComod.apply_act, act_toLinearMap_mul, act_toLinearMap_mul]
  rfl

/-- A point and its inverse act as inverse maps. -/
theorem act_comp_act_pointInv (M : FDComod k H) (g : H →ₐ[k] k) :
    FDComod.act g.toLinearMap M ∘ₗ FDComod.act (pointInv g).toLinearMap M = LinearMap.id := by
  rw [show g.toLinearMap = (toConv g).ofConv.toLinearMap from rfl,
    show (pointInv g).toLinearMap = ((toConv g)⁻¹).ofConv.toLinearMap from rfl,
    ← act_toLinearMap_mul, mul_inv_cancel]
  exact FDComod.act_counit M

/-- A map that commutes with all points commutes with all linear forms. -/
theorem act_comm_of_forall_point [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]
    {M : FDComod k H} (f : M →ₗ[k] M)
    (hf : ∀ g : H →ₐ[k] k, f ∘ₗ FDComod.act g.toLinearMap M = FDComod.act g.toLinearMap M ∘ₗ f)
    (φ : H →ₗ[k] k) : f ∘ₗ FDComod.act φ M = FDComod.act φ M ∘ₗ f := by
  refine LinearMap.ext fun v => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1
    fun ξ => ?_)
  rw [map_sub, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply,
    FDComod.apply_act, FDComod.apply_act]
  refine congrArg φ (sub_eq_zero.1 (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g => ?_))
  rw [map_sub, sub_eq_zero, ← AlgHom.toLinearMap_apply g, ← AlgHom.toLinearMap_apply g,
    ← FDComod.apply_act, ← FDComod.apply_act]
  exact congrArg ξ (LinearMap.congr_fun (hf g) v)

/-- The contraction of a tensor that corresponds to a scalar map is a multiple of the
character. -/
theorem coeffTensor_dualTensorHomEquiv_symm (M : FDComod k H) :
    FDComod.coeffTensor M ((dualTensorHomEquiv k M M).symm LinearMap.id) = character M := by
  let b := Module.finBasis k M
  have h : (dualTensorHomEquiv k M M).symm LinearMap.id = ∑ i, b.coord i ⊗ₜ[k] b i := by
    rw [LinearEquiv.symm_apply_eq, map_sum]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp only [dualTensorHomEquiv, LinearEquiv.ofBijective_apply, dualTensorHom_apply, Module.Basis.coord_apply]
    exact (b.sum_repr v).symm
  rw [h, map_sum]
  rfl

variable {ι : Type*} (W : ι → FDComod k H) [∀ j, Simple (W j)]

/-- Class functions are combinations of the characters of the simple comodules. -/
theorem mem_span_character_of_mem_classFunctions [IsAlgClosed k] [Algebra.FiniteType k H]
    [IsReduced H] (hW : ∀ i j, Nonempty (W i ≅ W j) → i = j)
    (hall : ∀ Z : FDComod k H, Simple Z → ∃ j, Nonempty (Z ≅ W j))
    (hss : ∀ N : FDComod k H, FDComod.IsActSemisimple N) {f : H}
    (hf : f ∈ classFunctions k H) :
    f ∈ Submodule.span k (Set.range fun j => character (W j)) := by
  classical
  have hbij := FDComod.bijective_coeffTensor_directSum W hW hall hss
    (FDComod.exists_mem_coeffSpan (k := k))
  obtain ⟨x, rfl⟩ := hbij.2 f
  let T := DirectSum.toModule k ι H fun j => FDComod.coeffTensor (W j)
  let conj : (H →ₐ[k] k) → ∀ j, Module.Dual k (W j) ⊗[k] W j →ₗ[k]
      Module.Dual k (W j) ⊗[k] W j := fun g j =>
    TensorProduct.map (FDComod.act g.toLinearMap (W j)).dualMap
      (FDComod.act (pointInv g).toLinearMap (W j))
  have hinv : ∀ (g : H →ₐ[k] k) j, conj g j (x j) = x j := by
    intro g j
    have hT : ∀ y, pointConjugation g (T y) = T (DFinsupp.mapRange.linearMap (conj g) y) := by
      intro y
      induction y using DirectSum.induction_on with
      | zero => simp [T]
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
      | of j t =>
        rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
        change pointConjugation g (FDComod.coeffTensor (W j) t) =
          T (DFinsupp.mapRange.linearMap (conj g) (DFinsupp.single j t))
        rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]
        change _ = T (DirectSum.lof k ι _ j (conj g j t))
        rw [DirectSum.toModule_lof]
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul ξ v => exact pointConjugation_coeffMap g (W j) ξ v
    have h := hbij.1 ((hT x).symm.trans (mem_classFunctions.1 hf g))
    exact DFunLike.congr_fun h j
  have hX : ∀ j, ∃ c : k, x j = c • (dualTensorHomEquiv k (W j) (W j)).symm LinearMap.id := by
    intro j
    set X := dualTensorHomEquiv k (W j) (W j) (x j) with hXdef
    have hconj : ∀ g : H →ₐ[k] k, FDComod.act (pointInv g).toLinearMap (W j) ∘ₗ X ∘ₗ
        FDComod.act g.toLinearMap (W j) = X := by
      intro g
      have key : ∀ t, dualTensorHomEquiv k (W j) (W j) (conj g j t) =
          FDComod.act (pointInv g).toLinearMap (W j) ∘ₗ dualTensorHomEquiv k (W j) (W j) t ∘ₗ
            FDComod.act g.toLinearMap (W j) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb =>
          rw [map_add, map_add, ha, hb, map_add, LinearMap.add_comp, LinearMap.comp_add]
        | tmul ξ v =>
          refine LinearMap.ext fun w => ?_
          simp [conj, dualTensorHomEquiv, LinearEquiv.ofBijective_apply, dualTensorHom_apply]
      rw [hXdef, ← key, hinv]
    have hcomm : ∀ g : H →ₐ[k] k, X ∘ₗ FDComod.act g.toLinearMap (W j) =
        FDComod.act g.toLinearMap (W j) ∘ₗ X := fun g => by
      conv_rhs => rw [← hconj g]
      rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, act_comp_act_pointInv,
        LinearMap.id_comp]
    obtain ⟨c, hc⟩ := FDComod.exists_eq_smul_of_simple (W j)
      (FDComod.actLinearMap X (act_comm_of_forall_point X hcomm))
    refine ⟨c, ?_⟩
    rw [← map_smul, LinearEquiv.eq_symm_apply]
    exact LinearMap.ext hc
  choose c hc using hX
  change T x ∈ _
  rw [← DFinsupp.sum_single (f := x), DFinsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  change T (DirectSum.lof k ι _ j (x j)) ∈ _
  rw [DirectSum.toModule_lof, hc j, map_smul, coeffTensor_dualTensorHomEquiv_symm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- A class function that vanishes on a torus on which the irreducible characters are linearly
independent is zero. -/
theorem eq_zero_of_mem_classFunctions [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]
    {X : Type w} [AddCommMonoid X] (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (hW : ∀ i j, Nonempty (W i ≅ W j) → i = j)
    (hall : ∀ Z : FDComod k H, Simple Z → ∃ j, Nonempty (Z ≅ W j))
    (hss : ∀ N : FDComod k H, FDComod.IsActSemisimple N)
    (hind : LinearIndependent k fun j => φ (character (W j))) {f : H}
    (hf : f ∈ classFunctions k H) (h0 : φ f = 0) : f = 0 := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (mem_span_character_of_mem_classFunctions W hW hall hss hf)
  have hc : c = 0 := linearIndependent_iff.1 hind c (by
    rw [Finsupp.linearCombination_apply]
    simpa [Finsupp.sum, map_sum, map_smul] using h0)
  simp [hc]

end SatakeCategory
