/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.UpperWall
import Canon.Lemmas.Tilting.Fusion.AlcoveCriterion
import Canon.Lemmas.Tilting.Negligible.Summand
import Canon.Lemmas.Tilting.Spine.E8
import Canon.Lemmas.Tilting.Spine.Walk

/-!
# The alcove criterion for the dimension of an indecomposable tilting module

Let `C` be the Cartan datum of a simple Lie algebra, `ζ` a unit of an algebraically closed field
of characteristic zero and `ℓ` the order of `ζ ^ 2`, and suppose that the Weyl alcove at `ℓ`
contains the weight `0`.  Both cases of the alcove are covered: it is bounded by the highest
root at `ℓ / d` if the lacing number `d` divides `ℓ`, and by the highest short root at `ℓ`
otherwise; that it contains `0` says that `ℓ / d` is at least the dual Coxeter number,
respectively that `ℓ` is at least the Coxeter number.

* `Tilting.id_mem_negligible_of_not_mem_alcove`: the identity of an indecomposable tilting
  module whose highest weight is dominant and outside the alcove is a negligible morphism.
* `Tilting.dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove`: over the complex numbers, an
  indecomposable tilting module of dominant highest weight `x` has nonzero dimension exactly
  when `x` lies in the alcove, and outside the alcove all its endomorphisms have trace zero.

Outside the alcove there are two cases.  Either the upper wall of the alcove carries a dominant
weight; then a module whose highest weight `x` has `x + ρ` on no wall is a direct summand of a
tensor product with a module whose highest weight lies on a wall
(`Tilting.exists_iso_prod_tensorObj_of_not_mem_alcove`), and on the walls Weyl's product
vanishes.  Or the datum is of type `E₈` and `ℓ = 30`, the Coxeter number: then the alcove is
`{0}`, its upper wall carries no weight, and the modules of the fundamental weights are treated
one by one (`Tilting.id_mem_negligible_of_cartan_eq_E₈`).
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I)

section Field

variable [DecidableEq I] {k : Type u} [Field k] [Algebra ℚ k] [IsAlgClosed k] (s : kˣ)
  [Fact C.IsFiniteType]
  [Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ)]
  [(isTilting C (s ^ C.index)).IsMonoidal]
  [IsSpherical (isTilting C (s ^ C.index)).FullSubcategory]

/-- **Outside the alcove the identity is negligible.**  Let `C` be the Cartan datum of a simple
Lie algebra and `ζ = s ^ D` a unit of an algebraically closed field of characteristic zero such
that the Weyl alcove at the order `ℓ` of `ζ ^ 2` contains `0`.  Then the identity of an
indecomposable tilting module of dominant highest weight `x` outside the alcove is a negligible
morphism of the tilting modules.  Either the upper wall of the alcove carries a dominant weight,
and the walk over the alcoves applies, or the datum is of type `E₈` and `ℓ = 30`, where the
alcove is `{0}`. -/
theorem id_mem_negligible_of_not_mem_alcove (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf ((s ^ C.index) ^ 2))) {x : I → ℤ}
    (hx : C.IsDominant x) (hxa : x ∉ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : (isTilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    𝟙 T ∈ (TensorIdeal.negligible k (isTilting C (s ^ C.index)).FullSubcategory).hom T T := by
  rcases hC.exists_isDominant_upperWall_or_E₈_of_zero_mem_alcove h0 with
    ⟨y, hy, hyw⟩ | ⟨⟨e, he⟩, h30⟩
  · exact id_mem_negligible_of_not_mem_alcove_of C s hC h0
      (fun hx hreg hxa _ hT =>
        exists_iso_prod_tensorObj_of_not_mem_alcove C s hC h0 hy hyw hx hreg hxa hT)
      hx hxa hT
  · exact id_mem_negligible_of_cartan_eq_E₈ C s hC e he h30 (fun h : x = 0 => hxa (h ▸ h0)) hT

end Field

/-- **The alcove criterion.**  Let `C` be the Cartan datum of a simple Lie algebra and `ζ` a
complex unit such that the Weyl alcove at the order `ℓ` of `ζ ^ 2` contains `0`.  Then an
indecomposable tilting module of dominant highest weight `x` has nonzero dimension, in the
pivotal category of the tilting modules, exactly when `x` lies in the alcove; and when `x` lies
outside, the identity of the module is negligible and all its endomorphisms have left and right
trace zero. -/
theorem dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove (hC : C.IsSimple) (ζ : ℂˣ)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2)))
    [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
    [(isTilting C ζ).IsMonoidal] {x : I → ℤ} (hx : C.IsDominant x)
    (T : (isTilting C ζ).FullSubcategory) (hT : IsIndecomposableTilting C ζ x T.obj) :
    (PivotalCategoryB.dim T ≠ 0 ↔ x ∈ C.alcove (orderOf (ζ ^ 2))) ∧
      (x ∉ C.alcove (orderOf (ζ ^ 2)) →
        𝟙 T ∈ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).hom T T ∧
        ∀ f : T ⟶ T, PivotalCategoryB.leftTrace f = 0 ∧
          PivotalCategoryB.rightTrace f = 0) := by
  classical
  obtain ⟨s, rfl⟩ := exists_zpow_index_eq C hC.1 ζ
  have hS := isSpherical_isTilting C (s ^ C.index)
  have hneg : x ∉ C.alcove (orderOf ((s ^ C.index) ^ 2)) →
      𝟙 T ∈ (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).hom T T :=
    fun hxa => id_mem_negligible_of_not_mem_alcove C s hC h0 hx hxa hT
  refine ⟨⟨fun hdim => ?_, fun hxa => dim_ne_zero_of_mem_alcove C s hC hxa hT⟩, fun hxa =>
    ⟨hneg hxa, leftTrace_eq_zero_and_rightTrace_eq_zero_of_id_mem_negligible C (s ^ C.index)
      (hneg hxa)⟩⟩
  by_contra hxa
  exact hdim ((id_mem_negligible_iff_dim_eq_zero C (s ^ C.index) hT).1 (hneg hxa))

end Tilting
