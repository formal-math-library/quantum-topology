/-
Indecomposable tilting modules of singular highest weight have dimension zero.
-/
import Canon.Lemmas.Tilting.Character.WeylFiltration
import Canon.Lemmas.Tilting.FusionRules.Negligible
import Canon.Lemmas.Tilting.General.RadicalNegligible
import Canon.Lemmas.Tilting.Linkage.Principle

/-!
# Tilting modules of singular highest weight

Let `C` be a Cartan datum of finite type, `ζ = s ^ D` a unit of a field of characteristic zero
and `ℓ` the order of `ζ ^ 2`.  A weight `x` is singular when Weyl's product
`∏ β > 0, (ζ ^ (β, x + ρ) - ζ ^ (-(β, x + ρ)))` vanishes, that is, when `ℓ` divides
`(β, x + ρ)` for a positive root `β` (`CartanDatum.qWeylProduct_ne_zero_iff`): `x + ρ` lies on a
wall of the linkage relation at `ℓ`.

* `Tilting.trace_K_neg_twoRho_eq_zero_of_qWeylProduct_eq_zero`: on an indecomposable tilting
  module of singular highest weight the trace of `K_{-2ρ}` is zero, provided that Weyl's product
  at `ρ` is not zero.  The Weyl factors of the module are linked to its highest weight, Weyl's
  product is alternating along the linkage relation, and the trace of `K_{-2ρ}` on a Weyl module
  is the quotient of Weyl's products at its highest weight and at `0`.
* `Tilting.dim_eq_zero_of_qWeylProduct_eq_zero`: the dimension of such a module in the pivotal
  category of the tilting modules is zero.
* `Tilting.id_mem_negligible_of_qWeylProduct_eq_zero`: over an algebraically closed field its
  identity is a negligible morphism.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- On an indecomposable tilting module whose highest weight `x` is singular, Weyl's product at
`x + ρ` being zero, the trace of `K_{-2ρ}` is zero, provided that Weyl's product at `ρ` is not
zero. -/
theorem trace_K_neg_twoRho_eq_zero_of_qWeylProduct_eq_zero (hC : C.IsFiniteType) {x : I → ℤ}
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (h : IsIndecomposableTilting C (s ^ C.index) x M)
    (hx : C.qWeylProduct (s ^ C.index) (x + C.rho) = 0)
    (hρ : C.qWeylProduct (s ^ C.index) C.rho ≠ 0) :
    LinearMap.trace k M.V
      (M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) (-C.twoRho))) = 0 := by
  obtain ⟨n, y, hy, hch⟩ := exists_character_eq_sum_of_hasFiltration C (s ^ C.index) hC
    (fun y => C.IsDominant y ∧ C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x y)
    (fun y hy => hy.1) M h.1.1
    (hasFiltration_weylModule_isLinkedAt_of_isIndecomposableTilting C s hC h)
  have hq := trace_K_neg_twoRho_mul_qWeylProduct_of_character_eq_sum C (s ^ C.index) hC M.ρ
    h.1.1 y hch
  have h0 : ∀ j, C.qWeylProduct (s ^ C.index) (y j + C.rho) = 0 := by
    intro j
    obtain ⟨w, hw, c, hc, hwc⟩ := (hy j).2
    rw [hwc, C.qWeylProduct_apply_add_toWeight (s ^ C.index) hC hw hc, hx, mul_zero]
  rw [Finset.sum_eq_zero fun j _ => h0 j] at hq
  exact (mul_eq_zero.mp hq).resolve_right hρ

variable [Fact C.IsFiniteType]
  [Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ)]
  [(isTilting C (s ^ C.index)).IsMonoidal]

/-- The dimension, in the pivotal category of the tilting modules, of an indecomposable tilting
module whose highest weight `x` is singular is zero, provided that Weyl's product at `ρ` is not
zero. -/
theorem dim_eq_zero_of_qWeylProduct_eq_zero {x : I → ℤ}
    {T : (isTilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj)
    (hx : C.qWeylProduct (s ^ C.index) (x + C.rho) = 0)
    (hρ : C.qWeylProduct (s ^ C.index) C.rho ≠ 0) :
    PivotalCategoryB.dim T = 0 := by
  have htr := trace_K_neg_twoRho_eq_zero_of_qWeylProduct_eq_zero C s Fact.out hT hx hρ
  rw [PivotalCategoryB.dim,
    RestrictedUq.leftTrace_eq_smul C (s ^ C.index) (isTilting C (s ^ C.index))]
  have h1 : Hopf.quantumTraceB T.obj.ρ
      (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) (-C.twoRho)) (𝟙 T : T ⟶ T).hom.1 =
      LinearMap.trace k T.obj.V
        (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) (-C.twoRho))) :=
    congrArg _ (LinearMap.comp_id _)
  rw [h1, htr, zero_smul]

/-- Over an algebraically closed field, the identity of an indecomposable tilting module whose
highest weight `x` is singular is a negligible morphism of the category of tilting modules,
provided that Weyl's product at `ρ` is not zero. -/
theorem id_mem_negligible_of_qWeylProduct_eq_zero [IsAlgClosed k]
    [IsSpherical (isTilting C (s ^ C.index)).FullSubcategory] {x : I → ℤ}
    {T : (isTilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj)
    (hx : C.qWeylProduct (s ^ C.index) (x + C.rho) = 0)
    (hρ : C.qWeylProduct (s ^ C.index) C.rho ≠ 0) :
    𝟙 T ∈ (TensorIdeal.negligible k (isTilting C (s ^ C.index)).FullSubcategory).hom T T :=
  (id_mem_negligible_iff_dim_eq_zero C (s ^ C.index) hT).2
    (dim_eq_zero_of_qWeylProduct_eq_zero C s hT hx hρ)

end Tilting
