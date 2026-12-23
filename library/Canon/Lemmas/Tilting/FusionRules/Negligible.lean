/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.AlcoveWalls
import Canon.Lemmas.RootSystem.WeylCharacterValue
import Canon.Lemmas.RootSystem.WeylDimensionFormula
import Canon.Lemmas.Tilting.AdditiveSpherical
import Canon.Lemmas.Tilting.Character.Filtration
import Canon.Lemmas.Tilting.Character.Trace
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.FusionRules.AlcoveMultiplicity
import Canon.Lemmas.Tilting.Linkage.Principle
import Canon.Lemmas.Tilting.Spherical

/-!
# The alternating sums of a tilting module of dimension zero

Let `C` be the Cartan datum of a simple Lie algebra and `ζ` a complex unit.  For a weight `z` of the
Weyl alcove and a tilting module `T`, the alternating sum `a_z(T) = ∑ w, sgn(w) (T : Δ(w · z))` over
the affine Weyl group at the order of `ζ` (`Published3.alternatingOrbitSum`) counts the summands of
`T` isomorphic to the indecomposable tilting module of highest weight `z`.  This file shows that it
vanishes on the modules of dimension zero whose Weyl factors are linked to one weight, such as the
indecomposable tilting modules of dimension zero.

* `Tilting.trace_K_neg_twoRho_mul_qWeylProduct_of_character_eq_sum`: the trace of `K_{-2ρ}` on
  a module whose formal character is a sum of Weyl characters `χ_{y j}`, times Weyl's product at
  `ρ`, is the sum of Weyl's products at the weights `y j + ρ`.
* `Tilting.exists_character_eq_sum_of_isIndecomposableTilting`: the formal character of an
  indecomposable tilting module is a sum of Weyl characters of dominant weights linked to its
  highest weight.
* `Tilting.alcoveMultiplicity_eq_zero_of_character_eq_sum`: if the formal character of `T` is
  a sum of Weyl characters of dominant weights linked to one weight, and the dimension of `T` in
  the pivotal category of the tilting modules is zero, then `a_z(T) = 0`.
* `Tilting.alcoveMultiplicity_eq_zero_of_dim_eq_zero`: `a_z(T) = 0` for an indecomposable
  tilting module `T` of dimension zero.

The dimension of `T` is the trace of `K_{-2ρ}`.  If no `y j` is `w · z` with `w` in the affine Weyl
group, every term of the alternating sum is zero.  Otherwise every `y j` is `u j · z` for a unique
`u j` in that group, the alternating sum is `∑ j, sgn(u j)`, and Weyl's product at `y j + ρ` is
`sgn(u j)` times the product at `z + ρ`, which is not zero: the dimension of `T` times Weyl's
product at `ρ` is `a_z(T)` times the product at `z + ρ`.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory Published3

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The trace of `K_{-2ρ}` on a finite-dimensional representation of type 1 whose formal
character is the sum of the Weyl characters of a finite family of weights `y j`, times Weyl's
product at `ρ`, is the sum of Weyl's products at the weights `y j + ρ`. -/
theorem trace_K_neg_twoRho_mul_qWeylProduct_of_character_eq_sum {k : Type*} [Field k] (ζ : kˣ)
    (hC : C.IsFiniteType) {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (hρ : RestrictedUq.IsTypeOne ρ) {n : ℕ} (y : Fin n → I → ℤ)
    (hy : RestrictedUq.character ρ = ∑ j, C.weylCharacter (y j)) :
    LinearMap.trace k V (ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ (-C.twoRho))) *
        C.qWeylProduct ζ C.rho = ∑ j, C.qWeylProduct ζ (y j + C.rho) := by
  rw [RestrictedUq.trace_K_eq_finsum ρ hρ, hy, ← C.evalWeight_apply ζ, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C.evalWeight_apply ζ, C.finsum_coeff_weylCharacter_neg_twoRho ζ hC,
    C.finsum_coeff_weylCharacter_mul_qWeylProduct ζ hC]

variable [DecidableEq I]

/-- The formal character of an indecomposable tilting module of highest weight `x` is the sum of
the Weyl characters of a finite family of dominant weights linked to `x`: the highest weights of
the factors of a filtration of the module by Weyl modules. -/
theorem exists_character_eq_sum_of_isIndecomposableTilting {k : Type u} [Field k] [Algebra ℚ k]
    (s : kˣ) (hC : C.IsFiniteType) {x : I → ℤ}
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (h : IsIndecomposableTilting C (s ^ C.index) x M) :
    ∃ (n : ℕ) (y : Fin n → I → ℤ),
      (∀ j, C.IsDominant (y j) ∧ C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x (y j)) ∧
      RestrictedUq.character M.ρ = ∑ j, C.weylCharacter (y j) :=
  exists_character_eq_sum_of_hasFiltration_of C (s ^ C.index)
    (fun y => C.IsDominant y ∧ C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x y)
    (fun _ hy => character_weylModule C (s ^ C.index) hC hy.1) M h.1.1
    (hasFiltration_weylModule_isLinkedAt_of_isIndecomposableTilting C s hC h)

variable (ζ : ℂˣ) [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [(isTilting C ζ).IsMonoidal]

/-- Let `T` be a tilting module at a complex unit `ζ` whose formal character is the sum of the Weyl
characters of a finite family of dominant weights `y j` linked to one weight `κ`.  If the dimension
of `T` in the pivotal category of the tilting modules is zero, then the alternating sum of `T` at
every weight `z` of the Weyl alcove is zero.  If some `y j` is `w · z` with `w` in the affine Weyl
group, then all are, the alternating sum at `z` is the sum of the signs of these `w`, and the
dimension of `T` is that sum times the dimension of the Weyl module of `z`, which is not zero. -/
theorem alcoveMultiplicity_eq_zero_of_character_eq_sum (hC : C.IsSimple) {z κ : I → ℤ}
    (hz : z ∈ C.alcove (orderOf (ζ ^ 2))) (T : (isTilting C ζ).FullSubcategory) {n : ℕ}
    (y : Fin n → I → ℤ)
    (hy : ∀ j, C.IsDominant (y j) ∧ C.IsLinkedAt (orderOf (ζ ^ 2)) κ (y j))
    (hch : RestrictedUq.character T.obj.ρ = ∑ j, C.weylCharacter (y j))
    (hdim : PivotalCategoryB.dim T = 0) :
    alternatingOrbitSum C (orderOf ζ)
      (C.weylMultiplicity (RestrictedUq.character T.obj.ρ)) z = 0 := by
  have hmult : C.weylMultiplicity (RestrictedUq.character T.obj.ρ) = fun x =>
      ((Finset.univ.filter fun j => y j = x).card : ℤ) := funext fun x => by
    rw [hch]
    exact C.weylMultiplicity_sum_weylCharacter hC.1 y (fun j => (hy j).1) x
  rw [hmult]
  by_cases hex : ∃ (j : Fin n) (w : RootOfUnity.affineWeylGroup C (orderOf ζ)),
      y j = C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z
  · -- every `y j` is `u j · z` for some `u j` in the affine Weyl group
    obtain ⟨j₀, w₀, h₀⟩ := hex
    have hlink (j : Fin n) : ∃ w : RootOfUnity.affineWeylGroup C (orderOf ζ),
        y j = C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) κ :=
      (RootOfUnity.isLinkedAt_iff C).1 (by rw [RootOfUnity.reducedOrder_orderOf]; exact (hy j).2)
    have hu (j : Fin n) : ∃ u : RootOfUnity.affineWeylGroup C (orderOf ζ),
        C.dotAction (u : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z = y j := by
      obtain ⟨g, hg⟩ := hlink j
      obtain ⟨g₀, hg₀⟩ := hlink j₀
      refine ⟨g * g₀⁻¹ * w₀, ?_⟩
      have h1 : w₀.1 (z + C.rho) = g₀.1 (κ + C.rho) := sub_left_injective (h₀.symm.trans hg₀)
      have h2 : g₀.1.symm (g₀.1 (κ + C.rho)) = κ + C.rho := g₀.1.symm_apply_apply _
      change g.1 (g₀.1.symm (w₀.1 (z + C.rho))) - C.rho = y j
      rw [h1, h2]
      exact hg.symm
    choose u hu using hu
    obtain rfl : (fun j => C.dotAction (u j : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z) = y := funext hu
    -- the alternating sum is the sum of the signs of the `u j`
    rw [alternatingOrbitSum_card C hC ((RootOfUnity.reducedOrder_orderOf ζ).symm ▸ hz) u]
    -- the dimension is the trace of `K_{-2ρ}`, the sum of the signs times Weyl's product at `z`
    have htr : LinearMap.trace ℂ T.obj.V
        (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) ℂ ζ (-C.twoRho))) = 0 := by
      rw [← RestrictedUq.scalarDim_eq_trace C ζ (isTilting C ζ) T, PivotalCategoryB.scalarDim,
        hdim, ← zero_smul ℂ (𝟙 (𝟙_ (isTilting C ζ).FullSubcategory)),
        TensorCat.endScalar_smul_id ℂ
          (RestrictedUq.id_tensorUnit_fullSubcategory_ne_zero C ζ (isTilting C ζ))]
    have hq := trace_K_neg_twoRho_mul_qWeylProduct_of_character_eq_sum C ζ hC.1 T.obj.ρ
      T.property.1 _ hch
    rw [htr, zero_mul, Finset.sum_congr rfl fun j _ =>
      RootOfUnity.qWeylProduct_dotAction_add_rho C ζ hC.1 (u j) z, ← Finset.sum_mul] at hq
    exact_mod_cast (mul_eq_zero.1 hq.symm).resolve_right
      (C.qWeylProduct_add_rho_ne_zero_of_mem_alcove ζ hC hz)
  · -- no `y j` is in the orbit of `z`: every term of the alternating sum is zero
    exact finsum_eq_zero_of_forall_eq_zero fun w => mul_eq_zero_of_right _ <| Nat.cast_eq_zero.2 <|
      Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun j _ hj => hex ⟨j, w, hj⟩

/-- The alternating sums of an indecomposable tilting module of dimension zero in the pivotal
category of the tilting modules are zero, at a complex unit `ζ` and at every weight `z` of the Weyl
alcove: the Weyl factors of the module are linked to its highest weight. -/
theorem alcoveMultiplicity_eq_zero_of_dim_eq_zero (hC : C.IsSimple) {z κ : I → ℤ}
    (hz : z ∈ C.alcove (orderOf (ζ ^ 2))) (T : (isTilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ κ T.obj) (hdim : PivotalCategoryB.dim T = 0) :
    alternatingOrbitSum C (orderOf ζ)
      (C.weylMultiplicity (RestrictedUq.character T.obj.ρ)) z = 0 := by
  obtain ⟨s, rfl⟩ := exists_zpow_index_eq C hC.1 ζ
  obtain ⟨n, y, hy, hch⟩ := exists_character_eq_sum_of_isIndecomposableTilting C s hC.1 hT
  exact alcoveMultiplicity_eq_zero_of_character_eq_sum C _ hC hz T y hy hch hdim

end Tilting
