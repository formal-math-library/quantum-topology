import Canon.Other.Proofs.Lemmas.Algebra.CompletedPowerMap
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalTwist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.NestedTwist
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalEnveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Comultiplication

/-!
# Nested twists and iterated coproducts

If `G` carries `Δ x` to `x₁ + κ₁ x₀`, the nested twist on `n` legs carries the sum of the `n`
legs to the sum over the legs of `x` in that leg and `κ` in the legs after it. For the exchange
`G` of a twist preserving the coproduct of `U_ℏ` this applies to the images of the `E i` with
`κ` the image of `K i`, and to the `h i` with `κ = 1`.

## Main definitions

* `Canon.FiniteType.nestedSum`: that sum.

## Main results

* `Canon.FiniteType.nestedTwist_mul_diagonal`: the identity.
* `Canon.FiniteType.swap_mul_diagonal_series`: its hypothesis for the images of the `E i`.
* `Canon.FiniteType.swap_mul_diagonal_H`: its hypothesis for the `h i`.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

section General

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The last of `n + 1` legs. -/
def onlyLastLeg (n : ℕ) : Fin (n + 1) → Option (Fin 1) := fun j ↦
  if (j : ℕ) < n then none else some 0

/-- The sum over the `n` legs of `x` in that leg and `κ` in all legs after it. -/
def nestedSum (κ x : PowerSeries (EnvelopingPower k g 1)) :
    ∀ n, PowerSeries (EnvelopingPower k g n)
  | 0 => 0
  | n + 1 => legMapSeries (initialLegs n) (nestedSum κ x n) * legMapSeries (onlyLastLeg n) κ +
      legMapSeries (onlyLastLeg n) x

variable {G : (PowerSeries (EnvelopingPower k g 2))ˣ}
  {κ x : PowerSeries (EnvelopingPower k g 1)}

/-- The nested twist carries the sum of the legs to the nested sum. -/
theorem nestedTwist_mul_diagonal
    (h₀ : legMapSeries (fun _ : Fin 0 ↦ some (0 : Fin 1)) x = 0)
    (h₂ : G.val * legMapSeries ![some 0, some 0] x =
      (legMapSeries ![none, some 0] x +
        legMapSeries ![none, some 0] κ * legMapSeries ![some 0, none] x) * G.val) :
    ∀ n, (nestedTwist G n).val * legMapSeries (fun _ ↦ some 0) x =
      nestedSum κ x n * (nestedTwist G n).val
  | 0 => by rw [h₀, nestedSum, zero_mul, mul_zero]
  | n + 1 => by
    have e₂ : legMapSeries (lastLeg n) (legMapSeries ![some (0 : Fin 1), some 0] x) =
        legMapSeries (fun _ ↦ some 0) x := by
      rw [legMapSeries_legMapSeries]
      refine congrArg (legMapSeries · x) (funext fun j ↦ ?_)
      simp only [lastLeg]
      split_ifs <;> simp
    have e₁ : ∀ v, legMapSeries (lastLeg n) (legMapSeries ![none, some (0 : Fin 1)] v) =
        legMapSeries (k := k) (g := g) (onlyLastLeg n) v := fun v ↦ by
      rw [legMapSeries_legMapSeries]
      refine congrArg (legMapSeries · v) (funext fun j ↦ ?_)
      simp only [lastLeg, onlyLastLeg]
      split_ifs <;> simp
    have e₀ : legMapSeries (lastLeg n) (legMapSeries ![some (0 : Fin 1), none] x) =
        legMapSeries (initialLegs n) (legMapSeries (fun _ ↦ some 0) x) := by
      rw [legMapSeries_legMapSeries, legMapSeries_legMapSeries]
      refine congrArg (legMapSeries · x) (funext fun j ↦ ?_)
      simp only [lastLeg, initialLegs_bind]
      split_ifs <;> simp
    have hc : ∀ u v, Commute (legMapSeries (initialLegs n) u)
        (legMapSeries (k := k) (g := g) (onlyLastLeg n) v) :=
      commute_legMapSeries_of_disjoint _ _ fun j ↦ by
        simp only [initialLegs, onlyLastLeg]
        split_ifs <;> simp
    rw [nestedTwist_succ, Units.val_mul, coe_legUnit, coe_legUnit, nestedSum, mul_assoc, ← e₂,
      ← map_mul (legMapSeries (lastLeg n)), h₂, map_mul, map_add, map_mul, e₁, e₁, e₀,
      ← mul_assoc, mul_add, ← mul_assoc _ (legMapSeries (onlyLastLeg n) κ), (hc _ x).eq,
      (hc _ κ).eq, mul_assoc (legMapSeries (onlyLastLeg n) κ), ← map_mul,
      nestedTwist_mul_diagonal h₀ h₂ n, map_mul, ← mul_assoc, ← (hc (nestedSum κ x n) κ).eq,
      ← add_mul, mul_assoc, add_comm (legMapSeries (onlyLastLeg n) x)]

/-- An element of a leg is the image of the single leg. -/
theorem legSeries_eq_legMapSeries {n : ℕ} (l : Fin n)
    (u : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    legSeries l u = legMapSeries (fun j ↦ if j = l then some 0 else none) (legSeries (0 : Fin 1) u)
        :=
  PowerSeries.ext fun N ↦ by
    simp only [legSeries, legMapSeries, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
    refine AlgHom.congr_fun (φ₁ := PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n ↦ UniversalEnvelopingAlgebra k g) l)
          (φ₂ := (legMap fun j ↦ if j = l then some (0 : Fin 1) else none).comp
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 1 ↦ UniversalEnvelopingAlgebra k g) 0))
      (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_)) _
    exact (show leg l x = legMap _ (leg (0 : Fin 1) x) by
      rw [legMap_apply_leg, Finset.sum_eq_single l (fun j hj hjl ↦ by simp [hjl] at hj) (by simp)])

/-- The coproduct is the sum of two legs of the single leg. -/
theorem extend_envelopingComul_eq (u : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    HAdic.extend (envelopingComul k g) u =
      legMapSeries ![some 0, some 0] (legSeries (0 : Fin 1) u) := by
  rw [show envelopingComul k g = (constSeries k _).comp
      ((legMap ![some (0 : Fin 1), some 0]).comp (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 1 ↦ UniversalEnvelopingAlgebra k g) 0)) from
    UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_), HAdic.extend_constSeries_comp]
  · exact PowerSeries.ext fun N ↦ by simp [legSeries, legMapSeries, PowerSeries.mapAlgHom_apply]
  · change envelopingComul k g (UniversalEnvelopingAlgebra.ι k x) =
      constSeries k _ (legMap ![some (0 : Fin 1), some 0] (leg (0 : Fin 1) x))
    rw [envelopingComul_ι, legMap_apply_leg]
    simp [constSeries, Finset.sum_filter, Fin.sum_univ_two]

end General

section Serre

open FormalQuantumGroup
open Canon.FormalQuantumGroup.Classical (serreGen)
open CartanMatrix (Generators)

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type} [DecidableEq I] {D : CartanDatum I}
  {d : I → kˣ}
  {s : Free I k →ₐ[k]
    PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k))}
  {F : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ}

/-- If a twist preserves the coproduct, its exchange carries the sum of the legs of the image of
`E i` to that of the image, with that of `K i` to its right. -/
theorem swap_mul_diagonal_series
    (hs : PreservesComul d s (HAdic.twistComul (envelopingComul k (D.lieAlgebra k)) F))
    (hH : ∀ i, s (freeH i) =
      PowerSeries.C (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))) (i : I) :
    (legUnit ![some 1, some 0] F).val *
        legMapSeries ![some 0, some 0] (legSeries (0 : Fin 1) (s (freeE i))) =
      (legMapSeries ![none, some 0] (legSeries (0 : Fin 1) (s (freeE i))) +
        legMapSeries ![none, some 0] (legSeries (0 : Fin 1)
          (kSeries d i (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))))) *
          legMapSeries ![some 0, none] (legSeries (0 : Fin 1) (s (freeE i)))) *
        (legUnit ![some 1, some 0] F).val := by
  have h := hs (PowerSeries.C (freeE i))
  rw [HAdic.extend_apply_C, HAdic.extend_apply_C,
    show comul d (freeE i : Free I k) = legSeries 0 (PowerSeries.C (freeE i)) +
        legSeries 0 (kSeries d i (freeH i)) * legSeries 1 (PowerSeries.C (freeE i)) by
      rw [comul, freeE, FreeAlgebra.lift_ι_apply]; rfl,
    map_add, map_mul, HAdic.extend_powerMap_legSeries, HAdic.extend_powerMap_legSeries,
    HAdic.extend_powerMap_legSeries, HAdic.extend_apply_C,
    show HAdic.extend s (kSeries d i (freeH i)) =
        kSeries d i (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))) by
      refine extend_expSeries_of_apply s ?_
      rw [map_smul, hH]
      exact (map_smul (constSeries k _) (half d i) _).symm] at h
  rw [← extend_envelopingComul_eq, ← flip_extend_twistComul_mul_swap, ← h, map_add, map_mul,
    flip_eq_legMapSeries, flip_eq_legMapSeries, flip_eq_legMapSeries,
    legSeries_eq_legMapSeries (0 : Fin 2), legSeries_eq_legMapSeries (0 : Fin 2),
    legSeries_eq_legMapSeries (1 : Fin 2), legMapSeries_legMapSeries, legMapSeries_legMapSeries,
    legMapSeries_legMapSeries]
  congr 4; exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

omit [Algebra ℚ k] in
/-- An element with which the twist commutes is carried to the sum of its legs. -/
theorem swap_mul_diagonal_H {x : D.lieAlgebra k}
    (hF : ∀ n, Commute (leg (0 : Fin 2) x + leg 1 x) (PowerSeries.coeff n F.val)) :
    (legUnit ![some 1, some 0] F).val *
        legMapSeries ![some 0, some 0] (legSeries (0 : Fin 1)
          (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) =
      (legMapSeries ![none, some 0] (legSeries (0 : Fin 1)
          (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) +
        legMapSeries ![none, some (0 : Fin 1)] 1 * legMapSeries ![some 0, none]
            (legSeries (0 : Fin 1)
          (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)))) *
        (legUnit ![some 1, some 0] F).val := by
  have e : ∀ f : Fin 2 → Option (Fin 1), legMapSeries f (legSeries (0 : Fin 1)
      (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) =
      PowerSeries.C (∑ j : Fin 2 with f j = some (0 : Fin 1), leg (k := k) j x) := fun f ↦ by
    rw [← legMap_apply_leg]
    exact PowerSeries.ext fun N ↦ by
      simp [legSeries, legMapSeries, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_C, leg]
  rw [map_one, one_mul, e, e, e, ← map_add]
  simp only [Finset.sum_filter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    if_pos, reduceCtorEq, if_false, zero_add, add_zero]
  have hswap : legMap ![some (1 : Fin 2), some 0] (leg (0 : Fin 2) x + leg 1 x) =
      leg (k := k) 0 x + leg 1 x := by
    rw [map_add, legMap_apply_leg, legMap_apply_leg]
    simp [Finset.sum_filter, Fin.sum_univ_two, add_comm]
  rw [add_comm (leg (1 : Fin 2) x)]
  refine PowerSeries.ext fun N ↦ ?_
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, coe_legUnit, coeff_legMapSeries]
  exact (hswap ▸ ((hF N).map (legMap ![some 1, some 0]))).symm.eq

end Serre

end Canon.FiniteType

end
