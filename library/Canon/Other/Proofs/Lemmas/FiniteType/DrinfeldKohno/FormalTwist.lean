import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Bridge

/-!
# The twist for modules with the opposite coproduct

If `F` twists the cocommutative coproduct and gauges a universal R-matrix `R` to a symmetric `E`
and the associator to an `Φ` which is inverted by reversing the legs, then `G = F₂₁` twists it to
the opposite coproduct, has the same associator and carries `E` to `R₂₁`.

## Main results

* `Canon.FiniteType.gaugedAssociator_swap`: the associator of `G`.
* `Canon.FiniteType.cocycle_swap`, `Canon.FiniteType.swap_rMatrix_mul`: the two identities used by
  nested twists.
* `Canon.FiniteType.flip_extend_twistComul_mul_swap`: `G` intertwines the coproducts.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {F R E : (PowerSeries (EnvelopingPower k g 2))ˣ}

/-- Exchanging the legs of a twist keeps its associator, if reversing the legs inverts it. -/
theorem gaugedAssociator_swap
    (h : legUnit ![some 2, some 1, some 0] (gaugedAssociator F) = (gaugedAssociator F)⁻¹) :
    gaugedAssociator (legUnit ![some 1, some 0] F) = gaugedAssociator F := by
  conv_rhs => rw [← inv_inv (gaugedAssociator F), ← h]
  simp only [gaugedAssociator, map_mul, map_inv, mul_inv_rev, inv_inv]
  rw [legUnit_legUnit (f' := ![some 1, some 0, some 0]) (by decide),
    legUnit_legUnit (f' := ![none, some 1, some 0]) (by decide),
    legUnit_legUnit (f' := ![some 1, some 0, none]) (by decide),
    legUnit_legUnit (f' := ![some 1, some 1, some 0]) (by decide),
    legUnit_legUnit (f := ![some 0, some 1, some 1]) (f' := ![some 1, some 1, some 0]) (by decide),
    legUnit_legUnit (f := ![none, some 0, some 1]) (f' := ![some 1, some 0, none]) (by decide),
    legUnit_legUnit (f := ![some 0, some 1, none]) (f' := ![none, some 1, some 0]) (by decide),
    legUnit_legUnit (f := ![some 0, some 0, some 1]) (f' := ![some 1, some 0, some 0]) (by decide)]
  group

/-- The gauged associator trivialises the twist. -/
theorem cocycle_gaugedAssociator (G : (PowerSeries (EnvelopingPower k g 2))ˣ) :
    legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G =
      legUnit ![none, some 0, some 1] G * legUnit ![some 0, some 1, some 1] G *
        gaugedAssociator G := by
  simp only [gaugedAssociator]
  group

/-- The cocycle identity of the exchanged twist. -/
theorem cocycle_swap
    (h : legUnit ![some 2, some 1, some 0] (gaugedAssociator F) = (gaugedAssociator F)⁻¹) :
    legUnit ![some 0, some 1, none] (legUnit ![some 1, some 0] F) *
        legUnit ![some 0, some 0, some 1] (legUnit ![some 1, some 0] F) =
      legUnit ![none, some 0, some 1] (legUnit ![some 1, some 0] F) *
        legUnit ![some 0, some 1, some 1] (legUnit ![some 1, some 0] F) * gaugedAssociator F := by
  conv_rhs => rw [← gaugedAssociator_swap h]
  exact cocycle_gaugedAssociator _

/-- The exchanged twist carries the exchanged R-matrix to a symmetric gauged one. -/
theorem swap_rMatrix_mul (hR : gaugedRMatrix F R = E) (hE : legUnit ![some 1, some 0] E = E) :
    legUnit ![some 1, some 0] R * legUnit ![some 1, some 0] F =
      legUnit ![some 1, some 0] (legUnit ![some 1, some 0] F) * E := by
  have e : R * F = legUnit ![some 1, some 0] F * E := by
    rw [← hR, gaugedRMatrix]
    group
  rw [← map_mul, e, map_mul, hE]

/-- The undeformed coproduct is cocommutative. -/
theorem flip_extend_envelopingComul (u : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    HAdic.flip (HAdic.extend (envelopingComul k g) u) =
      HAdic.extend (envelopingComul k g) u := by
  have h : (HAdic.flip (k := k)).comp (envelopingComul k g) = envelopingComul k g :=
    UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ by
      change HAdic.flip (envelopingComul k g (UniversalEnvelopingAlgebra.ι k x)) =
        envelopingComul k g (UniversalEnvelopingAlgebra.ι k x)
      rw [envelopingComul_ι_sum, flip_eq_legMapSeries, legMapSeries_C_sum_leg _ (by decide)])
  exact (HAdic.extend_map_left (placeLegs ⟨![1, 0], by decide⟩) (envelopingComul k g) u).symm.trans
    (congrArg (fun φ ↦ HAdic.extend φ u) h)

/-- The exchanged twist carries the coproduct of `U(g)` to the opposite of the twisted one. -/
theorem flip_extend_twistComul_mul_swap (F : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (u : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    HAdic.flip (HAdic.extend (HAdic.twistComul (envelopingComul k g) F) u) *
        (legUnit ![some 1, some 0] F).val =
      (legUnit ![some 1, some 0] F).val * HAdic.extend (envelopingComul k g) u := by
  rw [HAdic.extend_conj (envelopingComul k g) (HAdic.twistComul (envelopingComul k g) F) F.val
      F⁻¹.val (fun a ↦ rfl) u, map_mul, map_mul, flip_extend_envelopingComul,
    flip_eq_legMapSeries, flip_eq_legMapSeries, coe_legUnit, mul_assoc, ← map_mul, Units.inv_mul,
    map_one, mul_one]

end Canon.FiniteType

end
