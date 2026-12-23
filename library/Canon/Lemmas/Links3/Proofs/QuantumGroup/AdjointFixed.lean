/-
Elements of the completed tensor powers of the quantum group fixed by the adjoint action.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Hopf
import Canon.Lemmas.Links3.Proofs.Hopf.CompletedAdjoint
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LegAdjoint

/-!
# Elements fixed by the adjoint action

The proofs say that an element of a completed tensor power of `U_√ℏ` is fixed by the adjoint action
by three equations, one for each kind of generators.  The official notion asks that every element
of the topological Hopf algebra acts by its counit.  The two agree, since the adjoint action is an
action and the generators span a dense subalgebra.

## Main results

* `Published3.Links.AdjointFixed.isAdjointFixed_power_iff`: the two notions agree.
-/

open PowerSeries Canon.FormalQuantumGroup Bridge.UhFormal
open QuantumGroup (CartanDatum UhB UhSqrt)
open scoped TensorProduct

namespace Published3.Links.AdjointFixed

open CompletedAdjoint

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {C : CartanDatum I} {n : ℕ}

/-- Legs of the two completed tensor powers correspond. -/
theorem power_leg (i : Fin n) (x : U k C) :
    power k C n (TopologicalHopf.leg k i x) = legHom C i x := by
  change powerHom k C n _ = _
  rw [powerHom, TopologicalHopf.leg, AlgHom.comp_apply, Hadic.completionLift_toCompletion,
    Canon.tensorPowerLift_single]

variable (k C n) in
/-- The adjoint action on a completed tensor power of `U_√ℏ`. -/
noncomputable abbrev ad : U k C →ₗ[k⟦X⟧] Module.End k⟦X⟧ (Hadic.completedPower k (U k C) n) :=
  TopologicalHopf.adjointPower k (UhB.comul k C (UhSqrt.parameter k))
    (UhB.counit k C (UhSqrt.parameter k)) (UhB.antipode k C (UhSqrt.parameter k)) n

/-- The elements `K_i` in the legs. -/
theorem power_leg_K (l : Fin n) (i : I) :
    power k C n (TopologicalHopf.leg k l (UhB.K k C (UhSqrt.parameter k) i : U k C)) =
      rootLeg C.toOther.a (scaling k C) l (kElement C.toOther.a (scaling k C) i true) :=
  (power_leg l _).trans (legHom_K l i)

/-- The inverses of the elements `K_i` in the legs. -/
theorem power_leg_K_inv (l : Fin n) (i : I) :
    power k C n (TopologicalHopf.leg k l
      ((UhB.K k C (UhSqrt.parameter k) i)⁻¹ : (U k C)ˣ)) =
      rootLeg C.toOther.a (scaling k C) l (kElement C.toOther.a (scaling k C) i false) :=
  (power_leg l _).trans (legHom_K_inv l i)

/-- The action of the generators `H_i`. -/
theorem power_ad_H (i : I) (z : Hadic.completedPower k (U k C) n) :
    power k C n (ad k C n (UhB.H k C (UhSqrt.parameter k) i) z) =
      ∑ j, (rootLeg C.toOther.a (scaling k C) j (H C.toOther.a (scaling k C) i) * power k C n z -
        power k C n z * rootLeg C.toOther.a (scaling k C) j (H C.toOther.a (scaling k C) i)) := by
  rw [adjointPower_left (UhB.antipode_one ..) (UhB.comul_H ..) (UhB.counit_H ..)
    (by rw [map_one, Hadic.tmul_one_one]), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [UhB.antipode_one, UhB.antipode_H, power_leg, map_mul, map_add, map_one, map_neg,
    one_mul, mul_neg, List.map_const', List.prod_replicate, one_pow, mul_one, sub_eq_add_neg,
    legHom_H]

/-- The action of the generators `E_i`. -/
theorem power_ad_E (i : I) (z : Hadic.completedPower k (U k C) n) :
    power k C n (ad k C n (UhB.E k C (UhSqrt.parameter k) i) z) =
      ∑ j, legsProduct C.toOther.a (scaling k C) ((List.finRange n).filter (· < j))
          (kElement C.toOther.a (scaling k C) i true) *
        (rootLeg C.toOther.a (scaling k C) j (E C.toOther.a (scaling k C) i) * power k C n z -
          rootLeg C.toOther.a (scaling k C) j (kElement C.toOther.a (scaling k C) i true) *
            power k C n z * rootLeg C.toOther.a (scaling k C) j
              (kElement C.toOther.a (scaling k C) i false * E C.toOther.a (scaling k C) i)) *
        legsProduct C.toOther.a (scaling k C) ((List.finRange n).filter (· < j))
          (kElement C.toOther.a (scaling k C) i false) := by
  rw [adjointPower_left (UhB.antipode_one ..) (UhB.comul_E ..) (UhB.counit_E ..) (UhB.comul_K ..),
    map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [UhB.antipode_K, UhB.antipode_E, map_mul, map_add, map_neg, mul_neg, map_list_prod,
    List.map_map, Function.comp_def, power_leg_K, power_leg_K_inv, sub_eq_add_neg, legsProduct]
  rw [power_leg, legHom_E]

/-- The action of the generators `F_i`. -/
theorem power_ad_F (i : I) (z : Hadic.completedPower k (U k C) n) :
    power k C n (ad k C n (UhB.F k C (UhSqrt.parameter k) i) z) =
      ∑ j, legsProduct C.toOther.a (scaling k C) ((List.finRange n).filter (j < ·))
          (kElement C.toOther.a (scaling k C) i false) *
        (rootLeg C.toOther.a (scaling k C) j (F C.toOther.a (scaling k C) i) * power k C n z *
            rootLeg C.toOther.a (scaling k C) j (kElement C.toOther.a (scaling k C) i true) -
          power k C n z * rootLeg C.toOther.a (scaling k C) j
            (F C.toOther.a (scaling k C) i * kElement C.toOther.a (scaling k C) i true)) *
        legsProduct C.toOther.a (scaling k C) ((List.finRange n).filter (j < ·))
          (kElement C.toOther.a (scaling k C) i true) := by
  rw [adjointPower_right (UhB.antipode_one ..) (UhB.comul_F ..) (UhB.counit_F ..)
    (UhB.comul_K_inv ..) (UhB.counit_K_inv ..), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [UhB.antipode_K_inv, UhB.antipode_F, map_mul, map_add, map_neg, mul_neg, map_list_prod,
    List.map_map, Function.comp_def, power_leg_K, power_leg_K_inv, sub_eq_add_neg, legsProduct]
  rw [power_leg, legHom_F]

/-- **The two notions agree.**  An element of the completed tensor power `U_√ℏ^{⊗̂ n}` is fixed by
the adjoint action in the sense of the proofs exactly when it is ad-invariant for the topological
Hopf algebra `U_√ℏ`. -/
theorem isAdjointFixed_power_iff (z : Hadic.completedPower k (U k C) n) :
    IsAdjointFixed C.toOther.a (scaling k C) (power k C n z) ↔
      TopologicalHopf.IsAdInvariant k (UhB.comul k C (UhSqrt.parameter k))
        (UhB.counit k C (UhSqrt.parameter k)) (UhB.antipode k C (UhSqrt.parameter k)) z := by
  have h0 : ∀ w : Hadic.completedPower k (U k C) n, power k C n w = 0 ↔ w = 0 := fun w =>
    map_eq_zero_iff _ (power k C n).injective
  rw [isAdInvariant_iff (UhB.antipode_one k C _) (UhB.antipode_mul k C _)
    (G := {g | ∃ i, g = UhB.H k C (UhSqrt.parameter k) i ∨ g = UhB.E k C (UhSqrt.parameter k) i ∨
      g = UhB.F k C (UhSqrt.parameter k) i})]
  · constructor
    · rintro ⟨hH, hE, hF⟩ _ ⟨i, rfl | rfl | rfl⟩
      · exact (h0 _).1 ((power_ad_H i z).trans (hH i))
      · exact (h0 _).1 ((power_ad_E i z).trans (hE i))
      · exact (h0 _).1 ((power_ad_F i z).trans (hF i))
    · intro h
      exact ⟨fun i => (power_ad_H i z).symm.trans ((h0 _).2 (h _ ⟨i, .inl rfl⟩)),
        fun i => (power_ad_E i z).symm.trans ((h0 _).2 (h _ ⟨i, .inr (.inl rfl)⟩)),
        fun i => (power_ad_F i z).symm.trans ((h0 _).2 (h _ ⟨i, .inr (.inr rfl)⟩))⟩
  · rintro _ ⟨i, rfl | rfl | rfl⟩
    exacts [UhB.counit_H .., UhB.counit_E .., UhB.counit_F ..]
  · exact fun ψ h1 h => UhB.linearMap_eq_zero_of_mul_left ψ h1
      (fun x i => h _ ⟨i, .inr (.inl rfl)⟩ x) (fun x i => h _ ⟨i, .inr (.inr rfl)⟩ x)
      fun x i => h _ ⟨i, .inl rfl⟩ x

end Published3.Links.AdjointFixed
