/-
The universal properties of the two versions of the algebra presented by the quantum Serre
relations agree.
-/
import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Published3.QuantumGroup.SerreHalfLift

/-!
# The universal property of the negative half, twice

`Canon.NegativeHalf` and the official `Export.SerreHalf` are both presented by the quantum Serre
relations.  The isomorphism that matches the generators carries the algebra map that
`Canon.NegativeHalf.lift` builds from a family of elements to the one that the official
`Published3.SerreHalf.lift` builds from it.

## Main result

* `Published3.Links.negativeHalf_lift_eq`: the two universal properties agree.
* `Published3.Links.cartanDatum_toOther_bijective`: this covers every `Canon.CartanDatum`.
-/

open QuantumGroup

namespace Published3.Links

variable {I : Type*}

/-- Every `Canon.CartanDatum` comes from exactly one official Cartan datum. -/
theorem cartanDatum_toOther_bijective :
    Function.Bijective (CartanDatum.toOther : CartanDatum I → Canon.CartanDatum I) := by
  refine ⟨fun C D h => ?_, fun D => ⟨⟨D.a, D.d, D.a_self, fun _ _ h => D.a_nonpos h, D.d_pos,
    D.symmetrizable⟩, rfl⟩⟩
  have ha : C.cartan = D.cartan := congrArg Canon.CartanDatum.a h
  have hd : C.d = D.d := congrArg Canon.CartanDatum.d h
  cases C
  cases D
  cases ha
  cases hd
  rfl

variable (C : CartanDatum I)

/-- A family satisfies the quantum Serre relations of `Canon.NegativeHalf` exactly when it satisfies
those of the official universal property. -/
theorem negativeHalf_serre_iff {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (g : I → A) :
    (∀ ⦃i j⦄, i ≠ j → C.toOther.quantumSerre Canon.qVar g i j = 0) ↔
      ∀ i j, i ≠ j →
        qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j) (g i) (g j) = 0 :=
  forall₃_congr fun i j _ => by rw [otherQuantumSerre_eq]

/-- The algebra map that the official universal property attaches to a family takes the generators
to the members of the family. -/
theorem serreHalf_lift_theta {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A]
    (g : {g : I → A // ∀ i j, i ≠ j →
      qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j) (g i) (g j) = 0}) (i : I) :
    SerreHalf.lift C g (Export.SerreHalf.theta C i) = g.1 i :=
  congrFun (congrArg Subtype.val ((SerreHalf.lift C).symm_apply_apply g)) i

/-- **The universal properties agree**: there is an isomorphism of algebras from
`Canon.NegativeHalf` to the official `Export.SerreHalf` that matches the generators, and along it
the map that `Canon.NegativeHalf.lift` attaches to a family `g` with the quantum Serre relations is
the one that `Published3.SerreHalf.lift` attaches to `g`. -/
theorem negativeHalf_lift_eq :
    ∃ e : Canon.NegativeHalf C.toOther ≃ₐ[RatFunc ℚ] Export.SerreHalf C,
      (∀ i, e (Canon.NegativeHalf.theta i) = Export.SerreHalf.theta C i) ∧
      ∀ {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (g : I → A)
        (h : ∀ ⦃i j⦄, i ≠ j → C.toOther.quantumSerre Canon.qVar g i j = 0),
        Canon.NegativeHalf.lift g h =
          (SerreHalf.lift C ⟨g, (negativeHalf_serre_iff C g).1 h⟩).comp e.toAlgHom := by
  have h₁ := (negativeHalf_serre_iff C (Export.SerreHalf.theta C)).2
    ((SerreHalf.lift C).symm (.id _ _)).2
  have h₂ := (negativeHalf_serre_iff C (Canon.NegativeHalf.theta (D := C.toOther))).1
    fun _ _ => Canon.NegativeHalf.quantumSerre_theta
  refine ⟨.ofAlgHom (Canon.NegativeHalf.lift _ h₁) (SerreHalf.lift C ⟨_, h₂⟩) ?_ ?_,
    fun i => Canon.NegativeHalf.lift_theta _ h₁ i, fun g h => ?_⟩
  · refine (SerreHalf.lift C).symm.injective (Subtype.ext (funext fun i => ?_))
    change Canon.NegativeHalf.lift _ h₁ (SerreHalf.lift C ⟨_, h₂⟩ (Export.SerreHalf.theta C i)) = _
    rw [serreHalf_lift_theta, Canon.NegativeHalf.lift_theta]
    rfl
  · refine Canon.NegativeHalf.algHom_ext fun i => ?_
    change SerreHalf.lift C ⟨_, h₂⟩ (Canon.NegativeHalf.lift _ h₁ _) = _
    rw [Canon.NegativeHalf.lift_theta, serreHalf_lift_theta]
    rfl
  · refine Canon.NegativeHalf.algHom_ext fun i => ?_
    change _ = SerreHalf.lift C _ (Canon.NegativeHalf.lift _ h₁ _)
    rw [Canon.NegativeHalf.lift_theta, Canon.NegativeHalf.lift_theta, serreHalf_lift_theta]

end Published3.Links
