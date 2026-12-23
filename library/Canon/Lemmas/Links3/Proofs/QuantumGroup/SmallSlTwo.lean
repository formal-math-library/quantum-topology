import Canon.Models.QuantumSl2.SmallWitness
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Rep
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RibbonQuotient

/-!
# Two versions of the small quantum group of `sl₂`

The official small quantum group `QuantumGroup.SmallSlTwo ζ ℓ` is isomorphic, generator by
generator, to the quotient `UqSl2.SmallU ζ ℓ` of `U_q(sl₂)`. Under this isomorphism

* the three-dimensional representation `UqSl2.SmallDrinfeld.rep3` of the latter, for `ζ = 2` in the
  field with seven elements and `ℓ = 3`, is the official simple module `V₂`;
* the element `UqSl2.ribbonV` goes to the inverse of the official ribbon element, and to the ribbon
  element itself only for `ℓ = 1`: the two R-matrices belong to mirror-image crossings.
-/

namespace Published3.Links.SmallSlTwo

open QuantumGroup.SmallSlTwo UqSl2

section Representation

open UqSl2.SmallDrinfeld

/-- The number three is odd. -/
theorem fact_odd_three : Fact (Odd 3) := ⟨by decide⟩

/-- `2` is a primitive third root of unity in the field with seven elements. -/
theorem fact_isPrimitiveRoot : Fact (IsPrimitiveRoot (q7 : ZMod 7) 3) :=
  ⟨IsPrimitiveRoot.mk_of_lt _ (by norm_num) q7_pow fun l h0 hl => by interval_cases l <;> decide⟩

attribute [local instance] fact_odd_three fact_isPrimitiveRoot

/-- The matrices of the generators. -/
theorem gen3_eq : gen3 .E = eMatrix q7 2 ∧ gen3 .F = fMatrix 2 ∧ gen3 .K = kMatrix q7 2 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- **The module `V₂`.** The three-dimensional representation at the third root of unity `2` modulo
seven is the official simple module. -/
theorem rep3_agreement (x : QuantumGroup.SmallSlTwo q7 3) :
    Matrix.toLinAlgEquiv' (rep3 (algEquivQuotient q7 3 x)) = simpleRep q7 3 2 (by norm_num) x := by
  have h : (Matrix.toLinAlgEquiv'.toAlgHom.comp (rep3.comp (algEquivQuotient q7 3).toAlgHom)) =
      simpleRep q7 3 2 (by norm_num) := by
    obtain ⟨hE, hF, hK⟩ := gen3_eq
    refine algHom_ext q7 3 ?_ ?_ ?_
    · simp [simpleRep, rep3_gen, hE]
    · simp [simpleRep, rep3_gen, hF]
    · simp [simpleRep, rep3_gen, hK]
  exact DFunLike.congr_fun h x

end Representation

section Ribbon

attribute [local instance] isSmallRoot

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [hodd : Fact (Odd ℓ)]
  [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- **Ribbon elements.** The element `UqSl2.ribbonV` is the inverse of the official ribbon
element. -/
theorem ribbonV_agreement :
    ribbonElement ζ ℓ * (algEquivQuotient ζ ℓ).symm (ribbonV ζ ℓ) = 1 :=
  ribbonElement_mul_ofQuotient_ribbonV ζ ℓ

/-- The two elements are equal only for `ℓ = 1`. -/
theorem ribbonV_eq_iff :
    (algEquivQuotient ζ ℓ).symm (ribbonV ζ ℓ) = ribbonElement ζ ℓ ↔ ℓ = 1 := by
  have h := ribbonV_agreement ζ ℓ
  constructor
  · intro h'
    rw [h'] at h
    by_contra h1
    have h2 : 2 * 1 < ℓ := by
      obtain ⟨m, hm⟩ := hodd.out
      omega
    have h3 := congrArg (simpleRep ζ ℓ (2 * 1) h2) h
    rw [map_mul, simpleRep_ribbonElement, map_one, smul_mul_smul_comm, one_mul, ← pow_add] at h3
    have h4 : (ζ : k) ^ 8 = 1 := by
      have := congrFun (DFunLike.congr_fun h3 (Pi.single 0 1)) 0
      simpa using this
    have h5 : ℓ ∣ 2 ^ 3 := hζ.out.dvd_of_pow_eq_one 8 h4
    exact h1 (Nat.eq_one_of_dvd_coprimes ((Nat.coprime_two_left.2 hodd.out).pow_left 3) h5 dvd_rfl)
  · intro h1
    have hr : ribbonElement ζ ℓ = 1 := by
      rw [eq_algebraMap_of_order_one ζ ℓ h1 (ribbonElement ζ ℓ), counit_ribbonElement, map_one]
    rw [hr, one_mul] at h
    rw [hr, h]

end Ribbon

end Published3.Links.SmallSlTwo
