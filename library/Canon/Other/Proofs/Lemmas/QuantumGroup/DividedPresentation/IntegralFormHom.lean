import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Enveloping

/-!
# Maps out of the integral form

When the algebra on divided powers embeds in the enveloping algebra, a family with its relations
gives a ring morphism out of the integral form of the positive part.

## Main statements

* `Canon.DividedPresentation.exists_integralFormHom`: the morphism.
-/

noncomputable section

namespace Canon

variable {I A : Type*} [Ring A] {C : GeneralizedCartanMatrix I}

namespace DividedPresentation

/-- A family with the relations of divided powers gives a morphism out of the integral form. -/
theorem exists_integralFormHom (hinj : Function.Injective (toEnveloping C)) {y : I → ℕ → A}
    (hy : C.IsDividedFamily y) :
    ∃ φ : PositiveEnvelopingAlgebra.integralForm C →+* A,
      ∀ i n h, φ ⟨PositiveEnvelopingAlgebra.dividedPower i n, h⟩ = y i n := by
  let g := (toEnveloping C).toRingHom.rangeRestrict
  have hb : Function.Bijective g :=
    ⟨fun a b hab => hinj (congrArg Subtype.val hab),
      (toEnveloping C).toRingHom.rangeRestrict_surjective⟩
  let E := ((RingEquiv.ofBijective g hb).trans
    (RingEquiv.subringCongr range_toEnveloping)).symm
  refine ⟨(lift (R := ℤ) y hy).toRingHom.comp E.toRingHom, fun i n h => ?_⟩
  have hx : E.symm (x i n) = ⟨PositiveEnvelopingAlgebra.dividedPower i n, h⟩ :=
    Subtype.ext (toEnveloping_x i n)
  rw [← hx]
  simp

end DividedPresentation

end Canon

end
