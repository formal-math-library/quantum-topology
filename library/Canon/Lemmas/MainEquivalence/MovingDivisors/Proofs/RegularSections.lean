import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.Modifications
import Canon.Lemmas.MainEquivalence.Zeros.OrderedZeros
import Canon.Lemmas.MainEquivalence.Zeros.RegularFamilies
import Canon.Lemmas.MainEquivalence.Zeros.RegularIdeal

/-!
# Sections with finitely many zeros are regular

A section of a line on a family of smooth projective curves, over any affine base, that has finitely
many zeros on each geometric fibre is near each point given by a function that is not a zero
divisor.

## Main results

* `MainEquivalence.SectionOfLine.HasDegree.hasRegularEquations`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite

namespace MainEquivalence

/-- **Sections with finitely many zeros on the fibres are regular.** -/
theorem SectionOfLine.HasDegree.hasRegularEquations {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {m : ℕ} (hs : s.HasDegree m) : HasRegularEquations ((lineZero k).comap s.toFun.left) := by
  obtain ⟨J, hJ, hJ'⟩ := s.exists_ideal
  have := ℓ.flat
  rw [← hJ']
  refine (hasRegularEquations_of_comap_ne_bot hJ fun K _ _ _ y => ?_).comap _
  obtain ⟨x, hx⟩ := hs K y
  have : Nonempty (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left :=
    (isIntegral_tensor_field X K).nonempty
  exact (hasZeros_pullback_iff hJ').1 hx ▸ graphsIdeal_ne_bot x

end MainEquivalence

end
