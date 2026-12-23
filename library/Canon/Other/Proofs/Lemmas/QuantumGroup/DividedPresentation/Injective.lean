import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Bound
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.ChartCover
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Rational
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Surjective
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Vanishing

/-!
# The algebra on divided powers embeds in the enveloping algebra

For every generalised Cartan matrix the integral form of the positive part of the enveloping
algebra is presented by the product rule of divided powers and the higher Serre relations.
Modulo a prime a weight piece of the presented algebra is no larger than that of a Bott–Samelson
module, whose rank does not depend on the ring and is at most that of the enveloping algebra over
`ℚ`.

## Main statements

* `Canon.DividedPresentation.injective_toEnveloping`: the embedding.
-/

noncomputable section

namespace Canon.DividedPresentation

open BottSamelson

variable {I : Type*} (C : GeneralizedCartanMatrix I)

/-- Modulo every prime the two charts of every Bott–Samelson module of a dominant weight cover. -/
lemma vanishes_zmod [DecidableEq I] (l : I → ℕ) (p : ℕ) [Fact p.Prime] {n : ℕ} (w : Fin n → I)
    (i : I) : Vanishes (ZMod p) C (fun j => (l j : ℤ)) w i :=
  vanishes_of_le_span w i (bottSamelson_le_span l
    (fun u j _ hf => exists_sub_dualChart_mem_valuesBelow l j u hf) w)

/-- The algebra on divided powers embeds in the enveloping algebra. -/
theorem injective_toEnveloping : Function.Injective (toEnveloping C) := by
  classical
  refine toEnveloping_injective fun p _ ν => ?_
  obtain ⟨n, w, hw⟩ := exists_finrank_weightPiece_le (k := ZMod p) C ν
  have hp := fun (q : ℕ) [Fact q.Prime] {m : ℕ} (u : Fin m → I) (i : I) =>
    vanishes_zmod C (fun j => ν j) q u i
  have h1 := finrank_weightPart_eq (l := fun i => (ν i : ℤ)) hp (ZMod p) ℚ w ν
  have h2 := (finrank_le_weightPiece (C := C) (l := fun i => (ν i : ℤ))
    (fun u Q hQ => exists_dropFirst_eq hp ℚ u hQ) w ν).2
  rw [finrank_comap_weight_eq] at h2 hw
  exact hw.trans (h1.le.trans h2)

end Canon.DividedPresentation

end
