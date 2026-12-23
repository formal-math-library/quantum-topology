/-
The order zero of the state with test coordinates on a word.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualProbe
import Canon.Lemmas.QuantisationTheory.BVBFV.VertexFreeTransport
import Canon.Lemmas.FieldTheoryResults.BVBFV.WordLeaves

/-!
# The value on a word and test coordinates

Without bulk vertices the state on one composite field and test coordinates only sees their
forms, so for any space of residual fields it has the values found for a gauge fixing.

## Main definitions

* `QuantisationTheory.BVBFV.testPoints`: the list of test coordinates.

## Main results

* `QuantisationTheory.BVBFV.coeff_zero_wordPoint_testPoints`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {m : ℕ} {p : Fin m → ℕ} (inA : Bool) (hp : ∀ t, p t ≤ n)
  (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)
  {ι : Type} (R : Fin m → ι)

/-- The test coordinate of the form `β t` and the component `R t`, for each `t`. -/
def testPoints : List ((withTests W (fun _ => inA) hp β).variables ι).Point :=
  List.ofFn fun t => ⟨Sum.inl (!inA, R t, Sum.inr (t, false)), (1 : ℝ)⟩

/-- The test coordinates are residual. -/
theorem block_testPoints :
    ∀ x ∈ testPoints W inA hp β R, CompositeIndex.block? x.1 = none := by
  intro x hx
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
  rfl

variable {gf : GaugeFixing P} (c : ResidualBases gf) {inA' : Bool} {J : {I : List ι // I ≠ []}}
  {q : ℕ} (α : sideForms n P.N (bif inA' then P.aPart else P.aPartᶜ) q)

/-- A word and its test coordinates have the same forms for both data. -/
theorem haveSameForms_wordList :
    HaveSameForms (wordList c inA hp β R (J := J) α)
      (wordPoint (G := withTests W (fun _ => inA) hp β) inA' J q α ::
        testPoints W inA hp β R) := by
  have hlen : (wordList c inA hp β R (J := J) α).length =
      (wordPoint (G := withTests W (fun _ => inA) hp β) inA' J q α ::
        testPoints W inA hp β R).length := by
    simp [testList, testPoints]
  have hget : ∀ a : Fin (wordList c inA hp β R (J := J) α).length,
      ((wordList c inA hp β R (J := J) α).get a = wordPoint inA' J q α ∧
        (wordPoint (G := withTests W (fun _ => inA) hp β) inA' J q α ::
          testPoints W inA hp β R).get (Fin.cast hlen a) = wordPoint inA' J q α) ∨
      ∃ t, (wordList c inA hp β R (J := J) α).get a =
          ⟨Sum.inl (!inA, R t, Sum.inr (t, false)), (1 : ℝ)⟩ ∧
        (wordPoint (G := withTests W (fun _ => inA) hp β) inA' J q α ::
          testPoints W inA hp β R).get (Fin.cast hlen a) =
          ⟨Sum.inl (!inA, R t, Sum.inr (t, false)), (1 : ℝ)⟩ := by
    rintro ⟨_ | i, hi⟩
    · exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨⟨i, by simpa [testList] using hi⟩, ?_, ?_⟩
      · exact get_testPosition c inA hp β R α ⟨i, by simpa [testList] using hi⟩
      · show (testPoints W inA hp β R)[i]'(by simpa [testList, testPoints] using hi) = _
        exact List.getElem_ofFn _
  refine ⟨hlen, fun a => ?_, fun a => ?_, fun a b i => ?_, fun a x => ?_, fun a y => ?_⟩
  · rcases hget a with ⟨h, h'⟩ | ⟨t, h, h'⟩ <;> rw [h, h'] <;> rfl
  · rcases hget a with ⟨h, h'⟩ | ⟨t, h, h'⟩ <;> rw [h, h'] <;> rfl
  · rcases hget a with ⟨h, h'⟩ | ⟨t, h, h'⟩ <;> rw [h, h']
    · exact ⟨fun ⟨r, e⟩ => absurd e (by simp), fun ⟨r, e⟩ => absurd e (by simp)⟩
    · exact ⟨fun ⟨r, e⟩ => by cases e; exact ⟨_, rfl⟩, fun ⟨r, e⟩ => by cases e; exact ⟨_, rfl⟩⟩
  · rcases hget a with ⟨h, h'⟩ | ⟨t, h, h'⟩ <;> simp only [residualForm] <;> rw [h, h']
    cases inA <;> rfl
  · rcases hget a with ⟨h, h'⟩ | ⟨t, h, h'⟩ <;> simp only [boundaryForm] <;> rw [h, h']

/-- **The value does not see the space of residual fields.** -/
theorem coeff_zero_wordPoint_testPoints (V : Interaction n P.M ι) :
    PowerSeries.coeff 0 (feynmanState V (withTests W (fun _ => inA) hp β) P.orientation
        P.boundaryOrientation (wordPoint (G := withTests W (fun _ => inA) hp β) inA' J q α ::
          testPoints W inA hp β R)) =
      PowerSeries.coeff 0 (feynmanState V (testData c inA hp β) P.orientation
        P.boundaryOrientation (wordList c inA hp β R (J := J) α)) :=
  coeff_zero_feynmanState_eq_of_haveSameForms (haveSameForms_wordList W inA hp β R c α) rfl _ _
    (le_of_eq (boundaryCount_wordList c inA hp β R α))

end QuantisationTheory.BVBFV
