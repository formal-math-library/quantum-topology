/-
Consequences of the axioms of the parameters `(χ, τ)` of a Tambara–Yamagami category, in the
form used by the pentagon lemmas, the unit law of the Tambara–Yamagami fusion rules, and the
coherence of the Tambara–Yamagami fusion rules and F-symbols for the matrix model.
-/
import Canon.FusionMat.Monoidal
import Canon.Lemmas.TambaraYamagami.Standard
import Canon.TambaraYamagami.Datum

universe u v

namespace TambaraYamagami

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A]

/-- A non-degenerate bicharacter is injective as a map from the group to its characters. -/
theorem Datum.injective (d : Datum k A) : Function.Injective d.χ :=
  (injective_iff_map_eq_one d.χ).mpr fun a h =>
    d.nondegenerate a fun b => by rw [h, MonoidHom.one_apply]

/-- The normalisation of `τ`, with the factors in the other order. -/
theorem Datum.card_mul_tau_sq (d : Datum k A) : (Fintype.card A : k) * d.τ ^ 2 = 1 := by
  rw [mul_comm]
  exact d.tau_sq

omit [Field k] [Fintype A] in
/-- The label `some 1` is a left unit for the Tambara–Yamagami fusion rules. -/
theorem fusion_one_left (s u : Option A) : fusion (some 1) s u ↔ s = u := by
  rcases s with _ | b
  · exact eq_comm
  · simp only [fusion, one_mul]
    exact eq_comm

omit [Field k] [Fintype A] in
/-- The label `some 1` is a right unit for the Tambara–Yamagami fusion rules. -/
theorem fusion_one_right (s u : Option A) : fusion s (some 1) u ↔ s = u := by
  rcases s with _ | b
  · exact eq_comm
  · simp only [fusion, mul_one]
    exact eq_comm

/-- The Tambara–Yamagami fusion rules with the F-symbols of a symmetric injective bicharacter
`χ` and a scalar `τ` with `|A| τ² = 1` satisfy the laws of a monoidal structure on the matrix
model, with the unit label `some 1`. -/
theorem coherent [DecidableEq A] (χ : A →* A →* kˣ) (τ : k) (hsymm : ∀ a b, χ a b = χ b a)
    (hinj : Function.Injective χ) (hτ : (Fintype.card A : k) * τ ^ 2 = 1) :
    FusionMat.Coherent fusion (fSymbol (fun a b => χ a b) τ) (fSymbolInv (fun a b => χ a b) τ)
      (some 1) :=
  ⟨fSymbol_supported _ _, fSymbol_pentagon χ τ hsymm hinj hτ, fSymbol_isInverse χ τ hsymm hinj hτ,
    fSymbol_normalized χ τ, fusion_one_left, fusion_one_right⟩

end TambaraYamagami
