/-
The base of the induction of Hogancamp and Mellit: the complexes of the pairs `(∅, 0ⁿ)` and
`(0ᵐ, ∅)`.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMRules
import Canon.Lemmas.Soergel.Symmetrizer.HMRules.Unlink

/-!
# The base of the induction of Hogancamp and Mellit

For a family of braid words `W` with the identities of `Soergel.Symmetrizer.HMWordIdentities`,
the braids of the pairs `(∅, 0ⁿ)` and `(0ᵐ, ∅)` are trivial, and these pairs have no block. So
their complexes have the triply graded homology of a polynomial ring: it is even and free, and
its ranks are the coefficients of `((1 + a) / (1 - q)) ^ n`, the Poincaré series of the unlink.
These are the two base hypotheses of `HogancampMellit.induction_of_rules`.

## Main results

* `Soergel.KFamily.isEvenFree_hmPair_nil_left`: the complex `C(∅, 0ⁿ)`.
* `Soergel.KFamily.isEvenFree_hmPair_nil_right`: the complex `C(0ᵐ, ∅)`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer Garside HogancampMellit

variable {k : Type} [CommRing k]

namespace KFamily

variable {fam : KFamily k} {W : List Bool → List Bool → List (ℕ × Bool)}

/-- **The base of the induction of Hogancamp and Mellit, for `(∅, 0ⁿ)`**: the homology of the
complex `C(∅, 0ⁿ)` is even and free, and its ranks are the coefficients of the expansion of
`((1 + a) / (1 - q)) ^ n`. -/
theorem isEvenFree_hmPair_nil_left [Nontrivial k] (ids : HMWordIdentities W) (n : ℕ) :
    HHH.IsEvenFree (fam.hmPair W [] (List.replicate n false)) ∧ ∀ i j b : ℤ,
      (Module.finrank k (HHH (fam.hmPair W [] (List.replicate n false)) i j b) : ℚ) =
        expansionCoeff (((1 + a) / (1 - q)) ^ n) i j b := by
  have e1 : ([] : List Bool).length + (List.replicate n false).count false = n := by simp
  have s : HHH.Sim (fam.hmPair W [] (List.replicate n false)) (fam.hmComplex 0 n []) :=
    (sim_hmPair_of_eq rfl e1).trans
      (fam.sim_hmComplex_of_evalWord_eq 0 n ((ids.nil_left n).trans rfl))
  obtain ⟨hE, hr⟩ := fam.isEvenFree_hmComplex_zero_nil n
  exact ⟨s.isEvenFree hE, fun i j b => by rw [s.finrank_eq, hr]⟩

/-- **The base of the induction of Hogancamp and Mellit, for `(0ᵐ, ∅)`**: the homology of the
complex `C(0ᵐ, ∅)` is even and free, and its ranks are the coefficients of the expansion of
`((1 + a) / (1 - q)) ^ m`. -/
theorem isEvenFree_hmPair_nil_right [Nontrivial k] (ids : HMWordIdentities W) (m : ℕ) :
    HHH.IsEvenFree (fam.hmPair W (List.replicate m false) []) ∧ ∀ i j b : ℤ,
      (Module.finrank k (HHH (fam.hmPair W (List.replicate m false) []) i j b) : ℚ) =
        expansionCoeff (((1 + a) / (1 - q)) ^ m) i j b := by
  have e1 : (List.replicate m false).length + ([] : List Bool).count false = m := by simp
  have e2 : (List.replicate m false).count true = 0 := List.count_eq_zero.2 (by simp)
  have s : HHH.Sim (fam.hmPair W (List.replicate m false) []) (fam.hmComplex 0 m []) :=
    (sim_hmPair_of_eq e2 e1).trans
      (fam.sim_hmComplex_of_evalWord_eq 0 m ((ids.nil_right m).trans rfl))
  obtain ⟨hE, hr⟩ := fam.isEvenFree_hmComplex_zero_nil m
  exact ⟨s.isEvenFree hE, fun i j b => by rw [s.finrank_eq, hr]⟩

end KFamily

end Soergel
