/-
The dotted annuli keep the order of the colours of parallels.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringAnnuli
import Canon.Lemmas.StatementNotions.CabledColimit.ColourDots

/-!
# The order of parallels

In the theory of colourings the relations of the dotted annuli keep the colours of the first two
parallels of a knot, while a braid exchanges them.  So the relations of the braids do not follow from
those of the annuli.

## Main result

* `StatementNotions.exists_orderFunctional`: the value at a colouring of two parallels, extended to all
  cables so that the dotted annuli keep it.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna FloerLinks.ColouringTheory

noncomputable section

namespace StatementNotions

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

theorem two_le_multiplicity (q : Multiplicity fun _ : Fin 1 => (2 : ℤ)) : 2 ≤ q.1.1 0 := by
  have h : (q.1.1 0 : ℤ) - q.1.2 0 = 2 := q.2 0
  omega

/-- The colours of the first two parallels. -/
def firstColours {C : Type*} (q : Multiplicity fun _ : Fin 1 => (2 : ℤ)) (χ : Strand q.1 → C)
    (j : Fin 2) : C :=
  χ ⟨0, .inl (j.castLE (two_le_multiplicity q))⟩

theorem firstColours_extendColours {C : Type*} (q : Multiplicity fun _ : Fin 1 => (2 : ℤ))
    (i : Fin 1) (c : C) (χ : Strand q.1 → C) :
    firstColours (q.addPair i) (extendColours i c χ) = firstColours q χ :=
  funext fun j => extendColours_old i c χ ⟨0, .inl (j.castLE (two_le_multiplicity q))⟩

open scoped Classical in
/-- **The order of the colours of two parallels**: there is a linear map on the sum of the cables of
class `2` of a knot that vanishes on the relators of the dotted annuli and adds up the values of a
class at the colourings whose first two parallels have the colours `χ`. -/
theorem exists_orderFunctional {C : Type} [Fintype C] (S : Knot.Tube L) (χ : Fin 2 → C) :
    ∃ Φ : CableSum (colouringTheory C ℚ) S (fun _ => 2) →ₗ[ℚ] ℚ,
      (∀ r ∈ annulusRelators (colouringTheory C ℚ) S fun _ => 2, Φ r = 0) ∧
      ∀ (q : Multiplicity fun _ : Fin 1 => (2 : ℤ)) (d : ℤ × ℤ)
        (v : (colouringTheory C ℚ).space (cable S q.1) d),
        Φ (DirectSum.of (fun q : Multiplicity (fun _ : Fin 1 => (2 : ℤ)) × (ℤ × ℤ) =>
          (colouringTheory C ℚ).space (cable S q.1.1) q.2) (q, d) v) =
            ∑ ψ with firstColours q ψ = χ, values C ℚ (cable S q.1) d v ((colours S).symm ψ) := by
  let w : ∀ q : Multiplicity fun _ : Fin 1 => (2 : ℤ), (Strand q.1 → C) → ℚ := fun q ψ =>
    if firstColours q ψ = χ then 1 else 0
  let Φ : CableSum (colouringTheory C ℚ) S (fun _ => 2) →ₗ[ℚ] ℚ :=
    DirectSum.toModule ℚ _ _ fun q =>
      Fintype.linearCombination ℚ (w q.1) ∘ₗ
        LinearMap.funLeft ℚ ℚ (fun ψ : Strand q.1.1 → C => (colours S).symm ψ) ∘ₗ
          values C ℚ (cable S q.1.1) q.2
  have hΦ : ∀ (q : Multiplicity fun _ : Fin 1 => (2 : ℤ)) (d : ℤ × ℤ)
      (v : (colouringTheory C ℚ).space (cable S q.1) d),
      Φ (DirectSum.of (fun q : Multiplicity (fun _ : Fin 1 => (2 : ℤ)) × (ℤ × ℤ) =>
        (colouringTheory C ℚ).space (cable S q.1.1) q.2) (q, d) v) =
          ∑ ψ, values C ℚ (cable S q.1) d v ((colours S).symm ψ) • w q ψ := fun q d v => by
    rw [← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof]
    rfl
  refine ⟨Φ, ?_, fun q d v => (hΦ q d v).trans ?_⟩
  · rintro r ⟨k, i, E, x, d, v, hx, hE, rfl⟩
    rw [map_sub, sub_eq_zero]
    refine (hΦ k d v).trans (Eq.trans ?_ (hΦ (k.addPair i) _ _).symm)
    refine (sum_values_dottedAnnulus hE (isDot_iff.1 hx) d v (w := w (k.addPair i)) (w' := w k)
      fun c ψ => ?_).symm
    exact if_congr (congrArg (· = χ) (firstColours_extendColours k i c ψ)).to_iff rfl rfl
  · simp [w, Finset.sum_filter]

end StatementNotions

end
