import Canon.Lemmas.LMOV.Assembly.ColouredUnique
import Canon.Lemmas.LMOV.Cable.Evaluation
import Canon.Lemmas.Soergel.Coloured.Euler
import Canon.Lemmas.Soergel.Singular.Outer.CableEuler

/-!
# The Euler characteristic of the coloured homology of a closed word

The Euler characteristic of the cable of a coloured word with its letters inverted in place is
the HOMFLY-PT invariant of its closure coloured by columns, so that of the coloured homology is
too as soon as the coloured homology is computed by the cables.

## Main results

* `Soergel.Singular.eulerIdentity`.
* `Soergel.Singular.exists_isColouredEulerSeries_eq_colouredHomfly`: over any field.
* `Soergel.Singular.exists_substitution_of_forall_hasCabledSeries`.
-/

noncomputable section

open scoped Manifold

namespace Soergel.Singular

open Braid

variable {K : Type} [Field K] {n m : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

variable (K) in
/-- **The Euler characteristic of the inverted cable of a coloured word** is, up to a sign and a
monomial, the Poincaré polynomial of the blocks times the invariant of the closure coloured by
columns. -/
theorem eulerIdentity (h : endColours w μ = μ) (f : Fin m → Fin n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : Braid.IsLabelledClosure w f L) (W : (Fin m → YoungDiagram) → Homfly.AQField)
    (hW : Homfly.IsColouredHomfly L W) :
    ∃ (ε : ℤˣ) (s t w₀ : ℤ),
      mirrorSeries (eulerCharacteristic (colouredComplex K μ rfl (flipLetters w)) w₀) =
        HahnSeries.single t (((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ s) *
          intSeries (blockPoincare μ) *
          Homfly.halfPowerExpansion
            (W fun c => YoungDiagram.ofRowLens (List.replicate (μ (f c)) 1)
              (List.pairwise_replicate_of_refl).sortedGE) := by
  have hclosed : ∀ a, μ (strandPerm (flipLetters w) a) = μ a := fun a => by
    rw [strandPerm_flipLetters]
    exact colour_strandPerm_of_endColours_eq h a
  refine eulerIdentity_of_blockSum h (w₀ := 0) ?_ f L hL W hW
  rw [eulerCharacteristic_colouredComplex_of_closed K rfl hclosed]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc]
  rfl

/-- **The Euler characteristic of the coloured homology over a field** is the invariant of the
closure coloured by columns, up to a sign and a monomial, at the substitution `q ↦ -v ^ 2`,
`t ↦ a² v²`. -/
theorem exists_isColouredEulerSeries_eq_colouredHomfly {h : endColours w μ = μ}
    (hw : HasCabledSeries K μ w h) (f : Fin m → Fin n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : Braid.IsLabelledClosure w f L) (W : (Fin m → YoungDiagram) → Homfly.AQField)
    (hW : Homfly.IsColouredHomfly L W) :
    ∃ (χ : LaurentSeries (LaurentPolynomial ℤ)) (S : LaurentSeries (RatFunc ℚ)),
      IsColouredEulerSeries K μ w h χ ∧
        Homfly.IsMonomialSubstitution (-1, 0, 2) (1, 2, 2) χ S ∧ ∃ (ε : ℤˣ) (s t : ℤ),
          S = HahnSeries.single t (((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ s) *
            Homfly.halfPowerExpansion
              (W fun c => YoungDiagram.ofRowLens (List.replicate (μ (f c)) 1)
                (List.pairwise_replicate_of_refl).sortedGE) := by
  obtain ⟨_, _, _, _, he⟩ := eulerIdentity K h f L hL W hW
  exact exists_isColouredEulerSeries_of_hasCabledSeries hw he

/-- **The Euler characteristic of coloured homology from that of the cables.** -/
theorem exists_substitution_of_forall_hasCabledSeries
    (hcab : ∀ (n : ℕ) (μ : Fin n → ℕ), (∀ s, 1 ≤ μ s) → ∀ (w : List (Fin (n - 1) × Bool))
      (h : endColours w μ = μ), HasCabledSeries ℚ μ w h) :
    ∃ qImage tImage : ℤˣ × ℤ × ℤ, ∀ (n m : ℕ) (μ : Fin n → ℕ),
      (∀ s, 1 ≤ μ s) → ∀ (w : List (Fin (n - 1) × Bool)) (h : endColours w μ = μ)
        (f : Fin m → Fin n)
        (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
        Braid.IsLabelledClosure w f L →
          ∃ (W : (Fin m → YoungDiagram) → Homfly.AQField)
            (χ : LaurentSeries (LaurentPolynomial ℤ)) (S : LaurentSeries (RatFunc ℚ)),
            Homfly.IsColouredHomfly L W ∧ IsColouredEulerSeries ℚ μ w h χ ∧
              Homfly.IsMonomialSubstitution qImage tImage χ S ∧
              ∃ (ε : ℤˣ) (s t : ℤ),
                S = HahnSeries.single t (((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ s) *
                  Homfly.halfPowerExpansion
                    (W fun c => YoungDiagram.ofRowLens (List.replicate (μ (f c)) 1)
                      (List.pairwise_replicate_of_refl).sortedGE) := by
  refine ⟨(-1, 0, 2), (1, 2, 2), fun n m μ hμ w h f L hL => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hW⟩ := LMOV.Cable.exists_isColouredHomfly_colouredValue L
  obtain ⟨χ, S, hχ⟩ :=
    exists_isColouredEulerSeries_eq_colouredHomfly (hcab n μ hμ w h) f L hL _ hW
  exact ⟨_, χ, S, hW, hχ⟩

end Soergel.Singular
