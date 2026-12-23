import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OpenDegree
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SheafDuality

/-!
# The eigenvalues on the dual of a complex with stalks in one degree

Let a complex on the stack of a closed braid have no stalks on an open part `U`, and stalks in one
degree only on an open part `V`, where the points outside `U` are the zeros of smooth coordinates.
Near a general point of `V` outside `U`, the stalks of the dual complex are dual to those of the
complex.

## Main results

* `WebsterWilliamson.braidStack.exists_isOpen_hasEigenvaluesIn`
-/

open CategoryTheory StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

namespace braidStack

/-- Let `C` have no stalks on `U`, and stalks in degree `e` only on `V`. Let the points of `V`
outside `U` be the zeros of smooth coordinates. Near one of these points, every eigenvalue on the
stalks of `C` gives an eigenvalue on the stalks of the dual complex. -/
theorem exists_isOpen_hasEigenvaluesIn (hx : IsSmooth (universalPoint w k))
    {C : RationalComplex (braidStack w k) F E} {U V : OpenPart (braidStack w k)}
    {J : Finset (Fin w.length)} {r : ℕ} {c : Fin r → SemiInvariant (braidStack w k)} {e : ℤ}
    (hVU : ¬ V.1 ≤ U.1)
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A), x ∈ V.1 A →
      (x ∈ U.1 A ↔ Ideal.span ((fun a ↦ entry a x) '' J ∪ Set.range fun i ↦ (c i).value x) = ⊤))
    (hc : ∀ p : Chart (braidStack w k) F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (letter w k '' J ∪ c '' Set.Iio i)) ((c i).value p.point)))
    (hC : ∀ P : GeometricPoint (braidStack w k) F, P.point ∈ U.1 F →
      IsZeroAt P ((toLarge _ F E).obj C))
    (hC' : ∀ P : GeometricPoint (braidStack w k) F, P.point ∈ V.1 F →
      ∀ (s : ℕ) (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint), s ≠ 0 → ∀ j ≠ e,
        ∀ v : (largeCohomology φ j).obj ((toLarge _ F E).obj C),
          ((largeCohomology φ j).obj ((toLarge _ F E).obj C)).ρ (1, .ofAdd 1) v = v → v = 0) :
    ∃ (O : Set (PrimeSpectrum (hx.scheme F).ring)) (x₀ : CoordinateRing w k →ₐ[k] F), IsOpen O ∧
      (atlasPoint F hx x₀).prime ∈ O ∧ (atlasPoint F hx x₀).point ∈ V.1 F ∧
      (atlasPoint F hx x₀).point ∉ U.1 F ∧
      ∀ (P : GeometricPoint (braidStack w k) F) (f : P.scheme ⟶ hx.scheme F),
        Weil.spectrumMap f P.prime ∈ O → P.point ∈ V.1 F → P.point ∉ U.1 F →
        ∀ {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint), s ≠ 0 → ∀ {B},
          HasEigenvaluesIn B ((largeDual E φ (2 * (J.card + r) - e)).obj
            ((toLarge _ F E).obj C)).unop →
          HasEigenvaluesIn {α | ∃ β ∈ B, β * α = (Nat.card k ^ s : ℕ) ^ (J.card + r)}
            ((largeCohomology φ e).obj ((toLarge _ F E).obj C)) :=
  by
  obtain ⟨W, hW, hW', h₀, ⟨t⟩⟩ :=
    exists_retract_largeOpen (braidStack.isAtlas_universalPoint w k) (fun P _ ↦ hC P) hC'
  obtain ⟨O, x₀, hO, h₁, h₂, h₃, h⟩ := exists_isOpen_isDualAt hx hW hW' hVU hU hc h₀
  refine ⟨O, x₀, hO, h₁, h₂, h₃, fun P f hf hV hPU s φ _ B hB ↦ ?_⟩
  obtain ⟨i⟩ := nonempty_largeOpen_largeDual_iso φ hV E (2 * (J.card + r) - e)
  exact (((h P f hf hV hPU φ e).of_retract t).comp.of_iso i.symm
    (largeOpenStalkIso E φ hV e).symm).hasEigenvaluesIn
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ Nat.card_pos.ne'))) hB

end braidStack

end WebsterWilliamson
