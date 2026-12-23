/-
The levels at which the Kirby colour of a simple Lie algebra is a strong Kirby colour.
-/
import Canon.QuantumInvariant.WRT
import Canon.Lemmas.QuantumInvariant.ColourModule
import Canon.Lemmas.QuantumInvariant.QuantumDimRing

/-!
# The set of strong Kirby levels

The colour `Ω(ζ) = ∑ dim_q (V_μ) V_μ` has coefficients in `ℂ[v, v⁻¹]` and its support is the whole
box: the quantum dimension of `V_μ` takes the value `dim V_μ` at `X = 1`.  So a sum of highest
weight modules contains the modules of `Ω(ζ)` exactly when it is a colour module, and `ζ` is a
strong Kirby level exactly when the invariants coloured by `Ω(ζ)` in every colour module have the
properties of a strong Kirby colour.

## Main results

* `WRT.Lie.quantumDim_mem_coeffRing`: quantum dimensions lie in `ℂ[v, v⁻¹]`.
* `WRT.Lie.IsColourModule.support_kirbyColor`: the support of `Ω(ζ)` is the box.
* `WRT.Lie.isStrongKirbyLevel_iff`: the properties in every colour module.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ}

/-- **Quantum dimensions are Laurent polynomials in `v`.**  In a sum of highest weight modules
the trace of `K_{-2ρ}` on a block is a combination, with natural coefficients, of powers of
`v = s ^ D`. -/
theorem quantumDim_mem_coeffRing (hC : C.IsFiniteType)
    (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col) (μ : I → ℤ) :
    IsStrongKirbyLevel.quantumDim C ratParam ρ col μ ∈ IsStrongKirbyColor.coeffRing C :=
  QuantumInvariant.sum_K_mem_adjoin ℂ
    (QuantumInvariant.pow_index_pow_ne_one C ratParam hC not_isOfFinOrder_ratFuncX) hρ μ _

variable {ζ : ℂ} {w₀ : List I}

/-- The coefficient of `Ω(ζ)` at a weight of the box is not zero: its value at `X = 1` is the
dimension of the module. -/
theorem IsColourModule.kirbyColor_ne_zero (h : IsColourModule C ζ ρ col w₀) {μ : I → ℤ}
    (hμ : μ ∈ IsStrongKirbyLevel.box C ζ) :
    IsStrongKirbyLevel.kirbyColor C ζ ρ col μ ≠ 0 := by
  intro h0
  rw [IsStrongKirbyLevel.kirbyColor, if_pos hμ] at h0
  exact sum_K_neg_twoRho_ne_zero (CartanDatum.IsLongestWord.isFiniteType C h.2.1) h.1
    (h.2.2 hμ) h0

/-- The support of `Ω(ζ)` is the box. -/
theorem IsColourModule.support_kirbyColor (h : IsColourModule C ζ ρ col w₀) :
    Function.support (IsStrongKirbyLevel.kirbyColor C ζ ρ col) =
      IsStrongKirbyLevel.box C ζ := by
  ext μ
  refine ⟨fun hμ => ?_, fun hμ => h.kirbyColor_ne_zero hμ⟩
  by_contra hb
  exact hμ (by rw [IsStrongKirbyLevel.kirbyColor, if_neg hb])

/-- In a colour module `Ω(ζ)` is a colour: finitely many dominant weights, with coefficients in
`ℂ[v, v⁻¹]`. -/
theorem IsColourModule.isColour_kirbyColor (h : IsColourModule C ζ ρ col w₀) :
    (Function.support (IsStrongKirbyLevel.kirbyColor C ζ ρ col)).Finite ∧
      (∀ μ ∈ Function.support (IsStrongKirbyLevel.kirbyColor C ζ ρ col), ∀ i, 0 ≤ μ i) ∧
      ∀ μ, IsStrongKirbyLevel.kirbyColor C ζ ρ col μ ∈ IsStrongKirbyColor.coeffRing C := by
  refine ⟨?_, ?_, fun μ => ?_⟩
  · rw [h.support_kirbyColor]
    exact (Set.finite_range col).subset h.2.2
  · rw [h.support_kirbyColor]
    exact fun μ hμ i => (hμ i).1
  · rw [IsStrongKirbyLevel.kirbyColor]
    split_ifs
    · exact quantumDim_mem_coeffRing (CartanDatum.IsLongestWord.isFiniteType C h.2.1) h.1 μ
    · exact Subalgebra.zero_mem _

/-- **The strong Kirby levels.**  The number `ζ` is a strong Kirby level exactly when `C` is
simple, `ζ` is a root of unity, a colour module exists, and in every colour module the invariants
coloured by `Ω(ζ)` do not vanish on the unknots with framing `±1`, are invariant under isotopy of
framed links without orientation and under handle slides, and have the strong form of the handle
slide. -/
theorem isStrongKirbyLevel_iff :
    IsStrongKirbyLevel C ζ ↔ C.IsSimple ∧ IsOfFinOrder ζ ∧
    (∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I), IsColourModule C ζ ρ col w₀) ∧
    ∀ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I),
      IsColourModule C ζ ρ col w₀ →
        IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀)
            ([(0, true)] : List (Fin (2 - 1) × Bool)) ≠ 0 ∧
        IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀)
            ([(0, false)] : List (Fin (2 - 1) × Bool)) ≠ 0 ∧
        ∀ (n n' m m' : ℕ) (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
          (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
          (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m')
          (e : Fin m → ReshetikhinTuraev.Component w)
          (e' : Fin m' → ReshetikhinTuraev.Component w'),
          Braid.IsFramedClosure w L e → Braid.IsFramedClosure w' L' e' →
            (L.IsotopicB L' →
              IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w =
                IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w') ∧
            (Kirby.IsHandleSlide L L' →
              IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w =
                IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w') ∧
            ∀ (f : Fin m ≃ Fin m') (i j : Fin m) (β : Fin m → I → ℤ),
              Kirby.IsHandleSlideAt f i j L L' →
              Kirby.Codirected (L'.toLink.component (f i)) (L.toLink.component i) →
              (∀ a, a ≠ j → C.toWeight (β a) ∈ Set.range col) →
                colouredValue C ζ ρ col w₀ w e
                    (fun a => if a = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col
                      else Pi.single (C.toWeight (β a)) 1) =
                  colouredValue C ζ ρ col w₀ w' e'
                    (fun b => if f.symm b = j then IsStrongKirbyLevel.kirbyColor C ζ ρ col
                      else Pi.single (C.toWeight (β (f.symm b))) 1) := by
  constructor
  · rintro ⟨N₀, ρ₀, col₀, v₀, h₀, hC, hζ, -, hall⟩
    refine ⟨hC, hζ, ⟨N₀, ρ₀, col₀, v₀, h₀⟩, fun N ρ col w₀ h => ?_⟩
    have hk := h.kirbyColor_eq h₀
    have hsub : Function.support (IsStrongKirbyLevel.kirbyColor C ζ ρ₀ col₀) ⊆ Set.range col := by
      rw [← hk, h.support_kirbyColor]
      exact h.2.2
    simpa only [IsStrongKirbyLevel.kirbyValue, hk] using hall N ρ col w₀ h.1 h.2.1 hsub
  · rintro ⟨hC, hζ, ⟨N₀, ρ₀, col₀, v₀, h₀⟩, hall⟩
    refine ⟨N₀, ρ₀, col₀, v₀, h₀, hC, hζ, h₀.isColour_kirbyColor,
      fun N ρ col w₀ hρ hw hsub => ?_⟩
    rw [h₀.support_kirbyColor] at hsub
    have h : IsColourModule C ζ ρ col w₀ := ⟨hρ, hw, hsub⟩
    rw [← h.kirbyColor_eq h₀]
    exact hall N ρ col w₀ h

end Lie

end WRT
