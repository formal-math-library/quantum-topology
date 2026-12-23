/-
The invariants coloured by the Kirby colour do not depend on the colour module.
-/
import Canon.QuantumInvariant.WRT
import Canon.Lemmas.QuantumInvariant.ModuleIndependence
import Canon.Lemmas.QuantumInvariant.StateSum
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit

/-!
# Independence of the colour module

The Kirby colour `Ω(ζ)` and the invariants of closed braids coloured by it are computed in a
colour module: a sum of highest weight modules that contains `V_μ` for every weight `μ` of the
box, with the braiding along a reduced word of the longest element.  They do not depend on the
colour module, because the state sum of a braid word only depends on the modules of the
colours that occur (`QuantumInvariant.braidValue_eq_of_isHighestWeightSum`).

## Main results

* `WRT.Lie.quantumDim_eq_of_isHighestWeightSum`: the quantum dimension of `V_μ` is the same in
  every sum of highest weight modules that contains `V_μ`.
* `WRT.Lie.IsColourModule.kirbyColor_eq`, `WRT.Lie.IsColourModule.kirbyValue_eq`,
  `WRT.Lie.IsColourModule.surgeryValue_eq`, `WRT.Lie.IsColourModule.colouredValue_eq`: the Kirby
  colour, the invariant of a closed braid coloured by it, the value of the surgery formula and
  the invariant with given colours on the components are the same in two colour modules.
-/

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

section QuantumDim

variable {K : Type*} [Field K] (s : Kˣ) {N₁ N₂ : ℕ}
  (ρ₁ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N₁) (Fin N₁) K)
  (ρ₂ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N₂) (Fin N₂) K)
  {col₁ : Fin N₁ → I → ℤ} {col₂ : Fin N₂ → I → ℤ}

/-- The quantum dimension is the invariant of the unknot with framing zero: the state sum of the
empty word on one strand, for the colour with the coefficient `1` at `μ`. -/
theorem quantumDim_eq_braidValue_nil (c : Matrix (Fin N₁ × Fin N₁) (Fin N₁ × Fin N₁) K)
    (μ : I → ℤ) :
    IsStrongKirbyLevel.quantumDim C s ρ₁ col₁ μ =
      braidValue C s ρ₁ col₁ c ([] : List (Fin (1 - 1) × Bool))
        fun _ ν => if μ = ν then 1 else 0 := by
  rw [braidValue_nil_one, IsStrongKirbyLevel.quantumDim]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- The quantum dimension of the module `V_μ` is the same in every sum of highest weight
modules that contains it. -/
theorem quantumDim_eq_of_isHighestWeightSum (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ₁ : IsLinkValue.IsHighestWeightSum C s ρ₁ col₁)
    (hρ₂ : IsLinkValue.IsHighestWeightSum C s ρ₂ col₂) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) {μ : I → ℤ} (h₁ : μ ∈ Set.range col₁)
    (h₂ : μ ∈ Set.range col₂) :
    IsStrongKirbyLevel.quantumDim C s ρ₁ col₁ μ =
      IsStrongKirbyLevel.quantumDim C s ρ₂ col₂ μ := by
  rw [quantumDim_eq_braidValue_nil C s ρ₁ (braiding C s ρ₁ ρ₁ w₀),
    quantumDim_eq_braidValue_nil C s ρ₂ (braiding C s ρ₂ ρ₂ w₀)]
  refine braidValue_eq_of_isHighestWeightSum C s ρ₁ ρ₂ hq hρ₁ hρ₂ hw₀ hw₀ _ _ fun k ν hν => ?_
  have hμν : μ = ν := by
    by_contra h
    exact hν (if_neg h)
  subst hμν
  exact ⟨h₁, h₂⟩

end QuantumDim

variable (ζ : ℂ) {N₁ N₂ : ℕ}
  {ρ₁ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N₁) (Fin N₁) (RatFunc ℂ)}
  {ρ₂ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N₂) (Fin N₂) (RatFunc ℂ)}
  {col₁ : Fin N₁ → I → ℤ} {col₂ : Fin N₂ → I → ℤ} {w₁ w₂ : List I}

variable {C ζ} in
/-- The parameter of the quantum group over the rational functions is not a root of unity. -/
theorem IsColourModule.pow_index_pow_ne_one (h₁ : IsColourModule C ζ ρ₁ col₁ w₁) (n : ℕ)
    (hn : n ≠ 0) : ((ratParam : (RatFunc ℂ)ˣ) ^ C.index) ^ n ≠ 1 :=
  QuantumInvariant.pow_index_pow_ne_one C ratParam
    (CartanDatum.IsLongestWord.isFiniteType C h₁.2.1) not_isOfFinOrder_ratFuncX n hn

variable {C ζ} in
/-- The Kirby colour is the same in two colour modules. -/
theorem IsColourModule.kirbyColor_eq (h₁ : IsColourModule C ζ ρ₁ col₁ w₁)
    (h₂ : IsColourModule C ζ ρ₂ col₂ w₂) :
    IsStrongKirbyLevel.kirbyColor C ζ ρ₁ col₁ = IsStrongKirbyLevel.kirbyColor C ζ ρ₂ col₂ := by
  funext μ
  unfold IsStrongKirbyLevel.kirbyColor
  split_ifs with hμ
  · exact quantumDim_eq_of_isHighestWeightSum C ratParam ρ₁ ρ₂ h₁.pow_index_pow_ne_one h₁.1 h₂.1
      h₁.2.1 (h₁.2.2 hμ) (h₂.2.2 hμ)
  · rfl

variable {C ζ} in
/-- **The invariant coloured by the Kirby colour does not depend on the colour module.** On
every braid word, two colour modules, with the braidings along two reduced words of the longest
element, give the same value. -/
theorem IsColourModule.kirbyValue_eq (h₁ : IsColourModule C ζ ρ₁ col₁ w₁)
    (h₂ : IsColourModule C ζ ρ₂ col₂ w₂) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyLevel.kirbyValue C ζ ρ₁ col₁ (braiding C ratParam ρ₁ ρ₁ w₁) w =
      IsStrongKirbyLevel.kirbyValue C ζ ρ₂ col₂ (braiding C ratParam ρ₂ ρ₂ w₂) w := by
  unfold IsStrongKirbyLevel.kirbyValue IsStrongKirbyColor.value
  rw [h₁.kirbyColor_eq h₂]
  congr 1
  refine braidValue_eq_of_isHighestWeightSum C ratParam ρ₁ ρ₂ h₁.pow_index_pow_ne_one h₁.1 h₂.1
    h₁.2.1 h₂.2.1 w _ fun k μ hμ => ?_
  have hbox : μ ∈ IsStrongKirbyLevel.box C ζ := by
    by_contra hb
    exact hμ (by rw [IsStrongKirbyLevel.kirbyColor, if_neg hb])
  exact ⟨h₁.2.2 hbox, h₂.2.2 hbox⟩

variable {C ζ} in
/-- The value of the surgery formula on a braid word does not depend on the colour module. -/
theorem IsColourModule.surgeryValue_eq (h₁ : IsColourModule C ζ ρ₁ col₁ w₁)
    (h₂ : IsColourModule C ζ ρ₂ col₂ w₂) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsValue.surgeryValue C ζ ρ₁ col₁ (braiding C ratParam ρ₁ ρ₁ w₁) w =
      IsValue.surgeryValue C ζ ρ₂ col₂ (braiding C ratParam ρ₂ ρ₂ w₂) w := by
  unfold IsValue.surgeryValue
  rw [h₁.kirbyValue_eq h₂ w, h₁.kirbyValue_eq h₂ [(0, true)], h₁.kirbyValue_eq h₂ [(0, false)]]

variable {C ζ} in
/-- The invariant of a closed braid whose components carry given colours does not depend on the
colour module, when the colours are combinations of modules that occur in both. -/
theorem IsColourModule.colouredValue_eq (h₁ : IsColourModule C ζ ρ₁ col₁ w₁)
    (h₂ : IsColourModule C ζ ρ₂ col₂ w₂) {n m : ℕ} (w : List (Fin (n - 1) × Bool))
    (e : Fin m → ReshetikhinTuraev.Component w) (κ : Fin m → (I → ℤ) → RatFunc ℂ)
    (hκ : ∀ a μ, κ a μ ≠ 0 → μ ∈ Set.range col₁ ∧ μ ∈ Set.range col₂) :
    colouredValue C ζ ρ₁ col₁ w₁ w e κ = colouredValue C ζ ρ₂ col₂ w₂ w e κ := by
  unfold colouredValue
  congr 1
  refine braidValue_eq_of_isHighestWeightSum C ratParam ρ₁ ρ₂ h₁.pow_index_pow_ne_one h₁.1 h₂.1
    h₁.2.1 h₂.2.1 w _ fun k μ hμ => ?_
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  refine hκ a μ fun h0 => ha ?_
  rw [h0, ite_self]

end Lie

end WRT
