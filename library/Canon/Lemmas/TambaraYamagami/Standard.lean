/-
The standard F-symbols of the Tambara–Yamagami categories solve the pentagon system.

For a commutative group `A`, a symmetric non-degenerate bicharacter `χ` and a scalar `τ` with
`|A| τ² = 1`, the F-symbols `fSymbol χ τ` are supported on the fusion rules, normalised with
respect to the unit, invertible blockwise with inverse `fSymbolInv χ τ`, and satisfy the
pentagon equation.
-/
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Canon.Lemmas.TambaraYamagami.Classification
import Canon.Lemmas.TambaraYamagami.Components

namespace TambaraYamagami

open FSymbol

variable {A : Type*} {k : Type*}

/-- The standard F-symbols are supported on the Tambara–Yamagami fusion rules. -/
theorem fSymbol_supported [Group A] [DecidableEq A] [Field k] (χ : A → A → kˣ) (τ : k) :
    Supported fusion (fSymbol χ τ) := by
  intro s t u v x y
  rcases s with _ | a <;> rcases t with _ | b <;> rcases u with _ | c <;> rcases v with _ | d <;>
    rcases x with _ | x <;> rcases y with _ | y <;> simp [fSymbol, fusion]
  rintro rfl rfl rfl
  simp [mul_assoc]

variable [CommGroup A] [DecidableEq A] [Field k] (χ : A →* A →* kˣ) (τ : k)

/-- The standard F-symbols are normalised with respect to the unit label. -/
theorem fSymbol_normalized : Normalized fusion (some 1) (fSymbol (fun a b => χ a b) τ) := by
  intro s t v h
  rcases s with _ | a <;> rcases t with _ | b
  · rcases v with _ | c
    · exact absurd rfl h
    · simp [fSymbol]
  · subst h
    simp [fSymbol]
  · subst h
    simp [fSymbol]
  · subst h
    simp [fSymbol]

/-- Orthogonality: for a symmetric non-degenerate bicharacter, the sum of `χ(y, g)` over `y` is
`|A|` if `g = 1` and `0` otherwise. -/
theorem sum_bicharacter [Fintype A] (hsymm : ∀ a b, χ a b = χ b a) (hinj : Function.Injective χ)
    (g : A) : ∑ y, ((χ y g : kˣ) : k) = if g = 1 then (Fintype.card A : k) else 0 := by
  classical
  have e1 : ∑ y, ((χ y g : kˣ) : k) = ∑ y, ((Units.coeHom k).comp (χ g)) y :=
    Finset.sum_congr rfl (fun y _ => by rw [hsymm y g]; rfl)
  have e2 : (Units.coeHom k).comp (χ g) = 1 ↔ g = 1 := by
    constructor
    · intro h
      apply hinj
      rw [map_one]
      ext y
      have h1 := DFunLike.congr_fun h y
      simpa using h1
    · rintro rfl
      ext y
      simp
  rw [e1, sum_hom_units]
  simp only [e2]
  split_ifs <;> simp

/-- The pentagon equation for the standard F-symbols, labels of type `AAAA`. -/
theorem fSymbol_pent_AAAA (a b c d e x y q p : A) :
    fSymbol (fun a b => χ a b) τ (some x) (some c) (some d) (some e) (some y) (some q) *
      fSymbol (fun a b => χ a b) τ (some a) (some b) (some q) (some e) (some x) (some p) =
      fSymbol (fun a b => χ a b) τ (some a) (some b) (some c) (some y) (some x) (some (b * c)) *
        fSymbol (fun a b => χ a b) τ (some a) (some (b * c)) (some d) (some e) (some y) (some p) *
        fSymbol (fun a b => χ a b) τ (some b) (some c) (some d) (some p) (some (b * c))
          (some q) := by
  simp only [fSymbol]
  split_ifs <;> simp_all [mul_assoc]

/-- The pentagon equation for the standard F-symbols, labels of type `AAAM`. -/
theorem fSymbol_pent_AAAM (a b c x y : A) :
    fSymbol (fun a b => χ a b) τ (some x) (some c) none none (some y) none *
      fSymbol (fun a b => χ a b) τ (some a) (some b) none none (some x) none =
      fSymbol (fun a b => χ a b) τ (some a) (some b) (some c) (some y) (some x) (some (b * c)) *
        fSymbol (fun a b => χ a b) τ (some a) (some (b * c)) none none (some y) none *
        fSymbol (fun a b => χ a b) τ (some b) (some c) none none (some (b * c)) none := by
  simp only [fSymbol]
  split_ifs <;> simp_all [mul_assoc]

/-- The pentagon equation for the standard F-symbols, labels of type `AAMA`. -/
theorem fSymbol_pent_AAMA (a b d x : A) :
    fSymbol (fun a b => χ a b) τ (some x) none (some d) none none none *
      fSymbol (fun a b => χ a b) τ (some a) (some b) none none (some x) none =
      fSymbol (fun a b => χ a b) τ (some a) (some b) none none (some x) none *
        fSymbol (fun a b => χ a b) τ (some a) none (some d) none none none *
        fSymbol (fun a b => χ a b) τ (some b) none (some d) none none none := by
  simp only [fSymbol]
  split_ifs with h
  · subst h
    simp [map_mul]
  · simp

/-- The pentagon equation for the standard F-symbols, labels of type `AAMM`. -/
theorem fSymbol_pent_AAMM (a b e x q p : A) :
    fSymbol (fun a b => χ a b) τ (some x) none none (some e) none (some q) *
      fSymbol (fun a b => χ a b) τ (some a) (some b) (some q) (some e) (some x) (some p) =
      fSymbol (fun a b => χ a b) τ (some a) (some b) none none (some x) none *
        fSymbol (fun a b => χ a b) τ (some a) none none (some e) none (some p) *
        fSymbol (fun a b => χ a b) τ (some b) none none (some p) none (some q) := by
  simp only [fSymbol]
  split_ifs <;> simp_all [mul_assoc]

/-- The pentagon equation for the standard F-symbols, labels of type `AMAA`. -/
theorem fSymbol_pent_AMAA (a c d q : A) :
    fSymbol (fun a b => χ a b) τ none (some c) (some d) none none (some q) *
      fSymbol (fun a b => χ a b) τ (some a) none (some q) none none none =
      fSymbol (fun a b => χ a b) τ (some a) none (some c) none none none *
        fSymbol (fun a b => χ a b) τ (some a) none (some d) none none none *
        fSymbol (fun a b => χ a b) τ none (some c) (some d) none none (some q) := by
  simp only [fSymbol]
  split_ifs with h
  · subst h
    simp [map_mul]
  · simp

/-- The pentagon equation for the standard F-symbols, labels of type `AMAM`. -/
theorem fSymbol_pent_AMAM (hsymm : ∀ a b, χ a b = χ b a) (a c e p : A) :
    fSymbol (fun a b => χ a b) τ none (some c) none (some e) none none *
      fSymbol (fun a b => χ a b) τ (some a) none none (some e) none (some p) =
      fSymbol (fun a b => χ a b) τ (some a) none (some c) none none none *
        fSymbol (fun a b => χ a b) τ (some a) none none (some e) none (some p) *
        fSymbol (fun a b => χ a b) τ none (some c) none (some p) none none := by
  simp only [fSymbol]
  split_ifs with h
  · subst h
    simp [map_mul, hsymm c a]
  · simp

/-- The pentagon equation for the standard F-symbols, labels of type `AMMA`. -/
theorem fSymbol_pent_AMMA [Fintype A] (a d e y p : A) :
    fSymbol (fun a b => χ a b) τ none none (some d) (some e) (some y) none *
      fSymbol (fun a b => χ a b) τ (some a) none none (some e) none (some p) =
      ∑ r : A, fSymbol (fun a b => χ a b) τ (some a) none none (some y) none (some r) *
        fSymbol (fun a b => χ a b) τ (some a) (some r) (some d) (some e) (some y) (some p) *
        fSymbol (fun a b => χ a b) τ none none (some d) (some p) (some r) none := by
  simp only [fSymbol]
  rw [Finset.sum_eq_single (a⁻¹ * y)]
  · simp only [mul_inv_cancel_left, true_and, if_true, one_mul]
    by_cases h1 : p = a⁻¹ * y * d
    · subst h1
      by_cases h2 : e = y * d
      · subst h2
        simp [mul_assoc]
      · simp [h2]
    · have h3 : e = y * d → e ≠ a * p := fun h4 h5 =>
        h1 (by rw [mul_assoc, ← h4, h5, inv_mul_cancel_left])
      by_cases h2 : e = y * d
      · simp [h1, h3 h2]
      · simp [h1, h2]
  · intro r _ hr
    have hy : y ≠ a * r := fun h => hr (by rw [h, inv_mul_cancel_left])
    simp [hy]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The pentagon equation for the standard F-symbols, labels of type `AMMM`. -/
theorem fSymbol_pent_AMMM [Fintype A] (a y q : A) :
    fSymbol (fun a b => χ a b) τ none none none none (some y) (some q) *
      fSymbol (fun a b => χ a b) τ (some a) none (some q) none none none =
      ∑ r : A, fSymbol (fun a b => χ a b) τ (some a) none none (some y) none (some r) *
        fSymbol (fun a b => χ a b) τ (some a) (some r) none none (some y) none *
        fSymbol (fun a b => χ a b) τ none none none none (some r) (some q) := by
  simp only [fSymbol]
  rw [Finset.sum_eq_single (a⁻¹ * y)]
  · simp [map_mul, map_inv]
    field_simp
  · intro r _ hr
    have hy : y ≠ a * r := fun h => hr (by rw [h, inv_mul_cancel_left])
    simp [hy]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The pentagon equation for the standard F-symbols, labels of type `MAAA`. -/
theorem fSymbol_pent_MAAA (b c d q p : A) :
    fSymbol (fun a b => χ a b) τ none (some c) (some d) none none (some q) *
      fSymbol (fun a b => χ a b) τ none (some b) (some q) none none (some p) =
      fSymbol (fun a b => χ a b) τ none (some b) (some c) none none (some (b * c)) *
        fSymbol (fun a b => χ a b) τ none (some (b * c)) (some d) none none (some p) *
        fSymbol (fun a b => χ a b) τ (some b) (some c) (some d) (some p) (some (b * c))
          (some q) := by
  simp only [fSymbol]
  split_ifs <;> simp_all [mul_assoc]

/-- The pentagon equation for the standard F-symbols, labels of type `MAAM`. -/
theorem fSymbol_pent_MAAM (b c e : A) :
    fSymbol (fun a b => χ a b) τ none (some c) none (some e) none none *
      fSymbol (fun a b => χ a b) τ none (some b) none (some e) none none =
      fSymbol (fun a b => χ a b) τ none (some b) (some c) none none (some (b * c)) *
        fSymbol (fun a b => χ a b) τ none (some (b * c)) none (some e) none none *
        fSymbol (fun a b => χ a b) τ (some b) (some c) none none (some (b * c)) none := by
  simp [fSymbol, map_mul, mul_comm]

/-- The pentagon equation for the standard F-symbols, labels of type `MAMA`. -/
theorem fSymbol_pent_MAMA (b d e y : A) :
    fSymbol (fun a b => χ a b) τ none none (some d) (some e) (some y) none *
      fSymbol (fun a b => χ a b) τ none (some b) none (some e) none none =
      fSymbol (fun a b => χ a b) τ none (some b) none (some y) none none *
        fSymbol (fun a b => χ a b) τ none none (some d) (some e) (some y) none *
        fSymbol (fun a b => χ a b) τ (some b) none (some d) none none none := by
  simp only [fSymbol]
  split_ifs with h
  · subst h
    simp [map_mul]
  · simp

/-- The pentagon equation for the standard F-symbols, labels of type `MAMM`. -/
theorem fSymbol_pent_MAMM (hsymm : ∀ a b, χ a b = χ b a) (b y q p : A) :
    fSymbol (fun a b => χ a b) τ none none none none (some y) (some q) *
      fSymbol (fun a b => χ a b) τ none (some b) (some q) none none (some p) =
      fSymbol (fun a b => χ a b) τ none (some b) none (some y) none none *
        fSymbol (fun a b => χ a b) τ none none none none (some y) (some p) *
        fSymbol (fun a b => χ a b) τ (some b) none none (some p) none (some q) := by
  simp only [fSymbol]
  split_ifs with h
  · subst h
    simp [map_mul, hsymm y b]
    field_simp
  · simp

/-- The pentagon equation for the standard F-symbols, labels of type `MMAA`. -/
theorem fSymbol_pent_MMAA (c d e x y q : A) :
    fSymbol (fun a b => χ a b) τ (some x) (some c) (some d) (some e) (some y) (some q) *
      fSymbol (fun a b => χ a b) τ none none (some q) (some e) (some x) none =
      fSymbol (fun a b => χ a b) τ none none (some c) (some y) (some x) none *
        fSymbol (fun a b => χ a b) τ none none (some d) (some e) (some y) none *
        fSymbol (fun a b => χ a b) τ none (some c) (some d) none none (some q) := by
  simp only [fSymbol]
  split_ifs <;> simp_all [mul_assoc]

/-- The pentagon equation for the standard F-symbols, labels of type `MMAM`. -/
theorem fSymbol_pent_MMAM (c x y p : A) :
    fSymbol (fun a b => χ a b) τ (some x) (some c) none none (some y) none *
      fSymbol (fun a b => χ a b) τ none none none none (some x) (some p) =
      fSymbol (fun a b => χ a b) τ none none (some c) (some y) (some x) none *
        fSymbol (fun a b => χ a b) τ none none none none (some y) (some p) *
        fSymbol (fun a b => χ a b) τ none (some c) none (some p) none none := by
  simp only [fSymbol]
  split_ifs with h
  · subst h
    simp [map_mul]
    field_simp
  · simp

/-- The pentagon equation for the standard F-symbols, labels of type `MMMA`. -/
theorem fSymbol_pent_MMMA [Fintype A] (d x p : A) :
    fSymbol (fun a b => χ a b) τ (some x) none (some d) none none none *
      fSymbol (fun a b => χ a b) τ none none none none (some x) (some p) =
      ∑ r : A, fSymbol (fun a b => χ a b) τ none none none none (some x) (some r) *
        fSymbol (fun a b => χ a b) τ none (some r) (some d) none none (some p) *
        fSymbol (fun a b => χ a b) τ none none (some d) (some p) (some r) none := by
  simp only [fSymbol]
  rw [Finset.sum_eq_single (p * d⁻¹)]
  · simp [map_mul, map_inv]
    field_simp
  · intro r _ hr
    have hp : p ≠ r * d := fun h => hr (by rw [h, mul_inv_cancel_right])
    simp [hp]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The pentagon equation for the standard F-symbols, labels of type `MMMM`. -/
theorem fSymbol_pent_MMMM [Fintype A] (hsymm : ∀ a b, χ a b = χ b a)
    (hinj : Function.Injective χ) (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (e x q : A) :
    fSymbol (fun a b => χ a b) τ (some x) none none (some e) none (some q) *
      fSymbol (fun a b => χ a b) τ none none (some q) (some e) (some x) none =
      ∑ r : A, fSymbol (fun a b => χ a b) τ none none none none (some x) (some r) *
        fSymbol (fun a b => χ a b) τ none (some r) none (some e) none none *
        fSymbol (fun a b => χ a b) τ none none none none (some r) (some q) := by
  simp only [fSymbol]
  have e1 : ∀ r : A, τ * ((χ x r)⁻¹ : kˣ) * χ r e * (τ * ((χ r q)⁻¹ : kˣ)) =
      τ ^ 2 * (χ r (x⁻¹ * e * q⁻¹) : kˣ) := by
    intro r
    rw [hsymm x r]
    simp only [map_mul, map_inv, Units.val_mul]
    ring
  rw [Finset.sum_congr rfl (fun r _ => e1 r), ← Finset.mul_sum, sum_bicharacter χ hsymm hinj]
  by_cases h : e = x * q
  · subst h
    simp [mul_comm, hτ]
  · have h1 : x⁻¹ * e * q⁻¹ ≠ 1 := fun h2 => h (by
      rw [mul_inv_eq_one, inv_mul_eq_iff_eq_mul] at h2
      exact h2)
    simp [h, h1]

/-- The standard F-symbols satisfy the pentagon equation. -/
theorem fSymbol_pentagon [Fintype A] (hsymm : ∀ a b, χ a b = χ b a) (hinj : Function.Injective χ)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1) : Pentagon (fSymbol (fun a b => χ a b) τ) := by
  have hs := fSymbol_supported (fun a b => χ a b) τ
  intro s t u w v x y q p
  rcases t with _ | b <;> rcases u with _ | c
  · rw [sum_pent_none_none hs]
    rcases s with _ | a <;> rcases w with _ | d
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_MMMM χ τ hsymm hinj hτ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_MMMA χ τ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_AMMM χ τ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_AMMA χ τ _ _ _ _ _
  · rw [sum_pent_none_some hs]
    rcases s with _ | a <;> rcases w with _ | d
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_MMAM χ τ _ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_MMAA χ τ _ _ _ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_AMAM χ τ hsymm _ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_AMAA χ τ _ _ _ _
  · rw [sum_pent_some_none hs]
    rcases s with _ | a <;> rcases w with _ | d
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_MAMM χ τ hsymm _ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_MAMA χ τ _ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_AAMM χ τ _ _ _ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_AAMA χ τ _ _ _ _
  · rw [sum_pent_some_some hs]
    rcases s with _ | a <;> rcases w with _ | d
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_MAAM χ τ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_MAAA χ τ _ _ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_AAAM χ τ _ _ _ _ _
    · rcases v with _ | e <;> rcases x with _ | x <;> rcases y with _ | y <;>
        rcases q with _ | q <;> rcases p with _ | p <;>
        first
        | (simp [fSymbol]; done)
        | exact fSymbol_pent_AAAA χ τ _ _ _ _ _ _ _ _ _

/-- The standard F-symbols times their inverses, labels of type `AAA`. -/
theorem fSymbol_mul_inv_AAA [Fintype A] (a b c d x x' : A) :
    ∑ y, fSymbol (fun a b => χ a b) τ (some a) (some b) (some c) (some d) (some x) y *
        fSymbolInv (fun a b => χ a b) τ (some a) (some b) (some c) (some d) y (some x') =
      if (some x) = some x' ∧ fusion (some a) (some b) (some x) ∧
        fusion (some x) (some c) (some d) then 1 else 0 := by
  rw [Fintype.sum_option, Finset.sum_eq_single (b * c)]
  · simp only [fSymbol, fSymbolInv, fusion]
    split_ifs <;> simp_all [mul_assoc]
  · intro r _ hr
    simp [fSymbol, hr]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The inverses of the standard F-symbols times the F-symbols, labels of type `AAA`. -/
theorem fSymbol_inv_mul_AAA [Fintype A] (a b c d y y' : A) :
    ∑ x, fSymbolInv (fun a b => χ a b) τ (some a) (some b) (some c) (some d) (some y) x *
        fSymbol (fun a b => χ a b) τ (some a) (some b) (some c) (some d) x (some y') =
      if (some y) = some y' ∧ fusion (some b) (some c) (some y) ∧
        fusion (some a) (some y) (some d) then 1 else 0 := by
  rw [Fintype.sum_option, Finset.sum_eq_single (a * b)]
  · simp only [fSymbol, fSymbolInv, fusion]
    split_ifs <;> simp_all [mul_assoc]
  · intro r _ hr
    simp [fSymbol, hr]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The standard F-symbols times their inverses, labels of type `AAM`. -/
theorem fSymbol_mul_inv_AAM [Fintype A] (a b x x' : A) :
    ∑ y, fSymbol (fun a b => χ a b) τ (some a) (some b) none none (some x) y *
        fSymbolInv (fun a b => χ a b) τ (some a) (some b) none none y (some x') =
      if (some x) = some x' ∧ fusion (some a) (some b) (some x) ∧
        fusion (some x) none none then 1 else 0 := by
  rw [Fintype.sum_option]
  simp only [fSymbol, fSymbolInv, fusion]
  split_ifs <;> simp_all

/-- The standard F-symbols times their inverses, labels of type `AMM`. -/
theorem fSymbol_mul_inv_AMM [Fintype A] (a d : A) :
    ∑ y, fSymbol (fun a b => χ a b) τ (some a) none none (some d) none y *
        fSymbolInv (fun a b => χ a b) τ (some a) none none (some d) y none =
      if (none : Option A) = none ∧ fusion (some a) none none ∧
        fusion none none (some d) then 1 else 0 := by
  rw [Fintype.sum_option, Finset.sum_eq_single (a⁻¹ * d)]
  · simp [fSymbol, fSymbolInv, fusion]
  · intro r _ hr
    have hd : d ≠ a * r := fun h => hr (by rw [h, inv_mul_cancel_left])
    simp [fSymbol, hd]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The inverses of the standard F-symbols times the F-symbols, labels of type `AMM`. -/
theorem fSymbol_inv_mul_AMM [Fintype A] (a d y y' : A) :
    ∑ x, fSymbolInv (fun a b => χ a b) τ (some a) none none (some d) (some y) x *
        fSymbol (fun a b => χ a b) τ (some a) none none (some d) x (some y') =
      if (some y) = some y' ∧ fusion none none (some y) ∧
        fusion (some a) (some y) (some d) then 1 else 0 := by
  rw [Fintype.sum_option]
  simp only [fSymbol, fSymbolInv, fusion]
  split_ifs <;> simp_all

/-- The inverses of the standard F-symbols times the F-symbols, labels of type `MAA`. -/
theorem fSymbol_inv_mul_MAA [Fintype A] (b c y y' : A) :
    ∑ x, fSymbolInv (fun a b => χ a b) τ none (some b) (some c) none (some y) x *
        fSymbol (fun a b => χ a b) τ none (some b) (some c) none x (some y') =
      if (some y) = some y' ∧ fusion (some b) (some c) (some y) ∧
        fusion none (some y) none then 1 else 0 := by
  rw [Fintype.sum_option]
  simp only [fSymbol, fSymbolInv, fusion]
  split_ifs <;> simp_all

/-- The standard F-symbols times their inverses, labels of type `MMA`. -/
theorem fSymbol_mul_inv_MMA [Fintype A] (c d x x' : A) :
    ∑ y, fSymbol (fun a b => χ a b) τ none none (some c) (some d) (some x) y *
        fSymbolInv (fun a b => χ a b) τ none none (some c) (some d) y (some x') =
      if (some x) = some x' ∧ fusion none none (some x) ∧
        fusion (some x) (some c) (some d) then 1 else 0 := by
  rw [Fintype.sum_option]
  simp only [fSymbol, fSymbolInv, fusion]
  split_ifs <;> simp_all

/-- The inverses of the standard F-symbols times the F-symbols, labels of type `MMA`. -/
theorem fSymbol_inv_mul_MMA [Fintype A] (c d : A) :
    ∑ x, fSymbolInv (fun a b => χ a b) τ none none (some c) (some d) none x *
        fSymbol (fun a b => χ a b) τ none none (some c) (some d) x none =
      if (none : Option A) = none ∧ fusion none (some c) none ∧
        fusion none none (some d) then 1 else 0 := by
  rw [Fintype.sum_option, Finset.sum_eq_single (d * c⁻¹)]
  · simp [fSymbol, fSymbolInv, fusion]
  · intro r _ hr
    have hd : d ≠ r * c := fun h => hr (by rw [h, mul_inv_cancel_right])
    simp [fSymbol, hd]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The standard F-symbols times their inverses, labels of type `MMM`. -/
theorem fSymbol_mul_inv_MMM [Fintype A] (hsymm : ∀ a b, χ a b = χ b a)
    (hinj : Function.Injective χ) (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (x x' : A) :
    ∑ y, fSymbol (fun a b => χ a b) τ none none none none (some x) y *
        fSymbolInv (fun a b => χ a b) τ none none none none y (some x') =
      if (some x) = some x' ∧ fusion none none (some x) ∧
        fusion (some x) none none then 1 else 0 := by
  rw [Fintype.sum_option]
  have e1 : ∀ r : A, fSymbol (fun a b => χ a b) τ none none none none (some x) (some r) *
      fSymbolInv (fun a b => χ a b) τ none none none none (some r) (some x') =
      τ ^ 2 * (χ r (x⁻¹ * x') : kˣ) := by
    intro r
    simp only [fSymbol, fSymbolInv]
    rw [hsymm x r]
    simp only [map_mul, map_inv, Units.val_mul]
    ring
  rw [Finset.sum_congr rfl (fun r _ => e1 r), ← Finset.mul_sum, sum_bicharacter χ hsymm hinj]
  by_cases h : x = x'
  · subst h
    simp [fSymbol, fusion, mul_comm, hτ]
  · have h1 : x⁻¹ * x' ≠ 1 := fun h2 => h (by rwa [inv_mul_eq_one] at h2)
    simp [fSymbol, h, h1]

/-- The inverses of the standard F-symbols times the F-symbols, labels of type `MMM`. -/
theorem fSymbol_inv_mul_MMM [Fintype A] (hsymm : ∀ a b, χ a b = χ b a)
    (hinj : Function.Injective χ) (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (y y' : A) :
    ∑ x, fSymbolInv (fun a b => χ a b) τ none none none none (some y) x *
        fSymbol (fun a b => χ a b) τ none none none none x (some y') =
      if (some y) = some y' ∧ fusion none none (some y) ∧
        fusion none (some y) none then 1 else 0 := by
  rw [Fintype.sum_option]
  have e1 : ∀ r : A, fSymbolInv (fun a b => χ a b) τ none none none none (some y) (some r) *
      fSymbol (fun a b => χ a b) τ none none none none (some r) (some y') =
      τ ^ 2 * (χ r (y * y'⁻¹) : kˣ) := by
    intro r
    simp only [fSymbol, fSymbolInv]
    rw [hsymm y r]
    simp only [map_mul, map_inv, Units.val_mul]
    ring
  rw [Finset.sum_congr rfl (fun r _ => e1 r), ← Finset.mul_sum, sum_bicharacter χ hsymm hinj]
  by_cases h : y = y'
  · subst h
    simp [fSymbolInv, fusion, mul_comm, hτ]
  · have h1 : y * y'⁻¹ ≠ 1 := fun h2 => h (by rwa [mul_inv_eq_one] at h2)
    simp [fSymbolInv, h, h1]

/-- The F-symbols `fSymbolInv χ τ` are the blockwise inverses of the standard F-symbols. -/
theorem fSymbol_isInverse [Fintype A] (hsymm : ∀ a b, χ a b = χ b a) (hinj : Function.Injective χ)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1) :
    IsInverse fusion (fSymbol (fun a b => χ a b) τ) (fSymbolInv (fun a b => χ a b) τ) := by
  constructor
  · intro s t u v x x'
    rcases s with _ | a <;> rcases t with _ | b <;> rcases u with _ | c
    · rcases v with _ | d <;> rcases x with _ | x <;> rcases x' with _ | x' <;>
        first
        | (simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]; done)
        | exact fSymbol_mul_inv_MMM χ τ hsymm hinj hτ _ _
    · rcases v with _ | d <;> rcases x with _ | x <;> rcases x' with _ | x' <;>
        first
        | (simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]; done)
        | exact fSymbol_mul_inv_MMA χ τ _ _ _ _
    · rcases v with _ | d <;> rcases x with _ | x <;> rcases x' with _ | x' <;>
        simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]
    · rcases v with _ | d <;> rcases x with _ | x <;> rcases x' with _ | x' <;>
        simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]
    · rcases v with _ | d <;> rcases x with _ | x <;> rcases x' with _ | x' <;>
        first
        | (simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]; done)
        | exact fSymbol_mul_inv_AMM χ τ _ _
    · rcases v with _ | d <;> rcases x with _ | x <;> rcases x' with _ | x' <;>
        simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]
    · rcases v with _ | d <;> rcases x with _ | x <;> rcases x' with _ | x' <;>
        first
        | (simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]; done)
        | exact fSymbol_mul_inv_AAM χ τ _ _ _ _
    · rcases v with _ | d <;> rcases x with _ | x <;> rcases x' with _ | x' <;>
        first
        | (simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]; done)
        | exact fSymbol_mul_inv_AAA χ τ _ _ _ _ _ _
  · intro s t u v y y'
    rcases s with _ | a <;> rcases t with _ | b <;> rcases u with _ | c
    · rcases v with _ | d <;> rcases y with _ | y <;> rcases y' with _ | y' <;>
        first
        | (simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]; done)
        | exact fSymbol_inv_mul_MMM χ τ hsymm hinj hτ _ _
    · rcases v with _ | d <;> rcases y with _ | y <;> rcases y' with _ | y' <;>
        first
        | (simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]; done)
        | exact fSymbol_inv_mul_MMA χ τ _ _
    · rcases v with _ | d <;> rcases y with _ | y <;> rcases y' with _ | y' <;>
        simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]
    · rcases v with _ | d <;> rcases y with _ | y <;> rcases y' with _ | y' <;>
        first
        | (simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]; done)
        | exact fSymbol_inv_mul_MAA χ τ _ _ _ _
    · rcases v with _ | d <;> rcases y with _ | y <;> rcases y' with _ | y' <;>
        first
        | (simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]; done)
        | exact fSymbol_inv_mul_AMM χ τ _ _ _ _
    · rcases v with _ | d <;> rcases y with _ | y <;> rcases y' with _ | y' <;>
        simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]
    · rcases v with _ | d <;> rcases y with _ | y <;> rcases y' with _ | y' <;>
        simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]
    · rcases v with _ | d <;> rcases y with _ | y <;> rcases y' with _ | y' <;>
        first
        | (simp [fSymbol, fSymbolInv, fusion, Fintype.sum_option]; done)
        | exact fSymbol_inv_mul_AAA χ τ _ _ _ _ _ _

end TambaraYamagami
