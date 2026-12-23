import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

universe u

namespace Rat

/-- The `p`-adic valuation `v_p : ℚ → ℤ ∪ {∞}` for a prime `p`: a nonzero `x = ± ∏_q q^{e_q}` goes
to the exponent `e_p` (Mathlib's `padicValRat p x`) and `v_p(0) = ∞`, bundled as an additive
valuation.
See more: Sutherland, MIT 18.785 Number theory I, Definition 1.7.
Catalogue: nt-def-p-adic-valuation-3. -/
def padicAddValuation (p : ℕ) [Fact p.Prime] : AddValuation ℚ (WithTop ℤ) :=
  AddValuation.of (fun x => if x = 0 then ⊤ else ((padicValRat p x : ℤ) : WithTop ℤ))
    (by simp only [↓reduceIte])
    (by simp only [one_ne_zero, ↓reduceIte, padicValRat.one, WithTop.coe_zero])
    (fun x y => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp only [↓reduceIte, le_top, inf_of_le_right, zero_add, Std.le_refl]
      rcases eq_or_ne y 0 with rfl | hy
      · simp only [↓reduceIte, le_top, inf_of_le_left, add_zero, Std.le_refl]
      rcases eq_or_ne (x + y) 0 with hxy | hxy
      · simp only [hxy, ↓reduceIte, le_top]
      rw [if_neg hx, if_neg hy, if_neg hxy, ← WithTop.coe_min, WithTop.coe_le_coe]
      exact padicValRat.min_le_padicValRat_add hxy)
    (fun x y => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp only [zero_mul, ↓reduceIte, top_add]
      rcases eq_or_ne y 0 with rfl | hy
      · simp only [mul_zero, ↓reduceIte, add_top]
      rw [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, padicValRat.mul hx hy,
        WithTop.coe_add])

end Rat

namespace AddValuation

variable {K : Type u} [Field K]

/-- The value group `v(k^×) ⊆ ℝ` of a valuation `v` on the field `k`: the real numbers `v(x)` for
`x ≠ 0`, an additive subgroup of `ℝ`.
See more: Sutherland, MIT 18.785 Number theory I, Definition 1.10, unnumbered.
Catalogue: nt-def-value-group. -/
def valueGroup (v : AddValuation K (WithTop ℝ)) : AddSubgroup ℝ where
  carrier := {r | ∃ x : K, x ≠ 0 ∧ v x = r}
  zero_mem' := ⟨1, one_ne_zero, by rw [v.map_one, WithTop.coe_zero]⟩
  add_mem' := by
    rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
    exact ⟨x * y, mul_ne_zero hx hy, by rw [v.map_mul, hxa, hyb, WithTop.coe_add]⟩
  neg_mem' := by
    rintro a ⟨x, hx, hxa⟩
    exact ⟨x⁻¹, inv_ne_zero hx, by
      rw [v.map_inv, hxa, WithTop.LinearOrderedAddCommGroup.coe_neg]⟩

/-- The absolute value `|x|_v = c^{v(x)}` attached to a valuation `v` on `k` and a real `0 < c < 1`,
with `|0|_v = c^∞ = 0`; it is nonarchimedean.
See more: Sutherland, MIT 18.785 Number theory I, Definition 1.10, unnumbered remark.
Catalogue: nt-def-absolute-value-associated-to-a-valuation. -/
noncomputable def toAbsoluteValue (v : AddValuation K (WithTop ℝ)) (c : ℝ) (hc₀ : 0 < c)
    (hc₁ : c < 1) : AbsoluteValue K ℝ where
  toFun x := if h : v x = ⊤ then 0 else c ^ (v x).untop h
  map_mul' x y := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [zero_mul, map_zero, ↓reduceDIte, top_iff, mul_dite, mul_zero, dite_eq_ite,
        ite_self]
    rcases eq_or_ne y 0 with rfl | hy
    · simp only [mul_zero, map_zero, ↓reduceDIte, top_iff]
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (v.ne_top_iff.2 hx)
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (v.ne_top_iff.2 hy)
    simp only [v.map_mul, ← ha, ← hb, ← WithTop.coe_add, WithTop.coe_ne_top, ↓reduceDIte,
      WithTop.untop_coe, Real.rpow_add hc₀]
  nonneg' x := by
    by_cases h : v x = ⊤
    · simp only [dif_pos h, le_refl]
    · simp only [dif_neg h]
      exact (Real.rpow_pos_of_pos hc₀ _).le
  eq_zero' x := by
    by_cases h : v x = ⊤
    · simp only [dif_pos h, true_iff]
      exact v.top_iff.1 h
    · simp only [dif_neg h]
      exact iff_of_false (Real.rpow_pos_of_pos hc₀ _).ne' (mt v.top_iff.2 h)
  add_le' x y := by
    have hpos : ∀ s : WithTop ℝ, 0 ≤ (if h : s = ⊤ then (0 : ℝ) else c ^ s.untop h) := by
      intro s
      split_ifs
      exacts [le_rfl, (Real.rpow_pos_of_pos hc₀ _).le]
    have anti : ∀ s t : WithTop ℝ, s ≤ t →
        (if h : t = ⊤ then (0 : ℝ) else c ^ t.untop h) ≤
          (if h : s = ⊤ then (0 : ℝ) else c ^ s.untop h) := by
      intro s t hst
      induction t using WithTop.recTopCoe with
      | top =>
        simp only [↓reduceDIte]
        exact hpos s
      | coe t =>
        induction s using WithTop.recTopCoe with
        | top => exact absurd hst (by simp only [top_le_iff, WithTop.coe_ne_top,
            not_false_eq_true])
        | coe s =>
          simp only [WithTop.coe_ne_top, ↓reduceDIte, WithTop.untop_coe]
          exact Real.rpow_le_rpow_of_exponent_ge hc₀ hc₁.le (WithTop.coe_le_coe.1 hst)
    have hadd := v.map_add x y
    rcases le_total (v x) (v y) with h | h
    · rw [min_eq_left h] at hadd
      exact (anti _ _ hadd).trans (le_add_of_nonneg_right (hpos _))
    · rw [min_eq_right h] at hadd
      exact (anti _ _ hadd).trans (le_add_of_nonneg_left (hpos _))

variable {Γ₀ : Type*} [LinearOrderedAddCommGroupWithTop Γ₀]

/-- The valuation ring `A = {x ∈ k : v(x) ≥ 0}` of a field `k` with valuation `v` (its ring of
integers `O_k`), a valuation subring of `k`: Mathlib's `Valuation.valuationSubring` of `v` read
multiplicatively. Its maximal ideal is `{v > 0}` and its residue field is
`IsLocalRing.ResidueField v.valuationSubring`.
See more: Sutherland, MIT 18.785 Number theory I, Definition 1.10, unnumbered.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §A.2.1, unnumbered,
equations (A.1)–(A.2).
Catalogue: nt-def-valuation-ring-of-a-valued-field. -/
def valuationSubring (v : AddValuation K Γ₀) : ValuationSubring K :=
  (AddValuation.toValuation v).valuationSubring

end AddValuation
