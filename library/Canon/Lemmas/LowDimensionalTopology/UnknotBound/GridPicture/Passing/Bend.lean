/-
Bends for a passing part exist.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Passing.Curve

/-!
# The existence of bends

At most two ends of the two passing parts lie between the ends of the other part.  A linear bend
serves when the two slopes asked there have one sign, and a square with a general vertex between
the two rows otherwise.

* `LowDimensionalTopology.GridPicture.IsPassing.exists_isBend`: a bend exists when rows are three apart.
-/

open Real Set Grid.RoundStair

open scoped ContDiff

noncomputable section

namespace LowDimensionalTopology.GridPicture

/-- A staircase of a periodic sequence is bounded, and its sequence takes finitely many values. -/
theorem exists_bound_of_periodic {n : ℕ} {b : ℤ → ℝ} (hn : 0 < n) (hb : ∀ q, b (q + n) = b q) :
    (range b).Finite ∧ ∃ M, 0 ≤ M ∧ ∀ τ, |stair b τ| ≤ M := by
  have hsub : range b ⊆ range fun r : Fin n => b (r : ℤ) := by
    rintro _ ⟨p, rfl⟩
    have h₀ := Int.emod_nonneg p (by omega : (n : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos p (by omega : (0 : ℤ) < n)
    refine ⟨⟨(p % n).toNat, by omega⟩, ?_⟩
    show b ((p % (n : ℤ)).toNat : ℤ) = b p
    rw [Int.toNat_of_nonneg h₀]
    exact (IsPassing.congr_of_dvd hb Int.dvd_self_sub_emod).symm
  have hfin : (range b).Finite := (finite_range _).subset hsub
  refine ⟨hfin, ?_⟩
  obtain ⟨M, hM⟩ := (hfin.image abs).bddAbove
  have hM' : ∀ q, |b q| ≤ M := fun q => hM ⟨b q, ⟨q, rfl⟩, rfl⟩
  refine ⟨M, (abs_nonneg _).trans (hM' 0), fun τ => ?_⟩
  obtain ⟨l₀, u₀⟩ := abs_le.1 (hM' ⌊τ / 2⌋)
  obtain ⟨l₁, u₁⟩ := abs_le.1 (hM' (⌊τ / 2⌋ + 1))
  have S0 := smoothTransition.nonneg (τ - 2 * ⌊τ / 2⌋ - 1)
  have S1 := smoothTransition.le_one (τ - 2 * ⌊τ / 2⌋ - 1)
  rw [stair]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- A smooth function with prescribed signs of the slope near two rows, small on the range of the
staircase, and with the other properties of a bend. -/
theorem exists_bend_function {b : ℤ → ℝ} {M u v su sv : ℝ} (hfin : (range b).Finite) (hM : 0 ≤ M)
    (hb : ∀ τ, |stair b τ| ≤ M) (hsep : ∀ q q', b q ≠ b q' → 3 ≤ |b q - b q'|)
    (hu : u ∈ range b) (hv : v ∈ range b) (huv : u ≠ v) (hsu : su ≠ 0) (hsv : sv ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ τ, |g (stair b τ)| ≤ 1 / 2) ∧
      (∀ y, |y - u| < 3 / 4 → 0 < deriv g y * su) ∧ (∀ y, |y - v| < 3 / 4 → 0 < deriv g y * sv) ∧
      (∀ y y', deriv g y = 0 → deriv g y' = 0 → y = y') ∧
      (∀ y, deriv g y = 0 → deriv (deriv g) y ≠ 0) ∧
      (∀ y r, deriv g y = 0 → 1 ≤ |y - b r|) ∧ InjOn g (range b ∪ {y | deriv g y = 0}) := by
  wlog hlt : u < v generalizing u v su sv with H
  · obtain ⟨g, h₁, h₂, h₃, h₄, h₅⟩ :=
      H hv hu huv.symm hsv hsu (lt_of_le_of_ne (not_lt.1 hlt) huv.symm)
    exact ⟨g, h₁, h₂, h₄, h₃, h₅⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hsu hsv) with hopp | hsame
  · -- opposite signs: a square with vertex just above the lower row
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨q, rfl⟩ := hv
    have hgap : 3 ≤ b q - b p := by
      have := hsep q p hlt.ne'
      rwa [abs_of_pos (sub_pos.2 hlt)] at this
    obtain ⟨m, hm, hm'⟩ :=
      (Ioo_infinite (show b p + 5 / 4 < b p + 7 / 4 by linarith)).exists_notMem_finset
      ((hfin.prod hfin).image fun x : ℝ × ℝ => (x.1 + x.2) / 2).toFinset
    have hfar : ∀ r, 1 ≤ |m - b r| := by
      intro r
      by_cases hr : b r = b p
      · rw [hr, abs_of_pos (by linarith [hm.1])]
        linarith [hm.1]
      have h₁ := abs_sub_le (b r) m (b p)
      rw [abs_sub_comm (b r) m, abs_of_pos (show 0 < m - b p by linarith [hm.1])] at h₁
      linarith [hsep r p hr, hm.2]
    set ε := (2 * ((|su| + 1) * (M + |m| + 1) ^ 2))⁻¹ with hε
    have hε0 : 0 < ε := by positivity
    set t := -(ε * su) with ht
    have ht0 : t ≠ 0 := neg_ne_zero.2 (mul_ne_zero hε0.ne' hsu)
    have hd : deriv (fun y => t * (y - m) ^ 2) = fun y => 2 * t * (y - m) := by
      funext y
      have h : HasDerivAt (fun y => t * (y - m) ^ 2)
          (t * (((2 : ℕ) : ℝ) * (y - m) ^ (2 - 1) * 1)) y :=
        (((hasDerivAt_id y).sub_const m).pow 2).const_mul t
      rw [h.deriv]
      push_cast
      ring
    have hzero : ∀ y, deriv (fun y => t * (y - m) ^ 2) y = 0 → y = m := fun y hy => by
      rw [hd] at hy
      simpa [ht0, sub_eq_zero] using hy
    refine ⟨fun y => t * (y - m) ^ 2, by fun_prop, fun τ => ?_, fun y hy => ?_, fun y hy => ?_,
      fun y y' hy hy' => (hzero y hy).trans (hzero y' hy').symm, fun y _ => ?_,
      fun y r hy => hzero y hy ▸ hfar r, ?_⟩
    · have h₁ : |stair b τ - m| ≤ M + |m| + 1 := by
        linarith [abs_sub (stair b τ) m, hb τ]
      have h₂ : (stair b τ - m) ^ 2 ≤ (M + |m| + 1) ^ 2 := by
        rw [← sq_abs]; gcongr
      rw [abs_mul, abs_pow, sq_abs, ht, abs_neg, abs_mul, abs_of_pos hε0]
      calc ε * |su| * (stair b τ - m) ^ 2 ≤ ε * ((|su| + 1) * (M + |m| + 1) ^ 2) := by
            rw [mul_assoc]; gcongr; linarith
        _ = 1 / 2 := by rw [hε]; field_simp
    · rw [hd]
      have : y - m < 0 := by linarith [(abs_lt.1 hy).2, hm.1]
      rw [show 2 * t * (y - m) * su = 2 * (ε * (su * su)) * (-(y - m)) by rw [ht]; ring]
      exact mul_pos (mul_pos two_pos (mul_pos hε0 (mul_self_pos.2 hsu))) (neg_pos.2 this)
    · rw [hd]
      have : 0 < y - m := by linarith [(abs_lt.1 hy).1, hm.2]
      rw [show 2 * t * (y - m) * sv = 2 * ε * (-(su * sv)) * (y - m) by rw [ht]; ring]
      exact mul_pos (mul_pos (mul_pos two_pos hε0) (neg_pos.2 hopp)) this
    · rw [hd, show deriv (fun y => 2 * t * (y - m)) y = 2 * t from
        ((((hasDerivAt_id y).sub_const m).const_mul (2 * t)).congr_deriv (mul_one _)).deriv]
      exact mul_ne_zero two_ne_zero ht0
    · intro x hx y hy hxy
      have hxy' : (x - m) ^ 2 = (y - m) ^ 2 := mul_left_cancel₀ ht0 hxy
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hxy' with e | e
      · linarith
      rcases hx with hx | hx
      · rcases hy with hy | hy
        · exfalso
          refine hm' ?_
          rw [Finite.mem_toFinset]
          exact ⟨(x, y), ⟨hx, hy⟩, by show (x + y) / 2 = m; linarith⟩
        · rw [hzero y hy] at e ⊢
          linarith
      · rw [hzero x hx] at e ⊢
        linarith
  · -- equal signs: a linear bend
    set ε := (2 * ((|su| + 1) * (M + 1)))⁻¹ with hε
    have hε0 : 0 < ε := by positivity
    have ht0 : ε * su ≠ 0 := mul_ne_zero hε0.ne' hsu
    have hd : deriv (fun y => ε * su * y) = fun _ => ε * su := by
      funext y
      exact (((hasDerivAt_id y).const_mul (ε * su)).congr_deriv (mul_one _)).deriv
    have hzero : ∀ y, deriv (fun y => ε * su * y) y ≠ 0 := fun y => by rw [hd]; exact ht0
    refine ⟨fun y => ε * su * y, by fun_prop, fun τ => ?_, fun y _ => ?_, fun y _ => ?_,
      fun y _ hy _ => absurd hy (hzero y), fun y hy => absurd hy (hzero y),
      fun y _ hy => absurd hy (hzero y), fun x _ y _ hxy => mul_left_cancel₀ ht0 hxy⟩
    · rw [abs_mul, abs_mul, abs_of_pos hε0]
      calc ε * |su| * |stair b τ| ≤ ε * ((|su| + 1) * (M + 1)) := by
            rw [mul_assoc]
            gcongr
            · linarith
            · linarith [hb τ]
        _ = 1 / 2 := by rw [hε]; field_simp
    · rw [hd, mul_assoc]
      exact mul_pos hε0 (mul_self_pos.2 hsu)
    · rw [hd, mul_assoc]
      exact mul_pos hε0 hsame

/-- Two ends inside the other interval leave none of its ends inside the first. -/
theorem not_strictly_of_inside {x x' z z' : ℝ} (h : Strictly x z z') (h' : Strictly x' z z') :
    ¬ Strictly z x x' ∧ ¬ Strictly z' x x' := by
  constructor <;> intro k <;> rcases h with ⟨u, v⟩ | ⟨u, v⟩ <;>
    rcases h' with ⟨u', v'⟩ | ⟨u', v'⟩ <;> rcases k with ⟨l, m⟩ | ⟨l, m⟩ <;> linarith

/-- **Bends exist.** -/
theorem IsPassing.exists_isBend {n : ℕ} {K : ℝ} {a b : ℤ → ℝ} {q₀ q₁ : ℤ}
    (h : IsPassing n K a b q₀ q₁) (hn : 0 < n)
    (hsep : ∀ q q', |b q - b q'| < 3 → (n : ℤ) ∣ q - q') : ∃ g, IsBend a b q₀ q₁ g := by
  obtain ⟨hfin, M, hM, hb⟩ := exists_bound_of_periodic hn h.periodic_snd
  have hsep' : ∀ q q', b q ≠ b q' → 3 ≤ |b q - b q'| := fun q q' hne => by
    by_contra hlt
    exact hne (IsPassing.congr_of_dvd h.periodic_snd (hsep q q' (not_le.1 hlt)))
  have hΔb : ∀ r, b (r + 1) - b r ≠ 0 := fun r =>
    abs_pos.1 (two_pos.trans_le (h.step_snd r).1)
  have hΔa : ∀ r, a (r + 1) - a r ≠ 0 := fun r =>
    abs_pos.1 (lt_of_lt_of_le (by norm_num) (h.step_fst r).1)
  set u₀ := (b (q₀ + 1) - b q₀) * (a q₀ - a (q₀ - 1)) with hu₀
  set u₁ := (b (q₀ + 1) - b q₀) * (a (q₀ + 1) - a q₀) with hu₁
  set v₀ := -((b (q₁ + 1) - b q₁) * (a q₁ - a (q₁ - 1))) with hv₀
  set v₁ := -((b (q₁ + 1) - b q₁) * (a (q₁ + 1) - a q₁)) with hv₁
  have nu₀ : u₀ ≠ 0 := mul_ne_zero (hΔb _) (by simpa using hΔa (q₀ - 1))
  have nu₁ : u₁ ≠ 0 := mul_ne_zero (hΔb _) (hΔa _)
  have nv₀ : v₀ ≠ 0 := neg_ne_zero.2 (mul_ne_zero (hΔb _) (by simpa using hΔa (q₁ - 1)))
  have nv₁ : v₁ ≠ 0 := neg_ne_zero.2 (mul_ne_zero (hΔb _) (hΔa _))
  have ne : ∀ {u v : ℤ}, (u = q₀ ∨ u = q₀ + 1) → (v = q₁ ∨ v = q₁ + 1) → b u ≠ b v :=
    fun hu hv e => by
      have := h.two_le_ends hu hv
      rw [e, sub_self, abs_zero] at this
      linarith
  -- a bend from two chosen ends, all others being outside
  have mk : ∀ x y sx sy, x ∈ range b → y ∈ range b → x ≠ y → sx ≠ 0 → sy ≠ 0 →
      (Strictly (b q₀) (b q₁) (b (q₁ + 1)) → x = b q₀ ∧ sx = u₀ ∨ y = b q₀ ∧ sy = u₀) →
      (Strictly (b (q₀ + 1)) (b q₁) (b (q₁ + 1)) →
        x = b (q₀ + 1) ∧ sx = u₁ ∨ y = b (q₀ + 1) ∧ sy = u₁) →
      (Strictly (b q₁) (b q₀) (b (q₀ + 1)) → x = b q₁ ∧ sx = v₀ ∨ y = b q₁ ∧ sy = v₀) →
      (Strictly (b (q₁ + 1)) (b q₀) (b (q₀ + 1)) →
        x = b (q₁ + 1) ∧ sx = v₁ ∨ y = b (q₁ + 1) ∧ sy = v₁) →
      ∃ g, IsBend a b q₀ q₁ g := by
    intro x y sx sy hx hy hxy hsx hsy c₁ c₂ c₃ c₄
    obtain ⟨g, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈⟩ :=
      exists_bend_function hfin hM hb hsep' hx hy hxy hsx hsy
    refine ⟨g, g₁, g₂, ⟨fun hs z hz => ?_, fun hs z hz => ?_⟩,
      ⟨fun hs z hz => ?_, fun hs z hz => ?_⟩,
      g₅, g₆, fun z r hz _ => g₇ z r hz, fun r hr => by have := g₇ _ r hr; norm_num at this, g₈⟩
    · rcases c₂ hs with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e <;>
        [have := g₃ z hz; have := g₄ z hz] <;> rw [e', hu₁] at this <;> rwa [one_mul]
    · rcases c₁ hs with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e <;>
        [have := g₃ z hz; have := g₄ z hz] <;> rw [e', hu₀] at this <;> rwa [one_mul]
    · rcases c₄ hs with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e <;>
        [have := g₃ z hz; have := g₄ z hz] <;> rw [e', hv₁] at this <;> linarith
    · rcases c₃ hs with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e <;>
        [have := g₃ z hz; have := g₄ z hz] <;> rw [e', hv₀] at this <;> linarith
  have r₀ : b q₀ ∈ range b := mem_range_self _
  have r₁ : b (q₀ + 1) ∈ range b := mem_range_self _
  have s₀ : b q₁ ∈ range b := mem_range_self _
  have s₁ : b (q₁ + 1) ∈ range b := mem_range_self _
  by_cases P : Strictly (b q₀) (b q₁) (b (q₁ + 1)) <;>
    by_cases P' : Strictly (b (q₀ + 1)) (b q₁) (b (q₁ + 1))
  · obtain ⟨n₁, n₂⟩ := not_strictly_of_inside P P'
    exact mk _ _ _ _ r₀ r₁ (sub_ne_zero.1 (hΔb q₀)).symm nu₀ nu₁ (fun _ => .inl ⟨rfl, rfl⟩)
      (fun _ => .inr ⟨rfl, rfl⟩) (absurd · n₁) (absurd · n₂)
  · by_cases Q : Strictly (b q₁) (b q₀) (b (q₀ + 1))
    · exact mk _ _ _ _ r₀ s₀ (ne (.inl rfl) (.inl rfl)) nu₀ nv₀ (fun _ => .inl ⟨rfl, rfl⟩)
        (absurd · P') (fun _ => .inr ⟨rfl, rfl⟩)
        (fun Q' => absurd P (not_strictly_of_inside Q Q').1)
    · exact mk _ _ _ _ r₀ s₁ (ne (.inl rfl) (.inr rfl)) nu₀ nv₁ (fun _ => .inl ⟨rfl, rfl⟩)
        (absurd · P') (absurd · Q) (fun _ => .inr ⟨rfl, rfl⟩)
  · by_cases Q : Strictly (b q₁) (b q₀) (b (q₀ + 1))
    · exact mk _ _ _ _ r₁ s₀ (ne (.inr rfl) (.inl rfl)) nu₁ nv₀ (absurd · P)
        (fun _ => .inl ⟨rfl, rfl⟩) (fun _ => .inr ⟨rfl, rfl⟩)
        (fun Q' => absurd P' (not_strictly_of_inside Q Q').2)
    · exact mk _ _ _ _ r₁ s₁ (ne (.inr rfl) (.inr rfl)) nu₁ nv₁ (absurd · P)
        (fun _ => .inl ⟨rfl, rfl⟩) (absurd · Q) (fun _ => .inr ⟨rfl, rfl⟩)
  · exact mk _ _ _ _ s₀ s₁ (sub_ne_zero.1 (hΔb q₁)).symm nv₀ nv₁ (absurd · P) (absurd · P')
      (fun _ => .inl ⟨rfl, rfl⟩) (fun _ => .inr ⟨rfl, rfl⟩)

end LowDimensionalTopology.GridPicture
