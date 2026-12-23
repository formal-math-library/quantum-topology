import Canon.Models.TangleStacking.StackingUnique

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- Two angles in `[a, a + 2π]` with the same point of the circle are equal, or they are the two
ends `a` and `a + 2π`. -/
theorem eq_or_ends_of_exp_eq {a θ θ' : ℝ} (hθ : θ ∈ Icc a (a + 2 * Real.pi))
    (hθ' : θ' ∈ Icc a (a + 2 * Real.pi)) (h : Circle.exp θ = Circle.exp θ') :
    θ = θ' ∨ (θ = a ∧ θ' = a + 2 * Real.pi) ∨ (θ' = a ∧ θ = a + 2 * Real.pi) := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : (m : ℝ) * (2 * Real.pi) ≤ 1 * (2 * Real.pi) := by linarith [hθ.2, hθ'.1]
  have h2 : (-1 : ℝ) * (2 * Real.pi) ≤ m * (2 * Real.pi) := by linarith [hθ.1, hθ'.2]
  have hm1 : (m : ℝ) ≤ 1 := le_of_mul_le_mul_right h1 (by linarith)
  have hm2 : (-1 : ℝ) ≤ m := le_of_mul_le_mul_right h2 (by linarith)
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  have hm2' : -1 ≤ m := by exact_mod_cast hm2
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · right; left
    push_cast at hm
    constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
  · left
    push_cast at hm
    linarith
  · right; right
    push_cast at hm
    constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]

/-- **The degree is `±1`.** If a homeomorphism of the annulus keeps the level circle `s = 0`, each
of its angle lifts advances by `2π` along every level loop, or by `-2π` along every level
loop. -/
theorem lift_turns_pm_one (ρ : Circle × I ≃ₜ Circle × I) (hside : ∀ z, (ρ (z, 0)).2 = 0)
    (Θ : C(ℝ × I, ℝ)) (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) :
    (∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) ∨
      ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) - 2 * Real.pi := by
  have hpi := Real.pi_pos
  have hZ : ∀ s : I, ∃ n : ℤ, Θ (2 * Real.pi, s) - Θ (0, s) = n * (2 * Real.pi) := by
    intro s
    have e := hΘ (2 * Real.pi) s
    rw [Circle.exp_two_pi, ← Circle.exp_zero, hΘ] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e.symm
    exact ⟨m, by rw [hm]; ring⟩
  have hD : Continuous fun s : I => Θ (2 * Real.pi, s) - Θ (0, s) :=
    (Θ.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (Θ.continuous.comp (continuous_const.prodMk continuous_id))
  have hconst : ∀ s : I, Θ (2 * Real.pi, s) - Θ (0, s) = Θ (2 * Real.pi, 0) - Θ (0, 0) :=
    fun s => eq_of_forall_mem hD hZ s 0
  set g : ℝ → ℝ := fun θ => Θ (θ, 0) with hgdef
  have hg : Continuous g := Θ.continuous.comp (continuous_id.prodMk continuous_const)
  have hinj : ∀ θ θ', Circle.exp (g θ) = Circle.exp (g θ') → Circle.exp θ = Circle.exp θ' := by
    intro θ θ' h
    have e : ρ (Circle.exp θ, 0) = ρ (Circle.exp θ', 0) :=
      Prod.ext (by rw [hΘ, hΘ]; exact h) (by rw [hside, hside])
    exact congrArg Prod.fst (ρ.injective e)
  obtain ⟨d, hd⟩ := hZ 0
  have hd' : g (2 * Real.pi) = g 0 + d * (2 * Real.pi) := by
    simp only [hgdef]
    linarith
  have hIcc : ∀ {θ : ℝ}, θ ∈ Icc (0 : ℝ) (2 * Real.pi) → θ ∈ Icc (0 : ℝ) (0 + 2 * Real.pi) :=
    fun h => by rwa [zero_add]
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (0 + 2 * Real.pi) := ⟨le_rfl, by linarith⟩
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0] at hd'
    simp only [Int.cast_zero, zero_mul, add_zero] at hd'
    have hπ : g Real.pi ≠ g 0 := by
      intro h
      have e := hinj _ _ (congrArg Circle.exp h)
      rcases eq_or_ends_of_exp_eq (a := 0) ⟨hpi.le, by linarith⟩ h0mem e with h' | h' | h'
      · linarith
      · linarith [h'.1]
      · linarith [h'.2]
    set v := (g 0 + g Real.pi) / 2 with hvdef
    have hv : 2 * v = g 0 + g Real.pi := by rw [hvdef]; ring
    have hv1 : v ∈ uIcc (g 0) (g Real.pi) := by
      rw [mem_uIcc]
      rcases le_total (g 0) (g Real.pi) with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    have hv2 : v ∈ uIcc (g Real.pi) (g (2 * Real.pi)) := by
      rw [hd', mem_uIcc]
      rcases le_total (g 0) (g Real.pi) with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    obtain ⟨θ₁, hθ₁, e₁⟩ := intermediate_value_uIcc hg.continuousOn hv1
    obtain ⟨θ₂, hθ₂, e₂⟩ := intermediate_value_uIcc hg.continuousOn hv2
    rw [uIcc_of_le hpi.le] at hθ₁
    rw [uIcc_of_le (by linarith)] at hθ₂
    have e := hinj θ₁ θ₂ (by rw [e₁, e₂])
    rcases eq_or_ends_of_exp_eq (a := 0) ⟨hθ₁.1, by linarith [hθ₁.2]⟩
      ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩ e with h' | h' | h'
    · have h1 : θ₁ = Real.pi := le_antisymm hθ₁.2 (h' ▸ hθ₂.1)
      rw [h1] at e₁
      exact hπ (by linarith)
    · rw [h'.1] at e₁
      exact hπ (by linarith)
    · have : θ₁ = 2 * Real.pi := by linarith [h'.2]
      linarith [hθ₁.2]
  have hnot : ∀ c : ℝ, (c = 2 * Real.pi ∨ c = -(2 * Real.pi)) →
      c ∈ uIcc 0 (d * (2 * Real.pi)) → c = d * (2 * Real.pi) := by
    intro c hc hcd
    have hv : g 0 + c ∈ uIcc (g 0) (g (2 * Real.pi)) := by
      rw [hd', mem_uIcc] at *
      rcases hcd with h | h
      · left; constructor <;> linarith [h.1, h.2]
      · right; constructor <;> linarith [h.1, h.2]
    obtain ⟨θ, hθ, e⟩ := intermediate_value_uIcc hg.continuousOn hv
    rw [uIcc_of_le (by linarith)] at hθ
    have hexp : Circle.exp (g θ) = Circle.exp (g 0) := by
      rw [e]
      rcases hc with rfl | rfl
      · rw [Circle.exp_add_two_pi]
      · rw [← sub_eq_add_neg, Circle.exp_sub_two_pi]
    rcases eq_or_ends_of_exp_eq (a := 0) (hIcc hθ) h0mem (hinj _ _ hexp) with h' | h' | h'
    · rw [h'] at e
      rcases hc with rfl | rfl <;> linarith
    · rw [h'.1] at e
      rcases hc with rfl | rfl <;> linarith
    · rw [h'.2, zero_add, hd'] at e
      linarith
  have hd2 : ¬ (2 ≤ d) := by
    intro h2
    have h2R : (2 : ℝ) ≤ d := by exact_mod_cast h2
    have := hnot (2 * Real.pi) (Or.inl rfl) (by
      rw [mem_uIcc]; left; constructor <;> nlinarith)
    have : (d : ℝ) = 1 := by
      have h' : (1 : ℝ) * (2 * Real.pi) = d * (2 * Real.pi) := by linarith
      exact (mul_right_cancel₀ (by linarith) h').symm
    linarith
  have hdm2 : ¬ (d ≤ -2) := by
    intro h2
    have h2R : (d : ℝ) ≤ -2 := by exact_mod_cast h2
    have := hnot (-(2 * Real.pi)) (Or.inr rfl) (by
      rw [mem_uIcc]; right; constructor <;> nlinarith)
    have : (d : ℝ) = -1 := by
      have h' : (-1 : ℝ) * (2 * Real.pi) = d * (2 * Real.pi) := by linarith
      exact (mul_right_cancel₀ (by linarith) h').symm
    linarith
  have hcases : d = 1 ∨ d = -1 := by omega
  rcases hcases with rfl | rfl
  · left
    intro s
    have := hconst s
    simp only [Int.cast_one, one_mul] at hd
    linarith
  · right
    intro s
    have := hconst s
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hd
    linarith

end TangleStacking
