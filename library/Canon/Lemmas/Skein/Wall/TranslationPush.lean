import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# A diffeomorphism of the line which is a translation on an interval

For `a₀ < a₁ ≤ b₀ < b₁` and a displacement `D`, of either sign, that keeps `a₁ + D` to the right
of `a₀` and `b₀ + D` to the left of `b₁`, there is an increasing diffeomorphism of the line which
is the translation by `D` on `[a₁, b₀]` and the identity outside `(a₀, b₁)`.  It is the profile
of the ambient shears which slide a window of a thin band along the first coordinate of a wall
chart.

* `Skein.KRel.exists_translationPush`: the diffeomorphism.
-/

open scoped ContDiff Topology
open Set Function

namespace Skein.KRel

/-- A diffeomorphism of the line which is the translation by `D` on the interval
`[a₁, b₀]` and the identity outside `(a₀, b₁)`; `D` of either sign. -/
theorem exists_translationPush {a₀ a₁ b₀ b₁ D : ℝ} (ha : a₀ < a₁) (hab : a₁ ≤ b₀)
    (hb : b₀ < b₁) (haD : a₀ < a₁ + D) (hbD : b₀ + D < b₁) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ x, 0 < deriv Φ x) ∧
      (∀ x, x ≤ a₀ ∨ b₁ ≤ x → Φ x = x) ∧ ∀ x ∈ Icc a₁ b₀, Φ x = x + D := by
  -- the two shifts: `c` to the left of `a₀`, `e` to the right of `b₁`
  set c : ℝ := max D 0 with hc
  set e : ℝ := max (-D) 0 with he
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcD : D ≤ c := le_max_left _ _
  have he0 : 0 ≤ e := le_max_right _ _
  have heD : -D ≤ e := le_max_left _ _
  have hshift : ∀ s : ℝ, ContDiff ℝ ∞ fun x : ℝ => x + s := fun s =>
    contDiff_id.add contDiff_const
  have hshift' : ∀ s t : ℝ, 0 < deriv (fun x : ℝ => x + s) t := fun s t => by
    rw [deriv_add_const]; simp
  -- `g₁` is `x - c` up to `a₀` and `x` from `a₁` on
  obtain ⟨g₁, hg₁, hg₁', hg₁l, hg₁r⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_of_le ha
      (f₀ := fun x => x + -c) (f₁ := fun x => x + 0) isOpen_univ isOpen_univ (subset_univ _)
      (subset_univ _) (hshift _).contDiffOn (hshift _).contDiffOn (fun t _ => hshift' _ t)
      (fun t _ => hshift' _ t) fun t _ => by linarith
  -- `φ₁` is `g₁` up to `b₀` and `x + e` from `b₁` on
  obtain ⟨φ₁, hφ₁, hφ₁', hφ₁l, hφ₁r⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_of_le hb
      (f₀ := g₁) (f₁ := fun x => x + e) isOpen_univ isOpen_univ (subset_univ _)
      (subset_univ _) hg₁.contDiffOn (hshift _).contDiffOn (fun t _ => hg₁' t)
      (fun t _ => hshift' _ t) fun t ht => by
        rw [hg₁r t (hab.trans ht.1)]; linarith
  -- `h₁` is `y - c` up to `a₀` and `y - D` from `a₁ + D` on
  obtain ⟨h₁, hh₁, hh₁', hh₁l, hh₁r⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_of_le haD
      (f₀ := fun x => x + -c) (f₁ := fun x => x + -D) isOpen_univ isOpen_univ (subset_univ _)
      (subset_univ _) (hshift _).contDiffOn (hshift _).contDiffOn (fun t _ => hshift' _ t)
      (fun t _ => hshift' _ t) fun t _ => by linarith
  -- `χ` is `h₁` up to `b₀ + D` and `y + e` from `b₁` on
  obtain ⟨χ, hχ, hχ', hχl, hχr⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_of_le hbD
      (f₀ := h₁) (f₁ := fun x => x + e) isOpen_univ isOpen_univ (subset_univ _)
      (subset_univ _) hh₁.contDiffOn (hshift _).contDiffOn (fun t _ => hh₁' t)
      (fun t _ => hshift' _ t) fun t ht => by
        rw [hh₁r t (by linarith [ht.1])]; linarith
  have hχa : ∀ y, y ≤ a₀ → χ y = y + -c := fun y hy => by
    rw [hχl y (by linarith), hh₁l y hy]
  have hsurj : Surjective χ := by
    intro z
    rcases le_or_gt (b₁ + e) z with h3 | h3
    · exact ⟨z - e, by rw [hχr _ (by linarith)]; ring⟩
    rcases le_or_gt z (a₀ + -c) with h0 | h0
    · exact ⟨z + c, by rw [hχa _ (by linarith)]; ring⟩
    · have hivt := intermediate_value_Icc (a := a₀) (b := b₁) (by linarith)
        hχ.continuous.continuousOn
      rw [hχa a₀ le_rfl, hχr b₁ le_rfl] at hivt
      obtain ⟨x, -, hx⟩ := hivt ⟨h0.le, h3.le⟩
      exact ⟨x, hx⟩
  have hrange : ∀ y, y ∈ range χ := fun y => hsurj y
  have hinv : ContDiff ℝ ∞ (invFun χ) :=
    contDiffOn_univ.1 (by
      simpa [hsurj.range_eq] using MonotoneInterpolation.contDiffOn_invFun hχ hχ')
  refine ⟨fun x => invFun χ (φ₁ x), hinv.comp hφ₁, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := (MonotoneInterpolation.hasDerivAt_of_contDiff hinv (φ₁ x)).comp x
      (MonotoneInterpolation.hasDerivAt_of_contDiff hφ₁ x)
    rw [show (fun x => invFun χ (φ₁ x)) = invFun χ ∘ φ₁ from rfl, h1.deriv]
    exact mul_pos (MonotoneInterpolation.deriv_invFun_pos hχ hχ' (hrange _)) (hφ₁' x)
  · rcases hx with h | h
    · have : φ₁ x = χ x := by
        rw [hφ₁l x (by linarith), hg₁l x h, hχa x h]
      simp only [this]
      exact MonotoneInterpolation.invFun_apply hχ' x
    · have : φ₁ x = χ x := by rw [hφ₁r x h, hχr x h]
      simp only [this]
      exact MonotoneInterpolation.invFun_apply hχ' x
  · have : φ₁ x = χ (x + D) := by
      rw [hφ₁l x hx.2, hg₁r x hx.1, hχl (x + D) (by linarith [hx.2]),
        hh₁r (x + D) (by linarith [hx.1])]
      ring
    simp only [this]
    exact MonotoneInterpolation.invFun_apply hχ' (x + D)

end Skein.KRel
