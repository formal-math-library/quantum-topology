/-
The squeezed margins of a drawing, near the faces of the small cube.
-/
import Canon.Lemmas.RibbonGraph.Surface.SqueezedDrawing

/-!
# The faces of a squeezed drawing

The squeeze of the cube carries the margins of a drawing, near the faces, to heights near and
beyond the faces of the small cube. There the squeezed drawing consists of the homothetic images
of the columns over the two boundaries.

## Main statements

* `RibbonGraphB.mem_map_mainSqueeze_face_iff`
-/

open CategoryTheory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- **The squeezed drawing near a face of the small cube.** At the heights within `(1 - sf) * δ`
of a face of the small cube the points of the squeezed figure are the homothetic images of the
column over that boundary. -/
theorem mem_map_mainSqueeze_face_iff {C : Type u} [Category.{v} C] {δ sf : ℝ} {x₀ : ℝ × ℝ × ℝ}
    (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (hsf : sf ∈ Ico (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ)) {T : Figure C}
    {A B : Boundary C}
    (hmar : ∀ top, ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      |z.1.2.2 - level top| ≤ 2 * δ → z.1.2.2 ∈ Icc (0 : ℝ) 1 →
        (z ∈ T.1 ↔ z ∈ (if top then B else A).column))
    (hin : ∀ z ∈ T.1, z.1.1 ∈ Ioo δ (1 - δ) ∧ z.1.2.1 ∈ Ioo δ (1 - δ) ∧
      z.1.2.2 ∈ Icc (0 : ℝ) 1)
    (top : Bool) (y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)
    (hy : y.1.2.2 ∈ Ioo δ (1 - δ))
    (htop : |y.1.2.2 - (x₀.2.2 + (1 - sf) * (level top - x₀.2.2))| ≤ (1 - sf) * δ) :
    (∃ z ∈ T.1, (mainSqueeze δ x₀ sf 1 z.1, fderiv ℝ (mainSqueeze δ x₀ sf 1) z.1 z.2.1,
        fderiv ℝ (mainSqueeze δ x₀ sf 1) z.1 z.2.2.1, z.2.2.2) = y) ↔
      ∃ d ∈ (if top then B else A).column, (homothetyMap x₀ sf d.1, (1 - sf) • d.2.1,
        (1 - sf) • d.2.2.1, d.2.2.2) = y := by
  have hpos : 0 < 1 - sf := sub_pos.2 hsf.2
  obtain ⟨⟨-, -, a3⟩, -, -, b3⟩ := id hx₀
  simp only at a3 b3
  set φ := squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf with hφ
  -- the height in the model of the height of `y`
  set s := (y.1.2.2 - x₀.2.2) / (1 - sf) + x₀.2.2 with hs
  have hys : y.1.2.2 = x₀.2.2 + (1 - sf) * (s - x₀.2.2) := by
    rw [hs]
    field_simp
    ring
  have hsl : |s - level top| ≤ δ := by
    refine le_of_mul_le_mul_left ?_ hpos
    rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
    calc |(1 - sf) * (s - level top)| =
          |y.1.2.2 - (x₀.2.2 + (1 - sf) * (level top - x₀.2.2))| := by
            rw [hys]
            ring_nf
      _ ≤ _ := htop
  have hd : ∀ t, 0 < deriv φ t := fun t =>
    deriv_squeezeLine_pos (half_pos hδ) a3 b3 hsf.1 hsf.2
  have hm : StrictMono φ := strictMono_squeezeLine (half_pos hδ) a3 b3 hsf.1 hsf.2
  -- a height squeezed to that of `y` is near the same face
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, φ t = x₀.2.2 + (1 - sf) * (s - x₀.2.2) →
      |t - level top| ≤ 2 * δ := by
    intro t ht h
    obtain ⟨e1, e2⟩ := abs_le.1 hsl
    cases top
    · simp only [level, Bool.false_eq_true, if_false, sub_zero] at e1 e2 ⊢
      have h2 : φ t < φ (2 * δ) := by
        rw [h, hφ, squeezeLine_eq (half_pos hδ) (by linarith) (by linarith)]
        exact add_lt_add_right (mul_lt_mul_of_pos_left (by linarith) hpos) _
      rw [abs_of_nonneg ht.1]
      exact (hm.lt_iff_lt.1 h2).le
    · simp only [level, if_true] at e1 e2 ⊢
      have h2 : φ (1 - 2 * δ) < φ t := by
        rw [h, hφ, squeezeLine_eq (half_pos hδ) (by linarith) (by linarith)]
        exact add_lt_add_right (mul_lt_mul_of_pos_left (by linarith) hpos) _
      rw [abs_of_nonpos (by linarith [ht.2])]
      linarith [hm.lt_iff_lt.1 h2]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hin z hz
    have h : φ z.1.2.2 = x₀.2.2 + (1 - sf) * (s - x₀.2.2) := by
      rw [← hys, mainSqueeze_one, boxSqueeze_height, plateau_eq_one (half_pos hδ) h1.1.le h1.2.le,
        plateau_eq_one (half_pos hδ) h2.1.le h2.2.le, mul_one, mul_one]
    refine ⟨relevel s (deriv φ z.1.2.2 / (1 - sf)) z,
      (Boundary.relevel_mem_column _ (div_pos (hd _) hpos) z).2
        ((hmar top z (hnear _ h3 h) h3).1 hz), ?_⟩
    rw [mainSqueeze_map_point hδ hsf hx₀ h1 h2 (hys ▸ hy) h]
    simp only [fderiv_homothetyMap, ← hφ]
  · rintro ⟨d, hd', rfl⟩
    have hd3 : d.1.2.2 = s := by
      have := hys
      simp only [homothetyMap, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul,
        add_right_inj, mul_eq_mul_left_iff, sub_left_inj, hpos.ne', or_false] at this
      exact this
    have hc : Continuous φ := ((contDiff_squeezeLine (δ / 2) δ (1 - δ) x₀.2.2).comp
      (contDiff_const.prodMk contDiff_id)).continuous
    obtain ⟨t, ht, h⟩ : ∃ t ∈ Icc (0 : ℝ) 1, φ t = x₀.2.2 + (1 - sf) * (s - x₀.2.2) :=
      intermediate_value_Icc zero_le_one hc.continuousOn (by
        rw [← hys, hφ, squeezeLine_eq_self (half_pos hδ) (Or.inl (by linarith)),
          squeezeLine_eq_self (half_pos hδ) (Or.inr (by linarith))]
        exact ⟨hδ.le.trans hy.1.le, hy.2.le.trans (by linarith)⟩)
    set z := relevel t ((1 - sf) / deriv φ t) d with hz
    have hzT : z ∈ T.1 := (hmar top z (hnear t ht h) ht).2
      ((Boundary.relevel_mem_column _ (div_pos hpos (hd t)) d).2 hd')
    have hzd : relevel s (deriv φ t / (1 - sf)) z = d := by
      rw [hz, relevel_relevel, relevel_eq_self d hd3.symm]
      field_simp [(hd t).ne', hpos.ne']
    obtain ⟨h1, h2, -⟩ := hin z hzT
    have e := mainSqueeze_map_point hδ hsf hx₀ (z := z) (s := s) h1 h2 (hys ▸ hy) h
    rw [show deriv (squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf) z.1.2.2 = deriv φ t from rfl, hzd] at e
    simp only [fderiv_homothetyMap] at e
    exact ⟨z, hzT, e⟩

end RibbonGraphB

end
