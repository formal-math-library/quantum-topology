/-
Movies in which a circle is born beside a strand, and dies again.
-/
import Canon.Models.FurtherTheorems.TangleMovie.StrandMovie

/-!
# Births and deaths beside a strand

The step `birthStep` is the birth of a round circle beside a strand: the movie of this step presents
the product of the strand with the interval together with a disc.  In `deathStep` the circle dies
again: the movie of both steps presents the product together with a sphere, which the movie without
steps does not present.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

section Radii

/-- The squared radius of a circle that is born at the time `1/2`. -/
noncomputable def bornRadius (t : ℝ) : ℝ := Knot.capProfile t / 16

/-- The squared radius of a circle that is born at the time `1/4` and dies at the time `3/4`. -/
noncomputable def sphereRadius (t : ℝ) : ℝ :=
  Knot.capProfile (2 * t) * Knot.capProfile (2 - 2 * t) / 16

theorem capProfile_le_two' (t : ℝ) : Knot.capProfile t ≤ 2 := by
  rcases le_or_gt t 1 with h | h
  · exact Knot.capProfile_le_two h
  · rw [Knot.capProfile_of_ge (by linarith)]
    norm_num

theorem eq_half_of_capProfile_eq_zero {t : ℝ} (h : Knot.capProfile t = 0) : t = 1 / 2 := by
  rcases lt_trichotomy t (1 / 2) with h' | h' | h'
  · exact absurd h (Knot.capProfile_neg h').ne
  · exact h'
  · exact absurd h (Knot.capProfile_pos h').ne'

theorem hasDerivAt_capProfile_half : HasDerivAt Knot.capProfile 4 (1 / 2) := by
  have h : HasDerivAt (fun t : ℝ => 4 * (t - 1 / 2)) 4 (1 / 2) :=
    (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul 4).congr_deriv (mul_one 4)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds (show (1 / 2 : ℝ) < 11 / 20 by norm_num)] with t ht
  exact Knot.capProfile_of_le (le_of_lt ht)

theorem isSquaredRadius_bornRadius : IsSquaredRadius bornRadius where
  contDiff := Knot.contDiff_capProfile.div_const 16
  le t := by
    have := capProfile_le_two' t
    unfold bornRadius
    linarith
  deriv_ne_zero t h := by
    have h0 : Knot.capProfile t = 0 := by
      unfold bornRadius at h
      linarith
    have hb : HasDerivAt bornRadius (4 / 16) (1 / 2) := hasDerivAt_capProfile_half.div_const 16
    rw [eq_half_of_capProfile_eq_zero h0, hb.deriv]
    norm_num

theorem sphereRadius_of_le {t : ℝ} (h : t ≤ 7 / 10) : sphereRadius t = bornRadius (2 * t) := by
  rw [sphereRadius, Knot.capProfile_of_ge (t := 2 - 2 * t) (by linarith), mul_one, bornRadius]

theorem sphereRadius_of_ge {t : ℝ} (h : 3 / 10 ≤ t) : sphereRadius t = bornRadius (2 - 2 * t) := by
  rw [sphereRadius, Knot.capProfile_of_ge (t := 2 * t) (by linarith), one_mul, bornRadius]

theorem isSquaredRadius_sphereRadius : IsSquaredRadius sphereRadius where
  contDiff := by
    have h := Knot.contDiff_capProfile
    unfold sphereRadius
    fun_prop
  le t := by
    rcases le_total t (1 / 2) with h | h
    · rw [sphereRadius_of_le (by linarith)]
      exact isSquaredRadius_bornRadius.le _
    · rw [sphereRadius_of_ge (by linarith)]
      exact isSquaredRadius_bornRadius.le _
  deriv_ne_zero t h := by
    have hb : HasDerivAt bornRadius (4 / 16) (1 / 2) := hasDerivAt_capProfile_half.div_const 16
    have h0 : ∀ t, bornRadius t = 0 → t = 1 / 2 := fun t h =>
      eq_half_of_capProfile_eq_zero (by unfold bornRadius at h; linarith)
    rcases le_total t (1 / 2) with ht | ht
    · rw [sphereRadius_of_le (by linarith)] at h
      have h2 := h0 _ h
      have hl : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have h1 : HasDerivAt (fun t => bornRadius (2 * t)) (4 / 16 * 2) t :=
        HasDerivAt.comp (h₂ := bornRadius) t (by rwa [h2]) hl
      have h3 : sphereRadius =ᶠ[𝓝 t] fun t => bornRadius (2 * t) := by
        filter_upwards [isOpen_Iio.mem_nhds (show t < 7 / 10 by linarith)] with s hs
        exact sphereRadius_of_le (le_of_lt hs)
      rw [h3.deriv_eq, h1.deriv]
      norm_num
    · rw [sphereRadius_of_ge (by linarith)] at h
      have h2 := h0 _ h
      have hl : HasDerivAt (fun t : ℝ => 2 - 2 * t) (-2) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).const_sub 2
      have h1 : HasDerivAt (fun t => bornRadius (2 - 2 * t)) (4 / 16 * (-2)) t :=
        HasDerivAt.comp (h₂ := bornRadius) t (by rwa [h2]) hl
      have h3 : sphereRadius =ᶠ[𝓝 t] fun t => bornRadius (2 - 2 * t) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show 3 / 10 < t by linarith)] with s hs
        exact sphereRadius_of_ge (le_of_lt hs)
      rw [h3.deriv_eq, h1.deriv]
      norm_num

theorem bornRadius_neg {t : ℝ} (h : t < 1 / 2) : bornRadius t < 0 := by
  have := Knot.capProfile_neg h
  unfold bornRadius
  linarith

theorem bornRadius_pos {t : ℝ} (h : 1 / 2 < t) : 0 < bornRadius t := by
  have := Knot.capProfile_pos h
  unfold bornRadius
  linarith

theorem bornRadius_of_ge {t : ℝ} (h : 3 / 5 ≤ t) : bornRadius t = 1 / 16 := by
  rw [bornRadius, Knot.capProfile_of_ge h]

end Radii

section Steps

variable (m : ℕ)

/-- The frame of the strand with `m` marks alone. -/
noncomputable abbrev aloneFrame : Frame strandSigns := strandFrame 0 m zero_le_one

/-- The frame of the strand with `m` marks and the circle beside it. -/
noncomputable abbrev besideFrame : Frame strandSigns := strandFrame 1 m le_rfl

/-- The marks of the strand stay. -/
def sameMark (x : (aloneFrame m).diagram.Mark) (y : (besideFrame m).diagram.Mark) : Prop :=
  (aloneFrame m).place x = (besideFrame m).place y

/-- A mark of the strand alone lies on the strand and is a mark of the strand with the circle. -/
theorem aloneFrame_place (x : (aloneFrame m).diagram.Mark) :
    ((aloneFrame m).place x).1 = 1 ∧ ∃ y, (aloneFrame m).place x = (besideFrame m).place y := by
  rcases x with p | ⟨⟨d, hd⟩, r⟩ | ⟨j, r⟩
  · exact ⟨rfl, Sum.inl p, rfl⟩
  · exact ⟨rfl, Sum.inr (Sum.inl ⟨⟨d, hd⟩, r⟩), rfl⟩
  · exact j.elim0

/-- The mark of the circle. -/
def circleMark : (strandCode 1 m).Mark := Sum.inr (Sum.inr ⟨0, 0⟩)

/-- A mark of the strand with the circle is the mark of the circle or one of the strand. -/
theorem besideFrame_place (y : (strandCode 1 m).Mark) :
    y = circleMark m ∨ ((besideFrame m).place y).1 = 1 ∧
      ∃ x, (aloneFrame m).place x = (besideFrame m).place y := by
  rcases y with p | ⟨⟨d, hd⟩, r⟩ | ⟨j, r⟩
  · exact Or.inr ⟨rfl, Sum.inl p, rfl⟩
  · exact Or.inr ⟨rfl, Sum.inr (Sum.inl ⟨⟨d, hd⟩, r⟩), rfl⟩
  · left
    rw [circleMark, Subsingleton.elim j 0, Subsingleton.elim r 0]

/-- Between the times `r` and `t` a circle is born or dies beside the strand, if its squared radius
changes its sign. -/
theorem isCircleStep_circleFun {q : ℝ → ℝ} (hq : IsSquaredRadius q) {r t t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo r t) {lt : ℝ → ℝ → Prop}
    (h : ∀ τ ∈ Icc r t, (lt τ t₀ → q τ < 0) ∧ (lt t₀ τ → 0 < q τ)) :
    IsCircleStep (flatSurface (circleFun q)) (aloneFrame m) (besideFrame m) r t (sameMark m)
      lt := by
  have hstrand : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 → TangleB.proj p ∉ disc (3, 1 / 2) (3 / 8) := by
    intro p hp hd
    have hd' : (p.1 - 3) ^ 2 + (p.2.2 - 1 / 2) ^ 2 ≤ (3 / 8) ^ 2 := hd
    rw [hp] at hd'
    nlinarith [sq_nonneg (p.2.2 - 1 / 2)]
  have hopen := openDisc_subset_disc (3, 1 / 2) (3 / 8)
  have hmark : TangleB.proj ((besideFrame m).place (circleMark m)) ∈
      openDisc (3, 1 / 2) (3 / 8) := by
    show (3 + 1 / 4 * Real.cos (2 * Real.pi * 0) - 3) ^ 2 +
      (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * 0) - 1 / 2) ^ 2 < (3 / 8 : ℝ) ^ 2
    rw [mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  refine ⟨(3, 1 / 2), 3 / 8, 0, t₀, q, ht₀, by norm_num, ⟨?_, fun τ _ x hx => ?_⟩,
    fun τ _ x hx => ?_, fun τ hτ => ⟨(h τ hτ).1, fun hlt => ⟨(h τ hτ).2 hlt, ?_⟩⟩,
    ⟨fun x y => ⟨fun hxy => ⟨hxy, fun hV => ?_⟩, And.left⟩, fun x _ => (aloneFrame_place m x).2,
      fun y hy => ?_, fun p hp hpU => ?_⟩, circleMark m, hmark, fun y hy => ?_⟩
  · intro p hp
    have hd : (p.1 - 3) ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ (3 / 8) ^ 2 := hp
    have h1 : |p.1 - 3| < 1 / 2 := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
      nlinarith [sq_nonneg (p.2 - 1 / 2)]
    have h2 : |p.2 - 1 / 2| < 1 / 2 := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
      nlinarith [sq_nonneg (p.1 - 3)]
    rw [abs_lt] at h1 h2
    show p ∈ Ioo (0 : ℝ) 4 ×ˢ Ioo (0 : ℝ) 1
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  · rw [mem_flatSurface_circleFun]
    refine Iff.trans ?_ (mem_longCarrier_strandTangle (hl := zero_le_one) x).symm
    refine and_congr_right fun _ => or_congr_right ⟨fun h' => (hx ?_).elim, fun h' => ?_⟩
    · show (x.1 - 3) ^ 2 + (x.2.2 - 1 / 2) ^ 2 ≤ (3 / 8) ^ 2
      have := hq.le τ
      change _ = q τ at h'
      rw [h']
      linarith
    · exact absurd h'.1 (by norm_num)
  · rw [mem_flatSurface_circleFun]
    refine and_congr_right fun _ => or_iff_right fun h' => ?_
    exact hstrand x h' hx
  · have := hq.le τ
    linarith
  · exact hstrand _ (aloneFrame_place m x).1 (hopen hV)
  · rcases besideFrame_place m y with rfl | hy'
    · exact (hy hmark).elim
    · exact hy'.2
  · have hp1 : p.1 = 1 := by
      rcases hp with hp | hp
      · obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hp
        rfl
      · obtain ⟨j, -⟩ := mem_iUnion.1 hp
        exact j.elim0
    exact (hstrand p hp1 hpU.1).elim
  · rcases besideFrame_place m y with h' | hy'
    · exact h'
    · exact (hstrand _ hy'.1 (hopen hy)).elim

end Steps

section Movies

/-- The product of a strand with the interval together with a disc: a circle is born beside the
strand. -/
noncomputable def discCobordism :
    TangleCobordism (strandTangle 0 zero_le_one) (strandTangle 1 le_rfl) :=
  circleCobordism isSquaredRadius_bornRadius 0 1 zero_le_one le_rfl
    ⟨1 / 2, by norm_num, fun _ ht => Or.inl ⟨rfl, bornRadius_neg ht⟩⟩
    ⟨2 / 5, by norm_num, fun _ ht => Or.inr ⟨rfl, bornRadius_of_ge (by linarith)⟩⟩

theorem sphereRadius_neg {t : ℝ} (h : t < 1 / 4 ∨ 3 / 4 < t) : sphereRadius t < 0 := by
  rcases h with h | h
  · rw [sphereRadius_of_le (by linarith)]
    exact bornRadius_neg (by linarith)
  · rw [sphereRadius_of_ge (by linarith)]
    exact bornRadius_neg (by linarith)

theorem sphereRadius_pos {t : ℝ} (h : 1 / 4 < t) (h' : t < 3 / 4) : 0 < sphereRadius t := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [sphereRadius_of_le (by linarith)]
    exact bornRadius_pos (by linarith)
  · rw [sphereRadius_of_ge (by linarith)]
    exact bornRadius_pos (by linarith)

/-- The product of a strand with the interval together with a sphere: a circle is born beside the
strand and dies. -/
noncomputable def sphereCobordism :
    TangleCobordism (strandTangle 0 zero_le_one) (strandTangle 0 zero_le_one) :=
  circleCobordism isSquaredRadius_sphereRadius 0 0 zero_le_one zero_le_one
    ⟨1 / 4, by norm_num, fun _ ht => Or.inl ⟨rfl, sphereRadius_neg (Or.inl ht)⟩⟩
    ⟨1 / 4, by norm_num, fun _ ht => Or.inl ⟨rfl, sphereRadius_neg (Or.inr (by linarith))⟩⟩

variable (m : ℕ)

/-- The product with a disc shows the birth of a circle between the times `0` and `1`. -/
theorem shows_birth : discCobordism.Shows (aloneFrame m) (besideFrame m) (some .birth) (sameMark m)
    0 1 := by
  have hq := isSquaredRadius_bornRadius
  refine ⟨one_pos, ?_, ?_, isCircleStep_circleFun m hq (t₀ := 1 / 2) (by norm_num)
    fun τ _ => ⟨bornRadius_neg, bornRadius_pos⟩⟩
  · filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with τ hτ
    exact isLevel_circleFun hq zero_le_one (Or.inl ⟨rfl, bornRadius_neg hτ⟩)
  · filter_upwards [isOpen_Ioi.mem_nhds (show (3 / 5 : ℝ) < 1 by norm_num)] with τ hτ
    exact isLevel_circleFun hq le_rfl (Or.inr ⟨rfl, bornRadius_of_ge (le_of_lt hτ)⟩)

/-- The birth of a circle beside a strand with `m` marks. -/
noncomputable def birthStep : Step (aloneFrame m) (besideFrame m) :=
  ⟨some .birth, sameMark m, aloneFrame m, besideFrame m, discCobordism, 0, 1, shows_birth m⟩

/-- The birth of a circle beside a strand is a movie of the product with a disc. -/
theorem presents_birthStep :
    Movie.Presents (@Quiver.Hom.toPath _ (movieQuiver _) _ _ (birthStep m)) discCobordism :=
  ⟨_, TangleCobordism.IsotopicB.refl _, 0, fun τ (hτ : τ ≤ 0) => isLevel_circleFun
    isSquaredRadius_bornRadius zero_le_one (Or.inl ⟨rfl, bornRadius_neg (by linarith)⟩),
    shows_birth m⟩

theorem hasLevel_sphereCobordism {τ : ℝ} (h : τ < 1 / 4 ∨ 3 / 4 < τ) :
    sphereCobordism.HasLevel (strandTangle 0 zero_le_one) τ :=
  isLevel_circleFun isSquaredRadius_sphereRadius _ (Or.inl ⟨rfl, sphereRadius_neg h⟩)

/-- The product with a sphere shows the birth of a circle up to the time `1/2`, and then its
death. -/
theorem shows_sphere :
    sphereCobordism.Shows (aloneFrame m) (besideFrame m) (some .birth) (sameMark m) 0 (1 / 2) ∧
      sphereCobordism.Shows (besideFrame m) (aloneFrame m) (some .death) (flip (sameMark m))
        (1 / 2) 1 := by
  have hq := isSquaredRadius_sphereRadius
  have h1 : ∀ᶠ τ in 𝓝 (1 / 2 : ℝ), sphereCobordism.HasLevel (strandTangle 1 le_rfl) τ := by
    filter_upwards [Ioo_mem_nhds (show (3 / 10 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 7 / 10 by norm_num)] with τ hτ
    refine isLevel_circleFun hq _ (Or.inr ⟨rfl, ?_⟩)
    rw [sphereRadius_of_le hτ.2.le, bornRadius_of_ge (by linarith [hτ.1])]
  refine ⟨⟨by norm_num, ?_, h1, isCircleStep_circleFun m hq (t₀ := 1 / 4) (by norm_num) fun τ hτ =>
      ⟨fun h => sphereRadius_neg (Or.inl h), fun h => sphereRadius_pos h (by linarith [hτ.2])⟩⟩,
    by norm_num, h1, ?_, isCircleStep_circleFun m hq (t₀ := 3 / 4) (by norm_num) fun τ hτ =>
      ⟨fun h => sphereRadius_neg (Or.inr h), fun h => sphereRadius_pos (by linarith [hτ.1]) h⟩⟩
  · filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with τ hτ
    exact hasLevel_sphereCobordism (Or.inl hτ)
  · filter_upwards [isOpen_Ioi.mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with τ hτ
    exact hasLevel_sphereCobordism (Or.inr hτ)

/-- The death of a circle beside a strand with `m` marks. -/
noncomputable def deathStep : Step (besideFrame m) (aloneFrame m) :=
  ⟨some .death, flip (sameMark m), aloneFrame m, aloneFrame m, sphereCobordism, 1 / 2, 1,
    (shows_sphere m).2⟩

/-- The birth and death of a circle beside a strand is a movie of the product with a sphere. -/
theorem presents_sphereCobordism : Movie.Presents (@Quiver.Path.cons _ (movieQuiver _) _ _ _
    (@Quiver.Hom.toPath _ (movieQuiver _) _ _ (birthStep m)) (deathStep m)) sphereCobordism :=
  ⟨_, TangleCobordism.IsotopicB.refl _, 1 / 2, ⟨0, fun τ (hτ : τ ≤ 0) =>
    hasLevel_sphereCobordism (Or.inl (by linarith)), (shows_sphere m).1⟩, (shows_sphere m).2⟩

end Movies

end FurtherTheorems.TangleMovie
