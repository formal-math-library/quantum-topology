/-
The standard pictures moved onto the ribbons in the cube.
-/
import Canon.Lemmas.SharedLemmasB.SkeinPictures.Arms
import Canon.Lemmas.SharedLemmasB.SkeinPictures.Infty
import Canon.Lemmas.SharedLemmasB.SkeinPictures.Zero
import Canon.Lemmas.Skein.HonestCube
import Canon.Skein.KauffmanPictures

/-!
# The standard pictures and the ribbons of the cube

The smooth skein triples have the standard crossing and its smoothings inside the standard ball;
the topological ones have a crossing ribbon and two smoothing ribbons in the cube `[-1, 1]³`.  The
linear map `SharedLemmasB.SkeinPictures.cubeChart` puts this cube inside the standard ball, and there
each of the three pictures is moved onto its ribbon, with the same four arms left outside the cube.

## Main definitions and results

* `SharedLemmasB.SkeinPictures.IsPictureMove`: a move takes a picture to a ribbon.
* `SharedLemmasB.SkeinPictures.exists_isPictureMove_crossing`,
  `SharedLemmasB.SkeinPictures.exists_isPictureMove_zero`,
  `SharedLemmasB.SkeinPictures.exists_isPictureMove_infty`: the three moves.
-/

open Set Skein

noncomputable section

namespace SharedLemmasB.SkeinPictures

/-- The place of the cube `[-1, 1]³` in the standard ball. -/
def cubeChart (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.1 + 2 * x.2.1, 2 * x.2.1 - x.1, 2 * x.2.2]

theorem cubeChart_sub (x : ℝ × ℝ × ℝ) : (cubeChart x) 1 - (cubeChart x) 0 = -(2 * x.1) := by
  simp [cubeChart]
  ring

theorem cubeChart_add (x : ℝ × ℝ × ℝ) : (cubeChart x) 0 + (cubeChart x) 1 = 4 * x.2.1 := by
  simp [cubeChart]
  ring

theorem cubeChart_two_eq_zero_iff (x : ℝ × ℝ × ℝ) : (cubeChart x) 2 = 0 ↔ x.2.2 = 0 := by
  simp [cubeChart]

theorem cubeChart_injective : Function.Injective cubeChart := fun x y h => by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1 - p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0 + p 1) h
  have h2 : 2 * x.2.2 = 2 * y.2.2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp only [cubeChart_sub, cubeChart_add] at h0 h1
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

theorem cubeChart_mem_ball {x : ℝ × ℝ × ℝ} (hx : x ∈ Icc (-1) 1) : cubeChart x ∈ standardBall := by
  obtain ⟨h0, h1, h2⟩ := (Canon.Skein.mem_cube_iff x).1 hx
  have := abs_le.1 h0
  have := abs_le.1 h1
  have := abs_le.1 h2
  intro k
  fin_cases k
  · exact abs_le.2 ⟨by simp [cubeChart]; linarith, by simp [cubeChart]; linarith⟩
  · exact abs_le.2 ⟨by simp [cubeChart]; linarith, by simp [cubeChart]; linarith⟩
  · exact abs_le.2 ⟨by simp [cubeChart]; linarith, by simp [cubeChart]; linarith⟩

/-- The cube consists of the points with `|y - x| ≤ 2`, `|x + y| ≤ 4` and `|z| ≤ 2`. -/
theorem mem_cubeChart_image {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ cubeChart '' Icc (-1) 1 ↔ |p 1 - p 0| ≤ 2 ∧ |p 0 + p 1| ≤ 4 ∧ |p 2| ≤ 2 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, h2⟩ := (Canon.Skein.mem_cube_iff x).1 hx
    rw [cubeChart_sub, cubeChart_add]
    change _ ∧ _ ∧ |2 * x.2.2| ≤ 2
    simp only [abs_mul, abs_neg, Nat.abs_ofNat]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(-(p 1 - p 0) / 2, (p 0 + p 1) / 4, p 2 / 2), (Canon.Skein.mem_cube_iff _).2 ?_, ?_⟩
    · simp only [abs_div, abs_neg, Nat.abs_ofNat]
      exact ⟨by linarith, by linarith, by linarith⟩
    · ext k
      fin_cases k <;> simp [cubeChart] <;> ring

/-- A number is near one of two opposite numbers when its absolute value is near theirs. -/
theorem abs_abs_sub_abs_le_iff {a b c : ℝ} : |(|a|) - (|b|)| ≤ c ↔ |a - b| ≤ c ∨ |a + b| ≤ c := by
  constructor
  · intro h
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] at h
    · exact .inl h
    · exact .inr (by rwa [sub_neg_eq_add] at h)
    · exact .inr (by rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm] at h)
    · exact .inl (by rwa [← abs_neg, neg_sub, neg_sub_neg, abs_sub_comm, abs_sub_comm] at h)
  · rintro (h | h)
    · exact (abs_abs_sub_abs_le_abs_sub a b).trans h
    · have := abs_abs_sub_abs_le_abs_sub a (-b)
      rw [abs_neg, sub_neg_eq_add] at this
      exact this.trans h

/-- The parts of the pictures outside the cube. -/
def outerArms : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ 2 < |p 1 - p 0| ∧ (|p 0| ≤ 1 / 4 ∨ |p 1| ≤ 1 / 4)}

/-- The move `f` takes the picture `S` to the ribbon `R` of the cube: it takes the part of `S`
inside the arms to `R` and leaves the common arms outside the cube; and it takes the cross-sections
of the arms at distance `11 / 4` to the ends of the ribbons. -/
structure IsPictureMove (S : Set (EuclideanSpace ℝ (Fin 3))) (R : Set (ℝ × ℝ × ℝ))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  isMoveIn : IsMoveIn standardBall f
  inside : Icc (-1) 1 ∩ cubeChart ⁻¹' (f '' S) = R
  outside : f '' S \ cubeChart '' Icc (-1) 1 = outerArms
  ends : ∀ e y : ℝ, |e| = 1 → |y| ≤ 1 / 4 → f !₂[e * (11 / 4), y, 0] = !₂[e * 2 + y, y, 0] ∧
    f !₂[y, e * (11 / 4), 0] = !₂[y, e * 2 + y, 0]

/-- A subset that is mapped to itself in both directions is its own image. -/
theorem image_eq_self_of_mem_iff {X : Type*} {f : X → X} (hf : Function.Surjective f) {S : Set X}
    (h : ∀ p, f p ∈ S ↔ p ∈ S) : f '' S = S := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => (h p).2 hp) fun y hy => ?_
  obtain ⟨p, rfl⟩ := hf y
  exact ⟨p, (h p).1 hy, rfl⟩

/-- After the arms are pulled in, a move that takes a picture to the ribbon and the arms, and fixes
the ends of the ribbons, is as wanted. -/
theorem IsPictureMove.of_comp {S T : Set (EuclideanSpace ℝ (Fin 3))} {R : Set (ℝ × ℝ × ℝ)}
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : IsMoveIn standardBall f)
    (hg : IsMoveIn standardBall g) (hgS : ∀ p, g p ∈ S ↔ p ∈ S) (hS : f '' S = T)
    (hge : ∀ e y : ℝ, |e| = 1 → |y| ≤ 1 / 4 → g !₂[e * (11 / 4), y, 0] = !₂[e * 2 + y, y, 0] ∧
      g !₂[y, e * (11 / 4), 0] = !₂[y, e * 2 + y, 0])
    (hfe : ∀ e y : ℝ, |e| = 1 → |y| ≤ 1 / 4 → f !₂[e * 2 + y, y, 0] = !₂[e * 2 + y, y, 0] ∧
      f !₂[y, e * 2 + y, 0] = !₂[y, e * 2 + y, 0])
    (h1 : ∀ p ∈ T, |p 1 - p 0| ≤ 2 → |p 0 + p 1| ≤ 4 ∧ |p 2| ≤ 2)
    (h2 : ∀ p : EuclideanSpace ℝ (Fin 3), 2 < |p 1 - p 0| →
      (p ∈ T ↔ p 2 = 0 ∧ (|p 0| ≤ 1 / 4 ∨ |p 1| ≤ 1 / 4)))
    (h3 : ∀ x ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, cubeChart x ∈ T ↔ x ∈ R)
    (h4 : R ⊆ Icc (-1) 1) : IsPictureMove S R (f ∘ g) := by
  have e : (f ∘ g) '' S = T := by
    rw [image_comp, image_eq_self_of_mem_iff hg.bijective.2 hgS, hS]
  refine ⟨hf.comp hg, ?_, ?_, fun e y he hy => ?_⟩
  · rw [e]
    ext x
    exact ⟨fun h => (h3 x h.1).1 h.2, fun h => ⟨h4 h, (h3 x (h4 h)).2 h⟩⟩
  · rw [e]
    ext p
    rw [mem_sdiff, mem_cubeChart_image]
    rcases le_or_gt |p 1 - p 0| 2 with h | h
    · exact iff_of_false (fun h' => h'.2 ⟨h, h1 p h'.1 h⟩) fun h' => h'.2.1.not_ge h
    · rw [h2 p h]
      exact ⟨fun h' => ⟨h'.1.1, h, h'.1.2⟩, fun h' => ⟨⟨h'.1, h'.2.2⟩, fun h'' => h.not_ge h''.1⟩⟩
  · simp only [Function.comp_apply, (hge e y he hy).1, (hge e y he hy).2, hfe e y he hy, and_self]

/-- The ends of the ribbons lie in the planes `y - x = ± 2`, far from the line `x + y = 0`. -/
theorem abs_end {e y : ℝ} (he : |e| = 1) (hy : |y| ≤ 1 / 4) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p = !₂[e * 2 + y, y, 0] ∨ p = !₂[y, e * 2 + y, 0]) :
    |p 1 - p 0| = 2 ∧ 3 / 2 ≤ |p 0 + p 1| := by
  have h1 : |p 1 - p 0| = |e * 2| ∧ p 0 + p 1 = e * 2 + y * 2 := by
    rcases hp with rfl | rfl
    · exact ⟨by rw [← abs_neg]; congr 1; simp, by simp; ring⟩
    · exact ⟨by simp, by simp; ring⟩
  have h2 : |e * 2| = 2 := by rw [abs_mul, he, one_mul, Nat.abs_ofNat]
  have h3 := abs_sub_abs_le_abs_add (e * 2) (y * 2)
  rw [h2, abs_mul, Nat.abs_ofNat] at h3
  rw [h1.1, h1.2]
  exact ⟨h2, by linarith⟩

/-- The four arms in the coordinates `x + y` and `y - x`. -/
theorem abs_sub_le_half_iff (p : EuclideanSpace ℝ (Fin 3)) :
    |(|p 0 + p 1|) - (|p 1 - p 0|)| ≤ 1 / 2 ↔ |p 0| ≤ 1 / 4 ∨ |p 1| ≤ 1 / 4 := by
  rw [abs_abs_sub_abs_le_iff, show p 0 + p 1 - (p 1 - p 0) = 2 * p 0 by ring,
    show p 0 + p 1 + (p 1 - p 0) = 2 * p 1 by ring, abs_mul, abs_mul, Nat.abs_ofNat]
  constructor <;> exact Or.imp (fun h => by linarith) fun h => by linarith

open KauffmanSkein.IsSkeinRelated in
/-- **The `∞`-smoothing** is moved onto the two straight ribbons. -/
theorem exists_isPictureMove_infty : ∃ f, IsPictureMove inftySmoothing bSmoothingRibbon f := by
  obtain ⟨g, hg, hgS, -, -, hge⟩ := exists_arms_move
  obtain ⟨f, hf, hS, hfix⟩ := exists_infty_move
  refine ⟨_, .of_comp hf hg (fun p => (hgS p).2.2.2) hS hge (fun e y he hy =>
    ⟨hfix _ (abs_end he hy (.inl rfl)).1.ge, hfix _ (abs_end he hy (.inr rfl)).1.ge⟩)
    (fun p hp h => ?_) (fun p h => ?_) (fun x hx => ?_) fun x hx => ?_⟩
  · have h1 := hp.2
    rw [max_eq_left h] at h1
    rw [hp.1, abs_zero]
    exact ⟨by linarith [(abs_le.1 h1).2], zero_le_two⟩
  · rw [mem_ofPred_eq, max_eq_right h.le, abs_sub_le_half_iff]
  · have h1 := ((Canon.Skein.mem_cube_iff x).1 hx).1
    have h2 : |4 * |x.2.1| - 2| ≤ 1 / 2 ↔ |x.2.1 - 1 / 2| ≤ 1 / 8 ∨ |x.2.1 + 1 / 2| ≤ 1 / 8 := by
      rw [← abs_abs_sub_abs_le_iff, abs_of_pos (one_half_pos : (0 : ℝ) < 1 / 2),
        show 4 * |x.2.1| - 2 = 4 * (|x.2.1| - 1 / 2) by ring, abs_mul, Nat.abs_ofNat]
      constructor <;> intro <;> linarith
    rw [mem_ofPred_eq, cubeChart_add, cubeChart_sub, abs_neg, abs_mul, abs_mul]
    simp only [Nat.abs_ofNat]
    rw [max_eq_left (by linarith), h2, cubeChart_two_eq_zero_iff]
    exact ⟨fun h => ⟨h.1, h1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · rw [Canon.Skein.mem_cube_iff, hx.1, abs_zero]
    refine ⟨hx.2.1, ?_, zero_le_one⟩
    have h1 := abs_abs_sub_abs_le_iff.2 hx.2.2
    rw [abs_of_pos (one_half_pos : (0 : ℝ) < 1 / 2)] at h1
    linarith [(abs_le.1 h1).2]

open KauffmanSkein.IsSkeinRelated in
/-- **The `0`-smoothing** is moved onto the ribbon with two caps. -/
theorem exists_isPictureMove_zero : ∃ f, IsPictureMove zeroSmoothing aSmoothingRibbon f := by
  obtain ⟨g, hg, hgS, -, -, hge⟩ := exists_arms_move
  obtain ⟨f, hf, hS, hfix⟩ := exists_zero_move
  refine ⟨_, .of_comp hf hg (fun p => (hgS p).2.2.1) hS hge (fun e y he hy =>
    ⟨hfix _ (abs_end he hy (.inl rfl)).1.ge (abs_end he hy (.inl rfl)).2,
      hfix _ (abs_end he hy (.inr rfl)).1.ge (abs_end he hy (.inr rfl)).2⟩)
    (fun p hp h => ?_) (fun p h => ?_) (fun x hx => ?_) fun x hx => ?_⟩
  · have h1 := hp.2
    rw [max_eq_left (a := (1 : ℝ)) (by linarith)] at h1
    rw [hp.1, abs_zero]
    have h2 := le_max_right (2 - |p 1 - p 0|) (|p 0 + p 1| / 2)
    exact ⟨by linarith [(abs_le.1 h1).2], zero_le_two⟩
  · have h1 : |p 0 + p 1| / 2 - |p 1 - p 0| / 2 = 1 / 2 * (|p 0 + p 1| - |p 1 - p 0|) := by ring
    rw [mem_ofPred_eq, max_eq_right (by linarith [abs_nonneg (p 0 + p 1)]),
      max_eq_right (by linarith), ← abs_sub_le_half_iff, h1, abs_mul,
      abs_of_pos (one_half_pos : (0 : ℝ) < 1 / 2)]
    exact and_congr_right fun _ => by constructor <;> intro <;> linarith
  · have h1 := ((Canon.Skein.mem_cube_iff x).1 hx).1
    rw [mem_ofPred_eq, cubeChart_add, cubeChart_sub, abs_neg, abs_mul, abs_mul]
    simp only [Nat.abs_ofNat]
    rw [max_eq_left (a := (1 : ℝ)) (by linarith), cubeChart_two_eq_zero_iff, abs_le]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have h2 := max_le_iff.1 (sub_le_iff_le_add.1 h.2)
      refine ⟨by linarith [h2.1], h1, by linarith [h2.2], fun h3 => ?_⟩
      have h4 : max (2 - 2 * |x.1|) (4 * |x.2.1| / 2) < 3 / 4 :=
        max_lt (by linarith [h3.1]) (by linarith [h3.2])
      linarith [h.1]
    · obtain ⟨h2, -, h3, h4⟩ := h
      refine ⟨?_, sub_le_iff_le_add.2 (max_le (by linarith) (by linarith))⟩
      rcases le_or_gt |x.1| (5 / 8) with h5 | h5
      · linarith [le_max_left (2 - 2 * |x.1|) (4 * |x.2.1| / 2)]
      · have h6 : 3 / 8 ≤ |x.2.1| := not_lt.1 fun h => h4 ⟨h5, h⟩
        linarith [le_max_right (2 - 2 * |x.1|) (4 * |x.2.1| / 2)]
  · rw [Canon.Skein.mem_cube_iff, hx.1, abs_zero]
    exact ⟨hx.2.2.1, hx.2.2.2.1.trans (by norm_num), zero_le_one⟩

theorem ridge_mem (q : ℝ) : ridge q ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg q])⟩

theorem ridge_eq_zero {q : ℝ} (h : 2 ≤ |q|) : ridge q = 0 := max_eq_left (by linarith)

/-- The upper ribbon of the crossing in the cube. -/
def overRibbon : Set (ℝ × ℝ × ℝ) :=
  {x | |x.1| ≤ 1 ∧ |x.2.1 - x.1 / 2| ≤ 1 / 8 ∧ x.2.2 = (1 - |x.1|) / 2}

/-- The lower ribbon of the crossing in the cube. -/
def underRibbon : Set (ℝ × ℝ × ℝ) :=
  {x | |x.1| ≤ 1 ∧ |x.2.1 + x.1 / 2| ≤ 1 / 8 ∧ x.2.2 = -((1 - |x.1|) / 2)}

/-- The upper band at its new height. -/
def overRidge : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 1| ≤ 1 / 4 ∧ p 2 = ridge (p 1 - p 0)}

/-- The lower band at its new height. -/
def underRidge : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 0| ≤ 1 / 4 ∧ p 2 = -ridge (p 1 - p 0)}

theorem cubeChart_mem_ridge_iff {x : ℝ × ℝ × ℝ} (h : |x.1| ≤ 1) :
    (cubeChart x ∈ overRidge ↔ x ∈ overRibbon) ∧ (cubeChart x ∈ underRidge ↔ x ∈ underRibbon) := by
  have h1 : ridge ((cubeChart x) 1 - (cubeChart x) 0) = 1 - |x.1| := by
    rw [cubeChart_sub, ridge, abs_neg, abs_mul, Nat.abs_ofNat, max_eq_right (by linarith)]
    ring
  constructor
  · change |2 * x.2.1 - x.1| ≤ 1 / 4 ∧ 2 * x.2.2 = _ ↔ _
    rw [h1, show 2 * x.2.1 - x.1 = 2 * (x.2.1 - x.1 / 2) by ring, abs_mul, Nat.abs_ofNat]
    exact ⟨fun h' => ⟨h, by linarith [h'.1], by linarith [h'.2]⟩,
      fun h' => ⟨by linarith [h'.2.1], by linarith [h'.2.2]⟩⟩
  · change |x.1 + 2 * x.2.1| ≤ 1 / 4 ∧ 2 * x.2.2 = _ ↔ _
    rw [h1, show x.1 + 2 * x.2.1 = 2 * (x.2.1 + x.1 / 2) by ring, abs_mul, Nat.abs_ofNat]
    exact ⟨fun h' => ⟨h, by linarith [h'.1], by linarith [h'.2]⟩,
      fun h' => ⟨by linarith [h'.2.1], by linarith [h'.2.2]⟩⟩

open KauffmanSkein.IsSkeinRelated in
theorem crossingRibbon_eq : crossingRibbon = overRibbon ∪ underRibbon :=
  ext fun _ => and_or_left

/-- A ribbon of the cube is the part of a ridge with `|y - x| ≤ 2`. -/
theorem cubeChart_image_eq {T : Set (EuclideanSpace ℝ (Fin 3))} {R : Set (ℝ × ℝ × ℝ)}
    (hR : ∀ x ∈ R, |x.1| ≤ 1) (h : ∀ x : ℝ × ℝ × ℝ, |x.1| ≤ 1 → (cubeChart x ∈ T ↔ x ∈ R)) :
    cubeChart '' R = T ∩ {p | |p 1 - p 0| ≤ 2} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(h x (hR x hx)).2 hx, ?_⟩
    rw [mem_ofPred_eq, cubeChart_sub, abs_neg, abs_mul, Nat.abs_ofNat]
    linarith [hR x hx]
  · rintro ⟨hp, hq⟩
    have e : cubeChart (-(p 1 - p 0) / 2, (p 0 + p 1) / 4, p 2 / 2) = p := by
      ext k
      fin_cases k <;> simp [cubeChart] <;> ring
    refine ⟨_, (h _ ?_).1 (e.symm ▸ hp), e⟩
    rw [mem_ofPred_eq] at hq
    simp only [abs_div, abs_neg, Nat.abs_ofNat]
    linarith

open KauffmanSkein.IsSkeinRelated in
/-- **The crossing** is moved onto the two ribbons that cross, each band onto its ribbon. -/
theorem exists_isPictureMove_crossing : ∃ f, IsPictureMove crossingTangle crossingRibbon f ∧
    f '' (overBand ∩ {p | |p 0| ≤ 11 / 4}) = cubeChart '' overRibbon ∧
    f '' (underBand ∩ {p | |p 1| ≤ 11 / 4}) = cubeChart '' underRibbon := by
  obtain ⟨g, hg, hgS, hgO, hgU, hge⟩ := exists_arms_move
  obtain ⟨f, hf, hfO, hfU⟩ := exists_crossing_move
  have hO : ∀ P : ℝ → ℝ → Prop, f '' (overBand ∩ {p | P (p 0) (p 1)}) =
      overRidge ∩ {p | P (p 0) (p 1)} := fun P => by
    ext p
    constructor
    · rintro ⟨p, ⟨hp, h⟩, rfl⟩
      rw [hfO p hp.1 hp.2]
      exact ⟨⟨hp.1, rfl⟩, h⟩
    · rintro ⟨hp, h⟩
      refine ⟨!₂[p 0, p 1, hill (p 0)], ⟨⟨hp.1, rfl⟩, h⟩, (hfO _ ?_ rfl).trans ?_⟩
      · exact hp.1
      ext k
      fin_cases k <;> simp [hp.2]
  have hU : ∀ P : ℝ → ℝ → Prop, f '' (underBand ∩ {p | P (p 0) (p 1)}) =
      underRidge ∩ {p | P (p 0) (p 1)} := fun P => by
    ext p
    constructor
    · rintro ⟨p, ⟨hp, h⟩, rfl⟩
      rw [hfU p hp.1 hp.2]
      exact ⟨⟨hp.1, rfl⟩, h⟩
    · rintro ⟨hp, h⟩
      refine ⟨!₂[p 0, p 1, -hill (p 1)], ⟨⟨hp.1, rfl⟩, h⟩, (hfU _ ?_ rfl).trans ?_⟩
      · exact hp.1
      ext k
      fin_cases k <;> simp [hp.2]
  have hS : f '' crossingTangle = overRidge ∪ underRidge := by
    have h1 := hO fun _ _ => True
    have h2 := hU fun _ _ => True
    simp only [ofPred_true, inter_univ] at h1 h2
    rw [← h1, ← h2, ← image_union]
    rfl
  have key : ∀ {S V : Set (EuclideanSpace ℝ (Fin 3))}, (∀ p, g p ∈ S ↔ p ∈ S) →
      (∀ p ∈ S, |(g p) 1 - (g p) 0| ≤ 2 ↔ p ∈ V) →
      g '' (S ∩ V) = S ∩ {p | |p 1 - p 0| ≤ 2} := fun {S V} h1 h2 => by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => ⟨(h1 p).2 hp.1, (h2 p hp.1).2 hp.2⟩) ?_
    rintro y ⟨hy, hy'⟩
    obtain ⟨p, rfl⟩ := hg.bijective.2 y
    exact ⟨p, ⟨(h1 p).1 hy, (h2 p ((h1 p).1 hy)).1 hy'⟩, rfl⟩
  refine ⟨f ∘ g, .of_comp hf hg (fun p => or_congr (hgS p).1 (hgS p).2.1) hS hge
    (fun e y he hy => ?_) (fun p hp h => ?_) (fun p h => ?_) (fun x hx => ?_) fun x hx => ?_,
    ?_, ?_⟩
  · have h1 : 1 ≤ |e * 2 + y| := by
      have := abs_sub_abs_le_abs_add (e * 2) y
      rw [abs_mul, he, one_mul, Nat.abs_ofNat] at this
      linarith
    rw [hfO _ hy (hill_of_one_le h1).symm, hfU _ hy (neg_eq_zero.2 (hill_of_one_le h1)).symm,
      ridge_eq_zero (abs_end he hy (.inl rfl)).1.ge, ridge_eq_zero (abs_end he hy (.inr rfl)).1.ge,
      neg_zero]
    exact ⟨rfl, rfl⟩
  · have h1 := ridge_mem (p 1 - p 0)
    have h2 := abs_le.1 h
    rcases hp with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4] <;> have h5 := abs_le.1 h3
    · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
    · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩⟩
  · change _ ∧ _ ∨ _ ∧ _ ↔ _
    rw [ridge_eq_zero h.le, neg_zero, ← or_and_right, and_comm, or_comm]
  · have h1 := ((Canon.Skein.mem_cube_iff x).1 hx).1
    rw [crossingRibbon_eq]
    exact or_congr (cubeChart_mem_ridge_iff h1).1 (cubeChart_mem_ridge_iff h1).2
  · have h : |x.1| ≤ 1 := hx.1
    have h1 := abs_le.1 h
    have h2 := abs_nonneg x.1
    refine (Canon.Skein.mem_cube_iff x).2 ⟨h, ?_⟩
    rcases hx.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4] <;> have h5 := abs_le.1 h3 <;>
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rw [image_comp, key (V := {p | |p 0| ≤ 11 / 4}) (fun p => (hgS p).1) hgO,
      hO fun u v => |v - u| ≤ 2,
      cubeChart_image_eq (fun x hx => hx.1) fun x hx => (cubeChart_mem_ridge_iff hx).1]
  · rw [image_comp, key (V := {p | |p 1| ≤ 11 / 4}) (fun p => (hgS p).2.1) hgU,
      hU fun u v => |v - u| ≤ 2,
      cubeChart_image_eq (fun x hx => hx.1) fun x hx => (cubeChart_mem_ridge_iff hx).2]

end SharedLemmasB.SkeinPictures

end
