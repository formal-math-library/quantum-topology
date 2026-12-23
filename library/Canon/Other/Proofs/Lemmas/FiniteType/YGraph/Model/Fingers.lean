import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.LineFamily

/-!
# Fingers round the ellipses of a Y-graph

A finger is a graph over its line, in the plane of the ellipse, that passes the origin beyond
`-2` and is on the positive side from `|b| = 2` on. Three fingers, one in each plane, are
disjoint, so all triples are joined by straight families. From a standard triple the third and
the first finger are drawn back to their lines and the second is slid along the two straight
lines until the linear height `x + y - z` is linear along it.

## Main definitions

* `Canon.YGraphModel.IsFinger`
* `Canon.YGraphModel.finalCurve`: the second finger at the end.

## Main results

* `Canon.YGraphModel.isLineFamily_fingers`, `Canon.YGraphModel.isLineFamily_retractThird`,
  `Canon.YGraphModel.isLineFamily_retractFirst`, `Canon.YGraphModel.isLineFamily_slide`
-/

noncomputable section

open Set Function Real Filter
open scoped ContDiff Topology

namespace Canon.YGraphModel

open UnknotTube (V)

/-- A finger, as a graph over the line in the plane of the ellipse. -/
structure IsFinger (G : ℝ → ℝ) : Prop where
  /-- The finger is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- Far out it is the line. -/
  eq_line : ∃ T, ∀ b, T ≤ |b| → G b = 7 / 3
  /-- Over the origin it is beyond the far end of the ellipse. -/
  zero_lt : G 0 < -2
  /-- From two on it is on the side of the line. -/
  pos : ∀ b, 2 ≤ |b| → 0 < G b

theorem IsFinger.combine {G G' : ℝ → ℝ} (hG : IsFinger G) (hG' : IsFinger G') {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsFinger fun b => (1 - s) * G b + s * G' b where
  contDiff := (contDiff_const.mul hG.contDiff).add (contDiff_const.mul hG'.contDiff)
  eq_line := by
    obtain ⟨T, hT⟩ := hG.eq_line
    obtain ⟨T', hT'⟩ := hG'.eq_line
    exact ⟨max T T', fun b hb => by
      rw [hT b (le_trans (le_max_left _ _) hb), hT' b (le_trans (le_max_right _ _) hb)]; ring⟩
  zero_lt := by
    nlinarith [hs.1, hs.2, hG.zero_lt, hG'.zero_lt, mul_le_mul_of_nonneg_left hG.zero_lt.le
      (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left hG'.zero_lt.le hs.1]
  pos b hb := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; linarith [hG.pos b hb]
    · have := mul_pos h (hG'.pos b hb)
      have := mul_nonneg (sub_nonneg.2 hs.2) (hG.pos b hb).le
      linarith

theorem planar_eq_succ {j : Fin 3} {a b a' b' : ℝ} (h : planar j a b = planar (j + 1) a' b') :
    a = 0 ∧ b = a' ∧ b' = 0 := by
  have h0 := congrArg (fun p : V => p 0) h
  have h1 := congrArg (fun p : V => p 1) h
  have h2 := congrArg (fun p : V => p 2) h
  fin_cases j <;> simp [planar] at h0 h1 h2 <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem planar_inj {j : Fin 3} {a b a' b' : ℝ} (h : planar j a b = planar j a' b') :
    a = a' ∧ b = b' :=
  ⟨by simpa [planar_apply_self] using congrArg (fun p : V => p j) h,
    by simpa [planar_apply_one] using congrArg (fun p : V => p (j + 1)) h⟩

theorem planar_eq_zero {j : Fin 3} {a b : ℝ} (h : planar j a b = 0) : a = 0 ∧ b = 0 :=
  ⟨by simpa [planar_apply_self] using congrArg (fun p : V => p j) h,
    by simpa [planar_apply_one] using congrArg (fun p : V => p (j + 1)) h⟩

/-- Three curves with distinct values are injective together, one pair in each cyclic order
being enough. -/
theorem injective_of_succ {C : Fin 3 → ℝ → V} (hs : ∀ j, Injective (C j))
    (hd : ∀ j t u, C j t ≠ C (j + 1) u) : Injective fun x : Fin 3 × ℝ => C x.1 x.2 := by
  rintro ⟨j, t⟩ ⟨k, u⟩ h
  have key : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ j = k + 1 := by decide
  rcases key j k with rfl | rfl | rfl
  · exact congrArg _ (hs _ h)
  · exact absurd h (hd _ _ _)
  · exact absurd h.symm (hd _ _ _)

/-- The three graphs of fingers. -/
def fingers (G : Fin 3 → ℝ → ℝ) (j : Fin 3) (b : ℝ) : V := planar j (G j b) b

/-- Straight families of triples of fingers are line families. -/
theorem isLineFamily_fingers {G G' : Fin 3 → ℝ → ℝ} (hG : ∀ j, IsFinger (G j))
    (hG' : ∀ j, IsFinger (G' j)) :
    IsLineFamily fun s => fingers fun j b => (1 - s) * G j b + s * G' j b where
  contDiff j := contDiff_planar j (((contDiff_const.sub contDiff_fst).mul
    ((hG j).contDiff.comp contDiff_snd)).add
      (contDiff_fst.mul ((hG' j).contDiff.comp contDiff_snd))) contDiff_snd
  eq_line := by
    choose T hT using fun j => (hG j).eq_line
    choose T' hT' using fun j => (hG' j).eq_line
    refine ⟨max (max (max (T 0) (T 1)) (T 2)) (max (max (T' 0) (T' 1)) (T' 2)),
      fun s _ j b hb => ?_⟩
    have h1 : T j ≤ |b| ∧ T' j ≤ |b| := by
      simp only [max_le_iff] at hb
      fin_cases j <;> simp <;> tauto
    show planar j ((1 - s) * G j b + s * G' j b) b = line j b
    rw [hT j b h1.1, hT' j b h1.2, line]
    congr 1
    ring
  deriv_ne_zero s hs j b := by
    have hd := ((hG j).combine (hG' j) hs).contDiff.differentiable (by simp) b
    show deriv (fun t => planar j ((1 - s) * G j t + s * G' j t) t) b ≠ 0
    rw [(hasDerivAt_planar j hd.hasDerivAt (hasDerivAt_id' b)).deriv]
    exact fun e => one_ne_zero (planar_eq_zero e).2
  injective s hs := injective_of_succ (C := fingers fun j b => (1 - s) * G j b + s * G' j b)
    (fun j t u h => (planar_inj h).2) fun j t u h => by
      obtain ⟨h0, h1, h2⟩ := planar_eq_succ h
      subst h2
      have hlt := ((hG (j + 1)).combine (hG' (j + 1)) hs).zero_lt
      have hp := ((hG j).combine (hG' j) hs).pos t
      rcases le_or_gt 2 |t| with ht | ht
      · exact absurd h0 (hp ht).ne'
      · linarith [(abs_lt.1 ht).1]

/-! ### The standard finger -/

/-- One on `[-1, 1]`, zero from `3/2` on. -/
def bump (b : ℝ) : ℝ := smoothTransition ((9 - 4 * b ^ 2) / 5)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).div_const _)

theorem bump_eq_one {b : ℝ} (h : |b| ≤ 1) : bump b = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs b, abs_nonneg b])

theorem bump_eq_zero {b : ℝ} (h : 3 / 2 ≤ |b|) : bump b = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs b])

theorem bump_mem (b : ℝ) : bump b ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem bump_le_bump {a b : ℝ} (h : |a| ≤ |b|) : bump b ≤ bump a :=
  smoothTransition.monotone (by nlinarith [sq_abs a, sq_abs b, abs_nonneg a])

theorem deriv_bump_eq_zero {b : ℝ} (h : |b| < 1 ∨ 3 / 2 < |b|) : deriv bump b = 0 := by
  rcases h with h | h
  · have : bump =ᶠ[𝓝 b] fun _ => (1 : ℝ) :=
      (continuous_abs.continuousAt.eventually (gt_mem_nhds h)).mono fun t ht => bump_eq_one ht.le
    rw [this.deriv_eq, deriv_const]
  · have : bump =ᶠ[𝓝 b] fun _ => (0 : ℝ) :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds h)).mono fun t ht => bump_eq_zero ht.le
    rw [this.deriv_eq, deriv_const]

/-- The standard finger. -/
def standardFinger (b : ℝ) : ℝ := 7 / 3 - 16 / 3 * bump b

theorem contDiff_standardFinger : ContDiff ℝ ∞ standardFinger :=
  contDiff_const.sub (contDiff_const.mul contDiff_bump)

theorem standardFinger_far {b : ℝ} (h : 3 / 2 ≤ |b|) : standardFinger b = 7 / 3 := by
  rw [standardFinger, bump_eq_zero h]; ring

theorem standardFinger_middle {b : ℝ} (h : |b| ≤ 1) : standardFinger b = -3 := by
  rw [standardFinger, bump_eq_one h]; norm_num

theorem isFinger_standardFinger : IsFinger standardFinger where
  contDiff := contDiff_standardFinger
  eq_line := ⟨3 / 2, fun b hb => standardFinger_far hb⟩
  zero_lt := by rw [standardFinger_middle (by norm_num)]; norm_num
  pos b hb := by rw [standardFinger_far (by linarith)]; norm_num

theorem antitoneOn_standardFinger : AntitoneOn standardFinger (Iic (1 / 2)) := by
  intro a (ha : a ≤ 1 / 2) b (hb : b ≤ 1 / 2) hab
  rcases le_or_gt b 0 with h | h
  · have := bump_le_bump (a := b) (b := a) (by
      rw [abs_of_nonpos h, abs_of_nonpos (hab.trans h)]; linarith)
    simp only [standardFinger]; linarith
  · rw [standardFinger_middle (b := b) (by rw [abs_of_pos h]; linarith)]
    simp only [standardFinger]
    linarith [(bump_mem a).2]

theorem deriv_standardFinger_nonpos {z : ℝ} (h : z ≤ 1 / 2) : deriv standardFinger z ≤ 0 := by
  rcases lt_or_eq_of_le h with h | rfl
  · rw [← derivWithin_of_mem_nhds (s := Iic (1 / 2)) (Iic_mem_nhds h)]
    exact antitoneOn_standardFinger.derivWithin_nonpos
  · have : standardFinger =ᶠ[𝓝 (1 / 2)] fun _ => (-3 : ℝ) :=
      (continuous_abs.continuousAt.eventually (gt_mem_nhds (show |(1 / 2 : ℝ)| < 1 by
          norm_num))).mono
        fun t ht => standardFinger_middle ht.le
    rw [this.deriv_eq, deriv_const]

/-! ### Drawing back the third finger -/

/-- The height of the second finger after it is pushed off the disc of the third. -/
def liftedHeight (s z : ℝ) : ℝ := z + s * (16 / 3) * bump (2 * standardFinger z)

theorem contDiff_liftedHeight : ContDiff ℝ ∞ fun x : ℝ × ℝ => liftedHeight x.1 x.2 :=
  contDiff_snd.add ((contDiff_fst.mul contDiff_const).mul
    (contDiff_bump.comp (contDiff_const.mul (contDiff_standardFinger.comp contDiff_snd))))

theorem le_liftedHeight {s : ℝ} (hs : 0 ≤ s) (z : ℝ) : z ≤ liftedHeight s z :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (bump_mem _).1)

theorem eq_of_lifted_eq {s t u : ℝ} (h : standardFinger t = standardFinger u)
    (h' : liftedHeight s t = liftedHeight s u) : t = u := by
  simpa [liftedHeight, h] using h'

theorem liftedHeight_of_one_le {s z : ℝ} (h : 1 ≤ |standardFinger z|) : liftedHeight s z = z := by
  rw [liftedHeight, bump_eq_zero (by rw [abs_mul, abs_of_nonneg zero_le_two]; linarith)]
  ring

theorem liftedHeight_far (s : ℝ) {z : ℝ} (h : 3 / 2 ≤ |z|) : liftedHeight s z = z :=
  liftedHeight_of_one_le (by rw [standardFinger_far h]; norm_num)

theorem liftedHeight_zero_iff {s z : ℝ} (h : liftedHeight s z = 0)
    (hb : 1 ≤ |standardFinger z|) : z = 0 := by rwa [liftedHeight_of_one_le hb] at h

theorem standardFinger_eq_zero_imp {b : ℝ} (h : standardFinger b = 0) : 1 < |b| ∧ |b| < 3 / 2 := by
  refine ⟨lt_of_not_ge fun hb => ?_, lt_of_not_ge fun hb => ?_⟩
  · rw [standardFinger_middle hb] at h; norm_num at h
  · rw [standardFinger_far hb] at h; norm_num at h

theorem deriv_lifted_ne_zero (s z : ℝ) :
    deriv standardFinger z ≠ 0 ∨ deriv (liftedHeight s) z ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hd : HasDerivAt (liftedHeight s)
      (1 + s * (16 / 3) * (deriv bump (2 * standardFinger z) * (2 * deriv standardFinger z))) z :=
    (hasDerivAt_id z).add ((((contDiff_bump.differentiable (by simp) _).hasDerivAt).comp z
      (((contDiff_standardFinger.differentiable (by simp) z).hasDerivAt).const_mul 2)).const_mul _)
  rw [hd.deriv, h1] at h2
  norm_num at h2

/-- The family that draws the third finger back, pushing the second. -/
def retractThird (s : ℝ) : Fin 3 → ℝ → V :=
  ![fun b => planar 0 (standardFinger b) b,
    fun z => planar 1 (standardFinger z) (liftedHeight s z),
    fun b => planar 2 (7 / 3 - (1 - s) * (16 / 3) * bump b) b]

theorem retractThird_zero : retractThird 0 = fingers fun _ => standardFinger := by
  funext j b
  fin_cases j <;> simp [retractThird, fingers, liftedHeight, standardFinger]

theorem isLineFamily_retractThird : IsLineFamily retractThird where
  contDiff j := by
    fin_cases j
    · exact contDiff_planar 0 (contDiff_standardFinger.comp contDiff_snd) contDiff_snd
    · exact contDiff_planar 1 (contDiff_standardFinger.comp contDiff_snd) contDiff_liftedHeight
    · exact contDiff_planar 2 (contDiff_const.sub (((contDiff_const.sub contDiff_fst).mul
        contDiff_const).mul (contDiff_bump.comp contDiff_snd))) contDiff_snd
  eq_line := ⟨3 / 2, fun s _ j b hb => by
    fin_cases j <;>
      simp [retractThird, line, standardFinger_far hb, liftedHeight_far s hb, bump_eq_zero hb]⟩
  deriv_ne_zero s _ j b := by
    fin_cases j <;> intro e
    · have h := hasDerivAt_planar 0 ((contDiff_standardFinger.differentiable (by simp)
        b).hasDerivAt)
        (hasDerivAt_id b)
      exact one_ne_zero (planar_eq_zero (h.deriv.symm.trans e)).2
    · have hl : DifferentiableAt ℝ (liftedHeight s) b :=
        (contDiff_liftedHeight.comp (f := fun t : ℝ => (s, t))
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) b
      have h := hasDerivAt_planar 1 ((contDiff_standardFinger.differentiable (by simp)
          b).hasDerivAt)
        hl.hasDerivAt
      obtain ⟨h1, h2⟩ := planar_eq_zero (h.deriv.symm.trans e)
      exact (deriv_lifted_ne_zero s b).elim (· h1) (· h2)
    · have h := hasDerivAt_planar 2 ((((contDiff_bump.differentiable (by simp)
        b).hasDerivAt).const_mul
        ((1 - s) * (16 / 3))).const_sub (7 / 3)) (hasDerivAt_id b)
      exact one_ne_zero (planar_eq_zero (h.deriv.symm.trans e)).2
  injective s _ := injective_of_succ (fun j t u h => by
      fin_cases j <;> simp only [retractThird, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val] at h
      · exact (planar_inj h).2
      · exact eq_of_lifted_eq (planar_inj h).1 (planar_inj h).2
      · exact (planar_inj h).2) fun j t u h => by
      fin_cases j <;> simp only [retractThird, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.reduceAdd, Matrix.cons_val] at h
      · obtain ⟨h0, h1, h2⟩ := planar_eq_succ (j := 0) h
        obtain ⟨ht, ht'⟩ := standardFinger_eq_zero_imp h0
        have hu : u = 0 := liftedHeight_zero_iff h2 (by rw [← h1]; exact ht.le)
        rw [hu, standardFinger_middle (by norm_num)] at h1
        rw [h1] at ht'; norm_num at ht'
      · obtain ⟨h0, h1, h2⟩ := planar_eq_succ (j := 1) h
        rw [h2, bump_eq_one (b := 0) (by norm_num)] at h1
        rw [liftedHeight, h0, mul_zero, bump_eq_one (b := 0) (by norm_num)] at h1
        rw [show t = -3 by linarith, standardFinger_far (by norm_num)] at h0
        norm_num at h0
      · obtain ⟨h0, h1, h2⟩ := planar_eq_succ (j := 2) h
        rw [h2, standardFinger_middle (by norm_num)] at h1
        rw [h1, bump_eq_zero (by norm_num)] at h0
        norm_num at h0

/-! ### Drawing back the first finger -/

/-- The push of the second finger off the disc of the first. -/
def pushOut (z : ℝ) : ℝ := 16 / 3 * bump (standardFinger z) * bump (3 * liftedHeight 1 z)

theorem contDiff_liftedHeight_one : ContDiff ℝ ∞ (liftedHeight 1) :=
  contDiff_liftedHeight.comp (f := fun t : ℝ => ((1 : ℝ), t))
    (contDiff_const.prodMk contDiff_id)

theorem contDiff_pushOut : ContDiff ℝ ∞ pushOut :=
  (contDiff_const.mul (contDiff_bump.comp contDiff_standardFinger)).mul
    (contDiff_bump.comp (contDiff_const.mul contDiff_liftedHeight_one))

theorem pushOut_far {z : ℝ} (h : 3 / 2 ≤ |z|) : pushOut z = 0 := by
  rw [pushOut, standardFinger_far h, bump_eq_zero (b := 7 / 3) (by norm_num)]
  ring

/-- A point with coordinates `x`, `y`, `z`. -/
def coords (x y z : ℝ) : V := planar 0 x y + planar 2 z 0

theorem coords_apply (x y z : ℝ) :
    coords x y z 0 = x ∧ coords x y z 1 = y ∧ coords x y z 2 = z := by
  simp [coords, planar]

theorem coords_inj {x y z x' y' z' : ℝ} (h : coords x y z = coords x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨a, b, c⟩ := coords_apply x y z
  obtain ⟨a', b', c'⟩ := coords_apply x' y' z'
  exact ⟨a ▸ a' ▸ congrArg (fun p : V => p 0) h, b ▸ b' ▸ congrArg (fun p : V => p 1) h,
    c ▸ c' ▸ congrArg (fun p : V => p 2) h⟩

theorem contDiff_coords {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g h : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun x => coords (f x) (g x) (h x) :=
  (contDiff_planar 0 hf hg).add (contDiff_planar 2 hh contDiff_const)

theorem hasDerivAt_coords {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => coords (f s) (g s) (h s)) (coords f' g' h') t :=
  (hasDerivAt_planar 0 hf hg).add
    (hasDerivAt_planar 2 hh (hasDerivAt_const t (0 : ℝ)))

theorem planar_one_eq (a b : ℝ) : planar 1 a b = coords 0 a b := by
  ext i; fin_cases i <;> simp [coords, planar]

theorem planar_zero_eq (a b : ℝ) : planar 0 a b = coords a b 0 := by
  ext i; fin_cases i <;> simp [coords, planar]

theorem planar_two_eq (a b : ℝ) : planar 2 a b = coords b 0 a := by
  ext i; fin_cases i <;> simp [coords, planar]

theorem coords_zero : coords 0 0 0 = 0 := by
  ext i; fin_cases i <;> simp [coords, planar]

/-- A point of the second finger over the first one: there the push is that of the first. -/
theorem pushOut_eq {z : ℝ} (h : liftedHeight 1 z = 0) :
    pushOut z = 16 / 3 * bump (standardFinger z) := by
  rw [pushOut, h, mul_zero, bump_eq_one (b := 0) (by norm_num)]
  ring

/-- The second finger misses the disc of the first from where the finger is drawn back. -/
theorem bump_standardFinger_ne {z : ℝ} (h : liftedHeight 1 z = 0) :
    16 / 3 * bump (standardFinger z) ≠ 7 / 3 := by
  intro e
  rcases le_or_gt |standardFinger z| 1 with hy | hy
  · rw [bump_eq_one hy] at e; norm_num at e
  · have hz : z = 0 := liftedHeight_zero_iff h hy.le
    rw [hz, standardFinger_middle (b := 0) (by norm_num), bump_eq_zero (b := -3) (by norm_num)] at e
    norm_num at e

/-- At height `7/3` the lifted finger is off the plane of the third line. -/
theorem standardFinger_ne_zero_of_lifted {z : ℝ} (h : liftedHeight 1 z = 7 / 3) :
    standardFinger z ≠ 0 := fun h0 => by
  rw [liftedHeight, h0, mul_zero, bump_eq_one (b := 0) (by norm_num)] at h
  rw [show z = -3 by linarith, standardFinger_far (by norm_num)] at h0
  norm_num at h0

/-- The family that draws the first finger back, pushing the second. -/
def retractFirst (s : ℝ) : Fin 3 → ℝ → V :=
  ![fun b => planar 0 (7 / 3 - (1 - s) * (16 / 3) * bump b) b,
    fun z => coords (s * pushOut z) (standardFinger z) (liftedHeight 1 z),
    line 2]

theorem retractFirst_zero : retractFirst 0 = retractThird 1 := by
  funext j b
  fin_cases j
  · simp [retractFirst, retractThird, standardFinger]
  · simp [retractFirst, retractThird, planar_one_eq]
  · simp [retractFirst, retractThird, line]

theorem isLineFamily_retractFirst : IsLineFamily retractFirst where
  contDiff j := by
    fin_cases j
    · exact contDiff_planar 0 (contDiff_const.sub (((contDiff_const.sub contDiff_fst).mul
        contDiff_const).mul (contDiff_bump.comp contDiff_snd))) contDiff_snd
    · exact contDiff_coords (contDiff_fst.mul (contDiff_pushOut.comp contDiff_snd))
        (contDiff_standardFinger.comp contDiff_snd) (contDiff_liftedHeight_one.comp contDiff_snd)
    · exact (contDiff_line 2).comp contDiff_snd
  eq_line := ⟨3 / 2, fun s _ j b hb => by
    fin_cases j
    · simp [retractFirst, line, bump_eq_zero hb]
    · simp [retractFirst, line, standardFinger_far hb, liftedHeight_far 1 hb, pushOut_far hb,
        planar_one_eq]
    · simp [retractFirst]⟩
  deriv_ne_zero s _ j b := by
    fin_cases j <;> intro e
    · have h := hasDerivAt_planar 0 ((((contDiff_bump.differentiable (by simp)
        b).hasDerivAt).const_mul
        ((1 - s) * (16 / 3))).const_sub (7 / 3)) (hasDerivAt_id b)
      exact one_ne_zero (planar_eq_zero (h.deriv.symm.trans e)).2
    · have h := hasDerivAt_coords
        (((contDiff_pushOut.differentiable (by simp) b).hasDerivAt).const_mul s)
        ((contDiff_standardFinger.differentiable (by simp) b).hasDerivAt)
        ((contDiff_liftedHeight_one.differentiable (by simp) b).hasDerivAt)
      obtain ⟨-, h1, h2⟩ := coords_inj ((h.deriv.symm.trans e).trans coords_zero.symm)
      exact (deriv_lifted_ne_zero 1 b).elim (· h1) (· h2)
    · have h := hasDerivAt_planar 2 (hasDerivAt_const b (7 / 3 : ℝ)) (hasDerivAt_id b)
      exact one_ne_zero (planar_eq_zero (h.deriv.symm.trans e)).2
  injective s _ := injective_of_succ (fun j t u h => by
      fin_cases j <;> simp only [retractFirst, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val] at h
      · exact (planar_inj h).2
      · exact eq_of_lifted_eq (coords_inj h).2.1 (coords_inj h).2.2
      · exact (planar_inj h).2) fun j t u h => by
      fin_cases j <;> simp only [retractFirst, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.reduceAdd, Matrix.cons_val] at h
      · rw [planar_zero_eq] at h
        obtain ⟨h0, h1, h2⟩ := coords_inj h
        rw [pushOut_eq h2.symm, h1] at h0
        exact bump_standardFinger_ne h2.symm (by linarith)
      · rw [line, planar_two_eq] at h
        obtain ⟨-, h1, h2⟩ := coords_inj h
        exact standardFinger_ne_zero_of_lifted h2 h1
      · rw [line, planar_two_eq, planar_zero_eq] at h
        obtain ⟨-, -, h2⟩ := coords_inj h
        norm_num at h2

/-! ### Sliding along the two lines -/

/-- How far the sliding direction turns from the second axis to the first. -/
def turnRatio (z : ℝ) : ℝ := smoothTransition (8 * z - 4)

theorem contDiff_turnRatio : ContDiff ℝ ∞ turnRatio :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The distance to slide: it makes `x + y - z` equal to `7/3` less the parameter. -/
def slideTime (z : ℝ) : ℝ :=
  7 / 3 - z - (pushOut z + standardFinger z - liftedHeight 1 z)

theorem contDiff_slideTime : ContDiff ℝ ∞ slideTime :=
  (contDiff_const.sub contDiff_id).sub
    ((contDiff_pushOut.add contDiff_standardFinger).sub contDiff_liftedHeight_one)

/-- The second curve while it slides. -/
def slideCurve (s z : ℝ) : V :=
  coords (pushOut z + s * slideTime z * turnRatio (liftedHeight 1 z))
    (standardFinger z + s * slideTime z * (1 - turnRatio (liftedHeight 1 z))) (liftedHeight 1 z)

/-- The family that slides the second curve, the others being straight. -/
def slide (s : ℝ) : Fin 3 → ℝ → V := ![line 0, slideCurve s, line 2]

/-- The second finger at the end. -/
def finalCurve : ℝ → V := slideCurve 1

theorem slide_zero : slide 0 = retractFirst 1 := by
  funext j b
  fin_cases j <;> simp [slide, retractFirst, slideCurve, line]

theorem turnRatio_eq_zero {z : ℝ} (h : z ≤ 1 / 2) : turnRatio z = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem turnRatio_eq_one {z : ℝ} (h : 5 / 8 ≤ z) : turnRatio z = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem pushOut_eq_zero {z : ℝ} (h : 1 / 2 ≤ liftedHeight 1 z) : pushOut z = 0 := by
  rw [pushOut, bump_eq_zero (b := 3 * liftedHeight 1 z) (by
    rw [abs_of_nonneg (by linarith)]; linarith), mul_zero]

theorem contDiff_slideCurve : ContDiff ℝ ∞ fun x : ℝ × ℝ => slideCurve x.1 x.2 := by
  have ha : ContDiff ℝ ∞ fun x : ℝ × ℝ => turnRatio (liftedHeight 1 x.2) :=
    contDiff_turnRatio.comp (contDiff_liftedHeight_one.comp contDiff_snd)
  have ht : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.1 * slideTime x.2 :=
    contDiff_fst.mul (contDiff_slideTime.comp contDiff_snd)
  exact contDiff_coords ((contDiff_pushOut.comp contDiff_snd).add (ht.mul ha))
    ((contDiff_standardFinger.comp contDiff_snd).add (ht.mul (contDiff_const.sub ha)))
    (contDiff_liftedHeight_one.comp contDiff_snd)

theorem slideTime_far {z : ℝ} (h : 3 / 2 ≤ |z|) : slideTime z = 0 := by
  rw [slideTime, pushOut_far h, standardFinger_far h, liftedHeight_far 1 h]; ring

/-- Two points of the sliding curve never meet. -/
theorem slideCurve_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Injective (slideCurve s) := by
  suffices h : ∀ t u, t < u → slideCurve s t ≠ slideCurve s u by
    intro t u e
    rcases lt_trichotomy t u with h' | h' | h'
    exacts [absurd e (h _ _ h'), h', absurd e.symm (h _ _ h')]
  intro t u htu e
  obtain ⟨h0, h1, h2⟩ := coords_inj e
  rw [← h2] at h0 h1
  rcases lt_or_ge (1 / 2) (liftedHeight 1 t) with hz | hz
  · rw [pushOut_eq_zero hz.le, pushOut_eq_zero (h2 ▸ hz.le)] at h0
    have ha : turnRatio (liftedHeight 1 t) ≠ 0 :=
      (smoothTransition.pos_of_pos (by linarith)).ne'
    have hst : s * slideTime t = s * slideTime u := mul_right_cancel₀ ha (by linarith)
    rw [hst] at h1
    exact htu.ne (eq_of_lifted_eq (by linarith) h2)
  · rw [turnRatio_eq_zero hz] at h0 h1
    have hY : standardFinger u ≤ standardFinger t :=
      antitoneOn_standardFinger ((le_liftedHeight zero_le_one t).trans hz)
        ((le_liftedHeight zero_le_one u).trans (h2 ▸ hz)) htu.le
    rcases eq_or_lt_of_le hY with hY | hY
    · exact htu.ne (eq_of_lifted_eq hY.symm h2)
    simp only [slideTime] at h1
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · linarith
    nlinarith [mul_pos hs0 (sub_pos.2 htu), mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hY).le]

theorem deriv_slideCurve_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    deriv (slideCurve s) z ≠ 0 := by
  have hX := (contDiff_pushOut.differentiable (by simp) z).hasDerivAt
  have hY := (contDiff_standardFinger.differentiable (by simp) z).hasDerivAt
  have hZ := (contDiff_liftedHeight_one.differentiable (by simp) z).hasDerivAt
  have hτ := (contDiff_slideTime.differentiable (by simp) z).hasDerivAt.const_mul s
  have ha := ((contDiff_turnRatio.differentiable (by simp) _).hasDerivAt).comp z hZ
  have h := hasDerivAt_coords (hX.add (hτ.mul ha)) (hY.add (hτ.mul (ha.const_sub 1))) hZ
  intro e
  obtain ⟨h0, h1, h2⟩ := coords_inj ((h.deriv.symm.trans e).trans coords_zero.symm)
  simp only [Function.comp_apply, h2, mul_zero, add_zero, neg_zero] at h0 h1
  have hYne : deriv standardFinger z ≠ 0 :=
    (deriv_lifted_ne_zero 1 z).resolve_right (not_not.2 h2)
  rcases lt_or_ge (1 / 2) (liftedHeight 1 z) with hz | hz
  · have hev : pushOut =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      (contDiff_liftedHeight_one.continuous.continuousAt.eventually (lt_mem_nhds hz)).mono
        fun t ht => pushOut_eq_zero (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const, zero_add] at h0
    rcases mul_eq_zero.1 h0 with h0' | h0'
    · rw [h0', zero_mul, add_zero] at h1
      exact hYne h1
    · exact (smoothTransition.pos_of_pos (by linarith)).ne' h0'
  · rw [turnRatio_eq_zero hz] at h0 h1
    have hneg : deriv standardFinger z < 0 :=
      lt_of_le_of_ne (deriv_standardFinger_nonpos ((le_liftedHeight zero_le_one z).trans hz)) hYne
    have hd : HasDerivAt slideTime (0 - 1 - (deriv pushOut z + deriv standardFinger z -
        deriv (liftedHeight 1) z)) z :=
      (((hasDerivAt_const z (7 / 3 : ℝ)).sub (hasDerivAt_id z)).sub ((hX.add hY).sub hZ))
    rw [hd.deriv, h2] at h1
    have hX0 : deriv pushOut z = 0 := by linarith
    rw [hX0] at h1
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) hneg.le]

theorem isLineFamily_slide : IsLineFamily slide where
  contDiff j := by
    fin_cases j
    · exact (contDiff_line 0).comp contDiff_snd
    · exact contDiff_slideCurve
    · exact (contDiff_line 2).comp contDiff_snd
  eq_line := ⟨3 / 2, fun s _ j b hb => by
    fin_cases j
    · simp [slide]
    · simp [slide, slideCurve, line, pushOut_far hb, slideTime_far hb, standardFinger_far hb,
        liftedHeight_far 1 hb, planar_one_eq]
    · simp [slide]⟩
  deriv_ne_zero s hs j b := by
    fin_cases j <;> simp only [slide, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    · intro e
      have h := hasDerivAt_planar 0 (hasDerivAt_const b (7 / 3 : ℝ)) (hasDerivAt_id b)
      exact one_ne_zero (planar_eq_zero (h.deriv.symm.trans e)).2
    · exact deriv_slideCurve_ne_zero hs b
    · intro e
      have h := hasDerivAt_planar 2 (hasDerivAt_const b (7 / 3 : ℝ)) (hasDerivAt_id b)
      exact one_ne_zero (planar_eq_zero (h.deriv.symm.trans e)).2
  injective s hs := injective_of_succ (fun j t u h => by
      fin_cases j <;> simp only [slide, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
          at h
      · exact (planar_inj h).2
      · exact slideCurve_injective hs h
      · exact (planar_inj h).2) fun j t u h => by
      fin_cases j <;> simp only [slide, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
          Matrix.cons_val] at h
      · rw [line, planar_zero_eq] at h
        obtain ⟨h0, -, h2⟩ := coords_inj h
        rw [← h2, turnRatio_eq_zero (by norm_num), mul_zero, add_zero, pushOut_eq h2.symm] at h0
        exact bump_standardFinger_ne h2.symm h0.symm
      · rw [line, planar_two_eq] at h
        obtain ⟨-, h1, h2⟩ := coords_inj h
        rw [h2, turnRatio_eq_one (by norm_num), sub_self, mul_zero, add_zero] at h1
        exact standardFinger_ne_zero_of_lifted h2 h1
      · rw [line, line, planar_two_eq, planar_zero_eq] at h
        obtain ⟨-, -, h2⟩ := coords_inj h
        norm_num at h2

/-- On the final curve the height `x + y - z` is linear. -/
theorem finalCurve_height (z : ℝ) :
    finalCurve z 0 + finalCurve z 1 - finalCurve z 2 = 7 / 3 - z := by
  obtain ⟨a, b, c⟩ := coords_apply
    (pushOut z + 1 * slideTime z * turnRatio (liftedHeight 1 z))
    (standardFinger z + 1 * slideTime z * (1 - turnRatio (liftedHeight 1 z))) (liftedHeight 1 z)
  simp only [finalCurve, slideCurve]
  rw [a, b, c, slideTime]
  ring

end Canon.YGraphModel
