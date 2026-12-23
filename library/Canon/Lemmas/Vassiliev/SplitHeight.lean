/-
A height function that puts a singular closed curve with an isolated chord in split position.
-/
import Canon.Lemmas.Vassiliev.Height

/-!
# Split position

Let `κ` be a singular closed curve in `ℝ³`, `e` a regular direction of norm one and `j₀` an
isolated chord of its double points. This file constructs a height function `ζ` such that the
curve `κ + ζ • e`, which has the same projection along `e`, is again a singular curve with the
same double points, has no two points at the same height over a crossing of the projection, and
is in split position: one lobe at the double point `j₀` lies above the horizontal plane through
that point and the other lobe below it.

## Main results

* `Vassiliev.lobe`: a periodic function that is positive on one arc of the circle and negative on
  the complementary arc.
* `Vassiliev.exists_split_height`: the height function for split position.
-/

open scoped ContDiff

namespace Vassiliev

variable {k : ℕ}

/-! ### A periodic function that is positive on one arc and negative on the other -/

/-- The function `cos (t - (a + b) / 2) - cos ((b - a) / 2)` of `t`: for `a < b < a + 2π` it
vanishes at `a` and `b`, is positive on the arc `(a, b)` and negative on the arc `(b, a + 2π)`. -/
noncomputable def lobe (a b t : ℝ) : ℝ :=
  Real.cos (t - (a + b) / 2) - Real.cos ((b - a) / 2)

theorem contDiff_lobe (a b : ℝ) : ContDiff ℝ ∞ (lobe a b) := by
  unfold lobe
  exact (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const

theorem lobe_add_two_pi (a b t : ℝ) : lobe a b (t + 2 * Real.pi) = lobe a b t := by
  unfold lobe
  rw [show t + 2 * Real.pi - (a + b) / 2 = t - (a + b) / 2 + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

theorem lobe_left (a b : ℝ) : lobe a b a = 0 := by
  unfold lobe
  rw [show a - (a + b) / 2 = -((b - a) / 2) by ring, Real.cos_neg, sub_self]

theorem lobe_right (a b : ℝ) : lobe a b b = 0 := by
  unfold lobe
  rw [show b - (a + b) / 2 = (b - a) / 2 by ring, sub_self]

/-- The function `lobe a b` is positive on the arc `(a, b)`. -/
theorem lobe_pos {a b t : ℝ} (hb : b < a + 2 * Real.pi) (ht : t ∈ Set.Ioo a b) :
    0 < lobe a b t := by
  unfold lobe
  rw [sub_pos, ← Real.cos_abs (t - (a + b) / 2)]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
  rw [abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- The function `lobe a b` is negative on the arc `(b, a + 2π)`. -/
theorem lobe_neg {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Ioo b (a + 2 * Real.pi)) :
    lobe a b t < 0 := by
  unfold lobe
  rw [sub_neg]
  by_cases hx : t - (a + b) / 2 ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hx (by linarith [ht.1])
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [ht.2])

/-- The zeros of `lobe a b` are the points of the circle at `a` and at `b`. -/
theorem lobe_eq_zero_iff {a b : ℝ} (hab : a < b) (hb : b < a + 2 * Real.pi) (t : ℝ) :
    lobe a b t = 0 ↔ SamePt t a ∨ SamePt t b := by
  constructor
  · intro h
    have h1 : lobe a b (toIcoMod Real.two_pi_pos a t) = 0 := by
      rw [SamePt.apply_eq (lobe_add_two_pi a b) (samePt_toIcoMod a t)]
      exact h
    have h2 : a ≤ toIcoMod Real.two_pi_pos a t := left_le_toIcoMod _ _ _
    have h3 : toIcoMod Real.two_pi_pos a t < a + 2 * Real.pi := toIcoMod_lt_right _ _ _
    rcases h2.eq_or_lt with h4 | h4
    · left
      rw [h4]
      exact (samePt_toIcoMod a t).symm
    · rcases lt_trichotomy (toIcoMod Real.two_pi_pos a t) b with h5 | h5 | h5
      · exact absurd h1 (lobe_pos hb ⟨h4, h5⟩).ne'
      · right
        rw [← h5]
        exact (samePt_toIcoMod a t).symm
      · exact absurd h1 (lobe_neg hab ⟨h5, h3⟩).ne
  · rintro (h | h)
    · rw [SamePt.apply_eq (lobe_add_two_pi a b) h, lobe_left]
    · rw [SamePt.apply_eq (lobe_add_two_pi a b) h, lobe_right]

/-- The derivative of `lobe a b`. -/
theorem deriv_lobe (a b t : ℝ) : deriv (lobe a b) t = -Real.sin (t - (a + b) / 2) := by
  have h1 : HasDerivAt (fun t : ℝ => t - (a + b) / 2) 1 t := (hasDerivAt_id t).sub_const _
  have h2 := ((Real.hasDerivAt_cos (t - (a + b) / 2)).comp t h1).sub_const
    (Real.cos ((b - a) / 2))
  have h3 : HasDerivAt (lobe a b) (-Real.sin (t - (a + b) / 2) * 1) t := h2
  rw [h3.deriv, mul_one]

/-- The derivative of `lobe a b` at `a` is positive. -/
theorem deriv_lobe_left_pos {a b : ℝ} (hab : a < b) (hb : b < a + 2 * Real.pi) :
    0 < deriv (lobe a b) a := by
  rw [deriv_lobe, show a - (a + b) / 2 = -((b - a) / 2) by ring, Real.sin_neg, neg_neg]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- The derivative of `lobe a b` at the point of the circle at `b` is negative. -/
theorem deriv_lobe_right_neg {a b : ℝ} (hab : a < b) (hb : b < a + 2 * Real.pi) {x : ℝ}
    (hx : SamePt x b) : deriv (lobe a b) x < 0 := by
  obtain ⟨m, hm⟩ := hx
  rw [deriv_lobe, show x - (a + b) / 2 = (b - a) / 2 + m * (2 * Real.pi) by linarith,
    Real.sin_add_int_mul_two_pi, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-! ### The height function -/

/-- **Split position.** Let `e` be a regular direction of norm one for the singular closed curve
`κ` and `j₀` an isolated chord of its double points. Then there is an admissible height function
`ζ` (`Vassiliev.IsHeightFor`) such that the singular curve `κ + ζ • e` meets the plane through
the double point `j₀` orthogonal to `e` only at that double point, passing upwards at the
parameter `a j₀` and downwards at the parameter `b j₀`. -/
theorem exists_split_height {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hab : IsChordParams a b) (hκ : IsSingCurve κ a b) {e : EuclideanSpace ℝ (Fin 3)}
    (he1 : ‖e‖ = 1) (he : IsRegularDir κ a b e) {j₀ : Fin k} (hj : IsIsolatedChord a b j₀) :
    ∃ ζ : ℝ → ℝ, IsHeightFor κ a b e ζ ∧
      (∀ t, inner ℝ (κ t + ζ t • e - (κ (a j₀) + ζ (a j₀) • e)) e = 0 ↔
        SamePt t (a j₀) ∨ SamePt t (b j₀)) ∧
      0 < inner ℝ (deriv (fun t => κ t + ζ t • e) (a j₀)) e ∧
      inner ℝ (deriv (fun t => κ t + ζ t • e) (b j₀)) e < 0 := by
  classical
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he1, one_pow]
  -- the two arcs cut out by the chord `j₀`
  have hb'S : SamePt (toIcoMod Real.two_pi_pos (a j₀) (b j₀)) (b j₀) := samePt_toIcoMod _ _
  have hab' : a j₀ < toIcoMod Real.two_pi_pos (a j₀) (b j₀) := by
    refine lt_of_le_of_ne (left_le_toIcoMod _ _ _) fun h => hab.2.2 j₀ j₀ ?_
    rw [← h] at hb'S
    exact hb'S
  have hb'lt : toIcoMod Real.two_pi_pos (a j₀) (b j₀) < a j₀ + 2 * Real.pi :=
    toIcoMod_lt_right _ _ _
  set b' := toIcoMod Real.two_pi_pos (a j₀) (b j₀) with hb'
  set g : ℝ → ℝ := lobe (a j₀) b' with hg
  have hgper : ∀ t, g (t + 2 * Real.pi) = g t := lobe_add_two_pi (a j₀) b'
  have hglift : ∀ x, g (toIcoMod Real.two_pi_pos (a j₀) x) = g x := fun x =>
    SamePt.apply_eq hgper (samePt_toIcoMod (a j₀) x)
  have hg0 : ∀ x, g x = 0 ↔ SamePt x (a j₀) ∨ SamePt x (b j₀) := by
    intro x
    rw [hg, lobe_eq_zero_iff hab' hb'lt]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (h.trans hb'S)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (h.trans hb'S.symm)
  -- a point of the circle off the chord `j₀` lies in one of the two arcs
  have harc : ∀ x, ¬ SamePt x (a j₀) → ¬ SamePt x (b j₀) →
      toIcoMod Real.two_pi_pos (a j₀) x ∈ Set.Ioo (a j₀) b' ∨
        toIcoMod Real.two_pi_pos (a j₀) x ∈ Set.Ioo b' (a j₀ + 2 * Real.pi) := by
    intro x h1 h2
    have h3 : a j₀ ≤ toIcoMod Real.two_pi_pos (a j₀) x := left_le_toIcoMod _ _ _
    have h4 : toIcoMod Real.two_pi_pos (a j₀) x < a j₀ + 2 * Real.pi := toIcoMod_lt_right _ _ _
    have h5 : toIcoMod Real.two_pi_pos (a j₀) x ≠ a j₀ := fun h =>
      h1 (h ▸ (samePt_toIcoMod (a j₀) x).symm)
    have h6 : toIcoMod Real.two_pi_pos (a j₀) x ≠ b' := fun h =>
      h2 ((h ▸ (samePt_toIcoMod (a j₀) x).symm : SamePt x b').trans hb'S)
    rcases lt_or_gt_of_ne h6 with h7 | h7
    · exact Or.inl ⟨lt_of_le_of_ne h3 (Ne.symm h5), h7⟩
    · exact Or.inr ⟨h7, h4⟩
  -- the two ends of every other chord lie in the same arc
  have hsign : ∀ j, j ≠ j₀ → 0 < g (a j) / g (b j) := by
    intro j hjne
    have hiso := hj j hjne
    have ha1 : ¬ SamePt (a j) (a j₀) := fun h => hjne (hab.1 j j₀ h)
    have ha2 : ¬ SamePt (a j) (b j₀) := hab.2.2 j j₀
    have hb1 : ¬ SamePt (b j) (a j₀) := fun h => hab.2.2 j₀ j h.symm
    have hb2 : ¬ SamePt (b j) (b j₀) := fun h => hjne (hab.2.1 j j₀ h)
    rw [← hglift (a j), ← hglift (b j)]
    rcases harc (a j) ha1 ha2 with hA | hA
    · have hB : toIcoMod Real.two_pi_pos (a j₀) (b j) ∈ Set.Ioo (a j₀) b' := by
        rcases harc (b j) hb1 hb2 with hB | hB
        · exact hB
        · exact absurd (hiso.1 hA.2) (not_lt.2 hB.1.le)
      exact div_pos (lobe_pos hb'lt hA) (lobe_pos hb'lt hB)
    · have hB : toIcoMod Real.two_pi_pos (a j₀) (b j) ∈ Set.Ioo b' (a j₀ + 2 * Real.pi) := by
        rcases harc (b j) hb1 hb2 with hB | hB
        · exact absurd (hiso.2 hB.2) (not_lt.2 hA.1.le)
        · exact hB
      exact div_pos_of_neg_of_neg (lobe_neg hab' hA) (lobe_neg hab' hB)
  have hgb : ∀ j, j ≠ j₀ → g (b j) ≠ 0 := by
    intro j hjne h0
    rcases (hg0 _).1 h0 with h | h
    · exact hab.2.2 j₀ j h.symm
    · exact hjne (hab.2.1 j j₀ h)
  -- the parameters of the crossings of the projection, reduced to one period
  obtain ⟨C, hC1, hC2⟩ := exists_finset_crossings hκ he
  set Q : Finset ℝ := C.image (fun c => toIcoMod Real.two_pi_pos 0 c.1) ∪
    C.image (fun c => toIcoMod Real.two_pi_pos 0 c.2) with hQ
  have hQcross : ∀ q ∈ Q, ∃ t r : ℝ, r ≠ 0 ∧ κ q - κ t = r • e := by
    intro q hq
    rw [hQ, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hq
    rcases hq with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨r, hr, h⟩ := hC1 c hc
      refine ⟨c.2, r, hr, ?_⟩
      rw [SamePt.apply_eq hκ.periodic (samePt_toIcoMod 0 c.1)]
      exact h
    · obtain ⟨r, hr, h⟩ := hC1 c hc
      refine ⟨c.1, -r, neg_ne_zero.2 hr, ?_⟩
      rw [SamePt.apply_eq hκ.periodic (samePt_toIcoMod 0 c.2), neg_smul, ← h]
      abel
  have hQmem : ∀ s t r : ℝ, r ≠ 0 → κ s - κ t = r • e →
      toIcoMod Real.two_pi_pos 0 s ∈ Q ∧ toIcoMod Real.two_pi_pos 0 t ∈ Q := by
    intro s t r hr h
    obtain ⟨c, hc, h1, h2⟩ := hC2 s t r hr h
    rw [hQ]
    constructor
    · exact Finset.mem_union_left _ (Finset.mem_image.2
        ⟨c, hc, ((samePt_iff_toIcoMod_eq 0 s c.1).1 h1).symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨c, hc, ((samePt_iff_toIcoMod_eq 0 t c.2).1 h2).symm⟩)
  have hQIco : ∀ q ∈ Q, q ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    intro q hq
    rw [hQ, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hq
    rcases hq with ⟨c, -, rfl⟩ | ⟨c, -, rfl⟩
    · exact toIcoMod_mem_Ico' Real.two_pi_pos _
    · exact toIcoMod_mem_Ico' Real.two_pi_pos _
  -- the parameters of crossings are not chord parameters
  have hQa : ∀ q ∈ Q, ∀ j, ¬ SamePt (a j) q ∧ ¬ SamePt (b j) q := by
    intro q hq j
    obtain ⟨t, r, hr, h⟩ := hQcross q hq
    have key : ∀ x, SamePt x q → κ x = κ (a j) → False := by
      intro x hx hxa
      apply he.2.2.2.1 t j (-r) (neg_ne_zero.2 hr)
      rw [← hxa, SamePt.apply_eq hκ.periodic hx, neg_smul, ← h]
      abel
    exact ⟨fun h' => key (a j) h' rfl, fun h' => key (b j) h' (hκ.apply_eq j).symm⟩
  have hgQ : ∀ q ∈ Q, g q ≠ 0 := by
    intro q hq h0
    rcases (hg0 _).1 h0 with h | h
    · exact (hQa q hq j₀).1 h.symm
    · exact (hQa q hq j₀).2 h.symm
  -- bump functions at the chord parameters and the parameters of crossings
  set z : (Fin k ⊕ Fin k) ⊕ ↥Q → ℝ := Sum.elim (Sum.elim a b) (fun q => (q : ℝ)) with hz
  have hzinj : ∀ x y, SamePt (z x) (z y) → x = y := by
    rintro ((x | x) | x) ((y | y) | y) h
    · rw [hab.1 x y h]
    · exact absurd h (hab.2.2 x y)
    · exact absurd h (hQa y.1 y.2 x).1
    · exact absurd h.symm (hab.2.2 y x)
    · rw [hab.2.1 x y h]
    · exact absurd h (hQa y.1 y.2 x).2
    · exact absurd h.symm (hQa x.1 x.2 y).1
    · exact absurd h.symm (hQa x.1 x.2 y).2
    · have hx := hQIco x.1 x.2
      have hy := hQIco y.1 y.2
      have h' : SamePt (x : ℝ) (y : ℝ) := h
      have hxy : (x : ℝ) = y := h'.eq_of_abs_sub_lt (by
        rw [abs_lt]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
      rw [Subtype.ext hxy]
  obtain ⟨β, hβ, hβper, hβ1, hβ0⟩ := exists_bumps z hzinj
  -- a positive function with prescribed values at these parameters
  set lam : (Fin k ⊕ Fin k) ⊕ ↥Q → ℝ :=
    Sum.elim (Sum.elim (fun _ => 0)
      (fun j => if j = j₀ then 0 else Real.log (g (a j) / g (b j))))
      (fun q => Real.log ((((Q.equivFin q : ℕ) : ℝ) + 1) / |g q|)) with hlam
  set m : ℝ → ℝ := fun t => Real.exp (∑ x, lam x * β x t) with hm
  have hmz : ∀ x, m (z x) = Real.exp (lam x) := by
    intro x
    simp only [hm]
    congr 1
    rw [Finset.sum_eq_single x]
    · rw [hβ1 x, mul_one]
    · intro y _ hyx
      rw [hβ0 y x hyx, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ x) h
  have hmpos : ∀ t, 0 < m t := fun t => Real.exp_pos _
  have hmsm : ContDiff ℝ ∞ m :=
    Real.contDiff_exp.comp (ContDiff.sum fun x _ => contDiff_const.mul (hβ x))
  have hmper : ∀ t, m (t + 2 * Real.pi) = m t := by
    intro t
    simp only [hm, hβper]
  have hma : ∀ j, m (a j) = 1 := by
    intro j
    have h := hmz (Sum.inl (Sum.inl j))
    simpa [hz, hlam] using h
  have hmb : ∀ j, m (b j) = Real.exp (if j = j₀ then 0 else Real.log (g (a j) / g (b j))) := by
    intro j
    have h := hmz (Sum.inl (Sum.inr j))
    simpa [hz, hlam] using h
  have hmQ : ∀ q : ↥Q, m q = (((Q.equivFin q : ℕ) : ℝ) + 1) / |g q| := by
    intro q
    have h := hmz (Sum.inr q)
    have hpos : (0 : ℝ) < (((Q.equivFin q : ℕ) : ℝ) + 1) / |g q| :=
      div_pos (by positivity) (abs_pos.2 (hgQ q q.2))
    simp only [hz, hlam, Sum.elim_inr] at h
    rw [h, Real.exp_log hpos]
  -- the new height over the double point `j₀`
  set H : ℝ → ℝ := fun t => m t * g t with hH
  have hHsm : ContDiff ℝ ∞ H := hmsm.mul (contDiff_lobe _ _)
  have hHper : ∀ t, H (t + 2 * Real.pi) = H t := by
    intro t
    simp only [hH, hmper, hgper]
  have hHab : ∀ j, H (a j) = H (b j) := by
    intro j
    simp only [hH]
    rw [hma, hmb, one_mul]
    by_cases hjj : j = j₀
    · subst hjj
      rw [(hg0 _).2 (Or.inl (SamePt.refl _)), (hg0 _).2 (Or.inr (SamePt.refl _)), mul_zero]
    · rw [if_neg hjj, Real.exp_log (hsign j hjj), div_mul_cancel₀ _ (hgb j hjj)]
  have hHQ : ∀ q : ↥Q, |H q| = ((Q.equivFin q : ℕ) : ℝ) + 1 := by
    intro q
    simp only [hH]
    rw [hmQ, abs_mul, abs_div, abs_abs, abs_of_pos (by positivity : (0 : ℝ) <
      ((Q.equivFin q : ℕ) : ℝ) + 1), div_mul_cancel₀ _ (abs_pos.2 (hgQ q q.2)).ne']
  have hHcross : ∀ s t r : ℝ, r ≠ 0 → κ s - κ t = r • e → H s ≠ H t := by
    intro s t r hr h hHst
    obtain ⟨hs, ht⟩ := hQmem s t r hr h
    have h1 : H (toIcoMod Real.two_pi_pos 0 s) = H (toIcoMod Real.two_pi_pos 0 t) := by
      rw [SamePt.apply_eq hHper (samePt_toIcoMod 0 s), SamePt.apply_eq hHper (samePt_toIcoMod 0 t)]
      exact hHst
    have h2 := hHQ ⟨_, hs⟩
    have h3 := hHQ ⟨_, ht⟩
    simp only at h2 h3
    rw [h1, h3] at h2
    have h4 : Q.equivFin ⟨_, hs⟩ = Q.equivFin ⟨_, ht⟩ := by
      apply Fin.ext
      have : (((Q.equivFin ⟨_, ht⟩ : ℕ) : ℝ)) = ((Q.equivFin ⟨_, hs⟩ : ℕ) : ℝ) := by linarith
      exact_mod_cast this.symm
    have h5 := congrArg Subtype.val (Q.equivFin.injective h4)
    simp only at h5
    have h6 : SamePt s t := (samePt_iff_toIcoMod_eq 0 s t).2 h5
    have h7 : κ s = κ t := SamePt.apply_eq hκ.periodic h6
    rw [h7, sub_self] at h
    have he0 : e ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at he1
      exact zero_ne_one he1
    exact hr ((smul_eq_zero.1 h.symm).resolve_right he0)
  -- the height function
  set hgt : ℝ → ℝ := fun t => inner ℝ (κ t - κ (a j₀)) e with hhgt
  have hhsm : ContDiff ℝ ∞ hgt := (hκ.1.sub contDiff_const).inner ℝ contDiff_const
  have hhper : ∀ t, hgt (t + 2 * Real.pi) = hgt t := by
    intro t
    simp only [hhgt, hκ.periodic]
  have hζsm : ContDiff ℝ ∞ fun t => H t - hgt t := hHsm.sub hhsm
  have hζper : ∀ t, H (t + 2 * Real.pi) - hgt (t + 2 * Real.pi) = H t - hgt t := by
    intro t
    rw [hHper, hhper]
  have hζab : ∀ j, H (a j) - hgt (a j) = H (b j) - hgt (b j) := by
    intro j
    simp only [hhgt]
    rw [hHab j, hκ.apply_eq j]
  have hgen : ∀ s t r : ℝ, r ≠ 0 → κ s - κ t = r • e →
      r + (H s - hgt s) - (H t - hgt t) ≠ 0 := by
    intro s t r hr h
    have h1 : hgt s - hgt t = r := by
      simp only [hhgt]
      rw [← inner_sub_left, sub_sub_sub_cancel_right, h, real_inner_smul_left, hee, mul_one]
    have h2 : r + (H s - hgt s) - (H t - hgt t) = H s - H t := by linarith
    rw [h2]
    exact sub_ne_zero.2 (hHcross s t r hr h)
  -- the derivative of the height of the new curve
  have hderiv : ∀ t, inner ℝ (deriv (fun t => κ t + (H t - hgt t) • e) t) e = deriv H t := by
    intro t
    rw [deriv_add_height hκ.1 hζsm e, inner_add_left, real_inner_smul_left, hee, mul_one]
    have h1 : HasDerivAt κ (deriv κ t) t :=
      (hκ.1.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt hgt (inner ℝ (deriv κ t) e) t := by
      have h3 := (h1.sub_const (κ (a j₀))).inner ℝ (hasDerivAt_const t e)
      simpa using h3
    have h4 : HasDerivAt H (deriv H t) t :=
      (hHsm.differentiable (by simp)).differentiableAt.hasDerivAt
    have h5 : HasDerivAt (fun t => H t - hgt t) (deriv H t - inner ℝ (deriv κ t) e) t :=
      h4.sub h2
    rw [h5.deriv]
    ring
  have hderivH : ∀ t, g t = 0 → deriv H t = m t * deriv g t := by
    intro t ht
    have h1 : HasDerivAt m (deriv m t) t :=
      (hmsm.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt g (deriv g t) t :=
      ((contDiff_lobe _ _).differentiable (by simp)).differentiableAt.hasDerivAt
    have h3 : HasDerivAt H (deriv m t * g t + m t * deriv g t) t := h1.mul h2
    rw [h3.deriv, ht, mul_zero, zero_add]
  refine ⟨fun t => H t - hgt t, ⟨hζsm, hζper, hζab, hgen⟩, fun t => ?_, ?_, ?_⟩
  · have h1 : inner ℝ (κ t + (H t - hgt t) • e - (κ (a j₀) + (H (a j₀) - hgt (a j₀)) • e)) e
        = H t := by
      have h2 : κ t + (H t - hgt t) • e - (κ (a j₀) + (H (a j₀) - hgt (a j₀)) • e)
          = (κ t - κ (a j₀)) + ((H t - hgt t) - (H (a j₀) - hgt (a j₀))) • e := by
        module
      have h3 : H (a j₀) = 0 := by
        simp only [hH]
        rw [(hg0 _).2 (Or.inl (SamePt.refl _)), mul_zero]
      have h4 : hgt (a j₀) = 0 := by
        simp only [hhgt]
        rw [sub_self, inner_zero_left]
      rw [h2, inner_add_left, real_inner_smul_left, hee, mul_one, h3, h4]
      simp only [hhgt]
      ring
    rw [h1]
    simp only [hH]
    rw [mul_eq_zero, hg0]
    constructor
    · rintro (h | h)
      · exact absurd h (hmpos t).ne'
      · exact h
    · exact Or.inr
  · rw [hderiv, hderivH _ ((hg0 _).2 (Or.inl (SamePt.refl _)))]
    exact mul_pos (hmpos _) (deriv_lobe_left_pos hab' hb'lt)
  · rw [hderiv, hderivH _ ((hg0 _).2 (Or.inr (SamePt.refl _)))]
    exact mul_neg_of_pos_of_neg (hmpos _) (deriv_lobe_right_neg hab' hb'lt hb'S.symm)

end Vassiliev
