/-
Every tangle is fixed-end isotopic to a tangle whose arcs are transversal to the top and bottom
faces of the box at their end points.
-/
import Canon.Lemmas.Tangle.TransversalEnds
import Canon.Lemmas.Tangle.Isotopy

/-!
# Making the ends of a tangle transversal to the faces

An arc of a tangle may be tangent to the face of the box on which it ends.  This file shows that
every tangle is fixed-end isotopic to a tangle in the same box, with the same end points, whose
arcs meet the top and bottom faces transversally
(`TangleB.exists_fixedEndIsotopic_transversal`).

The isotopy moves the tangle by the vertical shears
`(x, y, z) ↦ (x, y, z + ρ s * l * g (x, y, z))`, where `ρ` runs from `0` to `1`, the number
`l > 0` is small, and the function `g` (`TangleB.exists_pushField_const`) is, near each end point,
the linear function whose gradient is the horizontal velocity of the arc at this end point, with
the sign that pushes the arc into the box.  The family version of this construction, for a family
of tangles that starts and ends with vertical ends, is `TangleB.exists_transversal_family`.

## Main results

* `TangleB.exists_pushField_const`: the push field of a single tangle.
* `TangleB.exists_fixedEndIsotopic_transversal`: the tangle with transversal ends.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The push field of a tangle: a smooth Lipschitz function `g` on space that vanishes at the end
points of the arcs and whose derivative along each arc at its initial point is the square of the
horizontal speed there, with the sign `+` on the bottom face and `-` on the top face; at the
final point the signs are exchanged.

Near each end point `e` the function is `± (v₁ (x - x(e)) + v₂ y)`, where `(v₁, v₂)` is the
horizontal velocity of the arc at `e`; bump functions with disjoint supports around the end
points cut these pieces off. -/
theorem exists_pushField_const (T : TangleB a c) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p q, |g p - g q| ≤ C * dist p q) ∧
      (∀ i, g (T.arc i 0) = 0 ∧ g (T.arc i 1) = 0) ∧
      (∀ i, deriv (fun t => g (T.arc i t)) 0 =
        (if (T.arc i 0).2.2 = 0 then 1 else -1) *
          ((deriv (T.arc i) 0).1 ^ 2 + (deriv (T.arc i) 0).2.1 ^ 2)) ∧
      ∀ i, deriv (fun t => g (T.arc i t)) 1 =
        -(if (T.arc i 1).2.2 = 0 then 1 else -1) *
          ((deriv (T.arc i) 1).1 ^ 2 + (deriv (T.arc i) 1).2.1 ^ 2) := by
  -- the end points are indexed by the arc and by the end: `inl i` is the initial point of the
  -- arc `i` and `inr i` its final point
  let idx : Fin a ⊕ Fin a → Fin a := Sum.elim id id
  let τ : Fin a ⊕ Fin a → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  let E : Fin a ⊕ Fin a → ℝ × ℝ × ℝ := fun e => T.arc (idx e) (τ e)
  let V : Fin a ⊕ Fin a → ℝ × ℝ × ℝ := fun e => deriv (T.arc (idx e)) (τ e)
  let sgn : Fin a ⊕ Fin a → ℝ :=
    Sum.elim (fun i => if (T.arc i 0).2.2 = 0 then 1 else -1)
      (fun i => -(if (T.arc i 1).2.2 = 0 then 1 else -1))
  have hτ : ∀ e, τ e ∈ Icc (0 : ℝ) 1 := by
    rintro (i | i)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hEinj : Function.Injective E := by
    intro e e' h
    obtain ⟨h1, h2⟩ := T.arc_injective _ _ _ (hτ e) _ (hτ e') h
    rcases e with i | i <;> rcases e' with i' | i'
    · exact congrArg Sum.inl h1
    · exact absurd h2 zero_ne_one
    · exact absurd h2 one_ne_zero
    · exact congrArg Sum.inr h1
  have hEy : ∀ e, (E e).2.1 = 0 := by
    rintro (i | i)
    · exact (T.arc_zero_mem i).2.2.1
    · exact (T.arc_one_mem i).2.2.1
  have hsgn : ∀ e, |sgn e| = 1 := by
    rintro (i | i)
    · change |if (T.arc i 0).2.2 = 0 then (1 : ℝ) else -1| = 1
      split_ifs
      · exact abs_one
      · rw [abs_neg, abs_one]
    · change |-(if (T.arc i 1).2.2 = 0 then (1 : ℝ) else -1)| = 1
      rw [abs_neg]
      split_ifs
      · exact abs_one
      · rw [abs_neg, abs_one]
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_forall_le_dist_of_injective hEinj
  -- bump functions with disjoint supports around the end points
  let φ : ∀ e, ContDiffBump (E e) := fun e => ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let ψx : Fin a ⊕ Fin a → ℝ × ℝ × ℝ → ℝ := fun e p => φ e p * (p.1 - (E e).1)
  let ψy : Fin a ⊕ Fin a → ℝ × ℝ × ℝ → ℝ := fun e p => φ e p * p.2.1
  let g : ℝ × ℝ × ℝ → ℝ := fun p =>
    ∑ e, sgn e * ((V e).1 * ψx e p + (V e).2.1 * ψy e p)
  have hψx : ∀ e, ContDiff ℝ ∞ (ψx e) := fun e =>
    (φ e).contDiff.mul (contDiff_fst.sub contDiff_const)
  have hψy : ∀ e, ContDiff ℝ ∞ (ψy e) := fun e =>
    (φ e).contDiff.mul (contDiff_fst.comp contDiff_snd)
  -- near an end point only its own piece is left
  have hlocal : ∀ e p, dist p (E e) < δ / 4 →
      g p = sgn e * ((V e).1 * (p.1 - (E e).1) + (V e).2.1 * p.2.1) := by
    intro e p hp
    have hone : φ e p = 1 := (φ e).one_of_mem_closedBall (Metric.mem_closedBall.2 hp.le)
    have hzero : ∀ e', e' ≠ e → φ e' p = 0 := by
      intro e' hne
      refine (φ e').zero_of_le_dist ?_
      have h2 := hsep e e' hne.symm
      have h3 := dist_triangle_left (E e) (E e') p
      change δ / 2 ≤ dist p (E e')
      linarith
    change ∑ e', sgn e' * ((V e').1 * ψx e' p + (V e').2.1 * ψy e' p) = _
    rw [Finset.sum_eq_single e]
    · change sgn e * ((V e).1 * (φ e p * (p.1 - (E e).1)) + (V e).2.1 * (φ e p * p.2.1)) = _
      rw [hone, one_mul, one_mul]
    · intro e' _ hne
      change sgn e' * ((V e').1 * (φ e' p * (p.1 - (E e').1)) +
        (V e').2.1 * (φ e' p * p.2.1)) = 0
      rw [hzero e' hne]
      ring
    · exact fun h => absurd (Finset.mem_univ e) h
  have hgE : ∀ e, g (E e) = 0 := by
    intro e
    rw [hlocal e (E e) (by rw [dist_self]; positivity), sub_self, hEy e]
    ring
  -- the derivative along the arc at an end point
  have hderiv : ∀ e, deriv (fun t => g (T.arc (idx e) t)) (τ e) =
      sgn e * ((V e).1 ^ 2 + (V e).2.1 ^ 2) := by
    intro e
    have hγ : HasDerivAt (T.arc (idx e)) (V e) (τ e) :=
      ((T.arc_contDiff (idx e)).differentiable (by simp)).differentiableAt.hasDerivAt
    obtain ⟨hx, hy, -⟩ := hasDerivAt_coords hγ
    have hnear : ∀ᶠ t in 𝓝 (τ e), dist (T.arc (idx e) t) (E e) < δ / 4 :=
      hγ.continuousAt.eventually_mem
        (Metric.ball_mem_nhds (T.arc (idx e) (τ e)) (by positivity : 0 < δ / 4))
    have heq : (fun t => g (T.arc (idx e) t)) =ᶠ[𝓝 (τ e)] fun t =>
        sgn e * ((V e).1 * ((T.arc (idx e) t).1 - (E e).1) +
          (V e).2.1 * (T.arc (idx e) t).2.1) :=
      hnear.mono fun t ht => hlocal e _ ht
    have hd : HasDerivAt (fun t => sgn e * ((V e).1 * ((T.arc (idx e) t).1 - (E e).1) +
        (V e).2.1 * (T.arc (idx e) t).2.1))
        (sgn e * ((V e).1 * (V e).1 + (V e).2.1 * (V e).2.1)) (τ e) :=
      (((hx.sub_const _).const_mul _).add (hy.const_mul _)).const_mul _
    rw [heq.deriv_eq, hd.deriv]
    ring
  refine ⟨g, ?_, ?_, fun i => ⟨hgE (Sum.inl i), hgE (Sum.inr i)⟩,
    fun i => hderiv (Sum.inl i), fun i => hderiv (Sum.inr i)⟩
  · -- smoothness
    exact ContDiff.sum fun e _ => contDiff_const.mul
      ((contDiff_const.mul (hψx e)).add (contDiff_const.mul (hψy e)))
  · -- the Lipschitz bound
    have hLx : ∀ e, ∃ K : NNReal, LipschitzWith K (ψx e) := fun e =>
      ContDiff.lipschitzWith_of_hasCompactSupport (φ e).hasCompactSupport.mul_right (hψx e)
        (by simp)
    have hLy : ∀ e, ∃ K : NNReal, LipschitzWith K (ψy e) := fun e =>
      ContDiff.lipschitzWith_of_hasCompactSupport (φ e).hasCompactSupport.mul_right (hψy e)
        (by simp)
    choose Kx hKx using hLx
    choose Ky hKy using hLy
    refine ⟨∑ e, (‖V e‖ * Kx e + ‖V e‖ * Ky e),
      Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (norm_nonneg _) (Kx e).2)
        (mul_nonneg (norm_nonneg _) (Ky e).2), fun p q => ?_⟩
    have hterm : ∀ e, |sgn e * ((V e).1 * ψx e p + (V e).2.1 * ψy e p) -
        sgn e * ((V e).1 * ψx e q + (V e).2.1 * ψy e q)| ≤
        (‖V e‖ * Kx e + ‖V e‖ * Ky e) * dist p q := by
      intro e
      have hx : |ψx e p - ψx e q| ≤ Kx e * dist p q := by
        rw [← Real.dist_eq]
        exact (hKx e).dist_le_mul p q
      have hy : |ψy e p - ψy e q| ≤ Ky e * dist p q := by
        rw [← Real.dist_eq]
        exact (hKy e).dist_le_mul p q
      have hvx : |(V e).1| ≤ ‖V e‖ := norm_fst_le (V e)
      have hvy : |(V e).2.1| ≤ ‖V e‖ := (norm_fst_le (V e).2).trans (norm_snd_le (V e))
      have e1 : sgn e * ((V e).1 * ψx e p + (V e).2.1 * ψy e p) -
          sgn e * ((V e).1 * ψx e q + (V e).2.1 * ψy e q) =
          sgn e * ((V e).1 * (ψx e p - ψx e q) + (V e).2.1 * (ψy e p - ψy e q)) := by
        ring
      rw [e1, abs_mul, hsgn e, one_mul]
      calc |(V e).1 * (ψx e p - ψx e q) + (V e).2.1 * (ψy e p - ψy e q)|
          ≤ |(V e).1 * (ψx e p - ψx e q)| + |(V e).2.1 * (ψy e p - ψy e q)| :=
            abs_add_le _ _
        _ = |(V e).1| * |ψx e p - ψx e q| + |(V e).2.1| * |ψy e p - ψy e q| := by
            rw [abs_mul, abs_mul]
        _ ≤ ‖V e‖ * (Kx e * dist p q) + ‖V e‖ * (Ky e * dist p q) :=
            add_le_add (mul_le_mul hvx hx (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hvy hy (abs_nonneg _) (norm_nonneg _))
        _ = (‖V e‖ * Kx e + ‖V e‖ * Ky e) * dist p q := by ring
    calc |g p - g q|
        = |∑ e, (sgn e * ((V e).1 * ψx e p + (V e).2.1 * ψy e p) -
            sgn e * ((V e).1 * ψx e q + (V e).2.1 * ψy e q))| := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ e, |sgn e * ((V e).1 * ψx e p + (V e).2.1 * ψy e p) -
            sgn e * ((V e).1 * ψx e q + (V e).2.1 * ψy e q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e, (‖V e‖ * Kx e + ‖V e‖ * Ky e) * dist p q :=
          Finset.sum_le_sum fun e _ => hterm e
      _ = (∑ e, (‖V e‖ * Kx e + ‖V e‖ * Ky e)) * dist p q := by rw [Finset.sum_mul]

/-- **Every tangle is fixed-end isotopic to a tangle with transversal ends.**  The new tangle
lies in the same box, has the same end points, and none of its arcs is tangent, at an end point,
to the face of the box on which it ends: the vertical components of the velocities of the arcs at
the parameters `0` and `1` do not vanish. -/
theorem exists_fixedEndIsotopic_transversal (T : TangleB a c) :
    ∃ S : TangleB a c, T.FixedEndIsotopic S ∧ S.width = T.width ∧ S.height = T.height ∧
      (∀ i, S.arc i 0 = T.arc i 0 ∧ S.arc i 1 = T.arc i 1) ∧
      ∀ i, (deriv (S.arc i) 0).2.2 ≠ 0 ∧ (deriv (S.arc i) 1).2.2 ≠ 0 := by
  obtain ⟨g, hg, ⟨C, hC0, hC⟩, hgE, hd0, hd1⟩ := exists_pushField_const T
  -- smoothness of the heights and of the push along the components
  have hzA : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (T.arc i t).2.2 := fun i =>
    (contDiff_snd.comp contDiff_snd).comp (T.arc_contDiff i)
  have hβA : ∀ i, ContDiff ℝ ∞ fun t : ℝ => g (T.arc i t) := fun i =>
    hg.comp (T.arc_contDiff i)
  have hzC : ∀ j, ContDiff ℝ ∞ fun t : ℝ => (T.circle j t).2.2 := fun j =>
    (contDiff_snd.comp contDiff_snd).comp (T.circle_contDiff j)
  have hβC : ∀ j, ContDiff ℝ ∞ fun t : ℝ => g (T.circle j t) := fun j =>
    hg.comp (T.circle_contDiff j)
  have hrev : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.2 := contDiff_const.sub contDiff_snd
  -- velocities
  have hvel : ∀ i t, HasDerivAt (T.arc i) (deriv (T.arc i) t) t := fun i t =>
    (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt
  have hzd : ∀ i t, deriv (fun τ => (T.arc i τ).2.2) t = (deriv (T.arc i) t).2.2 :=
    fun i t => (hasDerivAt_coords (hvel i t)).2.2.deriv
  have r1 : ∀ i, deriv (fun t => (T.arc i (1 - t)).2.2) 0 = -(deriv (T.arc i) 1).2.2 := by
    intro i
    have := deriv_comp_const_sub (f := fun τ => (T.arc i τ).2.2) (a := 1) (x := 0)
    rw [this, sub_zero, hzd]
  have r2 : ∀ i, deriv (fun t => g (T.arc i (1 - t))) 0 =
      -deriv (fun t => g (T.arc i t)) 1 := by
    intro i
    have := deriv_comp_const_sub (f := fun τ => g (T.arc i τ)) (a := 1) (x := 0)
    rw [this, sub_zero]
  -- the initial halves of the arcs
  have hstart : ∀ i, ∀ᶠ l in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < (T.arc i t).2.2 + l * g (T.arc i t) ∧
        (T.arc i t).2.2 + l * g (T.arc i t) < T.height) ∧
      deriv (fun t => (T.arc i t).2.2) 0 + l * deriv (fun t => g (T.arc i t)) 0 ≠ 0 := by
    intro i
    obtain ⟨l₀, hl₀, H⟩ := exists_pos_forall_mem_Ioo_add_mul
      (z := fun _ t => (T.arc i t).2.2) (β := fun _ t => g (T.arc i t))
      (h := T.height) ((hzA i).comp contDiff_snd) ((hβA i).comp contDiff_snd)
      (fun s hs t ht => by
        have hb := T.arc_mem_openBox i t ⟨ht.1, by linarith [ht.2]⟩
        exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩)
      T.height_pos (fun s hs => (hgE i).1) (by
        have hne := T.arc_deriv_ne_zero i 0 ⟨le_rfl, zero_le_one⟩
        rcases (T.arc_zero_mem i).2.2.2 with hb | ht
        · refine Or.inl fun s hs => ⟨hb, ?_, fun hz0 => ?_⟩
          · rw [hd0 i, if_pos hb, one_mul]
            positivity
          · beta_reduce at hz0 ⊢
            rw [hzd] at hz0
            rw [hd0 i, if_pos hb, one_mul]
            exact sq_add_sq_pos_of_ne_zero hne hz0
        · have hif : (T.arc i 0).2.2 ≠ 0 := by
            rw [ht]
            exact T.height_pos.ne'
          refine Or.inr fun s hs => ⟨ht, ?_, fun hz0 => ?_⟩
          · rw [hd0 i, if_neg hif]
            nlinarith [sq_nonneg (deriv (T.arc i) 0).1, sq_nonneg (deriv (T.arc i) 0).2.1]
          · beta_reduce at hz0 ⊢
            rw [hzd] at hz0
            rw [hd0 i, if_neg hif]
            have := sq_add_sq_pos_of_ne_zero hne hz0
            linarith)
    filter_upwards [Ioc_mem_nhdsGT hl₀] with l hl using H l hl 0 ⟨le_rfl, zero_le_one⟩
  -- the final halves of the arcs
  have hfinal : ∀ i, ∀ᶠ l in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Ioc (0 : ℝ) (1 / 2),
        0 < (T.arc i (1 - t)).2.2 + l * g (T.arc i (1 - t)) ∧
          (T.arc i (1 - t)).2.2 + l * g (T.arc i (1 - t)) < T.height) ∧
      deriv (fun t => (T.arc i (1 - t)).2.2) 0 +
        l * deriv (fun t => g (T.arc i (1 - t))) 0 ≠ 0 := by
    intro i
    obtain ⟨l₀, hl₀, H⟩ := exists_pos_forall_mem_Ioo_add_mul
      (z := fun _ t => (T.arc i (1 - t)).2.2) (β := fun _ t => g (T.arc i (1 - t)))
      (h := T.height) ((hzA i).comp hrev) ((hβA i).comp hrev) (fun s hs t ht => by
        have hb := T.arc_mem_openBox i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩)
      T.height_pos (fun s hs => by rw [sub_zero]; exact (hgE i).2) (by
        have hne := T.arc_deriv_ne_zero i 1 ⟨zero_le_one, le_rfl⟩
        rcases (T.arc_one_mem i).2.2.2 with hb | ht
        · refine Or.inl fun s hs => ⟨by rw [sub_zero]; exact hb, ?_, fun hz0 => ?_⟩
          · rw [r2, hd1 i, if_pos hb]
            nlinarith [sq_nonneg (deriv (T.arc i) 1).1, sq_nonneg (deriv (T.arc i) 1).2.1]
          · beta_reduce at hz0 ⊢
            rw [r1, neg_eq_zero] at hz0
            rw [r2, hd1 i, if_pos hb]
            have := sq_add_sq_pos_of_ne_zero hne hz0
            linarith
        · have hif : (T.arc i 1).2.2 ≠ 0 := by
            rw [ht]
            exact T.height_pos.ne'
          refine Or.inr fun s hs => ⟨by rw [sub_zero]; exact ht, ?_, fun hz0 => ?_⟩
          · rw [r2, hd1 i, if_neg hif]
            nlinarith [sq_nonneg (deriv (T.arc i) 1).1, sq_nonneg (deriv (T.arc i) 1).2.1]
          · beta_reduce at hz0 ⊢
            rw [r1, neg_eq_zero] at hz0
            rw [r2, hd1 i, if_neg hif]
            have := sq_add_sq_pos_of_ne_zero hne hz0
            linarith)
    filter_upwards [Ioc_mem_nhdsGT hl₀] with l hl using H l hl 0 ⟨le_rfl, zero_le_one⟩
  -- the closed curves
  have hcirc : ∀ j, ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (T.circle j t).2.2 + l * g (T.circle j t) ∧
        (T.circle j t).2.2 + l * g (T.circle j t) < T.height := by
    intro j
    have hpos : ∀ t : ℝ, 0 < (T.circle j t).2.2 := fun t =>
      (T.circle_mem_openBox j t).2.2.2.2.1
    have hlt : ∀ t : ℝ, 0 < T.height - (T.circle j t).2.2 := fun t => by
      have := (T.circle_mem_openBox j t).2.2.2.2.2
      linarith
    obtain ⟨l₁, hl₁, H₁⟩ := exists_pos_forall_add_mul_pos_of_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (Z := fun t : ℝ => (T.circle j t).2.2) (B := fun t : ℝ => g (T.circle j t))
      (hzC j).continuous (hβC j).continuous (fun t _ => (hpos t).le)
      (fun t _ h0 => absurd h0 (hpos t).ne')
    obtain ⟨l₂, hl₂, H₂⟩ := exists_pos_forall_add_mul_pos_of_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (Z := fun t : ℝ => T.height - (T.circle j t).2.2) (B := fun t : ℝ => -g (T.circle j t))
      (continuous_const.sub (hzC j).continuous) (hβC j).continuous.neg
      (fun t _ => (hlt t).le) (fun t _ h0 => absurd h0 (hlt t).ne')
    filter_upwards [Ioc_mem_nhdsGT (lt_min hl₁ hl₂)] with l hl t ht
    have a1 := H₁ l ⟨hl.1, hl.2.trans (min_le_left _ _)⟩ t ht
    have a2 := H₂ l ⟨hl.1, hl.2.trans (min_le_right _ _)⟩ t ht
    exact ⟨a1, by linarith⟩
  -- the size of the push
  have hsmall : ∀ᶠ l in 𝓝[>] (0 : ℝ), l * C < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (C + 1) by positivity)] with l hl
    have h2 := hl.2
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [hl.1]
  obtain ⟨l, ⟨hl1, hl2, hl3, hl4⟩, hlpos⟩ := (((eventually_all.2 hstart).and
    ((eventually_all.2 hfinal).and ((eventually_all.2 hcirc).and hsmall))).and
    eventually_mem_nhdsWithin).exists
  have hlpos : 0 < l := hlpos
  -- the push is switched on by a smooth function `ρ` from `0` to `1`; a point between a height
  -- and the pushed height lies inside the box
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = Real.smoothTransition := ⟨_, rfl⟩
  have hρs : ContDiff ℝ ∞ ρ := hρ ▸ Real.smoothTransition.contDiff
  have hρ0 : ∀ s, 0 ≤ ρ s := fun s => hρ ▸ Real.smoothTransition.nonneg s
  have hρ1 : ∀ s, ρ s ≤ 1 := fun s => hρ ▸ Real.smoothTransition.le_one s
  have hρzero : ρ 0 = 0 := hρ ▸ Real.smoothTransition.zero
  have hρone : ρ 1 = 1 := hρ ▸ Real.smoothTransition.one
  have hpos2 : ∀ {u v r : ℝ}, 0 ≤ r → r ≤ 1 → 0 < u → 0 < v → 0 < (1 - r) * u + r * v := by
    intro u v r hr0 hr1 hu hv
    rcases hr0.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
      exact hu
    · have h2 := mul_pos h hv
      have h3 := mul_nonneg (sub_nonneg.2 hr1) hu.le
      linarith
  have hconv : ∀ {x y : ℝ} (s : ℝ), 0 < x ∧ x < T.height →
      0 < x + l * y ∧ x + l * y < T.height →
      0 < x + ρ s * (l * y) ∧ x + ρ s * (l * y) < T.height := by
    intro x y s hx hy
    have h2 := hpos2 (hρ0 s) (hρ1 s) hx.1 hy.1
    have h3 := hpos2 (hρ0 s) (hρ1 s) (sub_pos.2 hx.2) (sub_pos.2 hy.2)
    constructor <;> nlinarith
  have harc : ∀ s i, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (T.arc i t).2.2 + ρ s * (l * g (T.arc i t)) ∧
      (T.arc i t).2.2 + ρ s * (l * g (T.arc i t)) < T.height := by
    intro s i t ht
    have hb := T.arc_mem_openBox i t ht
    refine hconv s ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩ ?_
    rcases le_or_gt t (1 / 2) with h | h
    · exact (hl1 i).1 t ⟨ht.1, h⟩
    · have := (hl2 i).1 (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rwa [sub_sub_cancel] at this
  have hcircle : ∀ s j t, 0 < (T.circle j t).2.2 + ρ s * (l * g (T.circle j t)) ∧
      (T.circle j t).2.2 + ρ s * (l * g (T.circle j t)) < T.height := by
    intro s j t
    have hb := T.circle_mem_openBox j t
    refine hconv s ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩ ?_
    have e : T.circle j t = T.circle j (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      exact T.circle_add_int j _ _
    rw [e]
    exact hl3 j _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  -- the pushed family
  have hk : ∀ s, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ρ s * (l * g p) := fun s =>
    contDiff_const.mul (contDiff_const.mul hg)
  have hlip : ∀ s p q, |ρ s * (l * g p) - ρ s * (l * g q)| ≤ l * C * dist p q := by
    intro s p q
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hρ0 s), abs_of_pos hlpos]
    calc ρ s * (l * |g p - g q|) ≤ 1 * (l * (C * dist p q)) :=
          mul_le_mul (hρ1 s) (mul_le_mul_of_nonneg_left (hC p q) hlpos.le)
            (mul_nonneg hlpos.le (abs_nonneg _)) zero_le_one
      _ = l * C * dist p q := by ring
  choose P hPw hPh hPa hPc using fun s => exists_shear T (hk s) (mul_nonneg hlpos.le hC0)
    hl4 (hlip s) (harc s) (hcircle s) (fun i => by rw [(hgE i).1, mul_zero, mul_zero])
    (fun i => by rw [(hgE i).2, mul_zero, mul_zero])
  have hPa' : ∀ s i t, (P s).arc i t = ((T.arc i t).1, (T.arc i t).2.1,
      (T.arc i t).2.2 + ρ s * (l * g (T.arc i t))) := hPa
  have hPc' : ∀ s j t, (P s).circle j t = ((T.circle j t).1, (T.circle j t).2.1,
      (T.circle j t).2.2 + ρ s * (l * g (T.circle j t))) := hPc
  have hP0 : P 0 = T := by
    refine ext_of (hPw 0) (hPh 0) (fun i t => ?_) (fun j t => ?_)
    · rw [hPa', hρzero, zero_mul, add_zero]
    · rw [hPc', hρzero, zero_mul, add_zero]
  have key0 : ∀ s i, (P s).arc i 0 = T.arc i 0 := fun s i => by
    rw [hPa', (hgE i).1, mul_zero, mul_zero, add_zero]
  have key1 : ∀ s i, (P s).arc i 1 = T.arc i 1 := fun s i => by
    rw [hPa', (hgE i).2, mul_zero, mul_zero, add_zero]
  have hfam : IsSmoothFamily P := by
    refine IsSmoothFamily.of_forall (fun s => (hPw s).trans (hPw 0).symm)
      (fun s => (hPh s).trans (hPh 0).symm) (fun i => ?_) (fun j => ?_)
    · have e : (fun p : ℝ × ℝ => (P p.1).arc i p.2) = fun p : ℝ × ℝ =>
          ((T.arc i p.2).1, (T.arc i p.2).2.1,
            (T.arc i p.2).2.2 + ρ p.1 * (l * g (T.arc i p.2))) :=
        funext fun p => hPa' _ _ _
      have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.arc i p.2 :=
        (T.arc_contDiff i).comp contDiff_snd
      rw [e]
      exact (contDiff_fst.comp hA).prodMk (((contDiff_fst.comp contDiff_snd).comp hA).prodMk
        (((contDiff_snd.comp contDiff_snd).comp hA).add
          ((hρs.comp contDiff_fst).mul (contDiff_const.mul (hg.comp hA)))))
    · have e : (fun p : ℝ × ℝ => (P p.1).circle j p.2) = fun p : ℝ × ℝ =>
          ((T.circle j p.2).1, (T.circle j p.2).2.1,
            (T.circle j p.2).2.2 + ρ p.1 * (l * g (T.circle j p.2))) :=
        funext fun p => hPc' _ _ _
      have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.circle j p.2 :=
        (T.circle_contDiff j).comp contDiff_snd
      rw [e]
      exact (contDiff_fst.comp hA).prodMk (((contDiff_fst.comp contDiff_snd).comp hA).prodMk
        (((contDiff_snd.comp contDiff_snd).comp hA).add
          ((hρs.comp contDiff_fst).mul (contDiff_const.mul (hg.comp hA)))))
  have hfix : HasFixedEnds P :=
    HasFixedEnds.of_forall (fun s i => by rw [key0 s, key0 0]) (fun s i => by rw [key1 s, key1 0])
  refine ⟨P 1, ⟨P, hfam, hfix, by rw [hP0]; exact IsReparam.refl T, IsReparam.refl _⟩, hPw 1,
    hPh 1, fun i => ⟨key0 1 i, key1 1 i⟩, fun i => ?_⟩
  -- the vertical velocities of the pushed arcs at their end points
  have e : (P 1).arc i = fun τ => ((T.arc i τ).1, (T.arc i τ).2.1,
      (T.arc i τ).2.2 + l * g (T.arc i τ)) := funext fun τ => by rw [hPa', hρone, one_mul]
  have hPd : ∀ t, (deriv ((P 1).arc i) t).2.2 = (deriv (T.arc i) t).2.2 +
      l * deriv (fun τ => g (T.arc i τ)) t := by
    intro t
    obtain ⟨c1, c2, c3⟩ := hasDerivAt_coords (hvel i t)
    have hβd : HasDerivAt (fun τ => g (T.arc i τ)) (deriv (fun τ => g (T.arc i τ)) t) t :=
      (((hβA i).differentiable (by simp)) t).hasDerivAt
    have hd : HasDerivAt (fun τ => ((T.arc i τ).1, (T.arc i τ).2.1,
        (T.arc i τ).2.2 + l * g (T.arc i τ)))
        ((deriv (T.arc i) t).1, (deriv (T.arc i) t).2.1,
          (deriv (T.arc i) t).2.2 + l * deriv (fun τ => g (T.arc i τ)) t) t :=
      c1.prodMk (c2.prodMk (c3.add (hβd.const_mul l)))
    rw [e, hd.deriv]
  constructor
  · rw [hPd, ← hzd]
    exact (hl1 i).2
  · rw [hPd]
    have := (hl2 i).2
    rw [r1, r2] at this
    intro h0
    apply this
    linarith

end TangleB
