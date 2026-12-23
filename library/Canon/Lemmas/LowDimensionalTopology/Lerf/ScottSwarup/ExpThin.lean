/-
Triangles of hyperbolic space are exponentially thin.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Position
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.HalfSpace

/-!
# Triangles of hyperbolic 3-space are exponentially thin

Along a line the hyperbolic cosine of the distance from a fixed point is a combination of two
exponentials.  So two lines from a point `a` which are at distance `d` at time `m` are, at time
`u ≤ m`, at a distance whose hyperbolic cosine exceeds `1` by the fraction `(sinh u / sinh m) ^ 2`
of that of `d`.  With the four-point condition this gives the sides of a triangle that three points
span, with the data which the position lemma asks for.

## Main results

* `LowDimensionalTopology.Lerf.cosh_dist_isometry_eq`: the distance from a point along a line.
* `LowDimensionalTopology.Lerf.dist_le_mul_exp_of_lines`: the exponential bound.
* `LowDimensionalTopology.Lerf.exists_triangle_sides`: the sides of a triangle.
-/

open Real Set Hyperbolic Hyperbolic.Geodesic

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- Along a line the hyperbolic cosine of the distance from a point satisfies the relation of two
exponentials. -/
theorem cosh_dist_isometry_eq {f : ℝ → UpperHalfSpace} (hf : ∀ s t, dist (f s) (f t) = |s - t|)
    (q : UpperHalfSpace) (u m : ℝ) :
    sinh m * cosh (dist (f u) q) =
      sinh (m - u) * cosh (dist (f 0) q) + sinh u * cosh (dist (f m) q) := by
  obtain ⟨g, hg⟩ := exists_range_eq_image_axis_of_isometry
    (Isometry.of_dist_eq fun s t => (hf s t).trans (Real.dist_eq s t).symm)
  have hmem : ∀ s, ∃ σ, g • axisPoint σ = f s := fun s => by
    obtain ⟨p, hp, hps⟩ := hg ▸ mem_range_self (f := f) s
    obtain ⟨σ, rfl⟩ := range_axisPoint ▸ hp
    exact ⟨σ, hps⟩
  choose h hh using hmem
  have hiso : ∀ s t, |h s - h t| = |s - t| := fun s t => by
    rw [← dist_axisPoint, ← hf, ← hh, ← hh, dist_smul]
  obtain ⟨c, hc⟩ : ∃ c, c = h 0 := ⟨_, rfl⟩
  have hform : (∀ s, h s = c + s) ∨ ∀ s, h s = c - s := by
    have h1 := hiso 1 0
    rw [sub_zero, abs_one, abs_eq zero_le_one] at h1
    rcases h1 with h1 | h1 <;> [left; right] <;> intro s
    · have h2 : (h s - c) ^ 2 = s ^ 2 := by rw [hc, ← sq_abs, hiso, sub_zero, sq_abs]
      have h3 : (h s - h 1) ^ 2 = (s - 1) ^ 2 := by rw [← sq_abs, hiso, sq_abs]
      nlinarith
    · have h2 : (h s - c) ^ 2 = s ^ 2 := by rw [hc, ← sq_abs, hiso, sub_zero, sq_abs]
      have h3 : (h s - h 1) ^ 2 = (s - 1) ^ 2 := by rw [← sq_abs, hiso, sq_abs]
      nlinarith
  obtain ⟨A, B, hAB⟩ : ∃ A B : ℝ, ∀ s, cosh (dist (f s) q) = A * exp (h s) + B * exp (-h s) := by
    set p := g⁻¹ • q with hp
    refine ⟨1 / (2 * p.t), (Complex.normSq p.z + p.t ^ 2) / (2 * p.t), fun s => ?_⟩
    have hd : dist (f s) q = dist (axisPoint (h s)) p := by
      rw [← hh, hp, ← dist_smul g (axisPoint (h s)), smul_inv_smul]
    have hz : Complex.normSq ((axisPoint (h s)).z - p.z) = Complex.normSq p.z := by
      simp [axisPoint]
    rw [hd, UpperHalfSpace.cosh_dist, hz, exp_neg, axisPoint, UpperHalfSpace.mk_t]
    have h1 := (exp_pos (h s)).ne'
    have h2 := p.t_pos.ne'
    field_simp
    ring
  rcases hform with hform | hform <;>
  · simp only [hAB, hform, sinh_eq, exp_neg, exp_add, exp_sub, neg_add_rev, neg_sub, add_zero,
      sub_zero]
    field_simp
    ring

/-- Two lines from a point approach each other exponentially backwards. -/
theorem dist_le_mul_exp_of_lines {f g : ℝ → UpperHalfSpace}
    (hf : ∀ s t, dist (f s) (f t) = |s - t|) (hg : ∀ s t, dist (g s) (g t) = |s - t|)
    (h0 : f 0 = g 0) {u m d : ℝ} (hu : 0 ≤ u) (hum : u ≤ m) (hd : dist (f m) (g m) ≤ d) :
    dist (f u) (g u) ≤ √(2 * cosh d) * exp (-(m - u)) := by
  rcases (hu.trans hum).eq_or_lt with h | hm
  · obtain rfl : u = 0 := le_antisymm (hum.trans h.symm.le) hu
    rw [h0, dist_self]; positivity
  have hS := sinh_pos_iff.2 hm
  have key : sinh m ^ 2 * (cosh (dist (f u) (g u)) - 1) =
      sinh u ^ 2 * (cosh (dist (f m) (g m)) - 1) := by
    have e1 := cosh_dist_isometry_eq hf (g u) u m
    have e2 := cosh_dist_isometry_eq hg (f m) u m
    have h1 : dist (f 0) (g u) = u := by rw [h0, hg, zero_sub, abs_neg, abs_of_nonneg hu]
    have h2 : dist (g 0) (f m) = m := by rw [← h0, hf, zero_sub, abs_neg, abs_of_pos hm]
    rw [h1] at e1
    rw [h2, dist_comm (g u) (f m), dist_comm (g m) (f m)] at e2
    have h3 := sinh_sub m u
    have h4 := cosh_sq m
    have h5 := cosh_sq u
    linear_combination (sinh m) * e1 + (sinh u) * e2 +
      (sinh m * cosh u + sinh u * cosh m) * h3 + sinh m ^ 2 * h5 - sinh u ^ 2 * h4
  have hratio : sinh u ≤ exp (-(m - u)) * sinh m := by
    have e1 : exp (-(m - u)) * exp m = exp u := by rw [← exp_add]; ring_nf
    have e2 : exp (-(m - u)) * exp (-m) ≤ exp (-u) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    rw [sinh_eq, sinh_eq, mul_div_assoc', mul_sub, e1]
    linarith
  have hcd : cosh (dist (f m) (g m)) ≤ cosh d := by
    rw [cosh_le_cosh, abs_of_nonneg dist_nonneg]
    exact hd.trans (le_abs_self d)
  have hb : cosh (dist (f u) (g u)) - 1 ≤ exp (-(m - u)) ^ 2 * cosh d := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hS 2)
    rw [key, ← mul_assoc, ← mul_pow]
    refine mul_le_mul ?_ (by linarith) (by linarith [one_le_cosh (dist (f m) (g m))]) (sq_nonneg _)
    exact pow_le_pow_left₀ (sinh_nonneg_iff.2 hu) (by linarith) 2
  rw [← Real.sqrt_sq (exp_pos (-(m - u))).le, ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : ∀ x : ℝ, x ^ 2 / 2 ≤ cosh x - 1 := fun x => by
    have h1 : cosh x = 1 + 2 * sinh (x / 2) ^ 2 := by
      conv_lhs => rw [show x = 2 * (x / 2) by ring, cosh_two_mul, cosh_sq']
      ring
    have h2 : |x / 2| ≤ |sinh (x / 2)| := by
      rw [abs_sinh]; exact self_le_sinh_iff.2 (abs_nonneg _)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, sq_abs] at h3
    linarith
  linarith [hsq (dist (f u) (g u))]

/-- The internal points on two sides of a triangle are within distance `12`. -/
theorem dist_internal_le {a b c x y : UpperHalfSpace} {m : ℝ}
    (hm : 2 * m = dist a b + dist a c - dist b c) (hxa : dist a x = m)
    (hxb : dist x b = dist a b - m) (hya : dist a y = m) (hyc : dist y c = dist a c - m) :
    dist x y ≤ 12 := by
  have h1 := dist_add_dist_le_max x a c b
  rw [dist_comm x a, dist_comm c b, hxa, hxb] at h1
  have h2 : dist x c ≤ dist a c - m + 6 := by
    rcases max_choice (m + dist b c) (dist a b - m + dist a c) with h | h <;> rw [h] at h1 <;>
      linarith
  have h3 := dist_add_dist_le_max x a y c
  rw [dist_comm x a, hxa, hyc, hya] at h3
  rcases max_choice (m + (dist a c - m)) (dist x c + m) with h | h <;> rw [h] at h3 <;> linarith

/-- Three points span sides with middles and a centre, thin as the position lemma asks with the
constants `12` and `√(2 cosh 12)`. -/
theorem exists_triangle_sides (v : Fin 3 → UpperHalfSpace) :
    ∃ (side : Fin 3 → ℝ → UpperHalfSpace) (mid : Fin 3 → ℝ) (ctr : UpperHalfSpace),
      (∀ i, side i 0 = v i ∧ side i (dist (v i) (v (i + 1))) = v (i + 1) ∧
        (∀ s t, dist (side i s) (side i t) = |s - t|) ∧
        mid i ∈ Icc 0 (dist (v i) (v (i + 1))) ∧ dist (side i (mid i)) ctr ≤ 12) ∧
      ∀ i, ∀ u ∈ Icc 0 (dist (v i) (v (i + 1))), ∃ j, j ≠ i ∧
        ∃ u' ∈ Icc 0 (dist (v j) (v (j + 1))),
          dist (side i u) (side j u') ≤ √(2 * cosh 12) * exp (-|u - mid i|) := by
  choose side h0 hL hiso using fun i : Fin 3 => exists_segment (v i) (v (i + 1))
  set L : Fin 3 → ℝ := fun i => dist (v i) (v (i + 1)) with hLdef
  set mid : Fin 3 → ℝ := fun i => (L i + L (i + 2) - L (i + 1)) / 2 with hmid
  have i3 : ∀ i : Fin 3, i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 1 + 1 = i + 2 ∧ i + 2 + 2 = i + 1 ∧
      i + 1 ≠ i ∧ i + 2 ≠ i := by decide
  have hL1 : ∀ i, L (i + 1) = dist (v (i + 1)) (v (i + 2)) := fun i => by
    rw [hLdef]; simp only [(i3 i).2.2.1]
  have hL2 : ∀ i, L (i + 2) = dist (v (i + 2)) (v i) := fun i => by
    rw [hLdef]; simp only [(i3 i).2.1]
  have htri : ∀ i, L i ≤ L (i + 1) + L (i + 2) := fun i => by
    have h := dist_triangle (v i) (v (i + 2)) (v (i + 1))
    rw [hL1, hL2, dist_comm (v (i + 1)), dist_comm (v (i + 2)) (v i)]
    simp only [hLdef]
    linarith
  have hmem : ∀ i, mid i ∈ Icc 0 (L i) := fun i => by
    have h1 := htri (i + 1)
    have h2 := htri (i + 2)
    rw [(i3 i).2.2.1, (i3 i).1] at h1
    rw [(i3 i).2.1, (i3 i).2.2.2.1] at h2
    constructor <;> simp only [hmid] <;> linarith
  -- the point on the previous side at distance `mid i` from the common corner
  have hprev : ∀ i, mid (i + 2) = L (i + 2) - mid i := fun i => by
    simp only [hmid, (i3 i).2.1, (i3 i).2.2.2.1]; ring
  have hint : ∀ i, dist (side i (mid i)) (side (i + 2) (L (i + 2) - mid i)) ≤ 12 := by
    intro i
    have e1 : side (i + 2) (L (i + 2)) = v i := by
      have h := hL (i + 2)
      rw [(i3 i).2.1] at h
      rwa [hL2]
    have hb := (hmem (i + 2)).1
    rw [hprev] at hb
    refine dist_internal_le (a := v i) (b := v (i + 1)) (c := v (i + 2)) (m := mid i) ?_ ?_ ?_ ?_ ?_
    · simp only [hmid]; rw [hL1, hL2, dist_comm (v (i + 2)) (v i)]; ring
    · rw [← h0 i, hiso, zero_sub, abs_neg, abs_of_nonneg (hmem i).1]
    · have h := hiso i (mid i) (L i)
      simp only [hLdef, hL] at h
      rw [h, abs_sub_comm, abs_of_nonneg (by linarith [(hmem i).2])]
    · rw [← e1, hiso, sub_sub_cancel, abs_of_nonneg (hmem i).1]
    · have h := hiso (i + 2) (L (i + 2) - mid i) 0
      rw [h0, sub_zero, abs_of_nonneg hb] at h
      rw [h, hL2, dist_comm (v (i + 2))]
  refine ⟨side, mid, side 0 (mid 0), fun i => ⟨h0 i, hL i, hiso i, hmem i, ?_⟩, ?_⟩
  · fin_cases i
    · simp
    · have h := hint 1
      rw [show (1 : Fin 3) + 2 = 0 by decide] at h
      have e := hprev 1
      rw [show (1 : Fin 3) + 2 = 0 by decide] at e
      rwa [← e] at h
    · have h := hint 0
      rw [dist_comm, show (0 : Fin 3) + 2 = 2 by decide] at h
      have e := hprev 0
      rw [show (0 : Fin 3) + 2 = 2 by decide] at e
      rwa [← e] at h
  intro i u hu
  rcases le_total u (mid i) with hle | hge
  · -- towards the first corner the partner lies on the previous side
    refine ⟨i + 2, (i3 i).2.2.2.2.2, L (i + 2) - u, ?_, ?_⟩
    · have hb := (hmem (i + 2)).1
      rw [hprev] at hb
      exact ⟨show 0 ≤ L (i + 2) - u by linarith, show L (i + 2) - u ≤ L (i + 2) by linarith [hu.1]⟩
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      refine dist_le_mul_exp_of_lines (f := side i) (g := fun s => side (i + 2) (L (i + 2) - s))
        (hiso i) (fun s t => by rw [hiso, sub_sub_sub_cancel_left, abs_sub_comm]) ?_ hu.1 hle
        (hint i)
      have h := hL (i + 2)
      rw [(i3 i).2.1, ← hL2] at h
      simp [h0, h]
  · refine ⟨i + 1, (i3 i).2.2.2.2.1, L i - u, ?_, ?_⟩
    · have he := hprev (i + 1)
      rw [(i3 i).1] at he
      exact ⟨show 0 ≤ L i - u by linarith [hu.2],
        show L i - u ≤ L (i + 1) by linarith [(hmem (i + 1)).2]⟩
    · rw [abs_of_nonneg (by linarith)]
      have hint' := hint (i + 1)
      rw [(i3 i).1] at hint'
      have he := hprev (i + 1)
      rw [(i3 i).1] at he
      have h := dist_le_mul_exp_of_lines (f := fun s => side i (L i - s)) (g := side (i + 1))
        (fun s t => by rw [hiso, sub_sub_sub_cancel_left, abs_sub_comm]) (hiso (i + 1))
        (by simp only [sub_zero]; rw [h0 (i + 1)]; exact hL i) (u := L i - u) (m := L i - mid i)
        (d := 12) (by linarith [hu.2]) (by linarith) ?_
      · simp only [sub_sub_cancel] at h
        rwa [sub_sub_sub_cancel_left] at h
      · have e : L i - mid i = mid (i + 1) := by linarith
        simp only [sub_sub_cancel]
        rw [e, dist_comm, show mid i = L i - mid (i + 1) by linarith]
        exact hint'

end LowDimensionalTopology.Lerf
