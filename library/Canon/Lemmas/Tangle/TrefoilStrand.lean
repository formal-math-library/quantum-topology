/-
A knotted strand: an arc of the polynomial trefoil of Shastri, moved into the box of a tangle by
an invertible affine map, and the long knot that it forms.
-/
import Canon.Lemmas.Tangle.OfStrands

open Set
open scoped ContDiff

namespace TangleB

/-- The polynomial trefoil `u ↦ (u ^ 3 - 3 u, u ^ 4 - 4 u ^ 2, u ^ 5 - 10 u)` of Shastri has no
double point: two parameters with the same three coordinates are equal. -/
theorem polynomialTrefoil_injective {u v : ℝ} (hX : u ^ 3 - 3 * u = v ^ 3 - 3 * v)
    (hY : u ^ 4 - 4 * u ^ 2 = v ^ 4 - 4 * v ^ 2) (hZ : u ^ 5 - 10 * u = v ^ 5 - 10 * v) :
    u = v := by
  by_contra huv
  have hd : u - v ≠ 0 := sub_ne_zero.mpr huv
  have e1 : u ^ 2 + u * v + v ^ 2 = 3 := by
    have h0 : (u - v) * (u ^ 2 + u * v + v ^ 2 - 3) = 0 := by linear_combination hX
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact absurd h' hd
    · linarith
  have e2 : (u + v) * (u ^ 2 + v ^ 2 - 4) = 0 := by
    have h0 : (u - v) * ((u + v) * (u ^ 2 + v ^ 2 - 4)) = 0 := by linear_combination hY
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact absurd h' hd
    · exact h'
  have e3 : u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4 = 10 := by
    have h0 : (u - v) * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4 - 10) = 0 := by
      linear_combination hZ
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact absurd h' hd
    · linarith
  rcases mul_eq_zero.mp e2 with h' | h'
  · have hv : v = -u := by linarith
    rw [hv] at e1 e3
    have h2 : u ^ 2 = 3 := by linear_combination e1
    have h4 : u ^ 4 = 10 := by linear_combination e3
    have h4' : u ^ 4 = 9 := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, h2]
      norm_num
    linarith
  · have h2 : u ^ 2 + v ^ 2 = 4 := by linarith
    have h1 : u * v = -1 := by linarith
    have h4 : u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4 =
        (u ^ 2 + v ^ 2) ^ 2 - (u * v) ^ 2 + u * v * (u ^ 2 + v ^ 2) := by ring
    rw [h4, h2, h1] at e3
    norm_num at e3

/-- The knotted strand in the box of unit width and height `h`. It is the arc `-3 ≤ u ≤ 3` of the
polynomial trefoil `u ↦ (X, Y, Z) = (u ^ 3 - 3 u, u ^ 4 - 4 u ^ 2, u ^ 5 - 10 u)`, run through by
`u = 6 s - 3`, and moved by the invertible affine map
`(X, Y, Z) ↦ (1/2 + (213 X - 18 Z) / 24000, (Y - 45) / 50,
h (1 - (18 (X + 18) + 213 (Z + 213)) / 91386))`,
which sends the end points `(-18, 45, -213)` and `(18, 45, 213)` of the arc to `(1/2, 0, h)` and
`(1/2, 0, 0)`. -/
noncomputable def trefoilStrand (h : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun s => (1 / 2 + (213 * ((6 * s - 3) ^ 3 - 3 * (6 * s - 3)) -
      18 * ((6 * s - 3) ^ 5 - 10 * (6 * s - 3))) / 24000,
    ((6 * s - 3) ^ 4 - 4 * (6 * s - 3) ^ 2 - 45) / 50,
    h * (1 - (18 * ((6 * s - 3) ^ 3 - 3 * (6 * s - 3) + 18) +
      213 * ((6 * s - 3) ^ 5 - 10 * (6 * s - 3) + 213)) / 91386))

/-- The trefoil strand is smooth. -/
theorem trefoilStrand_contDiff (h : ℝ) : ContDiff ℝ ∞ (trefoilStrand h) := by
  unfold trefoilStrand
  fun_prop

/-- The velocity of the trefoil strand. -/
theorem trefoilStrand_hasDerivAt (h s : ℝ) :
    HasDerivAt (trefoilStrand h)
      ((213 * (18 * (6 * s - 3) ^ 2 - 18) - 18 * (30 * (6 * s - 3) ^ 4 - 60)) / 24000,
        (24 * (6 * s - 3) ^ 3 - 48 * (6 * s - 3)) / 50,
        -(h * ((18 * (18 * (6 * s - 3) ^ 2 - 18) + 213 * (30 * (6 * s - 3) ^ 4 - 60)) / 91386)))
      s := by
  have hu : HasDerivAt (fun s : ℝ => 6 * s - 3) 6 s := by
    simpa using ((hasDerivAt_id' s).const_mul (6 : ℝ)).sub_const 3
  have hX : HasDerivAt (fun s : ℝ => (6 * s - 3) ^ 3 - 3 * (6 * s - 3))
      (18 * (6 * s - 3) ^ 2 - 18) s :=
    ((hu.fun_pow 3).sub (hu.const_mul 3)).congr_deriv (by norm_num; ring)
  have hY : HasDerivAt (fun s : ℝ => (6 * s - 3) ^ 4 - 4 * (6 * s - 3) ^ 2)
      (24 * (6 * s - 3) ^ 3 - 48 * (6 * s - 3)) s :=
    ((hu.fun_pow 4).sub ((hu.fun_pow 2).const_mul 4)).congr_deriv (by norm_num; ring)
  have hZ : HasDerivAt (fun s : ℝ => (6 * s - 3) ^ 5 - 10 * (6 * s - 3))
      (30 * (6 * s - 3) ^ 4 - 60) s :=
    ((hu.fun_pow 5).sub (hu.const_mul 10)).congr_deriv (by norm_num; ring)
  have h1 : HasDerivAt (fun s : ℝ => 1 / 2 + (213 * ((6 * s - 3) ^ 3 - 3 * (6 * s - 3)) -
      18 * ((6 * s - 3) ^ 5 - 10 * (6 * s - 3))) / 24000)
      ((213 * (18 * (6 * s - 3) ^ 2 - 18) - 18 * (30 * (6 * s - 3) ^ 4 - 60)) / 24000) s :=
    (((hX.const_mul 213).sub (hZ.const_mul 18)).div_const 24000).const_add (1 / 2)
  have h2 : HasDerivAt (fun s : ℝ => ((6 * s - 3) ^ 4 - 4 * (6 * s - 3) ^ 2 - 45) / 50)
      ((24 * (6 * s - 3) ^ 3 - 48 * (6 * s - 3)) / 50) s :=
    (hY.sub_const 45).div_const 50
  have h3 : HasDerivAt (fun s : ℝ => h * (1 - (18 * ((6 * s - 3) ^ 3 - 3 * (6 * s - 3) + 18) +
      213 * ((6 * s - 3) ^ 5 - 10 * (6 * s - 3) + 213)) / 91386))
      (-(h * ((18 * (18 * (6 * s - 3) ^ 2 - 18) + 213 * (30 * (6 * s - 3) ^ 4 - 60)) / 91386)))
      s :=
    ((((((hX.add_const 18).const_mul 18).add ((hZ.add_const 213).const_mul 213)).div_const
      91386).const_sub 1).const_mul h).congr_deriv (by ring)
  exact h1.prodMk (h2.prodMk h3)

/-- The velocity of the trefoil strand, as a derivative. -/
theorem deriv_trefoilStrand (h s : ℝ) :
    deriv (trefoilStrand h) s =
      ((213 * (18 * (6 * s - 3) ^ 2 - 18) - 18 * (30 * (6 * s - 3) ^ 4 - 60)) / 24000,
        (24 * (6 * s - 3) ^ 3 - 48 * (6 * s - 3)) / 50,
        -(h * ((18 * (18 * (6 * s - 3) ^ 2 - 18) + 213 * (30 * (6 * s - 3) ^ 4 - 60)) / 91386))) :=
  (trefoilStrand_hasDerivAt h s).deriv

/-- The trefoil strand is nowhere stationary: its first two coordinates are never stationary
together. -/
theorem deriv_trefoilStrand_ne_zero (h s : ℝ) : deriv (trefoilStrand h) s ≠ 0 := by
  rw [deriv_trefoilStrand]
  intro h0
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
  simp only [Prod.fst_zero, Prod.snd_zero] at hx hy
  generalize 6 * s - 3 = u at hx hy
  have hy' : u * (u ^ 2 - 2) = 0 := by linear_combination (25 / 12) * hy
  have hx' : -90 * u ^ 4 + 639 * u ^ 2 - 459 = 0 := by linear_combination 4000 * hx
  rcases mul_eq_zero.mp hy' with h1 | h1
  · rw [h1] at hx'
    norm_num at hx'
  · have h2 : u ^ 2 = 2 := by linarith
    have h4 : u ^ 4 = 4 := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, h2]
      norm_num
    rw [h4, h2] at hx'
    norm_num at hx'

/-- The trefoil strand of non-zero height is injective. -/
theorem trefoilStrand_injective {h : ℝ} (hh : h ≠ 0) : Function.Injective (trefoilStrand h) := by
  intro s t hst
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hst
  have hz := mul_left_cancel₀ hh (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst)
  simp only [trefoilStrand] at hx hy
  have huv : 6 * s - 3 = 6 * t - 3 :=
    polynomialTrefoil_injective (by linarith) (by linarith) (by linarith)
  linarith

/-- The initial point of the trefoil strand. -/
theorem trefoilStrand_zero (h : ℝ) : trefoilStrand h 0 = (1 / 2, 0, h) := by
  simp only [trefoilStrand]
  norm_num

/-- The final point of the trefoil strand. -/
theorem trefoilStrand_one (h : ℝ) : trefoilStrand h 1 = (1 / 2, 0, 0) := by
  simp only [trefoilStrand]
  norm_num

/-- Between its end points the trefoil strand stays in the open box of unit width and height
`h`. -/
theorem trefoilStrand_mem_openBox {h s : ℝ} (hh : 0 < h) (hs : s ∈ Ioo (0 : ℝ) 1) :
    trefoilStrand h s ∈ openBox 1 h := by
  obtain ⟨hs0, hs1⟩ := hs
  have hu0 : 0 < 6 * s - 3 + 3 := by linarith
  have hu1 : 0 < 3 - (6 * s - 3) := by linarith
  show 0 < (trefoilStrand h s).1 ∧ (trefoilStrand h s).1 < 1 ∧ -1 < (trefoilStrand h s).2.1 ∧
    (trefoilStrand h s).2.1 < 1 ∧ 0 < (trefoilStrand h s).2.2 ∧ (trefoilStrand h s).2.2 < h
  simp only [trefoilStrand]
  generalize 6 * s - 3 = u at hu0 hu1 ⊢
  have hX1 : 0 < u ^ 3 - 3 * u + 18 := by
    rw [show u ^ 3 - 3 * u + 18 = (u + 3) * ((u - 3 / 2) ^ 2 + 15 / 4) by ring]
    exact mul_pos hu0 (by positivity)
  have hX2 : 0 < 18 - (u ^ 3 - 3 * u) := by
    rw [show 18 - (u ^ 3 - 3 * u) = (3 - u) * ((u + 3 / 2) ^ 2 + 15 / 4) by ring]
    exact mul_pos hu1 (by positivity)
  have hZ1 : 0 < u ^ 5 - 10 * u + 213 := by
    rw [show u ^ 5 - 10 * u + 213 =
      (u + 3) * ((u ^ 2 - 3 / 2 * u) ^ 2 + 27 / 4 * (u - 2) ^ 2 + 44) by ring]
    exact mul_pos hu0 (by positivity)
  have hZ2 : 0 < 213 - (u ^ 5 - 10 * u) := by
    rw [show 213 - (u ^ 5 - 10 * u) =
      (3 - u) * ((u ^ 2 + 3 / 2 * u) ^ 2 + 27 / 4 * (u + 2) ^ 2 + 44) by ring]
    exact mul_pos hu1 (by positivity)
  have hu2 : 0 < 9 - u ^ 2 := by nlinarith
  have hq0 : 0 < 1 - (18 * (u ^ 3 - 3 * u + 18) + 213 * (u ^ 5 - 10 * u + 213)) / 91386 := by
    linarith
  have hq1 : 1 - (18 * (u ^ 3 - 3 * u + 18) + 213 * (u ^ 5 - 10 * u + 213)) / 91386 < 1 := by
    linarith
  refine ⟨by linarith, by linarith, ?_, ?_, mul_pos hh hq0, ?_⟩
  · nlinarith [sq_nonneg (u ^ 2 - 2)]
  · nlinarith [mul_pos hu2 (show (0 : ℝ) < u ^ 2 + 5 by positivity)]
  · calc h * (1 - (18 * (u ^ 3 - 3 * u + 18) + 213 * (u ^ 5 - 10 * u + 213)) / 91386)
        < h * 1 := mul_lt_mul_of_pos_left hq1 hh
      _ = h := mul_one h

/-- The long knot with a knotted strand, in the box of unit width and height `h`: its single
strand is `TangleB.trefoilStrand h`, an affine image of an arc of the polynomial trefoil, from
`(1/2, 0, h)` to `(1/2, 0, 0)`. -/
noncomputable def longTrefoil (h : ℝ) (hh : 0 < h) : TangleB 1 0 :=
  ofStrands 1 h one_pos hh (fun _ : Fin 1 => trefoilStrand h)
    (fun _ => trefoilStrand_contDiff h)
    (fun _ t _ => deriv_trefoilStrand_ne_zero h t)
    (fun i i' t _ t' _ hst =>
      ⟨Subsingleton.elim i i', trefoilStrand_injective hh.ne' hst⟩)
    (fun _ t ht => trefoilStrand_mem_openBox hh ht)
    (fun _ => by
      rw [trefoilStrand_zero]
      exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)
    (fun _ => by
      rw [trefoilStrand_one]
      exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)

/-- The box of `TangleB.longTrefoil` has unit width. -/
@[simp] theorem longTrefoil_width (h : ℝ) (hh : 0 < h) : (longTrefoil h hh).width = 1 := rfl

/-- The box of `TangleB.longTrefoil` has the given height. -/
@[simp] theorem longTrefoil_height (h : ℝ) (hh : 0 < h) : (longTrefoil h hh).height = h := rfl

/-- The arc of `TangleB.longTrefoil`. -/
theorem longTrefoil_arc (h : ℝ) (hh : 0 < h) (i : Fin 1) :
    (longTrefoil h hh).arc i = trefoilStrand h := rfl

end TangleB
