/-
Roses: singular curves in `ℝ³` with prescribed parameters of the double points.
-/
import Canon.Lemmas.Vassiliev.BlowDown
import Canon.Lemmas.Vassiliev.SingularValue

/-!
# Singular curves with prescribed double points

Every configuration of `2k` pairwise distinct points `a j`, `b j` of the circle is the
configuration of the parameters of the double points of a singular curve in `ℝ³`
(`Vassiliev.exists_isSingCurve`): every chord diagram on one circle is the diagram of a singular
knot.

The curve is a rose.  Its projection to the horizontal plane has the polar angle `t / 2` and the
signed radius `∏ sin ((t - θ x) / 2)`, the product over the nodes `θ x`: the given `2k` points and
one more.  The number of nodes is odd, so the radius changes its sign after a full turn of the
parameter, as the unit vector of polar angle `t / 2` does, and the curve closes up.  The plane
curve passes through the origin exactly at the nodes, with the pairwise non-parallel tangent
directions of polar angles `θ x / 2`, and two of its points away from the origin coincide only
when their parameters are the same point of the circle.  The height takes the value `j + 1` at
the two ends of the `j`-th chord and `0` at the extra node, so two nodes are identified exactly
when they are the two ends of one chord.

## Main definitions and results

* `Vassiliev.roseRadius θ`, `Vassiliev.rose θ z`: the signed radius, and the rose with the nodes
  `θ x` and the height function `z`.
* `Vassiliev.rose_eq_iff`: the coincidences of a rose.
* `Vassiliev.linearIndependent_deriv_rose`: the velocities at two different nodes are linearly
  independent.
* `Vassiliev.exists_isSingCurve`: a singular curve with prescribed parameters of the double
  points.
-/

open scoped ContDiff

namespace Vassiliev

/-- The sine of half the difference of two parameters vanishes exactly when they are the same
point of the circle. -/
theorem sin_half_sub_eq_zero_iff {t c : ℝ} : Real.sin ((t - c) / 2) = 0 ↔ SamePt t c := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩

/-- A parameter that is a different point of the circle from finitely many given ones. -/
theorem exists_not_samePt (s : Finset ℝ) : ∃ c : ℝ, ∀ x ∈ s, ¬ SamePt c x := by
  classical
  have hinf : (Set.Ico (0 : ℝ) (2 * Real.pi)).Infinite := Set.Ico_infinite Real.two_pi_pos
  obtain ⟨c, hc, hcs⟩ := hinf.exists_notMem_finset (s.image (toIcoMod Real.two_pi_pos 0))
  refine ⟨c, fun x hx h => hcs ?_⟩
  have h1 : toIcoMod Real.two_pi_pos 0 c = c :=
    (toIcoMod_eq_self Real.two_pi_pos).2 (by simpa using hc)
  rw [← h1, (samePt_iff_toIcoMod_eq 0 c x).1 h]
  exact Finset.mem_image_of_mem _ hx

variable {ι : Type*} [Fintype ι]

/-- The distance from the vertical axis of the point of parameter `t` of the rose with the nodes
`θ x`, with a sign: the product of the sines of the halves of the differences `t - θ x`. It
vanishes exactly at the nodes. -/
noncomputable def roseRadius (θ : ι → ℝ) (t : ℝ) : ℝ :=
  ∏ x, Real.sin ((t - θ x) / 2)

/-- The radius of the rose vanishes exactly at the nodes. -/
theorem roseRadius_eq_zero_iff {θ : ι → ℝ} {t : ℝ} :
    roseRadius θ t = 0 ↔ ∃ x, SamePt t (θ x) := by
  unfold roseRadius
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sin_half_sub_eq_zero_iff]

/-- After a full turn the radius of the rose has changed its sign once for every node. -/
theorem roseRadius_add_two_pi (θ : ι → ℝ) (t : ℝ) :
    roseRadius θ (t + 2 * Real.pi) = (-1) ^ Fintype.card ι * roseRadius θ t := by
  unfold roseRadius
  have h : ∀ c : ℝ, Real.sin ((t + 2 * Real.pi - c) / 2) = -Real.sin ((t - c) / 2) := by
    intro c
    rw [← Real.sin_add_pi]
    congr 1
    ring
  simp only [h]
  rw [Finset.prod_neg, Finset.card_univ]

/-- The radius of the rose is a smooth function. -/
theorem contDiff_roseRadius (θ : ι → ℝ) : ContDiff ℝ ∞ (roseRadius θ) :=
  contDiff_prod fun _ _ =>
    Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)

/-- The nodes of a rose with distinct nodes are simple zeros of its radius. -/
theorem deriv_roseRadius_ne_zero {θ : ι → ℝ} (hθ : ∀ x y, SamePt (θ x) (θ y) → x = y) {t : ℝ}
    (h : roseRadius θ t = 0) : deriv (roseRadius θ) t ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := roseRadius_eq_zero_iff.1 h
  have hfun : roseRadius θ = fun s => Real.sin ((s - θ x) / 2) *
      ∏ y ∈ Finset.univ.erase x, Real.sin ((s - θ y) / 2) := by
    funext s
    exact (Finset.mul_prod_erase Finset.univ (fun y => Real.sin ((s - θ y) / 2))
      (Finset.mem_univ x)).symm
  have h1 : HasDerivAt (fun s : ℝ => Real.sin ((s - θ x) / 2))
      (Real.cos ((t - θ x) / 2) * (1 / 2)) t := by
    have h2 : HasDerivAt (fun s : ℝ => (s - θ x) / 2) (1 / 2) t :=
      ((hasDerivAt_id t).sub_const (θ x)).div_const 2
    exact (Real.hasDerivAt_sin _).comp t h2
  have hg : ContDiff ℝ ∞ fun s : ℝ => ∏ y ∈ Finset.univ.erase x, Real.sin ((s - θ y) / 2) :=
    contDiff_prod fun y _ =>
      Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)
  have h3 : HasDerivAt (fun s => Real.sin ((s - θ x) / 2) *
      ∏ y ∈ Finset.univ.erase x, Real.sin ((s - θ y) / 2))
      (Real.cos ((t - θ x) / 2) * (1 / 2) *
          ∏ y ∈ Finset.univ.erase x, Real.sin ((t - θ y) / 2) +
        Real.sin ((t - θ x) / 2) *
          deriv (fun s : ℝ => ∏ y ∈ Finset.univ.erase x, Real.sin ((s - θ y) / 2)) t) t :=
    h1.mul (hg.differentiable (by simp) t).hasDerivAt
  rw [sin_half_sub_eq_zero_iff.2 hx, zero_mul, add_zero] at h3
  rw [hfun, h3.deriv]
  have hcos : Real.cos ((t - θ x) / 2) ≠ 0 := by
    intro h0
    have h4 := Real.sin_sq_add_cos_sq ((t - θ x) / 2)
    rw [sin_half_sub_eq_zero_iff.2 hx, h0] at h4
    norm_num at h4
  have hprod : ∏ y ∈ Finset.univ.erase x, Real.sin ((t - θ y) / 2) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro y hy h0
    exact (Finset.mem_erase.1 hy).1 (hθ y x ((sin_half_sub_eq_zero_iff.1 h0).symm.trans hx))
  exact mul_ne_zero (mul_ne_zero hcos (by norm_num)) hprod

/-- The rose with the nodes `θ x` and the height function `z`: the closed curve in `ℝ³` whose
point of parameter `t` lies over the point of the plane with polar angle `t / 2` and signed
radius `roseRadius θ t`, at the height `z t`. Its projection to the plane passes through the
origin at the nodes, with pairwise distinct tangents, and does not meet itself elsewhere. -/
noncomputable def rose (θ : ι → ℝ) (z : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[roseRadius θ t * Real.cos (t / 2), roseRadius θ t * Real.sin (t / 2), z t]

/-- A rose with an odd number of nodes and a periodic height is a closed curve. -/
theorem rose_periodic {θ : ι → ℝ} (hodd : Odd (Fintype.card ι)) {z : ℝ → ℝ}
    (hz : ∀ t, z (t + 2 * Real.pi) = z t) (t : ℝ) :
    rose θ z (t + 2 * Real.pi) = rose θ z t := by
  have hc : Real.cos ((t + 2 * Real.pi) / 2) = -Real.cos (t / 2) := by
    rw [← Real.cos_add_pi]
    congr 1
    ring
  have hs : Real.sin ((t + 2 * Real.pi) / 2) = -Real.sin (t / 2) := by
    rw [← Real.sin_add_pi]
    congr 1
    ring
  unfold rose
  rw [roseRadius_add_two_pi, hodd.neg_one_pow, hc, hs, hz]
  apply ext_three <;> simp

/-- A rose with a smooth height is a smooth curve. -/
theorem contDiff_rose (θ : ι → ℝ) {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (rose θ z) := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => Real.cos (t / 2) :=
    Real.contDiff_cos.comp (contDiff_id.div_const 2)
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.sin (t / 2) :=
    Real.contDiff_sin.comp (contDiff_id.div_const 2)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_roseRadius θ).mul hc
  · exact (contDiff_roseRadius θ).mul hs
  · exact hz

/-- Two points of a rose with an odd number of nodes coincide exactly when they have the same
height and either their parameters are the same point of the circle or both are nodes. -/
theorem rose_eq_iff {θ : ι → ℝ} (hodd : Odd (Fintype.card ι)) {z : ℝ → ℝ}
    (hz : ∀ t, z (t + 2 * Real.pi) = z t) {s t : ℝ} :
    rose θ z s = rose θ z t ↔
      z s = z t ∧ (SamePt s t ∨ (roseRadius θ s = 0 ∧ roseRadius θ t = 0)) := by
  constructor
  · intro h
    have h0 : roseRadius θ s * Real.cos (s / 2) = roseRadius θ t * Real.cos (t / 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 : roseRadius θ s * Real.sin (s / 2) = roseRadius θ t * Real.sin (t / 2) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 : z s = z t := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    refine ⟨h2, ?_⟩
    by_cases hs : roseRadius θ s = 0
    · right
      refine ⟨hs, ?_⟩
      rw [hs, zero_mul] at h0 h1
      have h3 := Real.sin_sq_add_cos_sq (t / 2)
      have h4 : roseRadius θ t * (Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2) = 0 := by
        linear_combination -Real.sin (t / 2) * h1 - Real.cos (t / 2) * h0
      rwa [h3, mul_one] at h4
    · left
      have h3 : roseRadius θ s * Real.sin ((s - t) / 2) = 0 := by
        have h4 : (s - t) / 2 = s / 2 - t / 2 := by ring
        rw [h4, Real.sin_sub]
        linear_combination Real.cos (t / 2) * h1 - Real.sin (t / 2) * h0
      exact sin_half_sub_eq_zero_iff.1 ((mul_eq_zero.1 h3).resolve_left hs)
  · rintro ⟨h2, h | ⟨hs, ht⟩⟩
    · exact h.apply_eq (rose_periodic hodd hz)
    · unfold rose
      rw [hs, ht, h2]
      simp

/-- The velocity of a rose. -/
theorem hasDerivAt_rose (θ : ι → ℝ) {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) (t : ℝ) :
    HasDerivAt (rose θ z)
      !₂[deriv (roseRadius θ) t * Real.cos (t / 2) +
          roseRadius θ t * (-Real.sin (t / 2) * (1 / 2)),
        deriv (roseRadius θ) t * Real.sin (t / 2) + roseRadius θ t * (Real.cos (t / 2) * (1 / 2)),
        deriv z t] t := by
  have hr : HasDerivAt (roseRadius θ) (deriv (roseRadius θ) t) t :=
    ((contDiff_roseRadius θ).differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hc : HasDerivAt (fun s : ℝ => Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t :=
    (Real.hasDerivAt_cos _).comp t h2
  have hs : HasDerivAt (fun s : ℝ => Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
    (Real.hasDerivAt_sin _).comp t h2
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hr.mul hc
  · exact hr.mul hs
  · exact (hz.differentiable (by simp) t).hasDerivAt

/-- A rose with distinct nodes is an immersed curve. -/
theorem deriv_rose_ne_zero {θ : ι → ℝ} (hθ : ∀ x y, SamePt (θ x) (θ y) → x = y) {z : ℝ → ℝ}
    (hz : ContDiff ℝ ∞ z) (t : ℝ) : deriv (rose θ z) t ≠ 0 := by
  rw [(hasDerivAt_rose θ hz t).deriv]
  intro h
  have h0 : deriv (roseRadius θ) t * Real.cos (t / 2) +
      roseRadius θ t * (-Real.sin (t / 2) * (1 / 2)) = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : deriv (roseRadius θ) t * Real.sin (t / 2) +
      roseRadius θ t * (Real.cos (t / 2) * (1 / 2)) = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h3 := Real.sin_sq_add_cos_sq (t / 2)
  have hr : roseRadius θ t * (Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2) = 0 := by
    linear_combination 2 * Real.cos (t / 2) * h1 - 2 * Real.sin (t / 2) * h0
  have hr' : deriv (roseRadius θ) t * (Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2) = 0 := by
    linear_combination Real.sin (t / 2) * h1 + Real.cos (t / 2) * h0
  rw [h3, mul_one] at hr hr'
  exact deriv_roseRadius_ne_zero hθ hr hr'

/-- The velocities of a rose with distinct nodes at two different nodes are linearly
independent. -/
theorem linearIndependent_deriv_rose {θ : ι → ℝ} (hθ : ∀ x y, SamePt (θ x) (θ y) → x = y)
    {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) {p q : ℝ} (hp : roseRadius θ p = 0)
    (hq : roseRadius θ q = 0) (hpq : ¬ SamePt p q) :
    LinearIndependent ℝ ![deriv (rose θ z) p, deriv (rose θ z) q] := by
  rw [(hasDerivAt_rose θ hz p).deriv, (hasDerivAt_rose θ hz q).deriv, hp, hq,
    LinearIndependent.pair_iff]
  intro α β h
  have h0 : α * (deriv (roseRadius θ) p * Real.cos (p / 2)) +
      β * (deriv (roseRadius θ) q * Real.cos (q / 2)) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simpa using this
  have h1 : α * (deriv (roseRadius θ) p * Real.sin (p / 2)) +
      β * (deriv (roseRadius θ) q * Real.sin (q / 2)) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simpa using this
  have hsin : Real.sin ((p - q) / 2) ≠ 0 := fun h => hpq (sin_half_sub_eq_zero_iff.1 h)
  have e : (p - q) / 2 = p / 2 - q / 2 := by ring
  rw [e, Real.sin_sub] at hsin
  have hα : α * (deriv (roseRadius θ) p *
      (Real.sin (p / 2) * Real.cos (q / 2) - Real.cos (p / 2) * Real.sin (q / 2))) = 0 := by
    linear_combination Real.cos (q / 2) * h1 - Real.sin (q / 2) * h0
  have hβ : β * (deriv (roseRadius θ) q *
      (Real.sin (p / 2) * Real.cos (q / 2) - Real.cos (p / 2) * Real.sin (q / 2))) = 0 := by
    linear_combination Real.sin (p / 2) * h0 - Real.cos (p / 2) * h1
  exact ⟨(mul_eq_zero.1 hα).resolve_right
      (mul_ne_zero (deriv_roseRadius_ne_zero hθ hp) hsin),
    (mul_eq_zero.1 hβ).resolve_right (mul_ne_zero (deriv_roseRadius_ne_zero hθ hq) hsin)⟩

/-- Every configuration of `2k` distinct points of the circle is the configuration of the
parameters of the double points of a singular curve: the rose whose nodes are the given points and
one more, with a height function that takes the same value at two nodes exactly when they are the
two ends of one chord. -/
theorem exists_isSingCurve {k : ℕ} {a b : Fin k → ℝ} (hab : IsChordParams a b) :
    ∃ κ : ℝ → EuclideanSpace ℝ (Fin 3), IsSingCurve κ a b := by
  classical
  obtain ⟨c, hc⟩ := exists_not_samePt (Finset.univ.image a ∪ Finset.univ.image b)
  have hca : ∀ j, ¬ SamePt c (a j) := fun j => hc _ (by simp)
  have hcb : ∀ j, ¬ SamePt c (b j) := fun j => hc _ (by simp)
  let θ : Fin k ⊕ Fin k ⊕ Unit → ℝ := Sum.elim a (Sum.elim b fun _ => c)
  have hθ : ∀ x y, SamePt (θ x) (θ y) → x = y := by
    rintro (x | x | x) (y | y | y) h
    · exact congrArg Sum.inl (hab.1 x y h)
    · exact absurd h (hab.2.2 x y)
    · exact absurd h.symm (hca x)
    · exact absurd h.symm (hab.2.2 y x)
    · exact congrArg (fun j => Sum.inr (Sum.inl j)) (hab.2.1 x y h)
    · exact absurd h.symm (hcb x)
    · exact absurd h (hca y)
    · exact absurd h (hcb y)
    · rfl
  obtain ⟨β, hβ1, hβ2, hβ3, hβ4⟩ := exists_bumps θ hθ
  let lev : Fin k ⊕ Fin k ⊕ Unit → ℝ :=
    Sum.elim (fun j => (j : ℝ) + 1) (Sum.elim (fun j => (j : ℝ) + 1) fun _ => 0)
  let z : ℝ → ℝ := fun t => ∑ x, lev x * β x t
  have hzs : ContDiff ℝ ∞ z := ContDiff.sum fun x _ => contDiff_const.mul (hβ1 x)
  have hzp : ∀ t, z (t + 2 * Real.pi) = z t := fun t =>
    Finset.sum_congr rfl fun x _ => by rw [hβ2]
  have hzθ : ∀ y, z (θ y) = lev y := by
    intro y
    show ∑ x, lev x * β x (θ y) = lev y
    rw [Finset.sum_eq_single y]
    · rw [hβ3, mul_one]
    · intro x _ hxy
      rw [hβ4 x y hxy, mul_zero]
    · simp
  have hodd : Odd (Fintype.card (Fin k ⊕ Fin k ⊕ Unit)) := ⟨k, by simp; ring⟩
  have hcast : ∀ x y : Fin k, (x : ℝ) + 1 = (y : ℝ) + 1 → x = y := fun x y h =>
    Fin.ext (by exact_mod_cast add_right_cancel h)
  have hpos : ∀ x : Fin k, (x : ℝ) + 1 ≠ 0 := fun x => by positivity
  refine ⟨rose θ z, contDiff_rose θ hzs, deriv_rose_ne_zero hθ hzs, fun s t => ?_, fun j => ?_⟩
  · rw [rose_eq_iff hodd hzp]
    constructor
    · rintro ⟨h, h' | ⟨hs, ht⟩⟩
      · exact Or.inl h'
      · obtain ⟨x, hx⟩ := roseRadius_eq_zero_iff.1 hs
        obtain ⟨y, hy⟩ := roseRadius_eq_zero_iff.1 ht
        have hlev : lev x = lev y := by
          rw [← hzθ x, ← hzθ y, ← hx.apply_eq hzp, ← hy.apply_eq hzp]
          exact h
        rcases x with x | x | x <;> rcases y with y | y | y
        · obtain rfl := hcast x y hlev
          exact Or.inl (hx.trans hy.symm)
        · obtain rfl := hcast x y hlev
          exact Or.inr ⟨x, Or.inl ⟨hx, hy⟩⟩
        · exact absurd hlev (hpos x)
        · obtain rfl := hcast x y hlev
          exact Or.inr ⟨x, Or.inr ⟨hx, hy⟩⟩
        · obtain rfl := hcast x y hlev
          exact Or.inl (hx.trans hy.symm)
        · exact absurd hlev (hpos x)
        · exact absurd hlev.symm (hpos y)
        · exact absurd hlev.symm (hpos y)
        · exact Or.inl (hx.trans hy.symm)
    · rintro (h | ⟨j, h | h⟩)
      · exact ⟨h.apply_eq hzp, Or.inl h⟩
      · refine ⟨?_, Or.inr ⟨roseRadius_eq_zero_iff.2 ⟨Sum.inl j, h.1⟩,
          roseRadius_eq_zero_iff.2 ⟨Sum.inr (Sum.inl j), h.2⟩⟩⟩
        rw [h.1.apply_eq hzp, h.2.apply_eq hzp]
        exact (hzθ (Sum.inl j)).trans (hzθ (Sum.inr (Sum.inl j))).symm
      · refine ⟨?_, Or.inr ⟨roseRadius_eq_zero_iff.2 ⟨Sum.inr (Sum.inl j), h.1⟩,
          roseRadius_eq_zero_iff.2 ⟨Sum.inl j, h.2⟩⟩⟩
        rw [h.1.apply_eq hzp, h.2.apply_eq hzp]
        exact (hzθ (Sum.inr (Sum.inl j))).trans (hzθ (Sum.inl j)).symm
  · exact linearIndependent_deriv_rose hθ hzs
      (roseRadius_eq_zero_iff.2 ⟨Sum.inl j, SamePt.refl _⟩)
      (roseRadius_eq_zero_iff.2 ⟨Sum.inr (Sum.inl j), SamePt.refl _⟩) (hab.2.2 j j)

end Vassiliev
