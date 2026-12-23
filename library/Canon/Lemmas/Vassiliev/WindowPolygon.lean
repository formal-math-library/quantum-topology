/-
Polygons inscribed in a singular curve in normal form: rates on the windows.
-/
import Canon.Lemmas.Knot.PolyPath
import Canon.Lemmas.PLAlexander.Plane
import Canon.Lemmas.Vassiliev.NormalForm

/-!
# Inscribed polygons on the windows of a curve

A curve with windows (`Vassiliev.IsWindowed`) has, around each of the two parameters of every
double point, a window of parameters on which its velocity lies in a cone: one of two horizontal
covectors grows at a rate close to `1` and the other one changes slowly.  This file shows that
the polygons through slightly perturbed samples of such a curve inherit these properties
(`Vassiliev.IsWindowed.exists_polyPath_window`): for fine meshes and small perturbations the
polygon is horizontally close to the curve, on slightly smaller windows its coordinates with
respect to the two covectors have rates in `[3/4, 5/4]` and at most `1/4`, and the edges that
start in the windows run counterclockwise about the vertical axis.

The increment of a covector over an edge of the polygon is the increment along the curve, which
is controlled by the mean value inequality, plus the perturbation of the two end points; the
rates over a window follow from the rates over the edges since the polygon is continuous.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-! ### Linear functionals -/

/-- The horizontal inner product with a vector, as a continuous linear functional. -/
private noncomputable def dot2L (c : R3) : R3 →L[ℝ] ℝ :=
  c 0 • EuclideanSpace.proj 0 + c 1 • EuclideanSpace.proj 1

/-- The functional `dot2L c` is the horizontal inner product with `c`. -/
private theorem dot2L_apply (c p : R3) : dot2L c p = dot2 c p := by
  simp [dot2L, dot2]

/-- The signed area with a vector, as a continuous linear functional. -/
private noncomputable def cross2L (p : R3) : R3 →L[ℝ] ℝ :=
  p 0 • EuclideanSpace.proj 1 - p 1 • EuclideanSpace.proj 0

/-- The functional `cross2L p` is the signed area with `p`. -/
private theorem cross2L_apply (p q : R3) : cross2L p q = cross2 p q := by
  simp [cross2L, cross2]

/-- A coordinate of a point of `ℝ³` is bounded by its norm. -/
private theorem abs_apply_le_norm (p : R3) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  have := PiLp.norm_apply_le p i
  simpa using this

/-! ### Rates -/

/-- A function whose derivative is at least `m` on an interval grows at rate at least `m` over
the interval. -/
private theorem mul_sub_le_sub_of_le_deriv {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    {u w m : ℝ} (huw : u ≤ w) (h : ∀ t, u ≤ t → t ≤ w → m ≤ f' t) :
    m * (w - u) ≤ f w - f u := by
  refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc u w)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt) (fun t ht => ?_) u
    ⟨le_rfl, huw⟩ w ⟨huw, le_rfl⟩ huw
  rw [interior_Icc] at ht
  rw [(hf t).deriv]
  exact h t ht.1.le ht.2.le

/-- A linear functional whose values on the velocities of a curve are at least `m` on an
interval grows along the curve at rate at least `m` over the interval. -/
private theorem mul_sub_le_clm_sub {κ : ℝ → R3} (hκ : Differentiable ℝ κ) (ℓ : R3 →L[ℝ] ℝ)
    {u w m : ℝ} (huw : u ≤ w) (h : ∀ t, u ≤ t → t ≤ w → m ≤ ℓ (deriv κ t)) :
    m * (w - u) ≤ ℓ (κ w) - ℓ (κ u) :=
  mul_sub_le_sub_of_le_deriv (f := fun τ => ℓ (κ τ)) (f' := fun t => ℓ (deriv κ t))
    (fun t => ℓ.hasFDerivAt.comp_hasDerivAt t (hκ t).hasDerivAt) huw h

/-- A linear functional whose values on the velocities of a curve lie between `m` and `M` on an
interval changes along the curve at a rate between `m` and `M` over the interval. -/
private theorem clm_sub_mem {κ : ℝ → R3} (hκ : Differentiable ℝ κ) (ℓ : R3 →L[ℝ] ℝ)
    {u w m M : ℝ} (huw : u ≤ w)
    (h : ∀ t, u ≤ t → t ≤ w → m ≤ ℓ (deriv κ t) ∧ ℓ (deriv κ t) ≤ M) :
    m * (w - u) ≤ ℓ (κ w) - ℓ (κ u) ∧ ℓ (κ w) - ℓ (κ u) ≤ M * (w - u) := by
  refine ⟨mul_sub_le_clm_sub hκ ℓ huw fun t h1 h2 => (h t h1 h2).1, ?_⟩
  have h2 := mul_sub_le_clm_sub hκ (-ℓ) (m := -M) huw fun t h1 h2 => by
    rw [neg_apply]
    exact neg_le_neg (h t h1 h2).2
  rw [neg_apply, neg_apply] at h2
  linarith

/-- A continuous function that, from every point of an interval, grows at rate at least `m` for
a short while grows at rate at least `m` over the whole interval. -/
private theorem mul_sub_le_sub_of_local {φ : ℝ → ℝ} (hφ : Continuous φ) {m lo hi : ℝ}
    (hloc : ∀ x, lo ≤ x → x < hi → ∃ r, 0 < r ∧ ∀ y, x ≤ y → y ≤ x + r →
      m * (y - x) ≤ φ y - φ x) {a b : ℝ} (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    m * (b - a) ≤ φ b - φ a := by
  have hψ : Continuous fun t => φ t - m * t := hφ.sub (continuous_const.mul continuous_id)
  have hsub : Set.Icc a b ⊆ {y | φ a - m * a ≤ φ y - m * y} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · exact (isClosed_le continuous_const hψ).inter isClosed_Icc
    · exact le_refl (φ a - m * a)
    · intro x hx y hy
      obtain ⟨r, hr, H⟩ := hloc x (ha.trans hx.2.1) (lt_of_lt_of_le hx.2.2 hb)
      have hxy : x < y := hy
      refine ⟨min y (x + r), ?_, lt_min hxy (by linarith), min_le_left _ _⟩
      have h1 := H (min y (x + r)) (le_min hxy.le (by linarith)) (min_le_right _ _)
      have hxs : φ a - m * a ≤ φ x - m * x := hx.1
      show φ a - m * a ≤ φ (min y (x + r)) - m * min y (x + r)
      linarith
  have h2 : φ a - m * a ≤ φ b - m * b := hsub ⟨hab, le_rfl⟩
  linarith

/-! ### Inscribed polygons -/

set_option maxHeartbeats 400000 in
/-- **Inscribed polygons on the windows.**  For a curve `κ` with windows and a tolerance
`ρ > 0` there are `N₁` and `ε₂ > 0` such that for all `N ≥ N₁`, all `ε' ≤ ε₂` and every sequence
of points `v j` horizontally within `ε' / N` of the points `κ (2πj/N)`: the mesh `2π/N` is at
most `η/2`; the polygon through the points `v j` is horizontally within `ρ` of `κ`; on the
window of half-width `7η/2` of `a l` its coordinate with respect to the covector `x l` grows at a
rate between `3/4` and `5/4` and its coordinate with respect to `y l` changes at a rate of at
most `1/4`, and likewise on the window of `b l` with `x l` and `y l` exchanged; and the edges
that start in these windows run counterclockwise. -/
theorem IsWindowed.exists_polyPath_window {κ : ℝ → R3} {a b : Fin k → ℝ} {up : Fin k → Bool}
    {η μ : ℝ} {x y : Fin k → R3} (hW : IsWindowed κ a b up η μ x y) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N₁ : ℕ) (ε₂ : ℝ), 0 < ε₂ ∧ ∀ N : ℕ, N₁ ≤ N → ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε₂ →
      ∀ v : ℤ → R3,
      (∀ j : ℤ, |v j 0 - κ (2 * Real.pi * j / N) 0| ≤ ε' / N ∧
        |v j 1 - κ (2 * Real.pi * j / N) 1| ≤ ε' / N) →
      0 < N ∧ 2 * Real.pi / N ≤ η / 2 ∧
      (∀ t, |polyPath N v t 0 - κ t 0| ≤ ρ ∧ |polyPath N v t 1 - κ t 1| ≤ ρ) ∧
      (∀ l s t, a l - 7 / 2 * η ≤ s → s ≤ t → t ≤ a l + 7 / 2 * η →
        3 / 4 * (t - s) ≤ dot2 (x l) (polyPath N v t) - dot2 (x l) (polyPath N v s) ∧
        dot2 (x l) (polyPath N v t) - dot2 (x l) (polyPath N v s) ≤ 5 / 4 * (t - s) ∧
        |dot2 (y l) (polyPath N v t) - dot2 (y l) (polyPath N v s)| ≤ 1 / 4 * (t - s)) ∧
      (∀ l s t, b l - 7 / 2 * η ≤ s → s ≤ t → t ≤ b l + 7 / 2 * η →
        3 / 4 * (t - s) ≤ dot2 (y l) (polyPath N v t) - dot2 (y l) (polyPath N v s) ∧
        dot2 (y l) (polyPath N v t) - dot2 (y l) (polyPath N v s) ≤ 5 / 4 * (t - s) ∧
        |dot2 (x l) (polyPath N v t) - dot2 (x l) (polyPath N v s)| ≤ 1 / 4 * (t - s)) ∧
      ∀ l (j : ℤ), (|2 * Real.pi * j / N - a l| ≤ 7 / 2 * η ∨
        |2 * Real.pi * j / N - b l| ≤ 7 / 2 * η) → 0 < cross2 (v j) (v (j + 1)) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hπ' := Real.pi_pos
  have hη := hW.eta_pos
  have hμ := hW.mu_pos
  have hκc : Continuous κ := hW.contDiff.continuous
  have hκd : Differentiable ℝ κ := hW.contDiff.differentiable (by simp)
  have hκ'c : Continuous (deriv κ) := hW.contDiff.continuous_deriv (by simp)
  have hper : Function.Periodic κ (2 * Real.pi) := hW.periodic
  have hper' : Function.Periodic (deriv κ) (2 * Real.pi) := Perturbation.periodic_deriv hper
  -- bounds for the curve and its velocity
  obtain ⟨K, hK⟩ := (hper.compact_of_continuous hπ.ne' hκc).isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := (hper'.compact_of_continuous hπ.ne' hκ'c).isBounded.exists_norm_le
  have hK' : ∀ t i, |κ t i| ≤ K := fun t i => (abs_apply_le_norm _ i).trans (hK _ ⟨t, rfl⟩)
  have hM' : ∀ t i, |deriv κ t i| ≤ M := fun t i =>
    (abs_apply_le_norm _ i).trans (hM _ ⟨t, rfl⟩)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK' 0 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0 0)
  -- uniform continuity of the curve
  obtain ⟨δ₁, hδ₁, hunif⟩ := exists_forall_norm_sub_le_of_periodic hκc hper
    (ε := min (ρ / 2) (μ / (4 * (M + 1)))) (lt_min (by positivity) (by positivity))
  have hunif' : ∀ s t i, |t - s| < δ₁ →
      |κ t i - κ s i| ≤ min (ρ / 2) (μ / (4 * (M + 1))) := fun s t i hst =>
    (abs_apply_le_norm (κ t - κ s) i).trans (hunif s t hst)
  have hωρ := min_le_left (ρ / 2) (μ / (4 * (M + 1)))
  have hωμ := min_le_right (ρ / 2) (μ / (4 * (M + 1)))
  -- a bound for the covectors
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + ∑ l, (|x l 0| + |x l 1| + |y l 0| + |y l 1|) := ⟨_, rfl⟩
  have hCsum : ∀ l, |x l 0| + |x l 1| + |y l 0| + |y l 1| ≤
      ∑ l, (|x l 0| + |x l 1| + |y l 0| + |y l 1|) := fun l =>
    Finset.single_le_sum (f := fun l => |x l 0| + |x l 1| + |y l 0| + |y l 1|)
      (fun i _ => by positivity) (Finset.mem_univ l)
  have hC1 : 1 ≤ C := by
    have : 0 ≤ ∑ l, (|x l 0| + |x l 1| + |y l 0| + |y l 1|) :=
      Finset.sum_nonneg fun l _ => by positivity
    linarith
  have hC0 : 0 < C := by linarith
  have hCx : ∀ l, |x l 0| + |x l 1| ≤ C := fun l => by
    have h1 := hCsum l
    have h2 := abs_nonneg (y l 0)
    have h3 := abs_nonneg (y l 1)
    linarith
  have hCy : ∀ l, |y l 0| + |y l 1| ≤ C := fun l => by
    have h1 := hCsum l
    have h2 := abs_nonneg (x l 0)
    have h3 := abs_nonneg (x l 1)
    linarith
  refine ⟨max ⌈4 * Real.pi / η⌉₊ ⌈2 * Real.pi / δ₁⌉₊ + 1,
    min (min (ρ / 2) 1) (min (Real.pi / (8 * C)) (μ * Real.pi / (2 * (4 * K + 2)))),
    lt_min (lt_min (by positivity) one_pos) (lt_min (by positivity) (by positivity)), ?_⟩
  intro N hN ε' hε' hε'le v hv
  have hNpos : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hhpos : 0 < 2 * Real.pi / N := div_pos hπ hN'
  have hhη : 2 * Real.pi / N ≤ η / 2 := by
    have h2 := Nat.le_ceil (4 * Real.pi / η)
    have h3 : ((⌈4 * Real.pi / η⌉₊ : ℕ) : ℝ) + 1 ≤ N := by
      have : ⌈4 * Real.pi / η⌉₊ + 1 ≤ N := by omega
      exact_mod_cast this
    have h4 : 4 * Real.pi / η ≤ N := by linarith
    rw [div_le_iff₀ hη] at h4
    rw [div_le_iff₀ hN']
    linarith
  have hhδ : 2 * Real.pi / N < δ₁ := by
    have h2 := Nat.le_ceil (2 * Real.pi / δ₁)
    have h3 : ((⌈2 * Real.pi / δ₁⌉₊ : ℕ) : ℝ) + 1 ≤ N := by
      have : ⌈2 * Real.pi / δ₁⌉₊ + 1 ≤ N := by omega
      exact_mod_cast this
    have h4 : 2 * Real.pi / δ₁ < N := by linarith
    rw [div_lt_iff₀ hδ₁] at h4
    rw [div_lt_iff₀ hN']
    linarith
  have hstep : ∀ j : ℤ, 2 * Real.pi * (j + 1) / N = 2 * Real.pi * j / N + 2 * Real.pi / N := by
    intro j
    ring
  -- the perturbation is small
  have heN0 : 0 < ε' / N := div_pos hε' hN'
  have he1 : ε' / N ≤ ε' := div_le_self hε'.le h1N
  have heρ : ε' ≤ ρ / 2 := hε'le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he1' : ε' ≤ 1 := hε'le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have heC : ε' ≤ Real.pi / (8 * C) := hε'le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heμ : ε' ≤ μ * Real.pi / (2 * (4 * K + 2)) :=
    hε'le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hPc : Continuous (polyPath N v) := (isPLPath_polyPath hNpos v).continuous hhpos
  -- the chords of the polygon inside an edge
  have hchord : ∀ (j : ℤ) (s t : ℝ), 2 * Real.pi * j / N ≤ s → s ≤ t →
      t ≤ 2 * Real.pi * (j + 1) / N →
      polyPath N v t - polyPath N v s = ((t - s) / (2 * Real.pi / N)) • (v (j + 1) - v j) := by
    intro j s t h1 h2 h3
    rw [polyPath_of_mem_Icc hNpos v j (h1.trans h2) h3,
      polyPath_of_mem_Icc hNpos v j h1 (h2.trans h3), add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    ring
  -- the increment of a covector over an edge, compared with the increment along the curve
  have hedge : ∀ (c : R3) (j : ℤ), |dot2 c (v (j + 1) - v j) -
      (dot2 c (κ (2 * Real.pi * (j + 1) / N)) - dot2 c (κ (2 * Real.pi * j / N)))| ≤
      (|c 0| + |c 1|) * (2 * (ε' / N)) := by
    intro c j
    obtain ⟨p0, p1⟩ := hv j
    obtain ⟨q0, q1⟩ := hv (j + 1)
    push_cast at q0 q1
    have e : dot2 c (v (j + 1) - v j) -
        (dot2 c (κ (2 * Real.pi * (j + 1) / N)) - dot2 c (κ (2 * Real.pi * j / N))) =
        c 0 * ((v (j + 1) 0 - κ (2 * Real.pi * (j + 1) / N) 0) -
          (v j 0 - κ (2 * Real.pi * j / N) 0)) +
        c 1 * ((v (j + 1) 1 - κ (2 * Real.pi * (j + 1) / N) 1) -
          (v j 1 - κ (2 * Real.pi * j / N) 1)) := by
      simp only [dot2, PiLp.sub_apply]
      ring
    rw [e]
    have hA : |(v (j + 1) 0 - κ (2 * Real.pi * (j + 1) / N) 0) -
        (v j 0 - κ (2 * Real.pi * j / N) 0)| ≤ 2 * (ε' / N) :=
      (abs_sub _ _).trans (by linarith)
    have hB : |(v (j + 1) 1 - κ (2 * Real.pi * (j + 1) / N) 1) -
        (v j 1 - κ (2 * Real.pi * j / N) 1)| ≤ 2 * (ε' / N) :=
      (abs_sub _ _).trans (by linarith)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
  have hpert : ∀ c : R3, |c 0| + |c 1| ≤ C →
      (|c 0| + |c 1|) * (2 * (ε' / N)) ≤ 1 / 8 * (2 * Real.pi / N) := by
    intro c hc
    have h1 : (|c 0| + |c 1|) * (2 * (ε' / N)) ≤ C * (2 * (ε' / N)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have h2 : C * ε' ≤ Real.pi / 8 := by
      have h3 := mul_le_mul_of_nonneg_left heC hC0.le
      have e : C * (Real.pi / (8 * C)) = Real.pi / 8 := by field_simp
      linarith
    have e1 : C * (2 * (ε' / N)) = 2 * (C * ε') / N := by ring
    have e2 : 1 / 8 * (2 * Real.pi / N) = 2 * (Real.pi / 8) / N := by ring
    rw [e1] at h1
    rw [e2]
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hN'.le)
  -- the rates of two covectors over an edge on which the velocity lies in their cone
  have hrate : ∀ (c d : R3) (j : ℤ), |c 0| + |c 1| ≤ C → |d 0| + |d 1| ≤ C →
      (∀ t, 2 * Real.pi * j / N ≤ t → t ≤ 2 * Real.pi * (j + 1) / N →
        |dot2 c (deriv κ t) - 1| ≤ 1 / 8 ∧ |dot2 d (deriv κ t)| ≤ 1 / 8) →
      3 / 4 * (2 * Real.pi / N) ≤ dot2 c (v (j + 1) - v j) ∧
        dot2 c (v (j + 1) - v j) ≤ 5 / 4 * (2 * Real.pi / N) ∧
        |dot2 d (v (j + 1) - v j)| ≤ 1 / 4 * (2 * Real.pi / N) := by
    intro c d j hc hd hcone
    have hw : 2 * Real.pi * j / N ≤ 2 * Real.pi * (j + 1) / N := by
      rw [hstep]
      linarith
    have hlen : 2 * Real.pi * (j + 1) / N - 2 * Real.pi * j / N = 2 * Real.pi / N := by
      rw [hstep]
      ring
    have h1 := clm_sub_mem hκd (dot2L c) (m := 7 / 8) (M := 9 / 8) hw (fun t ht1 ht2 => by
      rw [dot2L_apply]
      have h := abs_le.1 (hcone t ht1 ht2).1
      exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    have h2 := clm_sub_mem hκd (dot2L d) (m := -(1 / 8)) (M := 1 / 8) hw (fun t ht1 ht2 => by
      rw [dot2L_apply]
      exact abs_le.1 (hcone t ht1 ht2).2)
    rw [dot2L_apply, dot2L_apply, hlen] at h1 h2
    have h3 := abs_le.1 ((hedge c j).trans (hpert c hc))
    have h4 := abs_le.1 ((hedge d j).trans (hpert d hd))
    exact ⟨by linarith [h1.1, h3.1], by linarith [h1.2, h3.2],
      abs_le.2 ⟨by linarith [h2.1, h4.1], by linarith [h2.2, h4.2]⟩⟩
  -- the rates of two covectors over a window on which the velocity lies in their cone
  have hwin : ∀ (c d : R3) (z : ℝ), |c 0| + |c 1| ≤ C → |d 0| + |d 1| ≤ C →
      (∀ t, |t - z| ≤ 4 * η →
        |dot2 c (deriv κ t) - 1| ≤ 1 / 8 ∧ |dot2 d (deriv κ t)| ≤ 1 / 8) →
      ∀ s t, z - 7 / 2 * η ≤ s → s ≤ t → t ≤ z + 7 / 2 * η →
        3 / 4 * (t - s) ≤ dot2 c (polyPath N v t) - dot2 c (polyPath N v s) ∧
        dot2 c (polyPath N v t) - dot2 c (polyPath N v s) ≤ 5 / 4 * (t - s) ∧
        |dot2 d (polyPath N v t) - dot2 d (polyPath N v s)| ≤ 1 / 4 * (t - s) := by
    intro c d z hc hd hcone s t hs hst ht
    have hloc : ∀ x, z - 7 / 2 * η ≤ x → x < z + 7 / 2 * η → ∃ r, 0 < r ∧
        ∀ y, x ≤ y → y ≤ x + r →
        3 / 4 * (y - x) ≤ dot2 c (polyPath N v y) - dot2 c (polyPath N v x) ∧
        dot2 c (polyPath N v y) - dot2 c (polyPath N v x) ≤ 5 / 4 * (y - x) ∧
        |dot2 d (polyPath N v y) - dot2 d (polyPath N v x)| ≤ 1 / 4 * (y - x) := by
      intro x hx1 hx2
      obtain ⟨j, hj1, hj2⟩ := exists_vertex_le_lt hNpos x
      have hj2' := hj2
      rw [hstep] at hj2'
      refine ⟨2 * Real.pi * (j + 1) / N - x, by linarith, fun y hxy hy => ?_⟩
      have hy' : y ≤ 2 * Real.pi * (j + 1) / N := by linarith
      obtain ⟨r1, r2, r3⟩ := hrate c d j hc hd (fun τ hτ1 hτ2 => hcone τ (abs_le.2 ⟨by linarith, by
        rw [hstep] at hτ2
        linarith⟩))
      have hch := hchord j x y hj1 hxy hy'
      have hfr : 0 ≤ (y - x) / (2 * Real.pi / N) := div_nonneg (by linarith) hhpos.le
      have ec : dot2 c (polyPath N v y) - dot2 c (polyPath N v x) =
          (y - x) / (2 * Real.pi / N) * dot2 c (v (j + 1) - v j) := by
        rw [← dot2L_apply, ← dot2L_apply, ← map_sub, hch, map_smul, smul_eq_mul, dot2L_apply]
      have ed : dot2 d (polyPath N v y) - dot2 d (polyPath N v x) =
          (y - x) / (2 * Real.pi / N) * dot2 d (v (j + 1) - v j) := by
        rw [← dot2L_apply, ← dot2L_apply, ← map_sub, hch, map_smul, smul_eq_mul, dot2L_apply]
      have ey : ∀ r : ℝ, r * (y - x) = (y - x) / (2 * Real.pi / N) * (r * (2 * Real.pi / N)) := by
        intro r
        field_simp
      rw [ec, ed]
      refine ⟨?_, ?_, ?_⟩
      · rw [ey]
        exact mul_le_mul_of_nonneg_left r1 hfr
      · rw [ey]
        exact mul_le_mul_of_nonneg_left r2 hfr
      · rw [abs_mul, abs_of_nonneg hfr, ey]
        exact mul_le_mul_of_nonneg_left r3 hfr
    have hcc : Continuous fun τ => dot2 c (polyPath N v τ) := by
      have e : (fun τ => dot2 c (polyPath N v τ)) = fun τ => dot2L c (polyPath N v τ) :=
        funext fun τ => (dot2L_apply _ _).symm
      rw [e]
      exact (dot2L c).continuous.comp hPc
    have hdc : Continuous fun τ => dot2 d (polyPath N v τ) := by
      have e : (fun τ => dot2 d (polyPath N v τ)) = fun τ => dot2L d (polyPath N v τ) :=
        funext fun τ => (dot2L_apply _ _).symm
      rw [e]
      exact (dot2L d).continuous.comp hPc
    refine ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩⟩
    · exact mul_sub_le_sub_of_local hcc (fun x hx1 hx2 => by
        obtain ⟨r, hr, H⟩ := hloc x hx1 hx2
        exact ⟨r, hr, fun y h1 h2 => (H y h1 h2).1⟩) hs hst ht
    · have h := mul_sub_le_sub_of_local (φ := fun τ => -dot2 c (polyPath N v τ)) hcc.neg
        (m := -(5 / 4)) (fun x hx1 hx2 => by
          obtain ⟨r, hr, H⟩ := hloc x hx1 hx2
          exact ⟨r, hr, fun y h1 h2 => by
            have h3 := (H y h1 h2).2.1
            linarith⟩) hs hst ht
      linarith
    · have h := mul_sub_le_sub_of_local hdc (m := -(1 / 4)) (fun x hx1 hx2 => by
        obtain ⟨r, hr, H⟩ := hloc x hx1 hx2
        exact ⟨r, hr, fun y h1 h2 => by
          have h3 := abs_le.1 (H y h1 h2).2.2
          linarith [h3.1]⟩) hs hst ht
      linarith
    · have h := mul_sub_le_sub_of_local (φ := fun τ => -dot2 d (polyPath N v τ)) hdc.neg
        (m := -(1 / 4)) (fun x hx1 hx2 => by
          obtain ⟨r, hr, H⟩ := hloc x hx1 hx2
          exact ⟨r, hr, fun y h1 h2 => by
            have h3 := abs_le.1 (H y h1 h2).2.2
            linarith [h3.2]⟩) hs hst ht
      linarith
  -- the polygon is close to the curve
  have hclose : ∀ t, |polyPath N v t 0 - κ t 0| ≤ ρ ∧ |polyPath N v t 1 - κ t 1| ≤ ρ := by
    intro t
    obtain ⟨j, hj1, hj2⟩ := exists_vertex_le_lt hNpos t
    have hj2' := hj2
    rw [hstep] at hj2'
    obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (t - 2 * Real.pi * j / N) / (2 * Real.pi / N) :=
      ⟨_, rfl⟩
    have hl0 : 0 ≤ lam := hlam ▸ div_nonneg (by linarith) hhpos.le
    have hl1 : lam ≤ 1 := by
      rw [hlam, div_le_one hhpos]
      linarith
    have key : ∀ i : Fin 3, |v j i - κ (2 * Real.pi * j / N) i| ≤ ε' / N →
        |v (j + 1) i - κ (2 * Real.pi * (j + 1) / N) i| ≤ ε' / N →
        |polyPath N v t i - κ t i| ≤ ρ := by
      intro i hv1 hv2
      have hu1 := hunif' t (2 * Real.pi * j / N) i (by
        rw [abs_lt]
        constructor <;> linarith)
      have hu2 := hunif' t (2 * Real.pi * (j + 1) / N) i (by
        rw [abs_lt, hstep]
        constructor <;> linarith)
      have g1 : |v j i - κ t i| ≤ ρ := by
        have h := abs_sub_le (v j i) (κ (2 * Real.pi * j / N) i) (κ t i)
        linarith
      have g2 : |v (j + 1) i - κ t i| ≤ ρ := by
        have h := abs_sub_le (v (j + 1) i) (κ (2 * Real.pi * (j + 1) / N) i) (κ t i)
        linarith
      have e : polyPath N v t i - κ t i =
          (1 - lam) * (v j i - κ t i) + lam * (v (j + 1) i - κ t i) := by
        rw [polyPath_of_mem_Icc hNpos v j hj1 hj2.le, ← hlam]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hl1), abs_of_nonneg hl0]
      have h3 := mul_le_mul_of_nonneg_left g1 (sub_nonneg.2 hl1)
      have h4 := mul_le_mul_of_nonneg_left g2 hl0
      have e' : (1 - lam) * ρ + lam * ρ = ρ := by ring
      linarith
    have hvj := hv j
    have hvj1 := hv (j + 1)
    push_cast at hvj1
    exact ⟨key 0 hvj.1 hvj1.1, key 1 hvj.2 hvj1.2⟩
  -- the edges that start in a window run counterclockwise
  have hcross : ∀ z : ℝ, (∀ t, |t - z| ≤ 4 * η → μ ≤ cross2 (κ t) (deriv κ t)) →
      ∀ j : ℤ, |2 * Real.pi * j / N - z| ≤ 7 / 2 * η → 0 < cross2 (v j) (v (j + 1)) := by
    intro z hpos j hj
    rw [abs_le] at hj
    obtain ⟨p, hp⟩ : ∃ p, p = κ (2 * Real.pi * j / N) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = κ (2 * Real.pi * (j + 1) / N) := ⟨_, rfl⟩
    have hw : 2 * Real.pi * j / N ≤ 2 * Real.pi * (j + 1) / N := by
      rw [hstep]
      linarith
    have hlen : 2 * Real.pi * (j + 1) / N - 2 * Real.pi * j / N = 2 * Real.pi / N := by
      rw [hstep]
      ring
    have hder : ∀ τ, 2 * Real.pi * j / N ≤ τ → τ ≤ 2 * Real.pi * (j + 1) / N →
        μ / 2 ≤ cross2L p (deriv κ τ) := by
      intro τ h1 h2
      rw [cross2L_apply]
      have h2' := h2
      rw [hstep] at h2'
      have hμτ := hpos τ (abs_le.2 ⟨by linarith, by linarith⟩)
      have hnear : |τ - 2 * Real.pi * j / N| < δ₁ := by
        rw [abs_lt]
        constructor <;> linarith
      have hd0 := hunif' (2 * Real.pi * j / N) τ 0 hnear
      have hd1 := hunif' (2 * Real.pi * j / N) τ 1 hnear
      rw [← hp] at hd0 hd1
      have e : cross2 p (deriv κ τ) = cross2 (κ τ) (deriv κ τ) -
          ((κ τ 0 - p 0) * deriv κ τ 1 - (κ τ 1 - p 1) * deriv κ τ 0) := by
        simp only [cross2]
        ring
      have b3 : μ / (4 * (M + 1)) * M ≤ μ / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      have b1 : |(κ τ 0 - p 0) * deriv κ τ 1| ≤ μ / (4 * (M + 1)) * M := by
        rw [abs_mul]
        exact mul_le_mul (hd0.trans hωμ) (hM' τ 1) (abs_nonneg _) (by positivity)
      have b2 : |(κ τ 1 - p 1) * deriv κ τ 0| ≤ μ / (4 * (M + 1)) * M := by
        rw [abs_mul]
        exact mul_le_mul (hd1.trans hωμ) (hM' τ 0) (abs_nonneg _) (by positivity)
      have c1 := abs_le.1 b1
      have c2 := abs_le.1 b2
      rw [e]
      linarith [c1.1, c1.2, c2.1, c2.2]
    have hinc := mul_sub_le_clm_sub hκd (cross2L p) hw hder
    have hpp : cross2 p p = 0 := by
      simp only [cross2]
      ring
    rw [cross2L_apply, cross2L_apply, hlen, ← hp, ← hq, hpp, sub_zero] at hinc
    obtain ⟨p0, p1⟩ := hv j
    obtain ⟨q0, q1⟩ := hv (j + 1)
    push_cast at q0 q1
    rw [← hp] at p0 p1
    rw [← hq] at q0 q1
    have e : cross2 (v j) (v (j + 1)) = cross2 p q +
        (p 0 * (v (j + 1) 1 - q 1) - p 1 * (v (j + 1) 0 - q 0)) +
        ((v j 0 - p 0) * q 1 - (v j 1 - p 1) * q 0) +
        ((v j 0 - p 0) * (v (j + 1) 1 - q 1) - (v j 1 - p 1) * (v (j + 1) 0 - q 0)) := by
      simp only [cross2]
      ring
    have dle : ε' / N ≤ 1 := he1.trans he1'
    have hKp : ∀ i, |p i| ≤ K := fun i => hp ▸ hK' _ i
    have hKq : ∀ i, |q i| ≤ K := fun i => hq ▸ hK' _ i
    have t1 : |p 0 * (v (j + 1) 1 - q 1)| ≤ K * (ε' / N) := by
      rw [abs_mul]
      exact mul_le_mul (hKp 0) q1 (abs_nonneg _) hK0
    have t2 : |p 1 * (v (j + 1) 0 - q 0)| ≤ K * (ε' / N) := by
      rw [abs_mul]
      exact mul_le_mul (hKp 1) q0 (abs_nonneg _) hK0
    have t3 : |(v j 0 - p 0) * q 1| ≤ ε' / N * K := by
      rw [abs_mul]
      exact mul_le_mul p0 (hKq 1) (abs_nonneg _) heN0.le
    have t4 : |(v j 1 - p 1) * q 0| ≤ ε' / N * K := by
      rw [abs_mul]
      exact mul_le_mul p1 (hKq 0) (abs_nonneg _) heN0.le
    have t5 : |(v j 0 - p 0) * (v (j + 1) 1 - q 1)| ≤ ε' / N * 1 := by
      rw [abs_mul]
      exact mul_le_mul p0 (q1.trans dle) (abs_nonneg _) heN0.le
    have t6 : |(v j 1 - p 1) * (v (j + 1) 0 - q 0)| ≤ ε' / N * 1 := by
      rw [abs_mul]
      exact mul_le_mul p1 (q0.trans dle) (abs_nonneg _) heN0.le
    have hsmall : (4 * K + 2) * (ε' / N) ≤ μ * Real.pi / 2 / N := by
      have h1 : (4 * K + 2) * ε' ≤ μ * Real.pi / 2 := by
        have h2 := mul_le_mul_of_nonneg_left heμ (by positivity : (0 : ℝ) ≤ 4 * K + 2)
        have e' : (4 * K + 2) * (μ * Real.pi / (2 * (4 * K + 2))) = μ * Real.pi / 2 := by
          field_simp
        linarith
      have e'' : (4 * K + 2) * (ε' / N) = (4 * K + 2) * ε' / N := by ring
      rw [e'']
      exact div_le_div_of_nonneg_right h1 hN'.le
    have hbig : μ / 2 * (2 * Real.pi / N) = 2 * (μ * Real.pi / 2 / N) := by ring
    have hpos' : 0 < μ * Real.pi / 2 / N := by positivity
    have c1 := abs_le.1 t1
    have c2 := abs_le.1 t2
    have c3 := abs_le.1 t3
    have c4 := abs_le.1 t4
    have c5 := abs_le.1 t5
    have c6 := abs_le.1 t6
    rw [e]
    linarith [c1.1, c2.2, c3.1, c4.2, c5.1, c6.2]
  refine ⟨hNpos, hhη, hclose,
    fun l s t hs hst ht =>
      hwin (x l) (y l) (a l) (hCx l) (hCy l) (hW.cone_a l) s t hs hst ht,
    fun l s t hs hst ht =>
      hwin (y l) (x l) (b l) (hCy l) (hCx l) (hW.cone_b l) s t hs hst ht,
    fun l j hj => ?_⟩
  rcases hj with hj | hj
  · exact hcross (a l) (hW.pos_a l) j hj
  · exact hcross (b l) (hW.pos_b l) j hj

end Vassiliev
