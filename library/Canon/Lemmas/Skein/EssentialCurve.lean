/-
The upright band over a simple closed curve which advances by one period is, up to twists of the
framing, the upright band over a straight line.
-/
import Canon.Lemmas.Skein.PlanarLift
import Canon.Lemmas.Skein.Sawtooth
import Canon.Lemmas.Skein.AxisTwist
import Canon.Lemmas.Skein.GridCoreFamily

/-!
# Essential curves are straight lines, up to the framing

Let `π : ℝ³ → M` be an orientation-preserving map whose fibres are the cosets of the lattice
`ℤ² × 0`, and `s ↦ (x s, y s)` a lifted simple closed curve advancing by `(1, 0)` in one turn.
The curve `(x, y, 0)` is joined to the first coordinate axis by five families of cores:

1. the plane of the curve is turned about the first axis into the wall `y = 0`:
   `(x, y cos θ, y sin θ)`; the third coordinate recovers `y`;
2. in the wall the shear `(x, 0, y - u cos (2π (x - x s₀)))` gives the height one nondegenerate
   lowest point;
3. the curve is pushed off the wall by the sawtooth: `(x, u κ g, h)`;
4. the plane curve `(κ g, h)` being embedded, the first coordinate is free and is straightened:
   `((1 - u) x + u s, κ g, h)`;
5. the first coordinate being injective modulo `1`, the other two are free and are contracted:
   `(s, (1 - u) κ g, (1 - u) h)`.

Each family is checked in coordinates by `Skein.isCoreFamily_gridLattice`.

## Main results

* `Skein.IsPlanarLift.eq_axis_of_forall_isCoreFamily`: what is the same at both ends of every
  family of cores is the same for the lifted curve and for the first axis.
* `Skein.IsPlanarLift.coreKnotSpan_eq_axis`: the framed knots along the lifted curve and along the
  first axis span the same submodule of the skein module.
* `Skein.IsPlanarLift.mk_mem_span_axis`: the class of the upright band over the curve is a
  multiple of the class of the upright band over the first axis.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- Two numbers differing by an integer have the same value of `cos (2π (· - x₀))`. -/
theorem cos_two_pi_mul_sub_eq_of_sub_eq_intCast {a a' : ℝ} {m : ℤ} (h : a - a' = m) (x₀ : ℝ) :
    Real.cos (2 * Real.pi * (a - x₀)) = Real.cos (2 * Real.pi * (a' - x₀)) := by
  have h' : 2 * Real.pi * (a - x₀) = 2 * Real.pi * (a' - x₀) + m * (2 * Real.pi) := by
    rw [← h]
    ring
  rw [h', Real.cos_add_int_mul_two_pi]

section Families

variable {x y : ℝ → ℝ}

/-- The derivative of the sheared height `s ↦ y s - u cos (2π (x s - x₀))`. -/
theorem hasDerivAt_sub_mul_cos (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (u x₀ s : ℝ) :
    HasDerivAt (fun s => y s - u * Real.cos (2 * Real.pi * (x s - x₀)))
      (deriv y s - u * (-Real.sin (2 * Real.pi * (x s - x₀)) * (2 * Real.pi * deriv x s))) s := by
  have hxs : HasDerivAt x (deriv x s) s :=
    (hx.differentiable (by simp)).differentiableAt.hasDerivAt
  have hys : HasDerivAt y (deriv y s) s :=
    (hy.differentiable (by simp)).differentiableAt.hasDerivAt
  exact hys.sub ((((hxs.sub_const x₀).const_mul (2 * Real.pi)).cos).const_mul u)

/-- The first family: the plane of a lifted curve advancing by `(1, 0)` is turned about the
first axis, from the floor to the wall.  For a positive angle the third coordinate recovers
`y`. -/
theorem IsPlanarLift.isCoreFamily_turn (h : IsPlanarLift x y 1) :
    IsCoreFamily gridLattice fun u s =>
      !₂[x s, y s * Real.cos (u * (Real.pi / 2)), y s * Real.sin (u * (Real.pi / 2))] := by
  obtain ⟨hx, hy, hxp, hyp, hv, hinj⟩ := h
  refine isCoreFamily_gridLattice (d := 1) (a := fun _ s => x s)
    (b := fun u s => y s * Real.cos (u * (Real.pi / 2)))
    (c := fun u s => y s * Real.sin (u * (Real.pi / 2))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hx.comp contDiff_snd
  · fun_prop
  · fun_prop
  · intro u s
    exact hxp s
  · intro u s
    simp only [hyp s]
  · intro u s
    simp only [hyp s]
  · intro u hu s
    have hys : HasDerivAt y (deriv y s) s :=
      (hy.differentiable (by simp)).differentiableAt.hasDerivAt
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    rw [(hys.mul_const _).deriv] at h2 h3
    have hy0 : deriv y s = 0 := by
      have hsq := Real.cos_sq_add_sin_sq (u * (Real.pi / 2))
      calc deriv y s = deriv y s * Real.cos (u * (Real.pi / 2)) * Real.cos (u * (Real.pi / 2)) +
            deriv y s * Real.sin (u * (Real.pi / 2)) * Real.sin (u * (Real.pi / 2)) := by
            rw [mul_assoc, mul_assoc, ← mul_add, ← sq, ← sq, hsq, mul_one]
        _ = 0 := by rw [h2, h3]; ring
    rcases hv s with h | h
    · exact h h1
    · exact h hy0
  · intro u hu s s' m n hm hn hc
    by_cases hs : Real.sin (u * (Real.pi / 2)) = 0
    · have hθ1 : u * (Real.pi / 2) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hu.2]
      have hθ0 : 0 ≤ u * (Real.pi / 2) := mul_nonneg hu.1 (by positivity)
      have hc0 : 0 ≤ Real.cos (u * (Real.pi / 2)) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθ1
      have hcos : Real.cos (u * (Real.pi / 2)) = 1 := by
        have hsq := Real.cos_sq_add_sin_sq (u * (Real.pi / 2))
        rw [hs] at hsq
        nlinarith
      have hn' : y s - y s' = n := by
        have := hn
        simp only [hcos, mul_one] at this
        exact this
      exact hinj s s' ⟨m, n, hm, hn'⟩
    · have hyy : y s = y s' := mul_right_cancel₀ hs hc
      exact hinj s s' ⟨m, 0, hm, by simp [hyy]⟩

/-- The second family: in the wall, the height of a lifted curve advancing by `(1, 0)` is
sheared by `u cos (2π (x - x₀))`.  The first coordinate modulo `1` determines the cosine. -/
theorem IsPlanarLift.isCoreFamily_shear (h : IsPlanarLift x y 1) (x₀ : ℝ) :
    IsCoreFamily gridLattice fun u s =>
      !₂[x s, 0, y s - u * Real.cos (2 * Real.pi * (x s - x₀))] := by
  obtain ⟨hx, hy, hxp, hyp, hv, hinj⟩ := h
  refine isCoreFamily_gridLattice (d := 1) (a := fun _ s => x s) (b := fun _ _ => 0)
    (c := fun u s => y s - u * Real.cos (2 * Real.pi * (x s - x₀))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hx.comp contDiff_snd
  · exact contDiff_const
  · fun_prop
  · intro u s
    exact hxp s
  · intro u s
    rfl
  · intro u s
    have hx1 : x (s + 1) - x s = (1 : ℤ) := by
      rw [hxp s]
      ring
    simp only [hyp s, cos_two_pi_mul_sub_eq_of_sub_eq_intCast hx1 x₀]
  · intro u hu s
    by_cases hx0 : deriv x s = 0
    · refine Or.inr (Or.inr ?_)
      rw [(hasDerivAt_sub_mul_cos hx hy u x₀ s).deriv, hx0]
      simp only [mul_zero, sub_zero]
      exact (hv s).resolve_left fun h => h hx0
    · exact Or.inl hx0
  · intro u hu s s' m n hm hn hc
    have hyy : y s = y s' := by
      have := hc
      simp only [cos_two_pi_mul_sub_eq_of_sub_eq_intCast hm x₀] at this
      linarith
    exact hinj s s' ⟨m, 0, hm, by simp [hyy]⟩

/-- The third family: a lifted curve advancing by `(1, 0)`, drawn in the wall with the sheared
height, is pushed off the wall by a periodic function `g`. -/
theorem IsPlanarLift.isCoreFamily_push (h : IsPlanarLift x y 1) (x₀ : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgp : ∀ s, g (s + 1) = g s) :
    IsCoreFamily gridLattice fun u s =>
      !₂[x s, u * g s, y s - Real.cos (2 * Real.pi * (x s - x₀))] := by
  obtain ⟨hx, hy, hxp, hyp, hv, hinj⟩ := h
  refine isCoreFamily_gridLattice (d := 1) (a := fun _ s => x s) (b := fun u s => u * g s)
    (c := fun _ s => y s - Real.cos (2 * Real.pi * (x s - x₀))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hx.comp contDiff_snd
  · fun_prop
  · fun_prop
  · intro u s
    exact hxp s
  · intro u s
    simp only [hgp s]
  · intro u s
    have hx1 : x (s + 1) - x s = (1 : ℤ) := by
      rw [hxp s]
      ring
    simp only [hyp s, cos_two_pi_mul_sub_eq_of_sub_eq_intCast hx1 x₀]
  · intro u hu s
    by_cases hx0 : deriv x s = 0
    · refine Or.inr (Or.inr ?_)
      have hd := (hasDerivAt_sub_mul_cos hx hy 1 x₀ s).deriv
      simp only [one_mul] at hd
      rw [hd, hx0]
      simp only [mul_zero, sub_zero]
      exact (hv s).resolve_left fun h => h hx0
    · exact Or.inl hx0
  · intro u hu s s' m n hm hn hc
    have hyy : y s = y s' := by
      have := hc
      simp only [cos_two_pi_mul_sub_eq_of_sub_eq_intCast hm x₀] at this
      linarith
    exact hinj s s' ⟨m, 0, hm, by simp [hyy]⟩

/-- The fourth family: if the closed plane curve `s ↦ (g s, k s)` is embedded, with nowhere
vanishing velocity, and `|g| ≤ 1/4`, then the first coordinate of the curve `(x, g, k)` of `ℝ³`
may be replaced by the parameter. -/
theorem isCoreFamily_straighten {g k : ℝ → ℝ} (hx : ContDiff ℝ ∞ x)
    (hxp : ∀ s, x (s + 1) = x s + 1) (hg : ContDiff ℝ ∞ g) (hgp : ∀ s, g (s + 1) = g s)
    (hgb : ∀ s, |g s| ≤ 1 / 4) (hk : ContDiff ℝ ∞ k) (hkp : ∀ s, k (s + 1) = k s)
    (hinj : ∀ s s', g s = g s' → k s = k s' → ∃ j : ℤ, s' = s + j)
    (hvel : ∀ s, deriv g s = 0 → deriv k s ≠ 0) :
    IsCoreFamily gridLattice fun u s => !₂[(1 - u) * x s + u * s, g s, k s] := by
  refine isCoreFamily_gridLattice (d := 1) (a := fun u s => (1 - u) * x s + u * s)
    (b := fun _ s => g s) (c := fun _ s => k s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · fun_prop
  · exact hg.comp contDiff_snd
  · exact hk.comp contDiff_snd
  · intro u s
    rw [hxp s]
    push_cast
    ring
  · intro u s
    exact hgp s
  · intro u s
    exact hkp s
  · intro u hu s
    by_cases h0 : deriv g s = 0
    · exact Or.inr (Or.inr (hvel s h0))
    · exact Or.inr (Or.inl h0)
  · intro u hu s s' m n hm hn hc
    have hlt : |(n : ℝ)| < 1 := by
      rw [← hn]
      have h1 := abs_sub (g s) (g s')
      have h2 := hgb s
      have h3 := hgb s'
      linarith
    have hn0 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.1 this
    rw [hn0, Int.cast_zero, sub_eq_zero] at hn
    exact hinj s s' hn hc

/-- The fifth family: a curve of `ℝ³` whose first coordinate is the parameter is contracted
onto the first axis. -/
theorem isCoreFamily_contract {g k : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgp : ∀ s, g (s + 1) = g s)
    (hk : ContDiff ℝ ∞ k) (hkp : ∀ s, k (s + 1) = k s) :
    IsCoreFamily gridLattice fun u s => !₂[s, (1 - u) * g s, (1 - u) * k s] := by
  refine isCoreFamily_gridLattice (d := 1) (a := fun _ s => s) (b := fun u s => (1 - u) * g s)
    (c := fun u s => (1 - u) * k s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact contDiff_snd
  · fun_prop
  · fun_prop
  · intro u s
    push_cast
    rfl
  · intro u s
    simp only [hgp s]
  · intro u s
    simp only [hkp s]
  · intro u hu s
    refine Or.inl ?_
    simp
  · intro u hu s s' m n hm hn hc
    refine ⟨-m, ?_⟩
    push_cast
    linarith

end Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}

/-- A lifted simple closed curve advancing by `(1, 0)` is joined to the first coordinate axis by
families of cores: a quantity that is the same at both ends of every family of cores is the same
for the curve and for the axis. -/
theorem IsPlanarLift.eq_axis_of_forall_isCoreFamily {α : Type*}
    {C : (ℝ → EuclideanSpace ℝ (Fin 3)) → α}
    (hC : ∀ K, IsCoreFamily gridLattice K → C (K 0) = C (K 1)) {x y : ℝ → ℝ}
    (h : IsPlanarLift x y 1) :
    C (fun s => !₂[x s, y s, 0]) = C fun s => !₂[s, 0, 0] := by
  have hx := h.1
  have hy := h.2.1
  have hxp : ∀ s, x (s + 1) = x s + 1 := fun s => by simpa using h.2.2.1 s
  have hyp := h.2.2.2.1
  obtain ⟨s₀, hmin, huniq, hpos⟩ := h.exists_shear_min one_pos
  simp only [one_mul] at hmin huniq hpos
  -- the sheared height
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun s => y s - Real.cos (2 * Real.pi * (x s - x s₀)) :=
    ⟨_, rfl⟩
  have hks : ContDiff ℝ ∞ k := by
    rw [hk]
    fun_prop
  have hkp : ∀ s, k (s + 1) = k s := by
    intro s
    have hx1 : x (s + 1) - x s = (1 : ℤ) := by
      rw [hxp s]
      ring
    simp only [hk, hyp s, cos_two_pi_mul_sub_eq_of_sub_eq_intCast hx1 (x s₀)]
  have hk0 : k s₀ = y s₀ - 1 := by
    simp [hk]
  rw [← hk] at hpos
  obtain ⟨r, hr0, hr1, hinj, hvel⟩ := exists_sawtooth_injective hks hkp (s₀ := s₀)
    (fun s => by rw [hk0, hk]; exact hmin s) (fun s hs => huniq s (by rw [← hk0, ← hs, hk])) hpos
  -- the sawtooth, scaled to be small
  have hr1' : 0 < 1 - r := sub_pos.2 hr1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 - r) / (4 * r) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => κ * sawtooth r (s - s₀) := ⟨_, rfl⟩
  have hsaw : ContDiff ℝ ∞ fun s => sawtooth r (s - s₀) :=
    (contDiff_sawtooth hr0.le hr1).comp (contDiff_id.sub contDiff_const)
  have hgs : ContDiff ℝ ∞ g := by
    rw [hg]
    exact contDiff_const.mul hsaw
  have hgp : ∀ s, g (s + 1) = g s := by
    intro s
    simp only [hg]
    rw [show s + 1 - s₀ = s - s₀ + 1 by ring, sawtooth_add_one]
  have hgb : ∀ s, |g s| ≤ 1 / 4 := by
    intro s
    simp only [hg]
    rw [abs_mul, abs_of_pos hκ0]
    calc κ * |sawtooth r (s - s₀)| ≤ κ * (r / (1 - r)) :=
          mul_le_mul_of_nonneg_left (abs_sawtooth_le hr0.le hr1 _) hκ0.le
      _ = 1 / 4 := by
          rw [hκ]
          field_simp
  have hginj : ∀ s s', g s = g s' → k s = k s' → ∃ j : ℤ, s' = s + j := by
    intro s s' h1 h2
    simp only [hg] at h1
    exact hinj s s' (mul_left_cancel₀ hκ0.ne' h1) h2
  have hgvel : ∀ s, deriv g s = 0 → deriv k s ≠ 0 := by
    intro s h0
    refine hvel s ?_
    have hd : deriv g s = κ * deriv (fun s => sawtooth r (s - s₀)) s := by
      rw [hg]
      exact (((hsaw.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul κ).deriv
    rw [hd] at h0
    exact (mul_eq_zero.1 h0).resolve_left hκ0.ne'
  have e1 := hC _ h.isCoreFamily_turn
  have e2 := hC _ (h.isCoreFamily_shear (x s₀))
  have e3 := hC _ (h.isCoreFamily_push (x s₀) hgs hgp)
  have e4 := hC _
    (isCoreFamily_straighten hx hxp hgs hgp hgb hks hkp hginj hgvel)
  have e5 := hC _ (isCoreFamily_contract hgs hgp hks hkp)
  subst hk
  simp only [zero_mul, one_mul, mul_zero, mul_one, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two, sub_zero, sub_self, zero_add, add_zero]
    at e1 e2 e3 e4 e5
  rw [e1, e2, e3, e4, e5]

/-- The span of the classes of the framed knots along a lifted simple closed curve advancing by
`(1, 0)` is the span of the classes of the framed knots along the first coordinate axis. -/
theorem IsPlanarLift.coreKnotSpan_eq_axis [T2Space M] (hπ : IsLatticeCover I π gridLattice)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {x y : ℝ → ℝ}
    (h : IsPlanarLift x y 1) :
    coreKnotSpan hπ o R A (fun s => !₂[x s, y s, 0]) =
      coreKnotSpan hπ o R A fun s => !₂[s, 0, 0] :=
  h.eq_axis_of_forall_isCoreFamily (C := coreKnotSpan hπ o R A)
    fun _ hK => coreKnotSpan_eq_of_isCoreFamily hπ o R A hK

/-- **Essential curves.**  Through an orientation-preserving map `π` of `ℝ³` with the cosets of
`ℤ² × 0` as fibres, the class of the upright band over a lifted simple closed curve which
advances by `(1, 0)` in one turn is a multiple of the class of the upright band over the first
coordinate axis. -/
theorem IsPlanarLift.mk_mem_span_axis [T2Space M] (hπ : IsLatticeCover I π gridLattice)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (R : Type*) [CommRing R] (A : Rˣ) {x y : ℝ → ℝ} (h : IsPlanarLift x y 1)
    {L L₀ : FramedLink I M} (hL : (L : Set M) = π '' bandSet ![liftBand x y])
    (hL₀ : (L₀ : Set M) = π '' {p | p 1 = 0 ∧ p 2 ∈ Icc (-1 : ℝ) 1}) :
    SkeinModule.mk o R A L ∈ Submodule.span R {SkeinModule.mk o R A L₀} :=
  coreKnotSpan_axis_le hπ ho R A hL₀
    (h.coreKnotSpan_eq_axis hπ o R A ▸ h.mk_mem_coreKnotSpan hπ o R A hL)

end Skein
