/-
The upright band over a simple closed curve with a closed lift is, up to twists of the framing,
a trivial framed knot.
-/
import Canon.Lemmas.Skein.PlanarLift
import Canon.Lemmas.Skein.Sawtooth
import Canon.Lemmas.Skein.CircleSpan
import Canon.Lemmas.Skein.GridCoreFamily
import Canon.Lemmas.Skein.NullCurveRound
import Mathlib.NumberTheory.Real.Irrational

/-!
# Curves with a closed lift are trivial knots, up to the framing

Let `π : ℝ³ → M` be an orientation-preserving map whose fibres are the cosets of the lattice
`ℤ² × 0`, and `s ↦ (x s, y s)` a lifted simple closed curve which closes up in the plane.  The
curve `(x, y, 0)` is joined to a small circle by families of cores:

1. the third coordinate of a lifted curve is free (`Skein.IsPlanarLift.coreKnotSpan_eq_of_third`):
   the curve is tilted into the plane `z = x + √2 y`, which meets every coset of the lattice in
   at most one point;
2. in that plane it is shrunk towards the origin (`Skein.IsPlanarLift.coreKnotSpan_shrink`), then
   laid flat again: a small copy `(η x, η y, 0)` of the curve;
3. the shear `y - ε cos (2π (x - x s₀))` (`Skein.IsPlanarLift.coreKnotSpan_shear`) gives the height
   one nondegenerate lowest point, and the sawtooth is put into the third coordinate;
4. the resulting curve is joined to the small circle `Skein.squashedCircle` by
   `Skein.coreKnotSpan_sawtoothCurve_eq_squashedCircle`.

## Main result

* `Skein.IsPlanarLift.mk_mem_span_empty`: the class of the upright band over the curve is a
  multiple of the class of the empty link.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- An integer combination `m + √2 n` vanishes only for `m = n = 0`: the plane `z = x + √2 y`
meets the lattice `ℤ² × 0` in the origin only. -/
theorem eq_zero_of_add_sqrt_two_mul_eq_zero {m n : ℤ} (h : (m : ℝ) + √2 * n = 0) :
    m = 0 ∧ n = 0 := by
  have hn : n = 0 := by
    by_contra hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    refine irrational_sqrt_two ⟨(-m / n : ℚ), ?_⟩
    push_cast
    field_simp
    linarith
  subst hn
  refine ⟨?_, rfl⟩
  have h' : (m : ℝ) = 0 := by simpa using h
  exact_mod_cast h'

/-- The coordinates of a lifted closed curve are bounded. -/
theorem IsPlanarLift.exists_abs_le {x y : ℝ → ℝ} (h : IsPlanarLift x y 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |x s| ≤ B ∧ |y s| ≤ B := by
  obtain ⟨hx, hy, hxp, hyp, -, -⟩ := h
  have hxp' : Function.Periodic x 1 := fun s => by simpa using hxp s
  obtain ⟨Bx, hBx⟩ := isBounded_iff_forall_norm_le.1
    (hxp'.isBounded_of_continuous one_ne_zero hx.continuous)
  obtain ⟨By, hBy⟩ := isBounded_iff_forall_norm_le.1
    (Function.Periodic.isBounded_of_continuous hyp one_ne_zero hy.continuous)
  refine ⟨max (max Bx By) 0, le_max_right _ _, fun s => ⟨?_, ?_⟩⟩
  · exact (hBx _ (mem_range_self s)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hBy _ (mem_range_self s)).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- A small multiple of a lifted closed curve is a lifted closed curve: if the coordinates of
the multiple are smaller than `1 / 2`, two of its points differ by an integer vector only if
they agree. -/
theorem IsPlanarLift.const_mul {x y : ℝ → ℝ} (h : IsPlanarLift x y 0) {η : ℝ} (hη : 0 < η)
    (hX : ∀ s, |η * x s| < 1 / 2) (hY : ∀ s, |η * y s| < 1 / 2) :
    IsPlanarLift (fun s => η * x s) (fun s => η * y s) 0 := by
  obtain ⟨hx, hy, hxp, hyp, hv, hinj⟩ := h
  have hz : ∀ {p q : ℝ} {m : ℤ}, |η * p| < 1 / 2 → |η * q| < 1 / 2 → η * p - η * q = m →
      p - q = ((0 : ℤ) : ℝ) := by
    intro p q m hp hq hm
    have h1 : |(m : ℝ)| < 1 := by
      rw [← hm]
      have := abs_sub (η * p) (η * q)
      linarith
    have h2 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [h2, Int.cast_zero, ← mul_sub] at hm
    rw [Int.cast_zero]
    exact (mul_eq_zero.1 hm).resolve_left hη.ne'
  refine ⟨contDiff_const.mul hx, contDiff_const.mul hy, fun s => ?_, fun s => ?_, fun s => ?_,
    ?_⟩
  · simp only [hxp s, Int.cast_zero, add_zero]
  · simp only [hyp s]
  · rw [deriv_const_mul_field, deriv_const_mul_field]
    exact (hv s).imp (mul_ne_zero hη.ne') (mul_ne_zero hη.ne')
  · rintro s s' ⟨m, n, hm, hn⟩
    exact hinj s s' ⟨0, 0, hz (hX s) (hX s') hm, hz (hY s) (hY s') hn⟩

/-- The shear `y - ε cos (2π (x - x₀))` of a lifted closed curve is a lifted closed curve. -/
theorem IsPlanarLift.shear {x y : ℝ → ℝ} (h : IsPlanarLift x y 0) (ε x₀ : ℝ) :
    IsPlanarLift x (fun s => y s - ε * Real.cos (2 * Real.pi * (x s - x₀))) 0 := by
  obtain ⟨hx, hy, hxp, hyp, hv, hinj⟩ := h
  refine ⟨hx, by fun_prop, hxp, fun s => ?_, fun s => ?_, ?_⟩
  · have h1 : x (s + 1) = x s := by simpa using hxp s
    simp only [hyp s, h1]
  · by_cases h0 : deriv x s = 0
    · right
      have hx' : HasDerivAt x (deriv x s) s := (hx.differentiable (by simp) s).hasDerivAt
      have hy' : HasDerivAt y (deriv y s) s := (hy.differentiable (by simp) s).hasDerivAt
      have h1 : HasDerivAt (fun s => y s - ε * Real.cos (2 * Real.pi * (x s - x₀)))
          (deriv y s - ε * (-Real.sin (2 * Real.pi * (x s - x₀)) * (2 * Real.pi * deriv x s))) s :=
        hy'.sub ((((hx'.sub_const x₀).const_mul (2 * Real.pi)).cos).const_mul ε)
      rw [h1.deriv, h0, mul_zero, mul_zero, mul_zero, sub_zero]
      exact (hv s).resolve_left (not_not.2 h0)
    · exact Or.inl h0
  · rintro s s' ⟨m, n, hm, hn⟩
    refine hinj s s' ⟨m, n, hm, ?_⟩
    have h1 : 2 * Real.pi * (x s - x₀) = 2 * Real.pi * (x s' - x₀) + m * (2 * Real.pi) := by
      linear_combination 2 * Real.pi * hm
    have h2 : Real.cos (2 * Real.pi * (x s - x₀)) = Real.cos (2 * Real.pi * (x s' - x₀)) := by
      rw [h1, Real.cos_add_int_mul_two_pi]
    have hn' : y s - ε * Real.cos (2 * Real.pi * (x s - x₀)) -
        (y s' - ε * Real.cos (2 * Real.pi * (x s' - x₀))) = n := hn
    rw [h2] at hn'
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}

/-- **The third coordinate is free.**  Two closed curves of `ℝ³` over the same lifted closed
curve of the plane have the same framed knots, up to isotopy: the third coordinate does not
enter the lattice `ℤ² × 0`. -/
theorem IsPlanarLift.coreKnotSpan_eq_of_third [T2Space M] (hπ : IsLatticeCover I π gridLattice)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {x y : ℝ → ℝ}
    (h : IsPlanarLift x y 0) {c c' : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc' : ContDiff ℝ ∞ c')
    (hcp : ∀ s, c (s + 1) = c s) (hcp' : ∀ s, c' (s + 1) = c' s) :
    coreKnotSpan hπ o R A (fun s => !₂[x s, y s, c s]) =
      coreKnotSpan hπ o R A fun s => !₂[x s, y s, c' s] := by
  obtain ⟨hx, hy, hxp, hyp, hv, hinj⟩ := h
  have key := coreKnotSpan_eq_of_coords hπ o R A (a := fun _ s => x s) (b := fun _ s => y s)
    (c := fun u s => (1 - u) * c s + u * c' s) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun u s => by simpa using hxp s) (fun u s => hyp s) (fun u s => by simp only [hcp, hcp'])
    (fun u _ s => (hv s).imp_right Or.inl) (fun u _ s s' hmn _ => hinj s s' hmn)
  simpa using key

/-- **Shrinking in the irrational plane.**  A lifted closed curve, tilted into the plane
`z = x + √2 y`, may be shrunk towards the origin: that plane meets the lattice `ℤ² × 0` in the
origin only, so the shrunk curves stay embedded modulo the lattice. -/
theorem IsPlanarLift.coreKnotSpan_shrink [T2Space M] (hπ : IsLatticeCover I π gridLattice)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {x y : ℝ → ℝ}
    (h : IsPlanarLift x y 0) {η : ℝ} (hη : 0 < η) :
    coreKnotSpan hπ o R A (fun s => !₂[x s, y s, x s + √2 * y s]) =
      coreKnotSpan hπ o R A fun s => !₂[η * x s, η * y s, η * (x s + √2 * y s)] := by
  obtain ⟨hx, hy, hxp, hyp, hv, hinj⟩ := h
  have hxp' : ∀ s, x (s + 1) = x s := fun s => by simpa using hxp s
  have hl : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u + u * η ≠ 0 := by
    rintro u ⟨h0, h1⟩
    have := mul_nonneg h0 hη.le
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · simpa using hη.ne'
    · exact ne_of_gt (by linarith)
  have key := coreKnotSpan_eq_of_coords hπ o R A (a := fun u s => (1 - u + u * η) * x s)
    (b := fun u s => (1 - u + u * η) * y s) (c := fun u s => (1 - u + u * η) * (x s + √2 * y s))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun u s => by simp only [hxp'])
    (fun u s => by simp only [hyp]) (fun u s => by simp only [hxp', hyp]) (fun u hu s => ?_)
    (fun u hu s s' hmn hc => ?_)
  · simpa using key
  · simp only [deriv_const_mul_field]
    exact (hv s).imp (mul_ne_zero (hl u hu)) fun h => Or.inl (mul_ne_zero (hl u hu) h)
  · obtain ⟨m, n, hm, hn⟩ := hmn
    have h0 : (m : ℝ) + √2 * n = 0 := by
      rw [← hm, ← hn]
      linear_combination hc
    obtain ⟨rfl, rfl⟩ := eq_zero_of_add_sqrt_two_mul_eq_zero h0
    rw [Int.cast_zero, ← mul_sub] at hm hn
    refine hinj s s' ⟨0, 0, ?_, ?_⟩
    · rw [Int.cast_zero]
      exact (mul_eq_zero.1 hm).resolve_left (hl u hu)
    · rw [Int.cast_zero]
      exact (mul_eq_zero.1 hn).resolve_left (hl u hu)

/-- **The shear.**  A lifted closed curve and its shear `y - ε cos (2π (x - x₀))` have the same
framed knots, up to isotopy. -/
theorem IsPlanarLift.coreKnotSpan_shear [T2Space M] (hπ : IsLatticeCover I π gridLattice)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {x y : ℝ → ℝ}
    (h : IsPlanarLift x y 0) (ε x₀ : ℝ) :
    coreKnotSpan hπ o R A (fun s => !₂[x s, y s, 0]) =
      coreKnotSpan hπ o R A fun s => !₂[x s, y s - ε * Real.cos (2 * Real.pi * (x s - x₀)), 0] := by
  have hx := h.1
  have hy := h.2.1
  have hxp : ∀ s, x (s + 1) = x s := fun s => by simpa using h.2.2.1 s
  have hyp := h.2.2.2.1
  have key := coreKnotSpan_eq_of_coords hπ o R A (a := fun _ s => x s)
    (b := fun u s => y s - u * ε * Real.cos (2 * Real.pi * (x s - x₀))) (c := fun _ _ => 0)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun u s => hxp s)
    (fun u s => by simp only [hxp, hyp]) (fun u s => rfl)
    (fun u _ s => ((h.shear (u * ε) x₀).2.2.2.2.1 s).imp_right Or.inl)
    (fun u _ s s' hmn _ => (h.shear (u * ε) x₀).2.2.2.2.2 s s' hmn)
  simpa using key

/-- The span of the classes of the framed knots along a lifted simple closed curve which closes
up in the plane is the span of the classes of the framed knots along the small circle
`Skein.squashedCircle`. -/
theorem IsPlanarLift.coreKnotSpan_eq_squashedCircle [T2Space M]
    (hπ : IsLatticeCover I π gridLattice) (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (A : Rˣ) {x y : ℝ → ℝ} (h : IsPlanarLift x y 0) :
    coreKnotSpan hπ o R A (fun s => !₂[x s, y s, 0]) = coreKnotSpan hπ o R A squashedCircle := by
  obtain ⟨B, hB0, hB⟩ := h.exists_abs_le
  have hη : 0 < 1 / (16 * (B + 1)) := by positivity
  have hsmall : ∀ t : ℝ, |t| ≤ B → |1 / (16 * (B + 1)) * t| ≤ 1 / 16 := by
    intro t ht
    rw [abs_mul, abs_of_pos hη, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity)
      (by norm_num)]
    nlinarith [abs_nonneg t]
  have hX : ∀ s, |1 / (16 * (B + 1)) * x s| ≤ 1 / 16 := fun s => hsmall _ (hB s).1
  have hY : ∀ s, |1 / (16 * (B + 1)) * y s| ≤ 1 / 16 := fun s => hsmall _ (hB s).2
  have hXY := h.const_mul hη (fun s => (hX s).trans_lt (by norm_num))
    fun s => (hY s).trans_lt (by norm_num)
  obtain ⟨s₀, hmin, huniq, hpos⟩ := hXY.exists_shear_min (ε := 1 / 16) (by norm_num)
  have hsh := hXY.shear (1 / 16) (1 / (16 * (B + 1)) * x s₀)
  have hs0 : 1 / (16 * (B + 1)) * y s₀ - 1 / 16 * Real.cos (2 * Real.pi *
      (1 / (16 * (B + 1)) * x s₀ - 1 / (16 * (B + 1)) * x s₀)) =
      1 / (16 * (B + 1)) * y s₀ - 1 / 16 := by
    rw [sub_self, mul_zero, Real.cos_zero, mul_one]
  obtain ⟨r, hr0, hr1, hinj, hvel⟩ := exists_sawtooth_injective hsh.2.1 hsh.2.2.2.1 (s₀ := s₀)
    (fun s => by
      rw [hs0]
      exact hmin s)
    (fun s hs => by
      rw [hs0] at hs
      exact huniq s hs) hpos
  have hg : ContDiff ℝ ∞ fun s => sawtooth r (s - s₀) :=
    (contDiff_sawtooth hr0.le hr1).comp (contDiff_id.sub contDiff_const)
  have hgp : ∀ s, sawtooth r (s + 1 - s₀) = sawtooth r (s - s₀) := fun s => by
    rw [show s + 1 - s₀ = s - s₀ + 1 by ring, sawtooth_add_one]
  have hxp : ∀ s, x (s + 1) = x s := fun s => by simpa using h.2.2.1 s
  have hhb : ∀ s, |1 / (16 * (B + 1)) * y s - 1 / 16 * Real.cos (2 * Real.pi *
      (1 / (16 * (B + 1)) * x s - 1 / (16 * (B + 1)) * x s₀))| ≤ 1 / 8 := by
    intro s
    have h1 := abs_sub (1 / (16 * (B + 1)) * y s) (1 / 16 * Real.cos (2 * Real.pi *
      (1 / (16 * (B + 1)) * x s - 1 / (16 * (B + 1)) * x s₀)))
    have h2 : |1 / 16 * Real.cos (2 * Real.pi *
        (1 / (16 * (B + 1)) * x s - 1 / (16 * (B + 1)) * x s₀))| ≤ 1 / 16 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      have := Real.abs_cos_le_one (2 * Real.pi *
        (1 / (16 * (B + 1)) * x s - 1 / (16 * (B + 1)) * x s₀))
      linarith
    have := hY s
    linarith
  calc coreKnotSpan hπ o R A (fun s => !₂[x s, y s, 0])
      = coreKnotSpan hπ o R A fun s => !₂[x s, y s, x s + √2 * y s] :=
        h.coreKnotSpan_eq_of_third hπ o R A contDiff_const (h.1.add (contDiff_const.mul h.2.1))
          (fun _ => rfl) fun s => by rw [hxp, h.2.2.2.1]
    _ = coreKnotSpan hπ o R A fun s => !₂[1 / (16 * (B + 1)) * x s, 1 / (16 * (B + 1)) * y s,
          1 / (16 * (B + 1)) * (x s + √2 * y s)] := h.coreKnotSpan_shrink hπ o R A hη
    _ = coreKnotSpan hπ o R A fun s => !₂[1 / (16 * (B + 1)) * x s, 1 / (16 * (B + 1)) * y s, 0] :=
        hXY.coreKnotSpan_eq_of_third hπ o R A
          (contDiff_const.mul (h.1.add (contDiff_const.mul h.2.1))) contDiff_const
          (fun s => by rw [hxp, h.2.2.2.1]) fun _ => rfl
    _ = coreKnotSpan hπ o R A fun s => !₂[1 / (16 * (B + 1)) * x s, 1 / (16 * (B + 1)) * y s -
          1 / 16 * Real.cos (2 * Real.pi *
            (1 / (16 * (B + 1)) * x s - 1 / (16 * (B + 1)) * x s₀)), 0] :=
        hXY.coreKnotSpan_shear hπ o R A (1 / 16) (1 / (16 * (B + 1)) * x s₀)
    _ = coreKnotSpan hπ o R A fun s => !₂[1 / (16 * (B + 1)) * x s, 1 / (16 * (B + 1)) * y s -
          1 / 16 * Real.cos (2 * Real.pi *
            (1 / (16 * (B + 1)) * x s - 1 / (16 * (B + 1)) * x s₀)), sawtooth r (s - s₀)] :=
        hsh.coreKnotSpan_eq_of_third hπ o R A contDiff_const hg (fun _ => rfl) hgp
    _ = coreKnotSpan hπ o R A squashedCircle :=
        coreKnotSpan_sawtoothCurve_eq_squashedCircle hπ o R A hsh.1 hsh.2.1
          (fun s => by simp only [hxp]) hsh.2.2.2.1 hhb hr0 hr1 hinj hvel

/-- **Curves with a closed lift.**  Through an orientation-preserving map `π` of `ℝ³` with the
cosets of `ℤ² × 0` as fibres, the class of the upright band over a lifted simple closed curve
which closes up in the plane is a multiple of the class of the empty link. -/
theorem IsPlanarLift.mk_mem_span_empty [T2Space M] (hπ : IsLatticeCover I π gridLattice)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (R : Type*) [CommRing R] (A : Rˣ) {x y : ℝ → ℝ} (h : IsPlanarLift x y 0)
    {L : FramedLink I M} (hL : (L : Set M) = π '' bandSet ![liftBand x y]) :
    SkeinModule.mk o R A L ∈ Submodule.span R {SkeinModule.mk o R A ∅} :=
  coreKnotSpan_squashedCircle_le hπ ho R A
    (h.coreKnotSpan_eq_squashedCircle hπ o R A ▸ h.mk_mem_coreKnotSpan hπ o R A hL)

end Skein
