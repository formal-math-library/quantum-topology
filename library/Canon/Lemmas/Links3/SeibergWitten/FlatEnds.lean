/-
Flat cylindrical ends in terms of commuting fields.
-/
import Canon.Lemmas.Links3.Manifold.ParallelFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Commutator
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Flat cylindrical ends and commuting fields

On flat cylindrical ends the unit vector field of `u`, its quarter turn about the direction of the
end and that direction are parallel, so that they commute; conversely the metric for which three
commuting fields are orthonormal is flat and they are parallel.

## Main results

* `Published3.Links.isRotatedFlatRegion_of_parallel`,
  `Published3.Links.parallel_of_isRotatedFlatRegion`: the two descriptions agree.
* `Published3.Links.exists_abs_structureFunction_le`: the frame has bounded structure functions.
-/

open scoped Manifold ContDiff
open Filter Manifold Set
open scoped Topology

noncomputable section

namespace Published3.Links

open SeibergWitten SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {x : M}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The direction of a nonzero vector is a unit vector. -/
theorem sum_direction_sq (he : IsLocalFrameOn I E ∞ e univ) (hu : u x ≠ 0) :
    ∑ i, direction he u x i ^ 2 = 1 := by
  have h : 0 < ∑ j, he.coeff j x (u x) ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) fun h => hu ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h.symm
    rw [he.coeff_sum_eq u (mem_univ x)]
    exact Finset.sum_eq_zero fun j hj => by
      rw [pow_eq_zero_iff two_ne_zero |>.1 (h1 j hj), zero_smul]
  simp only [direction, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
    Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

/-- The brackets of the fields of the frame are tangent to the level sets of the length. -/
theorem structureFunction_apply_two (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hd : ∀ x, 0 < τ x → ∀ i, |frameDeriv e i τ x| = if i = 2 then 1 else 0) (hx : 0 < τ x)
    {i j : Fin 3} (hi : i ≠ 2) (hj : j ≠ 2) : structureFunction he i j 2 x = 0 := by
  have hU : IsOpen {x | 0 < τ x} := isOpen_lt continuous_const hτ.continuous
  have h0 (i : Fin 3) (hi : i ≠ 2) (y : M) (hy : 0 < τ y) : frameDeriv e i τ y = 0 := by
    have := hd y hy i
    rwa [if_neg hi, abs_eq_zero] at this
  have h1 (i j : Fin 3) (hj : j ≠ 2) : frameDeriv e i (frameDeriv e j τ) x = 0 := by
    have : frameDeriv e j τ =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact h0 j hj y hy
    unfold frameDeriv at this ⊢
    rw [this.mfderiv_eq, mfderiv_const]
    rfl
  have h2 := FurtherProofs.InstantonKnot.mfderiv_mlieBracket_apply_of_contMDiffAt (x := x)
    (fun i => (he.contMDiffOn i).contMDiffAt Filter.univ_mem) i j
    ((hτ x).of_le (ENat.LEInfty.out))
  rw [h1 i j hj, h1 j i hi, sub_zero, he.coeff_sum_eq (VectorField.mlieBracket I (e i) (e j))
    (mem_univ x), map_sum, Fin.sum_univ_three, map_smul, map_smul, map_smul] at h2
  have h3 : structureFunction he i j 0 x * frameDeriv e 0 τ x +
      structureFunction he i j 1 x * frameDeriv e 1 τ x +
      structureFunction he i j 2 x * frameDeriv e 2 τ x = 0 := h2
  rw [h0 0 (by decide) x hx, h0 1 (by decide) x hx, mul_zero, mul_zero, zero_add, zero_add] at h3
  refine (mul_eq_zero.1 h3).resolve_right fun h4 => ?_
  have h5 := hd x hx 2
  rw [h4] at h5
  simp at h5

/-- The last field of the frame is parallel on the ends, and so are the others along it. -/
theorem frameLeviCivitaCoeff_apply_two (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hd : ∀ x, 0 < τ x → ∀ i, |frameDeriv e i τ x| = if i = 2 then 1 else 0)
    (hc : ∀ x, 0 < τ x → ∀ i k, structureFunction he 2 i k x = 0) (hx : 0 < τ x) (i k : Fin 3) :
    frameLeviCivitaCoeff he 2 i k x = 0 ∧ frameLeviCivitaCoeff he i 2 k x = 0 ∧
      frameLeviCivitaCoeff he i k 2 x = 0 := by
  have c1 (i k : Fin 3) : structureFunction he i 2 k x = 0 := by
    rw [structureFunction_swap, hc x hx, neg_zero]
  have c2 (i j : Fin 3) : structureFunction he i j 2 x = 0 := by
    by_cases hi : i = 2
    · rw [hi, hc x hx]
    · by_cases hj : j = 2
      · rw [hj, c1]
      · exact structureFunction_apply_two hτ hd hx hi hj
  simp [frameLeviCivitaCoeff, hc x hx, c1, c2]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
theorem frameDeriv_apply {f : M → Fin 3 → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) f x)
    (i k : Fin 3) : frameDeriv e i (fun y => f y k) x = frameDeriv e i f x k := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
    k).hasMFDerivAt (x := f x)).comp x hf.hasMFDerivAt
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h.mfderiv

/-- **The ends are flat**: the unit vector field of `u`, its quarter turn and the last field of the
frame commute, and the first does not change along the last. -/
theorem isRotatedFlatRegion_of_parallel (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hd : ∀ x, 0 < τ x → ∀ i, |frameDeriv e i τ x| = if i = 2 then 1 else 0)
    (hc : ∀ x, 0 < τ x → ∀ i k, structureFunction he 2 i k x = 0)
    (hs : ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) {x | 0 < τ x})
    (hu : ∀ x, 0 < τ x → u x ≠ 0 ∧ direction he u x 2 = 0)
    (hp : ∀ x, 0 < τ x → ∀ i k, frameDeriv e i (fun y => direction he u y k) x +
      ∑ j, direction he u x j * frameLeviCivitaCoeff he i j k x = 0) :
    IsRotatedFlatRegion he u {x | 0 < τ x} := by
  have hU : IsOpen {x | 0 < τ x} := isOpen_lt continuous_const hτ.continuous
  have hn {x : M} (hx : 0 < τ x) : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x :=
    (hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hnk {x : M} (hx : 0 < τ x) (k : Fin 3) :
      MDifferentiableAt I 𝓘(ℝ) (fun y => direction he u y k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).mdifferentiableAt.comp x (hn hx)
  have g1 {x : M} (hx : 0 < τ x) (j k : Fin 3) :=
    (frameLeviCivitaCoeff_apply_two hτ hd hc hx j k).1
  have g2 {x : M} (hx : 0 < τ x) (i k : Fin 3) :=
    (frameLeviCivitaCoeff_apply_two hτ hd hc hx i k).2.1
  have g3 {x : M} (hx : 0 < τ x) (i j : Fin 3) :=
    (frameLeviCivitaCoeff_apply_two hτ hd hc hx i j).2.2
  refine ⟨hU, hs, fun x hx => (hu x hx).2,
    fun x hx => sum_direction_sq he (hu x hx).1, fun x hx => ?_, fun x hx i j => ?_⟩
  · ext k
    rw [← frameDeriv_apply (hn hx)]
    have := hp x hx 2 k
    simpa [g1 hx] using this
  · have h1 (i k : Fin 3) :
        MDifferentiableAt I 𝓘(ℝ) (fun y => axisTurn (direction he u y) i k) x := by
      fin_cases i <;> fin_cases k
      exacts [hnk hx 0, hnk hx 1, mdifferentiableAt_const, (hnk hx 1).neg, hnk hx 0,
        mdifferentiableAt_const, mdifferentiableAt_const, mdifferentiableAt_const,
        mdifferentiableAt_const]
    have h0 (m : Fin 3) (c : ℝ) : frameDeriv e m (fun _ : M => c) x = 0 := by
      unfold frameDeriv
      rw [mfderiv_const]
      rfl
    have h2 (m : Fin 3) : frameDeriv e m (fun y => -direction he u y 1) x =
        -frameDeriv e m (fun y => direction he u y 1) x :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e m x)) (mfderiv_neg (I := I) (x := x)
        (f := fun y => direction he u y 1))
    have h3 (i m k : Fin 3) : frameDeriv e m (fun y => axisTurn (direction he u y) i k) x +
        ∑ j, axisTurn (direction he u x) i j * frameLeviCivitaCoeff he m j k x = 0 := by
      have p0 := hp x hx m 0
      have p1 := hp x hx m 1
      have s0 : frameLeviCivitaCoeff he m 0 0 x = 0 := by
        linarith [frameLeviCivitaCoeff_swap he m 0 0 x]
      have s1 : frameLeviCivitaCoeff he m 1 1 x = 0 := by
        linarith [frameLeviCivitaCoeff_swap he m 1 1 x]
      have s2 := frameLeviCivitaCoeff_swap he m 0 1 x
      rw [Fin.sum_univ_three, g2 hx] at p0 p1
      rw [Fin.sum_univ_three]
      fin_cases i <;> fin_cases k <;>
        simp [axisTurn, h0, h2, g2 hx, g3 hx, s0, s1, s2] at p0 p1 ⊢ <;> linarith
    exact mlieBracket_eq_zero_of_parallel he (h1 i) (h1 j) (h3 i) (h3 j)

omit [BoundarylessManifold I M] in
/-- On a region which is flat up to a rotation about the last field of the frame, this field
commutes with the others and the unit vector field of `u` is parallel. -/
theorem parallel_of_isRotatedFlatRegion {U : Set M} (h : IsRotatedFlatRegion he u U) (hx : x ∈ U) :
    (∀ i k, structureFunction he 2 i k x = 0) ∧
      ∀ i k, frameDeriv e i (fun y => direction he u y k) x +
        ∑ j, direction he u x j * frameLeviCivitaCoeff he i j k x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x :=
    (h.contMDiffOn_direction.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hnk (k : Fin 3) : MDifferentiableAt I 𝓘(ℝ) (fun y => direction he u y k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).mdifferentiableAt.comp x hn
  have h1 (i k : Fin 3) :
      MDifferentiableAt I 𝓘(ℝ) (fun y => axisTurn (direction he u y) i k) x := by
    fin_cases i <;> fin_cases k
    exacts [hnk 0, hnk 1, mdifferentiableAt_const, (hnk 1).neg, hnk 0,
      mdifferentiableAt_const, mdifferentiableAt_const, mdifferentiableAt_const,
      mdifferentiableAt_const]
  have h0 (m : Fin 3) (c : ℝ) : frameDeriv e m (fun _ : M => c) x = 0 := by
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  have h2 (m : Fin 3) : frameDeriv e m (fun y => -direction he u y 1) x =
      -frameDeriv e m (fun y => direction he u y 1) x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e m x)) (mfderiv_neg (I := I) (x := x)
      (f := fun y => direction he u y 1))
  -- the derivatives of the direction
  have d2 (k : Fin 3) : frameDeriv e 2 (fun y => direction he u y k) x = 0 := by
    rw [frameDeriv_apply hn, h.frameDeriv_direction x hx]
    rfl
  have n2 := h.direction_two x hx
  have n1 := h.sum_direction_sq x hx
  rw [Fin.sum_univ_three, n2] at n1
  -- the brackets of the turned fields
  have h3 (i j l : Fin 3) := (coeff_mlieBracket_sum_smul he (h1 i) (h1 j) l).symm.trans
    (by rw [show VectorField.mlieBracket I (fun y => ∑ k, axisTurn (direction he u y) i k • e k y)
      (fun y => ∑ k, axisTurn (direction he u y) j k • e k y) x = 0 from
        h.mlieBracket_flatField x hx i j, map_zero])
  have d3 (m : Fin 3) : frameDeriv e m (fun y => direction he u y 2) x = 0 := by
    have h4 : (fun y => direction he u y 2) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy
      exact h.direction_two y hy
    rw [← h0 m 0]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e m x)) h4.mfderiv_eq
  have d4 (m : Fin 3) : direction he u x 0 * frameDeriv e m (fun y => direction he u y 0) x +
      direction he u x 1 * frameDeriv e m (fun y => direction he u y 1) x = 0 := by
    have h4 : (fun y => direction he u y 0 * direction he u y 0 +
        direction he u y 1 * direction he u y 1) =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy
      have h5 := h.sum_direction_sq y hy
      rw [Fin.sum_univ_three, h.direction_two y hy] at h5
      linarith
    have h5 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e m x))
      ((((hnk 0).hasMFDerivAt.mul (hnk 0).hasMFDerivAt).add
        ((hnk 1).hasMFDerivAt.mul (hnk 1).hasMFDerivAt)).congr_of_eventuallyEq h4.symm).mfderiv
    have h6 : (0 : ℝ) = (direction he u x 0 * frameDeriv e m (fun y => direction he u y 0) x +
        direction he u x 0 * frameDeriv e m (fun y => direction he u y 0) x) +
        (direction he u x 1 * frameDeriv e m (fun y => direction he u y 1) x +
          direction he u x 1 * frameDeriv e m (fun y => direction he u y 1) x) :=
      (h0 m 1).symm.trans h5
    linarith
  have c0 (i k : Fin 3) : structureFunction he i i k x = 0 := by
    linarith [structureFunction_swap he i i k x]
  have c1 := structureFunction_swap he 0 1 (x := x)
  have c2 := structureFunction_swap he 0 2 (x := x)
  have c3 := structureFunction_swap he 1 2 (x := x)
  simp only [Fin.sum_univ_three] at h3
  have key {s t : ℝ} (h4 : direction he u x 0 * s + direction he u x 1 * t = 0)
      (h5 : -(direction he u x 1 * s) + direction he u x 0 * t = 0) : s = 0 ∧ t = 0 :=
    ⟨by linear_combination direction he u x 0 * h4 - direction he u x 1 * h5 - s * n1,
      by linear_combination direction he u x 1 * h4 + direction he u x 0 * h5 - t * n1⟩
  have k1 (l : Fin 3) : structureFunction he 0 2 l x = 0 ∧ structureFunction he 1 2 l x = 0 := by
    have e1 := h3 0 2 l
    have e2 := h3 1 2 l
    fin_cases l <;> simp [axisTurn, c0, h0, h2, d2] at e1 e2 <;> exact key e1 e2
  have e0 := h3 0 1 0
  have e1 := h3 0 1 1
  have e2 := h3 0 1 2
  simp [axisTurn, c0, h0, h2, d2, c1] at e0 e1 e2
  have k2 : structureFunction he 0 1 0 x =
      direction he u x 0 * frameDeriv e 0 (fun y => direction he u y 1) x -
        direction he u x 1 * frameDeriv e 0 (fun y => direction he u y 0) x := by
    linear_combination e0 + d4 1 - structureFunction he 0 1 0 x * n1
  have k3 : structureFunction he 0 1 1 x =
      direction he u x 0 * frameDeriv e 1 (fun y => direction he u y 1) x -
        direction he u x 1 * frameDeriv e 1 (fun y => direction he u y 0) x := by
    linear_combination e1 - d4 0 - structureFunction he 0 1 1 x * n1
  have k4 : structureFunction he 0 1 2 x = 0 := by
    linear_combination e2 - structureFunction he 0 1 2 x * n1
  refine ⟨fun i k => ?_, fun i k => ?_⟩
  · fin_cases i
    exacts [by simp [c2, k1], by simp [c3, k1], c0 2 k]
  · rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [frameLeviCivitaCoeff, c0, c1, c2, c3, k1, k2, k3, k4, n2, d2, d3]
    · linear_combination direction he u x 0 * d4 0 -
        frameDeriv e 0 (fun y => direction he u y 0) x * n1
    · linear_combination direction he u x 1 * d4 0 -
        frameDeriv e 0 (fun y => direction he u y 1) x * n1
    · linear_combination direction he u x 0 * d4 1 -
        frameDeriv e 1 (fun y => direction he u y 0) x * n1
    · linear_combination direction he u x 1 * d4 1 -
        frameDeriv e 1 (fun y => direction he u y 1) x * n1

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
theorem ne_zero_of_isRotatedFlatRegion {U : Set M} (h : IsRotatedFlatRegion he u U) (hx : x ∈ U) :
    u x ≠ 0 := fun h0 => by
  have h1 := h.sum_direction_sq x hx
  simp [direction, h0] at h1

section Bounded

/-- A function with positive derivative increases. -/
private theorem eventually_lt_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hd : 0 < d) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hd)
  filter_upwards [nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne') h, self_mem_nhdsWithin]
    with t h ht
  rw [slope_def_field, sub_zero] at h
  exact sub_pos.1 ((div_pos_iff_of_pos_right ht).1 h)

/-- A function which does not change along the ends is bounded on them by its values up to the
length one. -/
theorem le_of_frameDeriv_eq_zero (he : IsLocalFrameOn I E ∞ e univ) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hK : ∀ R, IsCompact {x | τ x ≤ R}) (hd : ∀ x, 0 < τ x → |frameDeriv e 2 τ x| = 1) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x, 0 < τ x → frameDeriv e 2 f x = 0) {C : ℝ}
    (hC : ∀ x, τ x ≤ 1 → f x ≤ C) (x : M) : f x ≤ C := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  by_contra! hx
  have hR : 1 < τ x := not_le.1 fun h1 => (hC x h1).not_gt hx
  -- the greatest value of the function less a small multiple of the length
  obtain ⟨ε, hε0, hε⟩ : ∃ ε, 0 < ε ∧ ε * (τ x - 1) < f x - C :=
    ⟨(f x - C) / τ x, div_pos (by linarith) (by linarith), by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith⟩
  have hg : ContMDiff I 𝓘(ℝ) ∞ fun y => f y - ε * τ y := hf.sub (contMDiff_const.mul hτ)
  have hK' : IsCompact ({y | τ y ≤ τ x} ∩ {y | 1 ≤ τ y}) :=
    (hK (τ x)).inter_right (isClosed_le continuous_const hτ.continuous)
  obtain ⟨p, ⟨hp, hp1⟩, hmax⟩ :=
    hK'.exists_isMaxOn ⟨x, le_refl (τ x), hR.le⟩ hg.continuous.continuousOn
  have hxp : f x - ε * τ x ≤ f p - ε * τ p := hmax ⟨le_refl (τ x), hR.le⟩
  have hp2 : 1 < τ p := by
    refine lt_of_le_of_ne hp1 fun h1 => ?_
    have h2 := hC p h1.symm.le
    rw [← h1] at hxp
    linarith
  -- along the last field of the frame the length decreases and the difference increases
  obtain ⟨γ, rfl, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0) (v := e 2)
    (((he.contMDiffOn 2).contMDiffAt (x := p) univ_mem).of_le (by simp))
  have hγd {k : M → ℝ} (hk : ContMDiff I 𝓘(ℝ) ∞ k) (s : ℝ) :
      HasDerivAt (fun t => k (γ (s * t))) (s * frameDeriv e 2 k (γ 0)) 0 := by
    have h1 := ((hk (γ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hγ.hasMFDerivAt
    have h2 : HasDerivAt (k ∘ γ) (frameDeriv e 2 k (γ 0)) (s * 0) := by
      rw [mul_zero, hasDerivAt_iff_hasFDerivAt]
      refine (hasMFDerivAt_iff_hasFDerivAt.1 h1).congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      show mfderiv I 𝓘(ℝ, ℝ) k (γ 0) ((1 : ℝ) • e 2 (γ 0)) = (1 : ℝ) • frameDeriv e 2 k (γ 0)
      rw [one_smul, one_smul]
      rfl
    have h3 := h2.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul s)
    rwa [mul_one, mul_comm] at h3
  set σ := -frameDeriv e 2 τ (γ 0) with hσ
  have hσ1 : σ * frameDeriv e 2 τ (γ 0) = -1 := by
    have h1 := hd (γ 0) (by linarith)
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs] at h1
    rw [hσ]
    linarith
  have h1 := hγd hf σ
  have h2 := hγd hτ σ
  rw [hf0 (γ 0) (by linarith), mul_zero] at h1
  rw [hσ1] at h2
  have h3 := eventually_lt_of_hasDerivAt (h1.sub (h2.const_mul ε)) (by linarith)
  have h4 := eventually_lt_of_hasDerivAt h2.neg (by norm_num)
  have h5 := (h2.continuousAt.eventually (lt_mem_nhds (by simpa using hp2))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t, h3, h4, h5⟩ := (h3.and (h4.and h5)).exists
  simp only [Pi.sub_apply, Pi.neg_apply, mul_zero, neg_lt_neg_iff] at h3 h4
  exact (hmax ⟨h4.le.trans hp, h5.le⟩).not_gt h3

omit [BoundarylessManifold I M] in
/-- The structure functions do not change along the ends. -/
theorem frameDeriv_structureFunction (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hc : ∀ x, 0 < τ x → ∀ i k, structureFunction he 2 i k x = 0) (hx : 0 < τ x)
    (i j k : Fin 3) : frameDeriv e 2 (structureFunction he i j k) x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hmin : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have he' (i : Fin 3) := ((he.contMDiffOn i).contMDiffAt (x := x) univ_mem).of_le hmin
  have h0 (i : Fin 3) : VectorField.mlieBracket I (e 2) (e i) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds hx] with y hy
    rw [he.coeff_sum_eq (VectorField.mlieBracket I (e 2) (e i)) (mem_univ y)]
    exact Finset.sum_eq_zero fun k _ => by
      rw [show he.coeff k y (VectorField.mlieBracket I (e 2) (e i) y) = 0 from
        hc y hy i k, zero_smul]
      rfl
  have h1 := VectorField.leibniz_identity_mlieBracket_apply (he' 2) (he' i) (he' j)
  have h2 : VectorField.mlieBracket I (VectorField.mlieBracket I (e 2) (e i)) (e j) x = 0 :=
    ((h0 i).mlieBracket_vectorField_eq (EventuallyEq.refl _ (e j))).trans
      (congrFun VectorField.mlieBracket_zero_left x)
  have h3 : VectorField.mlieBracket I (e i) (VectorField.mlieBracket I (e 2) (e j)) x = 0 :=
    ((EventuallyEq.refl _ (e i)).mlieBracket_vectorField_eq (h0 j)).trans
      (congrFun VectorField.mlieBracket_zero_right x)
  have h4 := h1.trans (congrArg₂ (· + ·) h2 h3)
  have h5 := mlieBracket_sum_fun_smul_right Finset.univ (e 2)
    (g := fun l => structureFunction he i j l) (Y := e) (x := x)
    (fun l => (contMDiff_structureFunction he i j l x).mdifferentiableAt (by simp))
    fun l => (he' l).mdifferentiableAt (by simp)
  rw [show (fun y => ∑ l, structureFunction he i j l y • e l y) =
    VectorField.mlieBracket I (e i) (e j) from funext fun y =>
      (he.coeff_sum_eq (VectorField.mlieBracket I (e i) (e j)) (mem_univ y)).symm, h4,
    add_zero] at h5
  have h6 (l : Fin 3) : VectorField.mlieBracket I (e 2) (e l) x = 0 := (h0 l).self_of_nhds
  simp only [h6, smul_zero, add_zero] at h5
  have h7 := congrArg (he.coeff k x) h5
  rw [he.coeff_sum_smul (mem_univ x), map_zero] at h7
  exact h7.symm

/-- **The frame of a manifold with flat cylindrical ends has bounded structure functions.** -/
theorem exists_abs_structureFunction_le (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hK : ∀ R, IsCompact {x | τ x ≤ R}) (hd : ∀ x, 0 < τ x → |frameDeriv e 2 τ x| = 1)
    (hc : ∀ x, 0 < τ x → ∀ i k, structureFunction he 2 i k x = 0) :
    ∃ C, ∀ i j k x, |structureFunction he i j k x| ≤ C := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs (i j k : Fin 3) := contMDiff_structureFunction he i j k
  have h1 (i j k : Fin 3) : ∃ C, ∀ x, |structureFunction he i j k x| ≤ C := by
    obtain ⟨C, hC⟩ :=
      (hK 1).exists_bound_of_continuousOn (hs i j k).continuous.continuousOn
    refine ⟨C, fun x => abs_le'.2 ⟨le_of_frameDeriv_eq_zero he hτ hK hd (hs i j k)
      (fun x hx => frameDeriv_structureFunction hτ hc hx i j k)
      (fun x hx => (le_abs_self _).trans (hC x hx)) x, ?_⟩⟩
    have h2 := le_of_frameDeriv_eq_zero he hτ hK hd (hs j i k)
      (fun x hx => frameDeriv_structureFunction hτ hc hx j i k) (C := C) (fun x hx => ?_) x
    · rwa [structureFunction_swap] at h2
    · rw [structureFunction_swap]
      exact (neg_le_abs _).trans (hC x hx)
  choose C hC using h1
  obtain ⟨B, hB⟩ := (finite_range fun p : Fin 3 × Fin 3 × Fin 3 => C p.1 p.2.1 p.2.2).bddAbove
  exact ⟨B, fun i j k x => (hC i j k x).trans (hB ⟨(i, j, k), rfl⟩)⟩

end Bounded

end Published3.Links
