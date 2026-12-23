/-
The flat unknot of Euclidean 3-space and its parallel cables.
-/
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.ThreadSum

/-!
# The flat unknot and its cables

The flat unknot of `ℝ³` is the round circle of radius `3/2` in the plane of the first two
coordinates, framed by the vertical annulus of heights `[-1, 1]` over it, so that its framing
has linking number zero with the circle.  Its parallel cable with `k` copies is an unlink of `k`
components, and its class in the Kauffman bracket skein module of `ℝ³` is `(-(A² + A⁻²)) ^ k`
times the class of the empty link.  Hence threading a polynomial along the flat unknot evaluates
the polynomial at the value `-(A² + A⁻²)` of a loop.

## Main definitions and results

* `Skein.SkeinModule.map_mk_cable`: induced maps send cables to cables.
* `Skein.planeCircleTurn`: the circle of radius `3/2` of the plane, with period `1`.
* `Skein.mk_cable_verticalBand_planeCircleTurn`: the classes of the cables of the vertical band
  over this circle in the thickened plane.
* `Skein.flatUnknotBand`: the band of the flat unknot of `ℝ³`.
* `Skein.isBandFamily_flatUnknotBand`, `Skein.bandSet_flatUnknotBand`: it is a family of one
  band, which sweeps out a round cylinder.
* `Skein.mk_cable_flatUnknotBand`: the classes of its cables.
* `Skein.threadSum_mk_cable_flatUnknotBand`: threading a polynomial along the flat unknot.
* `Skein.SkeinModule.smul_mk_empty_euclidean_eq_zero_iff`: in `ℝ³` a multiple of the class of the
  empty link vanishes only when the scalar does.
-/

open scoped Manifold ContDiff

namespace Skein

/-! ### Cables under embeddings -/

section MapCable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I ∞ M] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {R : Type*} [CommRing R]
  {A : Rˣ}

/-- The map induced by a smooth injective orientation-preserving map `j` sends the class of the
parallel cable of a family of bands to the class of the parallel cable of the images of the
bands, with the same multiplicities. -/
theorem SkeinModule.map_mk_cable [T2Space M'] [T2Space M] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Function.Injective j) (ho : o.Preserves o' j) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (k : Fin n → ℕ) :
    SkeinModule.map o o' R A j (SkeinModule.mk o R A (cable I b k)) =
      SkeinModule.mk o' R A (cable I' (fun i p => j (b i p)) k) := by
  refine SkeinModule.map_mk_of_coe_eq hj hinj ho ?_
  rw [coe_cable_eq_bandSet_cableBands (hb.comp_of_preserves hj hinj ho),
    coe_cable_eq_bandSet_cableBands hb, bandSet_cableBands_comp j b k]

end MapCable

/-! ### The circle of radius `3/2` of the plane, run once by the unit interval -/

/-- The circle of radius `3/2` of the plane, run once as the parameter runs over an interval of
length `1`. -/
noncomputable def planeCircleTurn (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeCircleAngle (2 * Real.pi * s)

/-- The circle `planeCircleTurn` is smooth. -/
theorem contDiff_planeCircleTurn : ContDiff ℝ ∞ planeCircleTurn :=
  contDiff_planeCircleAngle.comp (contDiff_const.mul contDiff_id)

/-- The circle `planeCircleTurn` has period `1`. -/
theorem periodic_planeCircleTurn : Function.Periodic planeCircleTurn 1 := by
  intro s
  unfold planeCircleTurn planeCircleAngle
  rw [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The circle `planeCircleTurn` is a regular curve. -/
theorem mfderiv_planeCircleTurn_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) planeCircleTurn t ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ planeCircleAngle (2 * Real.pi * t) :=
    contDiff_planeCircleAngle.differentiable (by simp) _
  have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hc : HasDerivAt planeCircleTurn
      ((2 * Real.pi) • deriv planeCircleAngle (2 * Real.pi * t)) t :=
    hd.hasDerivAt.scomp t hl
  rw [mfderiv_eq_fderiv] at h0
  have h1 : deriv planeCircleTurn t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, h0]
    rfl
  rw [hc.deriv] at h1
  have h2 : deriv planeCircleAngle (2 * Real.pi * t) = 0 :=
    (smul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne'
  exact fderiv_planeCircleAngle_ne_zero (2 * Real.pi * t) (fderiv_apply_one_eq_deriv.trans h2)

/-- The circle `planeCircleTurn` is simple: it takes the same value only at parameters that
differ by an integer. -/
theorem planeCircleTurn_eq_imp {t t' : ℝ} (h : planeCircleTurn t = planeCircleTurn t') :
    ∃ k : ℤ, t' = t + k := by
  unfold planeCircleTurn at h
  rw [← planeCircle_exp, ← planeCircle_exp] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (planeCircle_injective h)
  refine ⟨-m, ?_⟩
  have h0 : 2 * Real.pi * (t' + m - t) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 Real.two_pi_pos.ne'
  · push_cast
    linarith

/-- The image of `planeCircleTurn` is the circle of radius `3/2`. -/
theorem range_planeCircleTurn :
    Set.range planeCircleTurn = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) := by
  rw [← range_planeCircle]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * s), planeCircle_exp _⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
    unfold planeCircleTurn
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ← planeCircle_exp, Circle.exp_arg]

/-- In the thickened plane, `k` parallel copies of the vertical band of heights `[-1, 1]` over
the circle of radius `3/2` are `k` trivial framed knots: the class of the cable is
`(-(A² + A⁻²)) ^ k` times the class of the empty link. -/
theorem mk_cable_verticalBand_planeCircleTurn
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (R : Type*) [CommRing R]
    (A : Rˣ) (k : ℕ) :
    SkeinModule.mk (thickenedOrientation o) R A
        (cable ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (fun _ : Fin 1 => verticalBand planeCircleTurn (fun _ => 0) 1) fun _ => k) =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ k •
        SkeinModule.mk (thickenedOrientation o) R A ∅ := by
  haveI : T2Space (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have hid : ContMDiff (𝓡 2) (𝓡 2) ∞ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    contMDiff_id
  have hclass := curveClass_range_chartCircle o R A hid
    (fun x => by rw [mfderiv_id]; exact Function.bijective_id) Function.injective_id.injOn
  rw [range_chartCircle, Set.image_id, ← range_planeCircleTurn] at hclass
  rw [mk_cable_verticalBand_eq_pow o R A contDiff_planeCircleTurn.contMDiff
    periodic_planeCircleTurn mfderiv_planeCircleTurn_ne_zero
    (fun _ _ h => planeCircleTurn_eq_imp h) (fun _ => BoundarylessManifold.isInteriorPoint) k,
    hclass, ← neg_smul, _root_.smul_pow, one_pow, SkeinAlgebra.one_def, pow_two, pow_two]

/-! ### The flat unknot of `ℝ³` -/

/-- The band of the flat unknot of `ℝ³` with its framing of linking number zero: the vertical
annulus of heights `[-1, 1]` over the circle of radius `3/2` of the plane of the first two
coordinates, run once as the first parameter runs over an interval of length `1`. -/
noncomputable def flatUnknotBand : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun _ p =>
  !₂[3 / 2 * Real.cos (2 * Real.pi * p.1), 3 / 2 * Real.sin (2 * Real.pi * p.1), p.2]

/-- The band of the flat unknot is the image in `ℝ³` of the vertical band over the circle of
radius `3/2` of the thickened plane. -/
theorem flatUnknotBand_eq : flatUnknotBand = fun (_ : Fin 1) (p : ℝ × ℝ) =>
    joinEuclidean (verticalBand planeCircleTurn (fun _ => 0) 1 p) := by
  funext _ p
  ext i
  fin_cases i <;> simp [flatUnknotBand, joinEuclidean, planeCircleTurn, planeCircleAngle]

/-- The vertical band over the circle of radius `3/2` is a family of one band of the thickened
plane. -/
theorem isBandFamily_verticalBand_planeCircleTurn :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand planeCircleTurn (fun _ => 0) 1) :=
  (isBandFamily_verticalBand_standard contDiff_planeCircleTurn.contMDiff periodic_planeCircleTurn
    mfderiv_planeCircleTurn_ne_zero (fun _ _ h => planeCircleTurn_eq_imp h)
    fun _ => BoundarylessManifold.isInteriorPoint).1

/-- The band of the flat unknot is a family of one band of `ℝ³`. -/
theorem isBandFamily_flatUnknotBand : IsBandFamily (𝓡 3) flatUnknotBand := by
  rw [flatUnknotBand_eq]
  exact isBandFamily_verticalBand_planeCircleTurn.comp_of_preserves contMDiff_joinEuclidean
    injective_joinEuclidean preserves_joinEuclidean

/-- The band of the flat unknot sweeps out the round cylinder of radius `3/2` and heights
`[-1, 1]` around the third coordinate axis. -/
theorem bandSet_flatUnknotBand :
    bandSet flatUnknotBand =
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 9 / 4 ∧ |x 2| ≤ 1} := by
  ext x
  simp only [bandSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨?_, by simpa [flatUnknotBand] using ht⟩
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    simp only [flatUnknotBand, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · rintro ⟨h1, h2⟩
    have hx : (!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) := by
      rw [mem_sphere_three_halves_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    rw [← range_planeCircleTurn] at hx
    obtain ⟨s, hs⟩ := hx
    have h0 : 3 / 2 * Real.cos (2 * Real.pi * s) = x 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs
      simpa [planeCircleTurn, planeCircleAngle] using this
    have h1' : 3 / 2 * Real.sin (2 * Real.pi * s) = x 1 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hs
      simpa [planeCircleTurn, planeCircleAngle] using this
    refine ⟨0, s, x 2, h2, ?_⟩
    ext i
    fin_cases i <;> simp [flatUnknotBand, h0, h1']

/-- **The cables of the flat unknot are unlinks.**  In the skein module of `ℝ³` the class of the
parallel cable of the flat unknot with `k` copies is `(-(A² + A⁻²)) ^ k` times the class of the
empty link. -/
theorem mk_cable_flatUnknotBand (R : Type*) [CommRing R] (A : Rˣ) (k : Fin 1 → ℕ) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A (cable (𝓡 3) flatUnknotBand k) =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ k 0 •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  have hk : k = fun _ => k 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have h := congrArg (SkeinModule.map (thickenedOrientation (Manifold.Orientation.euclidean 2))
      (Manifold.Orientation.euclidean 3) R A joinEuclidean)
    (mk_cable_verticalBand_planeCircleTurn (Manifold.Orientation.euclidean 2) R A (k 0))
  rw [SkeinModule.map_mk_cable contMDiff_joinEuclidean injective_joinEuclidean
    preserves_joinEuclidean isBandFamily_verticalBand_planeCircleTurn, map_smul,
    SkeinModule.map_mk contMDiff_joinEuclidean injective_joinEuclidean preserves_joinEuclidean,
    FramedLink.map_empty, ← flatUnknotBand_eq, ← hk] at h
  exact h

/-- **Threading a polynomial along the flat unknot.**  In the skein module of `ℝ³`, the
combination of the classes of the cables of the flat unknot weighted by the coefficients of a
polynomial is the value of the polynomial at `-(A² + A⁻²)`, the value of a loop, times the class
of the empty link. -/
theorem threadSum_mk_cable_flatUnknotBand (R : Type*) [CommRing R] (A : Rˣ)
    (P : Fin 1 → Polynomial R) :
    (threadSum P fun k => SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
        (cable (𝓡 3) flatUnknotBand k)) =
      (P 0).eval (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  have h : (fun k : Fin 1 → ℕ => SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
      (cable (𝓡 3) flatUnknotBand k)) = fun k =>
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ (∑ i, k i) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
    funext k
    rw [mk_cable_flatUnknotBand R A k, Fin.sum_univ_one]
  rw [h, threadSum_pow_sum_smul, Fin.prod_univ_one]

/-- In the skein module of `ℝ³` a multiple of the class of the empty link vanishes only when
the scalar does. -/
theorem SkeinModule.smul_mk_empty_euclidean_eq_zero_iff {R : Type*} [CommRing R] (A : Rˣ)
    {c : R} :
    c • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h1 := congrArg (SkeinModule.bracketEquiv A) h
  rwa [map_smul, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty, map_zero, smul_eq_mul,
    mul_one] at h1

end Skein
