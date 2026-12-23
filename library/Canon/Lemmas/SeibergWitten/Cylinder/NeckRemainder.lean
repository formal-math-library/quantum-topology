/-
The Weitzenböck remainder over a flat neck whose frame turns about the axis of the neck.
-/
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat
import Canon.Lemmas.Manifold.FrameDerivLocal
import Canon.Lemmas.Manifold.FrameHodge.Harmonic

/-!
# The remainder on a neck with a turning frame

For the Levi-Civita spin connection of a frame the part of the remainder of the square of the
Dirac operator of first order cancels.  Over a flat neck let the frame be the turn of a flat
frame about its last field by an angle independent of that coordinate, the direction of `u` being
that of the first flat field.  Then the angle of the direction has differential
`t = n₀ dn₁ - n₁ dn₀`, the spin connection and the base connection are multiples of `t` along one
imaginary unit, and `dt = 0`, so the whole remainder vanishes.

## Main definitions

* `SeibergWitten.Cylinder.turningForm`: the form `t`.
* `SeibergWitten.Cylinder.IsTurningRegion`: such a region.

## Main results

* `SeibergWitten.sum_inner_squareRemainder_leviCivita`: the cancellation.
* `SeibergWitten.Cylinder.IsFlatRegion.isTurningRegion`,
  `SeibergWitten.Cylinder.IsRotatedFlatRegion.isTurningRegion`: flat regions and regions flat up
  to rotation are turning regions.
* `SeibergWitten.Cylinder.IsTurningRegion.sum_inner_spinorRemainder`: the remainder vanishes.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold Manifold.FrameHodge Filter

noncomputable section

namespace SeibergWitten

/-- **For the Levi-Civita spin connection the remainder has no part of first order.** -/
theorem sum_inner_squareRemainder_leviCivita (c : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hc : ∀ i j k, c i j k = -c j i k) (dS : Fin 3 → Fin 3 → ℍ[ℝ]) (f : ℍ[ℝ])
    (W : Fin 3 → ℍ[ℝ]) {S : Fin 3 → ℍ[ℝ]} (s0 : ∀ i, (S i).re = 0)
    (s1 : ∀ i, (S i).imI = (c i 1 2 - c 1 2 i + c 2 i 1) / 2)
    (s2 : ∀ i, (S i).imJ = (c i 2 0 - c 2 0 i + c 0 i 2) / 2)
    (s3 : ∀ i, (S i).imK = (c i 0 1 - c 0 1 i + c 1 i 0) / 2) :
    ∑ k, ⟪f, squareRemainder c (fun i => ∑ j, c j i j) S dS k (f, W)⟫ =
      ∑ k, cliffordCLM k f (leftCurvature c S dS k * f) := by
  have h0 : ∀ i k, c i i k = 0 := fun i k => by linarith [hc i i k]
  simp only [inner_squareRemainder, Fin.sum_univ_three]
  generalize leftCurvature c S dS 0 = L0
  generalize leftCurvature c S dS 1 = L1
  generalize leftCurvature c S dS 2 = L2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  simp [s0, s1, s2, s3, cliffordCLM_apply, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK, h0, hc 1 0, hc 2 0, hc 2 1]
  ring

namespace Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The differential `n₀ dn₁ - n₁ dn₀` of the angle of the direction, in the frame. -/
def turningForm (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (i : Fin 3)
    (x : M) : ℝ :=
  direction he u x 0 * frameDeriv e i (fun y => direction he u y 1) x
    - direction he u x 1 * frameDeriv e i (fun y => direction he u y 0) x

/-- A region over which the frame is the turn of a flat frame about its last field, by the angle
of the direction of `u`, which does not depend on the last coordinate. -/
structure IsTurningRegion (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (U : Set M) : Prop where
  isOpen : IsOpen U
  direction_two : ∀ x ∈ U, direction he u x 2 = 0
  turningForm_two : ∀ x ∈ U, turningForm he u 2 x = 0
  structureFunction_zero_one : ∀ x ∈ U, ∀ m,
    structureFunction he 0 1 m x = turningForm he u m x
  structureFunction_zero_two : ∀ x ∈ U, ∀ m, structureFunction he 0 2 m x = 0
  structureFunction_one_two : ∀ x ∈ U, ∀ m, structureFunction he 1 2 m x = 0

variable {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} {U : Set M}

/-- A flat region is a turning region. -/
theorem IsFlatRegion.isTurningRegion (hU : IsFlatRegion he u U) : IsTurningRegion he u U := by
  have ht : ∀ x ∈ U, ∀ i, turningForm he u i x = 0 := fun x hx i => by
    have h : ∀ j, frameDeriv e i (fun y => direction he u y j) x = 0 := fun j =>
      frameDeriv_eq_zero_of_eqOn hU.isOpen (fun y hy => by rw [hU.direction_eq y hy]) hx i
    simp [turningForm, h]
  exact ⟨hU.isOpen, fun x hx => by simp [hU.direction_eq x hx], fun x hx => ht x hx 2,
    fun x hx m => by rw [hU.structureFunction_eq x hx, ht x hx],
    fun x hx m => hU.structureFunction_eq x hx _ _ _,
    fun x hx m => hU.structureFunction_eq x hx _ _ _⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- On a turning region the derivative of the direction is orthogonal to it. -/
theorem IsTurningRegion.dot_frameDeriv_direction (hU : IsTurningRegion he u U)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {x : M} (hx : x ∈ U) (i : Fin 3) :
    direction he u x 0 * frameDeriv e i (fun y => direction he u y 0) x
      + direction he u x 1 * frameDeriv e i (fun y => direction he u y 1) x = 0 := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hc : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun y => direction he u y j := contMDiff_pi_space.1 hdir
  have h1 := frameDeriv_eq_zero_of_eqOn (e := e) (i := i) hU.isOpen (w := (1 : ℝ))
    (f := fun y => direction he u y 0 * direction he u y 0
      + direction he u y 1 * direction he u y 1) (fun y hy => by
        have := hn y
        rw [hU.direction_two y hy] at this
        linarith) hx
  have h2 := frameDeriv_fun_add e i
    ((((hc 0).mul (hc 0)).mdifferentiableAt (x := x) h0))
    ((((hc 1).mul (hc 1)).mdifferentiableAt (x := x) h0))
  have hp : ∀ j, frameDeriv e i (fun y => direction he u y j * direction he u y j) x =
      frameDeriv e i (fun y => direction he u y j) x * direction he u x j
        + direction he u x j * frameDeriv e i (fun y => direction he u y j) x := fun j =>
    frameDeriv_fun_bilin e i (ContinuousLinearMap.mul ℝ ℝ) ((hc j).mdifferentiableAt h0)
      ((hc j).mdifferentiableAt h0)
  have h3 := h2.symm.trans h1
  have h4 : frameDeriv e i (fun y => direction he u y 0 * direction he u y 0) x
      + frameDeriv e i (fun y => direction he u y 1 * direction he u y 1) x = 0 := h3
  rw [hp, hp] at h4
  linarith

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- On a turning region the angle has closed differential. -/
theorem IsTurningRegion.frameCurl_turningForm (hU : IsTurningRegion he u U)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {x : M} (hx : x ∈ U) (k : Fin 3) : frameCurl he (turningForm he u) k x = 0 := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hc : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun y => direction he u y j := contMDiff_pi_space.1 hdir
  have hd : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i fun y => direction he u y j) := fun i j =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hc j)
  -- the unit length
  have hperp := hU.dot_frameDeriv_direction hdir hn hx
  have hunit : direction he u x 0 ^ 2 + direction he u x 1 ^ 2 = 1 := by
    have := hn x
    rw [hU.direction_two x hx] at this
    linarith
  have hprod : ∀ i l, frameDeriv e i (turningForm he u l) x =
      (frameDeriv e i (fun y => direction he u y 0) x
          * frameDeriv e l (fun y => direction he u y 1) x
        + direction he u x 0 * frameDeriv e i (frameDeriv e l fun y => direction he u y 1) x)
      - (frameDeriv e i (fun y => direction he u y 1) x
          * frameDeriv e l (fun y => direction he u y 0) x
        + direction he u x 1 * frameDeriv e i (frameDeriv e l fun y => direction he u y 0) x) :=
    fun i l => by
    have h := frameDeriv_mul_sub_mul (e := e) i ((hc 0).mdifferentiableAt (x := x) h0)
      ((hd l 1).mdifferentiableAt (x := x) h0) ((hc 1).mdifferentiableAt (x := x) h0)
      ((hd l 0).mdifferentiableAt (x := x) h0)
    refine h.trans ?_
    ring
  have hk0 := frameCurl_frameDeriv he (hc 0) k x
  have hk1 := frameCurl_frameDeriv he (hc 1) k x
  simp only [frameCurl] at hk0 hk1 ⊢
  rw [hprod, hprod]
  simp only [turningForm, mul_sub, Fin.sum_univ_three] at hk0 hk1 ⊢
  set a := fun i => frameDeriv e i (fun y => direction he u y 0) x
  set b := fun i => frameDeriv e i (fun y => direction he u y 1) x
  have hp1 : direction he u x 0 * a (k + 1) + direction he u x 1 * b (k + 1) = 0 := hperp _
  have hp2 : direction he u x 0 * a (k + 2) + direction he u x 1 * b (k + 2) = 0 := hperp _
  have hw : a (k + 1) * b (k + 2) - a (k + 2) * b (k + 1) = 0 := by
    linear_combination (-(a (k + 1) * b (k + 2) - a (k + 2) * b (k + 1))) * hunit
      + (direction he u x 0 * b (k + 2) - direction he u x 1 * a (k + 2)) * hp1
      - (direction he u x 0 * b (k + 1) - direction he u x 1 * a (k + 1)) * hp2
  simp only [a, b] at hw
  linear_combination 2 * hw + direction he u x 0 * hk1 - direction he u x 1 * hk0

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The spin connection on a turning region. -/
theorem IsTurningRegion.spinCoeff_eq (hU : IsTurningRegion he u U) {x : M} (hx : x ∈ U)
    (i : Fin 3) : spinCoeff he i x = turningForm he u i x • -imQ (Pi.single 2 1) := by
  have hsw := fun i j k => structureFunction_swap he i j k x
  have h00 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hsw i i k]
  ext <;> simp [spinCoeff, frameLeviCivitaCoeff, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;>
    fin_cases i <;>
    simp [h00, hsw 1 0, hsw 2 0, hsw 2 1, hU.structureFunction_zero_one x hx,
      hU.structureFunction_zero_two x hx, hU.structureFunction_one_two x hx,
      hU.turningForm_two x hx]
  all_goals ring

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The base connection on a turning region. -/
theorem IsTurningRegion.baseConnection_eq (hU : IsTurningRegion he u U)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {x : M} (hperp : ∀ i, direction he u x 0 * frameDeriv e i (fun y => direction he u y 0) x
      + direction he u x 1 * frameDeriv e i (fun y => direction he u y 1) x = 0)
    (hx : x ∈ U) (i : Fin 3) :
    baseConnection he u i x = turningForm he u i x • ((1 / 2 : ℝ) • imQ (Pi.single 2 1)) := by
  have hm := hdir.mdifferentiableAt (x := x) (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hd : frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ fun j => frameDeriv e i (fun y => direction he u y j) x := by
    refine (frameDeriv_clm_apply e i imQCLM hm).trans (congrArg imQ (funext fun j => ?_))
    exact (frameDeriv_clm_apply e i
      (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j) hm).symm
  have h2 : frameDeriv e i (fun y => direction he u y 2) x = 0 :=
    frameDeriv_eq_zero_of_eqOn hU.isOpen hU.direction_two hx i
  have hp := hperp i
  simp only [baseConnection, hd, turningForm]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, h2, hU.direction_two x hx] <;> linarith

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The remainder vanishes on a turning region.** -/
theorem IsTurningRegion.sum_inner_spinorRemainder (hU : IsTurningRegion he u U)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {x : M} (hx : x ∈ U) (f : ℍ[ℝ]) (W : Fin 3 → ℍ[ℝ]) :
    ∑ k, ⟪f, spinorRemainder he u k x (f, W)⟫ = 0 := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hperp := fun y (hy : y ∈ U) => hU.dot_frameDeriv_direction hdir hn hy
  have hc : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun y => direction he u y j := contMDiff_pi_space.1 hdir
  have hts : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (turningForm he u l) := fun l =>
    ((hc 0).mul (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l) (hc 1))).sub
      ((hc 1).mul (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l) (hc 0)))
  -- derivatives of multiples of the angle
  have hderiv : ∀ (q : ℍ[ℝ]) (g : Fin 3 → M → ℍ[ℝ]),
      (∀ j, ∀ y ∈ U, g j y = turningForm he u j y • q) →
      ∀ i j, frameDeriv e i (g j) x = frameDeriv e i (turningForm he u j) x • q := by
    intro q g hg i j
    have hev : g j =ᶠ[𝓝 x]
        fun y => (ContinuousLinearMap.toSpanSingleton ℝ q) (turningForm he u j y) := by
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      rw [hg j y hy, ContinuousLinearMap.toSpanSingleton_apply]
    have h1 : frameDeriv e i (g j) x = frameDeriv e i
        (fun y => (ContinuousLinearMap.toSpanSingleton ℝ q) (turningForm he u j y)) x :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x)) hev.mfderiv_eq
    rw [h1, frameDeriv_clm_apply e i _ ((hts j).mdifferentiableAt h0),
      ContinuousLinearMap.toSpanSingleton_apply]
  have hspin := hderiv _ (spinCoeff he) fun j y hy => hU.spinCoeff_eq hy j
  have hbase := hderiv _ (baseConnection he u) fun j y hy =>
    hU.baseConnection_eq hdir (hperp y hy) hy j
  have hcurl := hU.frameCurl_turningForm hdir hn hx
  -- the curvature of the base gauge field
  have harea : ∀ k : Fin 3, curvature he u x 0 0 (k + 1) (k + 2) = 0 := fun k => by
    have h2 : ∀ i, frameDeriv e i (direction he u) x 2 = 0 := fun i =>
      (frameDeriv_clm_apply e i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) 2)
        (hdir.mdifferentiableAt h0)).symm.trans
        (frameDeriv_eq_zero_of_eqOn hU.isOpen hU.direction_two hx i)
    simp [curvature, dotProduct, cross_apply, Fin.sum_univ_three, h2, hU.direction_two x hx]
  have hflat : ∀ (q : ℍ[ℝ]) (k : Fin 3), frameDeriv e (k + 1) (turningForm he u (k + 2)) x • q
      - frameDeriv e (k + 2) (turningForm he u (k + 1)) x • q
      - ∑ m, structureFunction he (k + 1) (k + 2) m x • (turningForm he u m x • q) = 0 := by
    intro q k
    simp only [smul_smul, ← Finset.sum_smul, ← sub_smul]
    have h := hcurl k
    simp only [frameCurl] at h
    rw [h, zero_smul]
  have hrem : ∀ k, baseRemainder he u k x = 0 := fun k => by
    simp only [baseRemainder, rightCurvature, hbase, harea,
      hU.baseConnection_eq hdir (hperp x hx) hx, zero_smul, smul_zero, add_zero, hflat,
      smul_mul_smul_comm, mul_comm (turningForm he u (k + 2) x) (turningForm he u (k + 1) x),
      sub_self]
  have hleft : ∀ k, leftCurvature (fun i j m => structureFunction he i j m x)
      (fun i => spinCoeff he i x) (fun i j => frameDeriv e i (spinCoeff he j) x) k = 0 := fun k => by
    simp only [leftCurvature, hspin, hU.spinCoeff_eq hx, hflat, smul_zero, zero_add,
      smul_mul_smul_comm, mul_comm (turningForm he u (k + 2) x) (turningForm he u (k + 1) x),
      sub_self]
  have key := sum_inner_squareRemainder_leviCivita (fun i j m => structureFunction he i j m x)
    (fun i j k => structureFunction_swap he i j k x)
    (fun i j => frameDeriv e i (spinCoeff he j) x) f W (S := fun i => spinCoeff he i x)
    (fun i => rfl) (fun i => rfl) (fun i => rfl) (fun i => rfl)
  calc ∑ k, ⟪f, spinorRemainder he u k x (f, W)⟫
      = ∑ k, ⟪f, squareRemainder (fun i j m => structureFunction he i j m x)
          (fun i => ∑ j, structureFunction he j i j x) (fun i => spinCoeff he i x)
          (fun i j => frameDeriv e i (spinCoeff he j) x) k (f, W)⟫ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [spinorRemainder, hrem k, frameDivergence]
    _ = 0 := by
        rw [key]
        simp [hleft]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- A region flat up to rotation is a turning region. -/
theorem IsRotatedFlatRegion.isTurningRegion (h : IsRotatedFlatRegion he u U)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) : IsTurningRegion he u U := by
  have hzero : ∀ x ∈ U, ∀ j, frameDeriv e 2 (fun y => direction he u y j) x = 0 := fun x hx j => by
    have h1 := frameDeriv_clm_apply e 2 (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j)
      (hdir.mdifferentiableAt (x := x) (by simp))
    rw [h.frameDeriv_direction x hx, map_zero] at h1
    exact h1
  suffices key : ∀ x ∈ U, ∀ m, structureFunction he 0 1 m x = turningForm he u m x ∧
      structureFunction he 0 2 m x = 0 ∧ structureFunction he 1 2 m x = 0 by
    exact ⟨h.isOpen, h.direction_two, fun x hx => by simp [turningForm, hzero x hx],
      fun x hx m => (key x hx m).1, fun x hx m => (key x hx m).2.1,
      fun x hx m => (key x hx m).2.2⟩
  intro x hx m
  set S := h.opens
  set p : S := ⟨x, hx⟩
  have : Nonempty S := ⟨p⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set heS := isLocalFrameOn_opensFrame he S
  set he' := h.isLocalFrameOn_opensFlatFrame
  obtain ⟨j, hj, hsrc, hid⟩ := exists_identification_opensFrame (S := S) e
  have hp : p ∈ j.source := hsrc ▸ mem_univ p
  have hjp : j p = x := by rw [hj]
  have hS : ∀ k l n, structureFunction heS k l n p = structureFunction he k l n x := fun k l n => by
    rw [hid.structureFunction_eq (he := he) (he' := heS) hp, hjp]
  have hA : ∀ y : S, frameMatrix heS (opensFlatFrame S he u) y = axisTurn (direction he u y) :=
    fun y => h.frameMatrix_opensFlatFrame y
  have hc : ∀ n, ContMDiff I 𝓘(ℝ) ∞ fun y => direction he u y n := contMDiff_pi_space.1 hdir
  -- the derivatives of the turn along the turned fields
  have hd : ∀ (i : Fin 3) (g : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ g →
      frameDeriv (opensFlatFrame S he u) i (fun y : S => g y) p =
        ∑ k, axisTurn (direction he u x) i k * frameDeriv e k g x := fun i g hg => by
    have h1 : ∀ k, frameDeriv (opensFrame S e) k (g ∘ j) p = frameDeriv e k g x := fun k => by
      rw [hid.frameDeriv_comp hp k (hg.mdifferentiableAt (by simp)), hjp]
    rw [show (fun y : S => g y) = g ∘ j by rw [hj]; rfl]
    simp only [← h1]
    unfold frameDeriv opensFlatFrame
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl
  have hneg : ContMDiff I 𝓘(ℝ) ∞ fun y => -direction he u y 1 := (hc 1).neg
  have hnegd : ∀ k, frameDeriv e k (fun y => -direction he u y 1) x =
      -frameDeriv e k (fun y => direction he u y 1) x := fun k =>
    frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ ℝ) ((hc 1).mdifferentiableAt (by simp))
  have hconst : ∀ i (a : ℝ), frameDeriv (opensFlatFrame S he u) i (fun _ : S => a) p = 0 :=
    fun i a => frameDeriv_constant a i p
  have e0 := hd 0 _ (hc 0)
  have e1 := hd 1 _ (hc 0)
  have f1 := hd 1 _ (hc 1)
  have e2 := hd 2 _ (hc 0)
  have f2 := hd 2 _ (hc 1)
  have g0 := hd 0 _ hneg
  have g2 := hd 2 _ hneg
  have hz : ∀ n, frameDeriv e 2 (fun y => direction he u y n) x = 0 := hzero x hx
  have hu : direction he u x 0 ^ 2 + direction he u x 1 ^ 2 = 1 := by
    have := h.sum_direction_sq x hx
    rw [Fin.sum_univ_three, h.direction_two x hx] at this
    linarith
  have hU' : ∀ i k n, ∑ a, ∑ b, axisTurn (direction he u x) i a
      * axisTurn (direction he u x) k b * structureFunction he a b n x
        + frameDeriv (opensFlatFrame S he u) i (fun y : S => axisTurn (direction he u y) k n) p
        - frameDeriv (opensFlatFrame S he u) k (fun y : S => axisTurn (direction he u y) i n) p
          = 0 := fun i k n => by
    have h1 := sum_structureFunction_mul_frameMatrix heS he' i k n p
    simp only [h.structureFunction_opensFlatFrame, zero_mul, Finset.sum_const_zero, hS]
      at h1
    have hAf : ∀ k' n', (fun y => frameMatrix heS (opensFlatFrame h.opens he u) y k' n') =
        fun y : S => axisTurn (direction he u y) k' n' := fun k' n' => funext fun y => by rw [← hA y]
    rw [hAf, hAf, show frameMatrix heS (opensFlatFrame h.opens he u) p =
      axisTurn (direction he u x) from hA p] at h1
    exact h1.symm
  have hsw := fun a b c => structureFunction_swap he a b c x
  have h00 : ∀ a c, structureFunction he a a c x = 0 := fun a c => by linarith [hsw a a c]
  have k01 := hU' 0 1 m
  have k02 := hU' 0 2 m
  have k12 := hU' 1 2 m
  have hperp : ∀ i, direction he u x 0 * frameDeriv e i (fun y => direction he u y 0) x
      + direction he u x 1 * frameDeriv e i (fun y => direction he u y 1) x = 0 := fun i => by
    have h1 := frameDeriv_eq_zero_of_eqOn (e := e) h.isOpen (w := (1 : ℝ))
      (f := fun y => direction he u y 0 * direction he u y 0
        + direction he u y 1 * direction he u y 1) (fun y hy => by
          have := h.sum_direction_sq y hy
          rw [Fin.sum_univ_three, h.direction_two y hy] at this
          linarith) hx i
    have hm : ∀ n, MDifferentiableAt I 𝓘(ℝ) (fun y => direction he u y n) x := fun n =>
      (hc n).mdifferentiableAt (by simp)
    have h2 := frameDeriv_fun_add e i (((hc 0).mul (hc 0)).mdifferentiableAt (x := x) (by simp))
      (((hc 1).mul (hc 1)).mdifferentiableAt (x := x) (by simp))
    have h3 : frameDeriv e i (fun y => direction he u y 0 * direction he u y 0) x
        + frameDeriv e i (fun y => direction he u y 1 * direction he u y 1) x = 0 := h2.symm.trans h1
    have h4 : ∀ n, frameDeriv e i (fun y => direction he u y n * direction he u y n) x =
        frameDeriv e i (fun y => direction he u y n) x * direction he u x n
          + direction he u x n * frameDeriv e i (fun y => direction he u y n) x := fun n =>
      frameDeriv_fun_bilin e i (ContinuousLinearMap.mul ℝ ℝ) (hm n) (hm n)
    rw [h4, h4] at h3
    linarith
  have p0 := hperp 0
  have p1 := hperp 1
  simp only [axisTurn, Fin.sum_univ_three] at k01 k02 k12 e0 e1 f1 e2 f2 g0 g2
  simp [h00, hsw 1 0, hsw 2 0, hsw 2 1, hconst, hnegd, hz] at k01 k02 k12 e0 e1 f1 e2 f2 g0 g2
  refine ⟨?_, ?_, ?_⟩
  · fin_cases m <;> simp [turningForm, hz, hconst, e0, e1, f1, g0] at k01 ⊢
    · linear_combination k01 - structureFunction he 0 1 0 x * hu + p1
    · linear_combination k01 - structureFunction he 0 1 1 x * hu - p0
    · linear_combination k01 - structureFunction he 0 1 2 x * hu
  · fin_cases m <;> simp [hconst, e2, f2, g2] at k02 k12 ⊢ <;>
      linear_combination direction he u x 0 * k02 - direction he u x 1 * k12 -
        (structureFunction he 0 2 _ x) * hu
  · fin_cases m <;> simp [hconst, e2, f2, g2] at k02 k12 ⊢ <;>
      linear_combination direction he u x 1 * k02 + direction he u x 0 * k12 -
        (structureFunction he 1 2 _ x) * hu

end Cylinder

end SeibergWitten
