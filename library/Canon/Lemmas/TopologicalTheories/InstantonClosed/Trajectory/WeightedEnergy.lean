/-
Weighted energy inequalities for the squared norm of a velocity.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.FrameFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ImprovedKato
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.LocalEstimate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PowerRenormalisation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityMeanValue

/-!
# Weighted energy inequalities

A nonnegative family `u` on the cylinder with the Bochner and improved Kato inequalities of a
velocity, for a path of frames comparable to a fixed frame, gives for a weight `φ` at `u` with
primitive `Φ` a family `Φ(u)` to which the local estimate in the fixed frame applies: the density
of the moving volume turns the moving divergences into fixed ones and only enlarges the fluxes.
With the weights `powerWeight l k` the norm in `L²` of `χ² u φ` is bounded by integrals of first
order in `u φ`, with a constant polynomial in `k` and independent of the height `l`: the step of
Moser iteration.

## Main definitions

* `FarTopology.InstantonClosed.IsFrameComparable`: frames comparable to a fixed one.
* `FarTopology.InstantonClosed.IsFrameBochnerFamily`: the inequalities in moving frames;
  `FarTopology.InstantonClosed.IsBochnerFamily` for the frame itself.

## Main results

* `FarTopology.InstantonClosed.IsFrameComparable.isCutoffSubsolution`: from moving to fixed frame.
* `FarTopology.InstantonClosed.IsFrameBochnerFamily.isCutoffSubsolution_comp`: any weight.
* `FarTopology.InstantonClosed.IsFrameBochnerFamily.isCutoffSubsolution_renorm`: the
  renormalisation.
* `FarTopology.InstantonClosed.IsFrameBochnerFamily.sqrt_integral_power_le`: the powers.
* `FarTopology.InstantonClosed.exists_isBochnerFamily_velocity`: where the flow equation holds.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory Manifold

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

section Scalar

variable {l u : ℝ} {k : ℕ}

/-- The renormalisation is smooth at nonnegative arguments. -/
theorem contDiffAt_renorm (hu : 0 ≤ u) : ContDiffAt ℝ ∞ (renorm l) u :=
  (((contDiffAt_const.add (contDiffAt_id.div_const _)).sqrt (one_add_div_pos hu).ne').sub
    contDiffAt_const).const_smul (2 * l ^ 2)

/-- Its weight is smooth at nonnegative arguments. -/
theorem contDiffAt_renormWeight (hu : 0 ≤ u) : ContDiffAt ℝ ∞ (renormWeight l) u :=
  ((contDiffAt_const.add (contDiffAt_id.div_const _)).sqrt (one_add_div_pos hu).ne').inv
    (Real.sqrt_pos.2 (one_add_div_pos hu)).ne'

/-- The powers are smooth above `-l`. -/
theorem contDiffOn_powerWeight (hl : 0 < l) : ContDiffOn ℝ ∞ (powerWeight l k) (Ioi (-l)) := by
  refine (contDiffOn_id.div (contDiffOn_const.add (contDiffOn_id.div_const l)) fun v hv => ?_).pow k
  have : 0 < 1 + v / l := by
    rw [show (1 : ℝ) + v / l = (l + v) / l by field_simp]
    exact div_pos (by linarith [mem_Ioi.1 hv]) hl
  exact this.ne'

/-- Their primitives are smooth above `-l`. -/
theorem contDiffOn_powerPrimitive (hl : 0 < l) :
    ContDiffOn ℝ ∞ (powerPrimitive l k) (Ioi (-l)) := by
  have hc := (contDiffOn_powerWeight (k := k) hl).continuousOn
  have hd : ∀ v ∈ Ioi (-l), HasDerivAt (powerPrimitive l k) (powerWeight l k v) v := fun v hv =>
    intervalIntegral.integral_hasDerivAt_right
      ((hc.mono ((ordConnected_Ioi (a := -l)).uIcc_subset (mem_Ioi.2 (by linarith))
        hv)).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi v hv) (hc.continuousAt (isOpen_Ioi.mem_nhds hv))
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun v hv => (hd v hv).differentiableAt.differentiableWithinAt,
    (contDiffOn_powerWeight hl).congr fun v hv => (hd v hv).deriv⟩

/-- The primitive is nonnegative. -/
theorem powerPrimitive_nonneg (hl : 0 < l) (hu : 0 ≤ u) : 0 ≤ powerPrimitive l k u :=
  intervalIntegral.integral_nonneg hu fun _ hv => powerWeight_nonneg hl hv.1

/-- The weight times `u` is at most `k + 1` times the primitive. -/
theorem mul_powerWeight_le (hl : 0 < l) (hu : 0 ≤ u) :
    u * powerWeight l k u ≤ (k + 1) * powerPrimitive l k u := by
  set f := fun v => (k + 1) * powerPrimitive l k v - v * powerWeight l k v
  set f' := fun v => (k + 1) * powerWeight l k v - (1 * powerWeight l k v +
    v * (k * (v / (1 + v / l)) ^ (k - 1) * (1 / (1 + v / l) ^ 2)))
  have hd : ∀ v, 0 ≤ v → HasDerivAt f (f' v) v := fun v hv =>
    ((hasDerivAt_powerPrimitive hl hv).const_mul _).sub
      ((hasDerivAt_id v).mul (hasDerivAt_powerWeight hl hv))
  have hmono : MonotoneOn f (Icc 0 u) := monotoneOn_of_hasDerivWithinAt_nonneg (f' := f')
    (convex_Icc 0 u) (fun v hv => (hd v hv.1).continuousAt.continuousWithinAt)
    (fun v hv => (hd v (interior_subset hv).1).hasDerivWithinAt) fun v hv => by
      have := mul_deriv_powerWeight_le (k := k) hl (interior_subset hv).1
      simp only [f']
      linarith
  have h := hmono (left_mem_Icc.2 hu) (right_mem_Icc.2 hu) hu
  simp only [f, powerPrimitive, intervalIntegral.integral_same, mul_zero, zero_mul, sub_zero] at h
  simp only [powerPrimitive]
  linarith

end Scalar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Frames

variable {F : ℝ → OrientedFrame o} {R : ℝ} {S : Set ℝ}

/-- A path of frames is smooth against `e` and, at the times in `S`, comparable to it with the
factor `R`: in volume, in the entries of its matrix and in the squares of coefficients. -/
structure IsFrameComparable (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (R : ℝ)
    (S : Set ℝ) : Prop where
  /-- The matrices of the frames are smooth in time and point. -/
  smooth : ∀ a b, IsSmoothFamily fun t x => frameMatrix e.isFrame (F t).toFun x a b
  /-- The factor is at least one. -/
  one_le : 1 ≤ R
  /-- The volumes are comparable. -/
  frameRatio_le : ∀ t ∈ S, ∀ x, frameRatio e.isFrame (F t).toFun x ≤ R ∧
    1 ≤ R * frameRatio e.isFrame (F t).toFun x
  /-- The entries are bounded. -/
  abs_frameMatrix_le : ∀ t ∈ S, ∀ x a b, |frameMatrix e.isFrame (F t).toFun x a b| ≤ R
  /-- The squares of coefficients in `e` are bounded by those in the moving frame. -/
  sum_sq_le : ∀ t ∈ S, ∀ x (v : Fin 3 → ℝ),
    ∑ j, v j ^ 2 ≤ R * ∑ i, (∑ j, frameMatrix e.isFrame (F t).toFun x i j * v j) ^ 2

/-- The constant path is comparable to its frame with the factor one. -/
theorem isFrameComparable_const (e : OrientedFrame o) (S : Set ℝ) :
    IsFrameComparable e (fun _ => e) 1 S := by
  have h : ∀ x, frameMatrix e.isFrame e.toFun x = 1 := fun x => by
    ext i j
    rw [frameMatrix, Matrix.of_apply, e.isFrame.coeff_apply_of_mem (mem_univ x),
      ← e.isFrame.toBasisAt_coe (mem_univ x), Module.Basis.repr_self, Matrix.one_apply,
      Finsupp.single_apply]
  refine ⟨fun a b => (contMDiff_frameMatrix e.isFrame e.isFrame a b).comp contMDiff_snd, le_rfl,
    fun t _ x => by simp [frameRatio, h], fun t _ x a b => ?_, fun t _ x v => ?_⟩
  · simp only [h, Matrix.one_apply]
    split <;> norm_num
  · simp [h, Matrix.one_apply]

/-- The volume of a constant path does not move. -/
theorem volumeRate_const (e f : OrientedFrame o) (t : ℝ) (x : M) :
    volumeRate e (fun _ => f) t x = 0 := by
  rw [volumeRate, deriv_const, zero_div]

/-- **The divergence of a vector field given in a moving frame, in the fixed one.** -/
theorem frameDiv_sum_frameRatio [T2Space M] [CompactSpace M] (f : OrientedFrame o)
    {g : Fin 3 → M → ℝ} (hg : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (g i)) (x : M) :
    frameDiv e (fun j y =>
        ∑ i, g i y * (frameRatio e.isFrame f.toFun y * frameMatrix e.isFrame f.toFun y i j)) x =
      frameRatio e.isFrame f.toFun x * frameDiv f g x := by
  borelize M
  have ha : ∀ i j, MDifferentiableAt (𝓡 3) 𝓘(ℝ)
      (fun y => g i y * (frameRatio e.isFrame f.toFun y * frameMatrix e.isFrame f.toFun y i j))
      x := fun i j =>
    (((hg i).mul ((contMDiff_frameRatio e.isFrame f.isFrame).mul
      (contMDiff_frameMatrix e.isFrame f.isFrame i j))) x).mdifferentiableAt (by simp)
  have hs : ∀ j, frameDeriv e.toFun j (fun y => ∑ i,
      g i y * (frameRatio e.isFrame f.toFun y * frameMatrix e.isFrame f.toFun y i j)) x =
        ∑ i, frameDeriv e.toFun j (fun y =>
          g i y * (frameRatio e.isFrame f.toFun y * frameMatrix e.isFrame f.toFun y i j)) x :=
    fun j => by
      have h01 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y =>
          g 0 y * (frameRatio e.isFrame f.toFun y * frameMatrix e.isFrame f.toFun y 0 j) +
            g 1 y * (frameRatio e.isFrame f.toFun y * frameMatrix e.isFrame f.toFun y 1 j)) x :=
        (ha 0 j).add (ha 1 j)
      simp only [Fin.sum_univ_three]
      rw [frameDeriv_fun_add e.toFun j h01 (ha 2 j),
        frameDeriv_fun_add e.toFun j (ha 0 j) (ha 1 j)]
  simp only [frameDiv, hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_frameDeriv_mul_frameRatio_mul_frameMatrix e.isFrame f.isFrame i (hg i) x,
    ← frameRatio_mul_frameDivergence e.isFrame f.isFrame i x]
  ring

/-- The flux in time in the fixed frame of the flux `p` of `h` in a moving one. -/
def fixedTimeFlux (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (h p : ℝ → M → ℝ) (t : ℝ)
    (x : M) : ℝ :=
  deriv (fun s => h s x) t / 2 -
    frameRatio e.isFrame (F t).toFun x * (deriv (fun s => h s x) t / 2 - p t x)

/-- The flux along the fixed frame of the flux `q` of `h` along a moving one. -/
def fixedSpaceFlux (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (h : ℝ → M → ℝ)
    (q : Fin 3 → ℝ → M → ℝ) (j : Fin 3) (t : ℝ) (x : M) : ℝ :=
  frameDeriv e.toFun j (h t) x / 2 - ∑ i, (frameDeriv (F t).toFun i (h t) x / 2 - q i t x) *
    (frameRatio e.isFrame (F t).toFun x * frameMatrix e.isFrame (F t).toFun x i j)

variable [T2Space M] [CompactSpace M] {C a b : ℝ} {u h p G W θ χ : ℝ → M → ℝ}
  {q : Fin 3 → ℝ → M → ℝ}

/-- **An inequality in a moving frame is one in the fixed frame**, with larger fluxes and a
larger constant: its density of volume turns the moving divergences into the fixed ones. -/
theorem IsFrameComparable.isCutoffSubsolution (hF : IsFrameComparable e F R S) (hC : 0 ≤ C)
    (hreg : IsSmoothFamily h ∧ IsSmoothFamily p ∧ (∀ i, IsSmoothFamily (q i)) ∧
      IsSmoothFamily χ ∧ (Continuous fun z : ℝ × M => u z.1 z.2) ∧
      (Continuous fun z : ℝ × M => G z.1 z.2) ∧ (Continuous fun z : ℝ × M => W z.1 z.2) ∧
      Continuous fun z : ℝ × M => θ z.1 z.2)
    (hnn : ∀ t x, 0 ≤ u t x ∧ 0 ≤ h t x ∧ 0 ≤ W t x ∧ 0 ≤ θ t x)
    (hsupp : ∀ t ∉ Icc a b, ∀ x, χ t x = 0 ∧ θ t x = 0)
    (hone : ∀ t x, χ t x ≠ 0 → 1 ≤ θ t x) (hS : ∀ t x, χ t x ≠ 0 → t ∈ S)
    (hG : ∀ t ∈ S, ∀ x, 0 ≤ G t x)
    (hh : ∀ t ∈ S, ∀ x, deriv (fun s => h s x) t ^ 2 +
      ∑ i, frameDeriv (F t).toFun i (h t) x ^ 2 ≤ C * (h t x * G t x))
    (hpq : ∀ t ∈ S, ∀ x, p t x ^ 2 + ∑ i, q i t x ^ 2 ≤ C * (h t x * W t x))
    (hB : ∀ t ∈ S, ∀ x, G t x ≤
      (deriv (fun s => deriv (fun r => h r x) s) t +
          volumeRate e F t x * deriv (fun s => h s x) t + frameLaplacian (F t) (h t) x) / 2 -
        (deriv (fun s => p s x) t + volumeRate e F t x * p t x) -
        frameDiv (F t) (fun i => q i t) x + C * ((1 + √(u t x)) * h t x + W t x)) :
    IsCutoffSubsolution e (12 * R ^ 5 * C) a b u h (fixedTimeFlux e F h p)
      (fun t x => G t x / R) W θ χ (fixedSpaceFlux e F h q) := by
  obtain ⟨hhs, hp, hq, hχ, hu, hGc, hW, hθ⟩ := hreg
  have hR1 := hF.one_le
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hρ := isSmoothFamily_frameRatio hF.smooth
  have hht : IsSmoothFamily fun t x => deriv (fun s => h s x) t := contMDiff_timeDeriv hhs
  have hhi := isSmoothFamily_frameDeriv hF.smooth hhs
  have hp' : IsSmoothFamily (fixedTimeFlux e F h p) :=
    (hht.div_const 2).sub (hρ.mul ((hht.div_const 2).sub hp))
  have hq' : ∀ j, IsSmoothFamily (fixedSpaceFlux e F h q j) := fun j =>
    ((contMDiff_deriv_family e hhs j).div_const 2).sub (contMDiff_finsetSum fun i _ =>
      (((hhi i).div_const 2).sub (hq i)).mul (hρ.mul (hF.smooth i j)))
  have hGR : ∀ t ∈ S, ∀ x, C * (h t x * G t x) = R * C * (h t x * (G t x / R)) ∧
      0 ≤ C * (h t x * W t x) ∧ 0 ≤ C * (h t x * (G t x / R)) := fun t ht x =>
    ⟨by field_simp, mul_nonneg hC (mul_nonneg (hnn t x).2.1 (hnn t x).2.2.1),
      mul_nonneg hC (mul_nonneg (hnn t x).2.1 (div_nonneg (hG t ht x) hR.le))⟩
  have hR2 : R ≤ R ^ 5 ∧ R ^ 2 ≤ R ^ 5 ∧ R ^ 3 ≤ R ^ 5 ∧ R ^ 4 ≤ R ^ 5 := by
    refine ⟨le_self_pow₀ hR1 (by norm_num), ?_, ?_, ?_⟩ <;>
      exact pow_le_pow_right₀ hR1 (by norm_num)
  refine ⟨⟨hhs, hp', hq', hχ, hu, hGc.div_const R, hW, hθ⟩, hnn, hsupp, hone,
    fun t x hne => div_nonneg (hG t (hS t x hne) x) hR.le, fun t x hne => ?_,
    fun t x hne j => ?_, fun t x hne => ?_, fun t x hne j => ?_, fun t x hne => ?_⟩
  all_goals have ht := hS t x hne
  all_goals obtain ⟨hGR, hW0, hG0⟩ := hGR t ht x
  all_goals obtain ⟨hρR, hρ1⟩ := hF.frameRatio_le t ht x
  all_goals have hρ0 := frameRatio_pos e.isFrame (F t).isFrame x
  all_goals set ρ := frameRatio e.isFrame (F t).toFun x with hρdef
  · refine ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans
      (hh t ht x)).trans ?_
    rw [hGR]
    nlinarith
  · have hA : ∑ j, frameDeriv e.toFun j (h t) x ^ 2 ≤
        R * ∑ i, frameDeriv (F t).toFun i (h t) x ^ 2 := by
      simp only [frameDeriv_eq_sum_frameMatrix_smul e.isFrame (F t).toFun _ (h t), smul_eq_mul]
      exact hF.sum_sq_le t ht x _
    refine (Finset.single_le_sum (f := fun j => frameDeriv e.toFun j (h t) x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (hA.trans ?_)
    refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sq_nonneg _)).trans (hh t ht x))
      hR.le).trans ?_
    rw [hGR]
    nlinarith [mul_nonneg (pow_nonneg hR.le 5) hW0]
  · set d := deriv (fun s => h s x) t with hd
    have h1 : d ^ 2 ≤ R * C * (h t x * (G t x / R)) := hGR ▸
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans (hh t ht x)
    have h2 : p t x ^ 2 ≤ C * (h t x * W t x) :=
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans (hpq t ht x)
    have h3 : (1 - ρ) ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h4 : ρ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hρ0.le hρR 2
    calc fixedTimeFlux e F h p t x ^ 2 = ((1 - ρ) * (d / 2) + ρ * p t x) ^ 2 := by
          rw [fixedTimeFlux, ← hρdef, ← hd]; ring
      _ ≤ (1 - ρ) ^ 2 * d ^ 2 + 4 * ρ ^ 2 * p t x ^ 2 := by
          nlinarith [sq_nonneg ((1 - ρ) * (d / 2) - ρ * p t x)]
      _ ≤ R ^ 2 * (R * C * (h t x * (G t x / R))) + 4 * R ^ 2 * (C * (h t x * W t x)) := by
          gcongr
      _ ≤ R ^ 5 * (C * (h t x * (G t x / R))) + 4 * R ^ 5 * (C * (h t x * W t x)) := by
          rw [← mul_assoc (R ^ 2), ← mul_assoc (R ^ 2), ← pow_succ, mul_assoc (R ^ 3) C]
          exact add_le_add (mul_le_mul_of_nonneg_right hR2.2.2.1 hG0)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2.2.1 (by norm_num)) hW0)
      _ ≤ _ := by nlinarith [pow_pos hR 5]
  · set d := frameDeriv e.toFun j (h t) x
    set A := fun i => frameMatrix e.isFrame (F t).toFun x i j
    set g := fun i => frameDeriv (F t).toFun i (h t) x / 2 - q i t x
    have hD : d ^ 2 ≤ R * (R * C * (h t x * (G t x / R))) := by
      refine (Finset.single_le_sum (f := fun j => frameDeriv e.toFun j (h t) x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hGR ▸
        (le_add_of_nonneg_left (sq_nonneg _)).trans (hh t ht x)) hR.le)
      simp only [frameDeriv_eq_sum_frameMatrix_smul e.isFrame (F t).toFun _ (h t), smul_eq_mul]
      exact hF.sum_sq_le t ht x _
    have hg : ∑ i, g i ^ 2 ≤ R * C * (h t x * (G t x / R)) + 2 * (C * (h t x * W t x)) := by
      have e1 : ∀ i, g i ^ 2 ≤ frameDeriv (F t).toFun i (h t) x ^ 2 + 2 * q i t x ^ 2 := fun i => by
        simp only [g]
        nlinarith [sq_nonneg (frameDeriv (F t).toFun i (h t) x / 2 + q i t x),
          sq_nonneg (frameDeriv (F t).toFun i (h t) x)]
      refine (Finset.sum_le_sum fun i _ => e1 i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (hGR ▸ (le_add_of_nonneg_left (sq_nonneg _)).trans (hh t ht x))
        (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sq_nonneg _)).trans (hpq t ht x))
          two_pos.le)
    have hA : ∑ i, (ρ * A i) ^ 2 ≤ 3 * R ^ 4 := by
      refine (Finset.sum_le_sum (g := fun _ => R ^ 4) fun i _ => ?_).trans_eq (by simp)
      rw [mul_pow, show R ^ 4 = R ^ 2 * R ^ 2 by ring, ← sq_abs (A i)]
      exact mul_le_mul (pow_le_pow_left₀ hρ0.le hρR 2)
        (pow_le_pow_left₀ (abs_nonneg _) (hF.abs_frameMatrix_le t ht x i j) 2) (sq_nonneg _)
        (by positivity)
    calc fixedSpaceFlux e F h q j t x ^ 2 = (d / 2 - ∑ i, g i * (ρ * A i)) ^ 2 := rfl
      _ ≤ d ^ 2 + 2 * (∑ i, g i * (ρ * A i)) ^ 2 := by
          nlinarith [sq_nonneg (d / 2 + ∑ i, g i * (ρ * A i)), sq_nonneg d]
      _ ≤ R * (R * C * (h t x * (G t x / R))) + 2 * ((∑ i, g i ^ 2) * ∑ i, (ρ * A i) ^ 2) := by
          gcongr
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ R * (R * C * (h t x * (G t x / R))) +
          2 * ((R * C * (h t x * (G t x / R)) + 2 * (C * (h t x * W t x))) * (3 * R ^ 4)) := by
          have : 0 ≤ R * C * (h t x * (G t x / R)) + 2 * (C * (h t x * W t x)) :=
            (Finset.sum_nonneg fun i _ => sq_nonneg (g i)).trans hg
          gcongr
      _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_right hR2.2.1 hG0,
            mul_le_mul_of_nonneg_right hR2.2.2.2 hW0, mul_nonneg (pow_nonneg hR.le 5) hG0]
  · have hd2 : HasDerivAt (fun s => frameRatio e.isFrame (F s).toFun x *
        (deriv (fun r => h r x) s / 2 - p s x))
        (volumeRate e F t x * ρ * (deriv (fun r => h r x) t / 2 - p t x) +
          ρ * (deriv (fun s => deriv (fun r => h r x) s) t / 2 - deriv (fun s => p s x) t)) t :=
      (hasDerivAt_frameRatio hF.smooth t x).fun_mul
        ((((contDiff_time hht x).differentiable (by simp) t).hasDerivAt.div_const 2).sub
          ((contDiff_time hp x).differentiable (by simp) t).hasDerivAt)
    have hdp : deriv (fun s => fixedTimeFlux e F h p s x) t =
        deriv (fun s => deriv (fun r => h r x) s) t / 2 -
          (volumeRate e F t x * ρ * (deriv (fun r => h r x) t / 2 - p t x) +
          ρ * (deriv (fun s => deriv (fun r => h r x) s) t / 2 - deriv (fun s => p s x) t)) :=
      ((((contDiff_time hht x).differentiable (by simp) t).hasDerivAt.div_const 2).sub hd2).deriv
    have hgs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
        fun y => frameDeriv (F t).toFun i (h t) y / 2 - q i t y := fun i =>
      (contMDiff_slice (hhi i) t).div_const 2 |>.sub (contMDiff_slice (hq i) t)
    have hQ := frameDiv_sum_frameRatio (e := e) (F t) hgs x
    have hdq : frameDiv e (fun j => fixedSpaceFlux e F h q j t) x =
        frameLaplacian e (h t) x / 2 - ρ * (frameLaplacian (F t) (h t) x / 2 -
          frameDiv (F t) (fun i => q i t) x) := by
      have hm : ∀ i, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => q i t y) x := fun i =>
        (contMDiff_slice (hq i) t x).mdifferentiableAt (by simp)
      have hm1 : ∀ i, MDifferentiableAt (𝓡 3) 𝓘(ℝ)
          (fun y => frameDeriv (F t).toFun i (h t) y / 2) x := fun i =>
        ((contMDiff_slice (hhi i) t).div_const 2 x).mdifferentiableAt (by simp)
      have hm2 : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ)
          (fun y => frameDeriv e.toFun j (h t) y / 2) x := fun j =>
        ((contMDiff_slice (contMDiff_deriv_family e hhs j) t).div_const 2 x).mdifferentiableAt
          (by simp)
      have hm3 : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => ∑ i,
          (frameDeriv (F t).toFun i (h t) y / 2 - q i t y) *
            (frameRatio e.isFrame (F t).toFun y * frameMatrix e.isFrame (F t).toFun y i j)) x :=
        fun j => (contMDiff_finsetSum (fun i _ => (hgs i).mul
          ((contMDiff_frameRatio e.isFrame (F t).isFrame).mul
            (contMDiff_frameMatrix e.isFrame (F t).isFrame i j))) x).mdifferentiableAt (by simp)
      have hs1 : ∀ (e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (i : Fin 3) {f g : M → ℝ},
          MDifferentiableAt (𝓡 3) 𝓘(ℝ) f x → MDifferentiableAt (𝓡 3) 𝓘(ℝ) g x →
            frameDeriv e' i (fun y => f y - g y) x =
              frameDeriv e' i f x - frameDeriv e' i g x := fun e' i f g hf hg => by
        have hn : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => (-1 : ℝ) * g y) x :=
          mdifferentiableAt_const.mul hg
        rw [show (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y from funext fun y => by ring,
          frameDeriv_fun_add e' i hf hn, frameDeriv_fun_mul e' i mdifferentiableAt_const hg,
          frameDeriv_fun_const]
        ring
      have hs2 : ∀ (e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (i : Fin 3) {f : M → ℝ},
          MDifferentiableAt (𝓡 3) 𝓘(ℝ) f x →
            frameDeriv e' i (fun y => f y / 2) x = frameDeriv e' i f x / 2 := fun e' i f hf => by
        simp only [div_eq_mul_inv]
        rw [frameDeriv_fun_mul e' i hf mdifferentiableAt_const, frameDeriv_fun_const]
        ring
      have hh2 : ∀ i, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => frameDeriv (F t).toFun i (h t) y) x :=
        fun i => (contMDiff_slice (hhi i) t x).mdifferentiableAt (by simp)
      have hh3 : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => frameDeriv e.toFun j (h t) y) x :=
        fun j => (contMDiff_slice (contMDiff_deriv_family e hhs j) t x).mdifferentiableAt (by simp)
      have hR : frameDiv (F t) (fun i y => frameDeriv (F t).toFun i (h t) y / 2 - q i t y) x =
          frameLaplacian (F t) (h t) x / 2 - frameDiv (F t) (fun i => q i t) x := by
        simp only [frameDiv, frameLaplacian, hs1 _ _ (hm1 _) (hm _), hs2 _ _ (hh2 _),
          Fin.sum_univ_three]
        ring
      rw [← hR, hρdef, ← hQ]
      have he : ∀ j, frameDeriv e.toFun j (fixedSpaceFlux e F h q j t) x =
          frameDeriv e.toFun j (frameDeriv e.toFun j (h t)) x / 2 - frameDeriv e.toFun j
            (fun y => ∑ i, (frameDeriv (F t).toFun i (h t) y / 2 - q i t y) *
              (frameRatio e.isFrame (F t).toFun y * frameMatrix e.isFrame (F t).toFun y i j))
            x := fun j =>
        (hs1 e.toFun j (hm2 j) (hm3 j)).trans (by rw [hs2 e.toFun j (hh3 j)])
      simp only [frameDiv, frameLaplacian, he]
      simp only [fixedSpaceFlux, Fin.sum_univ_three]
      ring
    rw [hdp, hdq, div_le_iff₀ hR]
    obtain ⟨hu0, hh0, hW1, -⟩ := hnn t x
    have hb := mul_le_mul_of_nonneg_left (hB t ht x) hρ0.le
    have hGρ : G t x ≤ R * (ρ * G t x) := by nlinarith [hG t ht x]
    have hCE : 0 ≤ C * ((1 + √(u t x)) * h t x + W t x) := by positivity
    have hρC : ρ * (C * ((1 + √(u t x)) * h t x + W t x)) ≤
        12 * R ^ 5 * C * ((1 + √(u t x)) * h t x + W t x) := by
      nlinarith [mul_le_mul_of_nonneg_right (hρR.trans hR2.1) hCE,
        mul_nonneg (pow_nonneg hR.le 5) hCE]
    refine hGρ.trans ?_
    rw [mul_comm _ R]
    exact mul_le_mul_of_nonneg_left (by linarith) hR.le

end Frames

/-- The derivative along the frame of a function of a function. -/
theorem frameDeriv_comp_scalar {Φ : ℝ → ℝ} {d : ℝ} {f : M → ℝ} {x : M}
    (hΦ : HasDerivAt Φ d (f x)) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f x) (i : Fin 3) :
    frameDeriv e.toFun i (fun y => Φ (f y)) x = d * frameDeriv e.toFun i f x := by
  have h := ((hasMFDerivAt_iff_hasFDerivAt.mpr hΦ.hasFDerivAt).comp x hf.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L (e.toFun i x)) h).trans ?_
  exact mul_comm _ _

/-- A family `u` with majorant `N`, flux `(p, q)` and error `W` satisfies at the times in `S` the
inequalities of the squared norm of a velocity in the moving frames `F`, which are comparable to
`e` with the factor `R`; the rate of the moving volume enters the operators. -/
structure IsFrameBochnerFamily (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (R C : ℝ)
    (S : Set ℝ) (u p N W : ℝ → M → ℝ) (q : Fin 3 → ℝ → M → ℝ) : Prop where
  /-- The frames are comparable to `e`. -/
  frame : IsFrameComparable e F R S
  /-- Smoothness and continuity. -/
  regular : IsSmoothFamily u ∧ IsSmoothFamily p ∧ (∀ i, IsSmoothFamily (q i)) ∧
    (Continuous fun z : ℝ × M => N z.1 z.2) ∧ Continuous fun z : ℝ × M => W z.1 z.2
  /-- The signs. -/
  nonneg : ∀ t x, 0 ≤ u t x ∧ 0 ≤ N t x ∧ 0 ≤ W t x
  /-- The Kato inequality. -/
  sq_deriv_le : ∀ t ∈ S, ∀ x, deriv (fun s => u s x) t ^ 2 +
    ∑ i, frameDeriv (F t).toFun i (u t) x ^ 2 ≤ 4 * (u t x * N t x)
  /-- The flux is small. -/
  sq_flux_le : ∀ t ∈ S, ∀ x, p t x ^ 2 + ∑ i, q i t x ^ 2 ≤ C * (u t x * W t x)
  /-- The improved Kato inequality. -/
  kato : ∀ t ∈ S, ∀ x, 3 / 8 * (deriv (fun s => u s x) t ^ 2 +
    ∑ i, frameDeriv (F t).toFun i (u t) x ^ 2) ≤
      26 / 25 * (u t x * N t x) + C * (u t x * (u t x + W t x))
  /-- The Bochner inequality. -/
  bochner : ∀ t ∈ S, ∀ x, 24 / 25 * N t x +
    (deriv (fun s => p s x) t + volumeRate e F t x * p t x) +
    frameDiv (F t) (fun i => q i t) x - C * ((1 + √(u t x)) * u t x + W t x) ≤
      (deriv (fun s => deriv (fun r => u r x) s) t +
        volumeRate e F t x * deriv (fun s => u s x) t + frameLaplacian (F t) (u t) x) / 2

/-- The inequalities in the frame `e` itself. -/
abbrev IsBochnerFamily (e : OrientedFrame o) (C : ℝ) (S : Set ℝ) (u p N W : ℝ → M → ℝ)
    (q : Fin 3 → ℝ → M → ℝ) : Prop :=
  IsFrameBochnerFamily e (fun _ => e) 1 C S u p N W q

variable [T2Space M] [CompactSpace M] {F : ℝ → OrientedFrame o} {R : ℝ}
  {C C₀ c κ D a b l : ℝ} {S : Set ℝ} {u p N W θ χ : ℝ → M → ℝ}
  {q : Fin 3 → ℝ → M → ℝ} {Φ φ ψ : ℝ → ℝ}

/-- The derivatives in the four directions, as one family. -/
theorem IsFrameBochnerFamily.sum_cons (f g : ℝ) (F G : Fin 3 → ℝ) :
    ∑ i, (Fin.cons f F : Fin 4 → ℝ) i * (Fin.cons g G : Fin 4 → ℝ) i = f * g + ∑ i, F i * G i := by
  simp [Fin.sum_univ_succ (n := 3)]

/-- The squares in the four directions. -/
theorem IsFrameBochnerFamily.sum_cons_sq (f : ℝ) (F : Fin 3 → ℝ) :
    ∑ i, (Fin.cons f F : Fin 4 → ℝ) i ^ 2 = f ^ 2 + ∑ i, F i ^ 2 := by
  simp [Fin.sum_univ_succ (n := 3)]

/-- **A weight of a family with the inequalities of a velocity gives a subsolution.** -/
theorem IsFrameBochnerFamily.isCutoffSubsolution_comp
    (hd : IsFrameBochnerFamily e F R C S u p N W q)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hΦs : ∀ v, 0 ≤ v → ContDiffAt ℝ ∞ Φ v) (hφs : ∀ v, 0 ≤ v → ContDiffAt ℝ ∞ φ v)
    (hΦd : ∀ v, 0 ≤ v → HasDerivAt Φ (φ v) v) (hφd : ∀ v, 0 ≤ v → HasDerivAt φ (ψ v) v)
    (hΦ0 : ∀ v, 0 ≤ v → 0 ≤ Φ v) (hφ0 : ∀ v, 0 ≤ v → 0 ≤ φ v)
    (hκ : ∀ v, 0 ≤ v → v * φ v ≤ κ * Φ v) (hc : 0 < c)
    (hpt : ∀ t ∈ S, ∀ x, c * (φ (u t x) * N t x) ≤
      φ (u t x) * ((deriv (fun s => deriv (fun r => u r x) s) t +
          volumeRate e F t x * deriv (fun s => u s x) t + frameLaplacian (F t) (u t) x) / 2) +
        ψ (u t x) / 2 * (deriv (fun s => u s x) t ^ 2 +
          ∑ i, frameDeriv (F t).toFun i (u t) x ^ 2) -
        (φ (u t x) * (deriv (fun s => p s x) t + volumeRate e F t x * p t x +
            frameDiv (F t) (fun i => q i t) x) +
          ψ (u t x) * (deriv (fun s => u s x) t * p t x +
            ∑ i, frameDeriv (F t).toFun i (u t) x * q i t x)) +
        φ (u t x) * (D * ((1 + √(u t x)) * u t x + W t x)))
    (h1 : 4 * κ ≤ C₀ * c) (h2 : C * κ ≤ C₀) (h3 : D * κ ≤ C₀) (h4 : D ≤ C₀)
    (hχ : IsSmoothFamily χ) (hθ : Continuous fun z : ℝ × M => θ z.1 z.2)
    (hθ0 : ∀ t x, 0 ≤ θ t x) (hsupp : ∀ t ∉ Icc a b, ∀ x, χ t x = 0 ∧ θ t x = 0)
    (hone : ∀ t x, χ t x ≠ 0 → 1 ≤ θ t x) (hS : ∀ t x, χ t x ≠ 0 → t ∈ S) :
    IsCutoffSubsolution e (12 * R ^ 5 * C₀) a b u (fun t x => Φ (u t x))
      (fixedTimeFlux e F (fun t x => Φ (u t x)) fun t x => φ (u t x) * p t x)
      (fun t x => c * (φ (u t x) * N t x) / R) (fun t x => φ (u t x) * W t x) θ χ
      (fixedSpaceFlux e F (fun t x => Φ (u t x)) fun i t x => φ (u t x) * q i t x) := by
  obtain ⟨hu, hp, hq, hNc, hWc⟩ := hd.regular
  have hu0 : ∀ t x, 0 ≤ u t x := fun t x => (hd.nonneg t x).1
  have hΦu : IsSmoothFamily fun t x => Φ (u t x) := fun z =>
    (hΦs _ (hu0 z.1 z.2)).comp_contMDiffAt (f := fun z : ℝ × M => u z.1 z.2) (hu z)
  have hφu : IsSmoothFamily fun t x => φ (u t x) := fun z =>
    (hφs _ (hu0 z.1 z.2)).comp_contMDiffAt (f := fun z : ℝ × M => u z.1 z.2) (hu z)
  have hφc : Continuous fun z : ℝ × M => φ (u z.1 z.2) := hφu.continuous
  have hdt : ∀ t x, HasDerivAt (fun s => u s x) (deriv (fun s => u s x) t) t := fun t x =>
    ((contDiff_time hu x).differentiable (by simp) t).hasDerivAt
  have hdtΦ : ∀ t x, HasDerivAt (fun s => Φ (u s x))
      (φ (u t x) * deriv (fun s => u s x) t) t := fun t x =>
    (hΦd _ (hu0 t x)).comp t (hdt t x)
  have hdtφ : ∀ t x, HasDerivAt (fun s => φ (u s x))
      (ψ (u t x) * deriv (fun s => u s x) t) t := fun t x =>
    (hφd _ (hu0 t x)).comp t (hdt t x)
  have hmd : ∀ t x, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (u t) x := fun t x =>
    (contMDiff_slice hu t x).mdifferentiableAt (by simp)
  have hdiΦ : ∀ t x i, frameDeriv (F t).toFun i (fun y => Φ (u t y)) x =
      φ (u t x) * frameDeriv (F t).toFun i (u t) x := fun t x i =>
    frameDeriv_comp_scalar (hΦd _ (hu0 t x)) (hmd t x) i
  have hdiφ : ∀ t x i, frameDeriv (F t).toFun i (fun y => φ (u t y)) x =
      ψ (u t x) * frameDeriv (F t).toFun i (u t) x := fun t x i =>
    frameDeriv_comp_scalar (hφd _ (hu0 t x)) (hmd t x) i
  have hC₀ : 0 ≤ C₀ := hD.trans h4
  refine hd.frame.isCutoffSubsolution (u := u) (h := fun t x => Φ (u t x))
    (p := fun t x => φ (u t x) * p t x) (G := fun t x => c * (φ (u t x) * N t x))
    (W := fun t x => φ (u t x) * W t x) (q := fun i t x => φ (u t x) * q i t x) hC₀
    ⟨hΦu, hφu.mul hp, fun i => hφu.mul (hq i), hχ, hu.continuous,
      continuous_const.mul (hφc.mul hNc), hφc.mul hWc, hθ⟩
    (fun t x => ⟨hu0 t x, hΦ0 _ (hu0 t x), mul_nonneg (hφ0 _ (hu0 t x)) (hd.nonneg t x).2.2,
      hθ0 t x⟩) hsupp hone hS (fun t _ x => mul_nonneg hc.le
      (mul_nonneg (hφ0 _ (hu0 t x)) (hd.nonneg t x).2.1))
    (fun t ht x => ?_) (fun t ht x => ?_) fun t ht x => ?_
  all_goals have hf := hφ0 _ (hu0 t x)
  all_goals have hN := (hd.nonneg t x).2.1
  all_goals have hW := (hd.nonneg t x).2.2
  all_goals have hP := hΦ0 _ (hu0 t x)
  all_goals have hk := hκ _ (hu0 t x)
  · rw [(hdtΦ t x).deriv]
    simp only [hdiΦ, mul_pow, ← Finset.mul_sum, ← mul_add]
    calc φ (u t x) ^ 2 * (deriv (fun s => u s x) t ^ 2 +
          ∑ i, frameDeriv (F t).toFun i (u t) x ^ 2)
        ≤ φ (u t x) ^ 2 * (4 * (u t x * N t x)) :=
          mul_le_mul_of_nonneg_left (hd.sq_deriv_le t ht x) (sq_nonneg _)
      _ = 4 * (u t x * φ (u t x)) * (φ (u t x) * N t x) := by ring
      _ ≤ 4 * (κ * Φ (u t x)) * (φ (u t x) * N t x) := by gcongr
      _ = 4 * κ * (Φ (u t x) * (φ (u t x) * N t x)) := by ring
      _ ≤ C₀ * c * (Φ (u t x) * (φ (u t x) * N t x)) := by gcongr
      _ = _ := by ring
  · simp only [mul_pow, ← Finset.mul_sum, ← mul_add]
    calc φ (u t x) ^ 2 * (p t x ^ 2 + ∑ i, q i t x ^ 2)
        ≤ φ (u t x) ^ 2 * (C * (u t x * W t x)) :=
          mul_le_mul_of_nonneg_left (hd.sq_flux_le t ht x) (sq_nonneg _)
      _ = C * (u t x * φ (u t x)) * (φ (u t x) * W t x) := by ring
      _ ≤ C * (κ * Φ (u t x)) * (φ (u t x) * W t x) := by gcongr
      _ = C * κ * (Φ (u t x) * (φ (u t x) * W t x)) := by ring
      _ ≤ _ := by gcongr
  · have h := hpt t ht x
    have ht2 : deriv (fun s => deriv (fun r => Φ (u r x)) s) t =
        φ (u t x) * deriv (fun s => deriv (fun r => u r x) s) t +
          ψ (u t x) * deriv (fun s => u s x) t ^ 2 := by
      rw [show (fun s => deriv (fun r => Φ (u r x)) s) =
        fun s => φ (u s x) * deriv (fun r => u r x) s from funext fun s => (hdtΦ s x).deriv]
      rw [((hdtφ t x).fun_mul (((contDiff_time (contMDiff_timeDeriv hu) x).differentiable
        (by simp) t).hasDerivAt)).deriv]
      ring
    have hdp : deriv (fun s => φ (u s x) * p s x) t = φ (u t x) * deriv (fun s => p s x) t +
        ψ (u t x) * (deriv (fun s => u s x) t * p t x) := by
      rw [((hdtφ t x).fun_mul (((contDiff_time hp x).differentiable (by simp) t).hasDerivAt)).deriv]
      ring
    have hφmd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => φ (u t y)) x :=
      (contMDiff_slice hφu t x).mdifferentiableAt (by simp)
    have hi2 : ∀ i, frameDeriv (F t).toFun i
        (fun y => frameDeriv (F t).toFun i (fun y => Φ (u t y)) y) x =
        φ (u t x) * frameDeriv (F t).toFun i (frameDeriv (F t).toFun i (u t)) x +
          ψ (u t x) * frameDeriv (F t).toFun i (u t) x ^ 2 := fun i => by
      rw [show (fun y => frameDeriv (F t).toFun i (fun y => Φ (u t y)) y) =
        fun y => φ (u t y) * frameDeriv (F t).toFun i (u t) y from funext fun y => hdiΦ t y i]
      rw [frameDeriv_fun_mul (F t).toFun i hφmd ((contMDiff_slice
        (isSmoothFamily_frameDeriv hd.frame.smooth hu i) t x).mdifferentiableAt (by simp)),
        hdiφ t x i]
      ring
    have hlap : frameLaplacian (F t) (fun y => Φ (u t y)) x =
        φ (u t x) * frameLaplacian (F t) (u t) x +
          ψ (u t x) * ∑ i, frameDeriv (F t).toFun i (u t) x ^ 2 := by
      simp only [frameLaplacian, hi2, hdiΦ, Fin.sum_univ_three]
      ring
    have hdiv : frameDiv (F t) (fun i y => φ (u t y) * q i t y) x =
        φ (u t x) * frameDiv (F t) (fun i => q i t) x +
          ψ (u t x) * ∑ i, frameDeriv (F t).toFun i (u t) x * q i t x := by
      simp only [frameDiv, frameDeriv_fun_mul (F t).toFun _ hφmd
        ((contMDiff_slice (hq _) t x).mdifferentiableAt (by simp)), hdiφ, Fin.sum_univ_three]
      ring
    rw [ht2, hdp, hlap, hdiv, (hdtΦ t x).deriv]
    refine h.trans ?_
    have e1 : φ (u t x) * (D * ((1 + √(u t x)) * u t x + W t x)) ≤
        C₀ * ((1 + √(u t x)) * Φ (u t x) + φ (u t x) * W t x) :=
      calc φ (u t x) * (D * ((1 + √(u t x)) * u t x + W t x))
          = D * ((1 + √(u t x)) * (u t x * φ (u t x))) + D * (φ (u t x) * W t x) := by ring
        _ ≤ D * ((1 + √(u t x)) * (κ * Φ (u t x))) + D * (φ (u t x) * W t x) := by gcongr
        _ = D * κ * ((1 + √(u t x)) * Φ (u t x)) + D * (φ (u t x) * W t x) := by ring
        _ ≤ C₀ * ((1 + √(u t x)) * Φ (u t x)) + C₀ * (φ (u t x) * W t x) := by gcongr
        _ = _ := by ring
    linarith

/-- **The renormalisation gives a subsolution**, with a constant independent of the height. -/
theorem IsFrameBochnerFamily.isCutoffSubsolution_renorm
    (hd : IsFrameBochnerFamily e F R C S u p N W q)
    (hC : 0 ≤ C) (hl : l ≠ 0) (hχ : IsSmoothFamily χ)
    (hθ : Continuous fun z : ℝ × M => θ z.1 z.2) (hθ0 : ∀ t x, 0 ≤ θ t x)
    (hsupp : ∀ t ∉ Icc a b, ∀ x, χ t x = 0 ∧ θ t x = 0)
    (hone : ∀ t x, χ t x ≠ 0 → 1 ≤ θ t x) (hS : ∀ t x, χ t x ≠ 0 → t ∈ S) :
    IsCutoffSubsolution e (12 * R ^ 5 * (48 + 4 * C)) a b u (fun t x => renorm l (u t x))
      (fixedTimeFlux e F (fun t x => renorm l (u t x)) fun t x => renormWeight l (u t x) * p t x)
      (fun t x => 1 / 12 * (renormWeight l (u t x) * N t x) / R)
      (fun t x => renormWeight l (u t x) * W t x) θ χ
      (fixedSpaceFlux e F (fun t x => renorm l (u t x))
        fun i t x => renormWeight l (u t x) * q i t x) := by
  refine hd.isCutoffSubsolution_comp (κ := 1) (D := 4 * C) (Φ := renorm l) (φ := renormWeight l)
    (ψ := fun v => -(renormWeight l v ^ 3 / (2 * l ^ 2))) (c := 1 / 12) hC (by positivity)
    (fun _ => contDiffAt_renorm) (fun _ => contDiffAt_renormWeight)
    (fun _ => hasDerivAt_renorm hl) (fun _ => hasDerivAt_renormWeight) (fun _ => renorm_nonneg)
    (fun _ hv => (renormWeight_pos hv).le)
    (fun _ hv => by rw [one_mul]; exact mul_renormWeight_le hl hv) (by norm_num)
    (fun t ht x => ?_) (by linarith) (by linarith) (by linarith) (by linarith) hχ hθ hθ0 hsupp
    hone hS
  obtain ⟨hu, hN, hW⟩ := hd.nonneg t x
  have hK : √C ^ 2 = C := Real.sq_sqrt hC
  have hu' : 0 ≤ C * (u t x * (u t x + W t x)) := by positivity
  have hk := hd.kato t ht x
  have hs : 0 ≤ deriv (fun s => u s x) t ^ 2 +
      ∑ i, frameDeriv (F t).toFun i (u t) x ^ 2 := by
    positivity
  have h := renormWeight_mul_le (l := l) (u := u t x) (N := N t x) (W := W t x) (C := C)
    (K := √C) (dq := deriv (fun s => p s x) t + volumeRate e F t x * p t x +
      frameDiv (F t) (fun i => q i t) x)
    (L := (deriv (fun s => deriv (fun r => u r x) s) t +
      volumeRate e F t x * deriv (fun s => u s x) t + frameLaplacian (F t) (u t) x) / 2)
    (g := Fin.cons (deriv (fun s => u s x) t) fun i => frameDeriv (F t).toFun i (u t) x)
    (q := Fin.cons (p t x) fun i => q i t x) hu hN hW hC
    (by rw [sum_cons_sq]; exact hd.sq_deriv_le t ht x)
    (by rw [sum_cons_sq, hK]; exact hd.sq_flux_le t ht x)
    (by rw [sum_cons_sq]; linarith) (by linarith [hd.bochner t ht x])
  rw [sum_cons_sq, sum_cons, hK] at h
  refine le_trans (by linarith) (h.trans_eq ?_)
  ring

/-- **A power gives a subsolution**, with a constant polynomial in the exponent and independent
of the height. -/
theorem IsFrameBochnerFamily.isCutoffSubsolution_power
    (hd : IsFrameBochnerFamily e F R C S u p N W q)
    (hC : 0 ≤ C) (hl : 0 < l) (k : ℕ) (hχ : IsSmoothFamily χ)
    (hθ : Continuous fun z : ℝ × M => θ z.1 z.2) (hθ0 : ∀ t x, 0 ≤ θ t x)
    (hsupp : ∀ t ∉ Icc a b, ∀ x, χ t x = 0 ∧ θ t x = 0)
    (hone : ∀ t x, χ t x ≠ 0 → 1 ≤ θ t x) (hS : ∀ t x, χ t x ≠ 0 → t ∈ S) :
    IsCutoffSubsolution e (96 * R ^ 5 * (C + 1) * (k + 1) ^ 2) a b u
      (fun t x => powerPrimitive l k (u t x))
      (fixedTimeFlux e F (fun t x => powerPrimitive l k (u t x))
        fun t x => powerWeight l k (u t x) * p t x)
      (fun t x => 1 / 2 * (powerWeight l k (u t x) * N t x) / R)
      (fun t x => powerWeight l k (u t x) * W t x) θ χ
      (fixedSpaceFlux e F (fun t x => powerPrimitive l k (u t x))
        fun i t x => powerWeight l k (u t x) * q i t x) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hv : ∀ {v : ℝ}, 0 ≤ v → Ioi (-l) ∈ 𝓝 v := fun hv =>
    isOpen_Ioi.mem_nhds (mem_Ioi.2 (by linarith))
  rw [show 96 * R ^ 5 * (C + 1) * ((k : ℝ) + 1) ^ 2 =
    12 * R ^ 5 * (8 * (C + 1) * ((k : ℝ) + 1) ^ 2) by ring]
  refine hd.isCutoffSubsolution_comp (κ := k + 1) (D := C + k * C) (Φ := powerPrimitive l k)
    (φ := powerWeight l k)
    (ψ := fun v => k * (v / (1 + v / l)) ^ (k - 1) * (1 / (1 + v / l) ^ 2)) (c := 1 / 2) hC
    (by positivity)
    (fun v h => (contDiffOn_powerPrimitive hl).contDiffAt (hv h))
    (fun v h => (contDiffOn_powerWeight hl).contDiffAt (hv h))
    (fun _ => hasDerivAt_powerPrimitive hl) (fun _ => hasDerivAt_powerWeight hl)
    (fun _ => powerPrimitive_nonneg hl) (fun _ => powerWeight_nonneg hl)
    (fun _ => mul_powerWeight_le hl) (by norm_num) (fun t ht x => ?_)
    (by nlinarith [mul_nonneg hC (sq_nonneg ((k : ℝ) + 1))])
    (by nlinarith [mul_nonneg hC (sq_nonneg ((k : ℝ) + 1)), mul_nonneg hC hk])
    (by nlinarith [mul_nonneg hC (sq_nonneg ((k : ℝ) + 1)), mul_nonneg hC hk])
    (by nlinarith [mul_nonneg hC (sq_nonneg ((k : ℝ) + 1)), mul_nonneg hC hk])
    hχ hθ hθ0 hsupp hone hS
  obtain ⟨hu, hN, hW⟩ := hd.nonneg t x
  have hK : √C ^ 2 = C := Real.sq_sqrt hC
  have h := weight_mul_le (u := u t x) (N := N t x) (W := W t x) (C := C) (K := √C)
    (φ := powerWeight l k (u t x))
    (ψ := k * (u t x / (1 + u t x / l)) ^ (k - 1) * (1 / (1 + u t x / l) ^ 2)) (κ := k)
    (g := Fin.cons (deriv (fun s => u s x) t) fun i => frameDeriv (F t).toFun i (u t) x)
    (q := Fin.cons (p t x) fun i => q i t x)
    (dq := deriv (fun s => p s x) t + volumeRate e F t x * p t x +
      frameDiv (F t) (fun i => q i t) x)
    (L := (deriv (fun s => deriv (fun r => u r x) s) t +
      volumeRate e F t x * deriv (fun s => u s x) t + frameLaplacian (F t) (u t) x) / 2)
    hu hN hW (powerWeight_nonneg hl hu) (by positivity)
    (mul_deriv_powerWeight_le hl hu) hk
    (by rw [sum_cons_sq, hK]; exact hd.sq_flux_le t ht x)
    (by linarith [hd.bochner t ht x])
  rw [sum_cons_sq, sum_cons, hK] at h
  refine le_trans (by linarith) (h.trans_eq ?_)
  ring

variable [MeasurableSpace M] [BorelSpace M]

variable (e) in
/-- **The weighted estimate for the powers.**  The constant depends neither on the height nor on
the cut-off, and polynomially on the exponent. -/
theorem IsFrameBochnerFamily.sqrt_integral_power_le (hR : 1 ≤ R) (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : ℝ → OrientedFrame o) (S : Set ℝ) (u p N W : ℝ → M → ℝ) (q : Fin 3 → ℝ → M → ℝ),
      IsFrameBochnerFamily e F R C S u p N W q → ∀ (χ : ℝ → M → ℝ) (a b : ℝ), IsSmoothFamily χ →
      (∀ t ∉ Icc a b, ∀ x, χ t x = 0) → (∀ t x, χ t x ≠ 0 → t ∈ S) →
      ∀ (l : ℝ) (k : ℕ), 0 < l →
        √(∫ t, ∫ x, χ t x ^ 4 * (u t x * powerWeight l k (u t x)) ^ 2 ∂frameVolume e.toFun) ≤
          A * (k + 1) ^ 5 * ((∫ t, ∫ x, (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
              ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * (u t x * powerWeight l k (u t x)) +
              χ t x ^ 2 * (powerWeight l k (u t x) * W t x) ∂frameVolume e.toFun) +
            ∫ t, ∫ x, χ t x ^ 2 * (√(u t x) * (u t x * powerWeight l k (u t x)))
              ∂frameVolume e.toFun) := by
  have hR' : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨CS, hCS0, hCS⟩ := exists_integral_pow_four_cylinder_le e
  refine ⟨√CS * (2 + 84 * (96 * R ^ 5 * (C + 1)) ^ 2 + 4 * (96 * R ^ 5 * (C + 1))),
    by positivity, fun F S u p N W q hd χ a b hχ h0 hS l k hl => ?_⟩
  obtain ⟨hus, -, -, -, hWc⟩ := hd.regular
  have huc : Continuous fun z : ℝ × M => u z.1 z.2 := hus.continuous
  have hχc : Continuous fun z : ℝ × M => χ z.1 z.2 := hχ.continuous
  have hwc : Continuous fun z : ℝ × M => powerWeight l k (u z.1 z.2) :=
    continuous_iff_continuousAt.2 fun z => ((contDiffOn_powerWeight hl).contDiffAt
      (isOpen_Ioi.mem_nhds (mem_Ioi.2 (by linarith [(hd.nonneg z.1 z.2).1])))).continuousAt.comp'
      huc.continuousAt
  have hPc : Continuous fun z : ℝ × M => powerPrimitive l k (u z.1 z.2) :=
    continuous_iff_continuousAt.2 fun z => ((contDiffOn_powerPrimitive hl).contDiffAt
      (isOpen_Ioi.mem_nhds (mem_Ioi.2 (by linarith [(hd.nonneg z.1 z.2).1])))).continuousAt.comp'
      huc.continuousAt
  obtain ⟨θ, hθc, hθ0, hθ1, hθs⟩ : ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, 0 ≤ θ t) ∧
      (∀ t ∈ Icc a b, 1 ≤ θ t) ∧ ∀ t ∉ Icc (a - 1) (b + 1), θ t = 0 := by
    refine ⟨fun t => max 0 (min (t - a + 1) (b + 1 - t)), by fun_prop, fun t => le_max_left _ _,
      fun t ht => le_max_of_le_right (le_min (by linarith [ht.1]) (by linarith [ht.2])),
      fun t ht => max_eq_left ?_⟩
    rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hout : ∀ t ∉ Icc (a - 1) (b + 1), ∀ x, χ t x = 0 := fun t ht x =>
    h0 t (fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩) x
  have hsub := hd.isCutoffSubsolution_power hC hl k hχ (θ := fun t _ => θ t) (a := a - 1)
    (b := b + 1) (hθc.comp continuous_fst) (fun t _ => hθ0 t)
    (fun t ht x => ⟨hout t ht x, hθs t ht⟩)
    (fun t x hne => hθ1 t (not_not.1 fun ht => hne (h0 t ht x))) hS
  set C₀ := 96 * R ^ 5 * (C + 1) * ((k : ℝ) + 1) ^ 2
  have hC₀ : 0 ≤ C₀ := by positivity
  have hk1 : (1 : ℝ) ≤ k + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hX := hsub.sqrt_integral_le hC₀ hCS0 hCS
  have hY := hsub.half_integral_le_cubic hC₀
  set φ := fun t x => powerWeight l k (u t x) with φdef
  set Φ := fun t x => powerPrimitive l k (u t x) with Φdef
  set E := fun t x => χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
    ∑ i, frameDeriv e.toFun i (χ t) x ^ 2 with Edef
  have hEc : Continuous fun z : ℝ × M => E z.1 z.2 := by
    have h1 : Continuous fun z : ℝ × M => deriv (fun s => χ s z.2) z.1 :=
      (contMDiff_timeDeriv hχ).continuous
    have h2 : ∀ i, Continuous fun z : ℝ × M => frameDeriv e.toFun i (χ z.1) z.2 := fun i =>
      (contMDiff_deriv_family e hχ i).continuous
    fun_prop
  have hE0 : ∀ t ∉ Icc a b, ∀ x, E t x = 0 := fun t ht x => by
    simp only [E, h0 t ht x, timeDeriv_eq_zero_of_notMem h0 ht x,
      show χ t = fun _ => (0 : ℝ) from funext (h0 t ht), frameDeriv_fun_const]
    simp
  have hEn : ∀ t x, 0 ≤ E t x := fun t x => by positivity
  have hu : ∀ t x, 0 ≤ u t x := fun t x => (hd.nonneg t x).1
  have hP0 : ∀ t x, 0 ≤ Φ t x := fun t x => powerPrimitive_nonneg hl (hu t x)
  have hP1 : ∀ t x, Φ t x ≤ u t x * φ t x := fun t x => powerPrimitive_le hl (hu t x)
  have hP2 : ∀ t x, u t x * φ t x ≤ (k + 1) * Φ t x := fun t x => mul_powerWeight_le hl (hu t x)
  have hφn : ∀ t x, 0 ≤ φ t x := fun t x => powerWeight_nonneg hl (hu t x)
  set I := ∫ t, ∫ x, E t x * Φ t x + χ t x ^ 2 * (φ t x * W t x) ∂frameVolume e.toFun
  set Q := ∫ t, ∫ x, χ t x ^ 2 * (√(u t x) * Φ t x) ∂frameVolume e.toFun
  set I' := ∫ t, ∫ x, E t x * (u t x * φ t x) + χ t x ^ 2 * (φ t x * W t x) ∂frameVolume e.toFun
  set Q' := ∫ t, ∫ x, χ t x ^ 2 * (√(u t x) * (u t x * φ t x)) ∂frameVolume e.toFun
  have hI0 : 0 ≤ I := integral_nonneg fun t => integral_nonneg fun x => by
    have := hEn t x
    have := hP0 t x
    have := hφn t x
    have := (hd.nonneg t x).2.2
    positivity
  have hQ0 : 0 ≤ Q := integral_nonneg fun t => integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hP0 t x))
  have hI : I ≤ I' := integral_slices_mono (by fun_prop) (by fun_prop) (a := a) (b := b)
    (fun t ht x => by simp [hE0 t ht x, h0 t ht x])
    (fun t ht x => by simp [hE0 t ht x, h0 t ht x])
    fun t x => add_le_add (mul_le_mul_of_nonneg_left (hP1 t x) (hEn t x)) le_rfl
  have hQ : Q ≤ Q' := integral_slices_mono (by fun_prop) (by fun_prop) (a := a) (b := b)
    (fun t ht x => by simp [h0 t ht x]) (fun t ht x => by simp [h0 t ht x])
    fun t x => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP1 t x)
      (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hX' : √(∫ t, ∫ x, χ t x ^ 4 * (u t x * φ t x) ^ 2 ∂frameVolume e.toFun) ≤
      (k + 1) * √(∫ t, ∫ x, χ t x ^ 4 * Φ t x ^ 2 ∂frameVolume e.toFun) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ k + 1), ← Real.sqrt_mul (sq_nonneg _),
      ← integral_slices_const_mul]
    refine Real.sqrt_le_sqrt (integral_slices_mono (by fun_prop) (by fun_prop) (a := a) (b := b)
      (fun t ht x => by simp [h0 t ht x]) (fun t ht x => by simp [h0 t ht x]) fun t x => ?_)
    calc χ t x ^ 4 * (u t x * φ t x) ^ 2 ≤ χ t x ^ 4 * (((k : ℝ) + 1) * Φ t x) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (hu t x) (hφn t x)) (hP2 t x) 2)
            (by positivity)
      _ = _ := by ring
  refine hX'.trans ?_
  have hS0 : 0 ≤ √CS := Real.sqrt_nonneg _
  have hstep : √(∫ t, ∫ x, χ t x ^ 4 * Φ t x ^ 2 ∂frameVolume e.toFun) ≤
      √CS * (2 + 84 * C₀ ^ 2 + 4 * C₀) * (I + Q) :=
    calc _ ≤ √CS * (2 * I + 2 * C₀ * (2 * ((20 * C₀ + 1) * I + C₀ * Q))) :=
          hX.trans (by gcongr; linarith)
      _ ≤ √CS * ((2 + 84 * C₀ ^ 2 + 4 * C₀) * (I + Q)) :=
          mul_le_mul_of_nonneg_left (by
            nlinarith [mul_nonneg (sq_nonneg C₀) hQ0, mul_nonneg hC₀ hQ0,
              mul_nonneg (sq_nonneg C₀) hI0]) hS0
      _ = _ := by ring
  have hC₀k : 2 + 84 * C₀ ^ 2 + 4 * C₀ ≤ (2 + 84 * (96 * R ^ 5 * (C + 1)) ^ 2) *
      ((k : ℝ) + 1) ^ 4 + 4 * (96 * R ^ 5 * (C + 1)) * ((k : ℝ) + 1) ^ 4 := by
    have h2 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have h4 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ hk1
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (96 * R ^ 5 * (C + 1)))]
  calc ((k : ℝ) + 1) * √(∫ t, ∫ x, χ t x ^ 4 * Φ t x ^ 2 ∂frameVolume e.toFun)
      ≤ (k + 1) * (√CS * (2 + 84 * C₀ ^ 2 + 4 * C₀) * (I + Q)) := by gcongr
    _ ≤ (k + 1) * (√CS * ((2 + 84 * (96 * R ^ 5 * (C + 1)) ^ 2) * ((k : ℝ) + 1) ^ 4 +
          4 * (96 * R ^ 5 * (C + 1)) * ((k : ℝ) + 1) ^ 4) * (I' + Q')) := by gcongr
    _ = _ := by ring

section FlowLine

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  (P : PerturbationFamily e) (π : P.Element)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The squared covariant derivative of a smooth path is continuous. -/
theorem continuous_gradientDensity {A v : ℝ → Form M} (hA : IsSmoothPath A)
    (hv : IsSmoothPath v) :
    Continuous fun z : ℝ × M => gradientDensity e (A z.1) (v z.1) (formVelocity v z.1) z.2 := by
  have hA' : ∀ a, Continuous fun z : ℝ × M => A z.1 a z.2 := fun a => (hA a).continuous
  have hv' : ∀ a, Continuous fun z : ℝ × M => v z.1 a z.2 := fun a => (hv a).continuous
  have hw' : ∀ a, Continuous fun z : ℝ × M => formVelocity v z.1 a z.2 := fun a =>
    (isSmoothPath_formVelocity hv a).continuous
  have hd : ∀ a b, Continuous fun z : ℝ × M => e.deriv b (v z.1 a) z.2 := fun a b =>
    (contMDiff_deriv_family e (hv a) b).continuous
  simp only [gradientDensity, velocityDensity, covDeriv, Ring.lie_def]
  fun_prop

/-- **The squared norm of the velocity of a path** satisfies the scalar inequalities at the times
where the flow equation holds, with one constant for all paths. The error is the squared norm of
`velocityResidual`, which near such times is the derivative of the gradient at the velocity. -/
theorem exists_isBochnerFamily_velocity : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A : ℝ → Form M}, IsSmoothPath A → (∀ t, IsConnection (A t)) → ∀ {S : Set ℝ},
      (∀ t ∈ S, formVelocity A t = vectorField P π (A t)) →
      let v := formVelocity A
      let w := velocityResidual e A
      IsBochnerFamily e C S (fun t x => velocityDensity (v t) x)
        (fun t x => fluxTime (v t) (w t) x)
        (fun t x => gradientDensity e (A t) (v t) (formVelocity v t) x)
        (fun t x => velocityDensity (w t) x) (fun i t x => fluxSpace (v t) (w t) i x) := by
  obtain ⟨C₁, hC₁, hB⟩ := exists_gradient_bochner_velocity_le P π (by norm_num : (0 : ℝ) < 1 / 25)
  obtain ⟨C₂, hC₂, hK⟩ := exists_improved_kato_le P π (by norm_num : (0 : ℝ) < 1 / 25)
  refine ⟨C₁ + C₂ + 13, by positivity, fun {A} hA hA' {S} hf => ?_⟩
  intro v w
  have hv : IsSmoothPath v := isSmoothPath_formVelocity hA
  have hw : IsSmoothPath w := isSmoothPath_velocityResidual hA
  have hn : ∀ (z : Form M) x, 0 ≤ velocityDensity z x := fun z x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨isFrameComparable_const e S,
    ⟨isSmoothFamily_velocityDensity hv, isSmoothFamily_fluxTime hv hw,
    isSmoothFamily_fluxSpace hv hw, continuous_gradientDensity hA hv,
    (isSmoothFamily_velocityDensity hw).continuous⟩, fun t x => ⟨hn _ _, add_nonneg (hn _ _)
      (by positivity), hn _ _⟩, fun t ht x => ?_, fun t ht x => ?_, fun t ht x => ?_,
    fun t ht x => ?_⟩
  · exact sq_deriv_velocityDensity_le (hA' t) hv (isConnection_formVelocity hA hA' t) x
  · nlinarith [sq_fluxTime_add_le (v t) (w t) x, mul_nonneg (add_nonneg hC₁ hC₂)
      (mul_nonneg (hn (v t) x) (hn (w t) x))]
  · have := hK hA hA' t (hf t ht) x
    nlinarith [mul_nonneg (add_nonneg hC₁ (by norm_num : (0 : ℝ) ≤ 13))
      (mul_nonneg (hn (v t) x) (add_nonneg (hn (v t) x) (hn (w t) x)))]
  · have := hB hA hA' t (hf t ht) x
    simp only [volumeRate_const, zero_mul, add_zero]
    nlinarith [mul_nonneg (add_nonneg hC₂ (by norm_num : (0 : ℝ) ≤ 13))
      (add_nonneg (mul_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg
        (velocityDensity (v t) x))) (hn (v t) x)) (hn (w t) x))]

end FlowLine

end FarTopology.InstantonClosed
