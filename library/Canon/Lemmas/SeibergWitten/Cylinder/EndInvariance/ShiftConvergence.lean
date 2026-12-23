/-
The linearisation in a frame moved a little along the field.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.FrameShift
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.UniformCoefficients

/-!
# Small shifts of the frame

A frame moved along the direction of `v` by a weight of norm at most a twelfth is bounded by two
against the frame, in both directions.  When the weights tend uniformly to zero with their
derivatives, the structure functions, the directions of a field and their derivatives tend
uniformly to those of the frame, and so does the part of order zero of the linearised operator,
if these are bounded, also on a manifold which is not compact.

## Main definitions

* `SeibergWitten.Cylinder.shiftedDirection`: the direction in the moved frame.

## Main results

* `SeibergWitten.Cylinder.shiftFrame_bounds`: the moved frame against the frame.
* `SeibergWitten.Cylinder.eventually_norm_direction_shiftFrame_sub_le`: that of the directions.
* `SeibergWitten.Cylinder.eventually_norm_linearizationField_shiftFrame_sub_le`: the convergence.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := Quaternion ℝ × (Fin 3 → ℝ)
private abbrev Triple : Type := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- The direction in the frame moved by `p.2.2` along `p.2.1` of a vector of direction `p.1`. -/
def shiftedDirection (p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  let m := p.1 - ((p.1 ⬝ᵥ p.2.2) / (1 + p.2.1 ⬝ᵥ p.2.2)) • p.2.1
  (√(∑ i, m i ^ 2))⁻¹ • m

theorem shiftedDirection_zero {a n : Fin 3 → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    shiftedDirection (a, n, 0) = a := by
  simp [shiftedDirection, ha]

theorem contDiffAt_shiftedDirection {a n w : Fin 3 → ℝ} (hne : 1 + n ⬝ᵥ w ≠ 0)
    (hm : a - ((a ⬝ᵥ w) / (1 + n ⬝ᵥ w)) • n ≠ 0) :
    ContDiffAt ℝ ∞ shiftedDirection (a, n, w) := by
  have hdot : ∀ {f g : Triple → Fin 3 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun p => f p ⬝ᵥ g p := fun hf hg => by
    simp only [dotProduct]
    exact ContDiff.sum fun i _ => ((contDiff_pi.1 hf) i).mul ((contDiff_pi.1 hg) i)
  have h1 : ContDiff ℝ ∞ fun p : Triple => p.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : Triple => p.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : Triple => p.2.2 := contDiff_snd.comp contDiff_snd
  have hms : ContDiffAt ℝ ∞ (fun p : Triple =>
      p.1 - ((p.1 ⬝ᵥ p.2.2) / (1 + p.2.1 ⬝ᵥ p.2.2)) • p.2.1) (a, n, w) :=
    h1.contDiffAt.sub (((hdot h1 h3).contDiffAt.div
      (contDiffAt_const.add (hdot h2 h3).contDiffAt) hne).smul h2.contDiffAt)
  have hS : ContDiffAt ℝ ∞ (fun p : Triple =>
      ∑ i, (p.1 - ((p.1 ⬝ᵥ p.2.2) / (1 + p.2.1 ⬝ᵥ p.2.2)) • p.2.1) i ^ 2) (a, n, w) :=
    ContDiffAt.sum fun i _ => (contDiffAt_pi.1 hms i).pow 2
  have hpos : 0 < ∑ i, (a - ((a ⬝ᵥ w) / (1 + n ⬝ᵥ w)) • n) i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
    exact lt_of_lt_of_le (pow_two_pos_of_ne_zero hi)
      (Finset.single_le_sum (f := fun i => (a - ((a ⬝ᵥ w) / (1 + n ⬝ᵥ w)) • n) i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact ((hS.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul hms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {v u : (x : M) → TangentSpace I x} {w : M → Fin 3 → ℝ}

/-- The direction of a field in the moved frame. -/
theorem direction_shiftFrame_eq (he' : IsLocalFrameOn I E ∞ (shiftFrame he v w) univ) {x : M}
    (hu : u x ≠ 0) (hpos : 0 < 1 + direction he v x ⬝ᵥ w x) :
    direction he' u x = shiftedDirection (direction he u x, direction he v x, w x) := by
  obtain ⟨t, ht, hut⟩ := exists_pos_eq_smul_sum_direction he hu
  set a := direction he u x
  set n := direction he v x
  set m : Fin 3 → ℝ := a - ((a ⬝ᵥ w x) / (1 + n ⬝ᵥ w x)) • n
  have hmw : m ⬝ᵥ w x = (a ⬝ᵥ w x) / (1 + n ⬝ᵥ w x) := by
    simp only [m, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp
    ring
  have hsum : ∑ i, m i • shiftFrame he v w i x = ∑ j, a j • e j x := by
    simp only [shiftFrame_apply, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
    rw [show ∑ i, m i * w x i = m ⬝ᵥ w x from rfl, hmw, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [m, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_smul, ← add_smul]
    exact congrArg (· • e j x) (sub_add_cancel (a j) _)
  have hm0 : m ≠ 0 := fun h => hu (by
    rw [hut, ← hsum, h]
    simp)
  have hS : 0 < √(∑ i, m i ^ 2) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hm0
    exact Real.sqrt_pos.2 (lt_of_lt_of_le (pow_two_pos_of_ne_zero hi)
      (Finset.single_le_sum (f := fun i => m i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
  have hunit : ∑ i, ((√(∑ i, m i ^ 2))⁻¹ * m i) ^ 2 = 1 := by
    simp only [mul_pow, ← Finset.mul_sum, inv_pow]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact inv_mul_cancel₀ (Real.sqrt_pos.1 hS).ne'
  refine direction_eq_of_coeff_eq (t := t * √(∑ i, m i ^ 2)) (by positivity) hunit fun i => ?_
  rw [hut, ← hsum, map_smul, coeff_sum_smul, smul_eq_mul]
  show t * m i = t * √(∑ i, m i ^ 2) * ((√(∑ i, m i ^ 2))⁻¹ * m i)
  field_simp

/-- The frame in the moved frame. -/
theorem frameMatrix_shiftFrame_symm (he' : IsLocalFrameOn I E ∞ (shiftFrame he v w) univ) {x : M}
    (hpos : 0 < 1 + direction he v x ⬝ᵥ w x) :
    frameMatrix he' e x = shiftMatrix (direction he v x)
      ((-(1 + direction he v x ⬝ᵥ w x)⁻¹) • w x) := by
  refine frameMatrix_eq_of_forall_eq_sum_smul he' fun i => ?_
  rw [sum_shiftMatrix_smul _ _ (fun j => shiftFrame he v w j x), sum_direction_smul_shiftFrame,
    shiftFrame_apply, smul_smul, add_assoc, ← add_smul, Pi.smul_apply, smul_eq_mul]
  rw [show w x i + -(1 + direction he v x ⬝ᵥ w x)⁻¹ * w x i *
      (1 + direction he v x ⬝ᵥ w x) = 0 by field_simp; ring, zero_smul, add_zero]

/-- A small weight moves the frame little. -/
theorem abs_dotProduct_shift_le {x : M} {δ : ℝ} (hw : ∀ i, |w x i| ≤ δ) :
    |direction he v x ⬝ᵥ w x| ≤ 3 * δ := by
  have hn : ∀ i, |direction he v x i| ≤ 1 := fun i =>
    (norm_le_pi_norm (direction he v x) i).trans (norm_direction_le_one he v x)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (le_of_eq (by simp : ∑ _i : Fin 3, δ = 3 * δ)))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hn i)).trans (hw i)

/-- **The moved frame against the frame**, for a weight at most a twelfth. -/
theorem shiftFrame_bounds (he' : IsLocalFrameOn I E ∞ (shiftFrame he v w) univ) {x : M}
    (hw : ∀ i, |w x i| ≤ 1 / 12) :
    (∀ i k, |frameMatrix he (shiftFrame he v w) x i k| ≤ 2) ∧
      frameRatio he (shiftFrame he v w) x ≤ 2 ∧
      (∀ i k, |frameMatrix he' e x i k| ≤ 2) ∧ frameRatio he' e x ≤ 2 := by
  have hd := abs_le.1 (abs_dotProduct_shift_le (he := he) (v := v) hw)
  have hpos : 0 < 1 + direction he v x ⬝ᵥ w x := by linarith
  have hn : ∀ i, |direction he v x i| ≤ 1 := fun i =>
    (norm_le_pi_norm (direction he v x) i).trans (norm_direction_le_one he v x)
  have hbound : ∀ {c : Fin 3 → ℝ}, (∀ i, |c i| ≤ 1) → ∀ i k,
      |shiftMatrix (direction he v x) c i k| ≤ 2 := fun {c} hc i k => by
    rw [shiftMatrix_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ 1 := by
      by_cases h : i = k <;> simp [Matrix.one_apply, h]
    linarith [mul_le_mul (hc i) (hn k) (abs_nonneg _) zero_le_one]
  refine ⟨fun i k => ?_, ?_, fun i k => ?_, ?_⟩
  · rw [frameMatrix_shiftFrame]
    exact hbound (fun j => (hw j).trans (by norm_num)) i k
  · rw [frameRatio, frameMatrix_shiftFrame, det_shiftMatrix, abs_of_pos hpos, inv_le_comm₀ hpos
      two_pos]
    linarith
  · rw [frameMatrix_shiftFrame_symm he' hpos]
    refine hbound (fun j => ?_) i k
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_inv, abs_of_pos hpos,
      inv_mul_le_iff₀ hpos]
    linarith [hw j]
  · rw [frameRatio, frameMatrix_shiftFrame_symm he' hpos, det_shiftMatrix, dotProduct_smul,
      smul_eq_mul, show 1 + -(1 + direction he v x ⬝ᵥ w x)⁻¹ * (direction he v x ⬝ᵥ w x) =
        (1 + direction he v x ⬝ᵥ w x)⁻¹ by field_simp; ring, abs_inv, inv_inv, abs_of_pos hpos]
    linarith

/-- The vector from which the moved direction is normalised does not vanish. -/
theorem shiftedVector_ne_zero {x : M} (hu : u x ≠ 0)
    (he' : IsLocalFrameOn I E ∞ (shiftFrame he v w) univ)
    (hpos : 0 < 1 + direction he v x ⬝ᵥ w x) :
    direction he u x - ((direction he u x ⬝ᵥ w x) / (1 + direction he v x ⬝ᵥ w x)) •
      direction he v x ≠ 0 := fun h => by
  have h1 := sum_sq_direction he' u hu
  rw [direction_shiftFrame_eq he' hu hpos] at h1
  simp [shiftedDirection, h] at h1

variable [FiniteDimensional ℝ E] {α : Type*} {l : Filter α}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The chain rule along a field. -/
theorem frameDeriv_comp {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : Y → Z} {g : M → Y} {x : M}
    (hF : DifferentiableAt ℝ F (g x)) (hg : MDifferentiableAt I 𝓘(ℝ, Y) g x) (i : Fin 3) :
    frameDeriv e i (fun y => F (g y)) x = fderiv ℝ F (g x) (frameDeriv e i g x) := by
  have h := ((hasMFDerivAt_iff_hasFDerivAt.mpr hF.hasFDerivAt).comp x hg.hasMFDerivAt).mfderiv
  exact congrArg (fun L : TangentSpace I x →L[ℝ] Z => L (e i x)) h

omit [FiniteDimensional ℝ E] in
/-- **The directions in moved frames converge uniformly**, with their derivatives, when the
weights tend to zero with their derivatives. -/
theorem eventually_norm_direction_shiftFrame_sub_le
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧ ∀ x, v x ≠ 0)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {w : α → M → Fin 3 → ℝ} (hws : ∀ n, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (w n))
    (hpos : ∀ n x, 0 < 1 + direction he v x ⬝ᵥ w n x)
    (he' : ∀ n, IsLocalFrameOn I E ∞ (shiftFrame he v (w n)) univ) {B : ℝ}
    (hdv : ∀ x k, ‖frameDeriv e k (direction he v) x‖ ≤ B)
    (hdu : ∀ x k, ‖frameDeriv e k (direction he u) x‖ ≤ B)
    (hw : ∀ ε > 0, ∀ᶠ n in l, ∀ x i, |w n x i| ≤ ε ∧
      ∀ k, |frameDeriv e k (fun y => w n y i) x| ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖direction (he' n) u x - direction he u x‖ ≤ ε ∧
      ∀ i, ‖frameDeriv (shiftFrame he v (w n)) i (direction (he' n) u) x -
        frameDeriv e i (direction he u) x‖ ≤ ε := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact fun ε _ => Eventually.of_forall fun n x => hM.elim x
  have hB : 0 ≤ B := (norm_nonneg _).trans (hdv x₀ 0)
  set nv := direction he v with hnv
  set nu := direction he u with hnu
  have hvs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ nv := contMDiff_direction he v hv.1 hv.2
  have hus : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ nu := contMDiff_direction he u hu.1 hu.2
  have hn1 : ∀ x i, |nv x i| ≤ 1 := fun x i =>
    (norm_le_pi_norm (nv x) i).trans (norm_direction_le_one he v x)
  have hmd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V} {x : M},
      ContMDiff I 𝓘(ℝ, V) ∞ f → MDifferentiableAt I 𝓘(ℝ, V) f x := fun hf =>
    hf.mdifferentiableAt (by simp)
  -- the directions and their derivatives along the frame
  let J : α → M → Triple := fun n y => (nu y, nv y, w n y)
  let J₀ : M → Triple := fun y => (nu y, nv y, 0)
  have hJs : ∀ n, ContMDiff I 𝓘(ℝ, Triple) ∞ (J n) := fun n =>
    hus.prodMk_space (hvs.prodMk_space (hws n))
  have hdir : ∀ n, direction (he' n) u = fun y => shiftedDirection (J n y) := fun n =>
    funext fun y => direction_shiftFrame_eq (he' n) (hu.2 y) (hpos n y)
  have hdir' : ∀ n, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he' n) u) := fun n =>
    contMDiff_direction (he' n) u hu.1 hu.2
  have hdJ : ∀ n (x : M) k, frameDeriv e k (J n) x =
      (frameDeriv e k nu x, frameDeriv e k nv x, frameDeriv e k (w n) x) := fun n x k => by
    have h1 := frameDeriv_clm_apply e k (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      ((Fin 3 → ℝ) × (Fin 3 → ℝ))) (hmd (x := x) (hJs n))
    have h2 := frameDeriv_clm_apply e k ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 3 → ℝ)))) (hmd (x := x) (hJs n))
    have h3 := frameDeriv_clm_apply e k ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 3 → ℝ)))) (hmd (x := x) (hJs n))
    exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)
  have hJ₀s : ContMDiff I 𝓘(ℝ, Triple) ∞ J₀ := hus.prodMk_space (hvs.prodMk_space contMDiff_const)
  have hdJ₀ : ∀ (x : M) k, frameDeriv e k J₀ x =
      (frameDeriv e k nu x, frameDeriv e k nv x, 0) := fun x k => by
    have h1 := frameDeriv_clm_apply e k (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      ((Fin 3 → ℝ) × (Fin 3 → ℝ))) (hmd (x := x) hJ₀s)
    have h2 := frameDeriv_clm_apply e k ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 3 → ℝ)))) (hmd (x := x) hJ₀s)
    have h3 := frameDeriv_clm_apply e k ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 3 → ℝ)))) (hmd (x := x) hJ₀s)
    exact Prod.ext h1.symm (Prod.ext h2.symm (h3.symm.trans (frameDeriv_fun_const e k 0 x)))
  -- continuity of value and differential on the compact set of limit values
  set K : Set (Triple × Triple) := Metric.closedBall 0 (B + 1) ∩
    ({p | ∑ i, p.1.1 i ^ 2 = 1} ∩ {p | p.1.2.2 = 0}) with hK
  have hF0' : ∀ {a : Fin 3 → ℝ} (n : Fin 3 → ℝ), ∑ i, a i ^ 2 = 1 →
      ContDiffAt ℝ ∞ shiftedDirection (a, n, (0 : Fin 3 → ℝ)) := fun n ha =>
    contDiffAt_shiftedDirection (by simp) fun h => by simp at h; simp [h] at ha
  have hF0 : ∀ {a : Fin 3 → ℝ} (n : Fin 3 → ℝ), ∑ i, a i ^ 2 = 1 →
      DifferentiableAt ℝ shiftedDirection (a, n, (0 : Fin 3 → ℝ)) := fun n ha =>
    (hF0' n ha).differentiableAt (by simp)
  have hderiv0 : ∀ x k, fderiv ℝ shiftedDirection (J₀ x) (frameDeriv e k J₀ x) =
      frameDeriv e k nu x := fun x k => by
    rw [← frameDeriv_comp (F := shiftedDirection) (g := J₀) (x := x)
      (hF0 (nv x) (sum_sq_direction he u (hu.2 x))) (hmd hJ₀s) k]
    congr 1
    exact funext fun y => shiftedDirection_zero (sum_sq_direction he u (hu.2 y))
  have hcont : ∀ p ∈ K, ContinuousAt
      (fun q : Triple × Triple => (shiftedDirection q.1, fderiv ℝ shiftedDirection q.1 q.2)) p := by
    rintro ⟨⟨a, n, z⟩, q⟩ ⟨-, ha, hz⟩
    obtain rfl : z = 0 := hz
    have hF := hF0' n ha
    refine (ContinuousAt.comp (g := shiftedDirection)
      (f := fun q : Triple × Triple => q.1) (x := ((a, n, (0 : Fin 3 → ℝ)), q))
      hF.continuousAt continuousAt_fst).prodMk ?_
    have hd : ContinuousAt (fderiv ℝ shiftedDirection) (a, n, (0 : Fin 3 → ℝ)) :=
      (hF.fderiv_right (m := 0) (by simp)).continuousAt
    have hd' : ContinuousAt
        (fun q' : Triple × Triple => (fderiv ℝ shiftedDirection q'.1, q'.2))
        ((a, n, (0 : Fin 3 → ℝ)), q) :=
      (ContinuousAt.comp (g := fderiv ℝ shiftedDirection)
        (f := fun q' : Triple × Triple => q'.1) (x := ((a, n, (0 : Fin 3 → ℝ)), q)) hd
        continuousAt_fst).prodMk continuousAt_snd
    exact ContinuousAt.comp
      (g := fun r : (Triple →L[ℝ] (Fin 3 → ℝ)) × Triple => r.1 r.2)
      (f := fun q' : Triple × Triple => (fderiv ℝ shiftedDirection q'.1, q'.2))
      (x := ((a, n, (0 : Fin 3 → ℝ)), q))
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Triple) (F := Fin 3 → ℝ)).continuous.continuousAt
      hd'
  have hnorm1 : ∀ x, ‖J₀ x‖ ≤ B + 1 := fun x => by
    refine max_le ((norm_direction_le_one he u x).trans (by linarith))
      (max_le ((norm_direction_le_one he v x).trans (by linarith)) ?_)
    rw [norm_zero]
    linarith
  have hKmem : ∀ p : M × Fin 3, (J₀ p.1, frameDeriv e p.2 J₀ p.1) ∈ K := fun p => by
    refine ⟨mem_closedBall_zero_iff.2 (max_le (hnorm1 _) ?_), sum_sq_direction he u (hu.2 _), rfl⟩
    rw [hdJ₀]
    refine max_le ((hdu _ _).trans (by linarith)) (max_le ((hdv _ _).trans (by linarith)) ?_)
    rw [norm_zero]
    linarith
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_eq (continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp' (continuous_fst.comp' continuous_fst))).pow 2)
        continuous_const).inter
      (isClosed_eq (continuous_snd.comp' (continuous_snd.comp' continuous_fst)) continuous_const))
  have hJJ : ∀ ε > 0, ∀ᶠ n in l, ∀ p : M × Fin 3,
      ‖(J n p.1, frameDeriv e p.2 (J n) p.1) - (J₀ p.1, frameDeriv e p.2 J₀ p.1)‖ ≤ ε := by
    intro ε hε
    filter_upwards [hw ε hε] with n hn p
    rw [hdJ, hdJ₀]
    have h1 : ‖w n p.1‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).2 fun i => (hn p.1 i).1
    have h2 : ‖frameDeriv e p.2 (w n) p.1‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).2 fun i => by
      rw [Real.norm_eq_abs, ← show frameDeriv e p.2 (fun y => w n y i) p.1 =
        frameDeriv e p.2 (w n) p.1 i from
        frameDeriv_clm_apply e p.2 (ContinuousLinearMap.proj (R := ℝ) i) (hmd (hws n))]
      exact (hn p.1 i).2 p.2
    simp [Prod.norm_def, J, J₀, h1, h2]
  have hkey := eventually_forall_norm_comp_sub_le hKc hcont hKmem hJJ
  have hnd : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖direction (he' n) u x - nu x‖ ≤ ε := fun ε hε => by
    filter_upwards [hkey ε hε] with n hn x
    have h := (norm_fst_le _).trans (hn (x, 0))
    rw [hdir n]
    simp only [J, J₀, Prod.fst_sub] at h
    rwa [shiftedDirection_zero (sum_sq_direction he u (hu.2 x))] at h
  have hP : ∀ ε > 0, ∀ᶠ n in l, ∀ x i k,
      |frameMatrix he (shiftFrame he v (w n)) x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ ε :=
    fun ε hε => by
      filter_upwards [hw ε hε] with n hn x i k
      rw [frameMatrix_shiftFrame, shiftMatrix_apply, add_sub_cancel_left, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hn1 x k)).trans (hn x i).1
  have hdd : ∀ ε > 0, ∀ᶠ n in l, ∀ x i,
      ‖frameDeriv (shiftFrame he v (w n)) i (direction (he' n) u) x - frameDeriv e i nu x‖ ≤ ε := by
    intro ε hε
    set δ := min 1 (ε / (4 + 3 * (B + 1))) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
    filter_upwards [hkey δ hδ0, hP δ hδ0] with n hn hPn x i
    have hfd : ∀ k, ‖frameDeriv e k (direction (he' n) u) x - frameDeriv e k nu x‖ ≤ δ :=
        fun k => by
      have h := (norm_snd_le _).trans (hn (x, k))
      have hdiff : DifferentiableAt ℝ shiftedDirection (J n x) :=
        (contDiffAt_shiftedDirection (hpos n x).ne'
          (shiftedVector_ne_zero (hu.2 x) (he' n) (hpos n x))).differentiableAt (by simp)
      rw [← hderiv0 x k, hdir n, frameDeriv_comp hdiff (hmd (hJs n)) k]
      exact h
    rw [frameDeriv_eq_sum_frameMatrix_smul he]
    have hsum : frameDeriv e i nu x =
        ∑ k, (1 : Matrix (Fin 3) (Fin 3) ℝ) i k • frameDeriv e k nu x := by
      simp [Matrix.one_apply]
    rw [hsum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
      ((le_of_eq (by simp; ring : ∑ _k : Fin 3, (2 * δ + δ * B) = 3 * (2 * δ + δ * B))).trans ?_))
    · rw [show frameMatrix he (shiftFrame he v (w n)) x i k •
          frameDeriv e k (direction (he' n) u) x -
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i k • frameDeriv e k nu x =
        frameMatrix he (shiftFrame he v (w n)) x i k •
          (frameDeriv e k (direction (he' n) u) x - frameDeriv e k nu x) +
        (frameMatrix he (shiftFrame he v (w n)) x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k) •
          frameDeriv e k nu x by rw [smul_sub, sub_smul]; abel]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
      · refine mul_le_mul ?_ (hfd k) (norm_nonneg _) (by norm_num)
        have := abs_sub_abs_le_abs_sub (frameMatrix he (shiftFrame he v (w n)) x i k)
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k)
        have : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ 1 := by
          by_cases h : i = k <;> simp [Matrix.one_apply, h]
        linarith [hPn x i k, min_le_left (1 : ℝ) (ε / (4 + 3 * (B + 1)))]
      · exact mul_le_mul (hPn x i k) (hdu x k) (norm_nonneg _) hδ0.le
    · have := (le_div_iff₀ (by linarith)).1 (min_le_right (1 : ℝ) (ε / (4 + 3 * (B + 1))))
      rw [← hδ] at this
      nlinarith
  exact fun ε hε => ((hnd ε hε).and (hdd ε hε)).mono fun n hn x => ⟨hn.1 x, hn.2 x⟩

/-- **The part of order zero in moved frames converges uniformly** when the weights tend to zero
with their derivatives. -/
theorem eventually_norm_linearizationField_shiftFrame_sub_le
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧ ∀ x, v x ≠ 0)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {w : α → M → Fin 3 → ℝ} (hws : ∀ n, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (w n))
    (hpos : ∀ n x, 0 < 1 + direction he v x ⬝ᵥ w n x)
    (he' : ∀ n, IsLocalFrameOn I E ∞ (shiftFrame he v (w n)) univ) {B : ℝ}
    (hc : ∀ x i j k, |structureFunction he i j k x| ≤ B)
    (hdv : ∀ x k, ‖frameDeriv e k (direction he v) x‖ ≤ B)
    (hdu : ∀ x k, ‖frameDeriv e k (direction he u) x‖ ≤ B)
    (hw : ∀ ε > 0, ∀ᶠ n in l, ∀ x i, |w n x i| ≤ ε ∧
      ∀ k, |frameDeriv e k (fun y => w n y i) x| ≤ ε)
    {c : α → M → C₇} {c₀ : M → C₇} (hc₀ : ∀ x, ‖c₀ x‖ ≤ B)
    (hcc : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖c n x - c₀ x‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x,
      ‖linearizationField (he' n) u (c n) x - linearizationField he u c₀ x‖ ≤ ε := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact fun ε _ => Eventually.of_forall fun n x => hM.elim x
  have hB : 0 ≤ B := (norm_nonneg _).trans (hdv x₀ 0)
  set nv := direction he v with hnv
  set nu := direction he u with hnu
  have hvs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ nv := contMDiff_direction he v hv.1 hv.2
  have hus : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ nu := contMDiff_direction he u hu.1 hu.2
  have hn1 : ∀ x i, |nv x i| ≤ 1 := fun x i =>
    (norm_le_pi_norm (nv x) i).trans (norm_direction_le_one he v x)
  have hmd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V} {x : M},
      ContMDiff I 𝓘(ℝ, V) ∞ f → MDifferentiableAt I 𝓘(ℝ, V) f x := fun hf =>
    hf.mdifferentiableAt (by simp)
  have hdir' : ∀ n, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he' n) u) := fun n =>
    contMDiff_direction (he' n) u hu.1 hu.2
  have hD := eventually_norm_direction_shiftFrame_sub_le hv hu hws hpos he' hdv hdu hw
  have hnd : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖direction (he' n) u x - nu x‖ ≤ ε :=
    fun ε hε => (hD ε hε).mono fun n hn x => (hn x).1
  have hdd : ∀ ε > 0, ∀ᶠ n in l, ∀ x i,
      ‖frameDeriv (shiftFrame he v (w n)) i (direction (he' n) u) x - frameDeriv e i nu x‖ ≤ ε :=
    fun ε hε => (hD ε hε).mono fun n hn x => (hn x).2
  have hP : ∀ ε > 0, ∀ᶠ n in l, ∀ x i k,
      |frameMatrix he (shiftFrame he v (w n)) x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ ε :=
    fun ε hε => by
      filter_upwards [hw ε hε] with n hn x i k
      rw [frameMatrix_shiftFrame, shiftMatrix_apply, add_sub_cancel_left, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hn1 x k)).trans (hn x i).1
  refine eventually_norm_linearizationField_sub_le
    (e' := fun n => shiftFrame he v (w n)) (u' := fun _ => u) (he' := he')
    (fun n => (hdir' n).of_le (by simp)) (hus.of_le (by simp)) (R := B + 1)
    (fun x => ⟨fun i j k => (hc x i j k).trans (by linarith),
      fun i => (hdu x i).trans (by linarith),
      (norm_direction_le_one he u x).trans (by linarith), (hc₀ x).trans (by linarith)⟩)
    (eventually_abs_structureFunction_sub_le hc hP fun ε hε => ?_) hdd hnd hcc
  set δ := min 1 (ε / (3 * (2 * (1 + B)))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  filter_upwards [hw δ hδ0, hP 1 one_pos] with n hn hPn x i j k
  rw [frameDeriv_eq_sum_frameMatrix_smul he]
  have hfun : (fun y => frameMatrix he (shiftFrame he v (w n)) y j k) =
      fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) j k + w n y j * nv y k := funext fun y => by
    rw [frameMatrix_shiftFrame, shiftMatrix_apply]
  rw [hfun]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans
    ((le_of_eq (by simp : ∑ _m : Fin 3, 2 * (δ * (1 + B)) = 3 * (2 * (δ * (1 + B))))).trans ?_))
  · rw [smul_eq_mul, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
    · have := abs_sub_abs_le_abs_sub (frameMatrix he (shiftFrame he v (w n)) x i m)
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i m)
      have : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i m| ≤ 1 := by
        by_cases h : i = m <;> simp [Matrix.one_apply, h]
      linarith [hPn x i m]
    · have hwj : MDifferentiableAt I 𝓘(ℝ) (fun y => w n y j) x :=
        hmd (contMDiff_pi_space.1 (hws n) j)
      have hnk : MDifferentiableAt I 𝓘(ℝ) (fun y => nv y k) x := hmd (contMDiff_pi_space.1 hvs k)
      have hprod : MDifferentiableAt I 𝓘(ℝ) (fun y => w n y j * nv y k) x := hwj.mul hnk
      rw [frameDeriv_fun_add e m mdifferentiableAt_const hprod, frameDeriv_fun_const, zero_add,
        frameDeriv_fun_mul e m hwj hnk, mul_add, mul_one, add_comm δ]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · refine mul_le_mul (hn x j).1 ?_ (abs_nonneg _) hδ0.le
        rw [show frameDeriv e m (fun y => nv y k) x = frameDeriv e m nv x k from
          frameDeriv_clm_apply e m (ContinuousLinearMap.proj (R := ℝ) k) (hmd hvs)]
        exact (norm_le_pi_norm _ k).trans (hdv x m)
      · exact (mul_le_of_le_one_right (abs_nonneg _) (hn1 x k)).trans ((hn x j).2 m)
  · have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 : ℝ) (ε / (3 * (2 * (1 + B)))))
    rw [← hδ] at this
    linarith

end SeibergWitten.Cylinder

end
