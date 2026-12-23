/-
Long necks inside a fixed manifold: stretched frames.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat.StructureFunction
import Canon.Lemmas.Manifold.ExpFrame
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Long necks on a fixed manifold

Let `τ` be a coordinate across a collar `U` on which the frame `e` is flat up to a rotation about
its last field, and in which only that field moves `τ`, at unit speed.  Dividing it by a profile of
`τ` which is at least `1`, and `1` near the ends of the collar, gives a frame of the same manifold
in which the collar is as flat as before; the standard profile of parameter `L ≥ 0` makes a neck
of length at least `L` of the arclength.  The structure functions, the direction and so all coefficients of the equations are
those of `e` at every point, whatever the profile.

## Main definitions

* `SeibergWitten.Cylinder.IsCollar`: the collar.
* `SeibergWitten.Cylinder.IsNeckProfile`, `SeibergWitten.Cylinder.neckProfile`,
  `SeibergWitten.Cylinder.arcLength`: profiles, the standard one, and arclength.
* `SeibergWitten.Cylinder.stretchFrame`: the stretched frame.

## Main results

* `SeibergWitten.Cylinder.IsCollar.isLocalFrameOn_stretchFrame`: it is a frame.
* `SeibergWitten.Cylinder.IsCollar.structureFunction_stretchFrame`,
  `SeibergWitten.Cylinder.IsCollar.direction_stretchFrame`: structure functions and direction.
* `SeibergWitten.Cylinder.IsCollar.isRotatedFlatRegion_stretchFrame`: the collar stays flat up
  to rotation.
* `SeibergWitten.Cylinder.IsCollar.frameDeriv_arcLength`: the arclength along the neck.
* `SeibergWitten.Cylinder.le_arcLength_sub`: the neck is long.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

/-- A profile of a neck: smooth, at least one, and one outside `(-1/2, 1/2)`. -/
structure IsNeckProfile (ρ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  one_le : ∀ t, 1 ≤ ρ t
  eq_one : ∀ t, 1 / 2 ≤ |t| → ρ t = 1

/-- The bump of the standard profiles: one on `[-1/4, 1/4]`, zero outside `(-1/2, 1/2)`. -/
def neckBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The standard profile with length parameter `L`. -/
def neckProfile (L t : ℝ) : ℝ := 1 + 2 * L * neckBump t

/-- The arclength across the neck of profile `ρ`, from the middle. -/
def arcLength (ρ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, ρ s

theorem isNeckProfile_neckProfile {L : ℝ} (hL : 0 ≤ L) : IsNeckProfile (neckProfile L) where
  contDiff := contDiff_const.add (contDiff_const.mul neckBump.contDiff)
  one_le _ := le_add_of_nonneg_right (mul_nonneg (by linarith) neckBump.nonneg)
  eq_one t ht := by
    rw [neckProfile, neckBump.zero_of_le_dist (x := t)
      (le_of_le_of_eq ht (by simp)), mul_zero, add_zero]

theorem neckProfile_of_le_quarter {L t : ℝ} (ht : |t| ≤ 1 / 4) : neckProfile L t = 1 + 2 * L := by
  rw [neckProfile, neckBump.one_of_mem_closedBall, mul_one]
  simpa [Real.dist_eq, neckBump] using ht

theorem hasDerivAt_arcLength {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (t : ℝ) :
    HasDerivAt (arcLength ρ) (ρ t) t :=
  intervalIntegral.integral_hasDerivAt_right (hρ.contDiff.continuous.intervalIntegrable _ _)
    hρ.contDiff.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    hρ.contDiff.continuous.continuousAt

theorem contDiff_arcLength {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) : ContDiff ℝ ∞ (arcLength ρ) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_arcLength hρ t).differentiableAt, ?_⟩
  rw [funext fun t => (hasDerivAt_arcLength hρ t).deriv]
  exact hρ.contDiff

theorem strictMono_arcLength {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) : StrictMono (arcLength ρ) :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_arcLength hρ t).deriv]
    linarith [hρ.one_le t]

/-- **The middle of a standard neck is long.** -/
theorem le_arcLength_sub {L : ℝ} (hL : 0 ≤ L) :
    L ≤ arcLength (neckProfile L) (1 / 4) - arcLength (neckProfile L) (-(1 / 4)) := by
  have hc := (isNeckProfile_neckProfile hL).contDiff.continuous
  rw [arcLength, arcLength, intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun _ => 1 + 2 * L) fun t ht => ?_]
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    linarith
  · rw [uIcc_of_le (by norm_num)] at ht
    exact neckProfile_of_le_quarter (abs_le.2 ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

/-- A region flat up to rotation with a coordinate `τ` moved at unit speed by the last field and
not by the others, whose middle part `|τ| ≤ 1 / 2` is closed in the manifold. -/
structure IsCollar (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (U : Set M) (τ : M → ℝ) : Prop extends IsRotatedFlatRegion he u U where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ) ∞ τ U
  frameDeriv_eq : ∀ x ∈ U, ∀ i, frameDeriv e i τ x = (Pi.single 2 1 : Fin 3 → ℝ) i
  isClosed_core : IsClosed (U ∩ τ ⁻¹' Icc (-(1 / 2)) (1 / 2))

/-- The profile on the manifold. -/
def neckScale (U : Set M) (τ : M → ℝ) (ρ : ℝ → ℝ) (x : M) : ℝ :=
  1 + U.indicator (fun y => ρ (τ y) - 1) x

/-- The factors of the three fields. -/
def stretchFactor (U : Set M) (τ : M → ℝ) (ρ : ℝ → ℝ) (i : Fin 3) (x : M) : ℝ :=
  if i = 2 then (neckScale U τ ρ x)⁻¹ else 1

/-- **The stretched frame.** -/
def stretchFrame (U : Set M) (τ : M → ℝ) (ρ : ℝ → ℝ) (e : Fin 3 → (x : M) → TangentSpace I x)
    (i : Fin 3) (x : M) : TangentSpace I x :=
  stretchFactor U τ ρ i x • e i x

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
theorem one_le_neckScale {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (x : M) : 1 ≤ neckScale U τ ρ x :=
  le_add_of_nonneg_right (indicator_nonneg (fun _ _ => sub_nonneg.2 (hρ.one_le _)) x)

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
theorem neckScale_of_mem {x : M} (hx : x ∈ U) (ρ : ℝ → ℝ) :
    neckScale U τ ρ x = ρ (τ x) := by
  rw [neckScale, indicator_of_mem hx, add_sub_cancel]

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
theorem stretchFactor_ne_zero {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (i : Fin 3) (x : M) :
    stretchFactor U τ ρ i x ≠ 0 := by
  unfold stretchFactor
  split_ifs
  · exact inv_ne_zero (by linarith [one_le_neckScale (U := U) (τ := τ) hρ x])
  · exact one_ne_zero

namespace IsCollar

variable (hU : IsCollar he u U τ)
include hU

/-- Away from the collar nothing changes nearby. -/
theorem eventually_stretchFactor_eq_one {x : M} (hx : x ∉ U) {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (i : Fin 3) :
    ∀ᶠ y in 𝓝 x, stretchFactor U τ ρ i y = 1 := by
  filter_upwards [hU.isClosed_core.isOpen_compl.mem_nhds (fun h => hx h.1)] with y hy
  have hs : neckScale U τ ρ y = 1 := by
    by_cases h : y ∈ U
    · rw [neckScale_of_mem h]
      refine hρ.eq_one _ (le_of_not_gt fun hlt => hy ⟨h, ?_⟩)
      exact abs_le.1 hlt.le
    · simp [neckScale, indicator_of_notMem h]
  simp [stretchFactor, hs]

/-- The factors are smooth. -/
theorem contMDiff_stretchFactor {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (i : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (stretchFactor U τ ρ i) := fun x => by
  by_cases hx : x ∈ U
  · by_cases hi : i = 2
    · have hτ : ContMDiffAt I 𝓘(ℝ) ∞ τ x := hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx)
      have hd : ContDiffAt ℝ ∞ (fun t => (ρ t)⁻¹) (τ x) :=
        hρ.contDiff.contDiffAt.inv
          (show ρ (τ x) ≠ 0 by linarith [hρ.one_le (τ x)])
      refine (hd.contMDiffAt.comp x hτ).congr_of_eventuallyEq ?_
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      simp [stretchFactor, hi, neckScale_of_mem hy]
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [stretchFactor, hi]; rfl)
  · exact contMDiffAt_const.congr_of_eventuallyEq (hU.eventually_stretchFactor_eq_one hx hρ i)

/-- **The stretched fields form a frame.** -/
theorem isLocalFrameOn_stretchFrame {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) :
    IsLocalFrameOn I E ∞ (stretchFrame U τ ρ e) univ where
  linearIndependent {x} hx :=
    (he.linearIndependent hx).units_smul fun i =>
      Units.mk0 _ (stretchFactor_ne_zero (U := U) (τ := τ) hρ i x)
  generating {x} hx := by
    refine le_trans (he.generating hx) (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have h : (stretchFactor U τ ρ i x)⁻¹ • stretchFrame U τ ρ e i x = e i x := by
      rw [stretchFrame, smul_smul, inv_mul_cancel₀ (stretchFactor_ne_zero hρ i x), one_smul]
    show e i x ∈ _
    rw [← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  contMDiffOn i := ((hU.contMDiff_stretchFactor hρ i).contMDiffOn).smul_section (he.contMDiffOn i)

omit [IsManifold I ∞ M] hU in
/-- The derivatives along the stretched frame. -/
theorem _root_.SeibergWitten.Cylinder.frameDeriv_stretchFrame {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ρ : ℝ → ℝ) (i : Fin 3) (f : M → V) (x : M) :
    frameDeriv (stretchFrame U τ ρ e) i f x = stretchFactor U τ ρ i x • frameDeriv e i f x := by
  simp only [frameDeriv, stretchFrame, map_smul]
  rfl

/-- The coefficients in the stretched frame. -/
theorem coeff_stretchFrame {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (k : Fin 3) (x : M) (v : TangentSpace I x) :
    (hU.isLocalFrameOn_stretchFrame hρ).coeff k x v =
      (stretchFactor U τ ρ k x)⁻¹ * he.coeff k x v := by
  have hv : v = ∑ l, ((stretchFactor U τ ρ l x)⁻¹ * he.coeff l x v) •
      stretchFrame U τ ρ e l x := by
    conv_lhs => rw [← (he.toBasisAt (mem_univ x)).sum_repr v]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [stretchFrame, smul_smul, mul_right_comm, inv_mul_cancel₀ (stretchFactor_ne_zero hρ l x),
      one_mul, he.toBasisAt_coe (mem_univ x)]
    simp [IsLocalFrameOn.coeff]
  conv_lhs => rw [hv]
  rw [(hU.isLocalFrameOn_stretchFrame hρ).coeff_sum_smul (mem_univ x)]

/-- The factors change only along the last field. -/
theorem frameDeriv_stretchFactor {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) {x : M} (hx : x ∈ U)
    {p q : Fin 3} (hpq : p ≠ q) : frameDeriv e p (stretchFactor U τ ρ q) x = 0 := by
  have hτ : MDifferentiableAt I 𝓘(ℝ) τ x :=
    (hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  by_cases hq : q = 2
  · have heq : stretchFactor U τ ρ q =ᶠ[𝓝 x] (fun t => (ρ t)⁻¹) ∘ τ := by
      filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      simp [stretchFactor, hq, neckScale_of_mem hy]
    have hd1 : DifferentiableAt ℝ (fun t => (ρ t)⁻¹) (τ x) :=
      ((hρ.contDiff.differentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (τ x)).inv
          (show ρ (τ x) ≠ 0 by linarith [hρ.one_le (τ x)])
    have h2 := hU.frameDeriv_eq x hx p
    rw [Pi.single_apply, if_neg (fun h => hpq (h.trans hq.symm))] at h2
    unfold frameDeriv at h2 ⊢
    rw [heq.mfderiv_eq, mfderiv_comp x hd1.mdifferentiableAt hτ]
    exact (congrArg (mfderiv 𝓘(ℝ) 𝓘(ℝ) _ (τ x)) h2).trans (map_zero _)
  · have heq : stretchFactor U τ ρ q = fun _ => 1 := funext fun y => by
      simp [stretchFactor, hq]
    rw [frameDeriv, heq, mfderiv_const]
    rfl

/-- **The structure functions are those of the frame.** -/
theorem structureFunction_stretchFrame [FiniteDimensional ℝ E]
    {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (i j k : Fin 3) (x : M) :
    structureFunction (hU.isLocalFrameOn_stretchFrame hρ) i j k x =
      structureFunction he i j k x := by
  unfold structureFunction
  by_cases hx : x ∈ U
  · rw [hU.coeff_stretchFrame hρ]
    have hd : ∀ l, MDiffAt (T% (e l)) x := fun l =>
      ((he.contMDiffOn l).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
    have hf : ∀ l, MDiffAt (stretchFactor U τ ρ l) x := fun l =>
      (hU.contMDiff_stretchFactor hρ l x).mdifferentiableAt (by simp)
    have hbr : VectorField.mlieBracket I (stretchFrame U τ ρ e i) (stretchFrame U τ ρ e j) x =
        (stretchFactor U τ ρ i x * stretchFactor U τ ρ j x) •
          VectorField.mlieBracket I (e i) (e j) x := by
      rcases eq_or_ne i j with rfl | hij
      · simp
      show VectorField.mlieBracket I (stretchFactor U τ ρ i • e i)
        (stretchFactor U τ ρ j • e j) x = _
      rw [VectorField.mlieBracket_smul_left (hf i) (hd i),
        VectorField.mlieBracket_smul_right (hf j) (hd j)]
      have h1 : mvfderiv I (stretchFactor U τ ρ j) x (e i x) = 0 :=
        hU.frameDeriv_stretchFactor hρ hx hij
      have h2 : mvfderiv I (stretchFactor U τ ρ i) x (e j x) = 0 :=
        hU.frameDeriv_stretchFactor hρ hx hij.symm
      simp [h1, h2, smul_smul]
    rw [hbr, map_smul, smul_eq_mul]
    by_cases h2 : i = 2 ∨ j = 2 ∨ k = 2
    · rw [show he.coeff k x (VectorField.mlieBracket I (e i) (e j) x) = 0 from
        hU.structureFunction_eq_zero hx h2, mul_zero, mul_zero]
    · simp only [not_or] at h2
      simp [stretchFactor, h2.1, h2.2.1, h2.2.2]
  · have hev : ∀ l, stretchFrame U τ ρ e l =ᶠ[𝓝 x] e l := fun l => by
      filter_upwards [hU.eventually_stretchFactor_eq_one hx hρ l] with y hy
      rw [stretchFrame, hy]
      exact one_smul ℝ _
    rw [(hev i).mlieBracket_vectorField_eq (hev j), hU.coeff_stretchFrame hρ,
      (hU.eventually_stretchFactor_eq_one hx hρ k).self_of_nhds, inv_one, one_mul]

/-- **The direction is that of the frame.** -/
theorem direction_stretchFrame {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) :
    direction (hU.isLocalFrameOn_stretchFrame hρ) u = direction he u := by
  funext x
  have hc : ∀ k, (hU.isLocalFrameOn_stretchFrame hρ).coeff k x (u x) = he.coeff k x (u x) := by
    intro k
    rw [hU.coeff_stretchFrame hρ]
    by_cases hk : k = 2
    · by_cases hx : x ∈ U
      · have h := hU.direction_two x hx
        have h0 := hU.sum_direction_sq x hx
        simp only [direction, Pi.smul_apply, smul_eq_mul] at h h0
        have hne : (Real.sqrt (∑ j, he.coeff j x (u x) ^ 2))⁻¹ ≠ 0 := fun hz => by
          rw [hz] at h0
          simp at h0
        rw [hk, (mul_eq_zero.1 h).resolve_left hne, mul_zero]
      · rw [(hU.eventually_stretchFactor_eq_one hx hρ k).self_of_nhds, inv_one, one_mul]
    · simp [stretchFactor, hk]
  simp only [direction, hc]

/-- The turned stretched fields are the turned fields times the factors. -/
theorem flatField_stretchFrame {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) (i : Fin 3) (x : M) :
    flatField (hU.isLocalFrameOn_stretchFrame hρ) u i x =
      stretchFactor U τ ρ i x • flatField he u i x := by
  simp only [flatField, hU.direction_stretchFrame hρ, stretchFrame, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (fun c : ℝ => c • e k x) ?_
  fin_cases i <;> fin_cases k <;> simp [axisTurn, stretchFactor]

/-- The collar stays flat up to rotation. -/
theorem isRotatedFlatRegion_stretchFrame [FiniteDimensional ℝ E] {ρ : ℝ → ℝ}
    (hρ : IsNeckProfile ρ) :
    IsRotatedFlatRegion (hU.isLocalFrameOn_stretchFrame hρ) u U := by
  have hd := hU.direction_stretchFrame hρ
  refine ⟨hU.isOpen, by rw [hd]; exact hU.contMDiffOn_direction, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx i j => ?_⟩
  · rw [hd]
    exact hU.direction_two x hx
  · rw [hd]
    exact hU.sum_direction_sq x hx
  · rw [hd, frameDeriv_stretchFrame, hU.frameDeriv_direction x hx, smul_zero]
  · rcases eq_or_ne i j with rfl | hij
    · simp
    have hf : ∀ l, MDiffAt (stretchFactor U τ ρ l) x := fun l =>
      (hU.contMDiff_stretchFactor hρ l x).mdifferentiableAt (by simp)
    have hdF := hU.mdifferentiableAt_flatField hx
    have h0 : ∀ p q, p ≠ q →
        frameDeriv (flatField he u) p (stretchFactor U τ ρ q) x = 0 := fun p q hpq => by
      simp only [frameDeriv, flatField, map_sum, map_smul]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = q
      · have hA : axisTurn (direction he u x) p k = 0 ∨ q ≠ 2 := by
          fin_cases p <;> fin_cases q <;> simp_all [axisTurn]
        rcases hA with h | h
        · rw [h, zero_smul]; rfl
        · rw [show mfderiv I 𝓘(ℝ) (stretchFactor U τ ρ q) x = 0 by
            rw [show stretchFactor U τ ρ q = fun _ => 1 from
              funext fun y => by simp [stretchFactor, h], mfderiv_const]]
          simp; rfl
      · rw [show mfderiv I 𝓘(ℝ) (stretchFactor U τ ρ q) x (e k x) = 0 from
          hU.frameDeriv_stretchFactor hρ hx hk, smul_zero]
        rfl
    rw [show flatField (hU.isLocalFrameOn_stretchFrame hρ) u i =
        stretchFactor U τ ρ i • flatField he u i from funext fun y => hU.flatField_stretchFrame hρ i y,
      show flatField (hU.isLocalFrameOn_stretchFrame hρ) u j =
        stretchFactor U τ ρ j • flatField he u j from funext fun y => hU.flatField_stretchFrame hρ j y,
      VectorField.mlieBracket_smul_left (hf i) (hdF i),
      VectorField.mlieBracket_smul_right (hf j) (hdF j), hU.mlieBracket_flatField x hx]
    have h1 : mvfderiv I (stretchFactor U τ ρ j) x (flatField he u i x) = 0 := h0 i j hij
    have h2 : mvfderiv I (stretchFactor U τ ρ i) x (flatField he u j x) = 0 := h0 j i hij.symm
    simp [h1, h2]

/-- **The arclength has unit derivative along the last stretched field and none along the
others.** -/
theorem frameDeriv_arcLength {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) {x : M} (hx : x ∈ U) (i : Fin 3) :
    frameDeriv (stretchFrame U τ ρ e) i (fun y => arcLength ρ (τ y)) x =
      (Pi.single 2 1 : Fin 3 → ℝ) i := by
  have hτ : MDifferentiableAt I 𝓘(ℝ) τ x :=
    (hU.contMDiffOn.contMDiffAt (hU.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have h : frameDeriv e i (fun y => arcLength ρ (τ y)) x =
      ρ (τ x) * (Pi.single 2 1 : Fin 3 → ℝ) i := by
    rw [← hU.frameDeriv_eq x hx i]
    unfold frameDeriv
    show mfderiv I 𝓘(ℝ) (arcLength ρ ∘ τ) x (e i x) = _
    rw [mfderiv_comp x (hasDerivAt_arcLength hρ (τ x)).differentiableAt.mdifferentiableAt hτ,
      mfderiv_eq_fderiv, (hasDerivAt_arcLength hρ (τ x)).hasFDerivAt.fderiv]
    exact (ContinuousLinearMap.toSpanSingleton_apply (R₁ := ℝ) _ _).trans (mul_comm (G := ℝ) _ _)
  rw [frameDeriv_stretchFrame, h, smul_eq_mul, ← mul_assoc]
  by_cases hi : i = 2
  · subst hi
    simp [stretchFactor, neckScale_of_mem hx,
      inv_mul_cancel₀ (a := ρ (τ x)) (by linarith [hρ.one_le (τ x)])]
  · simp [hi]

end IsCollar

end SeibergWitten.Cylinder
