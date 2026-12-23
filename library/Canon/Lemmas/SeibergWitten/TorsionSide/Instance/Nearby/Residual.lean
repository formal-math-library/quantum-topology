/-
A monopole of a nearby datum almost solves the equations of the datum.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.SeibergWitten.Cylinder.EndEnergy
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.FrameTransport
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ShiftConvergence
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ShiftResidual
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Shift

/-!
# Monopoles of nearby data in the equations of the datum

Let the data move to nearby classes, the weights tending uniformly to zero with their derivatives
and the perturbations to that of the datum.  A monopole of a moved datum whose field has the
direction of a field of the datum, read as a configuration of that field, then has residual
tending to zero in `L²` in the equations of the datum, uniformly below a bound of its energy: on
the ends the connections agree, and the quadratic map differs from a multiple of the direction by
the energy.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.eventually_abs_frameMatrix_sub_le`: their
  matrices.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.eventually_shift_small`: the moved frames.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.eventually_residual_le`: the residual.
-/

open scoped Manifold ContDiff Quaternion Matrix ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

/-- The direction of a vector field is a unit vector where the field does not vanish. -/
private theorem sum_direction_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    {x : M} (hu : u x ≠ 0) : ∑ i, direction he u x i ^ 2 = 1 := by
  set S : ℝ := ∑ j, he.coeff j x (u x) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSne : S ≠ 0 := by
    intro h0
    apply hu
    have hc : ∀ j, he.coeff j x (u x) = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (he.coeff j x (u x))).1 h0 j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rw [he.coeff_sum_eq u (Set.mem_univ x)]
    simp [hc]
  have h1 : ∀ i, direction he u x i = (Real.sqrt S)⁻¹ * he.coeff i x (u x) := fun i => rfl
  simp only [h1, mul_pow]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hS0]
  exact inv_mul_cancel₀ hSne

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)
  {α : Type*} {l : Filter α} {S : α → d.Shift}

private theorem abs_direction_le (u : P.Field) (x : P.carrier) (i : Fin 3) :
    |direction d.isFrame u x i| ≤ 1 :=
  (norm_le_pi_norm (direction d.isFrame u x) i).trans (norm_direction_le_one d.isFrame u x)

private theorem norm_le_sum_abs {q : ℍ[ℝ]} (h : q.re = 0) :
    ‖q‖ ≤ |q.imI| + |q.imJ| + |q.imK| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h]
  nlinarith [sq_abs q.imI, sq_abs q.imJ, sq_abs q.imK,
    mul_nonneg (abs_nonneg q.imI) (abs_nonneg q.imJ),
    mul_nonneg (abs_nonneg q.imJ) (abs_nonneg q.imK),
    mul_nonneg (abs_nonneg q.imI) (abs_nonneg q.imK)]

/-- The matrices of the moved frames tend to the identity. -/
theorem eventually_abs_frameMatrix_sub_le
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε) :
    ∀ ε > 0, ∀ᶠ s in l, ∀ x i k, |frameMatrix d.isFrame (S s).frame x i k -
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ ε := by
  intro ε hε
  filter_upwards [hw ε hε] with s hs x i k
  rw [show frameMatrix d.isFrame (S s).frame x = _ from frameMatrix_shiftFrame x,
    shiftMatrix_apply, add_sub_cancel_left, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (d.abs_direction_le _ x k)).trans (hs x i).1

/-- Their derivatives tend to zero. -/
theorem eventually_abs_frameDeriv_frameMatrix_le
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε) :
    ∀ ε > 0, ∀ᶠ s in l, ∀ x i j k, |frameDeriv (S s).frame i
      (fun y => frameMatrix d.isFrame (S s).frame y j k) x| ≤ ε := by
  obtain ⟨D₀, hD₀⟩ := d.exists_bound_direction_frameDeriv
  set D := max D₀ 0
  intro ε hε
  set δ := min (1 / 12) (ε / (6 * (1 + D)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  filter_upwards [hw δ hδ] with s hs x i j k
  have h12 := (shiftFrame_bounds (S s).isFrame (x := x) fun m =>
    (hs x m).1.trans (min_le_left _ _)).1
  rw [frameDeriv_eq_sum_frameMatrix_smul d.isFrame,
    show (fun y => frameMatrix d.isFrame (S s).frame y j k) =
      fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) j k +
        (S s).weight y j * direction d.isFrame d.endField y k from funext fun y => by
      rw [show frameMatrix d.isFrame (S s).frame y = _ from frameMatrix_shiftFrame y,
        shiftMatrix_apply]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans
    ((le_of_eq (by simp : ∑ _m : Fin 3, 2 * (δ + δ * D) = 3 * (2 * (δ + δ * D)))).trans ?_))
  · have hwj : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => (S s).weight y j) x :=
      (contMDiff_pi_space.1 (S s).contMDiff_weight j).mdifferentiableAt (by simp)
    have hnk : MDifferentiableAt (𝓡 3) 𝓘(ℝ)
        (fun y => direction d.isFrame d.endField y k) x :=
      (contMDiff_pi_space.1 d.contMDiff_direction_endField k).mdifferentiableAt (by simp)
    have hprod : MDifferentiableAt (𝓡 3) 𝓘(ℝ)
        (fun y => (S s).weight y j * direction d.isFrame d.endField y k) x := hwj.mul hnk
    rw [smul_eq_mul, abs_mul]
    refine mul_le_mul (h12 i m) ?_ (abs_nonneg _) zero_le_two
    rw [frameDeriv_fun_add d.frame m mdifferentiableAt_const hprod, frameDeriv_fun_const,
      zero_add, frameDeriv_fun_mul d.frame m hwj hnk, add_comm δ]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · refine mul_le_mul (hs x j).1 ?_ (abs_nonneg _) hδ.le
      rw [show frameDeriv d.frame m (fun y => direction d.isFrame d.endField y k) x = _ from
        frameDeriv_clm_apply d.frame m (ContinuousLinearMap.proj (R := ℝ) k)
          (d.contMDiff_direction_endField.mdifferentiableAt (by simp))]
      exact (norm_le_pi_norm _ k).trans ((hD₀ x m).trans (le_max_left _ _))
    · exact (mul_le_of_le_one_right (abs_nonneg _) (d.abs_direction_le _ x k)).trans
        ((hs x j).2 m)
  · have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 12) (ε / (6 * (1 + D))))
    linarith

/-- **The moved frames tend to the frame**, with their spin connections. -/
theorem eventually_shift_small
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε) :
    ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ‖spinCoeff (S s).isFrame i x -
        ∑ k, frameMatrix d.isFrame (S s).frame x i k • spinCoeff d.isFrame k x‖ ≤ ε := by
  obtain ⟨B₀, hB₀⟩ := d.exists_bound_structureFunction
  set B := max B₀ 0
  have hB : ∀ x i j k, |structureFunction d.isFrame i j k x| ≤ B := fun x i j k =>
    (hB₀ x i j k).trans (le_max_left _ _)
  have hA := d.eventually_abs_frameMatrix_sub_le hw
  have hdA := d.eventually_abs_frameDeriv_frameMatrix_le hw
  intro ε hε
  set σ := min (1 / 12) (ε / (5 + 14 * B))
  have hσ : 0 < σ := lt_min (by norm_num) (div_pos hε (by positivity))
  filter_upwards [eventually_abs_structureFunction_sub_le (e' := fun s => (S s).frame)
    (he' := fun s => (S s).isFrame) hB hA hdA σ hσ, hA σ hσ, hw ε hε] with s hs hAs hws x i
  refine ⟨(hws x i).1, ?_⟩
  set A := frameMatrix d.isFrame (S s).frame x
  have hΓ : ∀ a b c, |frameLeviCivitaCoeff (S s).isFrame a b c x -
      frameLeviCivitaCoeff d.isFrame a b c x| ≤ 3 / 2 * σ := fun a b c => by
    simp only [frameLeviCivitaCoeff]
    have h1 := abs_le.1 (hs x a b c)
    have h2 := abs_le.1 (hs x b c a)
    have h3 := abs_le.1 (hs x c a b)
    rw [abs_le]
    constructor <;> linarith
  have hΓ₀ : ∀ a b c, |frameLeviCivitaCoeff d.isFrame a b c x| ≤ 3 / 2 * B := fun a b c => by
    simp only [frameLeviCivitaCoeff]
    have h1 := abs_le.1 (hB x a b c)
    have h2 := abs_le.1 (hB x b c a)
    have h3 := abs_le.1 (hB x c a b)
    rw [abs_le]
    constructor <;> linarith
  have h1 : ‖spinCoeff (S s).isFrame i x - spinCoeff d.isFrame i x‖ ≤ 9 / 2 * σ := by
    refine (norm_le_sum_abs (sub_self (0 : ℝ))).trans ?_
    linarith [show |(spinCoeff (S s).isFrame i x - spinCoeff d.isFrame i x).imI| ≤ _ from hΓ i 1 2,
      show |(spinCoeff (S s).isFrame i x - spinCoeff d.isFrame i x).imJ| ≤ _ from hΓ i 2 0,
      show |(spinCoeff (S s).isFrame i x - spinCoeff d.isFrame i x).imK| ≤ _ from hΓ i 0 1]
  have h2 : ∀ k, ‖spinCoeff d.isFrame k x‖ ≤ 9 / 2 * B := fun k => by
    refine (norm_le_sum_abs (rfl : (spinCoeff d.isFrame k x).re = 0)).trans ?_
    linarith [show |(spinCoeff d.isFrame k x).imI| ≤ _ from hΓ₀ k 1 2,
      show |(spinCoeff d.isFrame k x).imJ| ≤ _ from hΓ₀ k 2 0,
      show |(spinCoeff d.isFrame k x).imK| ≤ _ from hΓ₀ k 0 1]
  have e : spinCoeff (S s).isFrame i x - ∑ k, A i k • spinCoeff d.isFrame k x =
      (spinCoeff (S s).isFrame i x - spinCoeff d.isFrame i x) -
        ∑ k, (A i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k) • spinCoeff d.isFrame k x := by
    simp [sub_smul, Finset.sum_sub_distrib, Matrix.one_apply]
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add h1 ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ => (norm_smul_le _ _).trans (mul_le_mul
      ((Real.norm_eq_abs _).trans_le (hAs x i k)) (h2 k) (norm_nonneg _) hσ.le)))).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 12) (ε / (5 + 14 * B)))
  have : 0 ≤ σ * B := mul_nonneg hσ.le (le_max_right _ _)
  push_cast
  linarith

/-- The residual at a point, against the densities of the energy. -/
private theorem norm_sq_residual_le (hP : P.numEnds ≠ 0) {S : d.Shift} {u u' : P.Field}
    (hu : IsEndField d.isFrame d.endField u)
    (hdir : direction S.isFrame u' = direction d.isFrame u) {R : ℝ}
    (hout : ∀ x, R < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    {f' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole S.isFrame u' S.form d.reference f') {t : ℝ} (ht24 : t ≤ 1 / 24)
    (x : P.carrier)
    (hsmall : ∀ i, |S.weight x i| ≤ t ∧ ‖spinCoeff S.isFrame i x -
      ∑ k, frameMatrix d.isFrame S.frame x i k • spinCoeff d.isFrame k x‖ ≤ t)
    (hform : ∀ k : Fin 3, |S.form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
      d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ t) :
    let f := fun y => ((f' y).1, frameMatrix S.isFrame d.frame y *ᵥ (f' y).2)
    let T := fun x => ∑ i, ‖spinorDeriv S.isFrame u' x (f' x).2 (f' x).1
      (fun j => (frameDeriv S.frame j f' x).1) i‖ ^ 2
    ‖seibergWittenAt d.isFrame u (d.form u) x (f x, fun i => frameDeriv d.frame i f x)‖ ^ 2 ≤
      2500 * t ^ 2 * ({x | 0 < d.exhaustion x}.indicator (fun x => T x +
            (‖(f' x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
            + 2 * d.strength * normalBetaSq (direction S.isFrame u' x) (f' x).1) x +
          {x | d.exhaustion x ≤ 0}.indicator (fun x => T x + ‖(f' x).1‖ ^ 4 + 1) x +
          {x | d.exhaustion x ≤ R}.indicator (fun _ => d.strength ^ 2) x) := by
  intro f T
  set r := d.strength
  set U := {x | 0 < d.exhaustion x}
  set K := {x | d.exhaustion x ≤ 0}
  set L := {x | d.exhaustion x ≤ R}
  set res := fun x => seibergWittenAt d.isFrame u (d.form u) x
    (f x, fun i => frameDeriv d.frame i f x)
  show ‖res x‖ ^ 2 ≤ _
  have hn : direction d.isFrame u x 0 ^ 2 + direction d.isFrame u x 1 ^ 2 +
      direction d.isFrame u x 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_direction_sq d.isFrame u (hu.ne_zero x)
  have hT0 : 0 ≤ T x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ := transportJet_frameDeriv d.isFrame S.isFrame hf.contMDiff x
  have heq : seibergWittenAt S.isFrame u' S.form x
      (transportJet d.isFrame S.frame x (f x, fun i => frameDeriv d.frame i f x)) = 0 := by
    rw [hJ]
    exact hf.equation x
  have hA : frameMatrix d.isFrame S.frame x =
      shiftMatrix (direction d.isFrame d.endField x) (S.weight x) := frameMatrix_shiftFrame x
  have hall : ∀ κ c, (∀ i, ‖spinCoeff S.isFrame i x -
      ∑ k, frameMatrix d.isFrame S.frame x i k • spinCoeff d.isFrame k x‖ ≤ κ) →
      ‖res x‖ ^ 2 ≤ 96 * t ^ 2 * T x + 8 * κ ^ 2 * ‖(f' x).1‖ ^ 2 +
        72 * t ^ 2 * (∑ k, (cliffordCLM k (f' x).1 ((f' x).1 * imQ (direction d.isFrame u x)) +
          c * direction d.isFrame d.endField x k) ^ 2) +
        2 * ∑ k : Fin 3, (S.form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
          d.form u x ![d.frame (k + 1) x, d.frame (k + 2) x]) ^ 2 := fun κ c hκ => by
    have h := norm_sq_seibergWittenAt_shift_le (η := d.form u) hdir hA
      (d.abs_direction_le _ x) ht24 (fun i => (hsmall i).1) hκ heq c
    rw [hJ] at h
    exact h
  have hformu : d.form u = d.form d.endField := d.form_eq hP u
  have hLr : 0 ≤ L.indicator (fun _ => r ^ 2) x := indicator_nonneg (fun _ _ => sq_nonneg r) x
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  by_cases hx : x ∈ U
  · have hxK : x ∉ K := fun h => not_lt.2 (show d.exhaustion x ≤ 0 from h) hx
    have hzero : ∀ i, ‖spinCoeff S.isFrame i x -
        ∑ k, frameMatrix d.isFrame S.frame x i k • spinCoeff d.isFrame k x‖ ≤ 0 := fun i => by
      rw [d.isRotatedFlatRegion.spinCoeff_eq_sum S.isRotatedFlatRegion S.direction_eq hx,
        sub_self, norm_zero]
    have hη0 : ∑ k : Fin 3, (S.form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
          d.form u x ![d.frame (k + 1) x, d.frame (k + 2) x]) ^ 2 = 0 := by
      simp [hformu, S.form_eq x hx]
    have hb := normalBetaSq_nonneg hn (f' x).1
    rw [← hdir] at hb
    have hrb := mul_nonneg d.strength_pos.le hb
    simp only [indicator_of_mem hx, indicator_of_notMem hxK, add_zero]
    by_cases hL : x ∈ L
    · have h := hall 0 0 hzero
      simp only [hη0, zero_mul, add_zero, sum_cliffordCLM_sq hn] at h
      simp only [indicator_of_mem hL]
      refine h.trans ?_
      nlinarith [mul_nonneg ht2 (sq_nonneg (‖(f' x).1‖ ^ 2 - 8 * r)),
        mul_nonneg ht2 hT0, mul_nonneg ht2 hrb, mul_nonneg ht2 (sq_nonneg r),
        mul_nonneg ht2 (sq_nonneg (‖(f' x).1‖ ^ 2 - 4 * r))]
    · have h := hall 0 (4 * r) hzero
      rw [← hout x (not_le.1 hL), sum_cliffordCLM_add_sq hn, hη0] at h
      simp only [indicator_of_notMem hL, add_zero]
      refine h.trans ?_
      rw [← hdir]
      nlinarith [mul_nonneg ht2 hT0, mul_nonneg ht2 hrb,
        mul_nonneg ht2 (sq_nonneg (‖(f' x).1‖ ^ 2 - 4 * r))]
  · have hxK : x ∈ K := show d.exhaustion x ≤ 0 from not_lt.1 hx
    have h := hall t 0 fun i => (hsmall i).2
    simp only [zero_mul, add_zero, sum_cliffordCLM_sq hn] at h
    have h6 : ∑ k : Fin 3, (S.form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
          d.form u x ![d.frame (k + 1) x, d.frame (k + 2) x]) ^ 2 ≤ ∑ _k : Fin 3, t ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hformu, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hform k) 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    simp only [indicator_of_notMem hx, indicator_of_mem hxK, zero_add]
    refine h.trans ?_
    push_cast at h6
    nlinarith [mul_nonneg ht2 (sq_nonneg (‖(f' x).1‖ ^ 2 - 1)), mul_nonneg ht2 hT0,
      mul_nonneg ht2 hLr, mul_nonneg ht2 (sq_nonneg (‖(f' x).1‖ ^ 2))]

/-- Integrals for two volumes with bounded ratio. -/
private theorem setIntegral_le_two_mul {X : Type*} [MeasurableSpace X] {ν ν' : Measure X}
    (hvol : ν ≤ ENNReal.ofReal 2 • ν') {A : Set X} {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hqi : IntegrableOn q A ν') :
    IntegrableOn q A ν ∧ ∫ x in A, q x ∂ν ≤ 2 * ∫ x in A, q x ∂ν' := by
  have hle : ν.restrict A ≤ ENNReal.ofReal 2 • ν'.restrict A := by
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono subset_rfl hvol
  have hqi2 := hqi.smul_measure (c := ENNReal.ofReal 2) ENNReal.ofReal_ne_top
  refine ⟨hqi2.mono_measure hle, (integral_mono_measure hle (ae_of_all _ hq) hqi2).trans_eq ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal zero_le_two, smul_eq_mul]

/-- **The residual of monopoles of nearby data** tends to zero in `L²`, uniformly below a bound of
the energy. -/
theorem eventually_residual_le (hP : P.numEnds ≠ 0)
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε)
    (hη : ∀ ε > 0, ∀ᶠ s in l, ∀ x (k : Fin 3),
      |(S s).form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
        d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ ε)
    (R B : ℝ) : ∀ ε > 0, ∀ᶠ s in l, ∀ u u' f', IsEndField d.isFrame d.endField u →
      direction (S s).isFrame u' = direction d.isFrame u →
      (∀ x, R < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x) →
      IsEndMonopole (S s).isFrame u' (S s).form d.reference f' →
      IntegrableOn (fun x => ∑ i, ‖spinorDeriv (S s).isFrame u' x (f' x).2 (f' x).1
            (fun j => (frameDeriv (S s).frame j f' x).1) i‖ ^ 2
          + (‖(f' x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
          + 2 * d.strength * normalBetaSq (direction (S s).isFrame u' x) (f' x).1)
        {x | 0 < d.exhaustion x} (frameVolume (S s).frame) →
      ∫ x in {x | 0 < d.exhaustion x}, (∑ i, ‖spinorDeriv (S s).isFrame u' x (f' x).2 (f' x).1
            (fun j => (frameDeriv (S s).frame j f' x).1) i‖ ^ 2
          + (‖(f' x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
          + 2 * d.strength * normalBetaSq (direction (S s).isFrame u' x) (f' x).1)
        ∂frameVolume (S s).frame ≤ B →
      ∫ x in {x | d.exhaustion x ≤ 0}, (∑ i, ‖spinorDeriv (S s).isFrame u' x (f' x).2 (f' x).1
            (fun j => (frameDeriv (S s).frame j f' x).1) i‖ ^ 2 + ‖(f' x).1‖ ^ 4)
        ∂frameVolume (S s).frame ≤ B →
      let f := fun y => ((f' y).1, frameMatrix (S s).isFrame d.frame y *ᵥ (f' y).2)
      MemLp (fun x => seibergWittenAt d.isFrame u (d.form u) x
          (f x, fun i => frameDeriv d.frame i f x)) 2 (frameVolume d.frame) ∧
        ∫ x, ‖seibergWittenAt d.isFrame u (d.form u) x
          (f x, fun i => frameDeriv d.frame i f x)‖ ^ 2 ∂frameVolume d.frame ≤ ε := by
  intro ε hε
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  set ν := frameVolume d.frame
  set r := d.strength
  set U := {x | 0 < d.exhaustion x}
  set K := {x | d.exhaustion x ≤ 0}
  set L := {x | d.exhaustion x ≤ R}
  set N := 4 * |B| + ν.real K + r ^ 2 * ν.real L + 1
  have hN : 0 < N := by positivity
  set t := min (1 / 24) (ε / (2500 * N))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht24 : t ≤ 1 / 24 := min_le_left _ _
  filter_upwards [d.eventually_shift_small hw t ht, hη t ht] with s hsmall hform u u' f' hu hdir
    hout hf hi hI hK f
  have := isLocallyFiniteMeasure_frameVolume (S s).isFrame
  set ν' := frameVolume (S s).frame
  set res := fun x => seibergWittenAt d.isFrame u (d.form u) x
    (f x, fun i => frameDeriv d.frame i f x)
  set T := fun x => ∑ i, ‖spinorDeriv (S s).isFrame u' x (f' x).2 (f' x).1
    (fun j => (frameDeriv (S s).frame j f' x).1) i‖ ^ 2
  set G := fun x => T x + (‖(f' x).1‖ ^ 2 - 4 * r) ^ 2 / 8
    + 2 * r * normalBetaSq (direction (S s).isFrame u' x) (f' x).1
  set H := fun x => T x + ‖(f' x).1‖ ^ 4
  have hdir' := contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero
  have hn : ∀ x, direction d.isFrame u x 0 ^ 2 + direction d.isFrame u x 1 ^ 2 +
      direction d.isFrame u x 2 ^ 2 = 1 := fun x => by
    simpa [Fin.sum_univ_three] using sum_direction_sq d.isFrame u (hu.ne_zero x)
  have hT0 : ∀ x, 0 ≤ T x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    have hb := normalBetaSq_nonneg (hn x) (f' x).1
    rw [← hdir] at hb
    have := mul_nonneg d.strength_pos.le hb
    simp only [G]
    nlinarith [hT0 x, sq_nonneg (‖(f' x).1‖ ^ 2 - 4 * r)]
  set g := fun x => 2500 * t ^ 2 * (U.indicator G x + K.indicator (fun x => H x + 1) x +
    L.indicator (fun _ => r ^ 2) x)
  have hUm : MeasurableSet U := d.isRotatedFlatRegion.isOpen.measurableSet
  have hKc : IsCompact K := d.isCompact_le 0
  have hLc : IsCompact L := d.isCompact_le R
  -- the pointwise bound
  have hle : ∀ x, ‖res x‖ ^ 2 ≤ g x := fun x =>
    d.norm_sq_residual_le hP hu hdir hout hf ht24 x (hsmall x) (hform x)
  -- the two volumes
  have hvol : ν ≤ ENNReal.ofReal 2 • ν' :=
    frameVolume_le_smul_of_frameRatio_le (S s).isFrame d.isFrame fun x =>
      (shiftFrame_bounds (S s).isFrame fun i => (hsmall x i).1.trans
        (ht24.trans (by norm_num))).2.2.2
  have hHc : Continuous H := (continuous_finsetSum _ fun i _ =>
    (continuous_spinorDeriv_of_contMDiff (hdir ▸ hdir') hf.contMDiff i).norm.pow 2).add
      ((continuous_fst.comp hf.contMDiff.continuous).norm.pow 4)
  obtain ⟨hGi, hGB⟩ := setIntegral_le_two_mul hvol hG0 hi
  obtain ⟨hHi, hHB⟩ := setIntegral_le_two_mul hvol (fun x => add_nonneg (hT0 x) (by positivity))
    (hHc.continuousOn.integrableOn_compact hKc)
  have hH1 : IntegrableOn (fun x => H x + 1) K ν :=
    hHi.add (integrableOn_const hKc.measure_lt_top.ne)
  have hr : IntegrableOn (fun _ => r ^ 2) L ν := integrableOn_const hLc.measure_lt_top.ne
  have i1 : Integrable (U.indicator G) ν := hGi.integrable_indicator hUm
  have i2 : Integrable (K.indicator fun x => H x + 1) ν :=
    hH1.integrable_indicator hKc.measurableSet
  have i3 : Integrable (L.indicator fun _ => r ^ 2) ν := hr.integrable_indicator hLc.measurableSet
  have hg : Integrable g ν := ((i1.add i2).add i3).const_mul _
  have hres : Continuous res := by
    refine continuous_seibergWittenAt_jet ⟨hu.contMDiff, hu.ne_zero⟩ (fun i j => ?_)
      (contMDiff_read d.isFrame (S s).isFrame hf.contMDiff)
    exact IsSmoothForm.contMDiff_apply_vectorFields (d.isSmoothForm_form u)
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame i)
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame j)
  have hsq : Integrable (fun x => ‖res x‖ ^ 2) ν :=
    hg.mono' (hres.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle x)
  refine ⟨(memLp_two_iff_integrable_sq_norm hres.aestronglyMeasurable).2 hsq,
    (integral_mono hsq hg hle).trans ?_⟩
  have hgint : ∫ x, g x ∂ν = 2500 * t ^ 2 *
      ((∫ x in U, G x ∂ν) + ((∫ x in K, H x ∂ν) + ν.real K) + r ^ 2 * ν.real L) := by
    have e := integral_add (i1.add i2) i3
    have e' := integral_add i1 i2
    simp only [Pi.add_apply] at e e'
    simp only [g]
    rw [integral_const_mul, e, e',
      integral_indicator hUm, integral_indicator hKc.measurableSet,
      integral_indicator_const _ hLc.measurableSet,
      integral_add hHi (integrableOn_const hKc.measure_lt_top.ne), setIntegral_const]
    simp only [smul_eq_mul, mul_one]
    ring
  rw [hgint]
  refine (mul_le_mul_of_nonneg_left (b := (∫ x in U, G x ∂ν) + ((∫ x in K, H x ∂ν) + ν.real K) +
    r ^ 2 * ν.real L) (c := N) ?_ (by positivity)).trans ?_
  · have hB := le_abs_self B
    linarith
  · have h1 : t * (2500 * N) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : t ^ 2 ≤ t := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2500 * N)]

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
