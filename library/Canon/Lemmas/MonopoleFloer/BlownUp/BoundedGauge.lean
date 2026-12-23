/-
Gauge transformations that are bounded with all derivatives, and pairs that tend to zero.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.MovingGauge

/-!
# Bounded gauge transformations

If the differentials of functions `f` on a closed three-manifold are bounded with all derivatives,
then so are the gauge transformations `exp (i f)`.  These keep pairs that tend to zero.  This holds
for the gauge transformations between two paths of pairs which converge.

## Main results

* `MonopoleFloer.exists_eventually_supSize_exp_le`: the gauge transformations `exp (i f)`.
* `MonopoleFloer.tendsToField_turnField_zero`: pairs that tend to zero.
* `MonopoleFloer.exists_eventually_supSize_frameDeriv_le`: functions between converging paths.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- **Gauge transformations with bounded differentials** are bounded with all derivatives. -/
theorem exists_eventually_supSize_exp_le {α : Type*} {l : Filter α} {f : α → Y → ℝ}
    (hf : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f a))
    (h : ∀ i k, ∃ C : ℝ≥0, ∀ᶠ a in l, supSize e univ k (frameDeriv e i (f a)) ≤ C) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ᶠ a in l, supSize e univ k (fun y => Complex.exp (f a y * Complex.I)) ≤ C := by
  induction k with
  | zero =>
    refine ⟨1, .of_forall fun a => iSup₂_le fun y _ => ?_⟩
    rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one, ENNReal.coe_one]
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    choose D hD using fun i => h i k
    refine ⟨C + ∑ i, ‖linearPhase‖₊ * (D i * C), ?_⟩
    filter_upwards [hC, eventually_all.2 hD] with a h1 h2
    rw [supSize_succ, ENNReal.coe_add, ENNReal.ofNNReal_finsetSum]
    refine add_le_add h1 (Finset.sum_le_sum fun i _ => ?_)
    have h3 : frameDeriv e i (fun y => Complex.exp (f a y * Complex.I)) =
        fun y => linearPhase (frameDeriv e i (f a) y) (Complex.exp (f a y * Complex.I)) := by
      funext y
      rw [SeibergWitten.frameDeriv_expI ((hf a).mdifferentiableAt (by simp)), linearPhase_apply,
        Complex.real_smul]
      ring
    rw [h3, ENNReal.coe_mul, ENNReal.coe_mul]
    refine (supSize_bilin_le he linearPhase (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i) (hf a)) (contMDiff_expI (hf a))).trans ?_
    exact mul_le_mul' le_rfl (mul_le_mul' (h2 i) h1)

set_option maxSynthPendingDepth 3 in
/-- **Pairs that tend to zero** do so after gauge transformations which are bounded. -/
theorem tendsToField_turnField_zero [CompactSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {l : Filter ℝ} {g : ℝ → Y → ℂ}
    (hg : ∀ t, g t ∈ gaugeGroup Y)
    (hC : ∀ k, ∃ C : ℝ≥0, ∀ᶠ t in l, supSize e univ k (g t) ≤ C) {z : ℝ → Field Y}
    (hz : ∀ t, IsSmoothField (z t)) (h : TendsToField e l z 0) :
    TendsToField e l (fun t => turnField he u (g t) (z t)) 0 := by
  have hN := contMDiff_phaseFactor hn
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (0 : Y → ℍ[ℝ]) := contMDiff_const
  have hP (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
      phaseFactor (direction he u y) (g t y) :=
    contMDiff_bilin (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℍ[ℝ])) hN (hg t).1
  refine ⟨h.1, (tendsSmoothly_iff_isSupClose he (fun t => (isSmoothField_turnField hn (hg t)
    (hz t)).2) h0).2 fun k => ?_⟩
  obtain ⟨C, hC⟩ := hC k
  have h1 := (tendsSmoothly_iff_isSupClose he (fun t => (hz t).2) h0).1 h.2 k
  refine tendsto_zero_of_le_mul (C := ‖ContinuousLinearMap.mul ℝ ℍ[ℝ]‖ₑ *
    (‖ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℍ[ℝ])‖ₑ * (supSize e univ k (fun y =>
      phaseFactor (direction he u y)) * C))) (ENNReal.mul_ne_top enorm_ne_top (ENNReal.mul_ne_top
        enorm_ne_top (ENNReal.mul_ne_top (supSize_lt_top he isCompact_univ hN).ne
          ENNReal.coe_ne_top))) h1 ?_
  filter_upwards [hC] with t ht
  have h2 : (turnField he u (g t) (z t)).2 = fun y => ContinuousLinearMap.mul ℝ ℍ[ℝ] ((z t).2 y)
      (phaseFactor (direction he u y) (g t y)) := funext fun y => (mul_phaseFactor _ _ _).symm
  rw [sub_zero, sub_zero, h2]
  refine (supSize_bilin_le he _ (hz t).2 (hP t)).trans ?_
  rw [mul_assoc, mul_comm (supSize e univ k (z t).2)]
  refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
  exact (supSize_bilin_le he (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℍ[ℝ])) hN (hg t).1).trans
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl ht))

/-- **The functions between two converging paths** of pairs have bounded differentials. -/
theorem exists_eventually_supSize_frameDeriv_le [CompactSpace Y]
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    {l : Filter ℝ} {f : ℝ → Y → ℝ} (hf : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f t)) {z z' : ℝ → Field Y}
    {x x' : Field Y} (hz : ∀ t, IsSmoothField (z t)) (hz' : ∀ t, IsSmoothField (z' t))
    (hx : IsSmoothField x) (hx' : IsSmoothField x') (h : TendsToField e l z x)
    (h' : TendsToField e l z' x')
    (hzz' : ∀ t, (z' t).1 = (gaugeField he u (fun y => Complex.exp (f t y * Complex.I)) (z t)).1)
    (i : Fin 3) (k : ℕ) : ∃ C : ℝ≥0, ∀ᶠ t in l, supSize e univ k (frameDeriv e i (f t)) ≤ C := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := (1 / 2 : ℝ) • .proj i
  have h1 := (((tendsSmoothly_iff_isSupClose he (fun t => (hz t).1) hx.1).1 h.1 k).clm he
    (fun t => (hz t).1) (fun _ => hx.1) L).add he
    (fun t => L.contMDiff.comp (hz t).1) (fun _ => L.contMDiff.comp hx.1)
    (fun t => (-L).contMDiff.comp (hz' t).1) (fun _ => (-L).contMDiff.comp hx'.1)
    (((tendsSmoothly_iff_isSupClose he (fun t => (hz' t).1) hx'.1).1 h'.1 k).clm he
      (fun t => (hz' t).1) (fun _ => hx'.1) (-L))
  have h2 (t : ℝ) : frameDeriv e i (f t) = fun y => L ((z t).1 y) + (-L) ((z' t).1 y) := by
    funext y
    have h3 : (Complex.exp (f t y * Complex.I))⁻¹ *
        frameDeriv e i (fun y => Complex.exp (f t y * Complex.I)) y =
          frameDeriv e i (f t) y * Complex.I := by
      rw [SeibergWitten.frameDeriv_expI ((hf t).mdifferentiableAt (by simp)), Complex.real_smul]
      field_simp
    have h4 : (z' t).1 y i = (z t).1 y i - 2 * frameDeriv e i (f t) y := by
      rw [hzz']
      exact (congrArg (fun r : ℂ => (z t).1 y i - 2 * r.im) h3).trans (by simp)
    simp only [L, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, h4, smul_eq_mul]
    ring
  simp only [h2]
  exact h1.eventually_le_limit he (fun t => (L.contMDiff.comp (hz t).1).add
    ((-L).contMDiff.comp (hz' t).1)) ((L.contMDiff.comp hx.1).add ((-L).contMDiff.comp hx'.1))
      isCompact_univ

end MonopoleFloer
