/-
Pairs near a given one which have a common slice are near it in one gauge.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.MonopoleFloer.Push.SpinorProduct

/-!
# Pairs in a common slice

Two pairs are in a common slice if their difference is co-closed and the complex scalar product of
their spinors is a nonnegative number.  If both are near a given pair after one phase for each, then
both are near it after the first phase.

## Main result

* `MonopoleFloer.tendsto_gaugeField_of_common_slice`: the second pair after the first phase.
-/

open scoped ContDiff Quaternion Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (frameDeriv_add' jetNorm jetNorm_nonneg)
open SeibergWitten (contMDiff_direction direction direction_sq_add_sq_add_sq spinorSMul
  spinorSMul_spinorSMul)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- If two sequences of pairs tend to a pair with a spinor, and the second pairs are moved by
functions into the slices of the first ones, then they still tend to it. -/
private theorem tendsto_gaugeField_of_coclosed
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {x : Field Y}
    (hx : IsSmoothField x) (hx0 : x.2 ≠ 0) {k : ℕ} (hk : 2 ≤ k) {p p' : ℕ → Field Y}
    (hp : ∀ n, IsSmoothField (p n)) (hp' : ∀ n, IsSmoothField (p' n))
    (h : Tendsto (fun n => fieldNorm e k (p n - x)) atTop (𝓝 0))
    (h' : Tendsto (fun n => fieldNorm e k (p' n - x)) atTop (𝓝 0)) {f : ℕ → Y → ℝ}
    (hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n)) {w : ℕ → Field Y}
    (hw : ∀ n, w n = gaugeField he u (fun y => Complex.exp (f n y * Complex.I)) (p' n))
    (hc : ∀ n, orbitAdjoint he u 0 ((w n).1 - (p n).1, 0) = 0)
    (hs : ∀ n, spinorProduct he u (p n).2 (w n).2 = ‖spinorProduct he u (p n).2 (w n).2‖) :
    Tendsto (fun n => fieldNorm e k (w n - x)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, spinorProduct he u (p n).2 (w n).2 ≠ 0 := by
  obtain ⟨o, e, rfl⟩ := FrameHodge.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hk)
  -- the functions are small up to constants
  obtain ⟨C, hC⟩ := exists_coclosed_le (he := he) hu hu0 m
  choose f' hf' hfc hfn using fun n =>
    hC ((p' n).1 - (p n).1) ((hp' n).1.sub (hp n).1)
  have hf0 : Tendsto (fun n => jetNorm e.toFun (m + 2) (f' n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => jetNorm_nonneg _ _) (fun n => ?_)
      (by simpa using (h'.add h).const_mul |C|)
    refine (hfn n).trans (mul_le_mul (le_abs_self C) ?_ (Real.sqrt_nonneg _) (abs_nonneg C))
    refine (fieldNorm_fst_le he (isSmoothField_sub (hp' n) (hp n))).trans
      ((fieldNorm_sub_le he (hp' n) hx (hp n) _).trans_eq ?_)
    rw [fieldNorm_sub_comm he hx (hp n)]
  have hw1 (n : ℕ) : w n = orbitPath he u (p' n) (f n) 1 := by
    rw [hw, ← gaugeField_exp (hf n)]
    simp only [one_mul]
  have h1 (n : ℕ) : ∃ c, f n + f' n = fun _ => c := by
    have hF := (hf n).add (hf' n)
    have ho := isSmoothField_orbitDirection (he := he) hF hn h0
    refine exists_eq_const he hF (congrArg Prod.fst (eq_zero_of_fieldInner_self he ho ?_))
    have h2 := orbitAdjoint_add (e := e) hn h0 (h := ((p' n).1 - (p n).1 -
      (orbitDirection he u 0 (f' n)).1, 0)) ⟨((hp' n).1.sub (hp n).1).sub
        (isSmoothField_orbitDirection (he := he) (hf' n) hn h0).1, contMDiff_const⟩ ho
    have h3 : (((p' n).1 - (p n).1 - (orbitDirection he u 0 (f' n)).1, 0) : Field Y) +
        orbitDirection he u 0 (f n + f' n) = ((w n).1 - (p n).1, 0) := by
      refine Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)
      · have h4 := frameDeriv_add' (e := e.toFun) i (hf n) (hf' n)
        simp only [hw1, orbitPath, orbitDirection, h4, Prod.fst_add, Pi.add_apply, Pi.sub_apply]
        ring
      · simp [orbitDirection, spinorSMul]
    simp only [h3, hc, hfc, Pi.zero_apply, zero_add] at h2
    simp only [fieldInner_orbitDirection hn h0 ho hF, ← h2, mul_zero, MeasureTheory.integral_zero]
  choose c hcf using h1
  have hg (n : ℕ) := exp_mem_gaugeGroup (hf' n) (-1)
  set P : ℕ → Field Y := fun n =>
    gaugeField he u (fun y => Complex.exp ((-1 * f' n y : ℝ) * Complex.I)) (p' n)
  have hP (n : ℕ) : IsSmoothField (P n) := isSmoothField_gaugeField hn (hg n) (hp' n)
  have h2 := tendsto_gaugeField_exp (he := he) hn hx hk hp' hf' h' hf0
  set θ : ℕ → ℂ := fun n => Complex.exp (c n * Complex.I)
  have hθ (n : ℕ) : ‖θ n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h3 (n : ℕ) : w n = gaugeField he u (fun _ => θ n) (P n) := by
    rw [hw, gaugeField_gaugeField hu0 (const_mem_gaugeGroup (hθ n)) (hg n)]
    refine congrArg (fun g => gaugeField he u g (p' n)) (funext fun y => ?_)
    rw [← Complex.exp_add, ← show f n y + f' n y = c n from congrFun (hcf n) y]
    push_cast
    ring_nf
  set Z : ℕ → ℂ := fun n => spinorProduct he u (p n).2 (P n).2
  have h4 (n : ℕ) : spinorProduct he u (p n).2 (w n).2 = θ n * Z n := by
    rw [h3]
    exact spinorProduct_spinorSMul hu hu0 (hp n).2 (hP n).2 _
  have h5 : Tendsto Z atTop (𝓝 (spinorProduct he u x.2 x.2)) := by
    have h6 {p : ℕ → Field Y} (hp : ∀ n, IsSmoothField (p n))
        (h : Tendsto (fun n => fieldNorm e.toFun (m + 1) (p n - x)) atTop (𝓝 0)) :
        Tendsto (fun n => fieldNorm e.toFun 0 (0, (p n).2 - x.2)) atTop (𝓝 0) :=
      squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => (fieldNorm_snd_le he
        (isSmoothField_sub (hp n) hx)).trans (fieldNorm_mono (Nat.zero_le _) _)) h
    exact tendsto_spinorProduct hu hu0 (fun n => (hp n).2) hx.2 (fun n => (hP n).2) hx.2 (h6 hp h)
      (h6 hP h2)
  set A := spinorProduct he u x.2 x.2 with hA
  have h6 : A = ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e.toFun := by
    refine Complex.ext (by simp [hA, spinorProduct, fieldInner]) ?_
    simpa using im_spinorProduct_add (he := he) hu0 x.2 x.2
  have h7 := integral_norm_sq_pos he hx.2.continuous hx0
  have hA0 : A ≠ 0 := by
    rw [h6]
    exact Complex.ofReal_ne_zero.2 h7.ne'
  have h8 := h5.eventually_ne hA0
  refine ⟨tendsto_gaugeField_const hn hx hk hP h2 hθ ?_ |>.congr fun n => by rw [h3], h8.mono
    fun n hn => ?_⟩
  · have h9 : Tendsto (fun n => (‖Z n‖ : ℂ) / Z n) atTop (𝓝 (‖A‖ / A)) :=
      ((Complex.continuous_ofReal.tendsto _).comp h5.norm).div h5 hA0
    rw [h6, Complex.norm_real, Real.norm_of_nonneg h7.le, ← h6, div_self hA0] at h9
    refine h9.congr' (h8.mono fun n hn => ?_)
    rw [div_eq_iff hn, ← h4, hs, h4, norm_mul, hθ, one_mul]
  · rw [h4]
    exact mul_ne_zero (Complex.exp_ne_zero _) hn

/-- **Pairs in a common slice.**  If two sequences of pairs in common slices tend to a pair with a
spinor, after one phase for each, then the first phases are enough for both. -/
theorem tendsto_gaugeField_of_common_slice
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {x : Field Y}
    (hx : IsSmoothField x) (hx0 : x.2 ≠ 0) {k : ℕ} (hk : 2 ≤ k) {v v' : ℕ → Field Y}
    (hv : ∀ n, IsSmoothField (v n) ∧ IsSmoothField (v' n)) {f f' : ℕ → Y → ℝ}
    (hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n)) (hf' : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f' n))
    (h : Tendsto (fun n => fieldNorm e k
      (gaugeField he u (fun y => Complex.exp (f n y * Complex.I)) (v n) - x)) atTop (𝓝 0))
    (h' : Tendsto (fun n => fieldNorm e k
      (gaugeField he u (fun y => Complex.exp (f' n y * Complex.I)) (v' n) - x)) atTop (𝓝 0))
    (hc : ∀ n, orbitAdjoint he u 0 ((v' n).1 - (v n).1, 0) = 0)
    (hs : ∀ n, spinorProduct he u (v n).2 (v' n).2 = ‖spinorProduct he u (v n).2 (v' n).2‖) :
    Tendsto (fun n => fieldNorm e k
      (gaugeField he u (fun y => Complex.exp (f n y * Complex.I)) (v' n) - x)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, spinorProduct he u (v n).2 (v' n).2 ≠ 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hexp {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  set g : ℕ → Y → ℂ := fun n y => Complex.exp (f n y * Complex.I)
  have hg (n : ℕ) : g n ∈ gaugeGroup Y := hexp (hf n)
  have h1 (n : ℕ) : (gaugeField he u (g n) (v' n)).1 - (gaugeField he u (g n) (v n)).1 =
      (v' n).1 - (v n).1 := sub_sub_sub_cancel_right _ _ _
  have h2 (n : ℕ) : spinorProduct he u (gaugeField he u (g n) (v n)).2
      (gaugeField he u (g n) (v' n)).2 = spinorProduct he u (v n).2 (v' n).2 := by
    have h3 (y : Y) := direction_sq_add_sq_add_sq he u (hu0 y)
    have h4 (y : Y) (ψ : ℍ[ℝ]) : spinorSMul (direction he u y) Complex.I
        (spinorSMul (direction he u y) (g n y) ψ) = spinorSMul (direction he u y) (g n y)
          (spinorSMul (direction he u y) Complex.I ψ) := by
      rw [spinorSMul_spinorSMul (h3 y), spinorSMul_spinorSMul (h3 y), mul_comm]
    simp only [spinorProduct, fieldInner, gaugeField, h4, inner_spinorSMul (h3 _) ((hg n).2 _)]
  have hff (n : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => f n y - f' n y := (hf n).sub (hf' n)
  have h3 (n : ℕ) : gaugeField he u (g n) (v' n) = gaugeField he u
      (fun y => Complex.exp ((f n y - f' n y : ℝ) * Complex.I))
        (gaugeField he u (fun y => Complex.exp (f' n y * Complex.I)) (v' n)) := by
    rw [gaugeField_gaugeField hu0 (hexp (hff n)) (hexp (hf' n))]
    refine congrArg (fun g => gaugeField he u g (v' n)) (funext fun y => ?_)
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]
  simpa only [h2] using tendsto_gaugeField_of_coclosed (he := he) hu hu0 hx hx0 hk
    (fun n => isSmoothField_gaugeField hn (hg n) (hv n).1)
    (fun n => isSmoothField_gaugeField hn (hexp (hf' n)) (hv n).2) h h' hff h3
    (fun n => by rw [h1, hc]) fun n => by rw [h2, ← hs]

end MonopoleFloer
