/-
Weighted norms of the tangential derivatives of a product with a cut-off.
-/
import Canon.Lemmas.Analysis.NahmPole.WeightedEstimate
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.Bounds

/-!
# Products with cut-offs in tangential weighted spaces

A function whose tangential derivatives are all weighted square integrable on compact sets, with
their normal derivatives in the weight of one power less, keeps this on all of `t > 0` after
multiplication with a cut-off.

## Main definitions

* `NahmPole.IsTangentiallyIntegrable`: the class of functions.

## Main results

* `NahmPole.IsTangentiallyIntegrable.integrableOn_smul`: the bound for a product.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
  {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {lam : ℝ} {W : Set E} {w : E → F}

/-- The density of the weighted norm of a function with its normal derivative. -/
def weightedDensity (t : E →L[ℝ] ℝ) (e : E) (lam : ℝ) (f : E → F) (x : E) : ℝ :=
  t x ^ (-2 * lam - 1) * ‖f x‖ ^ 2 + t x ^ (-2 * lam + 1) * ‖fderiv ℝ f x e‖ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The density is nonnegative. -/
theorem weightedDensity_nonneg (f : E → F) {x : E} (hx : 0 < t x) :
    0 ≤ weightedDensity t e lam f x := by
  have := Real.rpow_pos_of_pos hx (-2 * lam - 1)
  have := Real.rpow_pos_of_pos hx (-2 * lam + 1)
  simp only [weightedDensity]; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The density of a smooth function is continuous for `t > 0`. -/
theorem continuousAt_weightedDensity {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hx : 0 < t x) : ContinuousAt (weightedDensity t e lam f) x :=
  (((hasFDerivAt_weight t _ hx).continuousAt).mul (hf.continuousAt.norm.pow 2)).add
    ((hasFDerivAt_weight t _ hx).continuousAt.mul
      (((hf.fderiv_right (m := ∞) le_rfl).continuousAt.clm_apply continuousAt_const).norm.pow 2))

/-- Smooth on `W` for `t > 0`, with all tangential derivatives of finite weighted norm on compact
subsets of `W`, and their normal derivatives in the weight of one power less. -/
structure IsTangentiallyIntegrable (μ : Measure E) (t : E →L[ℝ] ℝ) (e : E) (v : ι → E) (lam : ℝ)
    (W : Set E) (w : E → F) : Prop where
  smooth : ∀ x ∈ W, 0 < t x → ContDiffAt ℝ ∞ w x
  integrable : ∀ l, ∀ K, IsCompact K → K ⊆ W →
    IntegrableOn (weightedDensity t e lam (tangentialDeriv v l w)) (K ∩ {x | 0 < t x}) μ

namespace IsTangentiallyIntegrable

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Derivatives along the boundary stay in the class. -/
protected theorem tangentialDeriv (hw : IsTangentiallyIntegrable μ t e v lam W w) (l : List ι) :
    IsTangentiallyIntegrable μ t e v lam W (tangentialDeriv v l w) := by
  refine ⟨fun x hx hx' => contDiffAt_tangentialDeriv (hw.smooth x hx hx') l,
    fun l' K hK hKW => ?_⟩
  have h : ∀ (l' : List ι), tangentialDeriv v l' (tangentialDeriv v l w) =
      tangentialDeriv v (l' ++ l) w := fun l' => by
    induction l' with
    | nil => rfl
    | cons j l' ih => simp only [List.cons_append, NahmPole.tangentialDeriv, ih]
  rw [h]
  exact hw.integrable _ K hK hKW

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A product with a function supported in `W` is smooth for `t > 0`. -/
theorem contDiffAt_smul (hw : ∀ x ∈ W, 0 < t x → ContDiffAt ℝ ∞ w x) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχW : tsupport χ ⊆ W) {x : E} (hx : 0 < t x) :
    ContDiffAt ℝ ∞ (fun y => χ y • w y) x := by
  by_cases hxs : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hw x (hχW hxs) hx)
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxs] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

omit [FiniteDimensional ℝ E] in
/-- **Products with cut-offs.**  All tangential derivatives of the product with a cut-off have
finite weighted norm over `t > 0`, with their normal derivatives. -/
theorem integrableOn_smul (hw : IsTangentiallyIntegrable μ t e v lam W w) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχW : tsupport χ ⊆ W) (l : List ι) :
    IntegrableOn (weightedDensity t e lam (tangentialDeriv v l fun x => χ x • w x))
      {x | 0 < t x} μ := by
  set S := {x : E | 0 < t x}
  have hS : IsOpen S := isOpen_lt continuous_const t.continuous
  induction l using List.reverseRecOn generalizing w χ with
  | nil =>
    set K := tsupport χ
    have hK : IsCompact K := hχc
    have hm : MeasurableSet (K ∩ S) := hK.measurableSet.inter hS.measurableSet
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (f := fun x => (χ x, fderiv ℝ χ x e, t x))
      (hχ.continuous.prodMk (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
        t.continuous)).continuousOn
    refine IntegrableOn.of_forall_sdiff_eq_zero
      (s := K ∩ S) ?_ hS.measurableSet fun x hx => ?_
    · refine Integrable.mono'
        ((hw.integrable [] K hK hχW).const_mul (M ^ 2 + 2 * M ^ 4 + 2 * M ^ 2))
        ((continuousOn_of_forall_continuousAt fun x hx => continuousAt_weightedDensity
          (contDiffAt_smul hw.smooth hχ hχW hx.2) hx.2).aestronglyMeasurable hm)
        ((ae_restrict_mem hm).mono fun x hx => ?_)
      have hxs : 0 < t x := hx.2
      rw [Real.norm_eq_abs, abs_of_nonneg (weightedDensity_nonneg _ hxs)]
      have hb := hM x hx.1
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hb
      obtain ⟨h1, h2, h3⟩ := hb
      have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
      have q1 : χ x ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have q2 : fderiv ℝ χ x e ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have q3 : t x ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have e1 : t x ^ (-2 * lam + 1) = t x ^ (-2 * lam - 1) * t x ^ 2 := by
        rw [← Real.rpow_natCast (t x) 2, ← Real.rpow_add hxs]
        norm_num
        ring_nf
      have hd : fderiv ℝ (fun y => χ y • w y) x e =
          χ x • fderiv ℝ w x e + fderiv ℝ χ x e • w x := by
        rw [fderiv_fun_smul (hχ.differentiable (by simp) x)
          ((hw.smooth x (hχW hx.1) hxs).differentiableAt (by simp))]
        simp
      have hn : ‖fderiv ℝ (fun y => χ y • w y) x e‖ ^ 2 ≤
          2 * M ^ 2 * ‖fderiv ℝ w x e‖ ^ 2 + 2 * M ^ 2 * ‖w x‖ ^ 2 := by
        rw [hd]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans ?_)
        simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ‖fderiv ℝ w x e‖, sq_nonneg ‖w x‖,
          mul_le_mul_of_nonneg_right q1 (sq_nonneg ‖fderiv ℝ w x e‖),
          mul_le_mul_of_nonneg_right q2 (sq_nonneg ‖w x‖)]
      have hP : 0 ≤ t x ^ (-2 * lam - 1) * ‖w x‖ ^ 2 :=
        mul_nonneg (Real.rpow_pos_of_pos hxs _).le (sq_nonneg _)
      have hD : 0 ≤ t x ^ (-2 * lam + 1) * ‖fderiv ℝ w x e‖ ^ 2 :=
        mul_nonneg (Real.rpow_pos_of_pos hxs _).le (sq_nonneg _)
      have a1 := mul_le_mul_of_nonneg_left q1 hP
      have a2 : t x ^ (-2 * lam + 1) * ‖w x‖ ^ 2 ≤
          M ^ 2 * (t x ^ (-2 * lam - 1) * ‖w x‖ ^ 2) := by
        rw [e1]
        calc t x ^ (-2 * lam - 1) * t x ^ 2 * ‖w x‖ ^ 2
            = t x ^ 2 * (t x ^ (-2 * lam - 1) * ‖w x‖ ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right q3 hP
      have a3 := mul_le_mul_of_nonneg_left hn (Real.rpow_pos_of_pos hxs (-2 * lam + 1)).le
      have a4 := mul_le_mul_of_nonneg_left a2 (mul_nonneg zero_le_two (sq_nonneg M))
      simp only [weightedDensity, NahmPole.tangentialDeriv, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
      nlinarith [mul_nonneg (sq_nonneg (M ^ 2)) hD, mul_nonneg (sq_nonneg (M ^ 2)) hP,
        mul_nonneg (sq_nonneg M) hD, mul_nonneg (sq_nonneg M) hP]
    · have hxK : x ∉ tsupport fun y => χ y • w y := fun h =>
        hx.2 ⟨tsupport_smul_subset_left χ w h, hx.1⟩
      simp [weightedDensity, NahmPole.tangentialDeriv, image_eq_zero_of_notMem_tsupport hxK,
        fderiv_of_notMem_tsupport ℝ hxK]
  | append_singleton l j ih =>
    have hχ' : ContDiff ℝ ∞ fun x => fderiv ℝ χ x (v j) :=
      (hχ.fderiv_right le_rfl).clm_apply contDiff_const
    have h1 := ih hw hχ' (hχc.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hχW)
    have h2 := ih (hw.tangentialDeriv [j]) hχ hχc hχW
    set f₁ : E → F := fun x => fderiv ℝ χ x (v j) • w x
    set f₂ : E → F := fun x => χ x • tangentialDeriv v [j] w x
    have hf₁ : ∀ x ∈ S, ContDiffAt ℝ ∞ f₁ x := fun x hx =>
      contDiffAt_smul hw.smooth hχ' ((tsupport_fderiv_apply_subset ℝ _).trans hχW) hx
    have hf₂ : ∀ x ∈ S, ContDiffAt ℝ ∞ f₂ x := fun x hx =>
      contDiffAt_smul (hw.tangentialDeriv [j]).smooth hχ hχW hx
    have heq : EqOn (fun x => fderiv ℝ (fun y => χ y • w y) x (v j))
        (fun x => f₁ x + f₂ x) S := fun x hx => by
      by_cases hxs : x ∈ tsupport χ
      · simp only [f₁, f₂, NahmPole.tangentialDeriv]
        rw [fderiv_fun_smul (hχ.differentiable (by simp) x)
          ((hw.smooth x (hχW hxs) hx).differentiableAt (by simp))]
        simp [add_comm]
      · have hxK : x ∉ tsupport fun y => χ y • w y := fun h =>
          hxs (tsupport_smul_subset_left χ w h)
        simp [f₁, f₂, fderiv_of_notMem_tsupport ℝ hxK, fderiv_of_notMem_tsupport ℝ hxs,
          image_eq_zero_of_notMem_tsupport hxs]
    rw [tangentialDeriv_append]
    refine Integrable.mono' ((h1.add h2).const_mul 2) ?_ ?_
    · refine (continuousOn_of_forall_continuousAt fun x hx => continuousAt_weightedDensity
        (contDiffAt_tangentialDeriv ?_ l) hx).aestronglyMeasurable hS.measurableSet
      exact (((contDiffAt_smul hw.smooth hχ hχW hx)).fderiv_right le_rfl).clm_apply
        contDiffAt_const
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (weightedDensity_nonneg _ hx)]
    have hsum := (tangentialDeriv_congr hS heq l (v := v)).trans
      (tangentialDeriv_add hS hf₁ hf₂ l)
    have hfd : fderiv ℝ (tangentialDeriv v l fun y => fderiv ℝ (fun z => χ z • w z) y (v j)) x e =
        fderiv ℝ (tangentialDeriv v l f₁) x e + fderiv ℝ (tangentialDeriv v l f₂) x e := by
      rw [(hsum.eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq,
        fderiv_fun_add ((contDiffAt_tangentialDeriv (hf₁ x hx) l).differentiableAt (by simp))
          ((contDiffAt_tangentialDeriv (hf₂ x hx) l).differentiableAt (by simp))]
      rfl
    have hp : ∀ (p q : F) (r : ℝ), 0 ≤ r →
        r * ‖p + q‖ ^ 2 ≤ 2 * (r * ‖p‖ ^ 2 + r * ‖q‖ ^ 2) := fun p q r hr => by
      refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q)
        2).trans add_sq_le) hr).trans (le_of_eq ?_)
      ring
    simp only [weightedDensity, Pi.add_apply, hfd, hsum hx]
    linarith [hp (tangentialDeriv v l f₁ x) (tangentialDeriv v l f₂ x) _
        (Real.rpow_pos_of_pos (show 0 < t x from hx) (-2 * lam - 1)).le,
      hp (fderiv ℝ (tangentialDeriv v l f₁) x e) (fderiv ℝ (tangentialDeriv v l f₂) x e) _
        (Real.rpow_pos_of_pos (show 0 < t x from hx) (-2 * lam + 1)).le]

end IsTangentiallyIntegrable

end NahmPole
