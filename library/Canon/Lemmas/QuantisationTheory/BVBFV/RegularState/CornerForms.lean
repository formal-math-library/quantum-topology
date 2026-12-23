/-
Forms that vanish with the powers of logarithms in front of them.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Polynomial.Basic
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Division
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Flat
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.TreeLogarithms
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.OneForm

/-!
# Logarithmic forms with logarithmic differential

On a space with some linear coordinates let a form be a sum of powers of the logarithms of the
coordinates times smooth forms, and let its exterior derivative be one as well.  A coefficient of a
power of a logarithm then restricts to zero on the face on which the coordinate vanishes, since the
differential of the logarithm has a pole.  So the coefficients can be chosen as sums of smooth
forms multiplied, for each logarithm that occurs, by the coordinate or by its differential.

## Main definitions

* `QuantisationTheory.BVBFV.IsCornerForm`: the smooth forms with such factors.

## Main results

* `QuantisationTheory.BVBFV.comp_face_eq_zero`: coefficients restrict to zero.
* `QuantisationTheory.BVBFV.exists_cornerExpansion`: coefficients with factors.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

section Face

open Polynomial in
/-- A derivative of a sum of powers of the logarithm that tends to zero, with respect to the
logarithm, has no coefficients. -/
theorem eq_zero_of_tendsto_sum_log_pow {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : Finset ℕ} {a : ℕ → W}
    (h : Tendsto (fun t => ∑ k ∈ s, (k * Real.log t ^ (k - 1)) • a k) (𝓝[>] 0) (𝓝 0)) {k : ℕ}
    (hk : k ∈ s) (hk0 : k ≠ 0) : a k = 0 := by
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).2 fun φ => ?_
  set P : ℝ[X] := ∑ k ∈ s, C (φ (a k)) * X ^ k
  have h1 : Tendsto (fun x => (P.derivative.comp (-X)).eval x) atTop (𝓝 0) := by
    have h2 := (φ.continuous.tendsto 0).comp
      (h.comp (Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot))
    rw [map_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp_apply, Real.log_exp, map_sum, map_smul, smul_eq_mul, P,
      eval_comp, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.derivative_X_pow]
    ring
  have h3 := (Polynomial.tendsto_nhds_iff _).1 h1
  have h4 : P.derivative.comp (-X) = 0 := Polynomial.leadingCoeff_eq_zero.1 h3.1
  have h5 : P.derivative = 0 := by
    have h6 := congrArg (fun Q : ℝ[X] => Q.comp (-X)) h4
    simpa [Polynomial.comp_assoc] using h6
  have h7 := congrArg (fun Q : ℝ[X] => Q.coeff (k - 1)) h5
  have h8 : P.coeff k = φ (a k) := by
    simp [P, Polynomial.coeff_X_pow, hk]
  simp only [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0), h8,
    Polynomial.coeff_zero] at h7
  exact (mul_eq_zero.1 h7).resolve_right (by positivity)

/-- Powers of the logarithm do not outweigh the factor `t`. -/
theorem tendsto_mul_log_pow_nhdsGT (k : ℕ) :
    Tendsto (fun t : ℝ => t * Real.log t ^ k) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_mul_one_add_abs_log_pow k)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
  gcongr
  linarith

open ContinuousAlternatingMap in
/-- The exterior derivative of a form multiplied by a power of the logarithm of a coordinate. -/
theorem extDeriv_log_pow_smul {f : E →L[ℝ] ℝ} {x : E} (hx : 0 < f x) (k : ℕ)
    {g : E → E [⋀^Fin r]→L[ℝ] ℝ} (hg : DifferentiableAt ℝ g x) :
    extDeriv (fun x => Real.log (f x) ^ k • g x) x = Real.log (f x) ^ k • extDeriv g x +
      (k * Real.log (f x) ^ (k - 1) * (f x)⁻¹) • oneWedge f (g x) := by
  have h1 : HasFDerivAt (fun x => Real.log (f x) ^ k)
      ((k * Real.log (f x) ^ (k - 1) * (f x)⁻¹) • f) x := by
    have h2 := (f.hasFDerivAt (x := x)).log hx.ne'
    have h3 := h2.pow k
    refine h3.congr_fderiv ?_
    simp [smul_smul, mul_assoc]
  rw [extDeriv, (h1.fun_smul hg.hasFDerivAt).fderiv, alternatizeUncurryFin_add,
    alternatizeUncurryFin_smul, extDeriv]
  exact congrArg _ (oneWedge_smul_left _ f (g x))

open ContinuousAlternatingMap in
/-- **Coefficients of powers of the logarithm restrict to zero on the face** when the exterior
derivative has no pole. -/
theorem comp_face_eq_zero {f : E →L[ℝ] ℝ} {e : E} (he : f e = 1) {q : E} (hq : f q = 0)
    {s s' : Finset ℕ} {K : E → E [⋀^Fin r]→L[ℝ] ℝ} {g : ℕ → E → E [⋀^Fin r]→L[ℝ] ℝ}
    {g' : ℕ → E → E [⋀^Fin (r + 1)]→L[ℝ] ℝ} (hg : ∀ k ∈ s, ContDiffAt ℝ ∞ (g k) q)
    (hg' : ∀ k ∈ s', ContinuousAt (g' k) q)
    (hK : ∀ᶠ x in 𝓝 q, 0 < f x → K x = ∑ k ∈ s, Real.log (f x) ^ k • g k x)
    (hdK : ∀ᶠ x in 𝓝 q, 0 < f x → extDeriv K x = ∑ k ∈ s', Real.log (f x) ^ k • g' k x)
    {k : ℕ} (hk : k ∈ s) (hk0 : k ≠ 0) :
    (g k q).compContinuousLinearMap (faceProjection f e) = 0 := by
  set c : ℝ → E := fun t => q + t • e
  have hfc : ∀ t, f (c t) = t := fun t => by simp [c, hq, he]
  have hc : Tendsto c (𝓝[>] 0) (𝓝 q) := by
    have h1 : Continuous c := by fun_prop
    have h2 := h1.tendsto 0
    simp only [c, zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  set A : (E [⋀^Fin r]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin (r + 1)]→L[ℝ] ℝ :=
    (alternatizeUncurryFinCLM ℝ E ℝ).comp (ContinuousLinearMap.smulRightL ℝ E _ f)
  have hA : ∀ w, A w = oneWedge f w := fun w => rfl
  -- the exterior derivative has no pole
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ k ∈ s, (k * Real.log t ^ (k - 1)) • A (g k (c t)) =
      ∑ k ∈ s', (t * Real.log t ^ k) • g' k (c t) -
        ∑ k ∈ s, (t * Real.log t ^ k) • extDeriv (g k) (c t) := by
    have hd : ∀ᶠ x in 𝓝 q, ∀ k ∈ s, DifferentiableAt ℝ (g k) x :=
      (Finset.eventually_all s).2 fun k hk => 
        (((hg k hk).of_le (m := 1) (by simp)).eventually (by simp)).mono fun x hx =>
          hx.differentiableAt (by simp)
    filter_upwards [self_mem_nhdsWithin, hc.eventually hK.eventually_nhds, hc.eventually hdK,
      hc.eventually hd] with t (ht : 0 < t) hKt hdKt hdt
    have hpos : 0 < f (c t) := by rwa [hfc]
    have h2 : K =ᶠ[𝓝 (c t)] fun x => ∑ k ∈ s, Real.log (f x) ^ k • g k x := by
      filter_upwards [hKt, (isOpen_lt continuous_const f.continuous).mem_nhds hpos] with x hx hx'
      exact hx hx'
    have h3 := hdKt hpos
    have h4 : extDeriv (fun x => ∑ k ∈ s, Real.log (f x) ^ k • g k x) (c t) =
        ∑ k ∈ s, (Real.log t ^ k • extDeriv (g k) (c t) +
          (k * Real.log t ^ (k - 1) * t⁻¹) • A (g k (c t))) := by
      have h5 : ∀ k ∈ s, DifferentiableAt ℝ (fun x => Real.log (f x) ^ k • g k x) (c t) :=
        fun k hk => ((f.differentiableAt.log hpos.ne').pow k).smul (hdt k hk)
      rw [extDeriv, fderiv_fun_sum h5, ← alternatizeUncurryFinCLM_apply, _root_.map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h6 := extDeriv_log_pow_smul hpos k (hdt k hk)
      rw [hfc] at h6
      exact h6
    rw [h2.extDeriv_eq, h4, hfc] at h3
    have h5 := congrArg (t • ·) h3
    simp only [Finset.smul_sum, smul_add, smul_smul, Finset.sum_add_distrib] at h5
    rw [← h5, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    field_simp
  have h2 : Tendsto (fun t => ∑ k ∈ s, (k * Real.log t ^ (k - 1)) • A (g k (c t))) (𝓝[>] 0)
      (𝓝 0) := by
    refine Tendsto.congr' (h1.mono fun t ht => ht.symm) ?_
    have h3 : Tendsto (fun t => ∑ k ∈ s', (t * Real.log t ^ k) • g' k (c t)) (𝓝[>] 0) (𝓝 0) := by
      have h5 := tendsto_finsetSum s' fun k hk =>
        (tendsto_mul_log_pow_nhdsGT k).smul ((hg' k hk).tendsto.comp hc)
      simpa using h5
    have h4 : Tendsto (fun t => ∑ k ∈ s, (t * Real.log t ^ k) • extDeriv (g k) (c t)) (𝓝[>] 0)
        (𝓝 0) := by
      have h5 := tendsto_finsetSum s fun k hk => (tendsto_mul_log_pow_nhdsGT k).smul
        ((((alternatizeUncurryFinCLM ℝ E ℝ).continuous.tendsto _).comp
          (((hg k hk).fderiv_right (m := 0) (by simp)).continuousAt.tendsto)).comp hc)
      simpa [extDeriv] using h5
    simpa using h3.sub h4
  have h3 : ∀ k ∈ s, Tendsto (fun t => (k * Real.log t ^ (k - 1)) • (A (g k (c t)) - A (g k q)))
      (𝓝[>] 0) (𝓝 0) := fun k hk => by
    have h5 := HasFDerivAt.hasLineDerivAt ((hg k hk).differentiableAt (by simp)).hasFDerivAt e
    have h6 := ((tendsto_mul_log_pow_nhdsGT (k - 1)).const_mul (k : ℝ)).smul
      ((A.continuous.tendsto _).comp h5.tendsto_slope_zero_right)
    simp only [mul_zero, zero_smul] at h6
    refine h6.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_apply, map_smul, map_sub, smul_smul]
    congr 1
    field_simp
  have h4 : A (g k q) = 0 := by
    refine eq_zero_of_tendsto_sum_log_pow (s := s) (a := fun k => A (g k q)) ?_ hk hk0
    have h5 := h2.sub (tendsto_finsetSum s h3)
    simpa [smul_sub] using h5
  ext v
  have h5 := congrArg (· (Matrix.vecCons e fun a => v a - f (v a) • e)) h4
  simp only [hA, oneWedge_apply, Fin.sum_univ_succ] at h5
  simpa [he, Function.comp_def, faceProjection] using h5

end Face

section Corner

variable {κ : Type} (ℓ : κ → E →L[ℝ] ℝ) (e : κ → E)

/-- The restriction of a form to the face, pulled back by the projection. -/
def faceForm (i : κ) (w : E → E [⋀^Fin r]→L[ℝ] ℝ) (q : E) : E [⋀^Fin r]→L[ℝ] ℝ :=
  (w (faceProjection (ℓ i) (e i) q)).compContinuousLinearMap (faceProjection (ℓ i) (e i))

/-- The sums of smooth forms multiplied by each of the coordinates of a list or its differential. -/
inductive IsCornerForm : List κ → ∀ {r : ℕ}, (E → E [⋀^Fin r]→L[ℝ] ℝ) → Prop
  /-- A smooth form. -/
  | smooth {r : ℕ} {w : E → E [⋀^Fin r]→L[ℝ] ℝ} : ContDiff ℝ ∞ w → IsCornerForm [] w
  /-- A form multiplied by a coordinate. -/
  | scale {i : κ} {s : List κ} {r : ℕ} {w : E → E [⋀^Fin r]→L[ℝ] ℝ} :
      IsCornerForm s w → IsCornerForm (i :: s) fun q => ℓ i q • w q
  /-- A form multiplied by the differential of a coordinate. -/
  | wedge {i : κ} {s : List κ} {r : ℕ} {w : E → E [⋀^Fin r]→L[ℝ] ℝ} :
      IsCornerForm s w → IsCornerForm (i :: s) fun q => oneWedge (ℓ i) (w q)
  /-- A sum. -/
  | add {s : List κ} {r : ℕ} {w w' : E → E [⋀^Fin r]→L[ℝ] ℝ} :
      IsCornerForm s w → IsCornerForm s w' → IsCornerForm s (w + w')

variable {ℓ e}

/-- Such forms are smooth. -/
theorem IsCornerForm.contDiff {s : List κ} {w : E → E [⋀^Fin r]→L[ℝ] ℝ}
    (hw : IsCornerForm ℓ s w) : ContDiff ℝ ∞ w := by
  induction hw with
  | smooth h => exact h
  | @scale i _ _ _ _ h => exact (ℓ i).contDiff.smul h
  | wedge _ h => exact contDiff_oneWedge.comp (contDiff_const.prodMk h)
  | add _ _ h h' => exact h.add h'

variable [DecidableEq κ] (he : ∀ i j, ℓ i (e j) = if i = j then 1 else 0)

/-- A sum of products of powers, sorted by the powers of one factor. -/
theorem sum_prod_pow_eq [Fintype κ] {W : Type*} [AddCommGroup W] [Module ℝ W] {J : ℕ}
    (p : Fin J → κ → ℕ) (L : κ → ℝ) (G : Fin J → W) (i : κ) :
    ∑ j, (∏ a, L a ^ p j a) • G j = ∑ k ∈ Finset.univ.image fun j => p j i, L i ^ k •
      ∑ j with p j i = k, (∏ a ∈ Finset.univ.erase i, L a ^ p j a) • G j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => p j i) fun j _ =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_smul, ← (Finset.mem_filter.1 hj).2,
    Finset.mul_prod_erase _ (fun a => L a ^ p j a) (Finset.mem_univ i)]

include he

theorem apply_faceProjection (i j : κ) (q : E) :
    ℓ j (faceProjection (ℓ i) (e i) q) = if j = i then 0 else ℓ j q := by
  rcases eq_or_ne j i with rfl | h
  · simp [faceProjection, he]
  · simp [faceProjection, he, h]

omit [DecidableEq κ] he in
/-- **The difference of a smooth form and its restriction to a face** is a sum of multiples of the
coordinate and its differential. -/
theorem isCornerForm_sub_faceForm (i : κ) {w : E → E [⋀^Fin r]→L[ℝ] ℝ} (hw : ContDiff ℝ ∞ w) :
    IsCornerForm ℓ [i] (w - faceForm ℓ e i w) := by
  set P := faceProjection (ℓ i) (e i) with hP
  have hf : ContDiff ℝ ∞ P := P.contDiff
  obtain ⟨H, hH, hF, -⟩ := exists_eq_smul_of_zero_at_zero
    (F := fun x : E × ℝ => w (P x.1 + x.2 • e i) - w (P x.1))
    ((hw.comp (by fun_prop)).sub (hw.comp (by fun_prop))) (fun z => by simp)
  have h1 : ∀ q, w q - w (P q) = ℓ i q • H (q, ℓ i q) := fun q => by
    refine Eq.trans ?_ (hF (q, ℓ i q))
    simp [hP, faceProjection]
  have h2 : IsCornerForm ℓ [i] fun q => ℓ i q • H (q, ℓ i q) :=
    .scale (.smooth (hH.comp (contDiff_id.prodMk (ℓ i).contDiff)))
  cases r with
  | zero =>
    convert h2 using 1
    funext q
    rw [← h1]
    refine congrArg (w q - ·) (ContinuousAlternatingMap.ext fun v => ?_)
    exact congrArg (w (P q)) (Subsingleton.elim _ _)
  | succ r =>
    have h3 : ContDiff ℝ ∞ fun q => (w (P q)).curryLeft (e i) :=
      (ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap.contDiff.comp
        (hw.comp hf)).clm_apply contDiff_const
    convert h2.add (.wedge (.smooth h3)) using 1
    funext q
    have h4 := compContinuousLinearMap_id_add_smulRight (w (P q)) (-ℓ i) (e i)
    have h5 : ContinuousLinearMap.id ℝ E + (-ℓ i).smulRight (e i) = P := by
      ext v
      simp [hP, faceProjection, sub_eq_add_neg]
    rw [h5] at h4
    have h6 : oneWedge (-ℓ i) ((w (P q)).curryLeft (e i)) =
        -oneWedge (ℓ i) ((w (P q)).curryLeft (e i)) := by
      rw [← neg_one_smul ℝ (ℓ i), oneWedge_smul_left, neg_one_smul]
    rw [h6] at h4
    simp only [Pi.sub_apply, Pi.add_apply, faceForm, ← hP, h4, ← h1]
    abel

/-- The difference of a form with some factors and its restriction to another face has one factor
more. -/
theorem IsCornerForm.sub_faceForm {i : κ} {s : List κ} (hi : i ∉ s)
    {w : E → E [⋀^Fin r]→L[ℝ] ℝ} (hw : IsCornerForm ℓ s w) :
    IsCornerForm ℓ (s ++ [i]) (w - faceForm ℓ e i w) := by
  induction hw with
  | smooth h => exact isCornerForm_sub_faceForm i h
  | @scale a s r w hw ih =>
    rw [List.mem_cons, not_or] at hi
    change IsCornerForm ℓ (a :: (s ++ [i])) _
    convert IsCornerForm.scale (i := a) (ih hi.2) using 1
    funext q
    have h := apply_faceProjection he i a q
    rw [if_neg (Ne.symm hi.1)] at h
    ext v
    simp [faceForm, h, mul_sub]
  | @wedge a s r w hw ih =>
    rw [List.mem_cons, not_or] at hi
    change IsCornerForm ℓ (a :: (s ++ [i])) _
    convert IsCornerForm.wedge (i := a) (ih hi.2) using 1
    funext q
    have h : (ℓ a).comp (faceProjection (ℓ i) (e i)) = ℓ a := ContinuousLinearMap.ext fun v => by
      have h := apply_faceProjection he i a v
      rwa [if_neg (Ne.symm hi.1)] at h
    simp only [Pi.sub_apply, faceForm, oneWedge_compContinuousLinearMap, h]
    set P := faceProjection (ℓ i) (e i)
    set v := (w (P q)).compContinuousLinearMap P
    rw [sub_eq_add_neg, sub_eq_add_neg, oneWedge_add_right, ← neg_one_smul ℝ v,
      oneWedge_smul_right, neg_one_smul]
  | @add s r w w' _ _ ih ih' =>
    convert (ih hi).add (ih' hi) using 1
    funext q
    ext v
    simp [faceForm]
    ring

/-- **Logarithmic forms with logarithmic differential.** A form that is smooth up to the logarithms
of some coordinates together with its exterior derivative is a sum of powers of the logarithms times
smooth forms that contain, for each logarithm that occurs, the coordinate or its differential. -/
theorem exists_cornerExpansion [Fintype κ] {V : Set E} (hV : IsOpen V)
    (hVf : ∀ i, MapsTo (faceProjection (ℓ i) (e i)) V V) {K : E → E [⋀^Fin r]→L[ℝ] ℝ}
    (hK : IsLogSmoothOn (fun i q => Real.log (ℓ i q)) univ {q | q ∈ V ∧ ∀ i, 0 < ℓ i q} K)
    (hdK : IsLogSmoothOn (fun i q => Real.log (ℓ i q)) univ {q | q ∈ V ∧ ∀ i, 0 < ℓ i q}
      (extDeriv K)) {s : List κ} (hs : s.Nodup) :
    ∃ (J : ℕ) (p : Fin J → κ → ℕ) (w : Fin J → E → E [⋀^Fin r]→L[ℝ] ℝ),
      (∀ j, IsCornerForm ℓ (s.filter fun i => p j i ≠ 0) (w j)) ∧
        ∀ q ∈ V, (∀ i, 0 < ℓ i q) → K q = ∑ j, (∏ i, Real.log (ℓ i q) ^ p j i) • w j q := by
  induction s using List.reverseRecOn with
  | nil =>
    obtain ⟨J, p, G, hG, hKG⟩ := hK
    exact ⟨J, p, G, fun j => .smooth (contDiffOn_univ.1 (hG j)), fun q hq hq' => hKG q ⟨hq, hq'⟩⟩
  | append_singleton s i ih =>
    obtain ⟨hs, -, hi⟩ := List.nodup_append.1 hs
    obtain ⟨J, p, w, hw, hKw⟩ := ih hs
    refine ⟨J, p, fun j => if p j i = 0 then w j else w j - faceForm ℓ e i (w j), fun j => ?_,
      fun q hq hq' => ?_⟩
    · dsimp only
      rw [List.filter_append]
      split_ifs with h
      · simpa [h] using hw j
      · simpa [h] using (hw j).sub_faceForm he (i := i) fun h' =>
          hi i (List.mem_filter.1 h').1 i (List.mem_singleton_self i) rfl
    · set q₀ := faceProjection (ℓ i) (e i) q with hq₀
      have h0 : ∀ a, ℓ a q₀ = if a = i then 0 else ℓ a q := fun a => apply_faceProjection he i a q
      have h0' : ∀ a ∈ Finset.univ.erase i, ℓ a q₀ = ℓ a q := fun a ha => by
        rw [h0, if_neg (Finset.ne_of_mem_erase ha)]
      obtain ⟨J', p', G', hG', hKG'⟩ := hdK
      have hlog : ∀ m : κ → ℕ, ContDiffAt ℝ ∞
          (fun x => ∏ a ∈ Finset.univ.erase i, Real.log (ℓ a x) ^ m a) q₀ := fun m =>
        contDiffAt_prod fun a ha => ((ℓ a).contDiff.contDiffAt.log (by
          rw [h0' a ha]
          exact (hq' a).ne')).pow _
      have hnear : ∀ᶠ x in 𝓝 q₀, 0 < ℓ i x → x ∈ V ∧ ∀ a, 0 < ℓ a x := by
        have h1 : ∀ᶠ x in 𝓝 q₀, ∀ a ∈ Finset.univ.erase i, 0 < ℓ a x :=
          (Finset.eventually_all _).2 fun a ha =>
            (isOpen_lt continuous_const (ℓ a).continuous).mem_nhds (by
              rw [Set.mem_ofPred_eq, h0' a ha]
              exact hq' a)
        filter_upwards [h1, hV.mem_nhds (hVf i hq)] with x hx hx' hpos
        exact ⟨hx', fun a => if h : a = i then h ▸ hpos else hx a (by simp [h])⟩
      have hzero := fun {k : ℕ} (hk : k ∈ Finset.univ.image fun j => p j i) (hk0 : k ≠ 0) =>
        comp_face_eq_zero (f := ℓ i) (e := e i) (q := q₀) (K := K)
          (s := Finset.univ.image fun j => p j i) (s' := Finset.univ.image fun j => p' j i)
          (g := fun k x => ∑ j with p j i = k,
            (∏ a ∈ Finset.univ.erase i, Real.log (ℓ a x) ^ p j a) • w j x)
          (g' := fun k x => ∑ j with p' j i = k,
            (∏ a ∈ Finset.univ.erase i, Real.log (ℓ a x) ^ p' j a) • G' j x)
          (by simp [he]) (by simp [h0])
          (fun k _ => ContDiffAt.sum fun j _ => (hlog _).smul (hw j).contDiff.contDiffAt)
          (fun k _ => (ContDiffAt.sum fun j _ => (hlog _).smul
            (contDiffOn_univ.1 (hG' j)).contDiffAt).continuousAt)
          (hnear.mono fun x hx hpos => (hKw x (hx hpos).1 (hx hpos).2).trans
            (sum_prod_pow_eq p (fun a => Real.log (ℓ a x)) (fun j => w j x) i))
          (hnear.mono fun x hx hpos => (hKG' x (hx hpos)).trans
            (sum_prod_pow_eq p' (fun a => Real.log (ℓ a x)) (fun j => G' j x) i)) hk hk0
      have hsum : ∑ j, (∏ a, Real.log (ℓ a q) ^ p j a) •
          (if p j i = 0 then 0 else faceForm ℓ e i (w j) q) = 0 := by
        rw [sum_prod_pow_eq p (fun a => Real.log (ℓ a q)) _ i]
        refine Finset.sum_eq_zero fun k hk => smul_eq_zero_of_right _ ?_
        by_cases hk0 : k = 0
        · exact Finset.sum_eq_zero fun j hj => by
            rw [if_pos ((Finset.mem_filter.1 hj).2.trans hk0), smul_zero]
        · refine Eq.trans ?_ (hzero hk hk0)
          rw [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_neg fun h => hk0 ((Finset.mem_filter.1 hj).2.symm.trans h), map_smul]
          refine congrArg (· • _) (Finset.prod_congr rfl fun a ha => ?_)
          rw [h0' a ha]
      rw [hKw q hq hq', ← sub_zero (∑ j, _ • w j q), ← hsum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_sub]
      by_cases hj : p j i = 0 <;> simp [hj]

end Corner

end QuantisationTheory.BVBFV

end
