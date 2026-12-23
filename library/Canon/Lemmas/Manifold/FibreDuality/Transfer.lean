/-
Integrals over a tube around a fibre of a map to the circle.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.FibreDuality.ArcHeight
import Canon.Lemmas.Manifold.FibreDuality.ArcIntegral
import Canon.Lemmas.Manifold.FibreDuality.OrientedFibre
import Canon.Lemmas.Manifold.FibreDuality.Tube
import Canon.Lemmas.Manifold.FibreDuality.TurnBump
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Integrals over a tube around a fibre

The right half of the circle times a regular fibre of a map `θ` to the circle is a tube around the
fibre.  Through it the integral of a product with the angular form of `θ`, cut off near the fibre,
is an integral over the product of the circle and the fibre.

## Main results

* `Manifold.pullback_angularForm_apply`: pull-backs of angular forms.
* `Manifold.exists_fibreTransfer`
-/

open CircleLattice Module Set Function MeasureTheory
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

section Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The pull-back of an angular form is the angular form of the composite map. -/
theorem pullback_angularForm_apply {f : N → M} {θ : M → ℂ} {x : N}
    (hθ : MDifferentiableAt I 𝓘(ℝ, ℂ) θ (f x)) (hf : MDifferentiableAt J I f x) :
    pullback J I f (angularForm I θ) x = angularForm J (θ ∘ f) x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h := congrArg (fun L : E' →L[ℝ] ℂ => L (v 0)) (mfderiv_comp x hθ hf)
  rw [pullback_apply]
  change (2 * π)⁻¹ * (starRingEnd ℂ (θ (f x)) * (show E →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) θ (f x))
    (mfderiv J I f x (v 0))).im = (2 * π)⁻¹ * (starRingEnd ℂ (θ (f x)) *
      (show E' →L[ℝ] ℂ from mfderiv J 𝓘(ℝ, ℂ) (θ ∘ f) x) (v 0)).im
  exact congrArg (fun c : ℂ => (2 * π)⁻¹ * (starRingEnd ℂ (θ (f x)) * c).im) h.symm

end Angular

/-- The right half of the circle is connected. -/
theorem isPreconnected_circle_re_pos : IsPreconnected {z : Circle | 0 < (z : ℂ).re} := by
  have h : {z : Circle | 0 < (z : ℂ).re} = Circle.exp '' Ioo (-(π / 2)) (π / 2) := by
    ext z
    constructor
    · intro hz
      refine ⟨Complex.arg z, ?_, Circle.exp_arg z⟩
      have := (Complex.abs_arg_lt_pi_div_two_iff (z := (z : ℂ))).2 (Or.inl hz)
      exact abs_lt.1 this
    · rintro ⟨t, ht, rfl⟩
      change 0 < (Circle.exp t : ℂ).re
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo ht
  rw [h]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

/-- The values of `turn` off a neighbourhood of the integers keep a distance from `1`. -/
theorem exists_le_norm_turn_sub_one {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ s, κ ≤ |s| → |s| ≤ 1 / 2 → r ≤ ‖turn s - 1‖ := by
  have hK : IsCompact {s : ℝ | κ ≤ |s| ∧ |s| ≤ 1 / 2} := by
    refine (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)
    · exact fun s hs => abs_le.1 hs.2
  obtain ⟨r, hr, h⟩ := hK.exists_forall_le' (f := fun s => ‖turn s - 1‖) (a := 0)
    (contDiff_turn.continuous.sub continuous_const).norm.continuousOn fun s hs => by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h1 => ?_)
      obtain ⟨n, hn⟩ := turn_eq_turn_iff.1 (h1.trans (show turn 0 = 1 by simp [turn]).symm)
      rw [sub_zero] at hn
      obtain ⟨hs, hs'⟩ := hs
      rw [hn, ← Int.cast_abs] at hs hs'
      have h2 : |n| = 0 := le_antisymm (Int.lt_add_one_iff.1 (by
        exact_mod_cast hs'.trans_lt (by norm_num : (1 / 2 : ℝ) < 0 + 1))) (abs_nonneg n)
      rw [h2, Int.cast_zero] at hs
      exact hs.not_gt hκ
  exact ⟨r, hr, fun s h1 h2 => h s ⟨h1, h2⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] {k : ℕ}
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin k)) F]
  [IsManifold (𝓡 k) ∞ F] [T2Space F] [CompactSpace F] {ι : F → M} {θ : M → ℂ}

/-- **A regular fibre and the angular form.**  Around the oriented fibre `ι` over the regular value
`1` of a map `θ` to the circle, the product of the angular form and a form `w`, multiplied with a
function of `θ`, is carried to the product of a one-form on the circle and the pull-back of `w` by a
map which is homotopic to the projection to the fibre. -/
theorem exists_fibreTransfer {o : Orientation I M} {oF : Orientation (𝓡 k) F}
    (hE : finrank ℝ E = k + 1) (hι : ContMDiff (𝓡 k) I ∞ ι) (hi : Injective ι)
    (hd : ∀ p, Injective (mfderiv (𝓡 k) I ι p)) (hrange : range ι = {x | θ x = 1})
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1) (hr : ∀ p, angularForm I θ (ι p) ≠ 0)
    (ho : ∀ (p : F) (u : TangentSpace I (ι p)) (v : Fin k → TangentSpace (𝓡 k) p),
      0 < angularForm I θ (ι p) (fun _ => u) →
        frameSign (o.toFun (ι p)) (fun i => (Fin.cons u fun l => mfderiv (𝓡 k) I ι p (v l) :
          Fin (k + 1) → TangentSpace I (ι p)) (Fin.cast hE i)) =
            frameSign (oF.toFun p) fun i => v (Fin.cast finrank_euclideanSpace_fin i)) :
    ∃ (h : (Circle × F) × ℝ → M) (g : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] ℝ)
      (B : ℂ → ℝ), ContMDiff (((𝓡 1).prod (𝓡 k)).prod 𝓘(ℝ)) I ∞ h ∧ (∀ q, h (q, 0) = ι q.2) ∧
      IsSmoothForm (𝓡 1) g ∧ integral (𝓡 1) Surface.circleOrientation g = 1 ∧
      ContDiff ℝ ∞ B ∧ ∫ s in (0 : ℝ)..1, B (turn s) = 1 ∧
      ∀ w : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm I w →
        integral I o (fun x => B (θ x) •
            wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) w x) =
          integral ((𝓡 1).prod (𝓡 k)) (Surface.circleOrientation.prod oF)
            (wedgeOne ((𝓡 1).prod (𝓡 k)) (ContinuousLinearMap.mul ℝ ℝ)
              (pullback ((𝓡 1).prod (𝓡 k)) (𝓡 1) Prod.fst g)
              (pullback ((𝓡 1).prod (𝓡 k)) I (fun q => h (q, 1)) w)) := by
  have hθι : ∀ p, θ (ι p) = 1 := fun p => hrange.subset ⟨p, rfl⟩
  obtain ⟨τ, hτ, hτ0, ε, hε, hinj, hloc⟩ := exists_fibreTube hE.symm hι hd hi hθ h1 hθι hr
  let κ : ℝ := min (ε / 2) (1 / 2)
  have hκ : 0 < κ := lt_min (half_pos hε) (by norm_num)
  have hκε : κ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hκ' : κ ≤ 1 / 2 := min_le_right _ _
  have hs : ∀ z, |arcHeight κ z| ≤ κ := fun z => by
    rw [arcHeight, abs_mul, abs_of_pos hκ]
    exact mul_le_of_le_one_right hκ.le ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe z))
  let h : (Circle × F) × ℝ → M := fun q => τ (q.1.2, q.2 * arcHeight κ q.1.1)
  have hh : ContMDiff (((𝓡 1).prod (𝓡 k)).prod 𝓘(ℝ)) I ∞ h :=
    hτ.comp ((contMDiff_snd.comp contMDiff_fst).prodMk
      (contMDiff_snd.mul (contMDiff_arcHeight.comp (contMDiff_fst.comp contMDiff_fst))))
  let f : Circle × F → M := fun q => τ (q.2, arcHeight κ q.1)
  have hf : ContMDiff ((𝓡 1).prod (𝓡 k)) I ∞ f :=
    hτ.comp (contMDiff_snd.prodMk (contMDiff_arcHeight.comp contMDiff_fst))
  have hfθ : ∀ q, θ (f q) = turn (arcHeight κ q.1) := fun q =>
    (hloc (q.2, arcHeight κ q.1) ((hs q.1).trans_lt hκε)).2
  let U : Set (Circle × F) := {q | 0 < (q.1 : ℂ).re}
  let K : Set (Circle × F) := {q | 1 / 2 ≤ (q.1 : ℂ).re}
  have hre : Continuous fun q : Circle × F => (q.1 : ℂ).re := by fun_prop
  have hU : IsOpen U := isOpen_lt continuous_const hre
  have hK : IsCompact K := (isClosed_le continuous_const hre).isCompact
  have hKU : K ⊆ U := fun q hq => (by norm_num : (0 : ℝ) < 1 / 2).trans_le hq
  have hfinj : InjOn f U := fun q hq q' hq' hqq => by
    have h1 := hinj (show |arcHeight κ q.1| < ε from (hs q.1).trans_lt hκε)
      (show |arcHeight κ q'.1| < ε from (hs q'.1).trans_lt hκε) hqq
    have him : (q.1 : ℂ).im = (q'.1 : ℂ).im := mul_left_cancel₀ hκ.ne' (Prod.ext_iff.1 h1).2
    have hn : ∀ z : Circle, (z : ℂ).re ^ 2 = 1 - (z : ℂ).im ^ 2 := fun z => by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      linarith
    have hre : (q.1 : ℂ).re = (q'.1 : ℂ).re :=
      (pow_left_inj₀ hq.le hq'.le two_ne_zero).1 (by rw [hn, hn, him])
    exact Prod.ext (Circle.ext (Complex.ext hre him)) (Prod.ext_iff.1 h1).1
  have hfloc : ∀ q ∈ U, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 k)) I ∞ f q := fun q hq => by
    have h1 := (isLocalDiffeomorphAt_arcHeight hκ.ne' hq).prodMap
      ((Diffeomorph.refl (𝓡 k) F ∞).isLocalDiffeomorph q.2)
    have h2 := IsLocalDiffeomorphAt.comp _ _ h1 (g := Prod.swap)
      ((Diffeomorph.prodComm 𝓘(ℝ) (𝓡 k) ℝ F ∞).isLocalDiffeomorph _)
    exact IsLocalDiffeomorphAt.comp I M h2 (g := τ)
      (hloc (q.2, arcHeight κ q.1) ((hs q.1).trans_lt hκε)).1
  -- the angular form on the tube
  have hfang : ∀ (q : Circle × F) (v : Fin 1 → TangentSpace ((𝓡 1).prod (𝓡 k)) q),
      pullback ((𝓡 1).prod (𝓡 k)) I f (angularForm I θ) q v =
        κ * (q.1 : ℂ).re * circleAngleForm q.1 ![(v 0).1] := fun q v => by
    rw [pullback_angularForm_apply (hθ.mdifferentiable (by simp) _)
        (hf.mdifferentiable (by simp) q),
      show θ ∘ f = fun q => turn (arcHeight κ q.1) from funext hfθ]
    have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ) (arcHeight κ) q.1 :=
      contMDiff_arcHeight.mdifferentiable (by simp) _
    refine (angularForm_exp_apply ((𝓡 1).prod (𝓡 k))
      (h1.comp q mdifferentiableAt_fst) v).trans ?_
    refine Eq.trans ?_ (mvfderiv_arcHeight (κ := κ) q.1 (v 0).1)
    have h2 := mfderiv_comp q h1 (mdifferentiableAt_fst (I := 𝓡 1) (I' := 𝓡 k))
    rw [mfderiv_fst] at h2
    exact congrArg
      (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ => L (v 0)) h2
  have hfι : ∀ y, f (1, y) = ι y := fun y => by
    rw [← hτ0 y]
    simp [f, arcHeight]
  have hpres : ∀ q ∈ U, (Surface.circleOrientation.prod oF).PreservesAt o f q := fun q hq => by
    have h1U : ((1 : Circle), q.2) ∈ U := show (0 : ℝ) < ((1 : Circle) : ℂ).re by simp
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (U := (fun z => (z, q.2)) '' {z : Circle | 0 < (z : ℂ).re})
      (isPreconnected_circle_re_pos.image _ (Continuous.prodMk_left q.2).continuousOn)
      (by rintro _ ⟨z, hz, rfl⟩; exact hfloc _ hz) ⟨1, h1U, rfl⟩
      (preservesAt_of_frameSign_fibre hE finrank_euclideanSpace_fin (ho q.2) (hfloc _ h1U) hfι ?_)
      ⟨q.1, hq, rfl⟩
    have h2 := hfang (1, q.2) fun _ => (Surface.circleTangent 1, 0)
    refine hκ.trans_eq (Eq.trans ?_ h2.symm)
    rw [circleAngleForm_circleTangent 1 _ rfl]
    simp
  -- a function on the circle with support in the tube
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_le_norm_turn_sub_one (half_pos hκ)
  have hVK : {q : Circle × F | 1 / 2 < (q.1 : ℂ).re} ⊆ K := fun q hq => le_of_lt (α := ℝ) hq
  have hV : IsOpen (f '' {q | 1 / 2 < (q.1 : ℂ).re}) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨q, hq, rfl⟩
    rw [← IsLocalDiffeomorphAt.map_nhds_eq' (hfloc q (hKU (hVK hq)))]
    exact Filter.image_mem_map ((isOpen_lt continuous_const hre).mem_nhds hq)
  obtain ⟨r₂, hr₂, hr₂'⟩ := hV.isClosed_compl.isCompact.exists_forall_le'
    (f := fun x => ‖θ x - 1‖) (a := 0) (hθ.continuous.sub continuous_const).norm.continuousOn
      fun x hx => norm_pos_iff.2 (sub_ne_zero.2 fun hx1 => hx (by
        obtain ⟨p, rfl⟩ := hrange.superset hx1
        exact ⟨(1, p), by norm_num, hfι p⟩))
  obtain ⟨B, hB, hB0, hB1⟩ := exists_turnBump (lt_min hr₁ hr₂)
  have hBs : ∀ s, κ / 2 ≤ |s| → |s| ≤ 1 / 2 → B (turn s) = 0 := fun s h1 h2 =>
    hB0 _ ((min_le_left _ _).trans (hr₁' s h1 h2))
  have hBK : ∀ x ∉ f '' K, B (θ x) = 0 := fun x hx => hB0 _ ((min_le_right _ _).trans
    (hr₂' x fun hx' => hx (image_mono hVK hx')))
  let G : Circle → ℝ := fun z => B (turn (arcHeight κ z)) * (κ * max (z : ℂ).re 0)
  have hG0 : ∀ z : Circle, (z : ℂ).re < 1 / 2 → G z = 0 := fun z hz => by
    rcases le_or_gt (z : ℂ).re 0 with hz0 | hz0
    · simp only [G, max_eq_right hz0, mul_zero]
    · refine mul_eq_zero_of_left (hBs _ ?_ ((hs z).trans hκ')) _
      have hn := Circle.normSq_coe z
      rw [Complex.normSq_apply] at hn
      have him : 1 / 2 ≤ |(z : ℂ).im| := by
        rw [← abs_of_pos (one_half_pos (α := ℝ)), ← sq_le_sq]
        nlinarith
      rw [arcHeight, abs_mul, abs_of_pos hκ, div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left him hκ.le
  have hG : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ G := fun z => by
    have hzc : Continuous fun z : Circle => (z : ℂ).re := by fun_prop
    rcases lt_or_ge (z : ℂ).re (1 / 2) with hz | hz
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hzc continuous_const).mem_nhds hz] with y hy
      exact hG0 y hy
    · have hz0 : 0 < (z : ℂ).re := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hz
      have h2 : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun z : Circle =>
          B (turn (arcHeight κ z)) * (κ * (z : ℂ).re) :=
        ((hB.comp contDiff_turn).comp_contMDiff contMDiff_arcHeight).mul
          ((contDiff_const.mul Complex.reCLM.contDiff).comp_contMDiff contMDiff_circle_coe)
      refine (h2 z).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hzc).mem_nhds hz0] with y hy
      simp only [G, max_eq_left (le_of_lt (α := ℝ) hy)]
  let g : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] ℝ := fun z => G z • circleAngleForm z
  have hg : ∀ (q : Circle × F) (v : TangentSpace ((𝓡 1).prod (𝓡 k)) q),
      pullback ((𝓡 1).prod (𝓡 k)) (𝓡 1) Prod.fst g q ![v] =
        G q.1 * circleAngleForm q.1 ![v.1] := fun q v => by
    have h2 : mfderiv ((𝓡 1).prod (𝓡 k)) (𝓡 1) (Prod.fst : Circle × F → Circle) q v = v.1 := by
      rw [mfderiv_fst]
      rfl
    exact congrArg (fun u : EuclideanSpace ℝ (Fin 1) => g q.1 ![u]) h2
  refine ⟨h, g, B, hh, fun q => by simp [h, hτ0], ?_, ?_, hB, hB1, fun w hw => ?_⟩
  · exact IsSmoothForm.fun_smul hG isSmoothForm_circleAngleForm
  · have h1 : 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := finrank_euclideanSpace_fin.symm
    rw [integral, dif_pos h1]
    refine (chartSum_circle G hG.continuous h1 (finBasis ℝ (EuclideanSpace ℝ (Fin 1)))
      (chartPartition (𝓡 1) Circle).1.toPartitionOfUnity id
        (chartPartition_isSubordinate (𝓡 1))).trans ?_
    rw [← integral_comp_turn_mul_sin hB.continuous (fun s h1 h2 => hBs s
      ((half_le_self hκ.le).trans h1) h2) hκ.le hκ' hB1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [G, arcHeight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · refine (integral_eq_integral_of_injOn (Surface.circleOrientation.prod oF) o hU hK hKU
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hf.contMDiffOn hfinj hpres
      (IsSmoothForm.fun_smul (hB.comp_contMDiff hθ)
        ((smooth_closed_angularForm hθ h1).1.wedgeOne _ hw)) (fun q hq => ?_) (fun q hq => ?_)
      fun x hx => ?_).symm
    · refine Eq.trans ?_ (congrArg (B (θ (f q)) • ·) (congrFun (pullback_wedgeOne f
        (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) w) q)).symm
      have hf1 : (fun q => h (q, 1)) = f := funext fun q => by simp [h, f]
      have hq0 : 0 < (q.1 : ℂ).re := hq
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [hf1, wedgeOne_apply, ContinuousAlternatingMap.smul_apply, wedgeOne_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg, hfang, hfθ]
      simp only [G, max_eq_left hq0.le, ContinuousLinearMap.mul_apply', zsmul_eq_mul, smul_eq_mul,
        Matrix.cons_val_fin_one]
      ring
    · refine ContinuousAlternatingMap.ext fun v => ?_
      rw [wedgeOne_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hg, hG0 _ (lt_of_not_ge hq)]
      simp
    · exact (congrArg (· • _) (hBK x hx)).trans (zero_smul ℝ _)

end Manifold
