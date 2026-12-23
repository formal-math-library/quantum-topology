/-
The periods of gauge transformations on the harmonic forms.
-/
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.MonopoleFloer.Configuration
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The lattice of periods

On a closed three-manifold with a frame, the angular form of a gauge transformation is a harmonic
form plus an exact form. The harmonic forms which occur are a lattice in all harmonic forms, and a
basis dual to one of the lattice has integral periods.

## Main results

* `MonopoleFloer.exists_basis_mem_iff`: a locally finite cocompact subgroup of `Fin n → ℝ` is the
  set of vectors with integral coordinates in some basis.
* `MonopoleFloer.exists_periods`: a basis of the harmonic forms whose products with the angular
  forms of the gauge transformations are all the vectors of integers.
-/

open Manifold Manifold.FrameHodge MeasureTheory Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace MonopoleFloer

/-- **A locally finite cocompact subgroup** of a coordinate space consists of the vectors with
integral coordinates in a basis. -/
theorem exists_basis_mem_iff {n : ℕ} {L : AddSubgroup (Fin n → ℝ)}
    (hL : ((L : Set (Fin n → ℝ)) ∩ Metric.closedBall 0 1).Finite) {R : ℝ}
    (hR : ∀ w, ∃ l ∈ L, ‖w - l‖ ≤ R) :
    ∃ B : Basis (Fin n) ℝ (Fin n → ℝ), ∀ w, w ∈ L ↔ ∀ i, ∃ m : ℤ, B.repr w i = m := by
  let Λ := AddSubgroup.toIntSubmodule L
  have : DiscreteTopology Λ := by
    have h1 : (((L : Set (Fin n → ℝ)) ∩ Metric.closedBall 0 1) \ {0})ᶜ ∈ 𝓝 0 :=
      (hL.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem h1 (Metric.closedBall_mem_nhds 0 one_pos))
    refine discreteTopology_of_isOpen_singleton_zero (Metric.isOpen_singleton_iff.2 ⟨ε, hε,
      fun y hy => by_contra fun hy0 => ?_⟩)
    have h2 := hball (show (y : Fin n → ℝ) ∈ Metric.ball 0 ε from hy)
    exact h2.1 ⟨⟨y.2, h2.2⟩, fun h => hy0 (Subtype.ext h)⟩
  have hspan : Submodule.span ℝ (Λ : Set (Fin n → ℝ)) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hfL⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hf (LinearMap.ext fun w => by_contra fun hw => ?_)
    let F := f.toContinuousLinearMap
    obtain ⟨l, hl, hlR⟩ := hR (((‖F‖ * R + 1) / f w) • w)
    have h1 := (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hlR (norm_nonneg F))
    have h2 : F (((‖F‖ * R + 1) / f w) • w - l) = ‖F‖ * R + 1 := by
      have h3 : f l = 0 := hfL (Submodule.subset_span hl)
      rw [map_sub, map_smul]
      simp only [F, LinearMap.coe_toContinuousLinearMap', h3, sub_zero, smul_eq_mul]
      exact div_mul_cancel₀ _ hw
    rw [h2] at h1
    linarith [le_abs_self (‖F‖ * R + 1), Real.norm_eq_abs (‖F‖ * R + 1)]
  have : IsZLattice ℝ Λ := ⟨hspan⟩
  have := ZLattice.module_free ℝ Λ
  have := ZLattice.module_finite ℝ Λ
  let b : Basis (Fin n) ℤ Λ := finBasisOfFinrankEq ℤ Λ ((ZLattice.rank ℝ Λ).trans (by simp))
  refine ⟨b.ofZLatticeBasis ℝ Λ, fun w => ?_⟩
  have h1 : w ∈ L ↔ w ∈ Submodule.span ℤ (range (b.ofZLatticeBasis ℝ Λ)) := by
    rw [b.ofZLatticeBasis_span ℝ]
    rfl
  rw [h1, Basis.mem_span_iff_repr_mem]
  simp [eq_comm]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {n : ℕ} {h : Fin n → Y → Fin 3 → ℝ}

/-- **The angular form of a gauge transformation** is an angular form among the harmonic forms plus
an exact form. -/
theorem exists_angularCoeffs_add (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) :
    ∃ w ∈ angularCoeffs (𝓡 3) e h, ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ y k,
      angularForm (𝓡 3) g y (fun _ => e k y) = ∑ j, w j * h j y k + frameDeriv e k f y := by
  obtain ⟨b, f, hb, hf, hbf⟩ := exists_harmonic_add_frameDeriv he
    (b := fun y k => angularForm (𝓡 3) g y fun _ => e k y)
    (contMDiff_pi_space.2 fun k => contMDiff_angularForm_frame he hg.1 k)
    (frameCurl_angularForm he hg.1 hg.2)
  have hbh (y : Y) (k : Fin 3) :
      b y k = ∑ j, (∫ x, ∑ i, b x i * h j x i ∂frameVolume e) * h j y k := by
    have h1 := congrFun (congrFun (hexp b hb) y) k
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
  refine ⟨fun j => ∫ x, ∑ i, b x i * h j x i ∂frameVolume e, ?_, f, hf, fun y k => ?_⟩
  · have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => CircleLattice.turn (-f y) :=
      CircleLattice.contDiff_turn.comp_contMDiff hf.neg
    refine ⟨fun y => g y * CircleLattice.turn (-f y),
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hg.1.prodMk_space hT),
      fun y => by simp [CircleLattice.norm_turn, hg.2], fun y k => ?_⟩
    have h1 : angularForm (𝓡 3) (fun y => CircleLattice.turn (-f y)) y (fun _ => e k y) =
        -frameDeriv e k f y := by
      refine (angularForm_exp_apply (𝓡 3) (hf.neg.mdifferentiableAt (by simp)) _).trans ?_
      show mvfderiv (𝓡 3) (fun y => -f y) y (e k y) = _
      rw [mvfderiv_fun_neg, neg_apply]
      rfl
    rw [angularForm_mul (𝓡 3) (hg.1.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
      (hg.2 y) (CircleLattice.norm_turn _), ContinuousAlternatingMap.add_apply, h1, hbf, ← hbh,
      add_neg_cancel_right]
  · rw [← hbh, hbf]

/-- The product of a harmonic form with a closed form, in an orthonormal basis of harmonic forms. -/
theorem integral_sum_mul_add_frameDeriv
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    (w v : Fin n → ℝ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ∫ y, ∑ k, (∑ j, w j * h j y k + frameDeriv e k f y) * ∑ l, v l * h l y k ∂frameVolume e =
      ∑ j, v j * w j := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hi (j l : Fin n) : Integrable (fun y => ∑ k, h j y k * h l y k) (frameVolume e) :=
    (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp (contMDiff_and_signature_eq_zero (hh j)).1.continuous).mul
        ((continuous_apply k).comp
          (contMDiff_and_signature_eq_zero (hh l)).1.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb : (fun y k => ∑ l, v l * h l y k) ∈ harmonicForms he := by
    have h1 : (fun y k => ∑ l, v l * h l y k) = ∑ l, v l • h l := by
      funext y k
      simp [Finset.sum_apply]
    rw [h1]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hh l)
  obtain ⟨hb1, -, hb2⟩ := (mem_harmonicForms he).1 hb
  obtain ⟨i0, h0⟩ := integral_sum_frameDeriv_mul_eq_zero he hf (κ := fun k y => ∑ l, v l * h l y k)
    (fun k => contMDiff_pi_space.1 hb1 k) fun x => neg_eq_zero.1 (hb2 x)
  have h2 : (fun y => ∑ k, (∑ j, w j * h j y k + frameDeriv e k f y) * ∑ l, v l * h l y k) =
      fun y => ∑ j, ∑ l, w j * v l * ∑ k, h j y k * h l y k +
        ∑ k, frameDeriv e k f y * ∑ l, v l * h l y k := by
    funext y
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, integral_add (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    (hi j l).const_mul _) i0, h0, add_zero, integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (hi j l).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => (hi j l).const_mul _]
  simp [integral_const_mul, horth, mul_comm]

/-- **The lattice of periods.** Some basis of the harmonic forms has integral periods on the gauge
transformations, and all integral periods occur. -/
theorem exists_periods (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ (n : ℕ) (h : Fin n → Y → Fin 3 → ℝ), (∀ i, h i ∈ harmonicForms he) ∧
      LinearIndependent ℝ h ∧ Submodule.span ℝ (range h) = harmonicForms he ∧
      (∀ g ∈ gaugeGroup Y, ∃ m : Fin n → ℤ, ∀ i,
        ∫ y, ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h i y k ∂frameVolume e = m i) ∧
      ∀ m : Fin n → ℤ, ∃ g ∈ gaugeGroup Y, ∀ i,
        ∫ y, ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h i y k ∂frameVolume e = m i := by
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨R, hR⟩ := exists_bound_sub_angular he hh horth hexp
  -- the lattice
  let L : AddSubgroup (Fin n → ℝ) := AddSubgroup.ofSub (angularCoeffs (𝓡 3) e h)
    (let ⟨l, hl, _⟩ := hR 0; ⟨l, hl⟩)
    fun v hv w hw => sub_eq_add_neg v w ▸ sub_mem_angularCoeffs hv hw
  obtain ⟨B, hB⟩ := exists_basis_mem_iff (L := L)
    (finite_angular_inter_closedBall he hh horth hexp 1) hR
  let V := B.dualBasis.map (dotProductEquiv ℝ (Fin n)).symm
  have hV (i : Fin n) (w : Fin n → ℝ) : ∑ l, V i l * w l = B.repr w i := by
    have h1 : dotProductEquiv ℝ (Fin n) (V i) = B.dualBasis i := by simp [V]
    have h2 := congrArg (fun f : Dual ℝ (Fin n → ℝ) => f w) h1
    simpa [dotProduct] using h2
  -- the forms
  let T : (Fin n → ℝ) →ₗ[ℝ] Y → Fin 3 → ℝ := (2 * Real.pi)⁻¹ • Fintype.linearCombination ℝ h
  have hT (v : Fin n → ℝ) (y : Y) (k : Fin 3) :
      T v y k = (2 * Real.pi)⁻¹ * ∑ l, v l * h l y k := by
    simp [T, Fintype.linearCombination_apply, Finset.sum_apply]
  have hperiod {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {w : Fin n → ℝ} {f : Y → ℝ}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hw : ∀ y k,
        angularForm (𝓡 3) g y (fun _ => e k y) = ∑ j, w j * h j y k + frameDeriv e k f y) (i) :
      ∫ y, ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * T (V i) y k ∂frameVolume e = B.repr w i := by
    rw [← hV, ← integral_sum_mul_add_frameDeriv he hh horth w (V i) hf]
    refine integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun k _ => ?_)
    have h1 : (g y)⁻¹ = starRingEnd ℂ (g y) := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hg.2]
      simp
    rw [← hw, hT, angularForm_apply_frame, h1]
    ring
  have hTk : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => funext fun l => ?_
    have h0 (y : Y) (k : Fin 3) : ∑ l, v l * h l y k = 0 := by
      have h1 := hT v y k
      rw [hv] at h1
      simpa [Real.pi_ne_zero] using h1.symm
    have h1 := integral_sum_mul_add_frameDeriv he hh horth v v (f := fun _ => 0) contMDiff_const
    simp only [h0, mul_zero, Finset.sum_const_zero, integral_zero] at h1
    exact (Finset.sum_mul_self_eq_zero_iff _ v).1 h1.symm l (Finset.mem_univ l)
  have hTr : LinearMap.range T = harmonicForms he := by
    refine le_antisymm ?_ fun b hb => ?_
    · rintro _ ⟨v, rfl⟩
      refine Submodule.smul_mem _ _ ?_
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hh l)
    · refine ⟨(2 * Real.pi) • fun l => ∫ x, ∑ i, b x i * h l x i ∂frameVolume e, ?_⟩
      rw [map_smul, LinearMap.smul_apply, smul_inv_smul₀ Real.two_pi_pos.ne']
      exact (hexp b hb).symm
  refine ⟨n, fun i => T (V i), fun i => hTr ▸ LinearMap.mem_range_self T _,
    V.linearIndependent.map' T hTk, ?_, fun g hg => ?_, fun m => ?_⟩
  · rw [← hTr, ← Submodule.map_top, ← V.span_eq, Submodule.map_span, ← range_comp]
    rfl
  · obtain ⟨w, hw, f, hf, hwf⟩ := exists_angularCoeffs_add he hexp hg
    choose m hm using (hB w).1 hw
    exact ⟨m, fun i => (hperiod hg hf hwf i).trans (hm i)⟩
  · have hm (i : Fin n) : B.repr (∑ j, (m j : ℝ) • B j) i = m i := by
      rw [B.repr_sum_self]
    obtain ⟨g, hg, hg1, hgw⟩ := (hB (∑ j, (m j : ℝ) • B j)).2 fun i => ⟨m i, hm i⟩
    refine ⟨g, ⟨hg, hg1⟩, fun i => (hperiod ⟨hg, hg1⟩ (w := ∑ j, (m j : ℝ) • B j) (f := fun _ => 0)
      contMDiff_const (fun y k => ?_) i).trans (hm i)⟩
    rw [hgw, frameDeriv_constant, add_zero]

end MonopoleFloer
