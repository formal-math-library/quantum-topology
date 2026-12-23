import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.FlatDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The Chern–Simons invariant of the flat connection

The invariant is computed in two windows of angles about each core and any parametrisations
elsewhere, where the remaining density vanishes: each core contributes half the pairing of the
weights along it with the winding of its frame plus that of the twist with the residue.

## Main results

* `Canon.SeifertDecomposition.FlatData.isChernSimonsInvariant_form`
-/

noncomputable section

open Set Filter Topology Function Metric MeasureTheory Module
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- A point of the circle other than `exp (i c)` has an angle in the window which starts at `c`. -/
theorem exists_mem_Ioo_circleExp_eq {z : Circle} {c : ℝ} (hz : z ≠ Circle.exp c) :
    ∃ s ∈ Ioo c (c + 2 * π), Circle.exp s = z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨toIcoMod Real.two_pi_pos c t, ⟨lt_of_le_of_ne (left_le_toIcoMod _ _ _) fun h => hz ?_,
    toIcoMod_lt_right _ _ _⟩, ?_⟩
  · rw [Circle.exp_eq_exp]
    refine ⟨toIcoDiv Real.two_pi_pos c t, ?_⟩
    have h' := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos c t
    rw [← h, zsmul_eq_mul] at h'
    linarith
  · rw [Circle.exp_eq_exp]
    refine ⟨-toIcoDiv Real.two_pi_pos c t, ?_⟩
    have h' := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos c t
    rw [zsmul_eq_mul] at h'
    push_cast
    linarith

/-- Integrals over a window of products of a function of the angle and one of the disc. -/
theorem setIntegral_angleWindow_mul (σ : ℝ → ℝ) (F : ℂ → ℝ) (c : ℝ) :
    ∫ t in angleWindow c, σ (t 0) * F (discPlane t) =
      (∫ s in Ioo c (c + 2 * π), σ s) * ∫ z, F z := by
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × ℂ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.finTwoArrow).trans Complex.measurableEquivRealProd.symm))
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod ((volume_preserving_finTwoArrow ℝ).trans
        Complex.volume_preserving_equiv_real_prod.symm))
  have ht : ∀ t, e t = (t 0, discPlane t) := fun t => by
    refine Prod.ext rfl ?_
    rw [discPlane_apply]
    rfl
  have hs : angleWindow c = e ⁻¹' (Ioo c (c + 2 * π) ×ˢ univ) := by
    ext t
    simp [angleWindow, ht]
  rw [hs, ← setIntegral_univ (f := F), ← setIntegral_prod_mul, ← Measure.volume_eq_prod,
    ← he.setIntegral_preimage_emb e.measurableEmbedding]
  simp only [ht]

/-- Where each arc of the two weights starts. -/
def arcStart (b : Bool) : ℝ := if b then -π else 0

/-- Two weights of sum one on the circle, the first vanishing about `-1` and the second about
`1`. -/
def arcWeight (b : Bool) (z : ℂ) : ℝ :=
  if b then Real.smoothTransition (z.re + 1 / 2) else 1 - Real.smoothTransition (z.re + 1 / 2)

theorem sum_arcWeight (z : ℂ) : ∑ b, arcWeight b z = 1 := by simp [arcWeight]

theorem continuous_arcWeight (b : Bool) : Continuous (arcWeight b) := by
  have h : Continuous fun z : ℂ => Real.smoothTransition (z.re + 1 / 2) :=
    Real.smoothTransition.continuous.comp (Complex.continuous_re.add continuous_const)
  cases b
  · exact continuous_const.sub h
  · exact h

theorem integral_arcWeight :
    ∑ b, ∫ s in Ioo (arcStart b) (arcStart b + 2 * π), arcWeight b (Complex.exp (s * Complex.I)) =
      2 * π := by
  set f : ℝ → ℝ := fun s => Real.smoothTransition ((Complex.exp (s * Complex.I)).re + 1 / 2)
  have hf : Continuous f := Real.smoothTransition.continuous.comp
    ((Complex.continuous_re.comp (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).add continuous_const)
  have hp : Periodic f (2 * π) := fun s => by
    simp only [f, Complex.exp_ofReal_mul_I_re, Real.cos_add_two_pi]
  have e : ∀ (g : ℝ → ℝ) c, ∫ s in Ioo c (c + 2 * π), g s = ∫ s in c..c + 2 * π, g s :=
    fun g c => by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  rw [Fintype.sum_bool]
  simp only [e, arcWeight, arcStart, Bool.false_eq_true, if_false, if_true]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const, hp.intervalIntegral_add_eq (-π) 0, smul_eq_mul]
  ring

namespace SeifertDecomposition.FlatData

variable {M : ClosedOrientedManifold 3} {D : SeifertDecomposition M} {n : ℕ} (d : D.FlatData n)

/-- A radial weight on the disc: one out to half the radius and zero from three quarters. -/
def tubeBump (z : ℂ) : ℝ :=
  Real.smoothTransition (((3 * d.radius / 4) ^ 2 - ‖z‖ ^ 2) /
    ((3 * d.radius / 4) ^ 2 - (d.radius / 2) ^ 2))

theorem continuous_tubeBump : Continuous d.tubeBump :=
  Real.smoothTransition.continuous.comp
    ((continuous_const.sub (continuous_norm.pow 2)).div_const _)

theorem tubeBump_eq_one {z : ℂ} (hz : ‖z‖ ≤ d.radius / 2) : d.tubeBump z = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div ?_).2 ?_)
  · nlinarith [d.radius_pos]
  · nlinarith [norm_nonneg z]

theorem tubeBump_eq_zero {z : ℂ} (hz : 3 * d.radius / 4 ≤ ‖z‖) : d.tubeBump z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · nlinarith [d.radius_pos]
  · nlinarith [d.radius_pos]

/-- The weight of a core and one of the arcs. -/
def tubePart (k : Fin D.count × Bool) : M.carrier → ℝ :=
  (range (D.tube k.1)).indicator fun x =>
    arcWeight k.2 (D.longitudeCoord k.1 x) * d.tubeBump (D.meridianCoord k.1 x)

/-- A compact part of the tube outside which the weight vanishes. -/
def tubeSupport (k : Fin D.count × Bool) : Set M.carrier :=
  D.tube k.1 '' ({z : Circle | if k.2 then -(1 / 2) ≤ (z : ℂ).re else (z : ℂ).re ≤ 1 / 2} ×ˢ
    closedBall 0 (3 * d.radius / 4))

theorem isCompact_tubeSupport (k : Fin D.count × Bool) : IsCompact (d.tubeSupport k) := by
  refine (IsCompact.prod (IsClosed.isCompact ?_) (isCompact_closedBall _ _)).image
    (D.isOrientedTube k.1).isOpenEmbedding.continuous
  obtain ⟨i, _ | _⟩ := k
  · exact isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  · exact isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val)

theorem tubePart_eq_zero {k : Fin D.count × Bool} {x : M.carrier} (h : x ∉ d.tubeSupport k) :
    d.tubePart k x = 0 := by
  by_cases hx : x ∈ range (D.tube k.1)
  · rw [tubePart, indicator_of_mem hx]
    by_contra hne
    obtain ⟨z, hz, hz'⟩ := D.tube_meridianCoord hx
    refine h ⟨(z, D.meridianCoord k.1 x), ⟨?_, ?_⟩, hz⟩
    · have h1 := left_ne_zero_of_mul hne
      rw [hz'] at h1
      obtain ⟨i, _ | _⟩ := k <;>
        simp only [arcWeight, Bool.false_eq_true, if_false, if_true] at h1 ⊢
      · show (z : ℂ).re ≤ 1 / 2
        by_contra hlt
        exact h1 (by
          rw [Real.smoothTransition.one_of_one_le (by linarith [not_le.1 hlt]), sub_self])
      · show -(1 / 2) ≤ (z : ℂ).re
        by_contra hlt
        exact h1 (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hlt]))
    · rw [mem_closedBall_zero_iff]
      exact le_of_not_ge fun hle => right_ne_zero_of_mul hne (d.tubeBump_eq_zero hle)
  · exact indicator_of_notMem hx _

theorem continuous_tubePart (k : Fin D.count × Bool) : Continuous (d.tubePart k) :=
  continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range (D.tube k.1)
    · obtain ⟨hw, he⟩ := D.contMDiffAt_tubeCoords hx
      exact (((continuous_arcWeight k.2).continuousAt.comp he.continuousAt).mul
        (d.continuous_tubeBump.continuousAt.comp hw.continuousAt)).congr (eventually_of_mem
          ((D.isOrientedTube k.1).isOpenEmbedding.isOpen_range.mem_nhds hx)
          fun y hy => (indicator_of_mem hy _).symm)
    · exact (continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem
        ((d.isCompact_tubeSupport k).isClosed.isOpen_compl.mem_nhds fun h =>
          hx (image_subset_range _ _ h)) fun y hy => (d.tubePart_eq_zero hy).symm)

theorem tubePart_tubeAngleParam (k : Fin D.count × Bool) (t : Fin 3 → ℝ) :
    d.tubePart k (tubeAngleParam (D.tube k.1) t) =
      arcWeight k.2 (Complex.exp (t 0 * Complex.I)) * d.tubeBump (discPlane t) := by
  rw [tubePart, indicator_of_mem
      (show tubeAngleParam (D.tube k.1) t ∈ range (D.tube k.1) from ⟨_, rfl⟩),
    tubeAngleParam, angleTorus_eq, D.longitudeCoord_tube, D.meridianCoord_tube, Circle.coe_exp]

theorem tubeSupport_subset (k : Fin D.count × Bool) :
    d.tubeSupport k ⊆ tubeAngleParam (D.tube k.1) '' angleWindow (arcStart k.2) := by
  rintro x ⟨⟨z, w⟩, ⟨hz, -⟩, rfl⟩
  have hne : z ≠ Circle.exp (arcStart k.2) := by
    intro e
    have hre : (z : ℂ).re = Real.cos (arcStart k.2) := by
      rw [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    obtain ⟨i, _ | _⟩ := k <;>
      simp [arcStart] at hre hz <;> linarith
  obtain ⟨s, hs, rfl⟩ := exists_mem_Ioo_circleExp_eq hne
  refine ⟨![s, w.re, w.im], by simpa [angleWindow] using hs, ?_⟩
  rw [tubeAngleParam, angleTorus_eq, discPlane_apply]
  simp

/-- Off the sum of the weights only points outside the small tubes are left. -/
theorem mem_farPart {x : M.carrier} (h : ∑ k, d.tubePart k x ≠ 1) : x ∈ d.farPart := by
  refine mem_iInter.2 fun i hi => h ?_
  obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hi
  rw [mem_closedBall_zero_iff] at hw
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i
    (fun l _ hl => Finset.sum_eq_zero fun b _ => show d.tubePart (l, b) _ = 0 from
      indicator_of_notMem (Set.disjoint_left.1 (D.disjoint_range_tube hl.symm) ⟨_, rfl⟩) _)
    (by simp)]
  calc ∑ b, d.tubePart (i, b) (D.tube i (z, w)) = ∑ b, arcWeight b (z : ℂ) :=
        Finset.sum_congr rfl fun b _ => by
          rw [tubePart, indicator_of_mem (show D.tube i (z, w) ∈ range (D.tube i) from ⟨_, rfl⟩),
            D.longitudeCoord_tube, D.meridianCoord_tube, d.tubeBump_eq_one hw, mul_one]
    _ = 1 := sum_arcWeight _

theorem setIntegral_tubePart (k : Fin D.count × Bool) :
    ∫ t in angleWindow (arcStart k.2), d.tubePart k (tubeAngleParam (D.tube k.1) t) *
        d.remainder (tubeAngleParam (D.tube k.1)) t =
      (∫ s in Ioo (arcStart k.2) (arcStart k.2 + 2 * π),
          arcWeight k.2 (Complex.exp (s * Complex.I))) *
        (2 * π * ∑ l, (d.tubeWeight k.1 l * (d.charge k.1 l : ℝ) +
          d.weight l * d.residue k.1 l)) := by
  set σ : ℝ → ℝ := fun s => arcWeight k.2 (Complex.exp (s * Complex.I))
  have e : ∀ t ∈ angleWindow (arcStart k.2),
      d.tubePart k (tubeAngleParam (D.tube k.1) t) *
          d.remainder (tubeAngleParam (D.tube k.1)) t =
        σ (t 0) * -planeCurl (d.coreField k.1) (discPlane t) := fun t ht => by
    rw [d.tubePart_tubeAngleParam]
    rcases le_or_gt d.radius ‖discPlane t‖ with h1 | h1
    · rw [d.tubeBump_eq_zero (by linarith [d.radius_pos]),
        d.planeCurl_coreField_of_lt k.1 (by linarith [d.radius_pos])]
      ring
    · rw [d.remainder_tube ht h1]
      rcases le_or_gt ‖discPlane t‖ (d.radius / 2) with h2 | h2
      · rw [d.tubeBump_eq_one h2]
        ring
      · rw [d.planeCurl_coreField_of_lt k.1 h2]
        ring
  rw [setIntegral_congr_fun (isOpen_angleWindow _).measurableSet e,
    setIntegral_angleWindow_mul σ fun z => -planeCurl (d.coreField k.1) z, integral_neg,
    integral_planeCurl (c := -((∑ l, d.tubeWeight k.1 l * (d.charge k.1 l : ℝ)) +
        ∑ l, d.weight l * d.residue k.1 l)) (R := d.radius / 2)
      (fun v => (d.contDiff_coreField k.1 v).of_le (WithTop.coe_le_coe.mpr le_top))
      fun z w hz => d.coreField_of_le k.1 hz w, Finset.sum_add_distrib]
  ring

/-- The Chern–Simons invariant of the flat connection. -/
theorem isChernSimonsInvariant_form (hn : 2 ≤ n) :
    IsChernSimonsInvariant M.orientation d.form (∑ i, (1 / 2) * ∑ k,
      (d.tubeWeight i k * (d.charge i k : ℝ) + (d.winding k : ℝ) * d.residue i k)) := by
  classical
  obtain ⟨S, hS, -⟩ := existsUnique_isChernSimonsInvariant M.orientation finrank_euclideanSpace_fin
    hn d.isSUConnection_form
  suffices h : S = ∑ i, (1 / 2) * ∑ k,
      (d.tubeWeight i k * (d.charge i k : ℝ) + (d.winding k : ℝ) * d.residue i k) from h ▸ hS
  obtain ⟨-, -, m, V, g, φ, hV, hφ, hφ1, -⟩ := id hS
  let N := Fintype.card ((Fin D.count × Bool) ⊕ Fin m)
  let e : Fin N ≃ (Fin D.count × Bool) ⊕ Fin m := (Fintype.equivFin _).symm
  let tot : C(M.carrier, ℝ) :=
    ⟨fun x => ∑ k, d.tubePart k x, continuous_finsetSum _ fun k _ => d.continuous_tubePart k⟩
  let U : (Fin D.count × Bool) ⊕ Fin m → Set (Fin 3 → ℝ) :=
    Sum.elim (fun k => angleWindow (arcStart k.2)) V
  let p : (Fin D.count × Bool) ⊕ Fin m → (Fin 3 → ℝ) → M.carrier :=
    Sum.elim (fun k => tubeAngleParam (D.tube k.1)) g
  let w : (Fin D.count × Bool) ⊕ Fin m → C(M.carrier, ℝ) :=
    Sum.elim (fun k => ⟨d.tubePart k, d.continuous_tubePart k⟩) fun l => (1 - tot) * φ l
  have hU : ∀ a, IsPositiveParametrisation M.orientation (U (e a)) (p (e a)) := fun a => by
    obtain k | l := e a
    · exact (D.isOrientedTube k.1).isPositiveParametrisation _
    · exact hV l
  have hs : ∀ k, HasCompactSupport (d.tubePart k) ∧ tsupport (d.tubePart k) ⊆
      tubeAngleParam (D.tube k.1) '' angleWindow (arcStart k.2) := fun k =>
    ⟨HasCompactSupport.of_compactSpace _, (closure_minimal (s := Function.support (d.tubePart k))
      (fun x hx => by_contra fun h =>
      hx (d.tubePart_eq_zero h)) (d.isCompact_tubeSupport k).isClosed).trans
        (d.tubeSupport_subset k)⟩
  have hw : ∀ a, HasCompactSupport (w (e a)) ∧ tsupport (w (e a)) ⊆ p (e a) '' U (e a) :=
    fun a => by
    obtain k | l := e a
    · exact hs k
    · exact ⟨HasCompactSupport.of_compactSpace _, tsupport_mul_subset_right.trans (hφ l).2⟩
  have h1 : ∀ x, ∑ a, w (e a) x = 1 := fun x => by
    rw [e.sum_comp fun s => w s x, Fintype.sum_sum_type]
    show ∑ k, d.tubePart k x + ∑ l, (1 - tot x) * φ l x = 1
    rw [← Finset.mul_sum, hφ1]
    show ∑ k, d.tubePart k x + (1 - ∑ k, d.tubePart k x) * 1 = 1
    ring
  rw [hS.eq_sum hU hw h1, d.sum_integral_remainder hn hU hw h1,
    e.sum_comp fun s => ∫ t in U s, w s (p s t) * d.remainder (p s) t, Fintype.sum_sum_type]
  have h0 : ∀ l, ∫ t in V l, ((1 - tot) * φ l) (g l t) * d.remainder (g l) t = 0 := fun l =>
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      show (1 - ∑ k, d.tubePart k (g l t)) * φ l (g l t) * _ = 0
      by_cases h : ∑ k, d.tubePart k (g l t) = 1
      · rw [h]; ring
      · rw [d.remainder_eq_zero hn (hV l) ht (d.mem_farPart h), mul_zero]
  rw [show ∑ l, ∫ t in U (.inr l), w (.inr l) (p (.inr l) t) * d.remainder (p (.inr l)) t = 0 from
    Finset.sum_eq_zero fun l _ => h0 l, add_zero,
    show ∑ k, ∫ t in U (.inl k), w (.inl k) (p (.inl k) t) * d.remainder (p (.inl k)) t = _ from
      Finset.sum_congr rfl fun k _ => d.setIntegral_tubePart k,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.sum_mul, integral_arcWeight]
  have hc : ∑ l, (d.tubeWeight i l * (d.charge i l : ℝ) + d.weight l * d.residue i l) =
      ∑ l, (d.tubeWeight i l * (d.charge i l : ℝ) + (d.winding l : ℝ) * d.residue i l) := by
    simp only [weight, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, d.residue_sum, mul_zero,
      add_zero]
  rw [hc]
  field_simp
  ring

end SeifertDecomposition.FlatData

end Canon

end
