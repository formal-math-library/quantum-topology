/-
Constant rectangles that are regular.
-/
import Canon.Lemmas.Published5.ConstantRectangle.Frame
import Canon.Lemmas.Published5.ConstantRectangle.Solution
import Canon.Lemmas.Published5.StraightRectangle.Regular

/-!
# Constant rectangles that are regular

At a common point of four totally real curves of a complex curve the constant rectangle is regular
when the tangent lines are in the order of their angles.

## Main definition

* `Published5.constantRep`: the representative of the constant map with a frame that is, in a linear
  coordinate, the multiplication by numbers.

## Main results

* `Published5.isRectangleFrame_constantRep`: a frame along a constant rectangle.
* `Published5.isRegularRectangle_const`: the constant rectangle is regular.
-/

open scoped Manifold ContDiff Topology Real
open Set Complex
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding dbar turn
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open Published5.StraightRectangle hiding sin_mem_slitPlane

noncomputable section

namespace Published5

variable {d : ℕ} {h : ℝ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {x : X}
  {F : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ)} {D : ℝ × ℝ → ℂ} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- The constant map to `x`, with the frame that is the multiplication by `D` in the linear
coordinate `F`. -/
def constantRep (x : X) (F : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ)) (D : ℝ × ℝ → ℂ) : StripRep d X :=
  (fun _ => x, fun p => F.toContinuousLinearMap.comp (turn d (D p)),
    fun p => (turn d (D p)⁻¹).comp F.symm.toContinuousLinearMap,
    fun p => turn d ((D p)⁻¹ * dbar D p))

theorem frameStructure_constantRep {p : ℝ × ℝ} (hD0 : D p ≠ 0)
    (hF : ∀ v, (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) x) (F v) =
      F (turn d I v)) : frameStructure (constantRep x F D) K p = turn d I := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := hF (turn d (D p) v)
  show turn d (D p)⁻¹ (F.symm ((show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) x)
    (F (turn d (D p) v)))) = _
  rw [h1, F.symm_apply_apply]
  funext j
  simp only [turn_apply]
  field_simp

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The frame at the point itself, in the chart. -/
theorem frameInChart_constantRep (p : ℝ × ℝ) :
    (constantRep x F D).frameInChart x p = F.toContinuousLinearMap.comp (turn d (D p)) := by
  show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x) x :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (F.toContinuousLinearMap.comp (turn d (D p))) = _
  rw [mfderiv_extChartAt_self]
  exact ContinuousLinearMap.id_comp _

theorem hasEnd_constantRep {σ : ℤˣ} {l : ℝ → ℂ} (hl : ContDiff ℝ ∞ l) (hl0 : ∀ s, l s ≠ 0)
    (hD : EndLimit D l σ) : (constantRep x F D).HasEnd x σ :=
  hasEnd_of_frameInChart (r := constantRep x F D) (D := D) (R := 0) F
    (fun _ _ _ => mem_extChartAt_source x)
    (EndLimit.const (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) σ).convergesAtEnd hD hl hl0
      (fun p _ _ => frameInChart_constantRep p) fun _ _ _ => rfl

theorem hasEnd_vertexRep_constantRep (hh : 0 < h) {k : ℝ} (hk : k = 0 ∨ k = h)
    (hF : ∀ p ∈ strip, ∀ v, (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) x) (F v) =
      F (turn d I v)) (hDs : ContDiffOn ℝ ∞ D (strip \ {(0, 0), (0, h)})) (hD0 : ∀ p, D p ≠ 0)
    {l : ℝ → ℂ} (hl : ContDiff ℝ ∞ l) (hl0 : ∀ s, l s ≠ 0)
    (hD : EndLimit (fun q => D (cornerPoint q + (0, k))) l (-1)) :
    (vertexRep (constantRep x F D) K k).HasEnd x (-1) := by
  obtain ⟨T, -, hT⟩ := exists_corner_mem hh hk
  refine hasEnd_of_frameInChart (r := vertexRep (constantRep x F D) K k)
    (D := fun q => D (cornerPoint q + (0, k))) (R := T) F (fun _ _ _ => mem_extChartAt_source x)
    (EndLimit.const (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) (-1)).convergesAtEnd hD hl hl0
      (fun q _ _ => frameInChart_constantRep (vertexPoint k q)) fun q hq ht => ?_
  obtain ⟨h1, h2⟩ := hT q hq (by simpa using ht)
  exact potential_vertexRep (r := constantRep x F D) (K := K) (D := D) hq h1
    (frameStructure_constantRep (hD0 _) (hF _ h2.1)) rfl (differentiableWithinAt_marked hDs h2)

/-- **Frames along constant rectangles.** -/
theorem isRectangleFrame_constantRep (hh : 0 < h) {Tα Tβ Tγ Tδ : Set X}
    (hF : ∀ p ∈ strip, ∀ v, (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) x) (F v) =
      F (turn d I v)) (hDs : ContDiffOn ℝ ∞ D (strip \ {(0, 0), (0, h)})) (hD0 : ∀ p, D p ≠ 0)
    (hedge : ∀ t : ℝ, (∀ v, F v ∈ tangentVectors Tα x ↔ (D (1, t))⁻¹ • v ∈ realVectors d) ∧
      (t < 0 → ∀ v, F v ∈ tangentVectors Tβ x ↔ (D (0, t))⁻¹ • v ∈ realVectors d) ∧
      (0 < t → t < h → ∀ v, F v ∈ tangentVectors Tγ x ↔ (D (0, t))⁻¹ • v ∈ realVectors d) ∧
      (h < t → ∀ v, F v ∈ tangentVectors Tδ x ↔ (D (0, t))⁻¹ • v ∈ realVectors d))
    (hσ : ∀ σ, ∃ l : ℝ → ℂ, ContDiff ℝ ∞ l ∧ (∀ s, l s ≠ 0) ∧ EndLimit D l σ)
    (hv : ∀ k, k = 0 ∨ k = h → ∃ l : ℝ → ℂ, ContDiff ℝ ∞ l ∧ (∀ s, l s ≠ 0) ∧
      EndLimit (fun q => D (cornerPoint q + (0, k))) l (-1)) :
    IsRectangleFrame (constantRep x F D) K h Tα Tβ Tγ Tδ x x x x (ContinuousMap.const _ x) := by
  have hend : ∀ σ, (constantRep x F D).HasEnd x σ := fun σ => by
    obtain ⟨l, hl, hl0, hD⟩ := hσ σ
    exact hasEnd_constantRep hl hl0 hD
  have hvert : ∀ k, k = 0 ∨ k = h → (vertexRep (constantRep x F D) K k).HasEnd x (-1) :=
    fun k hk => by
      obtain ⟨l, hl, hl0, hD⟩ := hv k hk
      exact hasEnd_vertexRep_constantRep hh hk hF hDs hD0 hl hl0 hD
  have himage : ∀ {p : ℝ × ℝ} {T : Set X},
      (∀ v, F v ∈ tangentVectors T x ↔ (D p)⁻¹ • v ∈ realVectors d) →
        (constantRep x F D).frame p '' realVectors d = tangentVectors T x := fun {p T} hT => by
    ext w
    obtain ⟨v, rfl⟩ := F.surjective w
    rw [hT]
    constructor
    · rintro ⟨y, hy, e⟩
      rw [← F.injective e]
      convert hy using 1
      funext j
      exact inv_mul_cancel_left₀ (hD0 p) _
    · exact fun h => ⟨_, h, congrArg F (funext fun j => mul_inv_cancel_left₀ (hD0 p) _)⟩
  refine ⟨fun p _ => by unfold diskExtension; split <;> rfl, fun p _ => ⟨?_, ?_⟩, ?_, ?_,
    fun t => ⟨himage (hedge t).1, fun ht => himage ((hedge t).2.1 ht),
      fun ht ht' => himage ((hedge t).2.2.1 ht ht'), fun ht => himage ((hedge t).2.2.2 ht)⟩,
    ⟨hend _, hvert 0 (Or.inl rfl), hvert h (Or.inr rfl), hend _⟩, fun ξ hξ p hp => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg F (DFunLike.congr_fun (turn_comp (D p) (D p)⁻¹) (F.symm v))).trans ?_
    rw [mul_inv_cancel₀ (hD0 p), turn_one]
    exact F.apply_symm_apply v
  · refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg (turn d (D p)⁻¹) (F.symm_apply_apply _)).trans ?_
    refine (DFunLike.congr_fun (turn_comp (D p)⁻¹ (D p)) v).trans ?_
    rw [inv_mul_cancel₀ (hD0 p), turn_one]
  · intro b hb
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_const, contMDiffWithinAt_iff_contDiffWithinAt.2 ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × (Fin d → ℂ) => F (turn d (D a.1) a.2))
        (rectangleStrip h ×ˢ univ) := F.contDiff.comp_contDiffOn
      (((turn d).contDiff.comp_contDiffOn (hDs.comp contDiffOn_fst fun a ha => ha.1)).clm_apply
        contDiffOn_snd)
    refine (h1 b hb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_) ?_
    all_goals
      refine (trivializationAt_snd_eq (mem_extChartAt_source x) _).trans ?_
      rw [mfderiv_extChartAt_self]
      rfl
  · exact (turn d).contDiff.comp_contDiffOn ((hDs.inv fun p _ => hD0 p).mul (contDiffOn_dbar hDs))
  · have hpS := mem_rectangleStrip_of_mem_interior (h := h) hp
    have hS : rectangleStrip h ∈ 𝓝 p := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq => mem_rectangleStrip_of_mem_interior hq
    have hξd : DifferentiableAt ℝ ξ p := (hξ.1.2.1.contDiffAt hS).differentiableAt (by simp)
    have hνd : DifferentiableAt ℝ (fun q => turn d (D q) (ξ q)) p :=
      ((turn d).differentiableAt.comp p ((hDs.contDiffAt hS).differentiableAt
        (by simp))).clm_apply hξd
    have e1 : (fun q => (constantRep x F D).frameInChart x q (ξ q)) =
        fun q => F (turn d (D q) (ξ q)) := funext fun q => by
      rw [frameInChart_constantRep]
      rfl
    have e2 := (F.toContinuousLinearMap.hasFDerivAt.comp p hνd.hasFDerivAt).fderiv
    have e3 : fderiv ℝ (fun _ : ℝ × ℝ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) p = 0 :=
      fderiv_const_apply _
    show F (turn d (D p) (rectangleOperator (constantRep x F D) K h ξ p)) =
      (triangleWeight (p - (0, h)) * triangleWeight p) •
        (fderiv ℝ (fun q => (constantRep x F D).frameInChart x q (ξ q)) p (1, 0) +
          (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) x)
            (fderiv ℝ (fun q => (constantRep x F D).frameInChart x q (ξ q)) p (0, 1)) +
          fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K x (stripPoint p, e))
            (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) (F (turn d (D p) (ξ p)))
              (fderiv ℝ (fun _ : ℝ × ℝ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) p (0, 1)))
    rw [e1, e3, zero_apply, map_zero, add_zero]
    have e4 : ∀ v, fderiv ℝ (fun q => F (turn d (D q) (ξ q))) p v =
        F (fderiv ℝ (fun q => turn d (D q) (ξ q)) p v) := fun v => DFunLike.congr_fun e2 v
    rw [e4, e4, hF p hpS.1, ← map_add, ← map_smul]
    refine congrArg F (funext fun j => ?_)
    have h1 : fderivWithin ℝ (fun q => D q * ξ q j) strip p = _ :=
      (hasFDerivAt_pi'.1 hνd.hasFDerivAt j).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_strip p hpS.1)
    rw [turn_apply, rectangleOperator_turn (frameStructure_constantRep (hD0 p) (hF p hpS.1)) rfl
      (hD0 p) (differentiableWithinAt_marked hDs hpS) hpS hξd.differentiableWithinAt, dbar, h1,
      mul_left_comm, mul_inv_cancel_left₀ (hD0 p), ← ofReal_mul, ← real_smul]
    rfl

/-! ### Complex dimension one -/

/-- The edge form on the edges, up to real factors. -/
theorem edgeForm_edge (a l : ℝ) (hh : 0 < h) (t : ℝ) :
    (∃ r : ℝ, edgeForm a l h (1, t) = r * cexp (I * l)) ∧
      (t < 0 → ∃ r : ℝ, edgeForm a l h (0, t) = r * cexp (a * π * I)) ∧
      (0 < t → t < h → ∃ r : ℝ, edgeForm a l h (0, t) = r * 1) ∧
      (h < t → ∃ r : ℝ, edgeForm a l h (0, t) = r * cexp (-(a * π * I))) := by
  have key : t ≠ 0 → t ≠ h → edgeForm a l h (0, t) = dualForm a a l h (t * I) := fun h0 h1 => by
    rw [edgeForm_eq ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, by simp [h0, h1]⟩, pt_eq]
    simp
  have e1 : cexp (a * (π / 2) * I) * cexp (a * (π / 2) * I) = cexp (a * π * I) := by
    rw [← Complex.exp_add]
    ring_nf
  have e2 : cexp (-(a * (π / 2) * I)) * cexp (-(a * (π / 2) * I)) = cexp (-(a * π * I)) := by
    rw [← Complex.exp_add]
    ring_nf
  refine ⟨?_, fun ht => ?_, fun ht ht' => ?_, fun ht => ?_⟩
  · rw [edgeForm_eq ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, by simp⟩, pt_eq]
    simpa using dualForm_one (a := a) (b := a) (l := l) (h := h) t
  · rw [key ht.ne (ht.trans hh).ne, ← e1]
    simpa [ht.not_gt, (ht.trans hh).not_gt] using
      dualForm_zero (a := a) (b := a) (l := l) ht.ne (ht.trans hh).ne
  · rw [key ht.ne' ht'.ne]
    have e3 : cexp (-(a * (π / 2) * I)) * cexp (a * (π / 2) * I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simpa only [if_pos ht, if_neg ht'.not_gt, e3] using
      dualForm_zero (a := a) (b := a) (l := l) ht.ne' ht'.ne
  · rw [key (hh.trans ht).ne' ht.ne', ← e2]
    simpa only [if_pos (hh.trans ht), if_pos ht] using
      dualForm_zero (a := a) (b := a) (l := l) (hh.trans ht).ne' ht.ne'

/-- The vectors that the frame makes real. -/
theorem smul_mem_realVectors_iff {N c : ℂ} (hN : N ≠ 0) (e : ∃ r : ℝ, N = r * c) (v : Fin 1 → ℂ) :
    (‖N‖ / N : ℂ)⁻¹ • v ∈ realVectors 1 ↔ (c * v 0).im = 0 := by
  obtain ⟨r, hr⟩ := e
  have hr0 : r ≠ 0 := fun h => hN (by rw [hr, h, ofReal_zero, zero_mul])
  have h1 : (‖N‖ / N : ℂ)⁻¹ * v 0 = ((r / ‖N‖ : ℝ) : ℂ) * (c * v 0) := by
    rw [inv_div]
    nth_rw 1 [hr]
    push_cast
    ring
  have h2 : (‖N‖ / N : ℂ)⁻¹ • v ∈ realVectors 1 ↔ ((‖N‖ / N : ℂ)⁻¹ * v 0).im = 0 :=
    Fin.forall_fin_one
  rw [h2, h1, im_ofReal_mul, mul_eq_zero]
  exact or_iff_right (div_ne_zero hr0 (norm_ne_zero_iff.2 hN))

/-- **Constant rectangles that are regular.**  Let the four subsets meet in a point of a complex
curve, with tangent lines at the angles `-l`, `-a π`, `0` and `a π` in a linear coordinate.  In this
order of the angles the constant rectangle at the point is regular. -/
theorem isRegularRectangle_const {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X] {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) X} {x : X}
    {Tα Tβ Tγ Tδ : Set X} {φ : RectangleClass Tα Tβ Tγ Tδ x x x x}
    (hmod : (h, ContinuousMap.const _ x) ∈ rectangleModuli 𝓘(ℝ, Fin 1 → ℂ) J φ)
    {F : (Fin 1 → ℂ) ≃L[ℝ] (Fin 1 → ℂ)}
    (hF : ∀ p ∈ strip, ∀ v, (show (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) from J h (stripPoint p) x) (F v) =
      F (turn 1 I v))
    {a l : ℝ} (h0 : 1 / 4 < a * π) (h1 : 1 / 4 < l - a * π) (h2 : l + a * π ≤ π / 2)
    (hα : ∀ v, F v ∈ tangentVectors Tα x ↔ (cexp (I * l) * v 0).im = 0)
    (hβ : ∀ v, F v ∈ tangentVectors Tβ x ↔ (cexp (a * π * I) * v 0).im = 0)
    (hγ : ∀ v, F v ∈ tangentVectors Tγ x ↔ (1 * v 0).im = 0)
    (hδ : ∀ v, F v ∈ tangentVectors Tδ x ↔ (cexp (-(a * π * I)) * v 0).im = 0) :
    IsRegularRectangle J φ h (ContinuousMap.const _ x) := by
  have hh : 0 < h := hmod.1.1
  obtain ⟨χ, hχ⟩ := exists_isVertexCutoff hh
  have hN := edgeForm_ne_zero a l h
  set D : ℝ × ℝ → ℂ := fun p => ‖edgeForm a l h p‖ / edgeForm a l h p with hD
  have hD0 : ∀ p, D p ≠ 0 := fun p =>
    div_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hN p))) (hN p)
  have hDs : ContDiffOn ℝ ∞ D (strip \ {(0, 0), (0, h)}) :=
    contDiffOn_norm_div.comp (contDiffOn_edgeForm a l h) fun p _ => hN p
  have hr : IsRectangleFrame (constantRep x F D) (J h) h Tα Tβ Tγ Tδ x x x x
      (ContinuousMap.const _ x) := by
    refine isRectangleFrame_constantRep hh hF hDs hD0 (fun t => ?_) (fun σ => ?_) fun k hk => ?_
    · obtain ⟨e1, e2, e3, e4⟩ := edgeForm_edge a l hh t
      exact ⟨fun v => (hα v).trans (smul_mem_realVectors_iff (hN _) e1 v).symm,
        fun ht v => (hβ v).trans (smul_mem_realVectors_iff (hN _) (e2 ht) v).symm,
        fun ht ht' v => (hγ v).trans (smul_mem_realVectors_iff (hN _) (e3 ht ht') v).symm,
        fun ht v => (hδ v).trans (smul_mem_realVectors_iff (hN _) (e4 ht) v).symm⟩
    · obtain ⟨L, hL, hL0, hK⟩ := exists_endLimit_div_stripWeight a l h σ
      exact exists_endLimit_direction (fun p => inv_pos.2 (Real.exp_pos _)) hK hL hL0
    · obtain ⟨L, hL, hL0, hK⟩ := exists_endLimit_div_exp a l hh hk
      exact exists_endLimit_direction (fun p => inv_pos.2 (Real.exp_pos _)) hK hL hL0
  refine ⟨hmod, constantRep x F D, χ, hr, hχ, fun f hf => ?_⟩
  obtain ⟨hfe, hfc⟩ := endLimits_of_mem_rectangleTargets hh hf
  have hπ : ContDiff ℝ ∞ fun v : Fin 1 → ℂ => v 0 := contDiff_apply ℝ ℂ 0
  obtain ⟨ζ, hζ, hζr, hζl, hζc, hζe⟩ := exists_edge_section hh h0 h1 h2
    (hπ.comp_contDiffOn hf.2.1) (fun σ => (hfe σ).comp_contDiff hπ)
      fun k hk => (hfc k hk).comp_contDiff hπ
  refine ⟨0, _, indicator_mem_rectangleSections hh hζ hζr hζl hζc, funext fun p => ?_⟩
  rw [zero_smul, add_zero]
  by_cases hp : p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}
  · have e1 : ((strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator fun p (_ : Fin 1) => ζ p)
        =ᶠ[𝓝[strip] p] fun p _ => ζ p := by
      filter_upwards [marked_mem_nhdsWithin hp] with q hq using indicator_of_mem hq _
    have e2 : DifferentiableWithinAt ℝ (fun p (_ : Fin 1) => ζ p) strip p :=
      differentiableWithinAt_pi.2 fun _ => differentiableWithinAt_marked hζ hp
    funext j
    have e3 : dbar (fun q => D q *
        (strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator (fun p (_ : Fin 1) => ζ p) q j) p =
        dbar (fun q => D q * ζ q) p := by
      have e4 : (fun q => D q *
          (strip \ {((0 : ℝ), (0 : ℝ)), (0, h)}).indicator (fun p (_ : Fin 1) => ζ p) q j)
          =ᶠ[𝓝[strip] p] fun q => D q * ζ q := e1.mono fun q hq => by
        show D q * _ = D q * ζ q
        rw [hq]
      rw [dbar, e4.fderivWithin_eq (by rw [indicator_of_mem hp]), dbar]
    rw [rectangleOperator_turn (frameStructure_constantRep (hD0 p) (hF p hp.1)) rfl (hD0 p)
      (differentiableWithinAt_marked hDs hp) hp
        (e2.congr_of_eventuallyEq e1 (indicator_of_mem hp _)), e3, ← ofReal_mul, hζe p hp,
      Subsingleton.elim j 0]
    rfl
  · rw [rectangleOperator_of_notMem hp, hf.1 p hp]

end Published5

end
