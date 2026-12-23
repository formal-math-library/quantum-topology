import Canon.Other.Proofs.Lemmas.Analysis.PeriodicLevels
import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.GenericHeight
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The width of a knot in the three-sphere

The height on the three-sphere is the last coordinate: its levels are round spheres, in `ℝ³` those
about the origin, and its poles are the origin and infinity. It is generic on a knot when the knot
misses the poles and the critical points are non-degenerate with different values. The width is
the sum, over the critical points, of the numbers of points of the knot on their levels: half the
sum of the numbers on the regular levels beside each of them. A translation makes the height
generic, so every knot is ambient isotopic to one of least width, a thin one.

## Main definitions

* `Canon.ThinPosition.height`, `Canon.ThinPosition.width`
* `Canon.ThinPosition.HasGenericHeight`, `Canon.ThinPosition.IsThin`

## Main results

* `Canon.ThinPosition.finite_level`
* `Canon.ThinPosition.exists_hasGenericHeight`
* `Canon.ThinPosition.exists_isThin`
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace Canon.ThinPosition

variable (K : Knot)

/-- The height on a knot: the last coordinate of the sphere. -/
def height : ℝ → ℝ := fun t => (toSphereThree (K.curve t)).1 3

/-- The critical points of the height on one turn of a knot. -/
def critical : Set ℝ := {s ∈ Ico 0 1 | deriv (height K) s = 0}

/-- The number of points of a knot at a height. -/
def levelCount (c : ℝ) : ℕ := {t ∈ Ico (0 : ℝ) 1 | height K t = c}.ncard

/-- The width: the points of the knot on the levels of the critical points, all counted. -/
def width : ℕ := ∑ᶠ s ∈ critical K, levelCount K (height K s)

/-- The knot misses the poles, and the critical points of the height are non-degenerate with
different values. -/
structure HasGenericHeight : Prop where
  curve_ne_zero : ∀ t, K.curve t ≠ 0
  simple : HasSimpleCriticalPoints (height K)
  injOn : InjOn (height K) (critical K)

/-- A knot of least width among the knots of generic height that are ambient isotopic to it. -/
structure IsThin : Prop where
  generic : HasGenericHeight K
  width_le : ∀ L : Knot, AreAmbientIsotopic K.1.sphereImage L.1.sphereImage →
    HasGenericHeight L → width K ≤ width L

theorem height_eq (t : ℝ) : height K t = 1 - 2 / (‖K.curve t‖ ^ 2 + 1) := by
  have h : sqLength (K.curve t) = ‖K.curve t‖ ^ 2 := by
    simp [sqLength, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have := (sqLength_add_one_pos (K.curve t)).ne'
  rw [← h]
  simp [height, toSphereThree, SphereThree.mk']
  field_simp
  ring

theorem contDiff_height : ContDiff ℝ ∞ (height K) := by
  rw [funext (height_eq K)]
  exact contDiff_const.sub (contDiff_const.div (((K.1.smooth _).norm_sq ℝ).add contDiff_const)
    fun t => by positivity)

variable {K}

/-- The height of generic type has finitely many critical points on one turn. -/
theorem HasGenericHeight.finite_critical (hK : HasGenericHeight K) : (critical K).Finite :=
  (hK.simple.finite_critical (contDiff_height K) 0 1).subset fun _ h =>
    ⟨⟨h.1.1, h.1.2.le⟩, h.2⟩

theorem periodic_height (K : Knot) : Periodic (height K) 1 := fun t =>
  congrArg (fun x => (toSphereThree x).1 3) (K.1.periodic _ t)

/-- A level meets one turn of a knot with simple critical points finitely often. -/
theorem finite_level (hK : HasSimpleCriticalPoints (height K)) (c : ℝ) :
    {t ∈ Ico (0 : ℝ) 1 | height K t = c}.Finite :=
  hK.finite_level (contDiff_height K) (periodic_height K) c

variable (K)

/-- Every knot is isotopic to one of generic height. -/
theorem exists_hasGenericHeight :
    ∃ L : Knot, K.1.IsIsotopic L.1 ∧ HasGenericHeight L := by
  set W := K.curve
  let U : ℝ → ℝ := fun t => ‖W t‖ ^ 2
  have hW : ContDiff ℝ ∞ W := K.1.smooth _
  have hU : ContDiff ℝ ∞ U := hW.norm_sq ℝ
  have hW2 : ContDiffOn ℝ 2 W univ := (hW.of_le (by norm_cast)).contDiffOn
  have hU2 : ContDiffOn ℝ 2 U univ := (hU.of_le (by norm_cast)).contDiffOn
  have hinj : ∀ y ∈ univ, Injective (fderiv ℝ W y) := fun y _ v w h => by
    rw [← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.toSpanSingleton_apply] at h
    exact smul_left_injective ℝ (K.deriv_curve_ne_zero y) h
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := volume
  have hcurve : μ ((fun t => (-2 : ℝ) • W t) '' univ) = 0 :=
    Skein.null_image_of_finrank_lt μ (by simp) _ fun t _ =>
      (hW.differentiable (by simp) t).const_smul (-2 : ℝ)
  obtain ⟨b, -, hbad⟩ := Skein.exists_mem_notMem_of_null μ isOpen_univ univ_nonempty
    (measure_union_null hcurve (measure_union_null
      (GenericHeight.null_degenerate μ isOpen_univ hU2 hW2 hinj)
      (GenericHeight.null_equal_values μ isOpen_univ hU2 hW2 hinj isOpen_univ hU2 hW2 hinj)))
  set H := GenericHeight.height U W b
  have hH : ∀ y, HasFDerivAt H (GenericHeight.diff U W b y) y := fun y =>
    GenericHeight.hasFDerivAt_height (hU.differentiable (by simp) y)
      (hW.differentiable (by simp) y) b
  have hdiff : GenericHeight.diff U W b = fderiv ℝ H := funext fun y => (hH y).fderiv.symm
  have hcrit : ∀ y, GenericHeight.diff U W b y = 0 ↔ deriv H y = 0 := fun y => by
    rw [hdiff, ← toSpanSingleton_deriv, ContinuousLinearMap.ext_ring_iff]
    simp
  refine ⟨K.move (CapMoves.translate ((1 / 2 : ℝ) • b)), K.isIsotopic_move _, ?_⟩
  set L := K.move (CapMoves.translate ((1 / 2 : ℝ) • b))
  have hcv : ∀ t, L.curve t = W t + (1 / 2 : ℝ) • b := fun t => CapMoves.translate_apply _ _
  set q : ℝ := ‖(1 / 2 : ℝ) • b‖ ^ 2 + 1
  have hsq : ∀ t, ‖L.curve t‖ ^ 2 + 1 = H t + q := fun t => by
    rw [hcv, norm_add_sq_real, real_inner_smul_right, real_inner_comm b]
    simp only [H, GenericHeight.height, U, q]
    ring
  have hpos : ∀ t, H t + q ≠ 0 := fun t => hsq t ▸ by positivity
  have hL : height L = fun t => 1 - 2 / (H t + q) := funext fun t => by rw [height_eq, hsq]
  have hH' : ∀ t, HasDerivAt H (deriv H t) t := fun t => (hH t).differentiableAt.hasDerivAt
  have hder : deriv (height L) = fun t => 2 / (H t + q) ^ 2 * deriv H t := by
    rw [hL]
    refine funext fun t => ((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_const t (2 : ℝ)).div ((hH' t).add_const q) (hpos t))).deriv.trans ?_
    ring
  have hcrit' : ∀ t, deriv (height L) t = 0 → deriv H t = 0 := fun t h => by
    rw [hder] at h
    exact (mul_eq_zero.1 h).resolve_left (div_ne_zero two_ne_zero (pow_ne_zero _ (hpos t)))
  have hnd : ∀ t, deriv H t = 0 → Injective (fderiv ℝ (GenericHeight.diff U W b) t) := fun t h =>
    by_contra fun hn => hbad (Or.inr (Or.inl ⟨t, trivial, (hcrit t).2 h, hn⟩))
  refine ⟨fun t h => hbad (Or.inl ⟨t, trivial, ?_⟩), fun t h h2 => ?_, fun s hs t ht hst => ?_⟩
  · rw [hcv, add_eq_zero_iff_eq_neg] at h
    show (-2 : ℝ) • W t = b
    rw [h, smul_neg, neg_smul, neg_neg, smul_smul]
    norm_num
  · have hsmooth : ContDiff ℝ ∞ H := hU.add (contDiff_const.inner ℝ hW)
    have h2d : DifferentiableAt ℝ (fderiv ℝ H) t :=
      (hsmooth.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero t
    have happ : HasDerivAt (deriv H) (fderiv ℝ (fderiv ℝ H) t 1 1) t := by
      have h1 : deriv H = fun y => fderiv ℝ H y 1 := funext fun y => fderiv_apply_one_eq_deriv.symm
      rw [h1]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp_hasDerivAt t
        h2d.hasFDerivAt.hasDerivAt
    have hprod := ((hasDerivAt_const t (2 : ℝ)).div (((hH' t).add_const q).pow 2)
      (pow_ne_zero _ (hpos t))).mul happ
    rw [hder] at h2
    have h' : fderiv ℝ (fderiv ℝ H) t 1 1 = 0 := by
      have := hprod.deriv.symm.trans h2
      simpa [hcrit' t h, hpos t] using this
    refine one_ne_zero (hnd t (hcrit' t h) (a₁ := 1) (a₂ := 0) ?_)
    rw [map_zero, hdiff]
    exact ContinuousLinearMap.ext_ring h'
  · by_contra hne
    refine hbad (Or.inr (Or.inr ⟨s, trivial, t, trivial, fun h => hne ?_,
      (hcrit s).2 (hcrit' s hs.2), hnd s (hcrit' s hs.2), (hcrit t).2 (hcrit' t ht.2),
      hnd t (hcrit' t ht.2), ?_⟩))
    · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hs.1)
        (by simpa using ht.1)).1 (K.coe_eq_of_curve_eq h)
    · rw [hL] at hst
      have := hst
      simp only [sub_right_inj, div_eq_div_iff (hpos s) (hpos t)] at this
      linarith

/-- Every knot is ambient isotopic to a thin one. -/
theorem exists_isThin :
    ∃ L : Knot, AreAmbientIsotopic K.1.sphereImage L.1.sphereImage ∧ IsThin L := by
  classical
  obtain ⟨L₀, h₀, h₀'⟩ := exists_hasGenericHeight K
  have hex : ∃ n, ∃ L : Knot, AreAmbientIsotopic K.1.sphereImage L.1.sphereImage ∧
      HasGenericHeight L ∧ width L = n :=
    ⟨_, L₀, h₀.areAmbientIsotopic_sphereImage, h₀', rfl⟩
  obtain ⟨L, hKL, hL, hw⟩ := Nat.find_spec hex
  refine ⟨L, hKL, hL, fun L' hLL' hL' => ?_⟩
  rw [hw]
  exact Nat.find_min' hex ⟨L', AreAmbientIsotopic.trans hKL hLL', hL', rfl⟩

end Canon.ThinPosition

end
