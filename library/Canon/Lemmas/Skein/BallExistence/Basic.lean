/-
Oriented coordinate balls exist around every interior point of an oriented 3-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.Mirror
import Canon.Skein.Module
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Existence of oriented coordinate balls: basic lemmas

The skein relations of an oriented 3-manifold are drawn in oriented coordinate balls.  This file
shows that such balls exist around every interior point of every oriented manifold of dimension
three, as small as one wishes, and away from any given framed link.  Hence the skein relations
are present in every such manifold: every framed link has a union with a trivial framed knot,
and every skein triple of `ℝ³` can be placed beside any framed link.

The ball is a chart of the manifold precomposed with the smooth compression
`p ↦ p / √(1 + ‖p‖²)` of `ℝ³` onto the unit ball; if this map reverses the orientation, it is
precomposed with a reflection.  A framed link leaves room for a ball because its image in a chart
has measure zero.

## Main results

* `Skein.exists_contMDiff_injective_preserves`: around every interior point of an oriented
  manifold of dimension three, inside any neighbourhood, there is a smooth injective
  orientation-preserving map of `ℝ³` sending the origin to the point.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

section Linear

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V']

/-- A continuous linear map between real vector spaces of the same finite dimension which has a
left inverse is bijective. -/
theorem bijective_of_leftInverse_of_finrank_eq [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (h : Module.finrank ℝ V = Module.finrank ℝ V') {D : V →L[ℝ] V'} {G : V' →L[ℝ] V}
    (hGD : ∀ v, G (D v) = v) : Function.Bijective D := by
  have hinj : Function.Injective D := Function.LeftInverse.injective hGD
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : V →ₗ[ℝ] V')) h).1 hinj⟩

/-- The smooth compression of `ℝ³` onto an open ellipsoid of the normed space `V` centred at `c`:
the point `p` is sent to `c + a • L (p / √(1 + ‖p‖²))`. -/
def ballChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] V) (c : V) (a : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : V :=
  c + a • L (OpenPartialHomeomorph.univUnitBall p)

/-- The compression is smooth. -/
theorem contDiff_ballChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] V) (c : V) (a : ℝ) :
    ContDiff ℝ ∞ (ballChart L c a) :=
  contDiff_const.add
    ((L.contDiff.comp OpenPartialHomeomorph.contDiff_univUnitBall).const_smul a)

/-- The compression sends the origin to the centre. -/
theorem ballChart_zero (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] V) (c : V) (a : ℝ) :
    ballChart L c a 0 = c := by
  simp [ballChart]

/-- The compression takes its values in the ball of radius `|a| * ‖L‖ + ε` about the centre. -/
theorem dist_ballChart_le (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] V) (c : V) (a : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : dist (ballChart L c a p) c ≤ |a| * ‖L‖ := by
  have h1 : ‖(OpenPartialHomeomorph.univUnitBall p : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 :=
    (mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ p))).le
  rw [dist_eq_norm, ballChart, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc |a| * ‖L (OpenPartialHomeomorph.univUnitBall p)‖
      ≤ |a| * (‖L‖ * ‖(OpenPartialHomeomorph.univUnitBall p : EuclideanSpace ℝ (Fin 3))‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm _) (abs_nonneg a)
    _ ≤ |a| * (‖L‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg L)) (abs_nonneg a)
    _ = |a| * ‖L‖ := by rw [mul_one]

/-- The inverse of the compression, defined on the ellipsoid. -/
def ballChartInv (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] V) (c : V) (a : ℝ) (y : V) :
    EuclideanSpace ℝ (Fin 3) :=
  OpenPartialHomeomorph.univUnitBall.symm (L.symm (a⁻¹ • (y - c)))

/-- The inverse of the compression undoes it. -/
theorem ballChartInv_ballChart (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] V) (c : V) {a : ℝ}
    (ha : a ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    ballChartInv L c a (ballChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] V) c a p) = p := by
  unfold ballChartInv ballChart
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha, one_smul]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ p)

/-- The compression is injective. -/
theorem injective_ballChart (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] V) (c : V) {a : ℝ}
    (ha : a ≠ 0) : Function.Injective (ballChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] V) c a) :=
  Function.LeftInverse.injective (ballChartInv_ballChart L c ha)

/-- The inverse of the compression is differentiable at every point of the ellipsoid. -/
theorem differentiableAt_ballChartInv (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] V) (c : V) {a : ℝ}
    (ha : a ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (ballChartInv L c a)
      (ballChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] V) c a p) := by
  have hmem : L.symm (a⁻¹ • (ballChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] V) c a p - c)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    unfold ballChart
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha, one_smul]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ p)
  have h1 : DifferentiableAt ℝ
      (OpenPartialHomeomorph.univUnitBall.symm :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (L.symm (a⁻¹ • (ballChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] V) c a p - c))) :=
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y : V => L.symm (a⁻¹ • (y - c)))
      (ballChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] V) c a p) :=
    L.symm.differentiableAt.comp _ ((differentiableAt_id.sub_const c).const_smul a⁻¹)
  exact DifferentiableAt.comp
    (g := (OpenPartialHomeomorph.univUnitBall.symm :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (f := fun y : V => L.symm (a⁻¹ • (y - c))) _ h1 h2

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Existence of oriented charts.**  Around every interior point `x` of an oriented manifold of
dimension three, and inside every neighbourhood `U` of `x`, there is a smooth injective
orientation-preserving map of `ℝ³` into the manifold which sends the origin to `x`. -/
theorem exists_contMDiff_injective_preserves (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {x : M} (hx : I.IsInteriorPoint x) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
      Function.Injective φ ∧ (Manifold.Orientation.euclidean 3).Preserves o φ ∧ φ 0 = x ∧
      Set.range φ ⊆ U := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hxt : extChartAt I x x ∈ interior (extChartAt I x).target :=
    ModelWithCorners.isInteriorPoint_iff.1 hx
  have hV : (extChartAt I x).symm ⁻¹' U ∈ 𝓝 (extChartAt I x x) :=
    (continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (isOpen_interior.mem_nhds hxt) hV)
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, hE])
  -- the scale
  set a : ℝ := r / (‖(L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E)‖ + 1) with ha_def
  have hLpos : 0 < ‖(L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E)‖ + 1 := by positivity
  have ha : 0 < a := div_pos hr hLpos
  have har : |a| * ‖(L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E)‖ < r := by
    rw [abs_of_pos ha, ha_def, div_mul_eq_mul_div, div_lt_iff₀ hLpos]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hr
  set ψ : EuclideanSpace ℝ (Fin 3) → E :=
    ballChart (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) (extChartAt I x x) a with hψ_def
  have hψball : ∀ p, ψ p ∈ Metric.ball (extChartAt I x x) r := fun p =>
    Metric.mem_ball.2 ((dist_ballChart_le _ _ _ p).trans_lt har)
  have hψt : ∀ p, ψ p ∈ (extChartAt I x).target := fun p =>
    interior_subset (hball (hψball p)).1
  have hψU : ∀ p, (extChartAt I x).symm (ψ p) ∈ U := fun p => (hball (hψball p)).2
  set φ : EuclideanSpace ℝ (Fin 3) → M := fun p => (extChartAt I x).symm (ψ p) with hφ_def
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ :=
    (contMDiffOn_extChartAt_symm x).comp_contMDiff (contDiff_ballChart _ _ _).contMDiff hψt
  have hinj : Function.Injective φ := by
    intro p q hpq
    have h1 : extChartAt I x (φ p) = extChartAt I x (φ q) := congrArg _ hpq
    rw [hφ_def] at h1
    simp only at h1
    rw [(extChartAt I x).right_inv (hψt p), (extChartAt I x).right_inv (hψt q)] at h1
    exact injective_ballChart L _ ha.ne' h1
  have hφ0 : φ 0 = x := by
    rw [hφ_def]
    simp only
    rw [hψ_def, ballChart_zero, extChartAt_to_inv]
  -- a smooth left inverse
  set g : M → EuclideanSpace ℝ (Fin 3) := fun y =>
    ballChartInv L (extChartAt I x x) a (extChartAt I x y) with hg_def
  have hgφ : ∀ p, g (φ p) = p := by
    intro p
    rw [hg_def, hφ_def]
    simp only
    rw [(extChartAt I x).right_inv (hψt p)]
    exact ballChartInv_ballChart L _ ha.ne' p
  have hbij : ∀ p, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p) := by
    intro p
    have hφd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p :=
      hφ.mdifferentiableAt (by simp)
    have hsrc : φ p ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]
      exact (extChartAt I x).map_target (hψt p)
    have he : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) (φ p) :=
      mdifferentiableAt_extChartAt hsrc
    have hinv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (ballChartInv L (extChartAt I x x) a) (extChartAt I x (φ p)) := by
      have : extChartAt I x (φ p) = ψ p := (extChartAt I x).right_inv (hψt p)
      rw [this]
      exact (differentiableAt_ballChartInv L _ ha.ne' p).mdifferentiableAt
    have hgd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (φ p) := hinv.comp _ he
    have hcomp := mfderiv_comp p hgd hφd
    have hid : g ∘ φ = id := funext hgφ
    rw [hid, mfderiv_id] at hcomp
    refine bijective_of_leftInverse_of_finrank_eq (V := EuclideanSpace ℝ (Fin 3)) (V' := E)
      (by rw [finrank_euclideanSpace_fin, hE])
      (G := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (φ p)) fun v => ?_
    exact (DFunLike.congr_fun hcomp v).symm
  have hφ1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I 1 φ univ :=
    (hφ.of_le (by simp)).contMDiffOn
  have hrange : Set.range φ ⊆ U := by
    rintro _ ⟨p, rfl⟩
    exact hψU p
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o (hbij 0)
    with h0 | h0
  · refine ⟨φ, hφ, hinj, fun p => ?_, hφ0, hrange⟩
    exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ hφ1 (fun q _ => hbij q) (mem_univ 0) h0 (mem_univ p)
  · have hrev : (Manifold.Orientation.euclidean 3).Preserves (-o) φ := fun p =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ hφ1 (fun q _ => hbij q) (mem_univ 0) h0 (mem_univ p)
    have hb : IsOrientedBall o (φ ∘ crossingMirror) :=
      IsOrientedBall.comp_crossingMirror ⟨hφ, hrev, hinj.injOn⟩
    refine ⟨φ ∘ crossingMirror, hb.1, hinj.comp crossingMirror.injective, hb.2.1, ?_, ?_⟩
    · rw [Function.comp_apply, map_zero, hφ0]
    · exact (Set.range_comp_subset_range _ _).trans hrange

end Skein
