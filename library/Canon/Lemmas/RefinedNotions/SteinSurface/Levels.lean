/-
The levels of a function on a complex surface as oriented manifolds.
-/
import Canon.Lemmas.Manifold.Dolbeault.RealChange
import Canon.Lemmas.Manifold.OrientedLevel
import Canon.Lemmas.RefinedNotions.SteinSurface.Basic
import Canon.Lemmas.RefinedNotions.SteinSurface.Frames
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Regular levels of functions on complex surfaces

## Main results

* `RefinedNotions.exists_orientation_const`: a complex manifold has every constant orientation.
* `RefinedNotions.exists_isRegularLevel`: a level of a function without the critical points is an
  oriented three-manifold.
-/

open scoped Manifold ContDiff Topology
open Set Module Manifold3 Filter

noncomputable section

namespace RefinedNotions

/-- A complex manifold has every constant orientation: the changes of coordinates are complex linear
on the tangent spaces. -/
theorem exists_orientation_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (X : Type*) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ω X] (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ o : Manifold.Orientation 𝓘(ℝ, E) X, ∀ x, o.toFun x = w := by
  refine ⟨⟨fun _ => w, fun x₀ => ?_⟩, fun _ => rfl⟩
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, E)) x₀] with x hx
  have hx' := mem_extChartAt_source (I := 𝓘(ℂ, E)) x
  let L : E ≃ₗ[ℂ] E :=
    LinearEquiv.ofLinearMap (tangentCoordChange 𝓘(ℂ, E) x x₀ x).toLinearMap
      (tangentCoordChange 𝓘(ℂ, E) x₀ x x).toLinearMap
      (LinearMap.ext fun v =>
        (tangentCoordChange_comp ⟨⟨hx, hx'⟩, hx⟩).trans (tangentCoordChange_self hx))
      (LinearMap.ext fun v =>
        (tangentCoordChange_comp ⟨⟨hx', hx⟩, hx'⟩).trans (tangentCoordChange_self hx'))
  refine ⟨L.restrictScalars ℝ, fun v => ?_, ?_⟩
  · rw [Manifold.tangentCoordChange_real hx' hx]
    rfl
  · have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
    refine (_root_.Orientation.map_eq_iff_det_pos w (L.restrictScalars ℝ) (Fintype.card_fin _)).2 ?_
    change 0 < LinearMap.det (L.toLinearMap.restrictScalars ℝ)
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
    exact (LinearEquiv.isUnit_det' L).ne_zero

/-- **The regular part of a level** of a function on a complex surface is an oriented
three-manifold. -/
theorem exists_isRegularLevel {V : Type} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {f : V → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) (t : ℝ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o : Manifold.Orientation (𝓡 3) N) (j : N → V),
      IsRegularLevel f t o j := by
  have h4 : finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_prod, Complex.finrank_real_complex]
  obtain ⟨w, hw⟩ := exists_negative_orientation
  let U : TopologicalSpace.Opens V := ⟨_, Manifold.isOpen_setOf_surjective_mfderiv
    (I := 𝓘(ℝ, ℂ × ℂ)) (f := fun _ : Fin 1 => f) fun _ => hf⟩
  have hU : ∀ x, x ∈ U ↔ mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x ≠ 0 := fun x => by
    let L : ℂ × ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x
    refine ⟨fun hx h0 => ?_, fun hx w => ?_⟩
    · obtain ⟨v, hv⟩ := hx fun _ => 1
      exact one_ne_zero (α := ℝ) ((hv 0).symm.trans (DFunLike.congr_fun h0 v))
    · obtain ⟨v, hv⟩ := LinearMap.surjective (f := L.toLinearMap)
        (fun h0 => hx (ContinuousLinearMap.coe_injective h0)) (w 0)
      exact ⟨v, fun l => by rw [Subsingleton.elim l 0]; exact hv⟩
  obtain ⟨oU, hoU⟩ := exists_orientation_const U w
  have hval : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (Subtype.val : U → V) := contMDiff_subtype_val
  let g : U → ℝ := fun x => f x - t
  have hg : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ g := (hf.comp hval).sub contMDiff_const
  have hdg : ∀ x : U, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) g x = mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x :=
    fun x => by
    have h1 := ((hf.comp hval).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.sub
      (hasMFDerivAt_const t x)
    rw [mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp)),
      Manifold.mfderiv_opens_subtype_val] at h1
    exact h1.mfderiv.trans (sub_zero _)
  have h : Manifold.IsRegularZeroSet 𝓘(ℝ, ℂ × ℂ) 3 fun _ : Fin 1 => g := by
    refine ⟨fun _ => hg, fun x hx => BoundarylessManifold.isInteriorPoint, h4, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := x.2 w
    exact ⟨v, fun l => (DFunLike.congr_fun (hdg x) v).trans (hv l)⟩
  let _ := h.chartedSpace
  have := h.isManifold
  let c : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ := (Basis.singleton (Fin 1) ℝ).reindex
    (finCongr (finrank_self ℝ).symm)
  obtain ⟨R, hR⟩ := oU.exists_coorientation (ι := (Subtype.val : Manifold.zeroSet _ → U)) (F := g)
    c.orientation (h.contMDiff_val.of_le (by simp)) (hg.of_le (by simp))
    (fun y => y.2 0) h.injective_mfderiv_val (fun y h0 => (hU y.1).1 y.1.2
      ((hdg y.1).symm.trans h0))
    (by rw [finrank_euclideanSpace_fin, h4])
  have hd : ∀ y : Manifold.zeroSet fun _ : Fin 1 => g,
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) (Subtype.val ∘ Subtype.val) y =
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) Subtype.val y := fun y => by
    rw [mfderiv_comp y (hval.mdifferentiableAt (by simp))
      (h.contMDiff_val.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
    rfl
  refine ⟨Manifold.zeroSet fun _ : Fin 1 => g, inferInstance, inferInstance, inferInstance, R,
    Subtype.val ∘ Subtype.val, .comp .subtypeVal .subtypeVal, hval.comp h.contMDiff_val,
    fun y => hd y ▸ h.injective_mfderiv_val y, ?_, fun y b hb n hn => ?_⟩
  · ext x
    refine ⟨?_, fun hx => ⟨⟨⟨x, (hU x).2 hx.2⟩, fun _ => sub_eq_zero.2 hx.1⟩, rfl⟩⟩
    rintro ⟨y, rfl⟩
    exact ⟨sub_eq_zero.1 (y.2 0), (hU _).1 y.1.2⟩
  · rw [hd y]
    exact isPositiveFrame_of_carriesOrientation (c := c) (fun i => by simp [c]) hw
      (hoU y.1 ▸ hR y n (lt_of_lt_of_eq hn (DFunLike.congr_fun (hdg y.1) n).symm)) hb

end RefinedNotions
