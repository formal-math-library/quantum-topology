import Canon.Lemmas.Surface.CircleImmersion
import Canon.Other.Proofs.Skein.Curves

/-!
# Smooth simple diagrams as sets of points

The smooth simple closed curves of `Canon.SimpleClosedCurve` are the injective immersions of the
circle, read along `t ↦ exp (2πit)`, on surfaces with or without boundary.  So a simple closed curve
in the sense of `Surface.IsSimpleClosedCurve` is the set of points of a smooth one exactly when it
is the image of such a map, and a multicurve in the sense of `Surface.IsMulticurve` is the set of
points of a simple diagram of `Canon.SimpleDiagram` exactly when all its components are.

## Main results

* `Published3.Links.SmoothDiagram.exists_curve_iff`: smooth curves and maps of the circle.
* `Published3.Links.SmoothDiagram.exists_range_eq_iff`: the points of smooth curves.
* `Published3.Links.SmoothDiagram.exists_support_eq_iff`: the points of simple diagrams.
-/

open Function Set Topology
open scoped Manifold ContDiff Real

namespace Published3.Links.SmoothDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- Every point of the circle has the form `exp (2πit)`. -/
theorem exists_exp_eq (z : Circle) : ∃ t : ℝ, Circle.exp (2 * π * t) = z := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  exact ⟨(2 * π)⁻¹ * s, by rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']⟩

/-- A smooth simple closed curve is an injective immersion of the circle, read along
`t ↦ exp (2πit)`. -/
theorem exists_circle (γ : Canon.SimpleClosedCurve I F) :
    ∃ δ : Circle → F, (∀ t, δ (Circle.exp (2 * π * t)) = γ t) ∧ ContMDiff (𝓡 1) I ∞ δ ∧
      Injective δ ∧ ∀ z, Injective (mfderiv (𝓡 1) I δ z) := by
  have hπ : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  obtain ⟨δ, hs, hd, -, he⟩ := Surface.CircleImmersion.exists_of_periodic (I := I)
    (γ := fun s => γ ((2 * π)⁻¹ * s))
    (γ.contMDiff_toFun.comp (contDiff_const.mul contDiff_id).contMDiff)
    (fun s => by
      show γ ((2 * π)⁻¹ * (s + 2 * π)) = γ ((2 * π)⁻¹ * s)
      rw [mul_add, inv_mul_cancel₀ hπ]
      exact γ.periodic _)
    fun s => Surface.CircleImmersion.mfderiv_comp_mul_ne_zero γ.contMDiff_toFun (inv_ne_zero hπ)
      fun h => γ.immersion _ (DFunLike.congr_fun h (1 : ℝ))
  have hγ : ∀ t, δ (Circle.exp (2 * π * t)) = γ t := fun t => by
    rw [he, inv_mul_cancel_left₀ hπ]
  refine ⟨δ, hγ, hs, fun z w h => ?_, hd⟩
  obtain ⟨s, rfl⟩ := exists_exp_eq z
  obtain ⟨t, rfl⟩ := exists_exp_eq w
  obtain ⟨n, rfl⟩ := γ.injective_mod s t (by rwa [← hγ, ← hγ])
  exact Circle.exp_eq_exp.2 ⟨-n, by push_cast; ring⟩

/-- **Smooth simple closed curves** are the injective immersions of the circle, read along
`t ↦ exp (2πit)`. -/
theorem exists_curve_iff {δ : Circle → F} :
    (∃ γ : Canon.SimpleClosedCurve I F, ∀ t, δ (Circle.exp (2 * π * t)) = γ t) ↔
      ContMDiff (𝓡 1) I ∞ δ ∧ Injective δ ∧ ∀ z, Injective (mfderiv (𝓡 1) I δ z) := by
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨δ', hδ, h⟩ := exists_circle γ
    obtain rfl : δ = δ' := funext fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      rw [hγ, hδ]
    exact h
  · rintro ⟨hs, hi, hd⟩
    have hπ : 2 * π ≠ 0 := Real.two_pi_pos.ne'
    have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ (δ ∘ Circle.exp) := hs.comp contMDiff_circleExp
    refine ⟨⟨fun t => δ (Circle.exp (2 * π * t)),
      hc.comp (contDiff_const.mul contDiff_id).contMDiff, fun t => congrArg δ ?_, fun s t h => ?_,
      fun t h => ?_⟩, fun t => rfl⟩
    · rw [mul_add, mul_one, Circle.periodic_exp]
    · obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hi h)
      refine ⟨-n, mul_left_cancel₀ hπ ?_⟩
      push_cast
      linarith
    · exact Surface.CircleImmersion.mfderiv_comp_mul_ne_zero hc hπ
        (Manifold.mfderiv_comp_circleExp_ne_zero (hs.mdifferentiableAt (by simp)) (hd _))
        (ContinuousLinearMap.ext_ring h)

/-- A smooth curve has the points of the map of the circle that it runs along. -/
theorem range_eq {δ : Circle → F} {γ : Canon.SimpleClosedCurve I F}
    (h : ∀ t, δ (Circle.exp (2 * π * t)) = γ t) : range δ = γ.range := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    exact ⟨t, (h t).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, h t⟩

/-- **The points of smooth curves**: a set is the set of points of a smooth simple closed curve
exactly when it is the image of an injective immersion of the circle. -/
theorem exists_range_eq_iff {C : Set F} :
    (∃ γ : Canon.SimpleClosedCurve I F, γ.range = C) ↔ ∃ δ : Circle → F,
      (ContMDiff (𝓡 1) I ∞ δ ∧ Injective δ ∧ ∀ z, Injective (mfderiv (𝓡 1) I δ z)) ∧
        range δ = C := by
  constructor
  · rintro ⟨γ, rfl⟩
    obtain ⟨δ, hδ, h⟩ := exists_circle γ
    exact ⟨δ, h, range_eq hδ⟩
  · rintro ⟨δ, h, rfl⟩
    obtain ⟨γ, hγ⟩ := exists_curve_iff.2 h
    exact ⟨γ, (range_eq hγ).symm⟩

/-- **The points of simple diagrams**: a set is the set of points of a simple diagram exactly when
it is the union of finitely many disjoint images of injective immersions of the circle, none of
which bounds a disc. -/
theorem exists_support_eq_iff {C : Set F} :
    (∃ D : Canon.SimpleDiagram I F, D.support = C) ↔ ∃ (n : ℕ) (c : Fin n → Set F),
      (∀ i, (∃ δ : Circle → F, (ContMDiff (𝓡 1) I ∞ δ ∧ Injective δ ∧
          ∀ z, Injective (mfderiv (𝓡 1) I δ z)) ∧ range δ = c i) ∧ ¬Surface.BoundsDisk (c i)) ∧
        Pairwise (onFun Disjoint c) ∧ C = ⋃ i, c i := by
  simp only [← exists_range_eq_iff]
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨D.numComponents, fun i => (D.component i).range,
      fun i => ⟨⟨_, rfl⟩, D.not_boundsDisc i⟩, D.disjoint, rfl⟩
  · rintro ⟨n, c, hc, hd, rfl⟩
    choose γ hγ using fun i => (hc i).1
    obtain rfl : (fun i => (γ i).range) = c := funext hγ
    exact ⟨⟨n, γ, hd, fun i => (hc i).2⟩, rfl⟩

variable [T2Space F]

/-- A smooth simple closed curve is the composite of an embedding of the circle with the
parameter of the circle. -/
theorem exists_isEmbedding_circle (γ : Canon.SimpleClosedCurve I F) :
    ∃ δ : C(Circle, F), IsEmbedding δ ∧ (∀ t, δ (Circle.exp (2 * π * t)) = γ t) ∧
      range δ = γ.range := by
  obtain ⟨δ, hδ, hs, hi, -⟩ := exists_circle γ
  exact ⟨⟨δ, hs.continuous⟩, (hs.continuous.isClosedEmbedding hi).isEmbedding, hδ, range_eq hδ⟩

/-- The set of points of a smooth simple closed curve is a simple closed curve. -/
theorem isSimpleClosedCurve_range (γ : Canon.SimpleClosedCurve I F) :
    Surface.IsSimpleClosedCurve γ.range :=
  let ⟨δ, hδ, _, h⟩ := exists_isEmbedding_circle γ
  ⟨δ, hδ, h⟩

/-- The set of points of a smooth simple diagram is a multicurve. -/
theorem isMulticurve_support (D : Canon.SimpleDiagram I F) : Surface.IsMulticurve D.support :=
  ⟨D.numComponents, fun i => (D.component i).range,
    fun i => ⟨isSimpleClosedCurve_range _, D.not_boundsDisc i⟩, D.disjoint, rfl⟩

end Published3.Links.SmoothDiagram
