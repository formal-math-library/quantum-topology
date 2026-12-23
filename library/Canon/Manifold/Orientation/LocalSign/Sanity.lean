import Canon.Manifold.Orientation.LocalSign
import Canon.Lemmas.Topology.LocalDegree
import Canon.Topology.OrientationPreserving.Sanity
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.FurtherTheory.LocalSign
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Tests for the local sign of a map into an oriented manifold

A linear or affine automorphism of `ℝⁿ` has the sign of its determinant, and only that one; in
particular the affine simplex with vertices `c, c + L e₀, …, c + L eₙ₋₁` in this order has the sign
of `det L`, and a permutation of the coordinates has the sign of the permutation. A map with an
invertible derivative at a point, continuous near it, has the sign of the Jacobian; no derivative
is needed, as the cube of the line shows. The square and a constant map have no sign. In any
oriented manifold reversing the orientation changes the sign, an injective continuous map of an
open set has only one sign, and following it by a diffeomorphism which preserves orientation keeps
the sign. Any map whatever has at most one sign at a point. Continuity at the point amounts to
staying in the chart there, is automatic for maps of `ℝⁿ` to itself, and with a sign gives
continuity near the point. For maps of `ℝⁿ` to itself the sign says just whether the map preserves
or reverses orientation. The inverse of a chart has the sign by which the chart fails or not to
preserve orientation, and two simplices on the opposite sides of a common face, read through one
injective continuous map, have opposite signs.
-/

noncomputable section

namespace Manifold.LocalSignSanity

open scoped Manifold ContDiff
open Module

variable {n : ℕ}

/-- In dimension `n` there are `n` indices. -/
theorem card_index :
    Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
  Fintype.card_fin _

/-- A linear automorphism has the sign of its determinant and no other. -/
theorem linear_hasLocalSign_iff (L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (s : ℤ) :
    (Orientation.euclidean n).HasLocalSign L y s ↔
      (s = 1 ∧ 0 < LinearMap.det L.toLinearMap) ∨
        (s = -1 ∧ LinearMap.det L.toLinearMap < 0) := by
  constructor
  · rintro ⟨A, hA, hop⟩
    have hcomp := (OrientationPreservingSanity.linear_preserves_iff
      (L.trans A.symm).toLinearMap.toContinuousLinearMap y).1 hop
    have hdet : 0 < LinearMap.det A.symm.toLinearMap * LinearMap.det L.toLinearMap := by
      rw [← LinearMap.det_comp]
      exact hcomp
    have hinv : LinearMap.det A.toLinearMap * LinearMap.det A.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      simp
    rcases hA with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have hA' := ((_root_.Orientation.map_eq_iff_det_pos _ A card_index).1 h)
      exact Or.inl ⟨rfl, by nlinarith⟩
    · have hA' := ((_root_.Orientation.map_eq_neg_iff_det_neg _ A card_index).1 h)
      exact Or.inr ⟨rfl, by nlinarith⟩
  · intro h
    refine ⟨L, h.imp (fun ⟨a, b⟩ => ⟨a, (_root_.Orientation.map_eq_iff_det_pos _ L card_index).2 b⟩)
      (fun ⟨a, b⟩ => ⟨a, (_root_.Orientation.map_eq_neg_iff_det_neg _ L card_index).2 b⟩), ?_⟩
    convert isOrientationPreservingAt_id y using 1
    funext z
    exact L.symm_apply_apply z

/-- The identity has the sign `1` and not the sign `-1`. -/
theorem id_hasLocalSign (y : EuclideanSpace ℝ (Fin n)) :
    (Orientation.euclidean n).HasLocalSign (id : EuclideanSpace ℝ (Fin n) → _) y 1 ∧
      ¬ (Orientation.euclidean n).HasLocalSign (id : EuclideanSpace ℝ (Fin n) → _) y (-1) := by
  constructor
  · exact (linear_hasLocalSign_iff (LinearEquiv.refl ℝ _) y 1).2
      (Or.inl ⟨rfl, by simp⟩)
  · intro h
    rcases (linear_hasLocalSign_iff (LinearEquiv.refl ℝ _) y (-1)).1 h with ⟨h, -⟩ | ⟨-, h⟩
    · norm_num at h
    · simp at h
      linarith

/-- Reversing the orientation of the target changes the sign, in every manifold. -/
theorem hasLocalSign_neg {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Orientation I M)
    (f : EuclideanSpace ℝ (Fin n) → M) (y : EuclideanSpace ℝ (Fin n)) (s : ℤ) :
    (-o).HasLocalSign f y s ↔ o.HasLocalSign f y (-s) := by
  have hneg : (-o).toFun (f y) = -o.toFun (f y) := rfl
  have nn : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))), -(-x) = x := fun x => _root_.neg_neg x
  constructor <;> rintro ⟨A, hA, hop⟩ <;> refine ⟨A, ?_, hop⟩ <;>
    rcases hA with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inr ⟨by omega, h₂.trans hneg⟩
  · exact Or.inl ⟨by omega, h₂.trans ((congrArg (- ·) hneg).trans (nn _))⟩
  · exact Or.inr ⟨by omega, h₂.trans ((congrArg (- ·) hneg).trans (nn _)).symm⟩
  · exact Or.inl ⟨by omega, h₂.trans hneg.symm⟩

/-- In positive dimension a constant map has no sign. -/
theorem const_not_hasLocalSign (c y : EuclideanSpace ℝ (Fin (n + 1))) (s : ℤ) :
    ¬ (Orientation.euclidean (n + 1)).HasLocalSign (fun _ => c) y s := by
  rintro ⟨A, -, hop⟩
  exact OrientationPreservingSanity.const_not_preserves (A.symm c) y hop

/-- Where a map is differentiable with invertible derivative, and continuous near the point, its
sign is that of the Jacobian determinant. -/
theorem hasLocalSign_of_hasFDerivAt {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : HasFDerivAt f (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y)
    (hc : ∀ᶠ z in nhds y, ContinuousAt f z) (s : ℤ)
    (hs : s = 1 ∧ 0 < LinearMap.det L.toLinearEquiv.toLinearMap ∨
      s = -1 ∧ LinearMap.det L.toLinearEquiv.toLinearMap < 0) :
    (Orientation.euclidean n).HasLocalSign f y s := by
  refine ⟨L.toLinearEquiv, hs.imp
    (fun ⟨a, b⟩ => ⟨a, (_root_.Orientation.map_eq_iff_det_pos _ _ card_index).2 b⟩)
    (fun ⟨a, b⟩ => ⟨a, (_root_.Orientation.map_eq_neg_iff_det_neg _ _ card_index).2 b⟩), ?_⟩
  have hd : HasFDerivAt (fun z => L.symm (f z))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := by
    have h := (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp y hf
    rwa [ContinuousLinearEquiv.coe_symm_comp_coe] at h
  exact isOrientationPreservingAt_of_hasFDerivAt_id hd
    (hc.mono fun z hz => L.symm.continuous.continuousAt.comp hz)

/-- An injective continuous map of an open set into an oriented manifold has only one sign at
each point. -/
theorem hasLocalSign_unique {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
    {f : EuclideanSpace ℝ (Fin n) → M} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : Set.InjOn f U) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U)
    {s s' : ℤ} (h : o.HasLocalSign f y s) (h' : o.HasLocalSign f y s') : s = s' :=
  h.unique hU hc hi hy h'

/-- Following an injective continuous map by a diffeomorphism which preserves orientation keeps
the sign: it does not depend on the charts. -/
theorem hasLocalSign_comp_diffeomorph {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M']
    {o : Orientation (𝓡 n) M} {o' : Orientation (𝓡 n) M'}
    {f : EuclideanSpace ℝ (Fin n) → M} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : Set.InjOn f U) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U)
    (Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M') (hΦ : o.PreservesAt o' Φ (f y)) {s : ℤ}
    (h : o.HasLocalSign f y s) : o'.HasLocalSign (Φ ∘ f) y s :=
  h.comp_preservesAt hU hc hi hy (Φ.isLocalDiffeomorph (f y)) hΦ

/-- A map of `ℝⁿ` to itself which has a sign at a point is continuous there. -/
theorem continuousAt_of_hasLocalSign {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {s : ℤ}
    (h : (Orientation.euclidean n).HasLocalSign f y s) : ContinuousAt f y := by
  obtain ⟨A, -, hop⟩ := h
  simpa [Function.comp_def, chartAt_self_eq] using
    A.toContinuousLinearEquiv.continuous.continuousAt.comp hop.1

/-- An affine automorphism has the sign of the determinant of its linear part: the affine simplex
with vertices `c, c + L e₀, …, c + L eₙ₋₁` in this order is positive exactly when `det L > 0`. -/
theorem affine_hasLocalSign_iff (L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (c y : EuclideanSpace ℝ (Fin n)) (s : ℤ) :
    (Orientation.euclidean n).HasLocalSign (fun z => c + L z) y s ↔
      (s = 1 ∧ 0 < LinearMap.det L.toLinearMap) ∨
        (s = -1 ∧ LinearMap.det L.toLinearMap < 0) := by
  have hd : HasFDerivAt (fun z => c + L z)
      (L.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y :=
    (L.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
      ).hasFDerivAt.const_add c
  have hc : Continuous (fun z => c + L z) :=
    continuous_const.add L.toContinuousLinearEquiv.continuous
  have key : ∀ t : ℤ, (t = 1 ∧ 0 < LinearMap.det L.toLinearMap ∨
      t = -1 ∧ LinearMap.det L.toLinearMap < 0) →
      (Orientation.euclidean n).HasLocalSign (fun z => c + L z) y t :=
    fun t => hasLocalSign_of_hasFDerivAt L.toContinuousLinearEquiv hd
      (Filter.Eventually.of_forall fun _ => hc.continuousAt) t
  refine ⟨fun h => ?_, key s⟩
  have hu : ∀ t, (Orientation.euclidean n).HasLocalSign (fun z => c + L z) y t → s = t :=
    fun t => hasLocalSign_unique isOpen_univ hc.continuousOn
      ((add_right_injective c).comp L.injective).injOn (Set.mem_univ y) h
  rcases lt_or_gt_of_ne L.isUnit_det'.ne_zero with hn | hp
  · exact Or.inr ⟨hu _ (key (-1) (Or.inr ⟨rfl, hn⟩)), hn⟩
  · exact Or.inl ⟨hu _ (key 1 (Or.inl ⟨rfl, hp⟩)), hp⟩

/-- A permutation of the coordinates has the sign of the permutation, so exchanging two vertices
of an ordered simplex changes its sign. -/
theorem permute_hasLocalSign (σ : Equiv.Perm (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    (Orientation.euclidean n).HasLocalSign
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ) y (Equiv.Perm.sign σ : ℤ) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let L := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toLinearEquiv
  have hb : L.toLinearMap ∘ b = b ∘ σ := by
    funext i
    simp [b, L]
  have hdet : LinearMap.det L.toLinearMap = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
    have h := b.det_comp L.toLinearMap b
    rw [b.det_self, mul_one, hb, b.det.map_perm, b.det_self] at h
    rw [← h]
    simp [Units.smul_def, zsmul_eq_mul]
  refine (linear_hasLocalSign_iff L y _).2 ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [hdet, h]

/-- For maps of `ℝⁿ` to itself the sign is the usual notion: with `s` the sign of the determinant
of a linear automorphism `R`, the map `f` has the sign `s` at `y` exactly when `f` followed by `R`
preserves orientation there, that is, exactly when `f` preserves (`s = 1`) or reverses (`s = -1`)
orientation at `y`. -/
theorem hasLocalSign_iff_preserves {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} (R : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {s : ℤ} (hs : s = 1 ∧ 0 < LinearMap.det R.toLinearMap ∨
      s = -1 ∧ LinearMap.det R.toLinearMap < 0) :
    (Orientation.euclidean n).HasLocalSign f y s ↔
      IsOrientationPreservingAt (fun z => R (f z)) y := by
  constructor
  · rintro ⟨A, hA, hop⟩
    have hdet : 0 < LinearMap.det (A.trans R).toLinearMap := by
      rw [show (A.trans R).toLinearMap = R.toLinearMap ∘ₗ A.toLinearMap from rfl,
        LinearMap.det_comp]
      rcases hs with ⟨rfl, hR⟩ | ⟨rfl, hR⟩ <;> rcases hA with ⟨h₁, h⟩ | ⟨h₁, h⟩
      · exact mul_pos hR ((_root_.Orientation.map_eq_iff_det_pos _ A card_index).1 h)
      · omega
      · omega
      · exact mul_pos_of_neg_of_neg hR
          ((_root_.Orientation.map_eq_neg_iff_det_neg _ A card_index).1 h)
    exact (IsOrientationPreservingAt.comp
      (((A.trans R).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).isOrientationPreservingAt_of_det_pos hdet _) hop).congr
      (Filter.Eventually.of_forall fun z => by simp [chartAt_self_eq])
  · intro h
    have hR : LinearMap.det R.toLinearMap * LinearMap.det R.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      simp
    refine ⟨R.symm, ?_, h.congr (Filter.Eventually.of_forall fun z => by simp [chartAt_self_eq])⟩
    exact hs.imp
      (fun ⟨a, b⟩ => ⟨a, (_root_.Orientation.map_eq_iff_det_pos _ R.symm card_index).2
        (pos_of_mul_pos_right (hR.symm ▸ one_pos) b.le)⟩)
      (fun ⟨a, b⟩ => ⟨a, (_root_.Orientation.map_eq_neg_iff_det_neg _ R.symm card_index).2
        (neg_of_mul_pos_right (hR.symm ▸ one_pos) b.le)⟩)

/-- In every manifold any map has at most one sign at a point, with no condition on the map. -/
theorem hasLocalSign_unique_any {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
    {f : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)} {s s' : ℤ}
    (h : o.HasLocalSign f y s) (h' : o.HasLocalSign f y s') : s = s' :=
  FurtherTheory.hasLocalSign_unique h h'

/-- A map with a sign at a point is continuous there exactly when it stays, near the point, in the
chart at its value. -/
theorem continuousAt_iff_mem_chart {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
    {f : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)} {s : ℤ}
    (h : o.HasLocalSign f y s) :
    ContinuousAt f y ↔ ∀ᶠ z in nhds y, f z ∈ (extChartAt I (f y)).source :=
  FurtherTheory.continuousAt_iff_eventually_mem_source h

/-- Continuity at the point is the whole hypothesis of a local degree: with a sign it gives
continuity near the point and an isolated preimage of the value. -/
theorem continuous_near_of_hasLocalSign {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
    {f : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)} {s : ℤ}
    (hc : ContinuousAt f y) (h : o.HasLocalSign f y s) :
    (∀ᶠ z in nhds y, ContinuousAt f z) ∧ ∀ᶠ z in nhdsWithin y {y}ᶜ, f z ≠ f y :=
  ⟨FurtherTheory.eventually_continuousAt_of_hasLocalSign hc h,
    FurtherTheory.eventually_ne_of_hasLocalSign h⟩

/-- In a manifold without boundary the inverse of the chart at `x` has the sign `1` exactly when
the orientation at `x` is, in that chart, the standard one, and `-1` exactly when it is the
opposite one. -/
theorem chartSymm_hasLocalSign_iff {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Orientation I M) (x : M)
    (s : ℤ) :
    o.HasLocalSign (extChartAt I x).symm (extChartAt I x x) s ↔
      (s = 1 ∧ (Orientation.euclidean n).toFun (extChartAt I x x) = o.toFun x) ∨
        (s = -1 ∧ (Orientation.euclidean n).toFun (extChartAt I x x) = -o.toFun x) := by
  have hop : IsOrientationPreservingAt (fun z => (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).symm
      (extChartAt I ((extChartAt I x).symm (extChartAt I x x)) ((extChartAt I x).symm z)))
      (extChartAt I x x) := by
    refine (isOrientationPreservingAt_id _).congr ?_
    filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
    rw [extChartAt_to_inv x]
    exact ((extChartAt I x).right_inv hz).symm
  have key : ∀ t : ℤ, ((t = 1 ∧ (Orientation.euclidean n).toFun (extChartAt I x x) = o.toFun x) ∨
      (t = -1 ∧ (Orientation.euclidean n).toFun (extChartAt I x x) = -o.toFun x)) →
      o.HasLocalSign (extChartAt I x).symm (extChartAt I x x) t := by
    intro t ht
    refine ⟨LinearEquiv.refl ℝ _, ?_, hop⟩
    rw [_root_.Orientation.map_refl, extChartAt_to_inv x]
    exact ht
  refine ⟨fun h => ?_, key s⟩
  have hor : ∀ u v : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))), u = v ∨ u = -v :=
    fun u v => _root_.Orientation.eq_or_eq_neg u v card_index
  rcases hor ((Orientation.euclidean n).toFun (extChartAt I x x)) (o.toFun x) with e | e
  · exact Or.inl ⟨hasLocalSign_unique_any h (key 1 (Or.inl ⟨rfl, e⟩)), e⟩
  · exact Or.inr ⟨hasLocalSign_unique_any h (key (-1) (Or.inr ⟨rfl, e⟩)), e⟩

/-- The property of a common face: if two affine simplices have the vertices other than their
apexes in common, in the same order, and the second apex lies beyond that face of the first (in
the coordinates `a` of the first its weight `1 - ∑ aᵢ` at the first apex is negative), then, read
through one injective continuous map of a connected open set into an oriented manifold, they have
opposite signs. -/
theorem adjacent_simplices_hasLocalSign (hn : 2 ≤ n) {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
    {f : EuclideanSpace ℝ (Fin n) → M} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hc : ContinuousOn f U) (hi : Set.InjOn f U)
    (L L' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (c c' : EuclideanSpace ℝ (Fin n))
    (hface : ∀ i, c + L (EuclideanSpace.single i 1) = c' + L' (EuclideanSpace.single i 1))
    (hside : 1 < ∑ i, L.symm (c' - c) i) {y y' : EuclideanSpace ℝ (Fin n)}
    (hy : L y + c ∈ U) (hy' : L' y' + c' ∈ U) {s s' : ℤ}
    (h : o.HasLocalSign (fun z => f (L z + c)) y s)
    (h' : o.HasLocalSign (fun z => f (L' z + c')) y' s') : s' = -s := by
  obtain ⟨t, ht⟩ := Orientation.exists_hasLocalSign hn o hU hc hi hy
  have ht' : o.HasLocalSign f (L' y' + c') t :=
    ht.of_isPreconnected hn hU hc hi hUc subset_rfl hy hy'
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let a : Fin n → ℝ := fun i => L.symm (c' - c) i
  have hK : LinearMap.det (L.symm.toLinearMap ∘ₗ L'.toLinearMap) = 1 - ∑ i, a i := by
    rw [← LinearMap.det_toMatrix b]
    have hM : LinearMap.toMatrix b b (L.symm.toLinearMap ∘ₗ L'.toLinearMap) =
        1 + Matrix.replicateCol Unit (-a) * Matrix.replicateRow Unit (fun _ => (1 : ℝ)) := by
      ext i j
      have e : L' (EuclideanSpace.single j 1) = L (EuclideanSpace.single j 1) - (c' - c) := by
        linear_combination (norm := module) -(1 : ℝ) • hface j
      simp [LinearMap.toMatrix_apply, b, e, a, Matrix.one_apply, Matrix.mul_apply,
        sub_eq_add_neg]
    rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, sub_eq_add_neg]
  have hneg : LinearMap.det L.toLinearMap * LinearMap.det L'.toLinearMap < 0 := by
    rw [LinearMap.det_comp] at hK
    have hinv : LinearMap.det L.toLinearMap * LinearMap.det L.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      simp
    have ha : 1 - ∑ i, a i < 0 := sub_neg.2 hside
    calc LinearMap.det L.toLinearMap * LinearMap.det L'.toLinearMap
        = LinearMap.det L.toLinearMap ^ 2 * (1 - ∑ i, a i) := by
          rw [← hK]
          linear_combination -(LinearMap.det L.toLinearMap * LinearMap.det L'.toLinearMap) * hinv
      _ < 0 := mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero L.isUnit_det'.ne_zero) ha
  rcases lt_or_gt_of_ne L.isUnit_det'.ne_zero with hd | hd
  · have hd' : 0 < LinearMap.det L'.toLinearMap := pos_of_mul_neg_right hneg hd.le
    rw [hasLocalSign_unique_any h (ht.comp_linear_add L.toContinuousLinearEquiv c
        (Or.inr ⟨rfl, hd⟩)),
      hasLocalSign_unique_any h' (ht'.comp_linear_add L'.toContinuousLinearEquiv c'
        (Or.inl ⟨rfl, hd'⟩))]
    ring
  · have hd' : LinearMap.det L'.toLinearMap < 0 := neg_of_mul_neg_right hneg hd.le
    rw [hasLocalSign_unique_any h (ht.comp_linear_add L.toContinuousLinearEquiv c
        (Or.inl ⟨rfl, hd⟩)),
      hasLocalSign_unique_any h' (ht'.comp_linear_add L'.toContinuousLinearEquiv c'
        (Or.inr ⟨rfl, hd'⟩))]
    ring

/-- The line as the Euclidean space of dimension one. -/
def lineEquiv : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm

/-- The cube of the line has the sign `1` at the origin, although its derivative vanishes
there. -/
theorem cube_hasLocalSign : (Orientation.euclidean 1).HasLocalSign
    (lineEquiv ∘ (fun x => x ^ 3) ∘ lineEquiv.symm) (lineEquiv 0) 1 :=
  ⟨LinearEquiv.refl ℝ _,
    Or.inl ⟨rfl, by rw [_root_.Orientation.map_refl]; rfl⟩,
    OrientationPreservingSanity.cube_preserves.conj lineEquiv⟩

/-- The square of the line, which folds at the origin, has no sign there. -/
theorem sq_not_hasLocalSign (s : ℤ) : ¬ (Orientation.euclidean 1).HasLocalSign
    (lineEquiv ∘ (fun x => x ^ 2) ∘ lineEquiv.symm) (lineEquiv 0) s := by
  rintro ⟨A, -, hop⟩
  let c : ℝ := lineEquiv.symm (A.symm (lineEquiv 1))
  have e : ∀ x : ℝ, lineEquiv.symm (A.symm (lineEquiv x)) = x * c := fun x => by
    have : lineEquiv x = x • lineEquiv 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, smul_eq_mul]
  have h := hop.conj lineEquiv.symm
  rw [lineEquiv.symm_apply_apply] at h
  obtain ⟨ε, hε, -, hpos⟩ := isOrientationPreservingAt_real_iff.1
    (h.congr (g' := fun x : ℝ => x ^ 2 * c) (Filter.Eventually.of_forall fun x => by
      simpa [chartAt_self_eq] using e (x ^ 2)))
  have h1 := hpos (ε / 2) ⟨by simp [abs_of_pos hε, hε], (half_pos hε).ne'⟩
  have h2 := hpos (-(ε / 2)) ⟨by simp [abs_of_pos hε, hε], (neg_neg_of_pos (half_pos hε)).ne⟩
  simp only [sub_zero] at h1 h2
  nlinarith [h1, h2]

end Manifold.LocalSignSanity

end
