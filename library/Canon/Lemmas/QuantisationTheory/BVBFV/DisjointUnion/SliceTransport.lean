/-
Products of edge forms under a change of chart at the point of collapse.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenGraph
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorSliceChange
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.EdgeTransport

/-!
# The fibre product in another chart

A change of chart at the point of collapse acts on base vectors by its differential and on the
relative positions by the change of slices.  The second differential only moves base vectors
along the fibre, which does not alter the product on a frame of the fibre, and along the radial
vectors, which the forms of the edges annihilate.

## Main definitions

* `QuantisationTheory.BVBFV.Union.sliceTransport`: the map of base points and relative positions.

## Main results

* `QuantisationTheory.BVBFV.Union.changedEdge_eq`: the form of one edge.
* `QuantisationTheory.BVBFV.Union.wedgeValue_changedEdge`: **the product.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n j : ℕ}

/-- The variation of the coordinates on the slice `ε'` at the multiple `ρ` of `v` by a variation
of relative positions. -/
def sliceVariation (ε' ρ : ℝ) (v : ConfigurationVector n j 1) :
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ConfigurationVector n j 1 :=
  ρ⁻¹ • (sliceCoordinates - (ε' • sliceHeight).smulRight v)

/-- The variation of the changed relative positions with the point of collapse. -/
def baseVariation (ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (X : EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ) (u : ConfigurationVector n j 1) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  ContinuousLinearMap.pi fun i => fderiv ℝ (fderiv ℝ ψ) X (interiorRelative ε u i.succ)

/-- The map of base points and relative positions of a change of chart. -/
def sliceTransport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (X : EuclideanSpace ℝ (Fin (n + 1))) (ε ε' : ℝ) (u : ConfigurationVector n j 1) :
    InteriorSpace n j →L[ℝ] InteriorSpace n j :=
  ((fderiv ℝ ψ X).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((sliceVariation ε' (sliceChangeScale (fderiv ℝ ψ X) ε ε' u)
        (sliceChange (fderiv ℝ ψ X) ε ε' u)).comp (baseVariation ψ X ε u)).comp
        (ContinuousLinearMap.fst ℝ _ _) +
      (sliceChangeDeriv (fderiv ℝ ψ X) ε ε' u).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The differential of a relative position at a varied point of a slice. -/
theorem interiorRelativeDeriv_sliceVariation {ε' : ℝ} (hε' : ε' * ε' = 1) (ρ : ℝ)
    (u' : ConfigurationVector n j 1) (S : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (v : Fin (j + 2)) :
    interiorRelativeDeriv v (sliceVariation ε' ρ u' S) =
      ρ⁻¹ • ((Fin.cons 0 S : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) v -
        (ε' * sliceHeight S) • interiorRelative ε' u' v) := by
  refine Fin.cases ?_ (fun v => Fin.cases ?_ (fun v => ?_) v) v
  · simp [interiorRelativeDeriv, interiorRelative]
  · ext l
    refine Fin.cases ?_ (fun l => ?_) l
    · simp [interiorRelativeDeriv, interiorRelative, sliceHeight]
      right
      linear_combination (-(S 0 0)) * hε'
    · simp [interiorRelativeDeriv, interiorRelative, sliceVariation, sliceHeight,
        sliceCoordinates, horizontalPart]
  · simp [interiorRelativeDeriv, interiorRelative, sliceVariation, sliceCoordinates, sliceHeight]

/-- A variation of the coordinates as a variation of the relative positions. -/
theorem slice_apply (θ : ConfigurationVector n j 1) (v : Fin (j + 2)) :
    (Fin.cons 0 (interiorSliceCone 0 ((0 : ℝ), θ)) :
        Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) v = interiorRelativeDeriv v θ := by
  refine Fin.cases ?_ (fun v => Fin.cases ?_ (fun v => ?_) v) v
  · simp [interiorRelativeDeriv]
  · ext l
    refine Fin.cases ?_ (fun l => ?_) l <;>
      simp [interiorRelativeDeriv, interiorSliceCone_apply, interiorSlice, interiorRelative]
  · simp [interiorRelativeDeriv, interiorSliceCone_apply, interiorSlice, interiorRelative]

/-- The changed relative positions on their slice. -/
theorem interiorRelative_sliceChange
    (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) {ε ε' : ℝ}
    (hε' : ε' * ε' = 1) {u : ConfigurationVector n j 1} (hu : sliceChangeScale A ε ε' u ≠ 0)
    (v : Fin (j + 2)) :
    interiorRelative ε' (sliceChange A ε ε' u) v =
      (sliceChangeScale A ε ε' u)⁻¹ • A (interiorRelative ε u v) := by
  obtain rfl | ⟨i, rfl⟩ := v.eq_zero_or_eq_succ
  · simp [interiorRelative]
  have h := congrFun (smul_interiorSlice_coordinates hε' (s := relativePositionsMap A
    (interiorSlice ε u)) hu) i
  simp only [Pi.smul_apply, interiorSlice, Fin.tail] at h
  rw [eq_inv_smul_iff₀ hu]
  exact h.trans (by simp [relativePositionsMap, Fin.tail])

variable {α : EuclideanSpace ℝ (Fin (n + 1)) →
  (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  (hα : ∀ w, w ≠ 0 → ∀ (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
    EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) (c : ℝ), v i = (0, c • w) → α w v = 0)

omit hα in
/-- A form annihilating the radial vectors does not see them. -/
theorem comp_eq_of_sub_radial {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}
    (hα : ∀ w, w ≠ 0 → ∀ (v : Fin m → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin m) (c : ℝ), v i = (0, c • w) → α w v = 0)
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ≠ 0)
    {T T' : W →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ z, ∃ k : ℝ, T z = T' z + (0, k • w)) :
    (α w).compContinuousLinearMap T = (α w).compContinuousLinearMap T' := by
  classical
  ext z
  choose k hk using fun i => h (z i)
  show α w (fun i => T (z i)) = α w (fun i => T' (z i))
  rw [show (fun i => T (z i)) = (fun i => T' (z i)) + fun i => (0, k i • w) from funext hk,
    ContinuousAlternatingMap.map_add_univ, Finset.sum_eq_single Finset.univ]
  · rw [Finset.piecewise_univ]
  · intro s _ hs
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra hc
      exact hs (Finset.eq_univ_iff_forall.2 (not_exists_not.1 hc))
    exact hα w hw _ i (k i) (by rw [Finset.piecewise_eq_of_notMem _ _ _ hi])
  · simp

variable {ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {X : EuclideanSpace ℝ (Fin (n + 1))} {ε ε' : ℝ} {u : ConfigurationVector n j 1}

include hα in
/-- **The form of an edge in the changed chart** is that at the changed relative positions, pulled
back by the transport. -/
theorem changedEdge_eq (hinj : Injective (fderiv ℝ ψ X)) (hε' : ε' * ε' = 1)
    (hu : sliceChangeScale (fderiv ℝ ψ X) ε ε' u ≠ 0) {a b : Fin (j + 2)}
    (hab : interiorRelative ε u a ≠ interiorRelative ε u b) :
    (α ((sliceChangeScale (fderiv ℝ ψ X) ε ε' u)⁻¹ • fderiv ℝ ψ X
        (interiorRelative ε u b - interiorRelative ε u a))).compContinuousLinearMap
        (changedEdgeDeriv ψ X (sliceChangeScale (fderiv ℝ ψ X) ε ε' u) ε u a b) =
      (interiorEdgeForm α ε' (sliceChange (fderiv ℝ ψ X) ε ε' u)
        (a, b)).2.compContinuousLinearMap (sliceTransport ψ X ε ε' u) := by
  set B := fderiv ℝ ψ X
  set ρ := sliceChangeScale B ε ε' u
  set u' := sliceChange B ε ε' u
  have hr : ∀ v, interiorRelative ε' u' v = ρ⁻¹ • B (interiorRelative ε u v) := fun v =>
    interiorRelative_sliceChange B hε' hu v
  have hW : ρ⁻¹ • B (interiorRelative ε u b - interiorRelative ε u a) =
      interiorRelative ε' u' b - interiorRelative ε' u' a := by
    rw [hr, hr, map_sub, smul_sub]
  have hW0 : ρ⁻¹ • B (interiorRelative ε u b - interiorRelative ε u a) ≠ 0 := by
    refine smul_ne_zero (inv_ne_zero hu) fun h => hab (sub_eq_zero.1 (hinj ?_)).symm
    rw [h, map_zero]
  show _ = ((α (interiorRelative ε' u' b - interiorRelative ε' u' a)).compContinuousLinearMap
    (interiorEdgeDeriv a b)).compContinuousLinearMap (sliceTransport ψ X ε ε' u)
  rw [← hW]
  refine Eq.trans ?_ (ContinuousAlternatingMap.ext fun _ => rfl :
    (α (ρ⁻¹ • B (interiorRelative ε u b - interiorRelative ε u a))).compContinuousLinearMap
        ((interiorEdgeDeriv a b).comp (sliceTransport ψ X ε ε' u)) = _)
  refine comp_eq_of_sub_radial hα hW0 fun z => ?_
  -- the variation of the changed relative positions
  set S : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    baseVariation ψ X ε u z.1 + relativePositionsMap B (interiorSliceCone 0 ((0 : ℝ), z.2))
  have hS : (sliceTransport ψ X ε ε' u z).2 = sliceVariation ε' ρ u' S := by
    simp [S, sliceTransport, sliceVariation, sliceChangeDeriv, projectiveDeriv, map_add,
      B, ρ, u']
  have hcons : ∀ v, (Fin.cons 0 S : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) v =
      fderiv ℝ (fderiv ℝ ψ) X (interiorRelative ε u v) z.1 + B (interiorRelativeDeriv v z.2) := by
    intro v
    obtain rfl | ⟨i, rfl⟩ := v.eq_zero_or_eq_succ
    · simp [interiorRelative, interiorRelativeDeriv]
    · rw [← slice_apply z.2 i.succ]
      simp [S, baseVariation, relativePositionsMap]
  refine ⟨ε' * sliceHeight S * ρ⁻¹, Prod.ext ?_ ?_⟩
  · simp [changedEdgeDeriv, sliceTransport, interiorEdgeDeriv, B]
  · simp only [Prod.snd_add, ContinuousLinearMap.comp_apply, interiorEdgeDeriv,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', sub_apply, hS,
      interiorRelativeDeriv_sliceVariation hε' ρ u', hcons, hr, changedEdgeDeriv,
      smul_apply, add_apply, ContinuousLinearMap.coe_fst', map_sub]
    module

include hα in
/-- **The product in the changed chart.** -/
theorem wedgeValue_changedEdge (hinj : Injective (fderiv ℝ ψ X)) (hε' : ε' * ε' = 1)
    (hu : sliceChangeScale (fderiv ℝ ψ X) ε ε' u ≠ 0) (es : List (Fin (j + 2) × Fin (j + 2)))
    (hes : ∀ e ∈ es, interiorRelative ε u e.1 ≠ interiorRelative ε u e.2) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue (es.map fun e => (⟨n,
        (α ((sliceChangeScale (fderiv ℝ ψ X) ε ε' u)⁻¹ • fderiv ℝ ψ X
          (interiorRelative ε u e.2 - interiorRelative ε u e.1))).compContinuousLinearMap
          (changedEdgeDeriv ψ X (sliceChangeScale (fderiv ℝ ψ X) ε ε' u) ε u e.1 e.2)⟩ :
        HomForm (InteriorSpace n j)))
        (Fin.append (fun i => ((v i, 0) : InteriorSpace n j)) fun i => (0, interiorFrame n j i)) =
      (sliceChangeDeriv (fderiv ℝ ψ X) ε ε' u).det *
        interiorFaceValue α ε' es (fun i => fderiv ℝ ψ X (v i))
          (sliceChange (fderiv ℝ ψ X) ε ε' u) := by
  set B := fderiv ℝ ψ X
  set L := sliceTransport ψ X ε ε' u
  set u' := sliceChange B ε ε' u
  set DΨ := sliceChangeDeriv B ε ε' u
  set l := es.map (interiorEdgeForm α ε' u')
  rw [show (es.map fun e => (⟨n, (α ((sliceChangeScale B ε ε' u)⁻¹ • B
      (interiorRelative ε u e.2 - interiorRelative ε u e.1))).compContinuousLinearMap
      (changedEdgeDeriv ψ X (sliceChangeScale B ε ε' u) ε u e.1 e.2)⟩ :
        HomForm (InteriorSpace n j))) = l.map (·.comp L) from by
    rw [List.map_map]
    exact List.map_congr_left fun e he => Sigma.ext rfl
      (heq_of_eq (changedEdge_eq hα hinj hε' hu (hes e he))), wedgeValue_map_comp]
  set τ : Fin q → ConfigurationVector n j 1 := fun i => (L (v i, 0)).2
  have hfr : L ∘ Fin.append (fun i => ((v i, 0) : InteriorSpace n j))
      (fun i => (0, interiorFrame n j i)) =
      Fin.append (fun i => (B (v i), τ i)) (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (ConfigurationVector n j 1) ∘ DΨ.toLinearMap ∘ coordinateBasis n j 1) := by
    rw [coordinateBasis_eq_interiorFrame]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [L, τ, sliceTransport, B, DΨ]
  rw [hfr, ← wedgeForm_apply, apply_append_eq_det_mul, interiorFaceValue,
    ← coordinateBasis_eq_interiorFrame, ← wedgeForm_apply]
  refine congrArg (_ * ·) (apply_append_congr _
    (LinearMap.range (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (ConfigurationVector n j 1))) ?_ (fun i => ⟨_, rfl⟩) fun i => ⟨τ i, ?_⟩)
  · refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
    rw [finrank_eq_card_basis (coordinateBasis n j 1), Fintype.card_fin]
  · simp

end QuantisationTheory.BVBFV.Union
