/-
Renumbering the points of a collapse in the interior.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.Reflection
import Canon.Lemmas.StatementNotions.BVBFV.LocalisedEdges

/-!
# Renumbering the points of a collapse

The limit on a cluster that collapses at an interior point is read with the first point at the
origin and on the two slices where the first coordinate of the second point is `1` or `-1`.
Renumbering the points by a permutation `p` multiplies it by `sgn p ^ (n + 1)`, the sign of the new
orientation of the relative positions.

## Main definitions

* `Supplements.swappedPositions`: the relative positions after exchanging two points.

## Main results

* `Supplements.det_swappedPositions`: the orientation.
* `Supplements.markedFace_relabel`: **the limit on a renumbered cluster.**

This file contains lemmas and auxiliary definitions only.
-/

open Function MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

variable {n j m q d : ℕ}

/-- The relative positions after exchanging the points `a` and `b`. -/
def swappedPositions (a b : Fin (j + 2)) :
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  ContinuousLinearMap.pi fun i =>
    relativePoint (Equiv.swap a b i.succ) - relativePoint (Equiv.swap a b 0)

variable {a b : Fin (j + 2)}

theorem relativePoint_zero : relativePoint (n := n) (0 : Fin (j + 2)) = 0 :=
  rfl

/-- Relative positions are determined by those of the points. -/
theorem eq_of_relativePoint {s t : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ w : Fin (j + 2), relativePoint w s = relativePoint w t) : s = t :=
  funext fun i => h i.succ

theorem relativePoint_swappedPositions (w : Fin (j + 2))
    (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    relativePoint w (swappedPositions a b s) =
      relativePoint (Equiv.swap a b w) s - relativePoint (Equiv.swap a b 0) s :=
  Fin.cases (sub_self _).symm (fun _ => rfl) w

theorem swappedPositions_involutive (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    swappedPositions a b (swappedPositions a b s) = s :=
  eq_of_relativePoint fun w => by
    simp [relativePoint_swappedPositions, relativePoint_zero]

/-- **Exchanging two points** has determinant `(-1) ^ (n + 1)` on the relative positions. -/
theorem det_swappedPositions (hab : a ≠ b) :
    LinearMap.det (swappedPositions (n := n) a b).toLinearMap = (-1) ^ (n + 1) := by
  let κ : Fin (j + 2) → ℝ := fun w => (if w = a then 1 else 0) - if w = b then 1 else 0
  let x : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (relativePoint b - relativePoint a).toLinearMap
  let y : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
    LinearMap.pi fun w => (κ w.succ - κ 0) • LinearMap.id
  have hy : ∀ w z, relativePoint w (y z) = (κ w - κ 0) • z := fun w z => by
    refine Fin.cases ?_ (fun w => rfl) w
    rw [sub_self, zero_smul]
    rfl
  have h : (swappedPositions (n := n) a b).toLinearMap = LinearMap.id + y ∘ₗ x := by
    refine LinearMap.ext fun s => eq_of_relativePoint fun w => ?_
    have hs : ∀ w, relativePoint (Equiv.swap a b w) s = relativePoint w s + κ w • x s := by
      intro w
      by_cases ha : w = a
      · subst ha
        simp [κ, x, hab]
      · by_cases hb : w = b
        · subst hb
          simp [κ, x, ha]
        · simp [κ, ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
    refine (relativePoint_swappedPositions w s).trans ?_
    rw [hs, hs, LinearMap.add_apply, LinearMap.comp_apply, map_add, hy, relativePoint_zero]
    simp only [LinearMap.id_apply, zero_apply]
    module
  have hx : LinearMap.id + x ∘ₗ y = (-1 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    show z + (relativePoint b (y z) - relativePoint a (y z)) = (-1 : ℝ) • z
    rw [hy, hy]
    simp only [κ, if_true, if_neg hab, if_neg hab.symm]
    module
  rw [h, AngularForm.det_one_add_comp_comm, hx, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_euclideanSpace_fin]

section Limit

variable {P : PolarisedManifold n} {η : P.PairForm m} {x : P.M}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}

/-- The limit form of an edge is given by any smooth extension to blown-up pairs. -/
theorem clusterEdgeLimit_eq {F : NearbyPair n → NearbyPair n [⋀^Fin m]→L[ℝ] ℝ}
    (hF : IsNearbyExtension P x η F) (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hα : IsClusterEdgeLimit η x α) {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ≠ 0) :
    α w = edgeLimitForm F (extChartAt (𝓡∂ (n + 1)) x x) w := by
  let u : ConfigurationVector n 1 1 := (fun _ => w, 0)
  have hab : interiorRelative 1 u 0 ≠ interiorRelative 1 u 2 := hw.symm
  refine eq_of_compContinuousLinearMap_eq (A := interiorEdgeDeriv (n := n) (j := 1) 0 2)
    (fun z => ⟨(z.1, (fun _ => z.2, 0)), Prod.ext rfl (sub_zero z.2)⟩) ?_
  have h := tendsto_nhds_unique (hα 1 1 u 0 2 hab) (tendsto_edge_self hF hx 1 u hab)
  have hW : interiorRelative 1 u 2 - interiorRelative 1 u 0 = w := sub_zero w
  rwa [edgeTerm, hW] at h

/-- **An edge between exchanged points.** -/
theorem comp_reflectionTransport_swappedPositions (hη : IsSmoothOnTwoPoints P η)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hα : IsClusterEdgeLimit η x α) {ε ε' : ℝ}
    (hε' : ε' * ε' = 1) {u : ConfigurationVector n j 1}
    (hu : u ∈ positionsDomain (swappedPositions a b) ε ε') {e : Fin (j + 2) × Fin (j + 2)}
    (he : e.1 ≠ e.2) :
    (edgeTerm α ε' (positionsChange (swappedPositions a b) ε ε' u) e).compContinuousLinearMap
        (reflectionTransport (swappedPositions a b) ε ε' u) =
      edgeTerm α ε u (e.map (Equiv.swap a b) (Equiv.swap a b)) := by
  obtain ⟨F, hF⟩ := hη.2 x
  have h := fun w (hw : w ≠ 0) => clusterEdgeLimit_eq hF hx hα hw
  refine comp_reflectionTransport_of_sub_eq (fun w hw z i c hz => ?_) (fun w hw c hc => ?_) hε'
    hu.2.1 hu.1 ((Equiv.injective _).ne he) fun s => ?_
  · rw [h w hw]
    exact nearbyExtension_radial_eq_zero_of_degree hF hx hw z i c hz
  · rw [h w hw, h _ (smul_ne_zero hc.ne' hw)]
    exact edgeLimitForm_smul hF hx hw hc
  · rw [relativePoint_swappedPositions, relativePoint_swappedPositions, sub_sub_sub_cancel_right]

end Limit

variable {P : PolarisedManifold n} {η : P.PairForm n} {θ : P.PairForm q} {x : P.M}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  {μ : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}

/-- **The limit on a renumbered cluster**: the point `a` becomes `p a`. -/
theorem markedFace_relabel (hη : IsSmoothOnTwoPoints P η) (hθ : IsSmoothOnTwoPoints P θ)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hα : IsClusterEdgeLimit η x α)
    (hμ : IsClusterEdgeLimit θ x μ) {L : List (Bool × (Fin (j + 2) × Fin (j + 2)))}
    (hL : ∀ e ∈ L, e.2.1 ≠ e.2.2) (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (p : Equiv.Perm (Fin (j + 2))) :
    markedFace μ α A (L.map (Prod.map id (Prod.map p p))) v =
      ((Equiv.Perm.sign p : ℤ) : ℝ) ^ (n + 1) * markedFace μ α A L v := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul p a b hab ih =>
    set L' := L.map (Prod.map id (Prod.map p p)) with hL'
    have hne : ∀ e ∈ L', e.2.1 ≠ e.2.2 := fun e he => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact p.injective.ne (hL e' he')
    have hLs : L.map (Prod.map id (Prod.map (Equiv.swap a b * p) (Equiv.swap a b * p))) =
        L'.map (Prod.map id (Prod.map (Equiv.swap a b) (Equiv.swap a b))) := by
      rw [hL', List.map_map]
      rfl
    rw [hLs, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Int.cast_mul, mul_pow,
      mul_assoc, ← ih]
    clear_value L'
    refine (integral_interiorDomain_involution (swappedPositions_involutive (a := a) (b := b))
      (fun δ _ => integrableOn_markedValue_of_limit hη hθ hx hα hμ hne A δ v)
      fun δ δ' _ hδ' u hu => ?_).trans (congrArg (· * _) ?_)
    · rw [markedValue, markedValue, det_mul_wedgeValue_eq, List.map_append, List.map_map,
        List.map_map, List.map_map]
      refine congrArg (fun l => wedgeValue (_ ++ l) _) (List.map_congr_left fun e he => ?_)
      rcases e with ⟨_ | _, e⟩
      · exact Sigma.ext rfl (heq_of_eq
          (comp_reflectionTransport_swappedPositions hη hx hα hδ' hu (hne _ he)).symm)
      · exact Sigma.ext rfl (heq_of_eq
          (comp_reflectionTransport_swappedPositions hθ hx hμ hδ' hu (hne _ he)).symm)
    · rw [det_swappedPositions hab]
      simp

end Supplements
