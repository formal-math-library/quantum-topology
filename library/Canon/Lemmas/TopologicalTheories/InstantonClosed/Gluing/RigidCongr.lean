/-
The count of rigid solutions depends on the gradients at connections alone.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSignTransport
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RigidCount
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy

/-!
# Congruence of signs and counts

Signs of paths depend on the operators at smooth pairs alone.  The field of a path of frames and
a path of gradients and its linearisation at connections depend on the gradients at connections
alone, so do the rigid solutions, their signs and their map of the complex.

* `FarTopology.InstantonClosed.IsPathSign.congr`: signs of paths.
* `FarTopology.InstantonClosed.rigidMap_congr`: the map of the complex.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {L L' : ℝ → Pair M → Pair M} {b fα fβ : Border (PairPath M) (PairPath M)} {s : ℤ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Operators that agree on smooth pairs have deformed operators that agree on smooth paths. -/
theorem pathOperator_congr (h : ∀ t v, IsSmoothPair v → L t v = L' t v) (r : ℝ → ℝ)
    {u : PairPath M} (hu : u ∈ smoothPaths M) : pathOperator L r u = pathOperator L' r u := by
  funext t
  simp only [pathOperator, deformedOperator, h t _ (isSmoothPair_slice hu t),
    h t _ (isSmoothPair_pairI (isSmoothPair_slice hu t))]

/-- Operators that agree on smooth pairs have the same framings. -/
theorem IsPathFraming.congr (h : ∀ t v, IsSmoothPair v → L t v = L' t v)
    (hb : IsPathFraming e L b) : IsPathFraming e L' b :=
  ⟨hb.1, (FloerAnalysis.Orientation.isFraming_congr (fun _ hu =>
    pathOperator_congr h _ (orientationSubmodule_le_smoothPaths hu)) b).1 hb.2⟩

/-- **Operators that agree on smooth pairs have the same signs.** -/
theorem IsPathSign.congr (h : ∀ t v, IsSmoothPair v → L t v = L' t v)
    (hs : IsPathSign e L b fα fβ s) : IsPathSign e L' b fα fβ s := by
  obtain ⟨c, ⟨k, l, ψ, Q, N, hc, hI, hfr⟩, R, hR⟩ := hs
  refine ⟨c, ⟨k, l, ψ, Q, N, hc, hI, (FloerAnalysis.Orientation.isFraming_congr (fun _ hu =>
    pathOperator_congr h _ (orientationSubmodule_le_smoothPaths hu)) c).1 hfr⟩, R,
    fun p hp q hq => FloerAnalysis.Orientation.transportSign_congr (fun _ _ _ hu => ?_)
      (hR p hp q hq)⟩
  exact pathOperator_congr (fun t v hv => h _ v hv) _ (orientationSubmodule_le_smoothPaths hu)

variable {F : ℝ → OrientedFrame o} {G G' : ℝ → Form M → Form M}
  (h : ∀ t A, IsConnection A → G t A = G' t A)
include h

/-- The gradient moved to the frames depends on the gradients at connections alone. -/
theorem pathGradient_congr_isConnection (t : ℝ) {A : Form M} (hA : IsConnection A) :
    pathGradient e F G t A = pathGradient e F G' t A := by
  rw [pathGradient, pathGradient, h t]
  rw [inv_transition]
  exact isConnection_matForm _ _ hA

/-- At connections the field depends on the gradients at connections alone. -/
theorem pathField_congr_isConnection (t : ℝ) {A : Form M} (hA : IsConnection A) :
    pathField e F G t A = pathField e F G' t A := by
  rw [pathField, pathField, pathGradient_congr_isConnection h t hA]

/-- At connections and smooth pairs the linearised operator depends on the gradients at
connections alone. -/
theorem pathOperatorAt_congr_isConnection (t : ℝ) {A : Form M} (hA : IsConnection A) (v : Pair M)
    (hv : IsSmoothPair v) : pathOperatorAt e F G t A v = pathOperatorAt e F G' t A v := by
  simp only [pathOperatorAt, fun s : ℝ =>
    pathGradient_congr_isConnection (e := e) (F := F) h t (hA.add (hv.2.2.smul s))]

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  (d : OrientationData P π)

/-- The rigid solutions depend on the gradients at connections alone. -/
theorem rigidSolutions_congr (a z : IrreducibleCriticalClass P π) :
    rigidSolutions F G d a z = rigidSolutions F G' d a z := by
  ext A
  refine exists_congr fun g => and_congr_right fun _ => ?_
  have hfield : IsPathSolution e F G (d.rep a) (gaugeTransform e g (d.rep z)) A ↔
      IsPathSolution e F G' (d.rep a) (gaugeTransform e g (d.rep z)) A := by
    refine and_congr_right fun hA => and_congr_right fun _ => and_congr_left fun _ => ?_
    exact forall_congr' fun t => by rw [pathField_congr_isConnection h t (hA t)]
  have hlin : IsPathSolution e F G (d.rep a) (gaugeTransform e g (d.rep z)) A → ∀ u ∈ sections e,
      pathLinearization e F G A u = pathLinearization e F G' A u := fun hA u hu => by
    funext t
    rw [pathLinearization, pathLinearization, pathOperatorAt_congr_isConnection h t (hA.1 t) _
      (isSmoothPair_slice (u := u) ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩ t)]
  constructor
  · rintro ⟨hA, hinj⟩
    exact ⟨hfield.1 hA, fun u hu h0 => hinj u hu (hlin hA u hu ▸ h0)⟩
  · rintro ⟨hA, hinj⟩
    exact ⟨hfield.2 hA, fun u hu h0 => hinj u hu ((hlin (hfield.2 hA) u hu).symm ▸ h0)⟩

/-- The signs of rigid solutions depend on the gradients at connections alone. -/
theorem IsRigidSign.congr {a z : IrreducibleCriticalClass P π} {A : ℝ → Form M}
    (hs : IsRigidSign F G d a z A s) : IsRigidSign F G' d a z A s := by
  obtain ⟨hA, g, hg, hsol, bA, hm, hn, hb, hsign⟩ := hs
  have hop : ∀ t v, IsSmoothPair v →
      pathOperatorAt e F G t (A t) v = pathOperatorAt e F G' t (A t) v := fun t v hv =>
    pathOperatorAt_congr_isConnection h t (hsol.1 t) v hv
  refine ⟨rigidSolutions_congr h d a z ▸ hA, g, hg, ⟨hsol.1, hsol.2.1, fun t i x => ?_,
    hsol.2.2.2⟩, bA, hm, hn, hb.congr hop, hsign.congr hop⟩
  rw [← pathField_congr_isConnection h t (hsol.1 t)]
  exact hsol.2.2.1 t i x

/-- **The map of the complex depends on the gradients at connections alone.** -/
theorem rigidMap_congr : rigidMap F G d = rigidMap F G' d := by
  refine congrArg matrixMap (funext fun a => funext fun z => ?_)
  have hsign : IsRigidSign F G d a z = IsRigidSign F G' d a z := funext fun A => funext fun σ =>
    propext ⟨fun hs => IsRigidSign.congr h d hs,
      fun hs => IsRigidSign.congr (fun t B hB => (h t B hB).symm) d hs⟩
  rw [rigidSolutions_congr h d a z, hsign]

end FarTopology.InstantonClosed

end
