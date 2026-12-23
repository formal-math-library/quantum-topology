/-
The closed upper half-space of `ℝⁿ` cut out by the last coordinate, and its interior.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# The closed upper half-space and its interior

The closed upper half-space `Hⁿ` of `ℝⁿ` consists of the points whose last coordinate is
nonnegative; for `n = 0` it is all of `ℝ⁰`.  The points whose last coordinate is positive form an
open subset of `ℝⁿ`, so a point with a chart into `Hⁿ` that sends it to such a point has a
neighbourhood homeomorphic to an open subset of `ℝⁿ`, and conversely.

## Main results

* `TopManifold.upperHalfSpaceInteriorChart`: the inclusion of the open upper half-space into
  `ℝⁿ`, as an open partial homeomorphism defined on the closed upper half-space.
* `TopManifold.exists_upperHalfSpace_chart_iff`: a point has a chart into `Hⁿ` that sends it into
  the open half-space exactly when it has a chart into `ℝⁿ`.
* `TopManifold.closedUpperHalfSpaceOneHomeomorph`: in dimension `1` the half-space is Mathlib's
  `EuclideanHalfSpace 1`.
-/

open Set Topology Metric

namespace TopManifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- The closed upper half-space `Hⁿ` of `ℝⁿ`: the points whose last coordinate is nonnegative;
for `n = 0` it is all of `ℝ⁰`.  This is the model space in the charts of
`TopManifold.IsClosedManifold`. -/
abbrev ClosedUpperHalfSpace (n : ℕ) : Type :=
  {y : EuclideanSpace ℝ (Fin n) // ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ y i}

/-- The open upper half-space of `ℝⁿ`, the points whose last coordinate is positive, is open. -/
theorem isOpen_openUpperHalfSpace (n : ℕ) :
    IsOpen {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < z i} := by
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt continuous_const (EuclideanSpace.proj i).continuous

/-- The inclusion of the open upper half-space into `ℝⁿ`, as an open partial homeomorphism from
the closed upper half-space to `ℝⁿ`: its domain is the set of the points of the closed
half-space whose last coordinate is positive, and its image is the open upper half-space. -/
noncomputable def upperHalfSpaceInteriorChart (n : ℕ) :
    OpenPartialHomeomorph (ClosedUpperHalfSpace n) (EuclideanSpace ℝ (Fin n)) where
  toFun y := y.1
  invFun z := if h : ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ z i then ⟨z, h⟩ else
    ⟨0, fun _ _ => le_rfl⟩
  source := {y | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < y.1 i}
  target := {z | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < z i}
  map_source' _ hy := hy
  map_target' z hz := by
    have h : ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ z i := fun i hi => (hz i hi).le
    rw [dif_pos h]
    exact hz
  left_inv' y _ := by
    simp only [dif_pos y.2]
  right_inv' z hz := by
    have h : ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ z i := fun i hi => (hz i hi).le
    simp only [dif_pos h]
  open_source := (isOpen_openUpperHalfSpace n).preimage continuous_subtype_val
  open_target := isOpen_openUpperHalfSpace n
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun z : {z : EuclideanSpace ℝ (Fin n) |
      ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < z i} =>
        (⟨z.1, fun i hi => (z.2 i hi).le⟩ : ClosedUpperHalfSpace n)) ?_ fun z => ?_
    · exact Continuous.subtype_mk continuous_subtype_val _
    · have h : ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ z.1 i := fun i hi => (z.2 i hi).le
      simp only [Set.domRestrict_apply, dif_pos h]

/-- A point has a chart into the closed upper half-space that sends it into the open half-space
exactly when it lies in the domain of an open partial homeomorphism to `ℝⁿ`: interior points of
a manifold with boundary are the points with a neighbourhood homeomorphic to an open subset of
`ℝⁿ`. -/
theorem exists_upperHalfSpace_chart_iff {x : X} :
    (∃ Φ : OpenPartialHomeomorph X (ClosedUpperHalfSpace n),
        x ∈ Φ.source ∧ ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < (Φ x).1 i) ↔
      ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source := by
  constructor
  · rintro ⟨Φ, hx, hpos⟩
    refine ⟨Φ.trans (upperHalfSpaceInteriorChart n), ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, hpos⟩
  · rintro ⟨Ψ, hx⟩
    -- shrink `ℝⁿ` into a ball of the open upper half-space
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ => (1 : ℝ)
    have hc : c ∈ {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < z i} :=
      fun _ _ => one_pos
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_openUpperHalfSpace n) c hc
    have hmem : ∀ z : EuclideanSpace ℝ (Fin n), OpenPartialHomeomorph.univBall c ε z ∈
        {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < z i} := fun z =>
      hball ((OpenPartialHomeomorph.univBall_target c hε) ▸
        (OpenPartialHomeomorph.univBall c ε).map_source
          ((OpenPartialHomeomorph.univBall_source c ε).symm ▸ mem_univ z))
    refine ⟨(Ψ.trans (OpenPartialHomeomorph.univBall c ε)).trans
      (upperHalfSpaceInteriorChart n).symm, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
      refine ⟨⟨hx, ?_⟩, ?_⟩
      · rw [mem_preimage, OpenPartialHomeomorph.univBall_source]
        exact mem_univ _
      · exact hmem (Ψ x)
    · have h := (upperHalfSpaceInteriorChart n).map_target (hmem (Ψ x))
      exact h

/-- In dimension `1` the closed upper half-space is Mathlib's half-space `EuclideanHalfSpace 1`,
which is cut out by the coordinate of index `0`: the only coordinate is the last one. -/
noncomputable def closedUpperHalfSpaceOneHomeomorph :
    EuclideanHalfSpace 1 ≃ₜ ClosedUpperHalfSpace 1 :=
  (Homeomorph.refl (EuclideanSpace ℝ (Fin 1))).subtype fun y =>
    ⟨fun h i _ => by rw [Subsingleton.elim i 0]; exact h, fun h => h 0 rfl⟩

end TopManifold
