import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Closed oriented smooth manifolds

The bundled type of closed oriented smooth `d`-manifolds, with the empty manifold, disjoint union
and reversal of orientation, and the orientation of a disjoint union of two oriented manifolds on
any model with corners.

## Main definitions

* `Port.ManifoldOrientation.sum o o'`: the orientation of a disjoint union;
* `Port.ClosedOrientedManifold d`: closed oriented smooth `d`-manifolds, with `empty`,
  `disjointUnion` and `reverse`.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology ContDiff

namespace Port

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold I 1 M'] in
theorem differential_inl (x : M) :
    differential I I (@Sum.inl M M') x = ContinuousLinearMap.id ℝ E :=
  mfderiv_sumInl (q := x) (p := Sum.inl x)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold I 1 M'] in
theorem differential_inr (x : M') :
    differential I I (@Sum.inr M M') x = ContinuousLinearMap.id ℝ E :=
  mfderiv_sumInr (q' := x)

namespace ManifoldOrientation

/-- The orientation of a disjoint union given by orientations of the two parts.
-/
def sum (o : ManifoldOrientation I M) (o' : ManifoldOrientation I M') :
    ManifoldOrientation I (M ⊕ M') where
  orient := Sum.elim o.orient o'.orient
  eventually_preserves := by
    rintro (x | x)
    · refine o.eventually_preserves_of_map (Sum.elim o.orient o'.orient)
        ContMDiff.inl.contMDiffAt
        (Topology.IsOpenEmbedding.inl.isOpenMap.nhds_le x) (Eventually.of_forall fun y => ?_)
      rw [differential_inl]
      exact preservesOrientation_id _
    · refine o'.eventually_preserves_of_map (Sum.elim o.orient o'.orient)
        ContMDiff.inr.contMDiffAt
        (Topology.IsOpenEmbedding.inr.isOpenMap.nhds_le x) (Eventually.of_forall fun y => ?_)
      rw [differential_inr]
      exact preservesOrientation_id _

@[simp]
theorem sum_orient_inl (o : ManifoldOrientation I M) (o' : ManifoldOrientation I M') (x : M) :
    (o.sum o').orient (Sum.inl x) = o.orient x := rfl

@[simp]
theorem sum_orient_inr (o : ManifoldOrientation I M) (o' : ManifoldOrientation I M') (x : M') :
    (o.sum o').orient (Sum.inr x) = o'.orient x := rfl

theorem isOrientationPreserving_inl (o : ManifoldOrientation I M)
    (o' : ManifoldOrientation I M') :
    IsOrientationPreserving o (o.sum o') (Sum.inl : M → M ⊕ M') := fun x => by
  rw [differential_inl]
  exact preservesOrientation_id _

theorem isOrientationPreserving_inr (o : ManifoldOrientation I M)
    (o' : ManifoldOrientation I M') :
    IsOrientationPreserving o' (o.sum o') (Sum.inr : M' → M ⊕ M') := fun x => by
  rw [differential_inr]
  exact preservesOrientation_id _

theorem neg_sum (o : ManifoldOrientation I M) (o' : ManifoldOrientation I M') :
    -o.sum o' = (-o).sum (-o') := by
  ext1
  funext x
  cases x <;> rfl

/-- An empty manifold has exactly one orientation. -/
instance [IsEmpty M] : Unique (ManifoldOrientation I M) where
  default := { orient := isEmptyElim, eventually_preserves := isEmptyElim }
  uniq _ := ManifoldOrientation.ext (funext isEmptyElim)

end ManifoldOrientation

end Sum

/-- A closed oriented smooth manifold of dimension `d`: a compact Hausdorff smooth manifold
without boundary, modelled on `ℝ ^ d`, with an orientation. The empty manifold is allowed, in
every dimension.

-/
structure ClosedOrientedManifold (d : ℕ) : Type 1 where
  /-- The underlying type. -/
  carrier : Type
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The atlas of charts into Euclidean space. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin d)) carrier]
  /-- The atlas is smooth. -/
  [isManifold : IsManifold (𝓡 d) ∞ carrier]
  /-- The manifold is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- The manifold is compact. -/
  [compactSpace : CompactSpace carrier]
  /-- The orientation. -/
  orientation : ManifoldOrientation (𝓡 d) carrier

namespace ClosedOrientedManifold

variable {d : ℕ}

instance (X : ClosedOrientedManifold d) : TopologicalSpace X.carrier := X.topologicalSpace

instance (X : ClosedOrientedManifold d) : ChartedSpace (EuclideanSpace ℝ (Fin d)) X.carrier :=
  X.chartedSpace

instance (X : ClosedOrientedManifold d) : IsManifold (𝓡 d) ∞ X.carrier := X.isManifold

instance (X : ClosedOrientedManifold d) : T2Space X.carrier := X.t2Space

instance (X : ClosedOrientedManifold d) : CompactSpace X.carrier := X.compactSpace

instance (X : ClosedOrientedManifold d) : SecondCountableTopology X.carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) X.carrier

variable (d) in
/-- The empty manifold, as a closed oriented manifold of dimension `d`.
-/
def empty : ClosedOrientedManifold d :=
  letI : TopologicalSpace Empty := ⊥
  letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) Empty := ChartedSpace.empty _ Empty
  haveI : IsManifold (𝓡 d) ∞ Empty := { compatible := fun he _ => False.elim he }
  { carrier := Empty, orientation := default }

instance : IsEmpty (empty d).carrier := Empty.instIsEmpty

/-- The disjoint union of two closed oriented manifolds.
-/
@[reducible]
def disjointUnion (X Y : ClosedOrientedManifold d) : ClosedOrientedManifold d where
  carrier := X.carrier ⊕ Y.carrier
  orientation := X.orientation.sum Y.orientation

/-- The same manifold with the opposite orientation.
-/
@[reducible]
def reverse (X : ClosedOrientedManifold d) : ClosedOrientedManifold d where
  carrier := X.carrier
  orientation := -X.orientation

@[simp]
theorem reverse_reverse (X : ClosedOrientedManifold d) : X.reverse.reverse = X := by
  obtain ⟨M, o⟩ := X
  simp [reverse]

end ClosedOrientedManifold

end Port
