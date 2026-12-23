/-
Tests for oriented 3-manifolds.
-/
import Canon.Lemmas.Manifold.DoubledPoint
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.UncountableSheets
import Canon.Lemmas.TopManifold.NonManifolds
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold3.Models.TorusBundles
import Canon.Manifold3.Oriented
import Canon.Surface.CompactConnectedOriented.Sanity
import Canon.TopManifold.Basic

/-!
# Tests for `Manifold3.Oriented`

* Examples: Euclidean 3-space, which is neither compact nor bounded; the 3-sphere, which is
  compact and connected, the source's kind; the closed unit ball, whose boundary is the unit
  sphere; the thickening `S × [0, 1]` of a compact connected oriented surface, in which string
  links live, and the cylinder `D² × [0, 1]` among them.
* Non-examples: the plane and the 2-sphere, of dimension two; Euclidean 4-space, of dimension
  four; a compact connected 3-manifold without boundary that is not orientable, the torus bundle
  of a reflection; Euclidean 3-space with the origin doubled, which is orientable and has a
  countable basis but is not Hausdorff; uncountably many copies of Euclidean 3-space.
* Properties: the orientation is the only datum; the reversed orientation gives another
  structure, and a connected oriented 3-manifold has exactly two structures; the structure is
  carried along diffeomorphisms; an oriented 3-manifold without boundary is a topological
  manifold of dimension three.
* Links: a closed oriented manifold of dimension three is an oriented 3-manifold, compact and
  without boundary.
-/

namespace Manifold3.OrientedSanity

open scoped Manifold ContDiff

/-! ### Examples -/

/-- Example.  Euclidean 3-space with its standard orientation is an oriented 3-manifold; it is
connected and not compact. -/
theorem exists_orientation_eq_euclidean :
    (∃ T : Oriented (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      T.orientation = Manifold.Orientation.euclidean 3) ∧
      ConnectedSpace (EuclideanSpace ℝ (Fin 3)) ∧ ¬ CompactSpace (EuclideanSpace ℝ (Fin 3)) :=
  ⟨⟨⟨Manifold.Orientation.euclidean 3, finrank_euclideanSpace_fin, inferInstance, inferInstance⟩,
    rfl⟩, inferInstance, not_compactSpace_iff.2 inferInstance⟩

/-- The unit sphere of `ℝ⁴` is connected. -/
theorem connectedSpace_threeSphere :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := by
  refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- Example (the source's kind).  The 3-sphere with its standard orientation is an oriented
3-manifold, compact and connected. -/
theorem exists_orientation_eq_sphereOrientation :
    (∃ T : Oriented (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1),
      T.orientation = Manifold.sphereOrientation 3) ∧
      CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) ∧
      ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
  ⟨⟨⟨Manifold.sphereOrientation 3, finrank_euclideanSpace_fin, inferInstance, inferInstance⟩,
    rfl⟩, inferInstance, connectedSpace_threeSphere⟩

/-- Example (a 3-manifold with boundary).  The closed unit ball of `ℝ³` with its standard
orientation is an oriented 3-manifold.  Its boundary is the unit sphere and its interior is the
open unit ball. -/
theorem exists_orientation_eq_closedBallOrientation :
    (∃ T : Oriented (𝓡∂ 3) (Manifold.ClosedBall 3),
      T.orientation = Manifold.ClosedBall.orientation 3) ∧
      (𝓡∂ 3).boundary (Manifold.ClosedBall 3) = {x | ‖x.val‖ = 1} ∧
      (𝓡∂ 3).interior (Manifold.ClosedBall 3) = {x | ‖x.val‖ < 1} :=
  ⟨⟨⟨Manifold.ClosedBall.orientation 3, finrank_euclideanSpace_fin, inferInstance, inferInstance⟩,
    rfl⟩, Manifold.ClosedBall.boundary_eq, Manifold.ClosedBall.interior_eq⟩

/-! ### Non-examples -/

/-- Non-example (dimension).  The plane is oriented, Hausdorff and has a countable basis, but it
is of dimension two. -/
theorem isEmpty_plane : IsEmpty (Oriented (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :=
  ⟨fun T => by
    have h := T.finrank_eq_three
    rw [finrank_euclideanSpace_fin] at h
    exact absurd h (by norm_num)⟩

/-- Non-example (dimension).  The 2-sphere is of dimension two. -/
theorem isEmpty_twoSphere :
    IsEmpty (Oriented (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)) :=
  ⟨fun T => by
    have h := T.finrank_eq_three
    rw [finrank_euclideanSpace_fin] at h
    exact absurd h (by norm_num)⟩

/-- Non-example (dimension).  Euclidean 4-space is of dimension four. -/
theorem isEmpty_fourSpace : IsEmpty (Oriented (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  ⟨fun T => by
    have h := T.finrank_eq_three
    rw [finrank_euclideanSpace_fin] at h
    exact absurd h (by norm_num)⟩

/-- Non-example (separation).  Euclidean 3-space with its origin doubled is a smooth manifold of
dimension three with a countable basis of open sets, and it is orientable, but its two origins
have no disjoint neighbourhoods: it carries no structure of an oriented 3-manifold. -/
theorem isEmpty_doubledOrigin :
    Nonempty (Manifold.Orientation (𝓡 3) (DoubledPoint (EuclideanSpace ℝ (Fin 3)) 0)) ∧
      SecondCountableTopology (DoubledPoint (EuclideanSpace ℝ (Fin 3)) 0) ∧
      IsEmpty (Oriented (𝓡 3) (DoubledPoint (EuclideanSpace ℝ (Fin 3)) 0)) :=
  ⟨DoubledPoint.nonempty_orientation (𝓡 3) (Manifold.Orientation.euclidean 3),
    DoubledPoint.secondCountableTopology,
    ⟨fun T => DoubledPoint.not_t2Space
      (fun h => not_isOpen_singleton (0 : EuclideanSpace ℝ (Fin 3)) h) T.t2Space⟩⟩

/-- Non-example (orientation).  The torus bundle over the circle whose monodromy is a reflection
is a compact connected smooth 3-manifold without boundary, Hausdorff and with a countable basis,
and it is not orientable: it carries no structure of an oriented 3-manifold. -/
theorem isEmpty_reflectionTorusBundle :
    CompactSpace ReflectionTorusBundle ∧ ConnectedSpace ReflectionTorusBundle ∧
      T2Space ReflectionTorusBundle ∧ SecondCountableTopology ReflectionTorusBundle ∧
      (𝓡∂ 3).boundary ReflectionTorusBundle = ∅ ∧
      IsEmpty (Oriented (𝓡∂ 3) ReflectionTorusBundle) :=
  ⟨ReflectionTorusBundle.compactSpace, ReflectionTorusBundle.connectedSpace,
    ReflectionTorusBundle.t2Space, ReflectionTorusBundle.secondCountableTopology,
    ReflectionTorusBundle.boundary_eq_empty,
    ⟨fun T => ReflectionTorusBundle.not_isOrientable ⟨T.orientation⟩⟩⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Non-example.  Uncountably many disjoint copies of Euclidean 3-space form an orientable
Hausdorff smooth manifold without a countable basis, and carry no structure. -/
theorem isEmpty_uncountableSheets :
    IsEmpty (Oriented 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (UncountableSheets.Sheets (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨fun T => UncountableSheets.not_secondCountableTopology T.secondCountableTopology⟩

/-- Non-example (orientation).  A manifold that is not orientable carries no structure of an
oriented 3-manifold. -/
theorem isEmpty_of_not_isOrientable [FiniteDimensional ℝ E] (h : ¬ Manifold.IsOrientableB I M) :
    IsEmpty (Oriented I M) :=
  ⟨fun T => h ⟨T.orientation⟩⟩

/-! ### Properties -/

/-- Characterisation.  A smooth manifold has the structure of an oriented 3-manifold exactly
when it is orientable, of dimension three, Hausdorff and has a countable basis of open sets. -/
theorem nonempty_iff [FiniteDimensional ℝ E] :
    Nonempty (Oriented I M) ↔
      Manifold.IsOrientableB I M ∧ Module.finrank ℝ E = 3 ∧ T2Space M ∧
        SecondCountableTopology M :=
  ⟨fun ⟨T⟩ => ⟨⟨T.orientation⟩, T.finrank_eq_three, T.t2Space, T.secondCountableTopology⟩,
    fun ⟨⟨o⟩, h1, h2, h3⟩ => ⟨⟨o, h1, h2, h3⟩⟩⟩

/-- Property.  The model vector space of an oriented 3-manifold has finite dimension. -/
theorem finiteDimensional (T : Oriented I M) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (by rw [T.finrank_eq_three]; norm_num)

/-- Property.  Two structures of an oriented 3-manifold with the same orientation are equal: the
orientation is the only datum. -/
theorem eq_iff_orientation_eq (T T' : Oriented I M) :
    T = T' ↔ T.orientation = T'.orientation :=
  ⟨fun h => h ▸ rfl, fun h => by cases T; cases T'; cases h; rfl⟩

/-- Property.  Reversing the orientation of a nonempty oriented 3-manifold gives another
structure of an oriented 3-manifold. -/
theorem exists_orientation_eq_neg [Nonempty M] (T : Oriented I M) :
    ∃ T' : Oriented I M, T'.orientation = -T.orientation ∧ T' ≠ T :=
  ⟨⟨-T.orientation, T.finrank_eq_three, T.t2Space, T.secondCountableTopology⟩, rfl,
    fun h => T.orientation.neg_ne_self (congrArg Oriented.orientation h)⟩

/-- Value.  A connected oriented 3-manifold has exactly two structures of an oriented
3-manifold: its orientation and the reversed one. -/
theorem natCard_eq_two [ConnectedSpace M] (T : Oriented I M) : Nat.card (Oriented I M) = 2 := by
  have := finiteDimensional T
  rw [← T.orientation.card_eq_two]
  exact Nat.card_congr
    { toFun := fun T' => T'.orientation
      invFun := fun o => ⟨o, T.finrank_eq_three, T.t2Space, T.secondCountableTopology⟩
      left_inv := fun T' => by cases T'; rfl
      right_inv := fun _ => rfl }

/-- Example (the thickened surface).  The product of a compact connected oriented surface with
the interval `[0, 1]`, with the product orientation, is an oriented 3-manifold; it is compact
and connected.  String links in the thickened surface are links in this 3-manifold. -/
theorem exists_thickened [FiniteDimensional ℝ E] {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (T : Surface.CompactConnectedOriented I S) :
    (∃ T' : Oriented (I.prod (𝓡∂ 1)) (S × Set.Icc (0 : ℝ) 1),
      T'.orientation = T.orientation.prod (Manifold.Orientation.icc 0 1)) ∧
      CompactSpace (S × Set.Icc (0 : ℝ) 1) ∧ ConnectedSpace (S × Set.Icc (0 : ℝ) 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := Surface.CompactConnectedOrientedSanity.thickened T
  have := Surface.CompactConnectedOrientedSanity.secondCountableTopology T
  exact ⟨⟨⟨T.orientation.prod (Manifold.Orientation.icc 0 1), h4, h3, inferInstance⟩, rfl⟩,
    h1, h2⟩

end General

/-- Example (the source's kind).  The cylinder `D² × [0, 1]`, the closed unit disc times the
interval, with the product orientation, is an oriented 3-manifold; it is compact and
connected. -/
theorem exists_cylinder :
    (∃ T : Oriented ((𝓡∂ 2).prod (𝓡∂ 1)) (Manifold.ClosedBall 2 × Set.Icc (0 : ℝ) 1),
      T.orientation =
        (Manifold.ClosedBall.orientation 2).prod (Manifold.Orientation.icc 0 1)) ∧
      CompactSpace (Manifold.ClosedBall 2 × Set.Icc (0 : ℝ) 1) ∧
      ConnectedSpace (Manifold.ClosedBall 2 × Set.Icc (0 : ℝ) 1) := by
  obtain ⟨⟨T, hT⟩, -, -⟩ :=
    Surface.CompactConnectedOrientedSanity.exists_orientation_eq_closedBallOrientation
  have h := exists_thickened T
  rw [hT] at h
  exact h

section Diffeomorph

universe u

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Property.  The structure is carried along diffeomorphisms: if `φ` is a diffeomorphism from
`M` onto an oriented 3-manifold `N`, then `M` has exactly one structure of an oriented
3-manifold for which `φ` preserves the orientation. -/
theorem existsUnique_preserves_diffeomorph (T : Oriented I N) (φ : M ≃ₘ⟮I, I⟯ N) :
    ∃! T' : Oriented I M, T'.orientation.Preserves T.orientation φ := by
  have := finiteDimensional T
  have hφ : ContMDiff I I 1 φ := φ.contMDiff.of_le (by simp)
  have hbij : ∀ x, Function.Bijective (mfderiv I I φ x) := fun x =>
    (φ.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have := T.t2Space
  have := T.secondCountableTopology
  obtain ⟨o, ho, huniq⟩ := Manifold.Orientation.existsUnique_preserves T.orientation hφ hbij
  exact ⟨⟨o, T.finrank_eq_three, φ.toHomeomorph.symm.t2Space,
    φ.toHomeomorph.secondCountableTopology⟩, ho,
    fun T' hT' => (eq_iff_orientation_eq _ _).2 (huniq _ hT')⟩

end Diffeomorph

/-- Value.  The 3-sphere has exactly two structures of an oriented 3-manifold. -/
theorem natCard_threeSphere :
    Nat.card (Oriented (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)) = 2 := by
  obtain ⟨⟨T, -⟩, -, h⟩ := exists_orientation_eq_sphereOrientation
  exact natCard_eq_two T

/-! ### Topological and closed manifolds -/

/-- Link.  An oriented 3-manifold without boundary, modelled on Euclidean 3-space, is a
topological manifold of dimension three. -/
theorem isTopologicalManifold {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (T : Oriented (𝓡 3) M) : TopManifold.IsTopologicalManifold 3 M :=
  ⟨T.secondCountableTopology, T.t2Space,
    fun x => Or.inl ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩⟩

/-- Link.  A closed oriented manifold of dimension three is an oriented 3-manifold with the same
orientation; it is compact and has no boundary. -/
theorem exists_of_closedOrientedManifold (M : BordismB.ClosedOrientedManifold 3) :
    (∃ T : Oriented (𝓡 3) M.carrier, T.orientation = M.orientation) ∧
      CompactSpace M.carrier ∧ (𝓡 3).boundary M.carrier = ∅ := by
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  exact ⟨⟨⟨M.orientation, finrank_euclideanSpace_fin, inferInstance, inferInstance⟩, rfl⟩,
    inferInstance, ModelWithCorners.Boundaryless.boundary_eq_empty⟩

end Manifold3.OrientedSanity
