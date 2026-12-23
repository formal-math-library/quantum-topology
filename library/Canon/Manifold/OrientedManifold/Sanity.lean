import Canon.Manifold.OrientedManifold
import Canon.Manifold.Orientation.Sanity
import Canon.Manifold.Orientation.Pullback.Sanity
import Canon.Manifold.Orientation.Interval.Sanity
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Bordism.Basic
import Canon.Published2.ProjectiveSpace.Orientation.Sanity
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Tests for oriented manifolds

Examples (Euclidean space, spheres, a segment, open subsets and closed oriented manifolds), the
two orientations of a connected manifold, the Möbius strip, which is not the underlying manifold of
any oriented manifold, and the smoothness of the changes of charts.
-/

noncomputable section

namespace Manifold

namespace OrientedManifold

open scoped Manifold Topology ContDiff
open Module

section General

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The same manifold with the opposite orientation. -/
def reverse (M : OrientedManifold.{v} I) : OrientedManifold.{v} I :=
  { M with orientation := -M.orientation }

/-- Property. Reversing the orientation twice gives the oriented manifold back. -/
theorem reverse_reverse (M : OrientedManifold.{v} I) : reverse (reverse M) = M := by
  obtain ⟨X, o⟩ := M
  exact congrArg (fun o' => (⟨X, o'⟩ : OrientedManifold I)) o.neg_neg_self

/-- Property. The orientation is a datum: a nonempty oriented manifold and the same manifold
with the opposite orientation are different oriented manifolds. -/
theorem reverse_ne (M : OrientedManifold.{v} I) [Nonempty M.carrier] : reverse M ≠ M := by
  obtain ⟨X, o⟩ := M
  intro h
  simp only [reverse, mk.injEq, heq_eq_eq, true_and] at h
  exact o.neg_ne_self h

/-- An open subset of an oriented manifold, with the restricted orientation. -/
def restrict (M : OrientedManifold.{v} I) (U : TopologicalSpace.Opens M.carrier) :
    OrientedManifold.{v} I :=
  ⟨U, M.orientation.restrictOpens U⟩

/-- Example (submanifold of codimension zero). The inclusion of an open subset with the
restricted orientation preserves orientation. -/
theorem restrict_preserves (M : OrientedManifold.{v} I) (U : TopologicalSpace.Opens M.carrier) :
    (restrict M U).orientation.Preserves M.orientation (Subtype.val : U → M.carrier) :=
  M.orientation.restrictOpens_preserves U

/-- Value. The restricted orientation is the only orientation of the open subset for which the
inclusion preserves orientation. -/
theorem eq_restrict_of_preserves (M : OrientedManifold.{v} I)
    (U : TopologicalSpace.Opens M.carrier) (o : Orientation I U)
    (h : o.Preserves M.orientation (Subtype.val : U → M.carrier)) :
    (⟨U, o⟩ : OrientedManifold.{v} I) = restrict M U := by
  rw [Orientation.eq_restrictOpens_of_preserves h]
  rfl

/-- Value. On a connected manifold an orientation is the chosen one or its opposite: there are
exactly two oriented manifolds with a given connected underlying manifold, and they are opposite
to each other. -/
theorem mk_eq_or_eq_reverse (M : OrientedManifold.{v} I)
    [PreconnectedSpace M.carrier] (o : Orientation I M.carrier) :
    (⟨M.carrier, o⟩ : OrientedManifold.{v} I) = M ∨ ⟨M.carrier, o⟩ = reverse M := by
  rcases o.eq_or_eq_neg_of_preconnectedSpace M.orientation with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (by rw [h]; rfl)

/-- Value. A connected nonempty oriented manifold has exactly two orientations. -/
theorem card_orientation (M : OrientedManifold.{v} I)
    [ConnectedSpace M.carrier] : Nat.card (Orientation I M.carrier) = 2 :=
  M.orientation.card_eq_two

/-- Property. The underlying manifold of an oriented manifold is orientable. -/
theorem isOrientable (M : OrientedManifold.{v} I) : IsOrientableB I M.carrier :=
  ⟨M.orientation⟩

/-- Property (structure group). Near each point the preferred chart preserves orientation, from
the chosen orientation to a constant orientation of the model vector space, so that the
derivatives of the changes of coordinates between such charts preserve that orientation. -/
theorem eventually_preservesAt_extChartAt (M : OrientedManifold.{v} I) (x₀ : M.carrier) :
    ∀ᶠ x in 𝓝 x₀, M.orientation.PreservesAt
      (Orientation.ofModel 𝓘(ℝ, E) (M.orientation.toFun x₀)) (extChartAt I x₀) x :=
  M.orientation.eventually_preservesAt_extChartAt x₀

end General

section Examples

/-- Example. Euclidean space `ℝⁿ` with its standard orientation. -/
def euclidean (n : ℕ) : OrientedManifold (𝓡 n) :=
  ⟨EuclideanSpace ℝ (Fin n), Orientation.euclidean n⟩

/-- Example. The sphere `Sⁿ` with the orientation for which the outward normal comes first. -/
def sphere (n : ℕ) : OrientedManifold (𝓡 n) :=
  ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, sphereOrientation n⟩

/-- Value. For `n ≥ 1` the sphere `Sⁿ` has exactly two orientations. -/
theorem card_orientation_sphere (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Orientation (𝓡 n) (sphere n).carrier) = 2 :=
  Orientation.card_unitSphere n hn

/-- Example (with boundary). The segment `[x, y]`, oriented by the increasing parameter. -/
def segment (x y : ℝ) [Fact (x < y)] : OrientedManifold (𝓡∂ 1) :=
  ⟨Set.Icc x y, Orientation.icc x y⟩

/-- Example (submanifold of codimension zero with boundary). The inclusion of the segment into
the real line, oriented so that `1` is positive, preserves orientation. -/
theorem segment_preserves (x y : ℝ) [Fact (x < y)] :
    (segment x y).orientation.Preserves
      (Orientation.ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
      (Subtype.val : Set.Icc x y → ℝ) :=
  Orientation.icc_preserves_subtypeVal x y

/-- For the model `𝓡 n` the notion is the source's: the tangent spaces have dimension `n`. -/
theorem finrank_tangentSpace (n : ℕ) (M : OrientedManifold (𝓡 n)) (x : M.carrier) :
    finrank ℝ (TangentSpace (𝓡 n) x) = n :=
  finrank_euclideanSpace_fin

/-- For the model `𝓡 n` the notion is the source's: the manifold has no boundary. -/
theorem boundarylessManifold (n : ℕ) (M : OrientedManifold (𝓡 n)) :
    BoundarylessManifold (𝓡 n) M.carrier :=
  inferInstance

/-- Non-instance. The open Möbius strip is a smooth surface, Hausdorff and second countable, but
no oriented manifold is diffeomorphic to it. -/
theorem isEmpty_diffeomorph_moebiusStrip (M : OrientedManifold.{0} 𝓘(ℝ, ℝ × ℝ)) :
    IsEmpty (MoebiusStrip ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ M.carrier) := by
  refine ⟨fun e => not_isOrientable_moebiusStrip
    (Orientation.isOrientable_of_comap M.isOrientable e (e.contMDiff.of_le (by simp)) fun x => ?_)⟩
  exact (e.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- Value. An oriented manifold of dimension `0` is a countable set of points (each with a sign):
it is discrete, and a manifold is second countable. -/
theorem countable_of_dim_zero (M : OrientedManifold.{0} (𝓡 0)) : Countable M.carrier := by
  have hd : DiscreteTopology M.carrier := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsub : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨mem_chart_source _ x, fun y hy =>
        (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
          (Subsingleton.elim _ _)⟩
    rw [← hsub]
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

/-- Property. An oriented manifold of dimension `n` is metrisable, by Urysohn's theorem: it is
Hausdorff, locally compact and second countable. -/
theorem metrizableSpace (n : ℕ) (M : OrientedManifold.{0} (𝓡 n)) :
    TopologicalSpace.MetrizableSpace M.carrier := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M.carrier) (𝓡 n)
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable M.carrier

/-- Property. Two charts of an oriented manifold of dimension `n` differ by a smooth function. -/
theorem contDiffOn_chart_change (n : ℕ) (M : OrientedManifold.{0} (𝓡 n))
    {e e' : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas _ M.carrier) (he' : e' ∈ atlas _ M.carrier) :
    ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  have h := (contDiffGroupoid ∞ (𝓡 n)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simpa [contDiffPregroupoid] using h.1

end Examples

section Closed

/-- A closed oriented manifold is an oriented manifold. -/
def ofClosed {m : ℕ} (N : BordismB.ClosedOrientedManifold m) : OrientedManifold (𝓡 m) :=
  haveI : SecondCountableTopology N.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) N.carrier
  ⟨N.carrier, N.orientation⟩

/-- A compact oriented manifold without boundary is a closed oriented manifold. -/
def toClosed {m : ℕ} (M : OrientedManifold.{0} (𝓡 m)) [CompactSpace M.carrier] :
    BordismB.ClosedOrientedManifold m :=
  ⟨M.carrier, M.orientation⟩

/-- Link. The closed oriented manifolds are the compact oriented manifolds without boundary. -/
theorem toClosed_ofClosed {m : ℕ} (N : BordismB.ClosedOrientedManifold m) :
    @toClosed m (ofClosed N) N.compactSpace = N :=
  rfl

end Closed

section ProjectiveSpace

local instance secondCountableTopology_projectiveSpace (n : ℕ) :
    SecondCountableTopology (FinRealProjectiveSpace n) :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) _

/-- Example. Real projective space `ℝPⁿ` of odd dimension `n`, with the orientation that the double
covering by the sphere preserves. -/
def projectiveSpace (n : ℕ) (hn : Odd n) : OrientedManifold (𝓡 n) :=
  ⟨FinRealProjectiveSpace n, Published2.ProjectiveSpace.orientation n hn⟩

theorem connectedSpace_sphere {n : ℕ} (hn : n ≠ 0) :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_of_le (Nat.one_le_iff_ne_zero.2 hn)
  exact Subtype.connectedSpace (isConnected_sphere hrank 0 zero_le_one)

theorem connectedSpace_projectiveSpace {n : ℕ} (hn : n ≠ 0) :
    ConnectedSpace (FinRealProjectiveSpace n) := by
  have := connectedSpace_sphere hn
  exact (FinRealProjectiveSpace.surjective_proj n).connectedSpace
    (FinRealProjectiveSpace.continuous_proj n)

/-- Value. For odd `n` real projective space `ℝPⁿ` has exactly two orientations. -/
theorem card_orientation_projectiveSpace (n : ℕ) (hn : Odd n) :
    Nat.card (Orientation (𝓡 n) (projectiveSpace n hn).carrier) = 2 := by
  have : ConnectedSpace (projectiveSpace n hn).carrier := connectedSpace_projectiveSpace hn.pos.ne'
  exact card_orientation _

/-- Value. The two orientations of `ℝPⁿ`, for odd `n`, are opposite to each other. -/
theorem mk_projectiveSpace_eq_or_eq_reverse (n : ℕ) (hn : Odd n)
    (o : Orientation (𝓡 n) (FinRealProjectiveSpace n)) :
    (⟨FinRealProjectiveSpace n, o⟩ : OrientedManifold (𝓡 n)) = projectiveSpace n hn ∨
      ⟨FinRealProjectiveSpace n, o⟩ = reverse (projectiveSpace n hn) := by
  have : PreconnectedSpace (projectiveSpace n hn).carrier :=
    (connectedSpace_projectiveSpace hn.pos.ne').toPreconnectedSpace
  exact mk_eq_or_eq_reverse (projectiveSpace n hn) o

/-- Non-instance. Real projective space of even dimension `n ≥ 2` is a compact manifold which is
diffeomorphic to no oriented manifold. -/
theorem isEmpty_diffeomorph_projectiveSpace (n : ℕ) (hn : Even n) (h0 : n ≠ 0)
    (M : OrientedManifold.{0} (𝓡 n)) :
    IsEmpty (FinRealProjectiveSpace n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M.carrier) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨o⟩ := Orientation.isOrientable_of_comap M.isOrientable e (e.contMDiff.of_le (by simp))
    fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hp := Orientation.comap_preserves o (FinRealProjectiveSpace.proj n)
    (FinRealProjectiveSpace.contMDiff_proj.of_le (by simp))
    fun x => (FinRealProjectiveSpace.isLocalDiffeomorph_proj x).bijective_mfderiv (by simp)
  have := connectedSpace_sphere h0
  refine Published2.ProjectiveSpace.OrientationSanity.not_exists_preserves_proj hn ?_
  rcases Orientation.eq_or_eq_neg_of_preconnectedSpace (o.comap _ _ _) (sphereOrientation n)
    with h | h
  · exact ⟨o, h ▸ hp⟩
  · refine ⟨-o, ?_⟩
    rw [h] at hp
    have := Orientation.preserves_neg_neg_iff.2 hp
    rwa [Orientation.neg_neg_self] at this

end ProjectiveSpace

end OrientedManifold

end Manifold

end
