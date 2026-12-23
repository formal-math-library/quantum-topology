/-
State sums with holonomies in the trivial group.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.Lemmas.HQFT.StateSum.Closed.Drag
import Canon.Lemmas.HQFT.StateSum.Closed.TrivialGroup
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.StateSum.DijkgraafWitten

/-!
# State sums with holonomies in the trivial group

The library has two state sum invariants of closed oriented 3-manifolds: `HQFT.IsGradedStateSum`,
of a graded fusion category and a map to a space, and `StateSum.IsManifoldInvariant`, of a
spherical category.  For a path connected target with trivial fundamental group they agree, up to
the orientation: the first is the second for the opposite orientation of the manifold.

## Main results

* `SharedLemmasB.TrivialHolonomy.gradedStateSum_eq_invariant`: the two sums on one triangulation.
* `SharedLemmasB.TrivialHolonomy.isGradedStateSum_iff_isManifoldInvariant`: the two invariants.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace SharedLemmasB.TrivialHolonomy

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Subsingleton G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {M : Type u} [TopologicalSpace M]

/-- For a trivial group the graded state sum of an oriented triangulation is the state sum of
Barrett and Westbury for the opposite signs, whatever representatives are taken. -/
theorem gradedStateSum_eq_invariant (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) (J : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (T : TriangulationB M) (oT : T.Orientation 3)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    HQFT.gradedStateSum k n S (fun a i => (hS a).end_scalar i) T oT α =
      StateSum.invariant k J T.complex.toPreAbstractSimplicialComplex
        oT.negSigns.positiveOrderings := by
  obtain ⟨R⟩ := HQFT.StateSum.nonempty_reps hγ
  rw [HQFT.StateSum.gradedStateSum_eq_positionalSum R hS T oT hK α (fun _ _ => 1)
    fun e => Subsingleton.elim _ _,
    R.invariant_eq_positionalSum J hJ hK (oT.negSigns.isOrientation_positiveOrderings hK)
      fun _ _ => 1, TriangulationB.ncard_vertices_complex]
  rfl

/-- **The two state sum invariants.**  For a path connected target with trivial fundamental group
the invariant of a closed oriented 3-manifold with a map to the target, from an additive spherical
fusion category, is the invariant of Barrett and Westbury of the manifold with the opposite
orientation. -/
theorem isGradedStateSum_iff_isManifoldInvariant (hγ : γ.IsGFusion k) {X : Type v'}
    [TopologicalSpace X] [PathConnectedSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (g : C(M, X)) (z : k) :
    HQFT.IsGradedStateSum k γ φ o g z ↔ StateSum.IsManifoldInvariant k C M (-o) z := by
  obtain ⟨R⟩ := HQFT.StateSum.nonempty_reps hγ
  obtain ⟨J, hJ⟩ := R.exists_simpleSet
  refine forall_congr' fun z' => iff_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨T, oT, g', α, n, S, hS, -, hdim, hK, hc, -, -, rfl⟩
    refine ⟨T, oT.negSigns, ?_, inferInstance, R.isFiniteSemisimpleSpherical hγ, ?_, hK,
      oT.negSigns.isOrientation_positiveOrderings hK, J, hJ,
      gradedStateSum_eq_invariant hγ hS J hJ T oT hK α⟩
    · rw [TriangulationB.Orientation.singularChain_negSigns]
      exact hc.neg_orientation
    · obtain ⟨e, he⟩ := R.exists_equiv 1 (hS 1)
      rw [R.categoryDim_eq, PivotalCategoryB.categoryDim, ← finsum_comp_equiv e]
      exact ne_of_eq_of_ne (finsum_congr fun i => congrArg (· ^ 2)
        (PivotalCategoryB.scalarDim_eq_of_iso k (he i).some).symm) hdim
  · rintro ⟨T, oT, hc, _, hC, hdim, hK, hP, J', hJ', rfl⟩
    obtain ⟨g', F, hF, -⟩ := T.exists_homotopy_drag_fixed g
      (fun v => PathConnectedSpace.somePath (g (T.vertex v)) x) ∅ (by simp)
    choose hg' _ using hF
    refine ⟨T, oT.negSigns, g', fun _ => 1, R.n, R.S, R.isRepresentative, hγ, ?_, hK, ?_, ⟨F⟩,
      fun e => ?_, ?_⟩
    · rwa [← R.categoryDim_eq]
    · rw [TriangulationB.Orientation.singularChain_negSigns, ← Manifold.Orientation.neg_neg o]
      exact hc.neg_orientation
    · exact ⟨((T.edgePath (v := e.1.1) (w := e.1.2) e.2.2).map g'.continuous).cast (hg' _).symm
        (hg' _).symm, fun t => rfl, Subsingleton.elim _ _⟩
    · rw [gradedStateSum_eq_invariant hγ R.isRepresentative J' hJ' T _ hK,
        TriangulationB.Orientation.negSigns_negSigns]

end SharedLemmasB.TrivialHolonomy
