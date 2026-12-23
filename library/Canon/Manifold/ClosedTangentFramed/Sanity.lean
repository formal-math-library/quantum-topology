import Canon.Manifold.ClosedTangentFramed
import Canon.Bordism.Higher.ClosedFramedManifold.Sanity
import Canon.Manifold.TangentFraming.Sanity

/-!
# Tests for closed framed manifolds

* Every closed smooth manifold with a framing is a closed framed manifold, with its own atlas.
* The circle with the velocity of its counterclockwise rotation is a closed framed `1`-manifold,
  and the framed circle of the bordism category is it.  Opposite framings give another one on
  the same circle.  The empty manifold is a closed framed manifold in every positive dimension,
  and in dimension zero the point is one.
* A bordism of the level `(1, …, 1)` that is an abstract closed manifold with a family of
  isomorphisms onto its tangent spaces is a closed framed manifold with that family.
* A closed framed manifold has no boundary point, is orientable, is not homeomorphic to the
  line, is metrisable, has smooth changes of charts, and its framing gives the tangent bundle the
  topology of a product.  So the Klein bottle is none, with any isomorphisms onto its tangent
  spaces.
-/

namespace Manifold

open scoped Manifold ContDiff
open CategoryTheory Opposite

namespace ClosedTangentFramedSanity

variable {n : ℕ} [NeZero n]

/-- A bordism that is a closed manifold with a family of isomorphisms onto its tangent spaces
makes these a closed framed manifold, and is that closed framed manifold. -/
theorem exists_of_isClosedFramedManifold {K : Fin n → SimplexCategory}
    {p : (((HigherBord.PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).obj
      (op (SimplexCategory.mk 0))}
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M]
    {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
    (h : HigherBord.PBordFrGamma.IsClosedFramedManifold p M F) :
    ∃ X : ClosedTangentFramed (𝓡∂ n), X.carrier = M ∧
      HigherBord.PBordFrGamma.IsClosedFramedManifold p X.carrier X.framing :=
  ⟨{ carrier := M, framing := F,
     isTangentFraming := isTangentFraming_of_isClosedFramedManifold h }, rfl, h⟩

omit [NeZero n] in
/-- Every compact smooth manifold without boundary with a framing is a closed framed manifold,
with the atlas and the framing that it has. -/
theorem exists_of_isTangentFraming {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type} [t : TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [c : ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [BoundarylessManifold I M]
    {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x} (hF : IsTangentFraming F) :
    ∃ X : ClosedTangentFramed I, X.carrier = M ∧ HEq X.topologicalSpace t ∧
      HEq X.chartedSpace c ∧ HEq X.framing F :=
  ⟨{ carrier := M, framing := F, isTangentFraming := hF }, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The circle with its counterclockwise framing is a closed framed manifold, the one that the
framed circle of the bordism category is. -/
theorem exists_circle :
    ∃ X : ClosedTangentFramed (𝓡∂ 1), X.carrier = OverHalfSpace 1 Circle ∧ Nonempty X.carrier ∧
      HigherBord.PBordFrGamma.IsClosedFramedManifold HigherBord.PBordStrGamma.circle
        X.carrier X.framing :=
  ⟨{ carrier := OverHalfSpace 1 Circle, framing := HigherBord.circleTangentFraming,
     isTangentFraming := isTangentFraming_circleTangentFraming }, rfl,
    ⟨OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩,
    HigherBord.ClosedFramedManifoldSanity.isClosedFramedManifold_circle⟩

/-- The framing is not determined by the manifold: precomposed with `-1` it is another one. -/
theorem exists_neg (X : ClosedTangentFramed (𝓡∂ n)) [Nonempty X.carrier] :
    ∃ G : (x : X.carrier) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x,
      IsTangentFraming G ∧ G ≠ X.framing := by
  refine ⟨fun x => (LinearEquiv.neg ℝ).trans (X.framing x),
    IsTangentFraming.comp_linearEquiv X.isTangentFraming _, fun h => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X.carrier›
  have h1 : X.framing x (-EuclideanSpace.single 0 1) = X.framing x (EuclideanSpace.single 0 1) :=
    congrArg (fun G => G x (EuclideanSpace.single 0 1)) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) ((X.framing x).injective h1)
  norm_num at h2

/-- In dimension zero the point, framed by the identity, is a closed framed manifold. -/
theorem exists_point : ∃ X : ClosedTangentFramed (𝓡 0), Nonempty X.carrier := by
  have : CompactSpace (EuclideanSpace ℝ (Fin 0)) := Subsingleton.compactSpace
  refine ⟨{ carrier := EuclideanSpace ℝ (Fin 0)
            framing := fun _ => LinearEquiv.refl ℝ _
            isTangentFraming := ⟨?_, ?_⟩ }, ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩⟩
  · exact (tangentBundleModelSpaceHomeomorph (𝓡 0)).symm.continuous.comp continuous_id
  · exact (tangentBundleModelSpaceHomeomorph (𝓡 0)).continuous

/-- In every positive dimension the empty manifold is a closed framed manifold. -/
theorem exists_empty (n : ℕ) [NeZero n] : ∃ X : ClosedTangentFramed (𝓡∂ n), IsEmpty X.carrier := by
  let t : TopologicalSpace Empty := ⊥
  have : DiscreteTopology Empty := ⟨rfl⟩
  let c : ChartedSpace (EuclideanHalfSpace n) Empty := ChartedSpace.empty _ _
  have : IsManifold (𝓡∂ n) ∞ Empty :=
    { compatible := fun {e e'} he _ => absurd he (Set.notMem_empty e) }
  let X : ClosedTangentFramed (𝓡∂ n) :=
    { carrier := Empty
      framing := fun x => x.elim
      isTangentFraming := isTangentFraming_iff_continuous.2
        (continuous_iff_continuousAt.2 fun q => q.1.elim) }
  exact ⟨X, inferInstanceAs (IsEmpty Empty)⟩

/-- A closed framed manifold has no boundary point. -/
theorem boundary_eq_empty (X : ClosedTangentFramed (𝓡∂ n)) : (𝓡∂ n).boundary X.carrier = ∅ :=
  Set.eq_empty_of_isEmpty _

/-- A closed framed manifold is not homeomorphic to the line. -/
theorem isEmpty_homeomorph_real (X : ClosedTangentFramed (𝓡∂ n)) : IsEmpty (X.carrier ≃ₜ ℝ) :=
  ⟨fun e => noncompact_univ ℝ (e.surjective.range_eq ▸ isCompact_range e.continuous)⟩

omit [NeZero n] in
/-- A closed framed manifold is metrisable. -/
theorem metrizableSpace (X : ClosedTangentFramed (𝓡 n)) :
    TopologicalSpace.MetrizableSpace X.carrier :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _

omit [NeZero n] in
/-- The changes of charts of a closed framed manifold are smooth. -/
theorem contDiffOn_changeOfCharts (X : ClosedTangentFramed (𝓡 n))
    {e e' : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X.carrier)
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X.carrier) :
    ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
  have h := (contDiffGroupoid ∞ (𝓡 n)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simpa [contDiffPregroupoid] using h.1

/-- The framing gives the tangent bundle the topology of the product of the manifold and
`ℝⁿ`. -/
theorem exists_homeomorph (X : ClosedTangentFramed (𝓡∂ n)) :
    ∃ e : X.carrier × EuclideanSpace ℝ (Fin n) ≃ₜ TangentBundle (𝓡∂ n) X.carrier,
      ∀ q, e q = ⟨q.1, X.framing q.1 q.2⟩ :=
  isTangentFraming_iff_exists_homeomorph.1 X.isTangentFraming

/-- A closed framed manifold is orientable. -/
theorem isOrientableB (X : ClosedTangentFramed (𝓡∂ n)) : IsOrientableB (𝓡∂ n) X.carrier :=
  X.isTangentFraming.isOrientableB

/-- The Klein bottle, a closed surface, is no closed framed manifold. -/
theorem not_exists_kleinBottle :
    ¬ ∃ X : ClosedTangentFramed (𝓡∂ 2), ∃ _ : X.carrier = KleinBottle,
      HEq X.topologicalSpace (inferInstance : TopologicalSpace KleinBottle) ∧
        HEq X.chartedSpace
          (inferInstance : ChartedSpace (EuclideanHalfSpace 2) KleinBottle) := by
  rintro ⟨⟨M, F, hF⟩, h, ht, hc⟩
  dsimp only at h ht hc
  subst h
  cases ht
  cases hc
  exact not_isTangentFraming_kleinBottle F hF

end ClosedTangentFramedSanity

end Manifold
