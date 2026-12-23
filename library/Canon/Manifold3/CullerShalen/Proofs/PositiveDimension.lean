import Canon.Bridge.Proofs.Manifold3.BoundsBall
import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Lemmas.AlgebraicSet.Dimension
import Canon.Lemmas.CharacterVariety.Cyclic
import Canon.Manifold3.CullerShalen.Statements
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.PositiveDimensionSurface
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Proof of the theorem of Culler and Shalen on positive-dimensional character varieties

A component of dimension at least `1` of the character variety contains a minimal prime of
coheight at least `1`; an ideal point of a curve in it gives an action of the fundamental group on
a tree without fixed vertex, and the reduced surface of that action has π₁-injective components,
none of which bounds a ball or is parallel into the boundary.
-/

open scoped Manifold ContDiff

namespace CharacterVariety

/-- An irreducible component of positive dimension gives a minimal prime whose coordinate ring
has positive Krull dimension. -/
theorem exists_componentIdeal_of_one_le_dim {G : Type*} [Group G] [Group.FG G]
    (h : ∃ Z ∈ AlgebraicSet.irreducibleComponents (characterCoordinateRing G),
      1 ≤ AlgebraicSet.dim (characterCoordinateRing G) Z) :
    ∃ P ∈ Canon.CharacterVariety.componentIdeals G,
      1 ≤ Canon.CharacterVariety.subvarietyDim G P := by
  obtain ⟨Z, hZ, hdim⟩ := h
  let A := characterCoordinateRing G
  let _ := AlgebraicSet.zariskiTopology A
  have hirr : IsIrreducible Z := hZ.1
  have hcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  rw [AlgebraicSet.dim_eq_ringKrullDim_quotient A
    characterCoordinateRing.exists_forall_eq_apply hcl] at hdim
  have : (AlgebraicSet.vanishingIdeal A Z).IsPrime :=
    AlgebraicSet.vanishingIdeal_isPrime A Z hirr
  obtain ⟨P, hP, hPZ⟩ := Ideal.exists_minimalPrimes_le
    (I := (⊥ : Ideal A)) (J := AlgebraicSet.vanishingIdeal A Z) bot_le
  have hle : ringKrullDim (A ⧸ AlgebraicSet.vanishingIdeal A Z) ≤ ringKrullDim (A ⧸ P) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hPZ)
  exact ⟨P, hP, le_of_le_of_eq (hdim.trans hle) rfl⟩

end CharacterVariety

namespace Manifold3

/-- **Theorem of Culler and Shalen.**  A compact oriented 3-manifold whose character variety has
a component of positive dimension contains a compact two-sided surface with π₁-injective
components, none bounding a ball and none parallel into the boundary.

Route: the sources cite the theorem from Culler and Shalen, whose steps are these.  A curve in the
component has an ideal point, where a trace has a pole
(`Canon.CharacterVariety.exists_idealPoint_trace_pole`), so that no vertex of Serre's tree
(`Canon.BassSerreTree.graph_isTree`) is fixed
(`Canon.CharacterVariety.exists_idealPoint_isNontrivialAction`).  Stallings' surface of such an
action, reduced by compressions and deletions, is `Canon.BassSerreTree.exists_reduced_surface`;
by the loop theorem it can be compressed while it is not π₁-injective
(`Canon.IsSmoothTwoSidedSurface.exists_compressionChart_of_not_isPi1Injective`).  Departures: the
surfaces are smooth level sets, not normal surfaces of a triangulation, and the orientation is not
used. -/
theorem exists_surface_of_one_le_dim_characterVariety_proved {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (_o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M)
    (h : ∃ Z ∈ AlgebraicSet.irreducibleComponents
        (CharacterVariety.characterCoordinateRing (FundamentalGroup M x₀)),
      1 ≤ AlgebraicSet.dim (CharacterVariety.characterCoordinateRing (FundamentalGroup M x₀)) Z) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
      IsTwoSided S ∧
      ∀ s ∈ S, IsPi1Injective (connectedComponentIn S s) ∧
        ¬ BoundsBall (connectedComponentIn S s) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S s) := by
  have := Canon.fundamentalGroup_fg_of_isCompact (𝓡∂ 3) x₀
  obtain ⟨Q, hQ, y, hy, hn⟩ := Canon.CharacterVariety.exists_idealPoint_isNontrivialAction
    (CharacterVariety.exists_componentIdeal_of_one_le_dim h)
  have := hy.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨S, -, hS, hne, -, -, hinj, hred⟩ := Canon.BassSerreTree.exists_reduced_surface
    (Canon.CharacterVariety.tautologicalRepresentation Q) hn
    (W₀ := ∅) { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
                map_path := fun x _ hx => hx.elim }
    (Or.inl rfl)
  refine ⟨S, hne, hS.1.isCompact, hS.isProperlyEmbeddedSurface.isProperSubmanifold,
    hS.isTwoSided.toManifold3,
    fun s hs => ⟨hinj.connectedComponentIn s, fun hb => ?_, fun hp => ?_⟩⟩
  · exact (hred s hs).1 hb.nonempty_homeomorph_sphere hb.toOther
  · exact (hred s hs).2 (hp.toOther_component hS)

end Manifold3
