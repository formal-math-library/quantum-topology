import Canon.Bridge.Proofs.CharacterVariety.BoundarySlope
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.BoundaryCircle
import Canon.Bridge.Proofs.Manifold3.IdealPointSurface
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.CullerShalen.Statements
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.IdealPointSlope
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Proof that an ideal point determines a boundary slope

On a torus boundary the peripheral traces that are regular at an ideal point decide whether the
surface of a lift can be closed, and otherwise single out the slope of its boundary circles, none
of which is null in the boundary, as an essential system is incompressible and not a disc that is
isotopic into the boundary.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {B : Set N} {b : B}
  {C : AlgebraicSet.Curve (CharacterVariety.characterCoordinateRing (FundamentalGroup N b))}
  {x : AlgebraicSet.Place ℂ C.functionField}
  {D : AlgebraicSet.Curve (CharacterVariety.coordinateRing (FundamentalGroup N b))}
  {y : AlgebraicSet.Place ℂ D.functionField}

/-- On a torus boundary an essential system of a lift can be chosen disjoint from the boundary
exactly when all peripheral traces are regular at the ideal point. -/
theorem exists_essentialSystem_disjoint_iff (hB : B = Canon.manifoldBoundary 3 N)
    (hT : Nonempty (B ≃ₜ Canon.Torus)) (hirr : Canon.IsIrreducible N)
    (hor : Canon.IsOrientableManifold 3 N) (h : CharacterVariety.IsLift D y C x) :
    (∃ S : Set N, IsEssentialSystem S ∧
        HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) (b : N)
          (CharacterVariety.curveTautologicalRep D) S ∧ S ∩ B = ∅) ↔
      ∀ α ∈ (FundamentalGroup.map ((ContinuousMap.id N).restrict B) b).range,
        CharacterVariety.curveTrace C α ∈ x.ring := by
  subst hB
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace (Canon.manifoldBoundary 3 N) :=
    hT.some.symm.surjective.connectedSpace hT.some.symm.continuous
  have hl := h.isLift_liftPlace
  refine ⟨?_, fun hreg => ?_⟩
  · rintro ⟨S, hS, hfix, hd⟩ _ ⟨a, rfl⟩
    exact hl.isRegularAt_of_disjoint
      ((CharacterVariety.hasFixedVerticesAndEdges_iff_liftPlace hS.1).1 hfix) hd a
  · obtain ⟨L₀⟩ := hl.nonempty_boundaryLabelling hT fun a => hreg _ ⟨a, rfl⟩
    obtain ⟨S, hS, hfix, hd, -⟩ := h.exists_essentialSystem hirr hor L₀ (Or.inr rfl)
    exact ⟨S, hS, hfix, hd⟩

omit [IsManifold (𝓡∂ 3) ∞ N] in
/-- When a peripheral trace has a pole, one primitive peripheral class up to inversion has regular
trace, and it is the slope of the boundary circles of the essential systems of a lift. -/
theorem exists_slope_of_pole (hB : B = Canon.manifoldBoundary 3 N)
    (hT : Nonempty (B ≃ₜ Canon.Torus)) (hirr : Canon.IsIrreducible N)
    (h : CharacterVariety.IsLift D y C x)
    (hpole : ∃ α ∈ (FundamentalGroup.map ((ContinuousMap.id N).restrict B) b).range,
      CharacterVariety.curveTrace C α ∉ x.ring) :
    ∃ α : FundamentalGroup B b, Group.IsPrimitive α ∧
      CharacterVariety.curveTrace C
        (FundamentalGroup.map ((ContinuousMap.id N).restrict B) b α) ∈ x.ring ∧
      (∀ β : FundamentalGroup B b, Group.IsPrimitive β →
        CharacterVariety.curveTrace C
          (FundamentalGroup.map ((ContinuousMap.id N).restrict B) b β) ∈ x.ring →
        β = α ∨ β = α⁻¹) ∧
      ∀ S : Set N, IsEssentialSystem S →
        HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) (b : N)
          (CharacterVariety.curveTautologicalRep D) S →
        ∀ p ∈ S ∩ B, IsCurveOfSlope α (Subtype.val ⁻¹' connectedComponentIn (S ∩ B) p) := by
  subst hB
  obtain ⟨_, ⟨a₀, rfl⟩, ha₀⟩ := hpole
  have hl := h.isLift_liftPlace
  obtain ⟨a, hprim, hreg, huniq, hgen⟩ := Canon.CharacterVariety.exists_primitive_isRegularAt hT
    (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 N, N)) b)
    hl.isIdealPoint ⟨a₀, ha₀⟩
  refine ⟨a, (Canon.CharacterVariety.isPrimitiveClass_iff_isPrimitive a).1 hprim, hreg,
    fun β hβ => huniq β ((Canon.CharacterVariety.isPrimitiveClass_iff_isPrimitive β).2 hβ),
    fun S hS hfix p hp => ?_⟩
  have hM : TopManifold.IsTopologicalManifold 3 N := .ofOther hirr.1
  have hcls := hl.hasClassUpToSign_component hT
    ((CharacterVariety.hasFixedVerticesAndEdges_iff_liftPlace hS.1).1 hfix)
    (hS.1.isProperlyEmbeddedSurface hS.2.2.1 hM) hgen
    (fun c hc hcS => hS.curveClass_ne_one hM hirr hT c hc.injective hcS)
    (z := ⟨p, hp.2⟩) hp.1
  rw [← Canon.CharacterVariety.preimage_connectedComponentIn_inter (⟨p, hp.2⟩ :
    Canon.manifoldBoundary 3 N) hp.1] at hcls
  exact hcls.isCurveOfSlope hprim.1

/-- **Culler–Shalen: an ideal point determines a boundary slope.**

Route: the paper cites Culler and Shalen, *Varieties of group representations and splittings of
3-manifolds*. A lift is `CharacterVariety.exists_isLift_of_isIdealPoint`. By their Theorem 2.2.1 the
group fixes no vertex of the tree (`Canon.CharacterVariety.IsLift.isNontrivialAction`), and an
element that fixes one has a regular trace (`Canon.CharacterVariety.IsLift.isRegularAt_of_fixed`).
Their Proposition 2.3.1, Stallings' surface of an action on a tree, reduced, is
`CharacterVariety.IsLift.exists_essentialSystem`. The surface can be closed when the peripheral
traces are regular because the boundary then has a labelling by a fixed vertex
(`Canon.CharacterVariety.IsLift.nonempty_boundaryLabelling`), and conversely the boundary lies in
one piece of the complement (`Canon.CharacterVariety.IsLift.isRegularAt_of_disjoint`); the slope of
regular trace is `Canon.CharacterVariety.exists_primitive_isRegularAt`; a boundary circle fixes an
edge, so has this slope, since it is essential in the boundary by
`Manifold3.IsEssentialSystem.curveClass_ne_one`. Departure: the surfaces are smooth level sets, not
normal surfaces of a triangulation. -/
theorem boundary_slope_of_isIdealPoint_proved {N : Type*} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (hN : Manifold.IsOrientableB (𝓡∂ 3) N) (hirr : IsIrreducible N)
    (hT : Nonempty (BoundaryTori N 1))
    (b : ↥((𝓡∂ 3).boundary N))
    (C : AlgebraicSet.Curve (CharacterVariety.characterCoordinateRing (FundamentalGroup N b)))
    (x : AlgebraicSet.Place ℂ C.functionField) (hx : C.IsIdealPoint x) :
    (∃ (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing (FundamentalGroup N b)))
        (y : AlgebraicSet.Place ℂ D.functionField), CharacterVariety.IsLift D y C x) ∧
      ∀ (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing (FundamentalGroup N b)))
        (y : AlgebraicSet.Place ℂ D.functionField), CharacterVariety.IsLift D y C x →
        (∃ S : Set N, IsEssentialSystem S ∧
            HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) (b : N)
              (CharacterVariety.curveTautologicalRep D) S) ∧
          ((∃ S : Set N, IsEssentialSystem S ∧
              HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) (b : N)
                (CharacterVariety.curveTautologicalRep D) S ∧ S ∩ (𝓡∂ 3).boundary N = ∅) ↔
            ∀ α ∈ (FundamentalGroup.map
                ((ContinuousMap.id N).restrict ((𝓡∂ 3).boundary N)) b).range,
              CharacterVariety.curveTrace C α ∈ x.ring) ∧
          ((∃ α ∈ (FundamentalGroup.map
                ((ContinuousMap.id N).restrict ((𝓡∂ 3).boundary N)) b).range,
              CharacterVariety.curveTrace C α ∉ x.ring) →
            ∃ α : FundamentalGroup ↥((𝓡∂ 3).boundary N) b, Group.IsPrimitive α ∧
              CharacterVariety.curveTrace C
                (FundamentalGroup.map
                  ((ContinuousMap.id N).restrict ((𝓡∂ 3).boundary N)) b α) ∈ x.ring ∧
              (∀ β : FundamentalGroup ↥((𝓡∂ 3).boundary N) b, Group.IsPrimitive β →
                CharacterVariety.curveTrace C
                  (FundamentalGroup.map
                    ((ContinuousMap.id N).restrict ((𝓡∂ 3).boundary N)) b β) ∈ x.ring →
                β = α ∨ β = α⁻¹) ∧
              ∀ S : Set N, IsEssentialSystem S →
                HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) (b : N)
                  (CharacterVariety.curveTautologicalRep D) S →
                ∀ p ∈ S ∩ (𝓡∂ 3).boundary N,
                  IsCurveOfSlope α
                    (Subtype.val ⁻¹' connectedComponentIn (S ∩ (𝓡∂ 3).boundary N) p)) := by
  have hirr' := hirr.toOther (.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace)
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hN
  have hB := (Canon.manifoldBoundary_eq_boundary (n := 3) (M := N)).symm
  have hT' : Nonempty ((𝓡∂ 3).boundary N ≃ₜ Canon.Torus) :=
    hB ▸ BoundaryTori.nonempty_homeomorph_torus hT
  have := Canon.fundamentalGroup_fg_of_isCompact (𝓡∂ 3) (b : N)
  refine ⟨CharacterVariety.exists_isLift_of_isIdealPoint C x hx, fun D y h => ⟨?_,
    exists_essentialSystem_disjoint_iff hB hT' hirr' hor h,
    fun hpole => exists_slope_of_pole hB hT' hirr' h hpole⟩⟩
  obtain ⟨S, hS, hfix, -⟩ := h.exists_essentialSystem hirr' hor (W₀ := ∅)
    { toFun := fun z hz => hz.elim, map_loop := fun z hz => hz.elim,
      map_path := fun z _ hz => hz.elim } (Or.inl rfl)
  exact ⟨S, hS, hfix⟩

end Manifold3
