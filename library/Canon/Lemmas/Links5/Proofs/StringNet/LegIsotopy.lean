/-
Isotopies inside a surface keep the class of a graph with legs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.LegClass
import Canon.Lemmas.Links5.Proofs.StringNet.LimitIsotopy

/-!
# Isotopies of graphs with legs

Two piecewise-linear graphs with legs have the same class when a topological isotopy that changes
nothing near the boundary leads from one to the other.

## Main results

* `Links5.StringNet.mk_eq_of_isIsotopicRel`: this theorem.
* `Links5.StringNet.mk_eq_of_isMoveFamily`: the case of an isotopy of the surface.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation ColouredGraph)
open BordismPresentation.StringNets (IsUnitCentral isPLMap_comp_affine isPLMap_congr mapData)
open Canon.StringNet (IsMoveFamily)
open Published5.StringNet (GraphWithLegs LegFamily SpaceWithLegs legClass)

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- Piecewise-linear graphs are piecewise linear everywhere. -/
theorem isPLIn_toGraphData (Γ : ColouredGraph C σ U) (O : Set S) : IsPLIn σ U O Γ.toGraphData :=
  ⟨fun v _ => Γ.star v, fun e _ _ hab _ => isPLMap_congr
    (isPLMap_comp_affine (Γ.isPLPath e) (AffineMap.id ℝ ℝ) hab) fun _ _ => rfl⟩

variable [Preadditive C] [PivotalCategoryB C] {k : Type w} [Field k] [Linear k C]
  {V : LegFamily C U} {F O : Set S} {Γ Γ' : GraphWithLegs σ U V}

/-- **Isotopic graphs with legs have one class**, when the isotopy changes nothing in a
neighbourhood `O` of the complement of the surface. -/
theorem mk_eq_of_isIsotopicRel (hC : IsUnitCentral C) (hF : IsClosed F) (hUF : Uᶜ ⊆ interior F)
    (hO : IsOpen O) (hFO : F ⊆ O)
    (h : IsIsotopicRel O (topGraph Γ.toColouredGraph) (topGraph Γ'.toColouredGraph)) :
    SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' := by
  have := σ.t2Space
  have hloc := isLocal_legClass (k := k) (σ := σ) V
  have hU : univ ⊆ U ∪ interior F := fun _ _ => or_iff_not_imp_left.2 fun hx => hUF hx
  have hmk : ∀ Γ : GraphWithLegs σ U V, legClass k V Γ.toColouredGraph = SpaceWithLegs.mk k Γ :=
    fun Γ => dif_pos Γ.agree
  obtain ⟨c, hc⟩ := hloc.exists_isLimit hC isOpen_univ V.2.1 hU
    (G := topGraph Γ.toColouredGraph) rfl
  have hc' := hloc.isLimit_of_isIsotopicRel hC isOpen_univ V.2.1 hF hU hO hFO rfl rfl
    (isPLIn_toGraphData Γ.toColouredGraph O) h hc
  rw [← hmk, ← hmk, hc.eq, hc'.eq]

/-- **Isotopies of the surface** that fix a neighbourhood `O` of its boundary keep the class. -/
theorem mk_eq_of_isMoveFamily (hC : IsUnitCentral C) (hF : IsClosed F) (hUF : Uᶜ ⊆ interior F)
    (hO : IsOpen O) (hFO : F ⊆ O) {H : ℝ → S → S}
    (hH : IsMoveFamily (topOrientation σ) univ ∅ H) (hfix : ∀ t, ∀ x ∈ O, H t x = x)
    (h : Γ'.toGraphData = mapData (H 1) Γ.toGraphData) :
    SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' := by
  have := σ.t2Space
  refine mk_eq_of_isIsotopicRel hC hF hUF hO hFO ?_
  have : IsEmpty (Fin (∅ : Canon.StringNet.BoundaryValue S C).size) := Fin.isEmpty'
  obtain ⟨p, γ, hp, hγ, h0, h1, h2⟩ := isIsotopicRel_mapMove (topGraph Γ.toColouredGraph)
    (by rwa [range_eq_empty]) hfix
  exact ⟨p, γ, hp, hγ, h0, h1, (congrArg topData h).trans h2⟩

end Links5.StringNet
