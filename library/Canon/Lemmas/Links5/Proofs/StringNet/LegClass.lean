/-
The class of a graph with legs as a function of graphs on the whole surface.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.LocalClass
import Canon.Lemmas.Published5.StringNet.LegClass

/-!
# The class of a graph with legs

The class in the string-net space of a boundary value, extended by zero to all graphs on the whole
surface, is a local function.

## Main results

* `Links5.StringNet.isLocal_legClass`: it is a local function.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation ColouredGraph)
open Published5.StringNet (LegFamily SpaceWithLegs isLocalIn_legClass legClass)

universe w s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {k : Type w} [Field k] [Linear k C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- **The class of a graph with legs is a local function.** -/
theorem isLocal_legClass (V : LegFamily C U) :
    IsLocal k U (legClass k V : ColouredGraph C σ univ → SpaceWithLegs k σ U V) :=
  ⟨fun h => (isLocalIn_legClass V).congr h,
    fun hd hv ha h0 => (isLocalIn_legClass V).kills hd _ _ _ _ ha hv h0⟩

end Links5.StringNet
