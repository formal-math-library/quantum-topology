import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantMonoidal
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanEdges

/-!
# Families read over one space

Let a space `Z` have points in the spaces over the operations of some operators, for all operations
of a category `D` over the operators.  Then the sections of a family on correspondences are read at
the points of `Z`: over `D` the family maps to tuples of sections over `Z`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.familyReading`: the map of families.
* `SatakeTheory.CoarseFunctor.isCoCartesianEdge_familyReading`: it keeps coCartesian edges.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {O D : Type w} [Category.{0} O] [Category.{0} D]

/-- All positions are kept. -/
def allPositions (F : D ⥤ FinPtd.{w}) : PositionEmbedding F F (𝟭 FinPtd.{w}) where
  toFun _ a := a
  strictMono _ := strictMono_id
  map_eq_some _ _ _ := ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, ha, h⟩ => ha ▸ h⟩

variable {Ψ : D ⥤ O} {π : O ⥤ FinPtd.{w}} {B E W Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ B} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W)

/-- The points of the space `Z` over the operations. -/
def familyReading.points : pullback (nerveMap (KeptOperation.toKept (allPositions (Ψ ⋙ π))))
    (constantOperations Z) ⟶ W :=
  lift (pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole (allPositions (Ψ ⋙ π))))
    (pullback.snd _ _ ≫ snd _ _) ≫ a

variable (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)

include hω in
theorem familyReading.points_operation : familyReading.points a ≫ ω = pullback.fst _ _ ≫
    nerveMap (KeptOperation.toWhole (allPositions (Ψ ⋙ π)) ⋙ Operation.along Ψ π) := by
  rw [points, Category.assoc, hω, lift_fst_assoc]
  rfl

include hβ in
theorem familyReading.points_base :
    familyReading.points a ≫ β = pullback.snd _ _ ≫ snd _ _ ≫ b := by
  rw [points, Category.assoc, hβ, lift_snd_assoc, Category.assoc]

variable (p) in
/-- **The sections of a family at the points of one space.** -/
def familyReading :
    pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p) ⟶ constantFamily b p :=
  correspondenceFamily.span (allPositions (Ψ ⋙ π)) p (familyReading.points a)
    (familyReading.points_operation a hω) (familyReading.points_base a hβ)

/-- **It keeps coCartesian edges.** -/
theorem isCoCartesianEdge_familyReading [Quasicategory B] (hW : leftFibrations (lift ω β))
    (hO : LiftsAlongOutputs ω β) (hb : leftFibrations b) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p)
    {e : (pullback (nerveMap Ψ) (correspondenceFamily.proj ω β p)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p)) e) :
    IsCoCartesianEdge (constantFamily.proj b p) ((familyReading p a hω hβ).app _ e) :=
  isCoCartesianEdge_span _ hW hO (leftFibrations_constantOperations hb)
    (fun _ θ _ => liftsBackwardsAlong_constantOperations (fun _ => True) θ fun _ => trivial) hp
      hpart _ _ _ he

end SatakeTheory.CoarseFunctor

end
