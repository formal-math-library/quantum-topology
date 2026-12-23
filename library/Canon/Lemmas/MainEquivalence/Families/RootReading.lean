import Canon.Lemmas.LanglandsTheory.Sections.PartFunctors
import Canon.Lemmas.MainEquivalence.Families.ComponentReading

/-!
# Families read at points over one operation

A tuple through which the map of an operation factors has positions that go to the output.  Points
over the operations under the given one are points over the operations whose output is such a
position.  So tuples of sections of a family on correspondences are read there, one section for each
chosen position.  The readings are natural in the operation: those at the points over a part are the
readings of the same tuples at the points over the whole.

## Main definitions and results

* `SatakeTheory.MainEquivalence.RootTuple`: the category of such tuples with some of their positions.
* `SatakeTheory.MainEquivalence.rootReading`: the map of families.
* `SatakeTheory.MainEquivalence.rootReading_square`: it is natural.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsTheory.Sections SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}

/-- A tuple through which the map of an operation factors, with some of the positions that go to the
output. -/
structure RootTuple (ρ : Operation π) : Type w where
  /-- The tuple with some of its positions. -/
  tuple : PartTuple π
  /-- The map from the inputs. -/
  pre : ρ.src ⟶ tuple.whole
  /-- The map to the tuple that contains the output. -/
  post : tuple.whole ⟶ ρ.tgt
  fac : pre ≫ post = ρ.hom
  positionMap_eq (s : Fin tuple.part.card) : positionMap π post (tuple.position s) = some ρ.root

namespace RootTuple

variable {ρ σ : Operation π}

/-- A map of tuples that commutes with the maps from the inputs and to the output. -/
@[ext]
structure Hom (Y Y' : RootTuple ρ) : Type where
  /-- The map of tuples. -/
  map : Y.tuple ⟶ Y'.tuple
  pre_map : Y.pre ≫ PartTuple.Hom.whole map = Y'.pre
  map_post : PartTuple.Hom.whole map ≫ Y'.post = Y.post

instance category : Category.{0} (RootTuple ρ) where
  Hom := Hom
  id _ := ⟨𝟙 _, Category.comp_id _, Category.id_comp _⟩
  comp f g := ⟨f.map ≫ g.map, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    f.pre_map).trans g.pre_map), (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      g.map_post).trans f.map_post)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (ρ)

/-- The tuple of such a tuple, with its positions. -/
def forget : RootTuple ρ ⥤ PartTuple π where
  obj Y := Y.tuple
  map f := Hom.map f

/-- The tuple. -/
abbrev operator : RootTuple ρ ⥤ O := forget ρ ⋙ PartTuple.toWhole π

/-- The chosen positions. -/
abbrev part : RootTuple ρ ⥤ FinPtd.{w} := forget ρ ⋙ PartTuple.toPart π

/-- The chosen positions, as positions of the tuple. -/
abbrev positions : PositionEmbedding (part ρ) (operator ρ ⋙ π) (𝟭 FinPtd.{w}) :=
  (PartTuple.positions π).along (forget ρ)

/-- An operation between such tuples, whose output is a chosen position, is a part of the given
operation. -/
def toUnder : KeptOperation (positions ρ) ⥤ Under ρ where
  obj τ := Under.mk (Y := (Operation.along (operator ρ) π).obj τ.whole)
    ⟨τ.src.pre, τ.tgt.post, (congrArg (τ.src.pre ≫ ·) τ.hom.map_post).trans τ.src.fac,
      τ.tgt.positionMap_eq τ.root⟩
  map f := Under.homMk
    ((KeptOperation.toWhole (positions ρ) ⋙ Operation.along (operator ρ) π).map f)
    (Operation.Hom.ext f.pre.pre_map f.post.map_post)

variable {ρ}

/-- Tuples for a part are tuples for the whole. -/
def along (u : ρ ⟶ σ) : RootTuple σ ⥤ RootTuple ρ where
  obj Y := ⟨Y.tuple, u.pre ≫ Y.pre, Y.post ≫ u.post, by
    rw [← u.fac, ← Y.fac]; simp, fun s => by
      rw [positionMap_comp, Y.positionMap_eq, Option.bind_some, u.map_root]⟩
  map {Y Y'} f := ⟨Hom.map (Y := Y) (Y' := Y') f,
    (Category.assoc _ _ _).trans (congrArg (u.pre ≫ ·) (Hom.pre_map (Y := Y) (Y' := Y') f)),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ u.post) (Hom.map_post (Y := Y) (Y' := Y') f))⟩

end RootTuple

section Reading

variable {B E W K K' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {a : K ⟶ B}
  {a' : K' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {ρ σ : Operation π} (P : UnderFamily ω β a ρ)

/-- The points over the operations whose output is a chosen position. -/
def rootTuplePoints : pullback (nerveMap (KeptOperation.toKept (RootTuple.positions ρ)))
    (constantOperations K) ⟶ W :=
  lift (pullback.snd _ _ ≫ snd _ _) (pullback.fst _ _ ≫ nerveMap (RootTuple.toUnder ρ)) ≫ P.path

theorem rootTuplePoints_operation : rootTuplePoints P ≫ ω = pullback.fst _ _ ≫ nerveMap
    (KeptOperation.toWhole (RootTuple.positions ρ) ⋙ Operation.along (RootTuple.operator ρ) π) := by
  rw [rootTuplePoints, Category.assoc, P.path_toOperation, lift_snd_assoc, Category.assoc]
  rfl

theorem rootTuplePoints_base : rootTuplePoints P ≫ β = pullback.snd _ _ ≫ snd _ _ ≫ a := by
  rw [rootTuplePoints, Category.assoc, P.path_base, lift_fst_assoc, Category.assoc]

variable (p) in
/-- **The sections of a family at points over one operation.** -/
def rootReading : pullback (nerveMap (RootTuple.operator ρ)) (correspondenceFamily.proj ω β p) ⟶
    constantFamily a p :=
  correspondenceFamily.span (RootTuple.positions ρ) p (rootTuplePoints P)
    (rootTuplePoints_operation P) (rootTuplePoints_base P)

/-- **Readings are natural** in the operation and in the points. -/
theorem rootReading_square {P' : UnderFamily ω β a' σ} (u : ρ ⟶ σ) (g : K ⟶ K') (hg : g ≫ a' = a)
    (h : K ◁ nerveMap (Under.map u) ≫ P.path = g ▷ _ ≫ P'.path) :
    pullback.lift (pullback.fst (nerveMap (RootTuple.operator σ))
          (correspondenceFamily.proj ω β p) ≫ nerveMap (RootTuple.along u)) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition) ≫ rootReading p P =
      rootReading p P' ≫ constantFamily.pullback a' p g hg := by
  refine (correspondenceFamily.span_along (RootTuple.positions ρ) (RootTuple.along u) p _ _ _).trans
    (span_pullback (RootTuple.positions σ) p _ _ _ _ _ _ ?_ _ _).symm
  have h' := congrArg (lift (pullback.snd (nerveMap (KeptOperation.toKept (RootTuple.positions σ)))
    (constantOperations K) ≫ snd _ _) (pullback.fst _ _ ≫ nerveMap (RootTuple.toUnder σ)) ≫ ·) h
  simp only [lift_whiskerRight_assoc, lift_whiskerLeft_assoc, Category.assoc] at h'
  have e := alongPoints_fst (RootTuple.positions ρ) (RootTuple.along u) (ω₂ := constantOperations K)
  have e' := alongPoints_snd (RootTuple.positions ρ) (RootTuple.along u)
    (ω₂ := constantOperations K)
  rw [rootTuplePoints, keptMap, rootTuplePoints, comp_lift_assoc, comp_lift_assoc,
    reassoc_of% e, reassoc_of% e', pullback.lift_fst_assoc, pullback.lift_snd_assoc,
    Category.assoc, whiskerLeft_snd]
  exact h'.symm

end Reading

end SatakeTheory.MainEquivalence

end
