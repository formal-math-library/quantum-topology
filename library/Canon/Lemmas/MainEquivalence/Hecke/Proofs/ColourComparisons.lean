import Canon.Lemmas.LanglandsTheory.HeckeSteps.Steps
import Canon.Lemmas.MainEquivalence.Families.Proofs.OutputReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions
import Canon.Lemmas.MainEquivalence.Hecke.ActingColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling

/-!
# Comparisons of colours

Colours of two families are read, without a module, at the objects over operations with their
images.  They are compared beside any number of labels.  A colour has a sheaf on the chains with one
modification, and colours that go to one colour have sheaves on the chains with all their
modifications.

## Main definitions

* `SatakeTheory.MainEquivalence.ColourReadings`: readings of colours alone, with
  `ColourReadings.letter`, the sheaf of a colour, and `ColourReadings.joined`, the reading of an
  arrow to one colour.
* `SatakeTheory.MainEquivalence.ColourReadings.IsRead`, `ColourReadings.HasProducts`: properties of
  the readings of a family.
* `SatakeTheory.MainEquivalence.ColourComparison`: comparisons of colours, with
  `ColourComparison.Commutes`.
* `SatakeTheory.MainEquivalence.ComparedLetters`: comparisons of all colours of two tuples.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.ModuleOperation (modulePosition)
open LanglandsTheory.HeckeSteps (IsKeptColour)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Operations

/-- A colour that acts on the module, as an input of its action. -/
def toActingColour {X Y : HeckeActionOperad.{u + 1}} (p : X ⟶ Y) {i : Fin X.points.index.card}
    (hi : (p.act i).isSome) : (mapOperation p).toOperationObj ⟶
      Operation.identity (π := HeckeActionOperad.toFinPtd.{u + 1}) X (Fin.castAdd _ i) where
  pre := 𝟙 X
  post := p
  fac := (Category.id_comp _).trans (Category.id_comp p)
  map_root := by
    change positionsMap p (Fin.castAdd _ i) = some (modulePosition Y)
    rw [positionsMap, Fin.addCases_left, if_pos hi]

variable {C : FactorisationOperad.{u + 1}} {n : ℕ} (s : C ⟶ (heckeObject n).points)

/-- Colours go to one colour, which is the output. -/
abbrev joinedColours : Operation HeckeActionOperad.toFinPtd.{u + 1} :=
  ⟨_, heckeObject n, PlainOperator.besideModule.map s, Fin.castAdd _ (0 : Fin 1)⟩

/-- Colours go to one colour, which acts on the module. -/
abbrev joinedAction : ModuleOperation.{u + 1} :=
  ⟨_, _, PlainOperator.toHecke.map (PlainOperator.besideModule.map s) ≫ heckeMap n⟩

/-- The map to the one colour is a part of this action. -/
def toJoined : (joinedAction s).toOperationObj ⟶ joinedColours s where
  pre := 𝟙 _
  post := heckeMap n
  fac := Category.id_comp _
  map_root := (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl).map_root

/-- The action of the one colour is a part of it. -/
def toOneStep : joinedAction s ⟶ mapOperation (heckeMap n) where
  pre := PlainOperator.toHecke.map (PlainOperator.besideModule.map s)
  post := 𝟙 _
  fac := congrArg (PlainOperator.toHecke.map (PlainOperator.besideModule.map s) ≫ ·)
    (Category.comp_id (heckeMap n))
  map_root := congrFun (positionMap_id _ _) _

theorem along_toJoined : (RootTuple.along (toJoined s)).obj (RootTuple.output (joinedColours s)) =
    (RootTuple.along (ModuleOperation.toOperation.map (toOneStep s))).obj
      (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)) := by
  have key : ∀ {f f' g g'} (_ : f = f') (_ : g = g') h₁ h₂ h₁' h₂',
      (⟨PartTuple.ofSet (heckeObject n) {Fin.castAdd _ (0 : Fin 1)}, f, g, h₁, h₂⟩ :
        RootTuple (joinedAction s).toOperationObj) =
      ⟨PartTuple.ofSet (heckeObject n) {Fin.castAdd _ (0 : Fin 1)}, f', g', h₁', h₂'⟩ := by
    rintro _ _ _ _ rfl rfl _ _ _ _
    rfl
  exact key ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) _ _ _ _

/-- The module is the output of an operation. -/
abbrev moduleOutputs : ObjectProperty (Operation HeckeActionOperad.toFinPtd.{u + 1}) :=
  fun ρ => ρ.root = modulePosition ρ.tgt

end Operations

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  (hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  {𝒳 𝒳₁ 𝒳₂ : Type*} [Category* 𝒳] [Category* 𝒳₁] [Category* 𝒳₂]
  (P : 𝒳 ⥤ FactorisationOperad.{u + 1}) {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}

/-- Readings of colours alone, with any number of labels of the module that is not there. -/
abbrev ColourReadings :=
  ImagedReadings hlift hfac (BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke)

variable {hlift hfac P} {C : FactorisationOperad.{u + 1}} {n : ℕ}

namespace ColourReadings

/-- Colours beside no labels. -/
abbrev alone {T : 𝒳} (hT : P.obj T = C) : BaseChange PlainOperator.colours P := ⟨⟨C, 0⟩, T, hT⟩

variable (R : ColourReadings hlift hfac P) {T K : 𝒳} (hT : P.obj T = C)
  (hK : P.obj K = (heckeObject n).points) (s : C ⟶ (heckeObject n).points)

/-- **The sheaf of a colour** on the chains with one modification. -/
abbrev letter := (R.read (mapOperation (heckeMap n)).toOperationObj).obj
  ⟨RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl), alone hK, rfl⟩

/-- The sheaves of colours that go to one colour, on the chains with all their modifications. -/
abbrev letters := (R.read (joinedAction s).toOperationObj).obj
  ⟨(RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s)), alone hT, rfl⟩

theorem read_joined : (R.read (joinedAction s).toOperationObj).obj
    ⟨(RootTuple.along (toJoined s)).obj (RootTuple.output (joinedColours s)), alone hK, rfl⟩ =
    (pullImaged (ModuleOperation.toOperation.map (toOneStep s))).obj (R.letter hK) := by
  have key : ∀ {Y Y' : RootTuple (joinedAction s).toOperationObj} (_ : Y = Y') h h',
      (R.read (joinedAction s).toOperationObj).obj ⟨Y, alone hK, h⟩ =
        (R.read (joinedAction s).toOperationObj).obj ⟨Y', alone hK, h'⟩ := by
    rintro _ _ rfl _ _
    rfl
  exact (key (along_toJoined s) rfl rfl).trans (Functor.congr_obj (R.moveBase_read
    (ModuleOperation.toOperation.map (toOneStep s)))
      ⟨RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl), alone hK, rfl⟩)

variable {s}

/-- The reading of an arrow from colours to one colour. -/
def joined {a : T ⟶ K} (ha : P.IsHomLift s a) : R.letters hT s ⟶
    (pullImaged (ModuleOperation.toOperation.map (toOneStep s))).obj (R.letter hK) :=
  let b : alone hT ⟶ alone hK := ⟨PlainOperator.besideModule.map s, a, ha⟩
  (R.read (joinedAction s).toOperationObj).map
    (⟨(RootTuple.along (toJoined s)).map (RootTuple.operation (joinedColours s)), b,
      inferInstanceAs ((BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke).IsHomLift
        ((BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke).map b) b)⟩ :
      (⟨(RootTuple.along (toJoined s)).obj (RootTuple.inputs _), alone hT, rfl⟩ :
        BaseChange (RootTuple.operator (joinedAction s).toOperationObj)
          (BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke)) ⟶
        ⟨(RootTuple.along (toJoined s)).obj (RootTuple.output _), alone hK, rfl⟩) ≫
    eqToHom (R.read_joined hK s)

/-- **Readings of colours alone** keep selections, vanish at the module, and do not change colours
that are kept. -/
structure IsRead : Prop where
  keepsSelections : R.KeepsSelections
  existsUnique_module {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (_ : moduleOutputs ρ)
    {A : BaseChange PlainOperator.colours P}
    (v : ρ ⟶ Operation.identity A.base.operator (modulePosition _))
    {x : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}
    (f : (imagedIndex hlift hfac ρ).obj x ⟶ (RootTuple.part ρ).obj (RootTuple.single v)) :
    ∃! φ : x ⟶ (R.read ρ).obj ⟨RootTuple.single v, A, rfl⟩,
      (imagedIndex hlift hfac ρ).IsHomLift f φ
  isIso_read {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (_ : moduleOutputs ρ)
    {A B : BaseChange PlainOperator.colours P} (a : A ⟶ B)
    (_ : P.IsStronglyCocartesian (PlainOperator.colours.map a.base) a.total)
    {i : Fin A.base.points.index.card} {j : Fin B.base.points.index.card}
    (_ : IsKeptColour a.base j) (v : ρ ⟶ Operation.identity A.base.operator (Fin.castAdd _ i))
    (w : ρ ⟶ Operation.identity B.base.operator (Fin.castAdd _ j))
    (f : RootTuple.single v ⟶ RootTuple.single w)
    (e : (BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke).IsHomLift
      ((RootTuple.operator ρ).map f) a) :
    IsIso ((R.read ρ).map (⟨f, a, e⟩ : (⟨RootTuple.single v, A, rfl⟩ : BaseChange _ _) ⟶
      ⟨RootTuple.single w, B, rfl⟩))

/-- The product of colours that go to one colour is universal. -/
def HasProducts : Prop :=
  ∀ {C : FactorisationOperad.{u + 1}} {n : ℕ} {s : C ⟶ (heckeObject n).points}
    (_ : ∀ i, s.index i = some (0 : Fin 1)) {T K : 𝒳} (hT : P.obj T = C)
    (hK : P.obj K = (heckeObject n).points) {a : T ⟶ K} (ha : P.IsStronglyCocartesian s a),
    LanglandsSpectral.IsUniversalOver (imagedIndex hlift hfac _) (imagedIndex hlift hfac _)
      (pullImaged (ModuleOperation.toOperation.map (toOneStep s)))
      ((RootTuple.part _).map ((RootTuple.along (toJoined s)).map
        (RootTuple.operation (joinedColours s)))) (𝟙 _) (R.joined hT hK ha.toIsHomLift)

end ColourReadings

variable (R₁ : ColourReadings hlift hfac P₁) (R₂ : ColourReadings hlift hfac P₂)

/-- **Comparisons of colours**, beside any number of labels. -/
structure ColourComparison (T₁ : 𝒳₁) (T₂ : 𝒳₂) where
  obj_eq : P₁.obj T₁ = P₂.obj T₂
  /-- The comparison beside given labels. -/
  app {X : PlainOperator.{u + 1}} (h₁ : P₁.obj T₁ = X.points) (h₂ : P₂.obj T₂ = X.points) :
    Comparison R₁ R₂ moduleOutputs ⟨X, T₁, h₁⟩ ⟨X, T₂, h₂⟩
  commutes {X Y : PlainOperator.{u + 1}} (g : X ⟶ Y) (h₁ h₂ h₁' h₂')
    (e₁ : P₁.IsHomLift (PlainOperator.colours.map g) (𝟙 T₁))
    (e₂ : P₂.IsHomLift (PlainOperator.colours.map g) (𝟙 T₂)) :
    (app h₁ h₂).Commutes (app h₁' h₂') ⟨g, 𝟙 T₁, e₁⟩ ⟨g, 𝟙 T₂, e₂⟩

namespace ColourComparison

variable {R₁ R₂} {S₁ T₁ K₁ : 𝒳₁} {S₂ T₂ K₂ : 𝒳₂}

/-- Comparisons of colours commute with two arrows over the same map, beside any labels and also if
other colours act before. -/
def Commutes (c : ColourComparison R₁ R₂ S₁ S₂) (d : ColourComparison R₁ R₂ T₁ T₂) (a₁ : S₁ ⟶ T₁)
    (a₂ : S₂ ⟶ T₂) : Prop :=
  ∀ {X Y : PlainOperator.{u + 1}} (g : X ⟶ Y) (h₁ h₂ h₁' h₂')
    (e₁ : P₁.IsHomLift (PlainOperator.colours.map g) a₁)
    (e₂ : P₂.IsHomLift (PlainOperator.colours.map g) a₂),
    (c.app h₁ h₂).Commutes (d.app h₁' h₂') ⟨g, a₁, e₁⟩ ⟨g, a₂, e₂⟩

/-- The map of the sheaves of two colours. -/
def letter (d : ColourComparison R₁ R₂ K₁ K₂) (h₁ : P₁.obj K₁ = (heckeObject n).points)
    (h₂ : P₂.obj K₂ = (heckeObject n).points) : R₁.letter h₁ ⟶ R₂.letter h₂ :=
  (d.app (X := ⟨_, 0⟩) h₁ h₂).app (ρ := (mapOperation (heckeMap n)).toOperationObj) rfl
    (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)) rfl rfl

/-- The maps of the sheaves of colours that go to one colour. -/
def letters (c : ColourComparison R₁ R₂ T₁ T₂) (s : C ⟶ (heckeObject n).points)
    (h₁ : P₁.obj T₁ = C) (h₂ : P₂.obj T₂ = C) : R₁.letters h₁ s ⟶ R₂.letters h₂ s :=
  (c.app (X := ⟨_, 0⟩) h₁ h₂).app (ρ := (joinedAction s).toOperationObj) rfl _ rfl rfl

end ColourComparison

/-- **The colours of two tuples**, with comparisons. -/
structure ComparedLetters (C : FactorisationOperad.{u + 1}) (T₁ : 𝒳₁) (T₂ : 𝒳₂) where
  /-- The number of labels, less one. -/
  card : Fin C.index.card → ℕ
  /-- The other colours are forgotten. -/
  map (i) : C ⟶ (heckeObject (card i)).points
  keepsLetter (i) : KeepsLetter (map i) i
  /-- The colours of the first tuple. -/
  left : Fin C.index.card → 𝒳₁
  /-- The colours of the second tuple. -/
  right : Fin C.index.card → 𝒳₂
  /-- The arrows to them. -/
  toLeft (i) : T₁ ⟶ left i
  /-- The arrows to them. -/
  toRight (i) : T₂ ⟶ right i
  isStronglyCocartesian_toLeft (i) : P₁.IsStronglyCocartesian (map i) (toLeft i)
  isStronglyCocartesian_toRight (i) : P₂.IsStronglyCocartesian (map i) (toRight i)
  /-- The comparisons. -/
  comparison (i) : ColourComparison R₁ R₂ (left i) (right i)

variable {R₁ R₂} {T₁ : 𝒳₁} {T₂ : 𝒳₂}

/-- A comparison of tuples beside given labels, that commutes with the comparisons of the colours,
also if other colours act before. -/
def ComparedLetters.Restricts (l : ComparedLetters R₁ R₂ C T₁ T₂) {Y : PlainOperator.{u + 1}}
    {h₁ : P₁.obj T₁ = Y.points} {h₂ : P₂.obj T₂ = Y.points}
    (d : Comparison R₁ R₂ moduleOutputs ⟨Y, T₁, h₁⟩ ⟨Y, T₂, h₂⟩) : Prop :=
  ∀ (i) {Z : PlainOperator.{u + 1}} (q : Y ⟶ Z) (h₁' h₂')
    (e₁ : P₁.IsHomLift (PlainOperator.colours.map q) (l.toLeft i))
    (e₂ : P₂.IsHomLift (PlainOperator.colours.map q) (l.toRight i)),
    d.Commutes ((l.comparison i).app h₁' h₂') ⟨q, l.toLeft i, e₁⟩ ⟨q, l.toRight i, e₂⟩

end SatakeTheory.MainEquivalence

end
