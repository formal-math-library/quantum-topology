/-
Bracketed expressions as the cells of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.DegreeCategory
import Canon.StatementNotions.Dicategory.HomBicategory
import Mathlib.Algebra.Group.PUnit

/-!
# Bracketed expressions as cells

A dicategory object in symmetric monoidal categories whose cells are formal expressions. Composites,
tensor products, identities and units are written down and nothing is simplified, but there is
exactly one isomorphism between any two cells of the same dimension. So brackets, order and units
can be read off, although all of them are isomorphic.

## Main definitions

* `StatementNotions.Brackets.dicategory`: the dicategory object.
* `StatementNotions.Brackets.ofExpression`: an expression as a 1-morphism.
* `StatementNotions.Brackets.ends`: the two expressions of a 2-morphism.
-/

noncomputable section

namespace StatementNotions.Brackets

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory DegreeCategory

/-- A formal expression. -/
inductive Expression where
  /-- A letter. -/
  | letter (n : ℕ)
  /-- The unit of the tensor product. -/
  | unit
  /-- The tensor product of two expressions. -/
  | tensor (x y : Expression)
  /-- An identity. -/
  | identity
  /-- The composite of two expressions. -/
  | comp (x y : Expression)

/-! ### The dicategory object -/

/-- An expression between two others. -/
structure Arrow where
  /-- The source. -/
  src : Expression
  /-- The target. -/
  tgt : Expression
  /-- The expression. -/
  val : Expression

/-- Two parallel expressions. -/
structure Cell where
  /-- The source of both. -/
  src : Expression
  /-- The target of both. -/
  tgt : Expression
  /-- The first expression. -/
  top : Expression
  /-- The second expression. -/
  bottom : Expression

instance : MulOne Expression where
  one := .unit
  mul := .tensor

instance : MulOne Arrow where
  one := ⟨1, 1, 1⟩
  mul D E := ⟨D.src * E.src, D.tgt * E.tgt, D.val * E.val⟩

instance : MulOne Cell where
  one := ⟨1, 1, 1, 1⟩
  mul h k := ⟨h.src * k.src, h.tgt * k.tgt, h.top * k.top, h.bottom * k.bottom⟩

/-- The symmetric monoidal category with the elements of `A` as objects and unique morphisms. -/
abbrev points (A : Type) [MulOne A] : smc.{0, 0}.Obj := obj (1 : A →* Unit)

/-- The isomorphism of two elements. -/
abbrev link {A : Type} [MulOne A] (x y : DegreeCategory (1 : A →* Unit)) : x ≅ y := iso rfl

/-- A morphism with equal ends is an identity. -/
theorem isEqToHom {A : Type} [MulOne A] {x y : DegreeCategory (1 : A →* Unit)} (f : x ⟶ y)
    (h : x = y) : IsEqToHom f :=
  ⟨h, Subsingleton.elim _ _⟩

/-- A map as a symmetric monoidal functor. -/
abbrev ofMap {X : smc.{0, 0}.Obj} {A : Type} [MulOne A] (f : X.carrier → A) : X ⟶ points A :=
  homMk f (fun _ => rfl) rfl fun _ _ => rfl

/-- Expressions, expressions between two others, and pairs of these. -/
abbrev cells : Cells smc.{0, 0} where
  C₀ := points Expression
  C₁ := points Arrow
  C₂ := points Cell
  s₀ := ofMap fun D => D.val.src
  t₀ := ofMap fun D => D.val.tgt
  s₁ := ofMap fun h => ⟨h.val.src, h.val.tgt, h.val.top⟩
  t₁ := ofMap fun h => ⟨h.val.src, h.val.tgt, h.val.bottom⟩
  target_source := hom_ext fun _ => rfl
  target_target := hom_ext fun _ => rfl
  isIso₀ f := (iso f.down).isIso_hom
  isIso₁ f := (iso f.down).isIso_hom
  fibration₁ D a b _ _ := ⟨⟨a.val, b.val, D.val.val⟩, link _ _, rfl, rfl, rfl, rfl⟩
  fibration₂ _ D E _ _ hs ht :=
    ⟨⟨D.val.src, D.val.tgt, D.val.val, E.val.val⟩, link _ _, rfl, by
      obtain ⟨-, h, -⟩ := hs
      obtain ⟨-, h', -⟩ := ht
      obtain ⟨⟨a, b, w⟩⟩ := E
      obtain rfl : a = _ := congrArg DegreeCategory.val h
      obtain rfl : b = _ := congrArg DegreeCategory.val h'
      rfl, rfl, rfl⟩

/-- Composites and identities are written down. -/
abbrev operations : Operations smc.{0, 0} where
  toCells := cells
  id₁ := ofMap fun a => ⟨a.val, a.val, .identity⟩
  id₁_source := hom_ext fun _ => rfl
  id₁_target := hom_ext fun _ => rfl
  hcomp := ofMap fun x => ⟨x.fst.val.src, x.snd.val.tgt, .comp x.fst.val.val x.snd.val.val⟩
  hcomp_source := hom_ext fun _ => rfl
  hcomp_target := hom_ext fun _ => rfl
  id₂ := ofMap fun D => ⟨D.val.src, D.val.tgt, D.val.val, D.val.val⟩
  id₂_source := hom_ext fun _ => rfl
  id₂_target := hom_ext fun _ => rfl
  vcomp := ofMap fun x => ⟨x.fst.val.src, x.fst.val.tgt, x.fst.val.top, x.snd.val.bottom⟩
  vcomp_source := hom_ext fun _ => rfl
  vcomp_target := hom_ext fun x =>
    congrArg (fun D => (⟨D.val.src, D.val.tgt, x.snd.val.bottom⟩ : Arrow)) x.eq
  whiskerR := ofMap fun x => ⟨x.fst.val.src, x.snd.val.tgt, .comp x.fst.val.top x.snd.val.val,
    .comp x.fst.val.bottom x.snd.val.val⟩
  whiskerR_source := hom_ext fun _ => rfl
  whiskerR_target := hom_ext fun _ => rfl
  whiskerL := ofMap fun x => ⟨x.fst.val.src, x.snd.val.tgt, .comp x.fst.val.val x.snd.val.top,
    .comp x.fst.val.val x.snd.val.bottom⟩
  whiskerL_source := hom_ext fun _ => rfl
  whiskerL_target := hom_ext fun _ => rfl
  leftId := ofMap fun D => ⟨D.val.src, D.val.tgt, .comp .identity D.val.val, D.val.val⟩
  leftId_source := hom_ext fun _ => rfl
  leftId_target := hom_ext fun _ => rfl
  rightId := ofMap fun D => ⟨D.val.src, D.val.tgt, .comp D.val.val .identity, D.val.val⟩
  rightId_source := hom_ext fun _ => rfl
  rightId_target := hom_ext fun _ => rfl

/-- The structure isomorphisms. -/
abbrev transformations : Transformations smc.{0, 0} where
  toOperations := operations
  topId _ := link _ _
  bottomId _ := link _ _
  vassoc _ _ _ _ _ := link _ _
  expandR _ _ _ := link _ _
  expandL _ _ _ := link _ _
  topId_source _ := isEqToHom _ rfl
  topId_target _ := isEqToHom _ rfl
  bottomId_source _ := isEqToHom _ rfl
  bottomId_target _ := isEqToHom _ rfl
  vassoc_source _ _ _ _ _ := isEqToHom _ rfl
  vassoc_target _ _ _ _ _ := isEqToHom _ rfl
  expandR_source _ _ _ := isEqToHom _ rfl
  expandR_target _ _ _ := isEqToHom _ rfl
  expandL_source _ _ _ := isEqToHom _ rfl
  expandL_target _ _ _ := isEqToHom _ rfl
  topId_isTwoIso := isTwoIso
  bottomId_isTwoIso := isTwoIso
  vassoc_isTwoIso := isTwoIso
  expandR_isTwoIso := isTwoIso
  expandL_isTwoIso := isTwoIso
  dewhiskerR _ _ _ _ _ := link _ _
  dewhiskerL _ _ _ _ _ := link _ _
  switch _ _ _ := link _ _
  dewhiskerR_source _ _ _ _ _ := isEqToHom _ rfl
  dewhiskerR_target _ _ _ _ _ := isEqToHom _ rfl
  dewhiskerL_source _ _ _ _ _ := isEqToHom _ rfl
  dewhiskerL_target _ _ _ _ _ := isEqToHom _ rfl
  switch_source _ _ _ := isEqToHom _ rfl
  switch_target _ _ _ := isEqToHom _ rfl
  dewhiskerR_isTwoIso := isTwoIso
  dewhiskerL_isTwoIso := isTwoIso
  switch_isTwoIso := isTwoIso
  whiskerAssocR _ _ _ _ _ := link _ _
  whiskerAssocL _ _ _ _ _ := link _ _
  whiskerAssocM _ _ _ _ _ := link _ _
  hassoc _ _ _ _ _ := link _ _
  hassoc_source _ _ _ _ _ := isEqToHom _ rfl
  hassoc_target _ _ _ _ _ := isEqToHom _ rfl
  whiskerAssocR_source _ _ _ _ _ := ⟨rfl, rfl, rfl⟩
  whiskerAssocL_source _ _ _ _ _ := ⟨rfl, rfl, rfl⟩
  whiskerAssocM_source _ _ _ _ _ := ⟨rfl, rfl, rfl⟩
  whiskerAssocR_target _ _ _ _ _ := ⟨rfl, rfl, rfl⟩
  whiskerAssocL_target _ _ _ _ _ := ⟨rfl, rfl, rfl⟩
  whiskerAssocM_target _ _ _ _ _ := ⟨rfl, rfl, rfl⟩
  whiskerAssocR_isTwoIso := isTwoIso
  whiskerAssocL_isTwoIso := isTwoIso
  whiskerAssocM_isTwoIso := isTwoIso
  hassoc_isTwoIso := isTwoIso
  passL _ := link _ _
  passR _ := link _ _
  swap _ := link _ _
  idExpandL _ _ _ := link _ _
  idExpandR _ _ _ := link _ _
  flip _ _ _ := link _ _
  passL_source _ := isEqToHom _ rfl
  passL_target _ := isEqToHom _ rfl
  passR_source _ := isEqToHom _ rfl
  passR_target _ := isEqToHom _ rfl
  swap_source _ := isEqToHom _ rfl
  swap_target _ := isEqToHom _ rfl
  idExpandL_source _ _ _ := ⟨rfl, rfl, rfl⟩
  idExpandL_target _ _ _ := isEqToHom _ rfl
  idExpandR_source _ _ _ := ⟨rfl, rfl, rfl⟩
  idExpandR_target _ _ _ := isEqToHom _ rfl
  flip_source _ _ _ := ⟨rfl, rfl, rfl⟩
  flip_target _ _ _ := isEqToHom _ rfl
  passL_isTwoIso := isTwoIso
  passR_isTwoIso := isTwoIso
  swap_isTwoIso := isTwoIso
  idExpandL_isTwoIso := isTwoIso
  idExpandR_isTwoIso := isTwoIso
  flip_isTwoIso := isTwoIso

/-- All diagrams commute. -/
theorem coherent :
    VerticalCoherence transformations ∧ CompositionCoherence transformations ∧
      AssociatorCoherence transformations ∧ PentagonCoherence transformations ∧
      PassCoherence transformations ∧ SwitchIdentityCoherence transformations ∧
      IdentityExpansionCoherence transformations := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals constructor <;> intro <;> intros <;> exact Subsingleton.elim _ _

/-- Every family of 2-cells is invertible. -/
theorem isInvertibleFamily (u : cells.C₁ ⟶ cells.C₂) : IsInvertibleFamily transformations u :=
  ⟨ofMap fun D => ⟨(Hom.obj u D).val.src, (Hom.obj u D).val.tgt, (Hom.obj u D).val.bottom,
      (Hom.obj u D).val.top⟩, hom_ext fun _ => rfl, hom_ext fun _ => rfl,
    fun _ => link _ _, fun _ => link _ _, isTwoIso, isTwoIso,
    fun _ => isEqToHom _ rfl, fun _ => isEqToHom _ rfl, fun _ => isEqToHom _ rfl,
    fun _ => isEqToHom _ rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Bracketed expressions as the cells of a dicategory object in symmetric monoidal categories. -/
def dicategory : Dicategory smc.{0, 0} where
  toTransformations := transformations
  leftId_invertible := isInvertibleFamily _
  rightId_invertible := isInvertibleFamily _
  vertical := coherent.1
  composition := coherent.2.1
  associator := coherent.2.2.1
  pentagon := coherent.2.2.2.1
  pass := coherent.2.2.2.2.1
  switchIdentity := coherent.2.2.2.2.2.1
  identityExpansion := coherent.2.2.2.2.2.2

/-! ### Morphisms -/

variable {a b : ZeroCell dicategory} {D E : HomBicategory dicategory a b}

/-- An expression as a 1-morphism. -/
def ofExpression (a b : ZeroCell dicategory) (x : Expression) : HomBicategory dicategory a b :=
  ⟨(⟨⟨a.val, b.val, x⟩⟩ : DegreeCategory (1 : Arrow →* Unit)), rfl, rfl⟩

/-- The expression of a 1-morphism. -/
def expression (D : HomBicategory dicategory a b) : Expression :=
  Arrow.val (DegreeCategory.val (d := (1 : Arrow →* Unit)) D.1)

/-- The source and the target of a 2-morphism as expressions. -/
def ends (h : D ⟶ E) : Expression × Expression :=
  let x := DegreeCategory.val (d := (1 : Cell →* Unit)) h.1
  (x.top, x.bottom)

/-- A 2-morphism goes from the expression of its source to that of its target. -/
theorem ends_eq (h : D ⟶ E) : ends h = (expression D, expression E) :=
  Prod.ext (congrArg (fun x => Arrow.val (DegreeCategory.val (d := (1 : Arrow →* Unit)) x)) h.2.1)
    (congrArg (fun x => Arrow.val (DegreeCategory.val (d := (1 : Arrow →* Unit)) x)) h.2.2)

/-- The common source and target of two isomorphic 2-morphisms, as expressions. -/
def corners {h k : D ⟶ E} (_ : h ≅ k) : Expression × Expression := ends h

/-- An isomorphism of 2-morphisms is between those from `D` to `E`. -/
theorem corners_eq {h k : D ⟶ E} (x : h ≅ k) : corners x = (expression D, expression E) :=
  ends_eq h

end StatementNotions.Brackets
