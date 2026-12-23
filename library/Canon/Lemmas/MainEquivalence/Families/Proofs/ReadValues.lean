import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadLabels
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.PairSlots

/-!
# Actions of base colours as maps from tensor products

Let the objects over operators of Hecke actions without Hecke colours, with labels, be read as
tuples of sheaves on spaces with points.  An action of a base colour on a module is a map from the
tensor product of their readings.

## Main definitions and results

* `SatakeTheory.MainEquivalence.BasePair`: a base colour beside a module, read as two sheaves.
* `SatakeTheory.MainEquivalence.BasePair.value`: an action as a map from the tensor product.
* `SatakeTheory.MainEquivalence.BasePair.existsUnique_action`: each map is one.
* `SatakeTheory.MainEquivalence.BasePair.value_square`: squares of actions over maps of labels.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace BaseSlots

variable {r s t : ℕ} (e : Fin (r + 1) → Fin t) (l : Fin s → Fin t)

/-- A base colour beside a module, with labels in a common set. -/
@[reducible] def pairSlots : BaseSlots.{u} (Fin t) :=
  ⟨CommonSlots.pairSlots false e l, fun _ => rfl⟩

variable {e l}

/-- The colour is forgotten. -/
def pairToModule : pairSlots.{u} e l ⟶ (relabel l).obj (moduleAlone s) :=
  ObjectProperty.homMk CommonSlots.pairToModule

/-- The colour acts. -/
def pairToValue : pairSlots.{u} e l ⟶ moduleAlone t :=
  ObjectProperty.homMk CommonSlots.pairToValue

end BaseSlots

open BaseSlots BundleRead

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} (T : BundleRead G P Z I) {r s t r' s' t' : ℕ}

/-- A base colour beside a module: at the labels `e` the colour is read as the sheaf `C`, and the
labels of the module `M` go to `l`. -/
structure BasePair (e : Fin (r + 1) → Fin t) (l : Fin s → Fin t) (y : 𝒴)
    (C : sheafColours (G.space t)) (M : ℳ s) where
  obj_eq : P.obj y = ModuleFibre.withModule (oneColour r false) s
  /-- The colour. -/
  colour : T.Op ⟨BaseSlots.pairSlots e l, y, obj_eq⟩ C
  isUniversalArrow_colour : IsUniversalArrow (Z t) colour
  positions_colour : colour.positions = eqToHom (Functor.congr_obj (T.read_comp t) _) ≫
    CommonSlots.pairColour.{u} false e l
  /-- The module. -/
  module : y ⟶ (T.module s).obj M
  isStronglyCocartesian_module :
    P.IsStronglyCocartesian (forgetColours (oneColour r false) s) module

namespace BasePair

variable {T} {e : Fin (r + 1) → Fin t} {l : Fin s → Fin t} {y : 𝒴} {C : sheafColours (G.space t)}
  {M : ℳ s} (x : BasePair T e l y C M) {N N' : ℳ t}

/-- The pair with its labels. -/
@[reducible] def object : BaseChange (BaseSlots.forget.{u} (Fin t)) P :=
  ⟨BaseSlots.pairSlots e l, y, x.obj_eq⟩

/-- The module as an operation. -/
@[reducible] def moduleOp : T.Op x.object ((G.pullSheaves l).obj ((I s).obj M)) :=
  T.ofHom l ⟨BaseSlots.pairToModule, x.module, x.isStronglyCocartesian_module.toIsHomLift⟩

/-- An action of the colour on the module, as a map with labels. -/
@[reducible] def action {a : y ⟶ (T.module t).obj N} (ha : P.IsHomLift (pairAction false e l) a) :
    x.object ⟶ (T.point t).obj N :=
  ⟨BaseSlots.pairToValue, a, ha⟩

theorem isUniversalArrow_moduleOp : IsUniversalArrow (Z t) x.moduleOp :=
  T.isUniversalArrow_ofHom x.isStronglyCocartesian_module

theorem positions_moduleOp : x.moduleOp.positions =
    eqToHom (Functor.congr_obj (T.read_comp t) x.object) ≫ HeckeActionOperad.toFinPtd.map
      (CommonSlots.pairToModule.{u} (b := false) (e := e) (l := l)).1 :=
  T.positions_ofHom _

theorem disjoint_ops : Operators.Disjoint x.colour.positions x.moduleOp.positions := by
  rw [positions_colour, positions_moduleOp]
  exact CommonSlots.disjoint_pairSlots.comp _

theorem union_ops : union x.colour.positions x.moduleOp.positions =
    eqToHom (Functor.congr_obj (T.read_comp t) x.object) ≫ HeckeActionOperad.toFinPtd.map
      (CommonSlots.pairToValue.{u} (b := false) (e := e) (l := l)).1 := by
  rw [positions_colour, positions_moduleOp]
  exact (comp_union _ _ _).symm.trans (congrArg (_ ≫ ·) CommonSlots.union_pairSlots.symm)

/-- An action is a map from the tensor product. -/
theorem existsUnique_value {a : y ⟶ (T.module t).obj N}
    (ha : P.IsHomLift (pairAction false e l) a) :
    ∃! v, OpTo.IsValue x.colour x.moduleOp (T.ofModule (x.action ha)) v :=
  OpTo.existsUnique_isValue x.disjoint_ops x.isUniversalArrow_colour x.isUniversalArrow_moduleOp
    ((T.positions_ofModule (x.action ha)).trans x.union_ops.symm)

/-- **The value of an action**: a map from the tensor product of the colour and the module. -/
def value {a : y ⟶ (T.module t).obj N} (ha : P.IsHomLift (pairAction false e l) a) :
    C ⊗ (G.pullSheaves l).obj ((I s).obj M) ⟶ (I t).obj N :=
  (x.existsUnique_value ha).choose

theorem isValue {a : y ⟶ (T.module t).obj N} (ha : P.IsHomLift (pairAction false e l) a) :
    OpTo.IsValue x.colour x.moduleOp (T.ofModule (x.action ha)) (x.value ha) :=
  (x.existsUnique_value ha).choose_spec.1

theorem value_eq {a : y ⟶ (T.module t).obj N} (ha : P.IsHomLift (pairAction false e l) a) {v}
    (hv : OpTo.IsValue x.colour x.moduleOp (T.ofModule (x.action ha)) v) : x.value ha = v :=
  (x.existsUnique_value ha).unique (x.isValue ha) hv

/-- Values followed by maps of modules. -/
theorem value_comp {a : y ⟶ (T.module t).obj N} (ha : P.IsHomLift (pairAction false e l) a)
    (h : N ⟶ N') (ha' : P.IsHomLift (pairAction false e l) (a ≫ (T.module t).map h)) :
    x.value ha' = x.value ha ≫ (I t).map h := by
  have e : x.action ha' = x.action ha ≫ (T.point t).map h :=
    BaseChange.Hom.ext (Category.comp_id _).symm rfl
  exact x.value_eq ha' ((congrArg (OpTo.IsValue _ _ · _) ((congrArg T.ofModule e).trans
    (T.ofModule_map _ h))).mpr ((x.isValue ha).comp_map ((I t).map h)))

/-- **The value of a colour on a module is the tensor product.** -/
theorem isIso_value {a : y ⟶ (T.module t).obj N}
    (ha : P.IsStronglyCocartesian (pairAction false e l) a) : IsIso (x.value ha.toIsHomLift) :=
  (x.isValue ha.toIsHomLift).isIso x.isUniversalArrow_colour x.isUniversalArrow_moduleOp
    (T.isUniversalArrow_ofModule (f := x.action ha.toIsHomLift) ha)

/-- **Actions are maps from the tensor product.** -/
theorem existsUnique_action (v : C ⊗ (G.pullSheaves l).obj ((I s).obj M) ⟶ (I t).obj N) :
    ∃! a : y ⟶ (T.module t).obj N,
      ∃ ha : P.IsHomLift (pairAction false e l) a, x.value ha = v := by
  have hw : OpTo.IsValue x.colour x.moduleOp
    ((x.colour.tensor x.moduleOp x.disjoint_ops).map v) v := ⟨x.disjoint_ops, rfl⟩
  obtain ⟨⟨_, a, h⟩, ⟨rfl, ha⟩, hu⟩ := T.existsUnique_ofModule (x := x.object) (M := N)
    BaseSlots.pairToValue (hw.positions.trans x.union_ops)
  refine ⟨a, ⟨h, x.value_eq h ((congrArg (OpTo.IsValue _ _ · v) ha).mpr hw)⟩, ?_⟩
  rintro a' ⟨h', rfl⟩
  exact congrArg (·.total) (hu (x.action h') ⟨rfl, (x.isValue h').2.symm⟩)

variable {φ : Fin t → Fin t'} {e' : Fin (r' + 1) → Fin t'} {l' : Fin s' → Fin t'} {y' : 𝒴}
  {C' : sheafColours (G.space t')} {M' : ℳ s'} (x' : BasePair T e' l' y' C' M') {K : ℳ t'}

private theorem eq_of_isHomLift {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {r s : D}
    {f g : r ⟶ s} {a b : C} {θ θ' : a ⟶ b} (hf : p.IsHomLift f θ) (hg : p.IsHomLift g θ')
    (h : θ = θ') : f = g := by
  subst h
  exact (IsHomLift.fac p f θ).trans (IsHomLift.fac p g θ).symm

/-- **Squares of actions over maps of labels** are squares of values. -/
theorem value_square (p : (relabelObjects P φ).obj x.object ⟶ x'.object)
    {α : (G.pullSheaves φ).obj C ⟶ C'}
    (hα : OpTo.comp ((T.read t').map p) x'.colour = OpTo.map (T.relabel φ x.colour) α)
    {β : (G.pullSheaves φ).obj ((G.pullSheaves l).obj ((I s).obj M)) ⟶
      (G.pullSheaves l').obj ((I s').obj M')}
    (hβ : OpTo.comp ((T.read t').map p) x'.moduleOp = OpTo.map (T.relabel φ x.moduleOp) β)
    {a : y ⟶ (T.module t).obj N} (ha : P.IsHomLift (pairAction false e l) a)
    {a' : y' ⟶ (T.module t').obj K} (ha' : P.IsHomLift (pairAction false e' l') a')
    {f : (T.module t).obj N ⟶ (T.module t').obj K}
    (hf : P.IsHomLift (CommonSlots.changeLabels φ).1 f)
    (h : a ≫ f = p.total ≫ a') :
    μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map (x.value ha) ≫ sheafHom hf =
      (α ⊗ₘ β) ≫ x'.value ha' := by
  have hv : OpTo.comp ((T.read t').map p) (T.ofModule (x'.action ha')) =
      OpTo.map (T.relabel φ (T.ofModule (x.action ha))) (sheafHom hf) := by
    have e : p ≫ x'.action ha' = (relabelObjects P φ).map (x.action ha) ≫ labelled hf :=
      BaseChange.Hom.ext (ObjectProperty.hom_ext _ (Subtype.ext (eq_of_isHomLift
        (p ≫ x'.action ha').isHomLift
          ((relabelObjects P φ).map (x.action ha) ≫ labelled hf).isHomLift h.symm))) h.symm
    refine Eq.trans ?_ ((congrArg T.ofModule e).trans ((ofModule_comp_labelled _ hf).trans
      (congrArg (OpTo.map · _) (T.relabel_ofModule φ (x.action ha)).symm)))
    exact ((congrArg (· ≫ _) ((T.read t').map_comp p _)).trans (Category.assoc _ _ _)).symm
  have hs := T.isValue_relabel φ (x.isValue ha)
  exact (Category.assoc _ _ _).symm.trans (hs.square (x'.isValue ha')
    (T.isUniversalArrow_relabel φ x.isUniversalArrow_colour)
      (T.isUniversalArrow_relabel φ x.isUniversalArrow_moduleOp) _ hα hβ hv)

end BasePair

end SatakeTheory.MainEquivalence

end
