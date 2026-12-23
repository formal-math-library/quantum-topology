import Canon.Lemmas.SatakeTheory.Tori.Orbit.AdjointEdges

/-!
# One colour acting on a module at all its labels

Operations between modules with labels are compared with the action of one further colour at these
labels: what acts after this colour is first convolved with it.

## Main definitions and results

* `SatakeTheory.LabelledOperator.labelled`: a module whose labels are the new ones.
* `SatakeTheory.LabelledOperator.actOn`: a first colour acts on it.
* `SatakeTheory.LabelledOperator.absorb`: what acts is convolved with the first colour.
* `SatakeTheory.LabelledOperator.absorb_comp_actOn`: both ways to act agree.
* `SatakeTheory.LabelledOperator.toLabelled`: a module is pulled back to the new labels.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory.LabelledOperator

/-- Colours and a module whose labels are the new ones. -/
@[reducible] def labelled (P : FactorisationOperad.{w}) (m : ℕ) : LabelledOperator.{w} :=
  ⟨⟨P, m + 1⟩, m, fun i => i⟩

variable {P Q : FactorisationOperad.{w}} {m n : ℕ}

/-- A first colour acts on the module at its labels. -/
def actOn (P : FactorisationOperad.{w}) (m : ℕ) : labelled (withModule P m) m ⟶ labelled P m :=
  { operator := { actFirst P m with label := fun i => i }
    label := fun i => i
    surjective := Function.surjective_id
    comm := fun _ => rfl : Hom (labelled (withModule P m) m) (labelled P m) }

/-- The labels of the module are those of the operation. -/
theorem label_eq (f : labelled P m ⟶ labelled Q n) :
    Hom.label f = HeckeActionOperad.Hom.label (operation f) :=
  funext fun i => Hom.comm f i

/-- An operation with a first colour, with which what acts is convolved. -/
def absorb (f : labelled P m ⟶ labelled Q n) :
    labelled (withModule P m) m ⟶ labelled (withModule Q n) n :=
  { operator := HeckeActionOperad.ofPoints
      (withModuleMap (operation f) (label_eq f ▸ Hom.surjective f))
      (HeckeActionOperad.Hom.label (operation f))
    label := Hom.label (X := labelled P m) (Y := labelled Q n) f
    surjective := Hom.surjective (X := labelled P m) (Y := labelled Q n) f
    comm := Hom.comm (X := labelled P m) (Y := labelled Q n) f :
      Hom (labelled (withModule P m) m) (labelled (withModule Q n) n) }

/-- **Acting after a first colour** is the action of the convolution. -/
theorem absorb_comp_actOn (f : labelled P m ⟶ labelled Q n) :
    absorb f ≫ actOn Q n = actOn P m ≫ f := by
  have h := ofPoints_comp_actFirst (operation f) (label_eq f ▸ Hom.surjective f)
  exact Hom.ext (X := labelled (withModule P m) m) (Y := labelled Q n)
    (HeckeActionOperad.Hom.ext_of (congrArg HeckeActionOperad.Hom.points h :)
      (congrArg HeckeActionOperad.Hom.scalars h :)
      (fun a => (congrFun (congrArg HeckeActionOperad.Hom.act h) a :)) rfl fun a a' =>
        iff_of_eq (congrFun₂ (congrArg HeckeActionOperad.Hom.before h) a a' :)) rfl

/-- A module is pulled back to the new labels. -/
def toLabelled (X : LabelledOperator.{w}) : X ⟶ labelled X.operator.points X.card :=
  { operator := toRelabel.app X
    label := fun i => i
    surjective := Function.surjective_id
    comm := fun _ => rfl : Hom X (labelled X.operator.points X.card) }

/-- An operation on the modules pulled back to the new labels. -/
def mapLabelled {X Y : LabelledOperator.{w}} (f : X ⟶ Y) :
    labelled X.operator.points X.card ⟶ labelled Y.operator.points Y.card :=
  { operator := relabelMap (X := X) (Y := Y) f
    label := Hom.label (X := X) (Y := Y) f
    surjective := Hom.surjective (X := X) (Y := Y) f
    comm := fun _ => rfl : Hom (labelled X.operator.points X.card)
      (labelled Y.operator.points Y.card) }

/-- The pullback to the new labels is natural. -/
theorem toLabelled_naturality {X Y : LabelledOperator.{w}} (f : X ⟶ Y) :
    f ≫ toLabelled Y = toLabelled X ≫ mapLabelled f :=
  Hom.ext (X := X) (Y := labelled Y.operator.points Y.card) (toRelabel.naturality f) rfl

/-- Pulling a module back to the new labels, without the colours. -/
theorem toLabelled_comp_toModuleAlone (X : LabelledOperator.{w}) :
    toLabelled X ≫ toModuleAlone (labelled X.operator.points X.card) =
      toModuleAlone X ≫ toLabelled X.moduleAlone := by
  refine Hom.ext (X := X) (Y := labelled ⟨FinPtd.of 0, Fin.elim0⟩ X.card)
    ((ModuleFibre.ofPoints_comp_forgetColours (𝟙 X.operator.points) X.label).trans ?_) rfl
  rfl

/-- Equal operations with the module as a colour. -/
theorem withModuleMap_congr {f g : (⟨P, MarkedFin.of 0, m + 1⟩ : HeckeActionOperad.{w}) ⟶
      ⟨Q, MarkedFin.of 0, n + 1⟩} (h : f = g) (hf hg) :
    withModuleMap f hf = withModuleMap g hg := by
  subst h
  rfl

/-- Pulling a module alone back to the new labels is the identity on colours. -/
theorem colours_map_toLabelled (n m : ℕ) (l : Fin n → Fin (m + 1)) :
    colours.{w}.map (toLabelled ⟨PlainOperator.moduleObject n, m, l⟩) =
      colours.map (toModuleAlone ⟨PlainOperator.moduleObject n, m, l⟩) := by
  let X : LabelledOperator.{w} := ⟨PlainOperator.moduleObject n, m, l⟩
  have h : relabelMap (toLabelled X) = relabelMap (toModuleAlone X) :=
    hom_moduleObject_ext rfl (fun a => Fin.elim0 a) rfl fun a => Fin.elim0 a
  exact withModuleMap_congr h Function.surjective_id Function.surjective_id

/-- A change of the labels of a module alone. -/
def changeLabels (l : Fin (m + 1) → Fin (n + 1)) (hl : Function.Surjective l) :
    labelled.{w} ⟨FinPtd.of 0, Fin.elim0⟩ m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ n :=
  { operator := HeckeActionOperad.ofPoints (𝟙 _) l
    label := l
    surjective := hl
    comm := fun _ => rfl : Hom (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) }

/-- Bijective changes of labels are isomorphisms. -/
theorem isIso_changeLabels {l : Fin (m + 1) → Fin (n + 1)} (hl : Function.Bijective l) :
    IsIso (changeLabels.{w} l hl.surjective) := by
  obtain ⟨k, hk, hk'⟩ := Function.bijective_iff_has_inverse.1 hl
  refine ⟨changeLabels k fun i => ⟨l i, hk i⟩, ?_, ?_⟩
  · exact Hom.ext (X := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (Y := labelled _ m)
      (hom_moduleObject_ext rfl (fun a => Fin.elim0 a) (funext hk) fun a => Fin.elim0 a) (funext hk)
  · exact Hom.ext (X := labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (Y := labelled _ n)
      (hom_moduleObject_ext rfl (fun a => Fin.elim0 a) (funext hk') fun a => Fin.elim0 a)
      (funext hk')

/-- Convolving with a first colour, without the colours. -/
theorem absorb_comp_toModuleAlone (f : labelled P m ⟶ labelled Q n) :
    absorb f ≫ toModuleAlone (labelled (withModule Q n) n) =
      toModuleAlone (labelled (withModule P m) m) ≫
        changeLabels (Hom.label f) (Hom.surjective f) := by
  refine Hom.ext (X := labelled (withModule P m) m) (Y := labelled ⟨FinPtd.of 0, Fin.elim0⟩ n)
    ((ModuleFibre.ofPoints_comp_forgetColours _ _).trans ?_) rfl
  rw [← label_eq]
  rfl

/-- Cartesian operations keep the new labels, up to a bijection. -/
theorem bijective_label {S T : LabelledOperator.{w}} (f : S ⟶ T)
    (hf : proj.IsCartesian (proj.map f) f) : Function.Bijective (Hom.label f) := by
  let i := Functor.IsCartesian.domainUniqueUpToIso proj (proj.map f) (T.restrictMap (proj.map f)) f
  have h : i.hom ≫ T.restrictMap (proj.map f) = f :=
    Functor.IsCartesian.fac proj (proj.map f) (T.restrictMap (proj.map f)) f
  have h' : Hom.label f = Hom.label i.hom := congrArg Hom.label h.symm
  exact h' ▸ Function.bijective_iff_has_inverse.2
    ⟨Hom.label (X := T.restrict (proj.map f)) (Y := S) i.inv,
      fun a => (congrFun (congrArg Hom.label i.hom_inv_id) a :),
      fun a => (congrFun (congrArg Hom.label i.inv_hom_id) a :)⟩

end SatakeTheory.LabelledOperator

end
