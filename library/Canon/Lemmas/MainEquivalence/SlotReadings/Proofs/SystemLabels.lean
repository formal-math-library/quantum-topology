import Canon.Lemmas.MainEquivalence.SlotReadings.OperationValues
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemComparisons
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemModules
import Canon.Lemmas.SatakeTheory.ModuleFibre.ColourActions

/-!
# Maps of modules over maps of labels

Let objects over operators of Hecke actions with labels be read as tuples of sheaves on local
systems with points.  A map of modules over a map of their labels is a map from the pullback of the
first sheaf to the second.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SystemOp.ofModule`: the readings of maps to modules.
* `SatakeTheory.MainEquivalence.SystemReading.labelHom`: the map of sheaves of a map of modules.
* `SatakeTheory.MainEquivalence.SystemReading.existsUnique_labelled`: each map of sheaves is one.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots SystemOp

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading hm X W P' O} {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} (T : SystemReading R P c Z) {l m n : ℕ}

section Equalities

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)]

private theorem isHomLift_comp_eqToHom {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D}
    {r s : D} {f : r ⟶ s} {a b c : C} {g : a ⟶ b} (h : p.IsHomLift f g) (e : b = c) :
    p.IsHomLift f (g ≫ eqToHom e) := by
  subst e
  simpa using h

private theorem comp_conj_eqToHom {C : Type*} [Category* C] {a b c d e : C} (p : a ⟶ b) (h : b = c)
    (f : c ⟶ d) (h' : e = d) :
    (p ≫ eqToHom h ≫ f ≫ eqToHom h'.symm) ≫ eqToHom h' = (p ≫ eqToHom h) ≫ f := by
  subst h h'
  simp

private theorem isUniversalArrow_eqToHom {C : Type*} [Category* C] (p : C ⥤ FinPtd.{u + 1})
    {a b : C} (h : a = b) : IsUniversalArrow p (eqToHom h) :=
  isUniversalArrow_of_isIso _

private theorem eqToHom_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b c : C}
    {r s t : D} {q : r ⟶ s} (f : a ⟶ b) (h : b = c) (h₁ : r = F.obj a) (h₂ : F.obj c = t)
    (h₃ : s = F.obj b) (h₄ : s = t) (e : q = eqToHom h₁ ≫ F.map f ≫ eqToHom h₃.symm) :
    eqToHom h₁ ≫ F.map (f ≫ eqToHom h) ≫ eqToHom h₂ = q ≫ eqToHom h₄ := by
  subst h e h₂ h₁
  simp

end Equalities

namespace SystemOp

variable {x : BaseChange (forget.{u + 1} (Fin n)) P}
  {A B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}

/-- The reading of a map to a module with its own labels. -/
abbrev ofModule (f : x ⟶ (T.point n).obj A) : SystemOp T x A :=
  (T.read n).map ((levelObjects P 0 n).map f) ≫ eqToHom (T.read_point A)

theorem positions_ofModule (f : x ⟶ (T.point n).obj A) : (ofModule T f).positions =
    eqToHom (Functor.congr_obj (T.read_comp n) ((levelObjects P 0 n).obj x)) ≫
      HeckeActionOperad.toFinPtd.map f.base.1 :=
  selection_of_isHomLift (x := (systemReadings T n).obj A) _
    (isHomLift_comp_eqToHom (T.isHomLift_slots f) (T.read_point A))

theorem ofModule_map (f : x ⟶ (T.point n).obj A) (s : A ⟶ B) :
    ofModule T (f ≫ (T.point n).map s) = OpTo.map (ofModule T f) s :=
  (congrArg (· ≫ eqToHom _) (((T.slots n).map_comp _ _).trans
    (congrArg (_ ≫ ·) (T.slots_map_point s)))).trans (comp_conj_eqToHom _ _ _ _)

theorem isUniversalArrow_ofModule {f : x ⟶ (T.point n).obj A}
    (hf : P.IsStronglyCocartesian f.base.1 f.total) : IsUniversalArrow (Z n) (ofModule T f) :=
  (T.isUniversalArrow_slots hf).comp (isUniversalArrow_eqToHom _ _)

/-- The reading of a map to a module, at other labels. -/
theorem relabel_ofModule (φ : Fin n → Fin m) (f : x ⟶ (T.point n).obj A) :
    relabel T φ (ofModule T f) = ofHom T φ ((relabelModules P φ).map f) := by
  refine (congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) (pullSystems_app T φ _))).trans ?_
  exact eqToHom_map_comp (T.pull φ).functor ((T.slots n).map f) (T.read_point A) _ _
    (Functor.congr_obj (T.relabel_read φ) _) (T.read_relabel_point φ A)
    (Functor.congr_hom (T.relabel_read φ) ((levelObjects P 0 n).map f))

theorem isUniversalArrow_relabel (φ : Fin n → Fin m) {u : SystemOp T x A}
    (hu : IsUniversalArrow (Z n) u) : IsUniversalArrow (Z m) (relabel T φ u) :=
  (isUniversalArrow_eqToHom _ _).comp (((T.pull φ).preservesUniversal u hu).comp
    (pullSystems_app T φ A ▸ isUniversalArrow_eqToHom _ _))

/-- Values at other labels. -/
theorem isValue_relabel (φ : Fin n → Fin m)
    {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))} {u : SystemOp T x A}
    {v : SystemOp T x B} {w : SystemOp T x D} {s : A ⊗ B ⟶ D} (hs : OpTo.IsValue u v w s) :
    OpTo.IsValue (relabel T φ u) (relabel T φ v) (relabel T φ w)
      (μ (systemRelabel φ) _ _ ≫ (systemRelabel φ).map s) :=
  (hs.push (T.pull φ) (pullSystems T φ)).comp _

end SystemOp

/-- The labels of a module change. -/
def CommonSlots.changeLabels (φ : Fin m → Fin n) :
    (CommonSlots.relabel φ).obj (moduleAlone.{u + 1} m) ⟶ moduleAlone n :=
  ⟨ModuleFibre.relabelModule _ φ, fun q q' h i => by
    match q, q', h with
    | .module, .module, _ => rfl⟩

namespace SystemReading

variable {T} {A A' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m)))}
  {B B' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))} {φ : Fin m → Fin n}
  {f : (T.module m).obj A ⟶ (T.module n).obj B}

/-- A map of modules over a map of labels, as a map with labels. -/
abbrev labelled (hf : P.IsHomLift (changeLabels φ).1 f) :
    (relabelModules P φ).obj ((T.point m).obj A) ⟶ (T.point n).obj B :=
  ⟨changeLabels φ, f, hf⟩

variable (T A φ) in
theorem isUniversalArrow_ofHom_id : IsUniversalArrow (Z n)
    (ofHom T φ (𝟙 ((relabelModules P φ).obj ((T.point m).obj A)))) :=
  (isUniversalArrow_of_isIso ((T.slots n).map (𝟙 _))).comp (isUniversalArrow_eqToHom _ _)

variable (T A φ) in
theorem positions_ofHom_id :
    (ofHom T φ (𝟙 ((relabelModules P φ).obj ((T.point m).obj A)))).positions =
      eqToHom (Functor.congr_obj (T.read_comp n) _) ≫
        HeckeActionOperad.toFinPtd.map (changeLabels.{u} φ).1 := by
  refine (positions_ofHom T (𝟙 _)).trans (congrArg (eqToHom _ ≫ ·) ?_)
  funext (p : Fin 1)
  match p with
  | 0 => rfl

theorem existsUnique_labelHom (hf : P.IsHomLift (changeLabels φ).1 f) :
    ∃! g : (systemRelabel φ).obj A ⟶ B,
      OpTo.map (ofHom T φ (𝟙 _)) g = ofModule T (labelled hf) :=
  OpTo.existsUnique_map (isUniversalArrow_ofHom_id T A φ)
    ((positions_ofModule T (labelled hf)).trans (positions_ofHom_id T A φ).symm)

/-- **The map of sheaves** of a map of modules over a map of labels. -/
def labelHom (hf : P.IsHomLift (changeLabels φ).1 f) : (systemRelabel φ).obj A ⟶ B :=
  (existsUnique_labelHom hf).choose

theorem ofModule_labelled (hf : P.IsHomLift (changeLabels φ).1 f) :
    OpTo.map (ofHom T φ (𝟙 _)) (labelHom hf) = ofModule T (labelled hf) :=
  (existsUnique_labelHom hf).choose_spec.1

/-- The reading of a map of modules after another map. -/
theorem ofModule_comp_labelled {x : BaseChange (forget.{u + 1} (Fin n)) P}
    (h : x ⟶ (relabelModules P φ).obj ((T.point m).obj A))
    (hf : P.IsHomLift (changeLabels φ).1 f) :
    ofModule T (h ≫ labelled hf) = OpTo.map (ofHom T φ h) (labelHom hf) := by
  have e := congrArg (OpTo.comp ((T.slots n).map h)) (ofModule_labelled hf).symm
  rw [← OpTo.comp_map] at e
  refine Eq.trans ?_ (e.trans (congrArg (OpTo.map · _) ?_))
  · exact (congrArg (· ≫ _) ((T.slots n).map_comp h _)).trans (Category.assoc _ _ _)
  · exact (ofHom_comp T h (𝟙 _)).symm.trans (congrArg (ofHom T φ) (Category.comp_id h))

theorem labelHom_eq (hf : P.IsHomLift (changeLabels φ).1 f) {g : (systemRelabel φ).obj A ⟶ B}
    (hg : OpTo.map (ofHom T φ (𝟙 _)) g = ofModule T (labelled hf)) : labelHom hf = g :=
  (existsUnique_labelHom hf).unique (ofModule_labelled hf) hg

/-- Maps of modules before and after. -/
theorem labelHom_map_comp_map (hf : P.IsHomLift (changeLabels φ).1 f) (r : A' ⟶ A) (s : B ⟶ B')
    (hf' : P.IsHomLift (changeLabels φ).1 ((T.module m).map r ≫ f ≫ (T.module n).map s)) :
    labelHom hf' = (systemRelabel φ).map r ≫ labelHom hf ≫ s := by
  let q := (relabelModules P φ).map ((T.point m).map r)
  have e : labelled hf' = (q ≫ labelled hf) ≫ (T.point n).map s :=
    BaseChange.Hom.ext ((Category.comp_id _).trans (Category.id_comp (changeLabels φ))).symm
      (Category.assoc _ _ _).symm
  have h : ofHom T φ q = OpTo.map (ofHom T φ (𝟙 _)) ((systemRelabel φ).map r) :=
    (congrArg (ofHom T φ) (Category.id_comp q).symm).trans (ofHom_map T (𝟙 _) r)
  refine labelHom_eq hf' ?_
  rw [e, ofModule_map, ofModule_comp_labelled, h, ← OpTo.map_comp, ← OpTo.map_comp]

/-- **Composites of maps over maps of labels.** -/
theorem labelHom_comp {C : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin l)))}
    {χ : Fin n → Fin l} {ω : Fin m → Fin l} (h : ∀ i, χ (φ i) = ω i)
    (hf : P.IsHomLift (changeLabels φ).1 f) {f' : (T.module n).obj B ⟶ (T.module l).obj C}
    (hf' : P.IsHomLift (changeLabels χ).1 f') (hc : P.IsHomLift (changeLabels ω).1 (f ≫ f')) :
    labelHom hc = eqToHom (systemRelabel_comp h A) ≫ (systemRelabel χ).map (labelHom hf) ≫
      labelHom hf' := by
  obtain rfl : χ ∘ φ = ω := funext h
  refine labelHom_eq hc ?_
  have e : labelled hc = (relabelModules P χ).map (labelled hf) ≫ labelled hf' :=
    BaseChange.Hom.ext (Subtype.ext (LanglandsTheory.hom_moduleObject_ext rfl (fun a => a.elim0) rfl
      fun a => a.elim0)) rfl
  let ψ := (relabelModules P χ).map (labelled hf)
  have h₁ : relabel T χ (ofHom T φ (𝟙 ((relabelModules P φ).obj ((T.point m).obj A)))) =
      OpTo.map (ofHom T (χ ∘ φ) (𝟙 _)) (eqToHom (systemRelabel_comp h A)) :=
    (relabel_ofHom T h (𝟙 _) rfl).trans (congrArg (fun q => OpTo.map (ofHom T (χ ∘ φ) q) _)
      ((Category.comp_id _).trans ((relabelModules P χ).map_id _)))
  have h₂ : ofHom T χ ψ = OpTo.map (relabel T χ (ofHom T φ (𝟙 _)))
      ((systemRelabel χ).map (labelHom hf)) :=
    (relabel_ofModule T χ (labelled hf)).symm.trans ((congrArg (relabel T χ)
      (ofModule_labelled hf).symm).trans (relabel_map T χ _ _))
  refine Eq.trans ?_ ((congrArg (ofModule T) e).trans (ofModule_comp_labelled ψ hf')).symm
  rw [h₂, h₁, OpTo.map_comp, OpTo.map_comp]
  rfl

/-- **Each map of sheaves** is that of one map of modules. -/
theorem existsUnique_labelled (g : (systemRelabel φ).obj A ⟶ B) :
    ∃! f : (T.module m).obj A ⟶ (T.module n).obj B,
      ∃ hf : P.IsHomLift (changeLabels φ).1 f, labelHom hf = g := by
  obtain ⟨⟨b, f, h⟩, ⟨rfl, hf⟩, hu⟩ := existsUnique_ofHom T (A := B) (changeLabels φ)
    (u := OpTo.map (ofHom T φ (𝟙 _)) g)
      ((OpTo.positions_map _ _).trans (positions_ofHom_id T A φ))
  refine ⟨f, ⟨h, labelHom_eq h hf.symm⟩, ?_⟩
  rintro f' ⟨h', rfl⟩
  exact congrArg (·.total) (hu (labelled h') ⟨rfl, (ofModule_labelled h').symm⟩)

theorem isIso_labelHom (hf : P.IsStronglyCocartesian (changeLabels φ).1 f) :
    IsIso (labelHom hf.toIsHomLift) := by
  have e := ofModule_labelled hf.toIsHomLift
  obtain ⟨i, hi⟩ := OpTo.exists_iso (isUniversalArrow_ofHom_id T A φ)
    (isUniversalArrow_ofModule T (f := labelled hf.toIsHomLift) hf)
      ((OpTo.positions_map _ _).symm.trans (congrArg OpTo.positions e))
  rw [OpTo.hom_ext (isUniversalArrow_ofHom_id T A φ) (e.trans hi.symm)]
  infer_instance

end SystemReading

end SatakeTheory.MainEquivalence

end
