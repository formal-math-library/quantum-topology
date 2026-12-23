import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadModules
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemLabels

/-!
# Maps of modules over maps of labels, as maps of sheaves

Let the objects over operators of Hecke actions without Hecke colours, with labels, be read as
tuples of sheaves on spaces with points.  A map of modules over a map of their labels is a map from
the pullback of the first sheaf to the second.

## Main definitions and results

* `SatakeTheory.MainEquivalence.BundleRead.sheafHom`: the map of sheaves of a map of modules.
* `SatakeTheory.MainEquivalence.BundleRead.existsUnique_labelled`: each map of sheaves is one.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The labels of a module change. -/
def BaseSlots.changeLabels {m n : ℕ} (φ : Fin m → Fin n) :
    (BaseSlots.relabel φ).obj (BaseSlots.moduleAlone.{u} m) ⟶ BaseSlots.moduleAlone n :=
  ObjectProperty.homMk (CommonSlots.changeLabels φ)

namespace BundleRead

open BaseSlots (relabelObjects)
open CommonSlots (changeLabels)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} {T : BundleRead G P Z I} {l m n : ℕ} {M M' : ℳ m}
  {N N' : ℳ n} {φ : Fin m → Fin n} {f : (T.module m).obj M ⟶ (T.module n).obj N}

/-- A map of modules over a map of labels, as a map with labels. -/
@[reducible] def labelled (hf : P.IsHomLift (changeLabels φ).1 f) :
    (relabelObjects P φ).obj ((T.point m).obj M) ⟶ (T.point n).obj N :=
  ⟨BaseSlots.changeLabels φ, f, hf⟩

variable (T M φ) in
theorem isUniversalArrow_ofHom_id : IsUniversalArrow (Z n)
    (T.ofHom φ (𝟙 ((relabelObjects P φ).obj ((T.point m).obj M)))) :=
  (isUniversalArrow_of_isIso ((T.read n).map (𝟙 _))).comp
    (isUniversalArrow_of_isIso (eqToHom (T.read_relabel_point φ M)))

variable (T M φ) in
theorem positions_ofHom_id :
    (T.ofHom φ (𝟙 ((relabelObjects P φ).obj ((T.point m).obj M)))).positions =
      eqToHom (Functor.congr_obj (T.read_comp n) ((relabelObjects P φ).obj ((T.point m).obj M))) ≫
        HeckeActionOperad.toFinPtd.map (changeLabels.{u} φ).1 := by
  refine (T.positions_ofHom (𝟙 _)).trans (congrArg (eqToHom _ ≫ ·) ?_)
  funext (p : Fin 1)
  match p with
  | 0 => rfl

theorem existsUnique_sheafHom (hf : P.IsHomLift (changeLabels φ).1 f) :
    ∃! g : (G.pullSheaves φ).obj ((I m).obj M) ⟶ (I n).obj N,
      OpTo.map (T.ofHom φ (𝟙 _)) g = T.ofModule (labelled hf) :=
  OpTo.existsUnique_map (T.isUniversalArrow_ofHom_id M φ)
    ((T.positions_ofModule (labelled hf)).trans (T.positions_ofHom_id M φ).symm)

/-- **The map of sheaves** of a map of modules over a map of labels. -/
def sheafHom (hf : P.IsHomLift (changeLabels φ).1 f) :
    (G.pullSheaves φ).obj ((I m).obj M) ⟶ (I n).obj N :=
  (existsUnique_sheafHom hf).choose

theorem ofModule_labelled (hf : P.IsHomLift (changeLabels φ).1 f) :
    OpTo.map (T.ofHom φ (𝟙 _)) (sheafHom hf) = T.ofModule (labelled hf) :=
  (existsUnique_sheafHom hf).choose_spec.1

/-- The reading of a map of modules after another map. -/
theorem ofModule_comp_labelled {x : BaseChange (BaseSlots.forget.{u} (Fin n)) P}
    (h : x ⟶ (relabelObjects P φ).obj ((T.point m).obj M))
    (hf : P.IsHomLift (changeLabels φ).1 f) :
    T.ofModule (h ≫ labelled hf) = OpTo.map (T.ofHom φ h) (sheafHom hf) := by
  have e := congrArg (OpTo.comp ((T.read n).map h)) (ofModule_labelled hf).symm
  rw [← OpTo.comp_map] at e
  refine Eq.trans ?_ (e.trans (congrArg (OpTo.map · _) ?_))
  · exact (congrArg (· ≫ _) ((T.read n).map_comp h _)).trans (Category.assoc _ _ _)
  · exact (T.ofHom_comp h (𝟙 _)).symm.trans (congrArg (T.ofHom φ) (Category.comp_id h))

theorem sheafHom_eq (hf : P.IsHomLift (changeLabels φ).1 f)
    {g : (G.pullSheaves φ).obj ((I m).obj M) ⟶ (I n).obj N}
    (hg : OpTo.map (T.ofHom φ (𝟙 _)) g = T.ofModule (labelled hf)) : sheafHom hf = g :=
  (existsUnique_sheafHom hf).unique (ofModule_labelled hf) hg

/-- Maps of modules before and after. -/
theorem sheafHom_map_comp_map (hf : P.IsHomLift (changeLabels φ).1 f) (r : M' ⟶ M) (s : N ⟶ N')
    (hf' : P.IsHomLift (changeLabels φ).1 ((T.module m).map r ≫ f ≫ (T.module n).map s)) :
    sheafHom hf' = (G.pullSheaves φ).map ((I m).map r) ≫ sheafHom hf ≫ (I n).map s := by
  let q := (relabelObjects P φ).map ((T.point m).map r)
  have e : labelled hf' = (q ≫ labelled hf) ≫ (T.point n).map s :=
    BaseChange.Hom.ext ((Category.comp_id _).trans
      (Category.id_comp (BaseSlots.changeLabels φ))).symm (Category.assoc _ _ _).symm
  have h : T.ofHom φ q = OpTo.map (T.ofHom φ (𝟙 _)) ((G.pullSheaves φ).map ((I m).map r)) :=
    (congrArg (T.ofHom φ) (Category.id_comp q).symm).trans (T.ofHom_map (𝟙 _) r)
  refine sheafHom_eq hf' ?_
  rw [e, ofModule_map, ofModule_comp_labelled, h, ← OpTo.map_comp, ← OpTo.map_comp]

/-- **Composites of maps over maps of labels.** -/
theorem sheafHom_comp {L : ℳ l} {χ : Fin n → Fin l} {ω : Fin m → Fin l} (h : ∀ i, χ (φ i) = ω i)
    (hf : P.IsHomLift (changeLabels φ).1 f) {f' : (T.module n).obj N ⟶ (T.module l).obj L}
    (hf' : P.IsHomLift (changeLabels χ).1 f')
    (hc : P.IsHomLift (changeLabels ω).1 (f ≫ f')) :
    sheafHom hc = eqToHom (G.pullSheaves_comp h ((I m).obj M)) ≫
      (G.pullSheaves χ).map (sheafHom hf) ≫ sheafHom hf' := by
  obtain rfl : χ ∘ φ = ω := funext h
  refine sheafHom_eq hc ?_
  have e : labelled hc = (relabelObjects P χ).map (labelled hf) ≫ labelled hf' :=
    BaseChange.Hom.ext (ObjectProperty.hom_ext _ (Subtype.ext
      (LanglandsTheory.hom_moduleObject_ext rfl (fun a => a.elim0) rfl fun a => a.elim0))) rfl
  let ψ := (relabelObjects P χ).map (labelled hf)
  have h₁ : T.relabel χ (T.ofHom φ (𝟙 ((relabelObjects P φ).obj ((T.point m).obj M)))) =
      OpTo.map (T.ofHom (χ ∘ φ) (𝟙 _)) (eqToHom (G.pullSheaves_comp h ((I m).obj M))) :=
    (T.relabel_ofHom h (𝟙 _) rfl).trans (congrArg (fun q => OpTo.map (T.ofHom (χ ∘ φ) q) _)
      ((Category.comp_id _).trans ((relabelObjects P χ).map_id _)))
  have h₂ : T.ofHom χ ψ = OpTo.map (T.relabel χ (T.ofHom φ (𝟙 _)))
      ((G.pullSheaves χ).map (sheafHom hf)) :=
    (T.relabel_ofModule χ (labelled hf)).symm.trans ((congrArg (T.relabel χ)
      (ofModule_labelled hf).symm).trans (T.relabel_map χ _ _))
  refine Eq.trans ?_ ((congrArg T.ofModule e).trans (ofModule_comp_labelled ψ hf')).symm
  rw [h₂, h₁, OpTo.map_comp, OpTo.map_comp]
  rfl

/-- **Each map of sheaves** is that of one map of modules. -/
theorem existsUnique_labelled (g : (G.pullSheaves φ).obj ((I m).obj M) ⟶ (I n).obj N) :
    ∃! f : (T.module m).obj M ⟶ (T.module n).obj N,
      ∃ hf : P.IsHomLift (changeLabels φ).1 f, sheafHom hf = g := by
  obtain ⟨⟨b, f, h⟩, ⟨rfl, hf⟩, hu⟩ := T.existsUnique_ofModule (M := N) (BaseSlots.changeLabels φ)
    (u := OpTo.map (T.ofHom φ (𝟙 _)) g)
      ((OpTo.positions_map _ _).trans (T.positions_ofHom_id M φ))
  refine ⟨f, ⟨h, sheafHom_eq h hf.symm⟩, ?_⟩
  rintro f' ⟨h', rfl⟩
  exact congrArg (·.total) (hu (labelled h') ⟨rfl, (ofModule_labelled h').symm⟩)

theorem isIso_sheafHom (hf : P.IsStronglyCocartesian (changeLabels φ).1 f) :
    IsIso (sheafHom hf.toIsHomLift) := by
  have e := ofModule_labelled hf.toIsHomLift
  obtain ⟨i, hi⟩ := OpTo.exists_iso (T.isUniversalArrow_ofHom_id M φ)
    (T.isUniversalArrow_ofModule (f := labelled hf.toIsHomLift) hf)
      ((OpTo.positions_map _ _).symm.trans (congrArg OpTo.positions e))
  rw [OpTo.hom_ext (T.isUniversalArrow_ofHom_id M φ) (e.trans hi.symm)]
  infer_instance

end BundleRead

end SatakeTheory.MainEquivalence

end
