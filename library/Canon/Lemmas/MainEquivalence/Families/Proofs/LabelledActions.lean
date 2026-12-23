import Canon.Lemmas.MainEquivalence.Families.Proofs.AloneReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.AutomorphicRead
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadActions

/-!
# Modules with permuted labels have one reading

Permutations of the labels act on a module without colours in a family of sheaves on automorphic
spaces.  The module is read as a half-twisted crystal on bundles with points, with an action.  Its
reading at the position of the module is this crystal, with the same action.

## Main definitions and results

* `SatakeTheory.MainEquivalence.NamedModule.permuted`: the labels of a module, permuted.
* `SatakeTheory.MainEquivalence.BundleRead.isEquivariant_actedSheaf`: the reading with its action.
* `SatakeTheory.MainEquivalence.exists_iso_labelledSheaf`: both readings agree.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor InfinityCat.Operators
open SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsStatement.HeckeActionOperad (moduleObject toFinPtd)

namespace SatakeTheory.MainEquivalence

namespace NamedModule

variable {n : ℕ}

/-- Permutations of names. -/
theorem relabel_mul (σ τ : Equiv.Perm (Fin n)) :
    relabel.{u} (n := n) τ ⋙ relabel σ = relabel ⇑(σ * τ) :=
  rfl

/-- Maps of named modules are determined by the labels. -/
theorem hom_ext {ι : Type} {x y : NamedModule.{u} n ι} {f g : x ⟶ y}
    (h : ((BaseSlots.forget ι).map f.hom).label = ((BaseSlots.forget ι).map g.hom).label) : f = g :=
  InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Subtype.ext
    (LanglandsTheory.hom_moduleObject_ext rfl (fun a => a.elim0) h fun a => a.elim0)))

/-- Identifications of names do not change the labels. -/
theorem label_eqToHom {ι : Type} {x y : NamedModule.{u} n ι} (h : x = y) (i) :
    ((BaseSlots.forget ι).map (eqToHom h).hom).label i = i := by
  subst h
  rfl

variable (n) in
/-- The labels of a module, permuted. -/
def permuted :
    ActedObject (fun σ : Equiv.Perm (Fin n) => relabel.{u} (n := n) σ) relabel_mul where
  obj := ⟨id⟩
  move σ :=
    { hom := InducedCategory.homMk (ObjectProperty.homMk
        ⟨(CommonSlots.changeLabels ⇑σ⁻¹).1, fun q q' h i => by
          match q, q', h with
          | .module, .module, _ => exact σ.apply_symm_apply i⟩)
      inv := InducedCategory.homMk (BaseSlots.changeLabels σ)
      hom_inv_id := hom_ext (funext fun i => σ.apply_symm_apply i)
      inv_hom_id := hom_ext (funext fun i => σ.symm_apply_apply i) }
  move_mul σ τ := hom_ext (funext fun i => by
    refine Eq.trans ?_ (label_eqToHom (Functor.congr_obj (relabel_mul σ τ) ⟨id⟩)
      (τ⁻¹ (σ⁻¹ i))).symm
    exact DFunLike.congr_fun (mul_inv_rev σ τ) i)

/-- **A module with permuted labels**, over the names. -/
def lift {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
    (Y : Deck.ActedOver P fun σ : Equiv.Perm (Fin n) => (CommonSlots.changeLabels.{u} ⇑σ⁻¹).1) :
    ActedObject (fun σ : Equiv.Perm (Fin n) => moveBase (κ := toBase n (Fin n) ⋙
      BaseSlots.forget (Fin n)) (κ' := toBase n (Fin n) ⋙ BaseSlots.forget (Fin n)) P
        (relabel.{u} (n := n) σ) rfl) fun σ τ => moveBase_comp P (relabel_mul σ τ) :=
  (permuted n).lift P (κ := toBase n (Fin n) ⋙ BaseSlots.forget (Fin n)) (fun _ => rfl) Y.obj_eq
    Y.move Y.isHomLift_move Y.move_mul

end NamedModule

namespace BundleRead

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} {T : BundleRead G P Z I} {n : ℕ}
  (Y : Deck.ActedOver P fun σ : Equiv.Perm (Fin n) => (CommonSlots.changeLabels.{u} ⇑σ⁻¹).1)
  {L : ℳ n} (j : Y.obj ≅ (T.module n).obj L) (hj : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) j.hom)

/-- The values of sheaves. -/
@[reducible] def values (T : BundleRead G P Z I) (n : ℕ) : sheafColours (G.space n) ⥤ ℰ n :=
  Functor.Fiber.fiberInclusion ⋙ (T.sheaf n).functor

/-- The module with its names, as a map to its sheaf. -/
@[reducible] def toSheaf : (⟨BaseSlots.moduleAlone n, Y.obj, Y.obj_eq⟩ :
    BaseChange (BaseSlots.forget (Fin n)) P) ⟶ (T.point n).obj L :=
  ⟨𝟙 _, j.hom, hj⟩

private theorem isIso_comp_eqToHom {C : Type*} [Category* C] {a b c : C} {f : a ⟶ b} (hf : IsIso f)
    (h : b = c) : IsIso (f ≫ eqToHom h) :=
  inferInstance

private theorem isHomLift_comp_eqToHom {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D}
    {r s : D} {f : r ⟶ s} {a b c : C} {g : a ⟶ b} (hg : p.IsHomLift f g) (h : b = c) :
    p.IsHomLift f (g ≫ eqToHom h) :=
  inferInstance

/-- The reading of a module is the value of its sheaf. -/
theorem isIso_ofModule_toSheaf : IsIso (T.ofModule (toSheaf Y j hj)) := by
  have : IsIso (toSheaf Y j hj) :=
    ⟨⟨𝟙 _, j.inv, IsHomLift.lift_id_inv P (moduleObject.{u + 1} n) j⟩,
      BaseChange.Hom.ext (Category.comp_id _) j.hom_inv_id,
      BaseChange.Hom.ext (Category.comp_id _) j.inv_hom_id⟩
  exact isIso_comp_eqToHom ((T.read n).map_isIso _) _

theorem isHomLift_ofModule_toSheaf :
    (Z n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (T.ofModule (toSheaf Y j hj)) := by
  have h := T.isHomLift_read (toSheaf Y j hj)
  have e : toFinPtd.map ((BaseSlots.forget (Fin n)).map (toSheaf Y j hj).base) =
    𝟙 (FinPtd.of.{u + 1} 1) := toFinPtd.map_id (moduleObject.{u + 1} n)
  have h' : (Z n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) ((T.read n).map (toSheaf Y j hj)) := e ▸ h
  exact isHomLift_comp_eqToHom h' _

/-- The actions on the module and on its sheaf. -/
theorem map_ofModule_toSheaf (σ : Equiv.Perm (Fin n)) :
    OpTo.map (T.ofModule (toSheaf Y j hj)) ((T.actedSheaf (MonoidHom.id _) Y j hj).move σ).hom =
      (T.relabel σ (T.ofModule (toSheaf Y j hj))).comp ((T.read n).map
        ((moveBase (κ := BaseSlots.forget (Fin n)) (κ' := NamedModule.toBase n (Fin n) ⋙
          BaseSlots.forget (Fin n)) P (NamedModule.toBase n (Fin n)) rfl).map
            ((NamedModule.lift Y).move σ).hom)) := by
  let y := (moveBase (κ := BaseSlots.forget (Fin n)) (κ' := NamedModule.toBase n (Fin n) ⋙
    BaseSlots.forget (Fin n)) P (NamedModule.toBase n (Fin n)) rfl).map
      ((NamedModule.lift Y).move σ).hom
  have hf := (isStronglyCocartesian_move Y j hj σ)
  have := isIso_sheafHom hf
  let g : _ ⟶ (BaseSlots.relabelObjects P σ).obj ((T.point n).obj L) :=
    y ≫ (BaseSlots.relabelObjects P σ).map (toSheaf Y j hj)
  have hg : g ≫ labelled hf.toIsHomLift = toSheaf Y j hj := by
    refine BaseChange.Hom.ext (ObjectProperty.hom_ext _ (Subtype.ext
      (LanglandsTheory.hom_moduleObject_ext rfl (fun a => a.elim0) (funext fun i => ?_)
        fun a => a.elim0))) ?_
    · exact σ.apply_symm_apply i
    · have h₁ : (Y.move 1).hom = 𝟙 _ := by
        have h := Y.move_mul 1 1
        rw [mul_one] at h
        exact ((cancel_epi (Y.move 1).hom).1 ((Category.comp_id _).trans h)).symm
      have h₂ := (Y.move_mul σ σ⁻¹).symm.trans ((congrArg (fun τ => (Y.move τ).hom)
        (mul_inv_cancel σ)).trans h₁)
      change ((Y.move σ).hom ≫ j.hom) ≫ j.inv ≫ (Y.move σ⁻¹).hom ≫ j.hom = j.hom
      rw [Category.assoc, j.hom_inv_id_assoc, ← Category.assoc, h₂, Category.id_comp]
  have h₁ := (congrArg T.ofModule hg).symm.trans (ofModule_comp_labelled g hf.toIsHomLift)
  have h₂ : OpTo.map (T.ofModule (toSheaf Y j hj)) (inv (sheafHom hf.toIsHomLift)) =
      T.ofHom σ g :=
    (congrArg (OpTo.map · (inv (sheafHom hf.toIsHomLift))) h₁).trans
      ((OpTo.map_comp _ _ _).symm.trans ((congrArg (OpTo.map _) (IsIso.hom_inv_id _)).trans
        (OpTo.map_id _)))
  refine h₂.trans ((T.ofHom_comp y _).trans (congrArg (OpTo.comp _) ?_))
  exact (T.relabel_ofModule σ (toSheaf Y j hj)).symm

variable (P) in
/-- Objects with permuted labels. -/
theorem relabelObjects_mul (σ τ : Equiv.Perm (Fin n)) : BaseSlots.relabelObjects P τ ⋙
    BaseSlots.relabelObjects P σ = BaseSlots.relabelObjects P ⇑(σ * τ) :=
  moveBase_comp (κ := BaseSlots.forget (Fin n)) (κ' := BaseSlots.forget (Fin n))
    (κ'' := BaseSlots.forget (Fin n)) P (hF := rfl) (hF' := rfl) (hG := rfl) rfl

private theorem comp_comp_of_eq_id {C : Type*} [Category* C] {a b c d e : C} (f : a ⟶ b) (g : b ⟶ c)
    (u : c ⟶ d) {p : d ⟶ e} {q : e ⟶ d} (h : p ≫ q = 𝟙 d) :
    (f ≫ g ≫ u ≫ p) ≫ q = (f ≫ g) ≫ u := by
  simp [h]

/-- **The reading of a module is its sheaf**, with the permutations of the labels. -/
theorem isEquivariant_actedSheaf (hQ : ∀ σ τ : Equiv.Perm (Fin n),
      (T.pull τ).functor ⋙ (T.pull σ).functor = (T.pull ⇑(σ * τ)).functor)
    (hv : ∀ σ : Equiv.Perm (Fin n),
      G.pullSheaves σ ⋙ T.values n = T.values n ⋙ (T.pull σ).functor) :
    (((NamedModule.lift Y).map (moveBase (κ := BaseSlots.forget (Fin n)) P
      (NamedModule.toBase n (Fin n)) rfl) (Q := fun σ => BaseSlots.relabelObjects P σ)
        (hQ := relabelObjects_mul P) fun _ => rfl).map
        (T.read n) (hQ := hQ) fun σ => T.relabel_read σ).IsEquivariant
          ((T.actedSheaf (MonoidHom.id _) Y j hj).map (T.values n) (hQ := hQ) hv)
          (T.ofModule (toSheaf Y j hj)) := fun σ => by
  let x : BaseChange (BaseSlots.forget (Fin n)) P := ⟨BaseSlots.moduleAlone n, Y.obj, Y.obj_eq⟩
  let y : x ⟶ (BaseSlots.relabelObjects P σ).obj x :=
    (moveBase (κ := BaseSlots.forget (Fin n)) (κ' := NamedModule.toBase n (Fin n) ⋙
      BaseSlots.forget (Fin n)) P (NamedModule.toBase n (Fin n)) rfl).map
        ((NamedModule.lift Y).move σ).hom
  have hy : y ≫ 𝟙 _ = y := Category.comp_id y
  let u := (T.pull σ).functor.map (T.ofModule (toSheaf Y j hj))
  have e : ((T.pullReadings σ).app ((I n).obj L)).1 ≫
      eqToHom (Functor.congr_obj (hv σ) ((I n).obj L)) = 𝟙 _ := by
    rw [pullReadings_app]
    exact eqToHom_trans _ _
  have key := congrArg (· ≫ eqToHom (Functor.congr_obj (hv σ) ((I n).obj L)))
    (map_ofModule_toSheaf Y j hj σ)
  have h₁ := comp_comp_of_eq_id ((T.read n).map y)
    (eqToHom (Functor.congr_obj (T.relabel_read σ) x)) u e
  refine Eq.trans ?_ (h₁.symm.trans (key.symm.trans (Category.assoc _ _ _)))
  exact congrArg (fun z => ((T.read n).map z ≫ _) ≫ u) hy

end BundleRead

/-- A module with its own labels, permuted. -/
def ModuleSlots.alone (n : ℕ) : ModuleSlots.Permuted.{u} n :=
  ModuleSlots.permuted (moduleObject n) id (fun σ => (CommonSlots.changeLabels ⇑σ⁻¹).1)
    (LanglandsTheory.hom_moduleObject_ext rfl (fun a => a.elim0) rfl fun a => a.elim0)
    (fun σ τ => LanglandsTheory.hom_moduleObject_ext rfl (fun a => a.elim0)
      (funext fun i => DFunLike.congr_fun (mul_inv_rev σ τ) i) fun a => a.elim0)
    (fun _ (_ : Fin 1) _ => Subsingleton.elim (α := Fin 1) _ _) fun σ i => σ.apply_symm_apply i

section Family

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {Q : SSet.{u + 1}} {q : Q ⟶ nerve HeckeActionOperad.{u + 1}} (hq : IsCoCartesianFibration q)
  {F : Q ⟶ globalHeckeSheaves χ hχ} (hF : F ≫ globalProjection χ hχ = q)
  (hu : ∀ e, IsCoCartesianEdge q e → IsUniversalGlobalEdge χ hχ (F.app _ e))
  {c : ∀ n, (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre q (nerveEquiv.symm (moduleObject.{u + 1} n))}
  (hc : ∀ n, c n ≫ (fibre _ _).ι ≫ F = (halfTwistedProd L _).ι ≫ tupleSections hG n ≫
    toFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k) (moduleTuple n))
  (he : ∀ n, IsEquivalence (c n)) [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {n : ℕ}
  (Y : Deck.ActedOver (indexFunctor q) fun σ : Equiv.Perm (Fin n) =>
    (CommonSlots.changeLabels.{u} ⇑σ⁻¹).1)
  {N : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n)))}
  (j : Y.obj ≅ ((familyRead hH hG hq hF hu hc he hm).module n).obj N)
  (hj : (indexFunctor q).IsHomLift (𝟙 (moduleObject.{u + 1} n)) j.hom)

/-- **The sheaf of a module with permuted labels**, with its action. -/
@[reducible] def labelledSheaf : ActedSheaf (ModuleSlots.permutePoints_comp (m := n) L) :=
  BundleRead.actedSheaf (G := prodSpaces X (squareRootGerbe L)) (MonoidHom.id _) Y j hj

/-- **Both readings of a module with permuted labels agree.** -/
theorem exists_iso_labelledSheaf :
    ∃ i : (ModuleSlots.tuple hF hq (ModuleSlots.alone n) Y).obj ≅
        (ActedSheaf.values (labelledSheaf hH hG hq hF hu hc he hm Y j hj)).obj,
      (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        (ModuleSlots.tuple hF hq (ModuleSlots.alone n) Y).IsEquivariant
          (ActedSheaf.values (labelledSheaf hH hG hq hF hu hc he hm Y j hj)) i.hom := by
  have h₂ := (NamedModule.lift Y).isEquivariant_eqToHom_square
    (t := moveBase (κ := ModuleSlots.forget (Fin n)) (κ' := NamedModule.toBase n (Fin n) ⋙
      BaseSlots.forget (Fin n)) (indexFunctor q) (NamedModule.toModule n (Fin n)) rfl)
    (O := fun σ : Equiv.Perm (Fin n) => moveBase (κ := ModuleSlots.forget (Fin n))
      (κ' := ModuleSlots.forget (Fin n)) (indexFunctor q) (ModuleSlots.relabel σ) rfl)
    (hO := fun _ _ => moveBase_comp (indexFunctor q) rfl) (fun _ => rfl)
    (fun σ => ModuleSlots.relabel_read hF hq σ)
    (hQ := fun σ τ => pullValues_comp (ModuleSlots.permutePoints_comp L σ τ))
    (t' := moveBase (κ := BaseSlots.forget (Fin n)) (κ' := NamedModule.toBase n (Fin n) ⋙
      BaseSlots.forget (Fin n)) (indexFunctor q) (NamedModule.toBase n (Fin n)) rfl)
    (R := fun σ : Equiv.Perm (Fin n) => BaseSlots.relabelObjects (indexFunctor q) σ)
    (hR := BundleRead.relabelObjects_mul (indexFunctor q)) (fun _ => rfl)
    (r' := readBundles hH hq hF n)
    (fun σ => relabelObjects_readBundles hH hq hF σ)
    (NamedModule.toBase_readBundles n hH hq hF).symm
  have h₃ := BundleRead.isEquivariant_actedSheaf (T := familyRead hH hG hq hF hu hc he hm) Y j hj
    (fun σ τ => pullValues_comp (ModuleSlots.permutePoints_comp L σ τ))
    (fun σ => sheafValues_pull (ModuleSlots.permutePoints n L σ))
  have h₁ : ((ModuleSlots.alone n).lift (indexFunctor q) (κ := ModuleSlots.forget (Fin n))
      (fun _ => rfl) Y.obj_eq Y.move Y.isHomLift_move Y.move_mul).IsEquivariant
        ((NamedModule.lift Y).map (moveBase (κ := ModuleSlots.forget (Fin n))
          (κ' := NamedModule.toBase n (Fin n) ⋙ BaseSlots.forget (Fin n)) (indexFunctor q)
            (NamedModule.toModule n (Fin n)) rfl) fun _ => rfl) (𝟙 _) := fun σ => by
    let t := moveBase (κ := ModuleSlots.forget (Fin n)) (κ' := NamedModule.toBase n (Fin n) ⋙
      BaseSlots.forget (Fin n)) (indexFunctor q) (NamedModule.toModule n (Fin n)) rfl
    have h := (congrArg (t.map ((NamedModule.lift Y).move σ).hom ≫ ·) (eqToHom_refl _ rfl)).trans
      (Category.comp_id _)
    refine Eq.trans ?_ ((Category.id_comp _).trans h).symm
    exact BaseChange.Hom.ext (Category.comp_id _) (Category.comp_id _)
  have h₁' := h₁.map (ModuleSlots.read n hF hq) (fun σ => ModuleSlots.relabel_read hF hq σ)
    (hQ := fun σ τ => pullValues_comp (ModuleSlots.permutePoints_comp L σ τ))
  have h₄ := (h₁'.comp h₂).comp h₃
  let ε := Functor.congr_obj (NamedModule.toBase_readBundles n hH hq hF).symm
    (NamedModule.lift Y).obj
  let i := eqToIso ε ≪≫ @asIso _ _ _ _ _ (BundleRead.isIso_ofModule_toSheaf Y j hj)
  refine ⟨i, @IsHomLift.comp_eqToHom_lift _ _ _ _ (valuePositions (rootedTuples L n).deRham) _ _ _
    _ _ _ (BundleRead.isHomLift_ofModule_toSheaf Y j hj) _ ε, ?_⟩
  refine Eq.mp (congrArg _ ?_) h₄
  exact congrArg (· ≫ _) ((congrArg (· ≫ eqToHom ε) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.id_comp _))

end Family

end SatakeTheory.MainEquivalence

end
