import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverActions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.BaseActions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleLabels

/-!
# The module beside a colour whose labels it gets

A Hecke colour stands beside a module without labels, and then the module gets the labels of the
colour.  The permutations of these labels act on all of this.  If the module is the inverse image of
a crystal on bundles, then with the labels it is the inverse image to bundles with points, and the
permutations act on the points only.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ActedSheaf.ofBundles`: inverse images to bundles with points.
* `SatakeTheory.MainEquivalence.ModuleSlots.unmarked`: a colour beside a module without labels.
* `SatakeTheory.MainEquivalence.exists_iso_tuple_ofBase`: the module with the labels of the colour.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open SatakeTheory.ModuleFibre
open LanglandsStatement.HeckeActionOperad (moduleObject heckeObject ofPoints positionsMap)
open ModuleOperation (modulePosition)

namespace SatakeTheory.MainEquivalence

namespace ModuleSlots

/-- If nothing acts, only the module goes to the module. -/
theorem eq_modulePosition_of_ofPoints {P Q : FactorisationOperad.{u + 1}} (f : P ⟶ Q) {s t : ℕ}
    (l : Fin s → Fin t) (p)
    (h : positionsMap (ofPoints f l) p = some (modulePosition (ModuleFibre.withModule Q t))) :
    p = modulePosition (ModuleFibre.withModule P s) := by
  induction p using Fin.addCases with
  | left a =>
    obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.1 ((if_neg Bool.false_ne_true).symm.trans
      ((Fin.addCases_left _).symm.trans h))
    exact absurd (congrArg Fin.val hb) (Nat.ne_of_lt (b.2.trans_le (Nat.le_add_right _ _)))
  | right i => exact congrArg (Fin.natAdd _) (Subsingleton.elim (α := Fin 1) _ _)

/-- Permutations of labels do not change modules without labels. -/
theorem relabel_elim0 {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    relabel.{u} (Fin.elim0 : Fin 0 → Fin m) ⋙ relabel σ = relabel Fin.elim0 :=
  (rfl : _ = relabel.{u} (fun i : Fin 0 => σ (Fin.elim0 i))).trans
    (congrArg relabel (funext fun i => Fin.elim0 i))

variable (n : ℕ)

/-- A colour beside a module without labels, with the permutations of the labels of the colour. -/
def unmarked : Permuted.{u} (n + 1) :=
  permuted (ModuleFibre.withModule (heckeObject.{u + 1} n).points 0) (fun i => Fin.elim0 i)
    (fun σ => ofPoints (permuteColour.{u + 1} σ⁻¹) id)
    (action_hom_ext ((congrArg _ inv_one).trans permuteColour_one)
      (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl fun _ _ _ _ h => h.elim)
    (fun σ τ => action_hom_ext ((congrArg _ (mul_inv_rev σ τ)).trans
      (permuteColour_mul _ _)) (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl
        fun _ _ _ _ h => h.elim)
    (fun _ => eq_modulePosition_of_ofPoints _ _) fun _ i => Fin.elim0 i

/-- The module gets the labels of the colour. -/
def markAll : (unmarked.{u} n).obj ⟶ (startMarks.{u} n).permuted.obj :=
  ⟨relabelModule _ Fin.elim0, eq_modulePosition_of_ofPoints _ _, fun i => Fin.elim0 i⟩

theorem isEquivariant_markAll :
    (unmarked.{u} n).IsEquivariant (startMarks.{u} n).permuted (markAll n) := fun σ => by
  have h₁ : ofPoints (permuteColour.{u + 1} σ⁻¹) Fin.elim0 =
      ofPoints (permuteColour.{u + 1} σ⁻¹) (id : Fin 0 → Fin 0) ≫
        relabelModule _ (Fin.elim0 : Fin 0 → Fin (n + 1)) :=
    action_hom_ext (Category.comp_id _).symm (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl
      fun _ _ _ _ h => h.elim
  have h₂ : ofPoints (permuteColour.{u + 1} σ⁻¹) Fin.elim0 =
      relabelModule _ (Fin.elim0 : Fin 0 → Fin (n + 1)) ≫ permuteBeside.{u + 1} σ⁻¹ :=
    action_hom_ext (Category.id_comp _).symm (funext fun i => Fin.elim0 i) (fun (a : Fin 1) =>
      (HeckeActionOperad.compAct_of_index (relabelModule _ Fin.elim0) (permuteBeside σ⁻¹) (a := a)
        (b := a) rfl).symm) (funext fun i => Fin.elim0 i) fun _ _ _ _ h => h.elim
  exact Subtype.ext (h₁.symm.trans h₂)

/-- The module alone, without labels. -/
@[reducible] def emptyModule : ModuleSlots.{u} (Fin 0) := ⟨moduleObject.{u + 1} 0, Fin.elim0⟩

/-- The colour beside the module is forgotten. -/
def forgetBeside : (unmarked.{u} n).obj ⟶
    (relabel.{u} (Fin.elim0 : Fin 0 → Fin (n + 1))).obj emptyModule :=
  ⟨forgetColours _ 0, eq_modulePosition_of_ofPoints _ _, fun i => Fin.elim0 i⟩

/-- Identifications of operators with labels. -/
theorem coe_eqToHom {ι : Type} {x y : ModuleSlots.{u} ι} (h : x = y) :
    (eqToHom h).1 = eqToHom (congrArg operator h) := by
  subst h
  rfl

section Objects

variable {n} {𝒴 : Type*} [Category* 𝒴] (Q : 𝒴 ⥤ HeckeActionOperad.{u + 1})

/-- Objects over modules without labels. -/
@[reducible] def withoutMarks (m : ℕ) :
    BaseChange (forget.{u} (Fin 0)) Q ⥤ BaseChange (forget.{u} (Fin m)) Q :=
  moveBase Q (relabel Fin.elim0) rfl

theorem withoutMarks_relabel {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    withoutMarks Q m ⋙ moveBase Q (relabel σ) rfl = withoutMarks Q m :=
  moveBase_comp Q (relabel_elim0 σ)

variable (A₀ : Deck.ActedOver Q fun σ : Equiv.Perm (Fin (n + 1)) =>
  ofPoints (permuteColour.{u + 1} σ⁻¹) (id : Fin 0 → Fin 0)) {T : 𝒴} {t : A₀.obj ⟶ T}

/-- An object over a colour beside a module without labels. -/
@[reducible] def unmarkedLift : ActedObject (fun σ : Equiv.Perm (Fin (n + 1)) =>
    moveBase (κ := forget (Fin (n + 1))) Q (relabel.{u} σ) rfl) fun _ _ => moveBase_comp Q rfl :=
  (unmarked n).lift Q (κ := forget (Fin (n + 1))) (fun _ => rfl) A₀.obj_eq A₀.move A₀.isHomLift_move
    A₀.move_mul

/-- The permutations do not act after the colour is forgotten. -/
theorem isEquivariant_forgetBeside (hT : Q.obj T = moduleObject.{u + 1} 0)
    (ht : Q.IsHomLift (forgetColours (heckeObject.{u + 1} n).points 0) t)
    (ht' : ∀ σ, (A₀.move σ).hom ≫ t = t) :
    (unmarkedLift Q A₀).IsEquivariant
      (ActedObject.ofFixed (withoutMarks_relabel Q) (⟨emptyModule, T, hT⟩ : BaseChange _ _))
        ⟨forgetBeside n, t, ht⟩ := fun σ => by
  have h := (Functor.congr_obj (withoutMarks_relabel Q σ)
    (⟨emptyModule, T, hT⟩ : BaseChange (forget.{u} (Fin 0)) Q)).symm
  refine BaseChange.Hom.ext (Subtype.ext ?_) ?_
  · refine (ofPoints_id_comp_forgetColours (permuteColour.{u + 1} σ⁻¹) 0).trans
      (congrArg (forgetColours _ 0 ≫ ·) ?_)
    exact ((congrArg Subtype.val (base_eqToHom Q h)).trans (coe_eqToHom _)).symm
  · exact (ht' σ).trans ((Category.comp_id _).symm.trans
      (congrArg (t ≫ ·) (total_eqToHom Q h).symm))

end Objects

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H))) (m : ℕ)

/-- The points are forgotten. -/
@[reducible] def forgetPoints : (rootedTuples L m).deRham ⟶ (rootedTuples L 0).deRham :=
  deRhamMap (ModuleFibre.relabel L fun i : ULift.{u} (Fin 0) =>
    ULift.up ((Fin.elim0 : Fin 0 → Fin m) i.down))

theorem forgetPoints_bundlePart :
    forgetPoints L m ≫ Tori.bundlePart X (squareRootGerbe L) (ULift.{u} (Fin 0)) =
      Tori.bundlePart X (squareRootGerbe L) (ULift.{u} (Fin m)) :=
  Tori.bundleRelabel_bundlePart _ _

variable {m}

theorem permutePoints_forgetPoints (σ : Equiv.Perm (Fin m)) :
    permutePoints m L σ ≫ forgetPoints L m = forgetPoints L m := by
  have h : permutePoints m L σ ≫ forgetPoints L m = deRhamMap (ModuleFibre.relabel L
      fun i : ULift.{u} (Fin 0) => ULift.up (σ (Fin.elim0 i.down))) := deRhamMap_comp_eq _ _
  have e : (fun i : ULift.{u} (Fin 0) => ULift.up.{u} (σ (Fin.elim0 i.down))) =
    fun i => ULift.up (Fin.elim0 i.down) := funext fun i => Fin.elim0 i.down
  rw [h, e]

end Points

end ModuleSlots

section Sheaves

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))} {m : ℕ}

/-- Permutations of the points do not change the bundle. -/
theorem permutePoints_bundlePart (σ : Equiv.Perm (Fin m)) :
    ModuleSlots.permutePoints m L σ ≫ Tori.bundlePart X (squareRootGerbe L) _ =
      Tori.bundlePart X (squareRootGerbe L) (ULift.{u} (Fin m)) :=
  Tori.bundleRelabel_bundlePart _ _

variable [CharZero k] (F : sheafColours (squareRootGerbe L).deRham)

variable (m) in
/-- **Inverse images** of sheaves on bundles to bundles with points, with the permutations of the
points. -/
@[reducible] def ActedSheaf.ofBundles : ActedSheaf (ModuleSlots.permutePoints_comp (m := m) L) :=
  ActedSheaf.ofBase permutePoints_bundlePart F

theorem pullValues_forgetPoints (σ : Equiv.Perm (Fin m)) :
    mapHo (pullValues (ModuleSlots.forgetPoints L m)) ⋙
      mapHo (pullValues (ModuleSlots.permutePoints m L σ)) =
        mapHo (pullValues (ModuleSlots.forgetPoints L m)) :=
  pullValues_comp (ModuleSlots.permutePoints_forgetPoints L σ)

/-- The values of these inverse images. -/
theorem obj_values_ofBundles : (ActedSheaf.values (ActedSheaf.ofBundles m F)).obj =
    (mapHo (pullValues (ModuleSlots.forgetPoints L m))).obj ((sheafValues _).obj
      ((colourPullback (Tori.bundlePart X (squareRootGerbe L) (ULift.{u} (Fin 0)))).obj F)) := by
  refine Eq.trans ?_ (Functor.congr_obj (sheafValues_pull (ModuleSlots.forgetPoints L m)) _)
  exact congrArg (sheafValues _).obj (Functor.congr_obj (colourPullback_of_comp
    (ModuleSlots.forgetPoints_bundlePart L m)) F).symm

end Sheaves

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ}
  {𝒳 : SSet.{u + 1}} {α : 𝒳 ⟶ nerve HeckeActionOperad.{u + 1}}
  {j : 𝒳 ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = α)
  (hα : IsCoCartesianFibration α)

/-- Modules are read in one position. -/
theorem ModuleSlots.isHomLift_read {m : ℕ}
    {x y : BaseChange (ModuleSlots.forget.{u} (Fin m)) (indexFunctor α)} (f : x ⟶ y) :
    (valuePositions (rootedTuples L m).deRham).IsHomLift (𝟙 (FinPtd.of 1))
      ((ModuleSlots.read m hj hα).map f) := by
  have e : ModuleSlots.read m hj hα ⋙ valuePositions _ =
      BaseChange.toBase _ _ ⋙ (Functor.const _).obj (FinPtd.of 1) :=
    readPositions_index hj (ModuleSlots.position (Fin m)) _ _ hα
  have : (ModuleSlots.read m hj hα ⋙ valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) f :=
    e ▸ IsHomLift.map (BaseChange.toBase _ _ ⋙ (Functor.const _).obj (FinPtd.of 1)) f
  exact isHomLift_map_of_comp _ _ _ f

/-- **The module with the labels of the colour beside it.**  Let `A₀` be a colour beside a module
without labels, which is the crystal `F` on bundles, and give the module the labels of the colour.
Then it is the inverse image of `F` to bundles with points, with the permutations. -/
theorem exists_iso_tuple_ofBase (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hu : ∀ e, IsCoCartesianEdge α e → IsUniversalGlobalEdge χ hχ (j.app _ e))
    {A₀ : Deck.ActedOver (indexFunctor α) fun σ : Equiv.Perm (Fin (n + 1)) =>
      ofPoints (permuteColour.{u + 1} σ⁻¹) (id : Fin 0 → Fin 0)}
    {T : SSet.hoFunctor.obj 𝒳} {t : A₀.obj ⟶ T}
    (ht : (indexFunctor α).IsStronglyCocartesian (forgetColours (heckeObject.{u + 1} n).points 0) t)
    (ht' : ∀ σ, (A₀.move σ).hom ≫ t = t) {F : sheafColours (squareRootGerbe L).deRham}
    (hT : (indexFunctor α).obj T = moduleObject.{u + 1} 0)
    (iF : (sheafValues _).obj ((colourPullback
        (Tori.bundlePart X (squareRootGerbe L) (ULift.{u} (Fin 0)))).obj F) ≅
      (ModuleSlots.read 0 hj hα).obj ⟨⟨moduleObject.{u + 1} 0, Fin.elim0⟩, T, hT⟩)
    (hiF : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) iF.hom)
    {A : Deck.ActedOver (indexFunctor α) fun σ : Equiv.Perm (Fin (n + 1)) =>
      permuteBeside.{u + 1} σ⁻¹}
    {r : A₀.obj ⟶ A.obj}
    (hr : (indexFunctor α).IsStronglyCocartesian (relabelModule (heckeObject.{u + 1} n).points
      (Fin.elim0 : Fin 0 → Fin (n + 1))) r)
    (hr' : ∀ σ, (A₀.move σ).hom ≫ r = r ≫ (A.move σ).hom) :
    ∃ i : (ActedSheaf.values (ActedSheaf.ofBundles (n + 1) F)).obj ≅
        (ModuleSlots.tuple hj hα (startMarks n).permuted A).obj,
      (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        (ActedSheaf.values (ActedSheaf.ofBundles (n + 1) F)).IsEquivariant _ i.hom := by
  let Q := indexFunctor α
  let q := ModuleSlots.read (n + 1) hj hα
  let p := valuePositions (rootedTuples L (n + 1)).deRham
  let c := mapHo (pullValues (ModuleSlots.forgetPoints L (n + 1)))
  let c₀ : BaseChange (ModuleSlots.forget.{u} (Fin 0)) Q := ⟨ModuleSlots.emptyModule, T, hT⟩
  have e := Functor.congr_obj (ModuleSlots.relabel_read hj hα (Fin.elim0 : Fin 0 → Fin (n + 1))) c₀
  have hV (σ) := pullValues_forgetPoints (L := L) (m := n + 1) σ
  have hP (σ τ) := pullValues_comp (ModuleSlots.permutePoints_comp (m := n + 1) L σ τ)
  have hinv {c c' : ActedTuple (ModuleSlots.permutePoints_comp (m := n + 1) L)}
      {f : c.obj ⟶ c'.obj} (h : c.IsEquivariant c' f) (hf : IsIso f) :
      c'.IsEquivariant c (asIso f).inv := ActedObject.IsEquivariant.inv (θ := asIso f) h
  have h₁ := ModuleSlots.isEquivariant_tuple (d := ModuleSlots.unmarked n)
    (d' := (startMarks n).permuted) hj hα (ModuleSlots.isEquivariant_markAll n) hr.toIsHomLift hr'
  have h₂ := (ModuleSlots.isEquivariant_forgetBeside Q A₀ hT ht.toIsHomLift ht').map q (hQ := hP)
    fun σ => ModuleSlots.relabel_read hj hα σ
  have h₃ := ActedObject.isEquivariant_eqToHom_ofFixed (hP := fun _ _ => moveBase_comp Q rfl)
    (ModuleSlots.withoutMarks_relabel Q) q (fun σ => ModuleSlots.relabel_read hj hα σ) (hQ := hP)
    hV e
  have h₄ := ActedObject.isEquivariant_ofFixed (hP := hP) hV iF.hom
  have h₅ : (ActedSheaf.values (ActedSheaf.ofBundles (n + 1) F)).IsEquivariant
      (ActedObject.ofFixed hV _) (eqToHom (obj_values_ofBundles F)) :=
    ActedObject.isEquivariant_eqToHom_ofFixed _ _ _ hV _
  let f₁ : (ModuleSlots.unmarkedLift Q A₀).obj ⟶ ⟨(startMarks n).permuted.obj, A.obj, A.obj_eq⟩ :=
    ⟨ModuleSlots.markAll n, r, hr.toIsHomLift⟩
  let f₂ : (ModuleSlots.unmarkedLift Q A₀).obj ⟶ (ModuleSlots.withoutMarks Q (n + 1)).obj c₀ :=
    ⟨ModuleSlots.forgetBeside n, t, ht.toIsHomLift⟩
  have i₁ : IsIso (q.map f₁) := ModuleSlots.isIso_read hj hα hG hu hr
  have i₂ : IsIso (q.map f₂) := ModuleSlots.isIso_read hj hα hG hu ht
  let θ₁ := asIso (q.map f₁)
  let θ₂ := asIso (q.map f₂)
  let θ₃ := asIso (eqToHom e)
  have g₁ : p.IsHomLift (𝟙 (FinPtd.of 1)) θ₁.hom := ModuleSlots.isHomLift_read hj hα f₁
  have g₂ : p.IsHomLift (𝟙 (FinPtd.of 1)) θ₂.hom := ModuleSlots.isHomLift_read hj hα f₂
  have g₃ : p.IsHomLift (𝟙 (FinPtd.of 1)) θ₃.hom :=
    IsHomLift.eqToHom_domain_lift_id e (IsHomLift.codomain_eq p (𝟙 _) θ₂.hom)
  have g₄ : p.IsHomLift (𝟙 (FinPtd.of 1)) (c.map iF.hom) := by
    have : (c ⋙ p).IsHomLift (𝟙 (FinPtd.of 1)) iF.hom :=
      (Operators.ofSymMon (isSymmetricMonoidalFunctor_pullValues
        (ModuleSlots.forgetPoints L (n + 1)))).over_eq.symm ▸ hiF
    exact isHomLift_map_of_comp c p _ iF.hom
  have g : p.IsHomLift (𝟙 (FinPtd.of 1)) (eqToHom (obj_values_ofBundles F) ≫ c.map iF.hom ≫
    θ₃.inv ≫ θ₂.inv ≫ θ₁.hom) := inferInstance
  exact ⟨eqToIso (obj_values_ofBundles F) ≪≫ c.mapIso iF ≪≫ θ₃.symm ≪≫ θ₂.symm ≪≫ θ₁, g,
    h₅.comp (h₄.comp ((hinv h₃ θ₃.isIso_hom).comp ((hinv h₂ i₂).comp h₁)))⟩

end SatakeTheory.MainEquivalence

end
