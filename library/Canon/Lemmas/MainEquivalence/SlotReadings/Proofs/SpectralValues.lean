import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ActedColours
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.BesideValues
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LanglandsPairs
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.PairTurns
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SymmetricActions
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.StepSheaves

/-!
# Values of symmetric colours on local systems

Let a functor take modules with colours to sheaves on local systems with points, and keep the
colours.  The permutations of the labels act on the colour of a symmetric sheaf near tuples of
points, so they act on its value on a module.  This value is the product of the values of the sheaf
at local systems with the sheaf of the module, with the permutations.

## Main results

* `SatakeTheory.MainEquivalence.exists_symmetricValue_iso`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A colour beside a module without labels, at permuted labels. -/
def CommonSlots.permutePair {n : ℕ} (σ : Equiv.Perm (Labels.{u} n)) :
    (relabel ⇑(labelPerm n σ)).obj (pairSlots.{u} true id Fin.elim0) ⟶
      pairSlots true id Fin.elim0 :=
  ⟨PlainOperator.besideModule.map (NewLabels.colour.map (permutation σ)), fun p p' h i => by
    match p, p', h with
    | .colour (0 : Fin 1), .colour (0 : Fin 1), _ => rfl
    | .module, .module, _ => exact i.elim0⟩

variable {k : Type u} [Field k] [CharZero k]

/-- An action on the product of an inverse image with a sheaf from a base is that of the product if
it is so on inverse images. -/
theorem ActedSheaf.isEquivariant_of_move {Y Y' B : Prestack k} {H : Type*} [Group H]
    {s : H → (Y ⟶ Y)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {s' : H → (Y' ⟶ Y')}
    {hs' : ∀ σ τ, s' σ ≫ s' τ = s' (σ * τ)} {M : ActedSheaf hs} {p : Y' ⟶ Y}
    (hp : ∀ σ, s' σ ≫ p = p ≫ s σ) {r : Y' ⟶ B} (hr : ∀ σ, s' σ ≫ r = r) {G : sheafColours B}
    (m : ∀ σ, (colourPullback p).obj M.obj ⊗ (colourPullback r).obj G ≅
      (colourPullback (s' σ)).obj ((colourPullback p).obj M.obj ⊗ (colourPullback r).obj G))
    (hm) (h : ∀ σ, ∃ h₁ h₂, μ (colourPullback (s' σ)) _ _ ≫ (m σ).inv =
      (eqToHom h₁ ≫ (colourPullback p).map (M.move σ).inv) ⊗ₘ eqToHom h₂) :
    ActedObject.IsEquivariant ⟨_, m, hm⟩ ((M.pullback hs' p hp).tensor (.ofBase hr G)) (𝟙 _) := by
  let A := M.pullback hs' p hp
  let O : ActedSheaf hs' := .ofBase hr G
  have key : (A.tensor O).IsEquivariant ⟨_, m, hm⟩ (𝟙 (A.obj ⊗ O.obj)) := by
    refine ActedSheaf.isEquivariant_tensor_iff.2 fun σ => ?_
    obtain ⟨h₁, h₂, h₃⟩ := h σ
    exact (congrArg (μ (colourPullback (s' σ)) _ _ ≫ ·) ((congrArg (· ≫ (m σ).inv)
      ((colourPullback (s' σ)).map_id (A.obj ⊗ O.obj))).trans (Category.id_comp _))).trans
        (h₃.trans (Category.comp_id _).symm)
  exact ActedObject.IsEquivariant.inv (c := A.tensor O) (c' := ⟨_, m, hm⟩)
    (θ := Iso.refl (A.obj ⊗ O.obj)) key

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴]
  [Category* 𝒵] {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}

open SystemOp SystemReading

section Pairs

variable {R : SheafReading hm X W P' O} {T : SystemReading R P c Z} {r s t n : ℕ}

/-- Maps of sheaves over maps of labels, as operations. -/
theorem SheafOp.comp_ofHom {Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q')
    {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))}
    {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q'.card))}
    {α : (sheafRelabel (NewLabels.Hom.label s)).obj A ⟶ B}
    {x : BaseChange (CommonLabels.forget.{u + 1} (Fin (Q.card + 1))) P'}
    {x' : BaseChange (CommonLabels.forget.{u + 1} (Fin (Q'.card + 1))) P'}
    (f : x ⟶ (R.point Q.card).obj A) (f' : x' ⟶ (R.point Q'.card).obj B)
    (q : (relabelObjects (NewLabels.Hom.label s)).obj x ⟶ x')
    (h : q.total ≫ f'.total = f.total ≫ colourOver R s α) :
    OpTo.comp ((R.read Q'.card).map q) (ofHom R f') =
      OpTo.map (relabel R (NewLabels.Hom.label s) (ofHom R f)) α := by
  have e : q ≫ f' = (relabelObjects (NewLabels.Hom.label s)).map f ≫ overLabels R s α :=
    labelledColour_ext h
  refine (ofHom_comp R q f').symm.trans ((congrArg (ofHom R) e).trans ?_)
  rw [ofHom_comp, ofHom_overLabels, ← OpTo.comp_map, ← ofPart_comp, Category.comp_id, relabel_ofHom]

namespace SystemPair

/-- The colour of a sheaf beside a module, with its own labels. -/
def ofWhole {l : Fin s → Fin (n + 1)} {y : 𝒴}
    {C : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
    {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}
    (hy : P.obj y = ModuleFibre.withModule (oneColour n true) s)
    {γ : c.obj y ⟶ (R.colour n).obj C} (hγ : P'.IsStronglyCocartesian (𝟙 (wholeObj.{u} n)) γ)
    {m : y ⟶ (T.module s).obj D}
    (hm' : P.IsStronglyCocartesian (ModuleFibre.forgetColours (oneColour n true) s) m) :
    SystemPair T true id l y C D where
  obj_eq := hy
  colour := SheafOp.ofHom R (colourMap (e := id) (T := T) hy hγ.toIsHomLift)
  isUniversalArrow_colour := SheafOp.isUniversalArrow_ofHom R hγ
  positions_colour := by
    refine (SheafOp.positions_ofHom R _).trans ((congrArg (eqToHom _ ≫ ·) ?_).trans
      (comp_allPoints_of_isIso _))
    funext (p : Fin 1)
    match p with
    | 0 => rfl
  module := m
  isStronglyCocartesian_module := hm'

/-- Maps of pairs that keep the module. -/
theorem comp_moduleOp {t' r' : ℕ} {b b' : Bool} {φ : Fin (t + 1) → Fin (t' + 1)}
    {e : Fin (r + 1) → Fin (t + 1)} {e' : Fin (r' + 1) → Fin (t' + 1)} {l : Fin s → Fin (t + 1)}
    {l' : Fin s → Fin (t' + 1)} {y y' : 𝒴} {C : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}
    {C' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t'))}
    {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}
    (x : SystemPair T b e l y C D) (x' : SystemPair T b' e' l' y' C' D)
    (p : (relabelModules P φ).obj x.object ⟶ x'.object) (hq : ∀ i, φ (l i) = l' i)
    (h : p.total ≫ x'.module = x.module) :
    OpTo.comp ((T.slots (t' + 1)).map p) x'.moduleOp =
      OpTo.map (relabel T φ x.moduleOp) (eqToHom (systemRelabel_comp hq D).symm) := by
  let g : x.object ⟶ (relabelModules P l).obj ((T.point s).obj D) :=
    ⟨CommonSlots.pairToModule, x.module, x.isStronglyCocartesian_module.toIsHomLift⟩
  have e₀ : (relabelModules P φ).obj ((relabelModules P l).obj ((T.point s).obj D)) =
      (relabelModules P l').obj ((T.point s).obj D) :=
    congrArg (fun ω => (relabelModules P ω).obj ((T.point s).obj D)) (funext hq)
  have h₁ := relabel_ofHom T hq g e₀
  have h₂ : p ≫ (⟨CommonSlots.pairToModule, x'.module,
      x'.isStronglyCocartesian_module.toIsHomLift⟩ :
        x'.object ⟶ (relabelModules P l').obj ((T.point s).obj D)) =
        (relabelModules P φ).map g ≫ eqToHom e₀ := by
    have h₃ : (eqToHom e₀).total = 𝟙 ((T.module s).obj D) :=
      (eqToHom_map (BaseChange.toTotal (CommonSlots.forget.{u + 1} (Fin (t' + 1))) P) e₀).trans
        (eqToHom_refl _ rfl)
    exact labelledHom_ext (h.trans ((congrArg (x.module ≫ ·) h₃).trans (Category.comp_id _)).symm)
  rw [h₁, ← OpTo.map_comp, eqToHom_trans, eqToHom_refl, OpTo.map_id]
  exact (ofHom_comp T p _).symm.trans (congrArg (ofHom T l') h₂)

end SystemPair

end Pairs

section Values

private theorem comp_conj_of_comm {C : Type*} [Category* C] {a b d : C} {f : a ⟶ b} (j : b ≅ d)
    {m : a ⟶ a} {m' : b ⟶ b} (h : m ≫ f = f ≫ m') :
    (f ≫ j.hom) ≫ j.inv ≫ m' ≫ j.hom = m ≫ f ≫ j.hom := by
  simp [reassoc_of% h]

variable {R : SheafReading (isCoCartesianFamily_moduleFamilyProj k) X W P' O}
  {T : SystemReading R P c Z} {P₀ : 𝒵 ⥤ PlainOperator.{u + 1}} {c₀ : 𝒵 ⥤ 𝒳} {F : 𝒵 ⥤ 𝒴}
  (hF : ColouredFunctor P' P₀ c₀ P c F) {n : ℕ}
  (hev : ∀ σ : Equiv.Perm (Labels.{u} n), Prestack.prod.map (𝟙 _) (tuplesDiagonal X σ) ≫
    restrictToTuple X W _ = restrictToTuple X W _ ≫ spreadDiagonal X W σ)
  {Q : ActedSheaf (s := fun σ : Equiv.Perm (Labels.{u} n) => spreadDiagonal X W σ)
    fun σ τ => (spreadDiagonal_comp X W τ σ).symm} {v : 𝒵}
  (E : SymmetricAction P₀ c₀ (actedColour R Q)
    (fun σ : Equiv.Perm (Fin (n + 1)) => changeModule.{u} ⇑σ⁻¹) v)
  {D : sheafColours (localSystemsWithTuples X W (ULift.{u} (Fin 0)))}
  {i : F.obj v ≅ (T.module 0).obj D}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) i.hom)

include hF hi in
/-- The permutations of the labels on the value of the colour of a symmetric sheaf. -/
theorem exists_iso_labelHom : ∃ (j : F.obj E.value.obj ≅ (T.module (n + 1)).obj
      ((systemRestrict _ X W n).obj Q.obj ⊗ (systemRelabel Fin.elim0).obj D))
    (_ : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom),
    ∀ (σ : Equiv.Perm (Labels.{u} n))
      (hf : P.IsHomLift (CommonSlots.changeLabels ⇑(labelPerm n σ)).1
        (j.inv ≫ F.map (E.value.move (labelPerm n σ)⁻¹).hom ≫ j.hom)),
      μ (systemRelabel ⇑(labelPerm n σ)) _ _ ≫ labelHom hf =
        (eqToHom (relabel_restrict ⇑(labelPerm n σ) Q.obj).symm ≫
          (systemRestrict _ X W n).map (Q.move σ).inv ⊗ₘ
            eqToHom (systemRelabel_comp (fun i => i.elim0) D).symm) := by
  have hγ : P'.IsStronglyCocartesian (𝟙 (wholeObj.{u} n))
      (hF.colours.hom.app E.pair.obj ≫ E.colour.hom) := by
    have h := E.isHomLift_colour.comp_left_id (hF.isHomLift_colours E.pair.obj)
    infer_instance
  have hm : P.IsStronglyCocartesian (ModuleFibre.forgetColours (oneColour n true) 0)
      (F.map E.module ≫ i.hom) :=
    (hF.keepsLifts.isStronglyCocartesian E.isStronglyCocartesian_module).comp_right_id
      (U := HeckeActionOperad.moduleObject 0) (.of_iso _ _ i)
  let x : SystemPair T true id Fin.elim0 (F.obj E.pair.obj) Q.obj D :=
    .ofWhole (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ hm.toIsHomLift) hγ hm
  obtain ⟨K, j₀, hj₀⟩ := T.exists_iso (n := n + 1) (E.value.map hF.keepsLifts).obj_eq
  have hv : P.IsStronglyCocartesian (pairAction.{u} (r := n) true id Fin.elim0)
      (F.map E.act ≫ j₀.hom) := by
    rw [← actAt_eq]
    exact (hF.keepsLifts.isStronglyCocartesian E.isStronglyCocartesian_act).comp_right_id
      (U := HeckeActionOperad.moduleObject (n + 1)) (.of_iso _ _ j₀)
  have := x.isIso_value hv
  let e := asIso (x.value hv.toIsHomLift)
  let j := j₀ ≪≫ (T.module (n + 1)).mapIso e.symm
  have ha : P.IsHomLift (pairAction.{u} (r := n) true id Fin.elim0)
      ((F.map E.act ≫ j₀.hom) ≫ (T.module (n + 1)).map e.inv) :=
    hv.toIsHomLift.comp_right_id (T.isHomLift_module e.inv)
  have hx : x.value ha = 𝟙 _ := (x.value_comp hv.toIsHomLift e.inv ha).trans e.hom_inv_id
  refine ⟨j, hj₀.comp_right_id (T.isHomLift_module e.inv), fun σ hf => ?_⟩
  let τ := labelPerm n σ
  have hσ : Equiv.ulift.{u}.permCongr.symm τ⁻¹⁻¹ = σ :=
    (congrArg _ (inv_inv τ)).trans (Equiv.symm_apply_apply _ σ)
  have h₁ : P₀.IsHomLift (PlainOperator.besideModule.map (NewLabels.colour.map (permutation σ)))
      (E.pair.move τ⁻¹).hom := by
    have h := E.pair.isHomLift_move τ⁻¹
    rwa [hσ] at h
  have h₂ : c₀.map (E.pair.move τ⁻¹).hom ≫ E.colour.hom = E.colour.hom ≫ colourMove R Q σ :=
    (E.map_move τ⁻¹).trans (congrArg (E.colour.hom ≫ colourMove R Q ·) hσ)
  let p : (relabelModules P ⇑τ).obj x.object ⟶ x.object :=
    ⟨CommonSlots.permutePair σ, F.map (E.pair.move τ⁻¹).hom, hF.keepsLifts.isHomLift h₁⟩
  let γ := SystemPair.colourMap (e := id) (l := Fin.elim0) (T := T) x.obj_eq hγ.toIsHomLift
  have hα := SheafOp.comp_ofHom (permutation σ) (α := (Q.move σ).inv) γ γ
    ((colourObjects T.keepsLifts (n + 1)).map p)
      ((hF.colours.hom.naturality_assoc (E.pair.move τ⁻¹).hom E.colour.hom).trans
        ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm))
  have hβ := x.comp_moduleOp x p (fun i => i.elim0)
    ((F.map_comp_assoc _ _ _).symm.trans (congrArg (F.map · ≫ i.hom) (E.move_module τ⁻¹)))
  have h₃ := x.value_square x p hα hβ ha ha hf (by
    have h₄ : (F.map E.act ≫ j₀.hom) ≫ (T.module (n + 1)).map e.inv = F.map E.act ≫ j.hom :=
      Category.assoc _ _ _
    have h₅ : F.map (E.pair.move τ⁻¹).hom ≫ F.map E.act =
        F.map E.act ≫ F.map (E.value.move τ⁻¹).hom :=
      (F.map_comp _ _).symm.trans ((congrArg F.map (E.move_act τ⁻¹)).trans (F.map_comp _ _))
    exact (congrArg (· ≫ _) h₄).trans ((comp_conj_of_comm j h₅).trans (congrArg (_ ≫ ·) h₄.symm)))
  rw [hx, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h₃
  exact h₃

include hi in
/-- **The value of the colour of a symmetric sheaf** on a module is the product of its values at
local systems with the sheaf of the module, with the permutations. -/
theorem exists_symmetricValue_iso : ∃ (j : F.obj E.value.obj ≅
      (T.module (n + 1)).obj (valueBeside hev (Q := Q) D).obj)
    (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom),
    (T.bundleRead.actedSheaf (labelPerm n) (E.value.map hF.keepsLifts) j hj).IsEquivariant
      (valueBeside hev D) (𝟙 _) := by
  obtain ⟨j, hj, h⟩ := exists_iso_labelHom hF E hi
  let N := T.bundleRead.actedSheaf (labelPerm n) (E.value.map hF.keepsLifts) j hj
  have h' (σ : Equiv.Perm (Labels.{u} n)) : ∃ h₁ h₂,
      μ (colourPullback ((systemSpaces X W).relabel ⇑(labelPerm n σ))) _ _ ≫ (N.move σ).inv =
      (eqToHom h₁ ≫ (colourPullback (restrictToTuple X W (Labels.{u} n))).map (Q.move σ).inv) ⊗ₘ
        eqToHom h₂ := by
    have hf := (BundleRead.isStronglyCocartesian_move (T := T.bundleRead)
      (E.value.map hF.keepsLifts) j hj (labelPerm n σ)).toIsHomLift
    have h₁ : BundleRead.sheafHom (T := T.bundleRead) hf = labelHom hf :=
      BundleRead.sheafHom_eq hf (ofModule_labelled hf)
    exact ⟨_, _, (congrArg (μ (systemRelabel ⇑(labelPerm n σ)) _ _ ≫ ·) h₁).trans (h σ hf)⟩
  exact ⟨j, hj, ActedSheaf.isEquivariant_of_move (M := Q) hev
    (fun σ => (systemSpaces X W).relabel_elim0 (labelPerm n σ)) N.move N.move_mul h'⟩

end Values

end SatakeTheory.MainEquivalence

end
