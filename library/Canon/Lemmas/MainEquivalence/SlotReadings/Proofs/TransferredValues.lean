import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalActions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions

/-!
# Values of crystals under two functors

Let two functors take modules with colours to sheaves on spaces with points, and keep the colours of
crystals.  If the actions of crystals on a module are maps out of the pullbacks of the crystals on
the first spaces, then a universal map there gives a universal map on the second ones.  It keeps the
changes of labels that the first one keeps.

## Main results

* `SatakeTheory.MainEquivalence.CrystalFunctor.comp_eq_of_value`: actions that keep changes of labels.
* `SatakeTheory.MainEquivalence.exists_transferredValue`: the universal map.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement
  AlgebraicGeometry InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The labels of a module change. -/
abbrev changeModule {m n : ℕ} (φ : Fin m → Fin n) :
    PlainOperator.moduleObject.{u + 1} m ⟶ PlainOperator.moduleObject n :=
  show HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n
    from (CommonSlots.changeLabels φ).1

/-- Crystals act at other labels. -/
theorem relabelBeside_comp_actingCrystal {m n s : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}
    {l : Fin s → Fin (m + 1)} {l' : Fin s → Fin (n + 1)} (hl : ∀ i, φ (l i) = l' i) :
    relabelBeside φ s ≫ actingCrystal n l' = actingCrystal m l ≫ changeModule.{u} φ := by
  let f : ModuleFibre.withModule (oneColour.{u} m false) s ⟶
    ModuleFibre.withModule (oneColour n false) s := HeckeActionOperad.ofPoints (relabelBase φ) id
  have h₁ : f ≫ pairAction false id l' = pairAction.{u} false φ l' :=
    eq_pairAction (HeckeActionOperad.compAct_of_index f (pairAction false id l') (a := (0 : Fin 1))
      (b := (0 : Fin 1)) rfl) rfl
  refine h₁.trans (Eq.trans ?_ (pairAction_comp_relabelModule φ).symm)
  exact congrArg (pairAction false φ) (funext fun i => (hl i).symm)

/-- The crystal at other labels is forgotten. -/
theorem relabelBeside_comp_toModule {m n s : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    relabelBeside φ s ≫ PlainOperator.toModule ⟨baseColour.{u + 1} n, s⟩ =
      PlainOperator.toModule ⟨baseColour m, s⟩ := by
  let f : ModuleFibre.withModule (oneColour.{u} m false) s ⟶
    ModuleFibre.withModule (oneColour n false) s := HeckeActionOperad.ofPoints (relabelBase φ) id
  exact LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    HeckeActionOperad.compAct_of_index f (ModuleFibre.forgetColours (oneColour n false) s) (a := a)
      (b := a) rfl) rfl fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

/-- Changes of labels that are inverse to each other. -/
theorem changeModule_comp_changeModule {m n : ℕ} {φ : Fin m → Fin n} {χ : Fin n → Fin m}
    (h : ∀ i, χ (φ i) = i) : changeModule.{u} φ ≫ changeModule χ = 𝟙 _ :=
  (ModuleFibre.relabelModule_comp φ χ).trans ((congrArg (ModuleFibre.relabelModule _)
    (funext h : χ ∘ φ = id)).trans (ModuleFibre.relabelModule_id _ _))

namespace CrystalFunctor

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {𝒴 : Type*} [Category* 𝒴] {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}} {E₀ : SSet.{u + 1}}
  {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  {hg₀ : g₀ ≫ p₀ = tupleFamily.proj X} {c₀ : 𝒴 ⥤ hoFunctor.obj E₀}
  {𝒴₁ : Type*} [Category* 𝒴₁] {P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒴₁ ⥤ hoFunctor.obj E} {F : 𝒴 ⥤ 𝒴₁}
  {G : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)}
  {T : BundleRead G P Z I} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c F hm) {m n s : ℕ}
  {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {v : 𝒴} (x : CrystalPair P₀ hg₀ c₀ A s v)
  {M : ℳ s} {i : F.obj v ≅ (T.module s).obj M}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i.hom) {l : Fin s → Fin (n + 1)}
  {N : 𝒴} {L : ℳ (n + 1)} {j : F.obj N ≅ (T.module (n + 1)).obj L}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)

/-- **Symmetric actions**: an action of a crystal keeps a change of labels if its value does so
after a map `e` to the sheaf of the module that detects actions. -/
theorem comp_eq_of_value (φ : Fin (n + 1) → Fin (n + 1)) [(G.pullSheaves φ).Faithful]
    (hl : ∀ i, φ (l i) = l i) {O : sheafColours (G.space (n + 1))}
    {e : O ⟶ (G.pullSheaves l).obj ((I s).obj M)}
    (hU : ∀ {h₁ h₂ : x.object ⟶ N} (hh₁ : P₀.IsHomLift (actingCrystal n l) h₁)
      (hh₂ : P₀.IsHomLift (actingCrystal n l) h₂),
        _ ◁ e ≫ Φ.value K x hi hh₁ hj = _ ◁ e ≫ Φ.value K x hi hh₂ hj → h₁ = h₂)
    {r : x.object ⟶ x.object} (hr : P₀.IsHomLift (relabelBeside φ s) r)
    {ψ : (relabelObjects φ).obj ((crystalPoint X n hm).obj A) ⟶ (crystalPoint X n hm).obj A}
    {f : (crystalRelabel X hm φ).obj A ⟶ A}
    (hψ : (crystalOp hm A).comp ((crystalRead X n hm).map ψ) =
      (CrystalOp.relabel φ (crystalOp hm A)).map f)
    (hα : c₀.map r ≫ x.colour = x.colour ≫ (mapHo g₀).map ψ.total)
    (hw : r ≫ x.module = x.module) {b : N ⟶ N}
    {φ' : Fin (n + 1) → Fin (n + 1)} (hφ : ∀ i, φ' (φ i) = i) {b' : N ⟶ N}
    (hb' : P₀.IsHomLift (changeModule φ') b') (hbb' : b' ≫ b = 𝟙 N)
    {h : x.object ⟶ N} (hh : P₀.IsHomLift (actingCrystal n l) h)
    {κ : (T.module (n + 1)).obj L ⟶ (T.module (n + 1)).obj L}
    (hκ : P.IsStronglyCocartesian (CommonSlots.changeLabels φ).1 κ)
    (hκb : j.hom ≫ κ = F.map b ≫ j.hom) {q : (G.pullSheaves φ).obj O ⟶ O}
    (he : (G.pullSheaves φ).map e ≫ eqToHom (G.pullSheaves_comp hl ((I s).obj M)).symm = q ≫ e)
    (h₁ : μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map (_ ◁ e ≫ Φ.value K x hi hh hj) ≫
        BundleRead.sheafHom hκ.toIsHomLift =
      ((eqToHom (G.relabel_pullCrystals φ A) ≫ (pullbackColourMap hm (G.tuple (n + 1))).map f) ⊗ₘ
        q) ≫ _ ◁ e ≫ Φ.value K x hi hh hj) :
    h ≫ b = r ≫ h := by
  have hh' : P₀.IsHomLift (actingCrystal n l) (r ≫ h ≫ b') := by
    have h₂ : P₀.IsHomLift (relabelBeside φ s ≫ actingCrystal n l ≫ changeModule φ')
      (r ≫ h ≫ b') := inferInstance
    rwa [← Category.assoc, relabelBeside_comp_actingCrystal hl, Category.assoc,
      changeModule_comp_changeModule hφ, Category.comp_id] at h₂
  have e₁ : (r ≫ h ≫ b') ≫ b = r ≫ h := by
    rw [Category.assoc, Category.assoc, hbb', Category.comp_id]
  refine Eq.trans (congrArg (· ≫ b) ?_) e₁
  exact (hU hh' hh (Φ.whiskerLeft_comp_value_eq K x hi hh' hj φ hl hr hψ hα hw hh hj e₁ hκ hκb he
    h₁)).symm

end CrystalFunctor

section Transfer

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {𝒴 : Type*} [Category* 𝒴] {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}} {E₀ : SSet.{u + 1}}
  {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  {hg₀ : g₀ ≫ p₀ = tupleFamily.proj X} {c₀ : 𝒴 ⥤ hoFunctor.obj E₀}
  {𝒴₁ : Type*} [Category* 𝒴₁] {P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒴₁ ⥤ hoFunctor.obj E} {F : 𝒴 ⥤ 𝒴₁}
  {G : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)}
  {T : BundleRead G P Z I} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c F hm)
  {𝒴₂ : Type*} [Category* 𝒴₂] {P' : 𝒴₂ ⥤ HeckeActionOperad.{u + 1}} {E' : SSet.{u + 1}}
  {p' : E' ⟶ nerve FactorisationOperad.{u + 1}} {g' : tupleFamily X ⟶ E'}
  {hg' : g' ≫ p' = tupleFamily.proj X} {c' : 𝒴₂ ⥤ hoFunctor.obj E'} {F' : 𝒴 ⥤ 𝒴₂}
  {G' : PointedSpaces X} {ℰ' ℳ' : ℕ → Type*} [∀ n, Category* (ℰ' n)]
  {Z' : ∀ n, ℰ' n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ' n)]
  {I' : ∀ n, ℳ' n ⥤ sheafColours (G'.space n)} {T' : BundleRead G' P' Z' I'}
  {hc' : KeepsLifts P' (indexFunctor p') HeckeActionOperad.algebraPart c'}
  (K' : CrystalOps T' hg' hm hc') (Φ' : CrystalFunctor P₀ hg₀ c₀ P' hg' c' F' hm) {n s : ℕ}
  {v N : 𝒴} {M : ℳ s} {i : F.obj v ≅ (T.module s).obj M}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i.hom)
  {L : ℳ (n + 1)} {j : F.obj N ≅ (T.module (n + 1)).obj L}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)
  {M' : ℳ' s} {i' : F'.obj v ≅ (T'.module s).obj M'}
  (hi' : P'.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i'.hom)
  {L' : ℳ' (n + 1)} {j' : F'.obj N ≅ (T'.module (n + 1)).obj L'}
  (hj' : P'.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j'.hom)
  {l : Fin s → Fin (n + 1)} (hI : IsColouring (indexFunctor p₀) P₀ c₀)

include K' Φ' hi' hj' hI in
/-- **Values of crystals are transferred** from one functor to another: let the actions of crystals
be maps of sheaves after `e`, and let all maps from crystals factor through one map `α`.  Then this is
so for one map on the other side, and this map keeps the changes of labels that `α` keeps. -/
theorem exists_transferredValue {O : sheafColours (G.space (n + 1))}
    {e : O ⟶ (G.pullSheaves l).obj ((I s).obj M)}
    (hv : P₀.obj v = PlainOperator.moduleObject s)
    (hU : ∀ {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} (x : CrystalPair P₀ hg₀ c₀ A s v),
      Function.Bijective fun f : {f : x.object ⟶ N // P₀.IsHomLift (actingCrystal n l) f} =>
        _ ◁ e ≫ Φ.value K x hi f.2 hj)
    (hF' : ∀ {a b : 𝒴}, P₀.obj a = PlainOperator.moduleObject (n + 1) →
      P₀.obj b = PlainOperator.moduleObject (n + 1) → ∀ {f : F'.obj a ⟶ F'.obj b},
        P'.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) f →
          ∃! g : a ⟶ b, P₀.IsHomLift (𝟙 (PlainOperator.moduleObject (n + 1))) g ∧ F'.map g = f)
    {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}
    {α : (pullbackColourMap hm (G.tuple (n + 1))).obj A ⊗ O ⟶ (I (n + 1)).obj L}
    (hα : ∀ A', Function.Bijective fun φ : A' ⟶ A =>
      (pullbackColourMap hm (G.tuple (n + 1))).map φ ▷ O ≫ α) :
    ∃ ε : (pullbackColourMap hm (G'.tuple (n + 1))).obj A ⊗ (G'.pullSheaves l).obj ((I' s).obj M') ⟶
        (I' (n + 1)).obj L',
      (∀ A', Function.Bijective fun φ : A' ⟶ A =>
        (pullbackColourMap hm (G'.tuple (n + 1))).map φ ▷ _ ≫ ε) ∧
      ∀ (φ φ' : Fin (n + 1) → Fin (n + 1)) (_ : ∀ i, φ' (φ i) = i) [(G.pullSheaves φ).Faithful]
        (hl : ∀ i, φ (l i) = l i) (f : (crystalRelabel X hm φ).obj A ⟶ A) {b b' : N ⟶ N}
        (_ : P₀.IsHomLift (changeModule φ') b') (_ : b' ≫ b = 𝟙 N)
        {κ : (T.module (n + 1)).obj L ⟶ (T.module (n + 1)).obj L}
        (hκ : P.IsStronglyCocartesian (CommonSlots.changeLabels φ).1 κ)
        (_ : j.hom ≫ κ = F.map b ≫ j.hom) {q : (G.pullSheaves φ).obj O ⟶ O}
        (_ : (G.pullSheaves φ).map e ≫ eqToHom (G.pullSheaves_comp hl ((I s).obj M)).symm = q ≫ e)
        (_ : μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map α ≫
            BundleRead.sheafHom hκ.toIsHomLift =
          ((eqToHom (G.relabel_pullCrystals φ A) ≫
            (pullbackColourMap hm (G.tuple (n + 1))).map f) ⊗ₘ q) ≫ α)
        {κ' : (T'.module (n + 1)).obj L' ⟶ (T'.module (n + 1)).obj L'}
        (hκ' : P'.IsHomLift (CommonSlots.changeLabels φ).1 κ')
        (_ : j'.hom ≫ κ' = F'.map b ≫ j'.hom),
        μ (G'.pullSheaves φ) _ _ ≫ (G'.pullSheaves φ).map ε ≫ BundleRead.sheafHom hκ' =
          ((eqToHom (G'.relabel_pullCrystals φ A) ≫
            (pullbackColourMap hm (G'.tuple (n + 1))).map f) ⊗ₘ
              eqToHom (G'.pullSheaves_comp hl ((I' s).obj M')).symm) ≫ ε := by
  obtain ⟨x⟩ := nonempty_crystalPair hg₀ hI A hv
  obtain ⟨⟨h, hh⟩, rfl⟩ := (hU x).2 α
  refine ⟨Φ'.value K' x hi' hh hj', fun A' => ?_, ?_⟩
  · obtain ⟨x'⟩ := nonempty_crystalPair hg₀ hI A' hv
    exact Φ'.bijective_whiskerRight_comp_value K' x hi' hh hj' hI hF' x' fun hh' =>
      Φ.existsUnique_mapCrystal_comp K x hi hh hj hI
        (fun hh₁ hh₂ e' => congrArg Subtype.val ((hU x').1 (a₁ := ⟨_, hh₁⟩) (a₂ := ⟨_, hh₂⟩) e'))
          (hα A') hh'
  · intro φ φ' hφ _ hl f b b' hb' hbb' κ hκ hκb q he h₁ κ' hκ' hκb'
    obtain ⟨ψ, hψb, hψ⟩ := exists_relabelledCrystal hm φ f
    have hψ' := ((mapObjects (CommonLabels.forget _) hg₀).map ψ).isHomLift
    rw [show ((mapObjects (CommonLabels.forget _) hg₀).map ψ).base = baseRelabel φ from hψb] at hψ'
    obtain ⟨r, ⟨hr, hr₁, hr₂⟩, -⟩ := x.existsUnique_map hI x (ρ := relabelBeside φ s)
      (ψ := (mapHo g₀).map ψ.total) hψ' (b := x.module) (by
        rw [relabelBeside_comp_toModule]
        exact x.isStronglyCocartesian_module.toIsHomLift)
    · have e₁ := Φ.comp_eq_of_value K x hi hj φ hl (fun hh₁ hh₂ e' =>
        congrArg Subtype.val ((hU x).1 (a₁ := ⟨_, hh₁⟩) (a₂ := ⟨_, hh₂⟩) e')) hr hψ hr₁ hr₂ hφ hb'
          hbb' hh hκ hκb he h₁
      exact Φ'.value_relabel K' x hi' hh hj' φ hl hr hψ hr₁ hr₂ hh hj' e₁ hκ' hκb'

end Transfer

end SatakeTheory.MainEquivalence
