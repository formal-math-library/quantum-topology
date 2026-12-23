import Canon.Lemmas.MainEquivalence.Families.Proofs.ActionSquares
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.TransferredValues

/-!
# Actions of crystals at other labels

A crystal on tuples of points of a curve that acts on a module can be pulled back along a map of
labels.  If a functor reads the modules as sheaves on spaces with points and is an equivalence on
modules without colours, then the pullback acts on the module, too, and its value under any such
functor is the pullback of the value.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PointedSpaces.relabelValue`: values at other labels.
* `SatakeTheory.MainEquivalence.CrystalPair.Relabels`: actions at other labels.
* `SatakeTheory.MainEquivalence.CrystalFunctor.value_eq_relabelValue`: their values.
* `SatakeTheory.MainEquivalence.CrystalFunctor.exists_relabels`: they exist.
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

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}

/-- The value of a crystal beside a sheaf, at other labels. -/
def PointedSpaces.relabelValue (G : PointedSpaces X) {m n s : ℕ} {φ : Fin (n + 1) → Fin (m + 1)}
    {l : Fin s → Fin (n + 1)} {l' : Fin s → Fin (m + 1)} (hl : ∀ i, φ (l i) = l' i)
    {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {O : sheafColours (G.space s)}
    {N : sheafColours (G.space (n + 1))} {N' : sheafColours (G.space (m + 1))}
    (κ : (G.pullSheaves φ).obj N ⟶ N')
    (w : (pullbackColourMap hm (G.tuple (n + 1))).obj A ⊗ (G.pullSheaves l).obj O ⟶ N) :
    (pullbackColourMap hm (G.tuple (m + 1))).obj ((crystalRelabel X hm φ).obj A) ⊗
      (G.pullSheaves l').obj O ⟶ N' :=
  (eqToHom (G.relabel_pullCrystals φ A).symm ⊗ₘ eqToHom (G.pullSheaves_comp hl O)) ≫
    μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map w ≫ κ

/-- The action `h'` of a crystal at other labels is the action `h`, followed by a map of modules. -/
def CrystalPair.Relabels {𝒴 : Type*} [Category* 𝒴] {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}}
    {E₀ : SSet.{u + 1}} {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
    {hg₀ : g₀ ≫ p₀ = tupleFamily.proj X} {c₀ : 𝒴 ⥤ hoFunctor.obj E₀} {m n s : ℕ}
    (φ : Fin (n + 1) → Fin (m + 1)) {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {v : 𝒴}
    (x : CrystalPair P₀ hg₀ c₀ A s v)
    (x' : CrystalPair P₀ hg₀ c₀ ((crystalRelabel X hm φ).obj A) s v) {N N' : 𝒴} (h : x.object ⟶ N)
    (b : N ⟶ N') (h' : x'.object ⟶ N') : Prop :=
  ∃ (r : x.object ⟶ x'.object) (ψ : (relabelObjects φ).obj ((crystalPoint X n hm).obj A) ⟶
      (crystalPoint X m hm).obj ((crystalRelabel X hm φ).obj A)),
    P₀.IsHomLift (relabelBeside φ s) r ∧
    (crystalOp hm _).comp ((crystalRead X m hm).map ψ) = CrystalOp.relabel φ (crystalOp hm A) ∧
    c₀.map r ≫ x'.colour = x.colour ≫ (mapHo g₀).map ψ.total ∧ r ≫ x'.module = x.module ∧
    h ≫ b = r ≫ h'

namespace CrystalFunctor

variable {𝒴 : Type*} [Category* 𝒴] {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}} {E₀ : SSet.{u + 1}}
  {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  {hg₀ : g₀ ≫ p₀ = tupleFamily.proj X} {c₀ : 𝒴 ⥤ hoFunctor.obj E₀}
  {𝒴₁ : Type*} [Category* 𝒴₁] {P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒴₁ ⥤ hoFunctor.obj E} {F : 𝒴 ⥤ 𝒴₁}
  {G : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)}
  {T : BundleRead G P Z I} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c F hm) {m n s t : ℕ}
  {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {v : 𝒴} (x : CrystalPair P₀ hg₀ c₀ A s v)
  {M : ℳ s} {i : F.obj v ≅ (T.module s).obj M}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i.hom) {l : Fin s → Fin (n + 1)}
  {N : 𝒴} {h : x.object ⟶ N} (hh : P₀.IsHomLift (actingCrystal n l) h) {L : ℳ (n + 1)}
  {j : F.obj N ≅ (T.module (n + 1)).obj L}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)

variable (hI : IsColouring (indexFunctor p₀) P₀ c₀)
  (hF : ∀ {a b : 𝒴}, P₀.obj a = PlainOperator.moduleObject (m + 1) →
    P₀.obj b = PlainOperator.moduleObject (m + 1) → ∀ {f : F.obj a ⟶ F.obj b},
      P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (m + 1))) f →
        ∃! g : a ⟶ b, P₀.IsHomLift (𝟙 (PlainOperator.moduleObject (m + 1))) g ∧ F.map g = f)

include Φ hI hF in
/-- Maps to modules are determined by their images, if the functor is faithful on modules. -/
theorem eq_of_map_eq {S : PlainOperator.{u + 1}} {ρ : S ⟶ PlainOperator.moduleObject (m + 1)}
    {a b : 𝒴} {f f' : a ⟶ b} (hf : P₀.IsHomLift ρ f) (hf' : P₀.IsHomLift ρ f')
    (h : F.map f = F.map f') : f = f' := by
  obtain ⟨N₀, z, hz⟩ := hI.exists_lift ρ (@IsHomLift.domain_eq _ _ _ _ P₀ _ _ _ _ _ _ hf)
  obtain ⟨q, ⟨hq, rfl⟩, -⟩ := hz.existsUnique_comp (Category.comp_id _) hf
  obtain ⟨q', ⟨hq', rfl⟩, -⟩ := hz.existsUnique_comp (Category.comp_id _) hf'
  have e := (Φ.keepsLifts.isStronglyCocartesian hz).hom_ext (Φ.keepsLifts.isHomLift hq)
    (Φ.keepsLifts.isHomLift hq') (by rw [← F.map_comp, ← F.map_comp, h])
  refine congrArg (z ≫ ·) ((hF (@IsHomLift.codomain_eq _ _ _ _ P₀ _ _ _ _ _ _ hz.toIsHomLift)
    (@IsHomLift.codomain_eq _ _ _ _ P₀ _ _ _ _ _ _ hf) (Φ.keepsLifts.isHomLift hq)).unique
      ⟨hq, rfl⟩ ⟨hq', e.symm⟩)

include Φ hI hF in
/-- **Squares of values are squares of actions.** -/
theorem comp_eq_of_value_relabel (φ : Fin (n + 1) → Fin (m + 1))
    {B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
    {x' : CrystalPair P₀ hg₀ c₀ B s v} {l' : Fin s → Fin (m + 1)} (hl : ∀ i, φ (l i) = l' i)
    {r : x.object ⟶ x'.object} (hr : P₀.IsHomLift (relabelBeside φ s) r)
    {ψ : (relabelObjects φ).obj ((crystalPoint X n hm).obj A) ⟶ (crystalPoint X m hm).obj B}
    {f : (crystalRelabel X hm φ).obj A ⟶ B}
    (hψ : (crystalOp hm B).comp ((crystalRead X m hm).map ψ) =
      (CrystalOp.relabel φ (crystalOp hm A)).map f)
    (hα : c₀.map r ≫ x'.colour = x.colour ≫ (mapHo g₀).map ψ.total)
    (hw : r ≫ x'.module = x.module) {N' : 𝒴} {h' : x'.object ⟶ N'}
    (hh' : P₀.IsHomLift (actingCrystal m l') h') {L' : ℳ (m + 1)}
    {j' : F.obj N' ≅ (T.module (m + 1)).obj L'}
    (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (m + 1))) j'.hom) {b : N ⟶ N'}
    (hb : P₀.IsHomLift (changeModule φ) b)
    {κ : (T.module (n + 1)).obj L ⟶ (T.module (m + 1)).obj L'}
    (hκ : P.IsHomLift (CommonSlots.changeLabels φ).1 κ) (hκb : j.hom ≫ κ = F.map b ≫ j'.hom)
    (h₁ : μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map (Φ.value K x hi hh hj) ≫
        BundleRead.sheafHom hκ =
      ((eqToHom (G.relabel_pullCrystals φ A) ≫ (pullbackColourMap hm (G.tuple (m + 1))).map f) ⊗ₘ
        eqToHom (G.pullSheaves_comp hl ((I s).obj M)).symm) ≫ Φ.value K x' hi hh' hj') :
    h ≫ b = r ≫ h' := by
  let p : (BaseSlots.relabelObjects P φ).obj (Φ.pair K x hi l).object ⟶
      (Φ.pair K x' hi l').object :=
    ⟨BaseSlots.relabelPair φ hl, F.map r, Φ.keepsLifts.isHomLift hr⟩
  have e := (Φ.pair K x hi l).comp_eq_of_value (Φ.pair K x' hi l') p
    (K.comp_op_relabel _ _ φ _ _ p hψ ((Φ.colour_comp r x'.colour).symm.trans
      ((congrArg Φ.colour hα).trans (Φ.colour_map x.colour _))))
    ((Φ.pair K x hi l).comp_moduleOp_of_eq (Φ.pair K x' hi l') p hl (by
      change F.map r ≫ F.map x'.module ≫ i.hom = F.map x.module ≫ i.hom
      rw [← F.map_comp_assoc, hw]))
    (Φ.isHomLift_action x hh hj) (Φ.isHomLift_action x' hh' hj') hκ
    (ObjectProperty.hom_ext _ (Subtype.ext (relabelBeside_comp_actingCrystal hl))) h₁
  have h₂ : P₀.IsHomLift (actingCrystal n l ≫ changeModule φ) (r ≫ h') :=
    relabelBeside_comp_actingCrystal hl ▸
      (inferInstance : P₀.IsHomLift (relabelBeside φ s ≫ actingCrystal m l') (r ≫ h'))
  refine Φ.eq_of_map_eq hI hF (ρ := actingCrystal n l ≫ changeModule φ) inferInstance h₂ ?_
  refine (cancel_mono j'.hom).1 ?_
  rw [F.map_comp, Category.assoc, ← hκb, F.map_comp, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans e

variable {φ : Fin (n + 1) → Fin (m + 1)} {l' : Fin s → Fin (m + 1)} (hl : ∀ i, φ (l i) = l' i)
  {x' : CrystalPair P₀ hg₀ c₀ ((crystalRelabel X hm φ).obj A) s v} {N' : 𝒴} {L' : ℳ (m + 1)}
  {j' : F.obj N' ≅ (T.module (m + 1)).obj L'}
  (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (m + 1))) j'.hom) {b : N ⟶ N'}
  {κ : (T.module (n + 1)).obj L ⟶ (T.module (m + 1)).obj L'}
  (hκ : P.IsHomLift (CommonSlots.changeLabels φ).1 κ) (hκb : j.hom ≫ κ = F.map b ≫ j'.hom)

include hκb in
/-- **Values at other labels.** -/
theorem value_eq_relabelValue {h' : x'.object ⟶ N'} (hh' : P₀.IsHomLift (actingCrystal m l') h')
    (hb : x.Relabels φ x' h b h') :
    Φ.value K x' hi hh' hj' =
      G.relabelValue hl (BundleRead.sheafHom hκ) (Φ.value K x hi hh hj) := by
  obtain ⟨r, ψ, hr, hψ, hα, hw, hb⟩ := hb
  have e := Φ.value_relabel K x hi hh hj φ hl hr (f := 𝟙 _) (hψ.trans (OpTo.map_id _).symm) hα hw
    hh' hj' hb hκ hκb
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at e
  rw [PointedSpaces.relabelValue, e, tensorHom_comp_tensorHom_assoc, eqToHom_trans, eqToHom_trans,
    eqToHom_refl, eqToHom_refl, id_tensorHom_id, Category.id_comp]

include K Φ hI hF hi hh hj hj' hκ hκb hl in
/-- **Actions at other labels exist.** -/
theorem exists_relabels (hb : P₀.IsHomLift (changeModule φ) b) :
    ∃ h' : x'.object ⟶ N', P₀.IsHomLift (actingCrystal m l') h' ∧ x.Relabels φ x' h b h' := by
  obtain ⟨ψ, hψb, hψ⟩ := exists_relabelledCrystal hm φ (𝟙 ((crystalRelabel X hm φ).obj A))
  have hψ' := ((mapObjects (CommonLabels.forget _) hg₀).map ψ).isHomLift
  rw [show ((mapObjects (CommonLabels.forget _) hg₀).map ψ).base = baseRelabel φ from hψb] at hψ'
  obtain ⟨r, ⟨hr, hr₁, hr₂⟩, -⟩ := x.existsUnique_map hI x' (ρ := relabelBeside φ s)
    (ψ := (mapHo g₀).map ψ.total) hψ' (b := x.module) (by
      rw [relabelBeside_comp_toModule]
      exact x.isStronglyCocartesian_module.toIsHomLift)
  obtain ⟨h', ⟨hh', hv⟩, -⟩ := Φ.existsUnique_value K x' hi hj' hI hF
    (@IsHomLift.codomain_eq _ _ _ _ P₀ _ _ _ _ _ _ hb)
    (G.relabelValue hl (BundleRead.sheafHom hκ) (Φ.value K x hi hh hj))
  refine ⟨h', hh', r, ψ, hr, hψ.trans (OpTo.map_id _), hr₁, hr₂,
    Φ.comp_eq_of_value_relabel K x hi hh hj hI hF φ hl hr hψ hr₁ hr₂ hh' hj' hb hκ hκb ?_⟩
  rw [hv, CategoryTheory.Functor.map_id, Category.comp_id, PointedSpaces.relabelValue,
    tensorHom_comp_tensorHom_assoc, eqToHom_trans, eqToHom_trans, eqToHom_refl, eqToHom_refl,
    id_tensorHom_id, Category.id_comp]

end CrystalFunctor

end SatakeTheory.MainEquivalence

end
