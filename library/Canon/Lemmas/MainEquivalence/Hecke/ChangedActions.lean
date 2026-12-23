import Canon.Lemmas.MainEquivalence.Hecke.ChangedColourValues
import Canon.Lemmas.MainEquivalence.Hecke.SheavesInTurn

/-!
# Sheaves that act in turn, with isomorphic values

Sheaves act in turn on modules.  They still do so when their values are replaced by isomorphic ones.

## Main definitions and results

* `SatakeTheory.ColourValues.withValue`: isomorphic values.
* `SatakeTheory.SheafColours.ActInTurn.withValue`: isomorphic values of the product.
* `SatakeTheory.SheafColours.ActInTurn.withFirstValue`,
  `SatakeTheory.SheafColours.ActInTurn.withSecondValue`: isomorphic values of the two sheaves.
-/

universe v₁ v₂ u₁ u₂ w u

open CategoryTheory Opposite MonoidalCategory LanglandsStatement TensorPullback

noncomputable section

namespace SatakeTheory

open NewLabels SatakeTheory.MainEquivalence

section

variable {𝒳 𝒴 𝒜 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒜]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}
  {X Y : 𝒜 ⥤ PlainOperator.{w}} {α : X ⟶ Y} {F : 𝒜 ⥤ 𝒳} {M N N' : 𝒜 ⥤ 𝒴}
  (v : ColourValues P P' c α F M N) (i : N ≅ N')

/-- Isomorphic values. -/
def ColourValues.withValue (hi : ∀ a, P'.IsHomLift (𝟙 (Y.obj a)) (i.hom.app a)) :
    ColourValues P P' c α F M N' :=
  have hF (a : 𝒜) : P.IsHomLift (𝟙 (X.obj a).points) ((Iso.refl F).hom.app a) :=
    IsHomLift.id (@IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ _ _ (v.isHomLift_colour a))
  { v with
    act := v.act ≫ i.hom
    isHomLift_value := (v.ofIso (Iso.refl F) hF i hi).isHomLift_value
    isStronglyCocartesian_act := (v.ofIso (Iso.refl F) hF i hi).isStronglyCocartesian_act }

end

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {S : Type u₁}
  [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  {K : SheafColours P F Y first second} {r : ℕ} {Q : NewLabels.{u + 1} (r + 1)}
  {A : 𝒜 (Y.obj (op ⟨r, Fin.elim0⟩))} {B C : 𝒜 (Y.obj (op ((forgetMarks (r + 1)).obj Q)))}
  {e : (F.map (Y.map ((joinMarks r).app Q).op)).obj
    ((F.map (second.app (op ((withFirst r).obj Q)))).obj B ⊗
      (F.map (first.app (op ((withFirst r).obj Q)))).obj A) ≅ C}
  {𝒞 𝒟 𝒴 : Type*} [Category* 𝒞] [Category* 𝒟] [Category* 𝒴] {P' : 𝒴 ⥤ PlainOperator.{u + 1}}
  {c : 𝒴 ⥤ 𝒳} {M M₁ N N' : 𝒞 ⥤ 𝒴}
  {v₁ : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨r, Fin.elim0⟩).obj A)) M M₁}
  {v₂ : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒞).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒞).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj B)) M₁ N}
  {v : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒞).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒞).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj C)) M N'} {i : N ≅ N'}

namespace SheafColours.ActInTurn

/-- Isomorphic values of the product. -/
theorem withValue (h : K.ActInTurn e v₁ v₂ v i) {N'' : 𝒞 ⥤ 𝒴} (φ : N' ≅ N'')
    (hφ : ∀ Z, P'.IsHomLift (𝟙 (PlainOperator.moduleObject (Q.card + 1))) (φ.hom.app Z)) :
    K.ActInTurn e v₁ v₂ (v.withValue φ hφ) (i ≪≫ φ) := by
  intro T a b ha hb
  obtain ⟨W, t, γ, g₁, g₂, g, ht, hγ, hg₁, hg₂, hg, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := h ha hb
  refine ⟨W, t, γ, g₁, g₂, g, ht, hγ, hg₁, hg₂, hg, e₁, e₂, e₃, e₄, e₅, e₆, ?_⟩
  change g₂ ≫ v₂.act ≫ i.hom ≫ φ.hom = g ≫ v.act ≫ φ.hom
  simpa only [Category.assoc] using congrArg (· ≫ φ.hom) e₇

/-- Isomorphic values of the second sheaf. -/
theorem withSecondValue (h : K.ActInTurn e v₁ v₂ v i) {N'' : 𝒞 ⥤ 𝒴} (φ : N ≅ N'')
    (hφ : ∀ Z, P'.IsHomLift (𝟙 (PlainOperator.moduleObject (Q.card + 1))) (φ.hom.app Z)) :
    K.ActInTurn e v₁ (v₂.withValue φ hφ) v (φ.symm ≪≫ i) := by
  intro T a b ha hb
  obtain ⟨W, t, γ, g₁, g₂, g, ht, hγ, hg₁, hg₂, hg, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := h ha hb
  refine ⟨W, t, γ, g₁, g₂, g, ht, hγ, hg₁, hg₂, hg, e₁, e₂, e₃, e₄, e₅, e₆, ?_⟩
  change g₂ ≫ (v₂.act ≫ φ.hom) ≫ φ.inv ≫ i.hom = g ≫ v.act
  rw [Category.assoc, Iso.hom_inv_id_assoc, e₇]

/-- Isomorphic values of the first sheaf. -/
theorem withFirstValue {G G' : 𝒟 ⥤ 𝒞} {L N'' : 𝒟 ⥤ 𝒴}
    {u : ColourValues P P' c ((Functor.const 𝒟).map (actAt.{u} (r := r) id id))
      ((Functor.const 𝒟).obj ((K.colour ⟨r, Fin.elim0⟩).obj A)) L (G ⋙ M₁)}
    {w : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒟).obj Q) (actMarked (r + 1)))
      ((Functor.const 𝒟).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj C)) L N''}
    {i : G ⋙ N ≅ N''} (h : K.ActInTurn e u (v₂.restrict G) w i) (η : G ≅ G')
    (hη : ∀ Z, P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) (M₁.map (η.hom.app Z))) :
    K.ActInTurn e (u.withValue (Functor.isoWhiskerRight η M₁) hη) (v₂.restrict G') w
      (Functor.isoWhiskerRight η.symm N ≪≫ i) := by
  intro T a b ha hb
  obtain ⟨W, t, γ, g₁, (g₂ : W ⟶ G ⋙ v₂.pair), g, ht, hγ, hg₁, hg₂, hg, e₁, e₂, e₃, e₄, e₅, e₆,
    e₇⟩ := h ha hb
  refine ⟨W, t, γ, g₁, g₂ ≫ Functor.whiskerRight η.hom v₂.pair, g, ht, hγ, hg₁, fun Z => ?_, hg,
    e₁, ?_, e₃, e₄, ?_, e₆, ?_⟩
  · have h₁ := hg₂ Z
    have h₂ : P'.IsHomLift (𝟙 ((besideMarked (r + 1)).obj Q)) (v₂.pair.mapIso (η.app Z)).hom :=
      (besideMarked (r + 1)).map_id Q ▸ v₂.isHomLift_pair (η.hom.app Z)
    have h₃ := Functor.IsStronglyCocartesian.of_iso P' (𝟙 ((besideMarked (r + 1)).obj Q))
      (v₂.pair.mapIso (η.app Z))
    exact (congrArg (P'.IsStronglyCocartesian · _) (Category.comp_id _)).mp
      (@Functor.IsStronglyCocartesian.comp _ _ _ _ P' _ _ _ _ _ _ _ _ _ _ h₁ h₃)
  · ext Z
    have h₁ : c.map (g₂.app Z) ≫ v₂.colour.hom.app (G.obj Z) = _ := NatTrans.congr_app e₂ Z
    have h₂ := v₂.colour.hom.naturality (η.hom.app Z)
    change c.map (g₂.app Z ≫ v₂.pair.map (η.hom.app Z)) ≫ v₂.colour.hom.app (G'.obj Z) = _
    rw [c.map_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) (h₂.trans (Category.comp_id _))).trans h₁
  · ext Z
    have h₁ : g₂.app Z ≫ v₂.toModule.app (G.obj Z) = _ := NatTrans.congr_app e₅ Z
    have h₂ := v₂.toModule.naturality (η.hom.app Z)
    change (g₂.app Z ≫ v₂.pair.map (η.hom.app Z)) ≫ v₂.toModule.app (G'.obj Z) =
      g₁.app Z ≫ u.act.app Z ≫ M₁.map (η.hom.app Z)
    rw [Category.assoc, h₂]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))
  · ext Z
    have h₁ : g₂.app Z ≫ v₂.act.app (G.obj Z) ≫ i.hom.app Z = _ := NatTrans.congr_app e₇ Z
    have h₂ := v₂.act.naturality (η.hom.app Z)
    change (g₂.app Z ≫ v₂.pair.map (η.hom.app Z)) ≫ v₂.act.app (G'.obj Z) ≫
      N.map (η.inv.app Z) ≫ i.hom.app Z = _
    rw [Category.assoc, reassoc_of% h₂, ← N.map_comp_assoc, Iso.hom_inv_id_app, N.map_id,
      Category.id_comp]
    exact h₁

end SheafColours.ActInTurn

end SatakeTheory

end
