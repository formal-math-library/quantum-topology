import Canon.Lemmas.MainEquivalence.Hecke.ThreeColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.JoinedWords
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SameTurns
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.SameLabelValues

/-!
# A further factor of a word, on local systems with points

Let words of labels act on modules that are sheaves on the local systems with points of the curve.
There the value of a word on a module is the product of its colour with the module at the first
point.  A further factor of the first label acts first.

## Main results

* `MainEquivalence.LabelWord.sameIso_wordStep`: **a further factor of a word acts first.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry.Prestack LanglandsStatement
  InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence Opposite
open DerivedGeometry hiding moduleObject
open CategoryTheory.Functor.LaxMonoidal (μ)
open CategoryTheory.Functor.OplaxMonoidal (δ)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open SatakeTheory.MainEquivalence.SystemOp (relabel_restrict systemRelabel_comp)
open NewLabels (forgetMarks)

namespace MainEquivalence.LabelWord

private theorem turn_of_eq {𝒜 𝒟 : Type*} [Category* 𝒜] [Category* 𝒟] [MonoidalCategory 𝒜]
    [MonoidalCategory 𝒟] (R : 𝒜 ⥤ 𝒟) [R.Monoidal] {V A A' C : 𝒜} {D N G : 𝒟} (e : A' = A)
    {f : V ⊗ A ⟶ C} {g : V ⊗ A' ⟶ C} (hg : g = V ◁ eqToHom e ≫ f) {v : R.obj C ⊗ D ⟶ N}
    {t : R.obj A' ⊗ D ⟶ G} {t' : R.obj A ⊗ D ⟶ G} (ht : t = eqToHom (congrArg R.obj e) ▷ D ≫ t')
    {w : R.obj V ⊗ G ⟶ N}
    (h : R.map g ▷ D ≫ v = δ R V A' ▷ D ≫ (α_ _ _ _).hom ≫ R.obj V ◁ t ≫ w) :
    R.map f ▷ D ≫ v = δ R V A ▷ D ≫ (α_ _ _ _).hom ≫ R.obj V ◁ t' ≫ w := by
  subst e hg ht
  simpa using h

private theorem comp_μ_map {𝒜 𝒟 : Type*} [Category* 𝒜] [Category* 𝒟] [MonoidalCategory 𝒜]
    [MonoidalCategory 𝒟] (G : 𝒜 ⥤ 𝒟) [G.LaxMonoidal] {a b b' c : 𝒜} {x x' : 𝒟} {s : a ⊗ b' ⟶ c}
    {s' : a ⊗ b ⟶ c} (e : b = b') (hs : s' = a ◁ eqToHom e ≫ s) (i : x = x') (q : x = G.obj a)
    (q' : x' = G.obj a) (p : G.obj b = G.obj b') :
    (eqToHom q ⊗ₘ eqToHom p) ≫ μ G a b' ≫ G.map s =
      eqToHom i ▷ _ ≫ (eqToHom q' ⊗ₘ 𝟙 _) ≫ μ G a b ≫ G.map s' := by
  subst e i hs
  simp

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {x : point k ⟶ schemeDeRham X} {𝒱 𝒳 𝒴 𝒵 𝒞 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [Category* 𝒳] [Category* 𝒴] [Category* 𝒵] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒪 : ℕ → Type*} [∀ n, Category* (𝒪 n)]
  {O : ∀ n, 𝒪 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading (isCoCartesianFamily_moduleFamilyProj k) X B P O}
  {V : 𝒱ᵒᵖ ⥤ sheafColours B} [V.Monoidal] {U : 𝒱}
  {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {P₁ : 𝒵 ⥤ HeckeActionOperad.{u + 1}} {c₁ : 𝒵 ⥤ 𝒳}
  {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}
  {T : SystemReading R P₁ c₁ Z} {F : 𝒴 ⥤ 𝒵} (hF : ColouredFunctor P P' c P₁ c₁ F)
  {M : 𝒞 ⥤ 𝒴} {W : 𝒞 ⥤ 𝒞}
  (A : ActingWords P' c (R.sheafColours rfl) x V U M W)
  {S : 𝒞 ⥤ ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    (localSystemsWithTuples X B (Labels.{u} 0))}
  {m : M ⋙ F ≅ S ⋙ T.module 1}
  (hm : ∀ Y, P₁.IsHomLift (𝟙 (moduleObject.{u + 1} 1)) (m.hom.app Y))

/-- **A further factor of the first label of a word acts first**, on local systems with points. -/
theorem sameIso_wordStep (hP : HasTuples P) (a : LabelWord x 𝒱) (Y : 𝒞)
    {K : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      (localSystemsWithTuples X B (ULift.{u} (Fin (a.length + 1))))}
    {n : F.obj ((atWord 𝒞 a ⋙ A.value).obj (W.obj Y)) ≅ (T.module (a.length + 1)).obj K}
    (hn : P₁.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) n.hom)
    {n' : F.obj ((atWord 𝒞 ((mul U).obj a) ⋙ A.value).obj Y) ≅ (T.module (a.length + 1)).obj K}
    (hn' : P₁.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) n'.hom)
    (h : F.map ((A.step a).hom.app Y) ≫ n'.hom = n.hom) :
    (systemRestrict _ X B a.length).map (a.colourMul V U) ▷ _ ≫
        (hF.sameIso (wordAction A ((mul U).obj a) Y) (j := m.app Y) (hm Y) (m := n') hn').hom =
      δ (systemRestrict _ X B a.length) _ _ ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((eqToHom (restrict_firstValue a.length _) ⊗ₘ 𝟙 _) ≫
          μ (systemRelabel (firstLabel a.length)) _ _ ≫
            (systemRelabel (firstLabel a.length)).map (hF.labelValue hm A.labelValues Y)) ≫
              (hF.sameIso (wordAction A a (W.obj Y)) (j := m.app (W.obj Y)) (hm _) (m := n)
                hn).hom := by
  obtain ⟨E⟩ := SheafPair.nonempty R hP (r := 0) (s := a.length) (pointValue V U) (a.colour V)
  obtain ⟨T₀, t₁, t₂, ht₁, ht₂⟩ := hP.splitsColours.exists_parts
    (⟨0, Fin.elim0⟩, (forgetMarks 1).obj (a.labelSet 1))
    (((R.point 0).obj (pointValue V U)).obj_total) ((R.point a.length).obj (a.colour V)).obj_total
  obtain ⟨τ, hτ, e₁, e₂⟩ := E.exists_hom hP (actingPair 0 a.length)
    ((congrArg (P.IsStronglyCocartesian · t₁) actingPair_positionMap_zero).mpr ht₁)
    ((congrArg (P.IsStronglyCocartesian · t₂) actingPair_positionMap_one).mpr ht₂)
  have hs : AreJointlySurjective (firstLabel a.length) id := fun i => .inr ⟨i, rfl⟩
  obtain ⟨b, ⟨e, hb⟩, hj⟩ := exists_join_joinedColour V U a hP ht₁ ht₂ hs E e₁ e₂
  obtain ⟨W₀, t, γ, g₁, g₂, g, ht, hγ, hg₁, hg₂, hg, c₁, c₂, c₃, m₁, m₂, m₃, v⟩ :=
    (A.isWordStep a).actInTurn ht₁ ht₂
  have k₁ : c.map (g₁.app Y) ≫ A.labelValues.colour.hom.app Y = (γ.hom.app Y ≫ τ) ≫ E.fst :=
    (NatTrans.congr_app c₁ Y).trans ((congrArg (γ.hom.app Y ≫ ·) e₁.symm).trans
      (Category.assoc _ _ _).symm)
  have k₂ : c.map (g₂.app Y) ≫ (wordAction A a (W.obj Y)).colour.hom =
      (γ.hom.app Y ≫ τ) ≫ E.snd :=
    (NatTrans.congr_app c₂ Y).trans ((congrArg (γ.hom.app Y ≫ ·) e₂.symm).trans
      (Category.assoc _ _ _).symm)
  have k₃ : c.map (g.app Y) ≫ (wordAction A ((mul U).obj a) Y).colour.hom = (γ.hom.app Y ≫ τ) ≫
      (E.join hs (Equiv.refl _)).total ≫ (R.colour a.length).map b :=
    (NatTrans.congr_app c₃ Y).trans ((congrArg (γ.hom.app Y ≫ ·) hj).trans
      (Category.assoc _ _ _).symm)
  have k₄ : F.map (g₂.app Y ≫ (wordAction A a (W.obj Y)).value) ≫ n.hom =
      F.map (g.app Y ≫ (wordAction A ((mul U).obj a) Y).value) ≫ n'.hom := by
    have v' : (g₂.app Y ≫ (wordAction A a (W.obj Y)).value) ≫ (A.step a).hom.app Y =
      g.app Y ≫ (wordAction A ((mul U).obj a) Y).value :=
        (Category.assoc _ _ _).trans (NatTrans.congr_app v Y)
    rw [← h, ← F.map_comp_assoc, v']
  have key := hF.sameIso_inTurn hs (S := E) (A.labelValues.action Y) (wordAction A a (W.obj Y))
    (wordAction A ((mul U).obj a) Y) (a := g₁.app Y) (hg₁ Y) (a' := g₂.app Y) (hg₂ Y)
      (d := g.app Y) (hg Y).toIsHomLift (t := γ.hom.app Y ≫ τ)
        (hτ.toIsHomLift.comp_left_id (hγ Y)) k₁ k₂
        (b := b) k₃ (NatTrans.congr_app m₂ Y).symm
          ((NatTrans.congr_app m₁ Y).trans (NatTrans.congr_app m₃ Y).symm) (j := m.app Y) (hm Y)
          (m₁ := m.app (W.obj Y)) (hm _) (m := n) hn (m' := n') hn' k₄
  refine turn_of_eq (systemRestrict _ X B a.length) e hb ?_ key
  exact comp_μ_map (systemRelabel (firstLabel a.length)) _ (hF.labelValue_eq hm A.labelValues Y) _ _
    _ _

end MainEquivalence.LabelWord

end
