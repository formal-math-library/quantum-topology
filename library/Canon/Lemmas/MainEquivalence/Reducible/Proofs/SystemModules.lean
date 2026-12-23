import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemReadings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsOnSystems

/-!
# Words of labels read on local systems

Let words of labels act on modules, whose values under a functor are read as sheaves on the local
systems with points of the curve.  Then the values of the words are compared with the tensor
products of the values of their dual labels with the sheaves of the modules at one point, and the
comparison is a formula in the colours of the words.

## Main results

* `MainEquivalence.LabelWord.exists_valueReading`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open Opposite (op)

namespace MainEquivalence.LabelWord

section

variable {𝒩 𝒮 𝒟 𝒟' ℰ : Type*} [Category* 𝒩] [Category* 𝒮] [Category* 𝒟] [Category* 𝒟']
  [Category* ℰ] [MonoidalCategory ℰ] {R : 𝒩 ⥤ 𝒟} {L : 𝒟 ⥤ 𝒟'} {A : 𝒟' ⥤ ℰ} {s : 𝒩 ⥤ 𝒮}
  {f : 𝒮 ⥤ ℰ} {C : ℰ} (ζ : R ⋙ L ⋙ A ≅ s ⋙ f ⋙ MonoidalCategory.tensorLeft C) {N : 𝒩} {K : 𝒟'}

private theorem isIso_readValue (n : L.obj (R.obj N) ≅ K) {S : 𝒮} (g : S ≅ s.obj N)
    {t : A.obj K ⟶ C ⊗ f.obj S} (h : t = A.map n.inv ≫ ζ.hom.app N ≫ C ◁ f.map g.inv) :
    IsIso t := by
  rw [h]
  infer_instance

private theorem exists_comp_readValue {N' : 𝒩} {n n' : L.obj (R.obj N) ≅ K} (hn : n = n') {S Q : 𝒮}
    (g : S ≅ s.obj N) {q : S ⟶ Q} {t : A.obj K ⟶ C ⊗ f.obj S}
    (ht : t = A.map n.inv ≫ ζ.hom.app N ≫ C ◁ f.map g.inv) {μ : N ⟶ N'} {j : s.obj N' ≅ Q}
    (h : s.map μ ≫ j.hom = g.inv ≫ q) : ∃ i : A.obj (L.obj (R.obj N')) ≅ C ⊗ f.obj Q,
      t ≫ C ◁ f.map q = A.map (n'.inv ≫ L.map (R.map μ)) ≫ i.hom := by
  subst hn ht
  refine ⟨ζ.app N' ≪≫ whiskerLeftIso C (f.mapIso j), ?_⟩
  have h₁ : A.map (L.map (R.map μ)) ≫ ζ.hom.app N' = ζ.hom.app N ≫ C ◁ f.map (s.map μ) :=
    ζ.hom.naturality μ
  have h₂ : C ◁ f.map (s.map μ) ≫ C ◁ f.map j.hom = C ◁ f.map g.inv ≫ C ◁ f.map q := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← f.map_comp, ← f.map_comp, h]
  simp [reassoc_of% h₁, h₂]

end

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {x : point k ⟶ schemeDeRham X} {𝒱 𝒳 𝒴 𝒵 𝒞 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [Category* 𝒳] [Category* 𝒴] [Category* 𝒵] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} (hP : HasTuples P) {𝒪 : ℕ → Type*} [∀ n, Category* (𝒪 n)]
  {O : ∀ n, 𝒪 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading (isCoCartesianFamily_moduleFamilyProj k) X B P O}
  {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {P₁ : 𝒵 ⥤ HeckeActionOperad.{u + 1}} {c₁ : 𝒵 ⥤ 𝒳}
  {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}
  {T : SystemReading R P₁ c₁ Z} {F : 𝒴 ⥤ 𝒵} (hF : ColouredFunctor P P' c P₁ c₁ F)
  {V : 𝒱ᵒᵖ ⥤ sheafColours B} [V.Monoidal] {U : 𝒱} {M : 𝒞 ⥤ 𝒴} {W : 𝒞 ⥤ 𝒞}
  (A : ActingWords P' c (R.sheafColours rfl) x V U M W)
  {S : 𝒞 ⥤ ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    (localSystemsWithTuples X B (Labels.{u} 0))}
  {m : M ⋙ F ≅ S ⋙ T.module 1}
  (hm : ∀ Y, P₁.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 1)) (m.hom.app Y))
  {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)} (hz : ∀ j, z ≫ Tori.entryPoint X j = x)
  {s : localSystems X B ⟶ localSystemsWithTuples X B (Labels.{u} 0)}
  (hs : s ≫ forgetTuple X B _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z)
  {S' : 𝒞 ⥤ sheafColours (localSystems X B)} (γ : S' ≅ S ⋙ colourPullback s)
  {e : (colourPullback (evaluationAt x B)).obj (V.obj (op U)) =
    (colourPullback s).obj ((systemRestrict _ X B 0).obj (pointValue V U))}
  (w' : W ⋙ S' ≅ S' ⋙ MonoidalCategory.tensorLeft
    ((colourPullback (evaluationAt x B)).obj (V.obj (op U))))
  (hw' : hF.IsLabelValue hm A.labelValues γ e w')

include hF hP hz hs hs' hw' in
/-- **The values of words on local systems** are compared with those of their dual labels. -/
theorem exists_valueReading :
    ∃ (D : T.bundleRead.WordModules x U W)
      (ε : D.ReadsValues F (N := fun a => atWord 𝒞 a ⋙ A.value)
        (fun f => Functor.whiskerRight (BundleRead.atWordMap 𝒞 f) A.value) fun a => (A.step a).inv)
      (κ : (dualOthers V U : (D.values (splitSystems X B)).Others _ _).Reading S' w'.inv),
      (∀ a Y, IsIso ((κ.app a).app Y)) ∧
      ∀ (a : LabelWord x 𝒱) {Y : 𝒞} {N : sheafColours (localSystemsWithTuples X B (Labels.{u} 0))}
        {Q : sheafColours (localSystems X B)} (μ : S.obj Y ⟶ N) (q : S'.obj Y ⟶ Q)
        (j : (colourPullback s).obj N ≅ Q),
        (colourPullback s).map μ ≫ j.hom = γ.inv.app Y ≫ q →
        ∃ i : (colourPullback ((splitSystems X B).atPoint x a.length)).obj
            ((tensorLeft ((systemRestrict _ X B a.length).obj (a.colour V))).obj
              ((systemRelabel (firstLabel a.length)).obj N)) ≅
              ((systemValues x V U).value a).obj Q,
          (κ.app a).app Y ≫ ((systemValues x V U).value a).map q =
            (colourPullback ((splitSystems X B).atPoint x a.length)).map
              ((hF.sameIso (wordAction A a Y) (j := m.app Y) (hm Y)
                (m := (ε.iso a).app Y) (ε.isHomLift_iso a Y)).inv ≫
                  (tensorLeft ((systemRestrict _ X B a.length).obj (a.colour V))).map
                    ((systemRelabel (firstLabel a.length)).map μ)) ≫ i.hom := by
  obtain ⟨D, e, he, hD, hD₁⟩ := T.bundleRead.exists_wordModules (V := U) (W' := W)
    (N := A.value ⋙ F) (fun f => hF.keepsLifts.isHomLift (A.colourValues.isHomLift_value f))
    (fun a => Functor.isoWhiskerRight (A.step a) F)
    fun a T => hF.keepsLifts.isHomLift ((A.isWordStep a).isHomLift T)
  have hD' (a : LabelWord x 𝒱) (Y : 𝒞) : (T.bundleRead.module (a.length + 1)).map
      ((D.step a).app Y) ≫ (e a).hom.app (W.obj Y) =
        (e ((mul U).obj a)).hom.app Y ≫ F.map ((A.step a).inv.app Y) := by
    refine (congrArg (· ≫ (e a).hom.app (W.obj Y)) (hD₁ a Y)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) ((e a).inv_hom_id_app (W.obj Y))).trans (Category.comp_id _)
  obtain ⟨ν, hν, hν₁, hν₂⟩ := exists_systemWords hF A hm he hD hD' hP
  obtain ⟨κ, hκ⟩ := exists_reading hz hs hs' γ ν (w := w') hν₁ hν₂ hw'
  let ζ (a : LabelWord x 𝒱) := systemProduct hz hs hs' V a
  refine ⟨D, BundleRead.WordModules.readsValues A.step he hD hD', κ, fun a Y => ?_,
    fun a Y N Q μ q j h => ?_⟩
  · exact isIso_readValue (ζ a) ((ν a).app Y) (γ.app Y) (NatTrans.congr_app (hκ a) Y)
  · exact exists_comp_readValue (ζ a) (hν a Y) (γ.app Y) (NatTrans.congr_app (hκ a) Y) h

end MainEquivalence.LabelWord

end
