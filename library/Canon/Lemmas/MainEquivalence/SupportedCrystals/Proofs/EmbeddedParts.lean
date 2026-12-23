import Canon.Lemmas.MainEquivalence.Kernels.FibreProductSteps
import Canon.Lemmas.MainEquivalence.Kernels.PairsAlong
import Canon.Lemmas.MainEquivalence.MovingDivisors.PastedSquares
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.AdjointableCompose
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Embedded parts of prestacks in groupoids

An embedded part of a prestack in groupoids is a morphism that is fully faithful into points over
reduced algebras and along which crystals have images, such as the inclusion of a closed part.  Maps
out of a crystal that vanishes off it are those of its pullback.  Base changes of embedded parts are
embedded parts.

## Main definitions

* `MainEquivalence.IsEmbeddedPart`: embedded parts.
* `MainEquivalence.baseChangeMap`: the base change of a morphism over another one.

## Main results

* `MainEquivalence.IsEmbeddedPart.bijective_colourPullback_map`: maps of crystals.
* `MainEquivalence.IsEmbeddedPart.baseChange`: base changes.
* `MainEquivalence.fst_mem_pointsOff`: the points off a base change.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsStatement SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd
  FiberProductPoint restrictPointsι)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.Hecke (pairTransformation)
open SatakeTheory.CoarseFunctor (isIso_transformation_app)

namespace MainEquivalence

/-- A functor with an isomorphism as a universal arrow is bijective on the maps out of its end. -/
theorem bijective_map_of_isIso {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C} {M : C} {N : D}
    {η : M ⟶ G.obj N} [IsIso η] (h : G.IsUniversalArrowTo η) (Z : D) :
    Function.Bijective (G.map : (N ⟶ Z) → _) :=
  (Function.Bijective.of_comp_iff' ((asIso η).symm.homCongr (Iso.refl (G.obj Z))).bijective _).1
    ((congrArg Function.Bijective (funext fun φ => by simp [Iso.homCongr])).mp (h Z))

/-- Squares after isomorphisms. -/
theorem comp_eq_iff_of_squares {C : Type*} [Category* C] {a b a' b' c d : C} {x : a' ⟶ a}
    {y : b' ⟶ b} [IsIso x] {m' : a' ⟶ b'} {m : a ⟶ b} (h : m' ≫ y = x ≫ m) {s : a ⟶ c}
    {t : b ⟶ d} {n : c ⟶ d} : m' ≫ y ≫ t = (x ≫ s) ≫ n ↔ m ≫ t = s ≫ n := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, cancel_epi]

variable {k : Type u} [Field k] [CharZero k]

/-- Base changes of morphisms along which crystals have images have this property. -/
theorem isUniversallyLeftAdjointable_of_isPointEquivalence {W V P Y : ClassicalPrestack k}
    {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {c : P.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {y : Y.toBasedCategory ⥤ᵇ V.toBasedCategory} {p : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {θ : c.comp b ⟶ p.comp y} (hθ : IsPointEquivalence (pairLift c p θ))
    (hb : IsUniversallyLeftAdjointable (deRhamMap b)) :
    IsUniversallyLeftAdjointable (deRhamMap p) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h := SatakeTheory.Hecke.IsUniversallyLeftAdjointable.of_pointwiseEquivalence_comp
    hθ.isPointwiseEquivalence
      (LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hb y)
  exact deRhamMap_comp' (pairLift c p θ) (fiberProductSnd b y) ▸ h

variable {E P : ClassicalPrestack k} {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}

variable (Φ) in
/-- An **embedded part**: a morphism that is fully faithful into reduced points, along which
crystals have images. -/
structure IsEmbeddedPart : Prop where
  bijective_map (a b : E.obj) (hb : IsReduced (E.p.obj b)) :
    Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b))
  isUniversallyLeftAdjointable : IsUniversallyLeftAdjointable (deRhamMap Φ)

/-- Equivalences are embedded parts. -/
theorem isEmbeddedPart_of_isPointEquivalence (hΦ : IsPointEquivalence Φ) : IsEmbeddedPart Φ where
  bijective_map a b _ := hΦ.1 a b
  isUniversallyLeftAdjointable := by
    have := quasicategory_dgAlgebra k
    have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
    exact LanglandsTheory.Hecke.isUniversallyLeftAdjointable_of_isPointwiseEquivalence
      hΦ.isPointwiseEquivalence

/-- Cut-out parts are embedded parts. -/
theorem isEmbeddedPart_of_cutOut {W : ObjectProperty P.obj}
    {hW : ∀ {a b : P.obj}, (a ⟶ b) → W a → W b} {O : Set P.obj}
    (h : LanglandsTheory.Kashiwara.CutOut P {a | W a} O) :
    IsEmbeddedPart (restrictPointsι P W hW) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hff (a b) : Function.Bijective ((restrictPointsι P W hW).map : (a ⟶ b) → _) :=
    ⟨fun f g e => W.hom_ext e, fun g => ⟨W.homMk g, rfl⟩⟩
  exact ⟨fun a b _ => hff a b, h.isUniversallyLeftAdjointable_deRhamMap _ (fun a _ => a.property)
    (fun a b _ => hff a b) fun b hb _ => ⟨⟨b, hb⟩, ⟨𝟙 b⟩⟩⟩

namespace IsEmbeddedPart

/-- Embedded parts of embedded parts. -/
theorem comp {Q : ClassicalPrestack k} {Ψ : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (hΦ : IsEmbeddedPart Φ) (hΨ : IsEmbeddedPart Ψ) : IsEmbeddedPart (Φ.comp Ψ) where
  bijective_map a b hb := (hΨ.1 _ _ ((Φ.w_obj b).symm ▸ hb)).comp (hΦ.1 a b hb)
  isUniversallyLeftAdjointable := by
    have := quasicategory_dgAlgebra k
    have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
    rw [deRhamMap_comp']
    exact Prestack.IsUniversallyLeftAdjointable.comp
      (fun _ _ => hΦ.2.isLeftAdjointableAt_field _) hΨ.2

/-- **Maps out of a crystal that vanishes off an embedded part** are those of its pullback. -/
theorem bijective_colourPullback_map (hΦ : IsEmbeddedPart Φ) (hP : IsSeenAtFields P)
    {M : sheafColours P.deRham} (hM : ∀ q ∈ pointsOff Φ, IsField (P.p.obj q) →
      VanishesAt (toSkeleton M) q) (Z : sheafColours P.deRham) :
    Function.Bijective ((colourPullback (deRhamMap Φ)).map : (M ⟶ Z) → _) := by
  have : (toSheafColours P.deRham).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor P.deRham)
  let m := (toSheafColours P.deRham).objPreimage M
  let i : (toSheafColours P.deRham).obj m ≅ M := (toSheafColours P.deRham).objObjPreimageIso M
  have hm : IsZeroAtFields (pointsOff Φ) m.as.as := isZeroAtFields_iff_vanishesAt.2 fun q hq h =>
    (congrArg (VanishesAt · q) (Prestack.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩)).mpr (hM q hq h)
  have h₁ := (isUniversalArrowTo_colourPullback_iff (deRhamMap Φ) (N := m) (𝟙 _)).2
    (isUniversalArrowTo_id_of_detects hΦ.2 (isPointwiseEquivalence_diagonal hΦ.1)
      fun _ => hP.isZero_of_isZeroAtFields hm)
  let I := (InfinityCat.Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback
    (deRhamMap Φ))).symm.app m
  have h₂ : (colourPullback (deRhamMap Φ)).IsUniversalArrowTo (N := (toSheafColours _).obj m)
      I.hom := (congrArg _ ((congrArg (· ≫ I.hom) ((toSheafColours _).map_id _)).trans
    (Category.id_comp I.hom))).mp h₁
  have := IsIso.comp_isIso' I.isIso_hom ((colourPullback (deRhamMap Φ)).mapIso i).isIso_hom
  exact bijective_map_of_isIso ((Functor.IsUniversalArrowTo.postcomp_iff i.hom _).2 h₂) Z

end IsEmbeddedPart

section BaseChange

variable {Y Y' U : ClassicalPrestack k} {p : P.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
  {f : E.toBasedCategory ⥤ᵇ Y.toBasedCategory} {q : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
  (ε : Φ.comp p ⟶ f.comp q) (t : U.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- **The base change of a morphism** over another one. -/
def baseChangeMap : (fiberProduct f t).toBasedCategory ⥤ᵇ
    (fiberProduct p (t.comp q)).toBasedCategory :=
  pairLift ((fiberProductFst f t).comp Φ) (fiberProductSnd f t)
    (BasedCategory.whiskerLeft (fiberProductFst f t) ε ≫
      BasedCategory.whiskerRight (pairTransformation f t) q)

/-- **Base changes of embedded parts** are embedded parts. -/
theorem IsEmbeddedPart.baseChange (hΦ : IsEmbeddedPart Φ)
    (hq : ∀ a b, Function.Bijective (q.map : (a ⟶ b) → _)) :
    IsEmbeddedPart (baseChangeMap ε t) where
  bijective_map a b hb := by
    obtain ⟨h₁, h₂⟩ := hΦ.1 (FiberProductPoint.fst a) (FiberProductPoint.fst b) hb
    let θ (x : E.obj) : p.obj (Φ.obj x) ⟶ q.obj (f.obj x) := ε.toNatTrans.app x
    have hθ (x : E.obj) : IsIso (θ x) := isIso_transformation_app ε x
    refine ⟨fun m m' e => ?_, fun g => ?_⟩
    · have e₁ : Φ.map (FiberProductPoint.Hom.fst m) = Φ.map (FiberProductPoint.Hom.fst m') :=
        congrArg FiberProductPoint.Hom.fst e
      have e₂ := congrArg FiberProductPoint.Hom.snd e
      exact FiberProductPoint.Hom.ext (h₁ e₁) e₂
    · obtain ⟨m, hm⟩ := h₂ (FiberProductPoint.Hom.fst g)
      let n : FiberProductPoint.snd a ⟶ FiberProductPoint.snd b :=
        FiberProductPoint.Hom.snd (F := p) (G := t.comp q) g
      have hn : p.map (Φ.map m) ≫ θ _ = θ _ ≫ q.map (f.map m) := ε.toNatTrans.naturality m
      have hw : p.map (FiberProductPoint.Hom.fst g) ≫ θ _ ≫ q.map (FiberProductPoint.iso b).hom =
        (θ _ ≫ q.map (FiberProductPoint.iso a).hom) ≫ q.map (t.map n) := FiberProductPoint.Hom.w g
      rw [← hm] at hw
      have hw' := (comp_eq_iff_of_squares hn).1 hw
      exact ⟨⟨m, n, (hq _ _).1 ((q.map_comp _ _).trans (hw'.trans (q.map_comp _ _).symm))⟩,
        FiberProductPoint.Hom.ext hm rfl⟩
  isUniversallyLeftAdjointable :=
    isUniversallyLeftAdjointable_of_isPointEquivalence (IsPointEquivalence.of_paste (b := Φ)
      (β := 𝟙 ((fiberProductFst f t).comp Φ)) (g := baseChangeMap ε t)
      (isPointEquivalence_pairLift_whiskerRight p (t.comp q) (q := BasedFunctor.id _)
        fun _ _ => Function.bijective_id)
      (isPointEquivalence_pairLift_congr (isPointEquivalence_pairLift_whiskerRight f t hq) ε)
      fun y => (congrArg (· ≫ _) (p.map_id _)).trans (Category.id_comp _)) hΦ.2

variable {ε t} in
omit [CharZero k] in
/-- Points off a base change lie over points off the part. -/
theorem fst_mem_pointsOff {x : (fiberProduct p (t.comp q)).obj}
    (hq : ∀ a b, Function.Bijective (q.map : (a ⟶ b) → _))
    (hx : x ∈ pointsOff (baseChangeMap ε t)) : x.fst ∈ pointsOff Φ := fun b hb => ⟨fun m => by
  obtain ⟨u, v, j, hj, hw⟩ := exists_fiberProduct_lift x m
  have : q.toFunctor.Full := ⟨(hq _ _).2⟩
  have : q.toFunctor.Faithful := ⟨fun e => (hq _ _).1 e⟩
  let θ : p.obj (Φ.obj b) ⟶ q.obj (f.obj b) := ε.toNatTrans.app b
  have hθ : IsIso θ := isIso_transformation_app ε b
  let j' : p.obj (Φ.obj b) ≅ q.obj (t.obj u) := j
  let J : f.obj b ≅ t.obj u := q.toFunctor.preimageIso ((asIso θ).symm ≪≫ j')
  have hJ : q.map J.hom = inv θ ≫ j'.hom := q.toFunctor.map_preimage _
  have h₁ : Y.p.IsHomLift (𝟙 (E.p.obj b)) J.hom := by
    have : Y'.p.IsHomLift (𝟙 (E.p.obj b)) θ := ε.isHomLift' b
    have := IsHomLift.lift_id_inv_isIso Y'.p (E.p.obj b) θ
    have : Y'.p.IsHomLift (𝟙 (E.p.obj b)) j'.hom := Φ.w_obj b ▸ hj
    have h := IsHomLift.comp_lift_id_left' Y'.p (E.p.obj b) (inv θ) (𝟙 (E.p.obj b)) j'.hom
    exact (q.isHomLift_iff _ _).1 (hJ ▸ h)
  have h₂ : p.map m ≫ θ ≫ q.map J.hom = x.iso.hom ≫ q.map (t.map v) := by
    rw [hJ, IsIso.hom_inv_id_assoc]
    exact hw
  exact (hx ⟨b, u, J, h₁⟩ hb).false ⟨m, v, h₂⟩⟩

end BaseChange

end MainEquivalence

end
