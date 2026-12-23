import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SeveralSigns

/-!
# Maps of crystals are seen on double covers

Let an involution act on the points of a prestack in groupoids, with a double cover.  Crystals split
into a part that the involution fixes and one that it negates, and both are seen on the double
cover.  So pullback of crystals to the elements of several double covers is faithful.

## Main results

* `SatakeTheory.faithful_of_involution`: functors that are faithful on both parts.
* `SatakeTheory.IsDoubleCover.faithful_hoPullback`: one double cover.
* `SatakeTheory.IsSignCover.faithful_hoPullback`: several ones.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat SSet Simplicial
open LanglandsTheory LanglandsStatement Idempotents

noncomputable section

namespace SatakeTheory

section Involution

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [IsIdempotentComplete C] {t : ∀ X : C, X ⟶ X}
  (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f) (htt : ∀ X, t X ≫ t X = 𝟙 X)
  (h2 : ∀ X : C, IsIso (𝟙 X + 𝟙 X)) {F : C ⥤ D} [F.Additive]

include hnat htt h2

/-- A map that a functor takes to zero is fixed by the involution when the functor is faithful on
negated objects. -/
theorem sub_comp_eq_zero_of_map_eq_zero
    (h : ∀ {M N : C}, t M = -𝟙 M → t N = -𝟙 N → Function.Injective (F.map : (M ⟶ N) → _))
    {M N : C} {f : M ⟶ N} (hf : F.map f = 0) : f - f ≫ t N = 0 := by
  obtain ⟨G, i, r, -, hG, hM⟩ := exists_negatedPart hnat htt h2 M
  obtain ⟨G', i', r', -, hG', hN⟩ := exists_negatedPart hnat htt h2 N
  have h₀ : i ≫ f ≫ r' = 0 := h hG hG' (by rw [F.map_comp, F.map_comp, hf]; simp)
  have h₁ := hM (𝟙 M - t M) (by simp [Preadditive.sub_comp, htt])
  have h₂ := hN (f - f ≫ t N) (by simp [Preadditive.sub_comp, htt])
  calc f - f ≫ t N = ((𝟙 M - t M) ≫ r ≫ i) ≫ f ≫ r' ≫ i' := by
        rw [h₁, ← Category.assoc, Preadditive.sub_comp, ← hnat, Category.id_comp, h₂]
    _ = (𝟙 M - t M) ≫ r ≫ (i ≫ f ≫ r') ≫ i' := by simp only [Category.assoc]
    _ = 0 := by simp [h₀]

/-- **Functors that are faithful on both parts of an involution** are faithful. -/
theorem faithful_of_involution
    (h : ∀ {M N : C}, t M = 𝟙 M → t N = 𝟙 N → Function.Injective (F.map : (M ⟶ N) → _))
    (h' : ∀ {M N : C}, t M = -𝟙 M → t N = -𝟙 N → Function.Injective (F.map : (M ⟶ N) → _)) :
    F.Faithful where
  map_injective {M N} f g hfg := by
    have h₀ : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
    have h₁ := sub_comp_eq_zero_of_map_eq_zero hnat htt h2 h' h₀
    have h₂ := sub_comp_eq_zero_of_map_eq_zero (t := fun X => -t X)
      (fun f => by rw [Preadditive.comp_neg, Preadditive.neg_comp, hnat])
      (fun X => by simp [htt]) h2 (fun hM hN => h (neg_injective hM) (neg_injective hN)) h₀
    rw [Preadditive.comp_neg, sub_neg_eq_add] at h₂
    have := h2 N
    refine sub_eq_zero.1 ((cancel_mono (𝟙 N + 𝟙 N)).1 ?_)
    rw [Limits.zero_comp, Preadditive.comp_add, Category.comp_id]
    exact (sub_add_add_cancel _ _ _).symm.trans (by rw [h₁, h₂, add_zero])

end Involution

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] preadditiveCrystals

/-- Crystals have negated parts. -/
theorem isIdempotentComplete_crystals (P : ClassicalPrestack k) :
    IsIdempotentComplete (HoCrystals P) :=
  isIdempotentComplete_of_stable.{u, u + 1} (Prestack.isStableCategory_qcoh P.deRham)
    (Prestack.isCocomplete_qcoh P.deRham)

/-- Pullback of crystals along the section of a trivial gerbe of square roots is faithful. -/
theorem faithful_hoPullback_sqrtSection {X : ClassicalPrestack k} {L : StackLine X}
    (e : StackLine.Iso (StackLine.trivial X) L) : (hoPullback (sqrtSection e)).Faithful := by
  have := Prestack.quasicategory_qcoh X.deRham
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  have := isIdempotentComplete_crystals (squareRootGerbe L)
  let c := (squareRootGerbe L).hoCentre (gerbeCentre L)
  have hc : c * c = 1 := by rw [← map_mul, gerbeCentre_mul_self, map_one]
  have h := isEquivalence_plus_sqrtSection e
  have h' := isEquivalence_ι_comp_hoFunctor_map (R := negatedCrystals c)
    (isEquivalence_halfTwisted_sqrtSection e)
    fun F => hoCentre_app_eq_neg_iff _ _ (gerbeCentre_mul_self L) F
  exact faithful_of_involution (C := HoCrystals (squareRootGerbe L)) (D := HoCrystals X)
    (t := fun X => c.app X) (fun f => c.naturality f)
    (fun X => (CatCenter.mul_app _ _ X).symm.trans (congrArg (fun z : CatCenter _ => z.app X) hc))
    (Prestack.isIso_id_add_id _)
    (fun hM hN => (bijective_map_of_isEquivalence_ι_comp h hM hN).1)
    fun hM hN => (bijective_map_of_isEquivalence_ι_comp h' hM hN).1

/-- A functor is faithful when its composite with an equivalence before it is. -/
theorem faithful_of_isEquivalence_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} [F.IsEquivalence] {G : B ⥤ C} {K : A ⥤ C} (e : F ⋙ G = K) [K.Faithful] :
    G.Faithful := by
  subst e
  exact Functor.Faithful.of_iso (F := F.inv ⋙ F ⋙ G)
    (Functor.isoWhiskerRight F.asEquivalence.counitIso G)

/-- Pullback depends on the functor of points alone. -/
theorem hoPullback_eq_of_toFunctor_eq {A B : ClassicalPrestack k}
    {F G : A.toBasedCategory ⥤ᵇ B.toBasedCategory} (h : F.toFunctor = G.toFunctor) :
    hoPullback F = hoPullback G :=
  congrArg (fun f => (hoFunctor.map (Prestack.underlyingPullback f)).toFunctor)
    (deRhamMap_eq_of_toFunctor_eq h)

/-- Forgetting the signs of maps of points is faithful on crystals. -/
theorem faithful_hoPullback_withoutSigns (C : ClassicalPrestack k) :
    (hoPullback (withoutSigns C)).Faithful := by
  let e := StackLine.Iso.refl (StackLine.trivial C)
  have : (hoPullback (signedToGerbe e)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_pullback_signedToGerbe e)
  have := faithful_hoPullback_sqrtSection e
  exact faithful_of_isEquivalence_comp (F := hoPullback (signedToGerbe e))
    (K := hoPullback (sqrtSection e)) ((hoPullback_comp _ _).trans
      (hoPullback_eq_of_toFunctor_eq (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ ψ =>
        heq_of_eq (Category.comp_id ((sqrtSection e).map ψ)))))

variable {Q C : ClassicalPrestack k}

/-- **Maps of crystals are seen on a double cover.** -/
theorem IsDoubleCover.faithful_hoPullback {β : Q.baseCenter} (hβ : β * β = 1) {F : Q.obj ⥤ Type u}
    (hF : IsDoubleCover β F) : (hoPullback (elementsProj Q F)).Faithful := by
  have : (hoPullback (signedElements hβ F)).IsEquivalence :=
    isEquivalence_hoFunctor_map (hF.isEquivalence_dmodPullback_signedElements hβ)
  have := faithful_hoPullback_withoutSigns (elementsPrestack Q F)
  have h : hoPullback (signedElements hβ F) ⋙ hoPullback (withoutSigns (elementsPrestack Q F)) =
      hoPullback (elementsProj Q F) := (hoPullback_comp _ _).trans
    (hoPullback_eq_of_toFunctor_eq (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ ψ =>
      heq_of_eq (signed_one hβ ψ.1)))
  exact h ▸ inferInstance

/-- **Maps of crystals are seen on the elements of several double covers.** -/
theorem IsSignCover.faithful_hoPullback {I : Type} [Finite I] {β : I → Q.baseCenter}
    {F : I → Q.obj ⥤ Type u} {κ : C.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {s : ∀ i c, (F i).obj (κ.obj c)} (hF : IsSignCover β F κ s) : (hoPullback κ).Faithful := by
  induction hn : Nat.card I using Nat.strong_induction_on generalizing Q I with
  | h n ih =>
    subst hn
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
    · exact hF.isEquivalence_of_isEmpty.faithful
    · have := (hF.isDoubleCover i).faithful_hoPullback (hF.mul_self i)
      have := ih _ (Finite.card_subtype_lt (x := i) (not_not.2 rfl)) (hF.elements i) rfl
      exact (hoPullback_comp (toElements hF i) (elementsProj Q (F i))) ▸ inferInstance

end SatakeTheory

end
