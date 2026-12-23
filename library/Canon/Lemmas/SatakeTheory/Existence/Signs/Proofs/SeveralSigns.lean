import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow

/-!
# Crystals negated by several involutions

Several involutions act on the points of a prestack in groupoids, as the signs of the steps of a
chain with square roots do, and each has a double cover on which the others do nothing.  The
crystals that all of them negate are then the crystals on the elements of all the covers.

## Main definitions and results

* `SatakeTheory.IsSignCover`: a prestack of elements of several double covers.
* `SatakeTheory.IsSignCover.bijective_map`: maps between crystals that all involutions negate.
* `SatakeTheory.IsSignCover.isEquivalence`: these crystals.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat SSet Simplicial
open LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- A functor that is fully faithful on a part, followed by one that is bijective on the maps
between two images, is bijective on maps. -/
theorem bijective_map_of_restrict {A B D : Type*} [Category* A] [Category* B] [Category* D]
    {F : A ⥤ B} {G : B ⥤ D} {K : A ⥤ D} (e : F ⋙ G = K) {P : ObjectProperty A} {M N : A}
    (hM : P M) (hN : P N) (hF : (P.ι ⋙ F).IsEquivalence)
    (hG : Function.Bijective (G.map : (F.obj M ⟶ F.obj N) → _)) :
    Function.Bijective (K.map : (M ⟶ N) → (K.obj M ⟶ K.obj N)) := by
  subst e
  let M' : P.FullSubcategory := ⟨M, hM⟩
  let N' : P.FullSubcategory := ⟨N, hN⟩
  exact hG.comp (((Functor.FullyFaithful.ofFullyFaithful (P.ι ⋙ F)).map_bijective M' N').comp
    (P.fullyFaithfulι.homEquiv (X := M') (Y := N')).symm.bijective)

/-- A functor that is bijective on the maps of a full part and reaches all objects from there is an
equivalence on it. -/
theorem isEquivalence_ι_comp {A B : Type*} [Category* A] [Category* B] {P : ObjectProperty A}
    {F : A ⥤ B} (h : ∀ {M N : A}, P M → P N → Function.Bijective (F.map : (M ⟶ N) → _))
    (h' : ∀ K, ∃ M, P M ∧ Nonempty (F.obj M ≅ K)) : (P.ι ⋙ F).IsEquivalence where
  faithful := ⟨fun {M N} _ _ e => P.hom_ext ((h M.property N.property).1 e)⟩
  full := ⟨fun {M N} f => ((h M.property N.property).2 f).imp' P.homMk fun _ hg => hg⟩
  essSurj := ⟨fun K => (h' K).elim fun M hM => ⟨⟨M, hM.1⟩, hM.2⟩⟩

variable {k : Type u} [Field k]

section Cover

variable {Q C : ClassicalPrestack k} {I : Type} (β : I → Q.baseCenter) (F : I → Q.obj ⥤ Type u)
  (κ : C.toBasedCategory ⥤ᵇ Q.toBasedCategory) (s : ∀ i c, (F i).obj (κ.obj c))

/-- The points of `C` are those of `Q` with an element of each of several double covers, on which
the involutions of the other covers do nothing. -/
structure IsSignCover : Prop where
  mul_self (i : I) : β i * β i = 1
  isDoubleCover (i : I) : IsDoubleCover (β i) (F i)
  /-- The involutions of the other covers do nothing. -/
  map_eq {i j : I} (h : i ≠ j) (y : Q.obj) (t : (F j).obj y) : (F j).map ((β i).1.app y) t = t
  /-- Maps of points keep the elements. -/
  map_section {c d : C.obj} (ψ : c ⟶ d) (i : I) : (F i).map (κ.map ψ) (s i c) = s i d
  /-- Maps that keep the elements are maps of points. -/
  existsUnique_map {c d : C.obj} (φ : κ.obj c ⟶ κ.obj d)
    (h : ∀ i, (F i).map φ (s i c) = s i d) : ∃! ψ : c ⟶ d, κ.map ψ = φ
  /-- Every family of elements is reached. -/
  exists_map (y : Q.obj) (t : ∀ i, (F i).obj y) :
    ∃ (c : C.obj) (m : κ.obj c ⟶ y), ∀ i, (F i).map m (s i c) = t i

variable {β F κ s}

/-- An involution that does nothing on a functor of sets acts on its elements. -/
def elementsCentre (γ : Q.baseCenter) (G : Q.obj ⥤ Type u)
    (h : ∀ y (t : G.obj y), G.map (γ.1.app y) t = t) : (elementsPrestack Q G).baseCenter :=
  ⟨{ app := fun a => CategoryOfElements.homMk a a (γ.1.app a.1) (h a.1 a.2)
     naturality := fun _ _ φ => CategoryOfElements.ext _ _ _ (γ.1.naturality φ.1) },
    fun a => γ.2 a.1⟩

/-- Double covers pull back to the elements. -/
theorem IsDoubleCover.elements {γ : Q.baseCenter} {E : Q.obj ⥤ Type u} (hE : IsDoubleCover γ E)
    (G : Q.obj ⥤ Type u) (h : ∀ y (t : G.obj y), G.map (γ.1.app y) t = t) :
    IsDoubleCover (elementsCentre γ G h) (CategoryOfElements.π G ⋙ E) where
  map_ne a := hE.map_ne a.1
  exists_idempotent a s t ha := by
    obtain ⟨e, he, h'⟩ := hE.exists_idempotent a.1 s t ha
    exact ⟨e, he, fun φ => h' φ.1⟩
  exists_smooth a p ha := by
    obtain ⟨z, m, hz, hm⟩ := hE.exists_smooth a.1 p ha
    exact ⟨⟨z, G.map m a.2⟩, CategoryOfElements.homMk _ _ m rfl, hz, hm⟩

variable (hF : IsSignCover β F κ s) (i : I)

/-- The points of `C` as elements of one of the covers. -/
def toElements : C.toBasedCategory ⥤ᵇ (elementsPrestack Q (F i)).toBasedCategory where
  toFunctor :=
    { obj c := ⟨κ.obj c, s i c⟩
      map φ := CategoryOfElements.homMk _ _ (κ.map φ) (hF.map_section φ i)
      map_id c := CategoryOfElements.ext _ _ _ (κ.map_id c)
      map_comp φ ψ := CategoryOfElements.ext _ _ _ (κ.map_comp φ ψ) }
  w := κ.w

/-- **The elements of one cover have the other covers.** -/
theorem IsSignCover.elements :
    IsSignCover (fun j : {j // j ≠ i} => elementsCentre (β j) (F i) (hF.map_eq j.2))
      (fun j => CategoryOfElements.π (F i) ⋙ F j) (toElements hF i) (fun j c => s j c) where
  mul_self j := Subtype.ext (NatTrans.ext (funext fun a => CategoryOfElements.ext _ _ _
    (congrArg (fun γ : Q.baseCenter => γ.1.app a.1) (hF.mul_self j))))
  isDoubleCover j := (hF.isDoubleCover j).elements (F i) (hF.map_eq j.2)
  map_eq h y t := hF.map_eq (fun e => h (Subtype.ext e)) y.1 t
  map_section ψ j := hF.map_section ψ j
  existsUnique_map {c d} φ h := by
    obtain ⟨ψ, hψ, hu⟩ := hF.existsUnique_map φ.1 fun j => by
      by_cases hj : j = i
      · subst hj
        exact φ.2
      · exact h ⟨j, hj⟩
    exact ⟨ψ, CategoryOfElements.ext _ _ _ hψ, fun ψ' h' => hu ψ' (congrArg Subtype.val h')⟩
  exists_map y t := by
    classical
    obtain ⟨c, m, hm⟩ := hF.exists_map y.1 fun j =>
      if h : j = i then cast (by rw [h]) y.2 else t ⟨j, h⟩
    refine ⟨c, CategoryOfElements.homMk _ _ m ((hm i).trans (by simp)), fun j => (hm j).trans ?_⟩
    exact dif_neg j.2

end Cover

variable [CharZero k] {Q C : ClassicalPrestack k} {I : Type} [Finite I] {β : I → Q.baseCenter}
  {F : I → Q.obj ⥤ Type u} {κ : C.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  {s : ∀ i c, (F i).obj (κ.obj c)}

attribute [local instance] preadditiveCrystals

omit [Finite I] in
/-- Without involutions the points of `C` have the crystals of `Q`. -/
theorem IsSignCover.isEquivalence_of_isEmpty [IsEmpty I] (hF : IsSignCover β F κ s) :
    (hoPullback κ).IsEquivalence :=
  isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_of_clopen κ
    (fun _ _ _ _ => ⟨fun _ ψ h => (hF.existsUnique_map (κ.map ψ) isEmptyElim).unique h rfl,
      fun φ => (hF.existsUnique_map φ isEmptyElim).exists⟩) fun _ _ =>
    ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ b _ _ _ =>
      have ⟨c, m, _⟩ := hF.exists_map b isEmptyElim
      ⟨c, ⟨m⟩⟩⟩)

/-- **Maps between crystals that all the involutions negate** are maps between their pullbacks. -/
theorem IsSignCover.bijective_map (hF : IsSignCover β F κ s) {M N : HoCrystals Q}
    (hM : ∀ i, negatedCrystals (Q.hoCentre (β i)) M)
    (hN : ∀ i, negatedCrystals (Q.hoCentre (β i)) N) :
    Function.Bijective
      ((hoPullback κ).map : (M ⟶ N) → ((hoPullback κ).obj M ⟶ (hoPullback κ).obj N)) := by
  induction hn : Nat.card I using Nat.strong_induction_on generalizing Q I with
  | h n ih =>
    subst hn
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
    · have := hF.isEquivalence_of_isEmpty
      exact (Functor.FullyFaithful.ofFullyFaithful (hoPullback κ)).map_bijective M N
    · let π := elementsProj Q (F i)
      have := (Prestack.isStableCategory_qcoh Q.deRham).quasicategory
      have := (Prestack.isStableCategory_qcoh (elementsPrestack Q (F i)).deRham).quasicategory
      have h₁ := (hF.isDoubleCover i).isEquivalence_negatedCrystals (hF.mul_self i)
      have h₂ := ih _ (Finite.card_subtype_lt (x := i) (not_not.2 rfl)) (hF.elements i)
        (M := (hoPullback π).obj M) (N := (hoPullback π).obj N)
        (fun j => negatedCrystals_hoPullback π (fun _ => rfl) (hM j))
        (fun j => negatedCrystals_hoPullback π (fun _ => rfl) (hN j)) rfl
      exact bijective_map_of_restrict (hoPullback_comp (toElements hF i) π) (hM i) (hN i) h₁ h₂

/-- Every crystal on the elements of all the covers comes from one that all the involutions
negate. -/
theorem IsSignCover.exists_iso (hF : IsSignCover β F κ s) (N : HoCrystals C) :
    ∃ M : HoCrystals Q, (∀ i, negatedCrystals (Q.hoCentre (β i)) M) ∧
      Nonempty ((hoPullback κ).obj M ≅ N) := by
  induction hn : Nat.card I using Nat.strong_induction_on generalizing Q I with
  | h n ih =>
    subst hn
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
    · have := hF.isEquivalence_of_isEmpty
      exact ⟨_, isEmptyElim, ⟨(hoPullback κ).objObjPreimageIso N⟩⟩
    · let π := elementsProj Q (F i)
      have := (Prestack.isStableCategory_qcoh Q.deRham).quasicategory
      have := (Prestack.isStableCategory_qcoh (elementsPrestack Q (F i)).deRham).quasicategory
      have h := (hF.isDoubleCover i).isEquivalence_negatedCrystals (hF.mul_self i)
      obtain ⟨L, hL, ⟨e⟩⟩ := ih _ (Finite.card_subtype_lt (x := i) (not_not.2 rfl)) (hF.elements i)
        rfl
      obtain ⟨M, hM, ⟨e'⟩⟩ := exists_obj_iso_of_isEquivalence_ι_comp h L
      refine ⟨M, fun j => ?_, ⟨eqToIso (congrArg (fun G => G.obj M)
        (hoPullback_comp (toElements hF i) π).symm) ≪≫
          (hoPullback (toElements hF i)).mapIso e' ≪≫ e⟩⟩
      by_cases hj : j = i
      · exact hj ▸ hM
      · exact negatedCrystals_of_hoPullback π (fun _ => rfl)
          (bijective_map_of_isEquivalence_ι_comp h hM hM).1
          ((negatedCrystals _).prop_of_iso e'.symm (hL ⟨j, hj⟩))

/-- **Crystals that all the involutions negate** are the crystals on the elements of all the
covers. -/
theorem IsSignCover.isEquivalence (hF : IsSignCover β F κ s) :
    (ObjectProperty.ι (fun M : HoCrystals Q => ∀ i, negatedCrystals (Q.hoCentre (β i)) M) ⋙
      hoPullback κ).IsEquivalence :=
  isEquivalence_ι_comp (fun hM hN => hF.bijective_map hM hN) hF.exists_iso

end SatakeTheory

end
