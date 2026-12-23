import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenLocalisation
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Maps between constant sheaves on strata

Let a finite set of letters have localisations of a triangulated category, and let `L Z b` be
objects for the sets `Z` of letters and the integers `b`, such as the twisted constant sheaves on
the intersections of smooth divisors. If the sections of `L Z b` with support in a further divisor
are given by purity, then there are no maps between these objects in small degrees.

## Main results

* `StatementNotions.WebsterWilliamson.eq_zero_of_card_le_shift`: the maps between the objects `L Z b`.
* `WebsterWilliamson.eq_zero_of_purity`: the case of the derived category of an abelian category
  with an open part for every letter.
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- There are no maps from an object that the second functor of a localisation kills to a value of
this functor. -/
theorem IsLocalisation.eq_zero_of_isZero {A C : D ⥤ D} {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C}
    (h : IsLocalisation τ η) {X Y : D} (hX : IsZero (C.obj X)) (f : X ⟶ C.obj Y) : f = 0 := by
  have : IsIso (η.app (C.obj Y)) := h.isIso_right Y
  rw [← cancel_mono (η.app (C.obj Y)), zero_comp]
  exact (η.naturality f).trans ((congrArg (_ ≫ ·) (hX.eq_of_src (C.map f) 0)).trans comp_zero)

variable {ι : Type*} [DecidableEq ι] {A C : ι → D ⥤ D} [∀ a, (C a).CommShift ℤ]
  {τ : ∀ a, A a ⟶ 𝟭 D} {η : ∀ a, 𝟭 D ⟶ C a} (L : Finset ι → ℤ → D)

/-- There are no maps between the objects `L Z b` in degrees up to the difference of the cardinals,
apart from the maps from an object to itself. -/
theorem eq_zero_of_card_le (h : ∀ a, IsLocalisation (τ a) (η a))
    (hC : ∀ a Z b, a ∈ Z → IsZero ((C a).obj (L Z b)))
    (hA : ∀ a Z b, a ∉ Z → Nonempty ((A a).obj (L Z b) ≅ (L (insert a Z) (b - 1))⟦(-2 : ℤ)⟧))
    (h₀ : ∀ Z Z' b b' (d : ℤ), 0 < d → ∀ f : (L Z b)⟦d⟧ ⟶ L Z' b', f = 0)
    (h₁ : ∀ Z b b', b ≠ b' → ∀ f : L Z b ⟶ L Z b', f = 0) {Z Z' : Finset ι} {b b' d : ℤ}
    (hd : (Z'.card : ℤ) - Z.card ≤ d) (hb : Z = Z' → d = 0 → b ≠ b') (f : (L Z b)⟦d⟧ ⟶ L Z' b') :
    f = 0 := by
  induction hn : (Z \ Z').card generalizing Z' b' d with
  | zero =>
    have hZ : Z ⊆ Z' := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
    have := Finset.card_le_card hZ
    obtain hd' | rfl := (show 0 ≤ d by lia).lt_or_eq'
    · exact h₀ _ _ _ _ _ hd' f
    · obtain rfl := Finset.eq_of_subset_of_card_le hZ (by lia)
      rw [← cancel_epi ((shiftFunctorZero D ℤ).inv.app (L Z b)), comp_zero]
      exact h₁ _ _ _ (hb rfl rfl) _
  | succ n ih =>
    obtain ⟨a, ha⟩ : (Z \ Z').Nonempty := Finset.card_pos.1 (by lia)
    obtain ⟨haZ, haZ'⟩ := Finset.mem_sdiff.1 ha
    obtain ⟨δ, hδ⟩ := (h a).1 (L Z' b')
    have hX : IsZero ((C a).obj ((L Z b)⟦d⟧)) :=
      ((shiftFunctor D d).map_isZero (hC a Z b haZ)).of_iso (((C a).commShiftIso d).app _)
    obtain ⟨g, hg⟩ : ∃ g : (L Z b)⟦d⟧ ⟶ (A a).obj (L Z' b'), f = g ≫ (τ a).app (L Z' b') :=
      Triangle.coyoneda_exact₂ _ hδ f ((h a).eq_zero_of_isZero hX _)
    obtain ⟨e⟩ := hA a Z' b' haZ'
    suffices g ≫ e.hom = 0 by
      rw [hg, (cancel_mono e.hom).1 (this.trans zero_comp.symm), zero_comp]
    apply (shiftFunctor D (2 : ℤ)).map_injective
    rw [Functor.map_zero, ← cancel_epi ((shiftFunctorAdd' D d 2 (d + 2) rfl).hom.app (L Z b)),
      comp_zero, ← cancel_mono ((shiftFunctorCompIsoId D (-2 : ℤ) 2 (by lia)).hom.app _), zero_comp]
    have hcard : (insert a Z').card = Z'.card + 1 := Finset.card_insert_of_notMem haZ'
    refine ih (by lia) (fun hZ h2 ↦ ?_) _ ?_
    · have := congrArg Finset.card hZ
      lia
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem ha, hn, Nat.add_sub_cancel]

/-- There are no maps between shifts of the objects `L Z b` in the same range of degrees. -/
theorem eq_zero_of_card_le_shift (h : ∀ a, IsLocalisation (τ a) (η a))
    (hC : ∀ a Z b, a ∈ Z → IsZero ((C a).obj (L Z b)))
    (hA : ∀ a Z b, a ∉ Z → Nonempty ((A a).obj (L Z b) ≅ (L (insert a Z) (b - 1))⟦(-2 : ℤ)⟧))
    (h₀ : ∀ Z Z' b b' (d : ℤ), 0 < d → ∀ f : (L Z b)⟦d⟧ ⟶ L Z' b', f = 0)
    (h₁ : ∀ Z b b', b ≠ b' → ∀ f : L Z b ⟶ L Z b', f = 0) {Z Z' : Finset ι} {b b' m m' n : ℤ}
    (hm : (Z'.card : ℤ) - Z.card ≤ m - m' - n) (hb : Z = Z' → m = m' + n → b ≠ b')
    (f : (L Z b)⟦m⟧ ⟶ ((L Z' b')⟦m'⟧)⟦n⟧) : f = 0 := by
  obtain ⟨g, hg⟩ := (shiftFunctor D (m' + n)).map_surjective
    ((shiftFunctorAdd' D (m - m' - n) (m' + n) m (by lia)).inv.app (L Z b) ≫ f ≫
      (shiftFunctorAdd' D m' n (m' + n) rfl).inv.app (L Z' b'))
  rw [eq_zero_of_card_le L h hC hA h₀ h₁ hm (fun hZ hd ↦ hb hZ (by lia)) g, Functor.map_zero] at hg
  rw [← cancel_epi ((shiftFunctorAdd' D (m - m' - n) (m' + n) m (by lia)).inv.app (L Z b)),
    comp_zero, ← cancel_mono ((shiftFunctorAdd' D m' n (m' + n) rfl).inv.app (L Z' b')), zero_comp,
    Category.assoc, ← hg]

end StatementNotions.WebsterWilliamson

open DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A]

/-- The derived functor of a composite with an exact functor that preserves injectives vanishes at
the complexes that the exact functor takes to zero. -/
theorem isZero_rightDerived_comp_of_isZero {L : A ⥤ B} {R : B ⥤ C} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (hL : ∀ X, Injective X → Injective (L.obj X)) {E : DerivedCategory.Plus A}
    (hE : IsZero (L.mapDerivedPlus.obj E)) :
    IsZero ((L ⋙ R).rightDerivedFunctorPlus.obj E) := by
  let M := (Plus.modelFunctor A).objPreimage E
  let K := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj M
  let i : Plus.Qh.obj K ≅ E := (Plus.modelFunctor A).objObjPreimageIso E
  have hK (n : ℤ) : Injective (K.obj.as.X n) := (M.obj.as.X n).property
  have := (L ⋙ R).isIso_rightDerivedUnit_of_injective hK
  let K' := L.mapHomotopyCategoryPlus.obj K
  have hK' : IsZero K' := by
    have h₁ : IsZero (Plus.Qh.obj K') :=
      hE.of_iso ((L.mapDerivedPlusFactors.app K).symm ≪≫ L.mapDerivedPlus.mapIso i)
    have h₂ : CochainComplex.IsKInjective K'.obj.as := by
      obtain ⟨n, hn⟩ := (HomotopyCategory.plus_quotient_obj_iff K'.obj.as).1 K'.property
      have (n : ℤ) : Injective (K'.obj.as.X n) := hL _ (hK n)
      exact CochainComplex.isKInjective_of_injective _ n
    rw [IsZero.iff_id_eq_zero]
    exact (Plus.Qh_map_bijective_of_isKInjective K' K' h₂).1 (h₁.eq_of_src _ _)
  have h : IsZero (Plus.Qh.obj ((L ⋙ R).mapHomotopyCategoryPlus.obj K)) :=
    (R.mapHomotopyCategoryPlus ⋙ Plus.Qh).map_isZero hK'
  exact h.of_iso ((asIso ((L ⋙ R).rightDerivedFunctorPlusUnit.app K) ≪≫
    (L ⋙ R).rightDerivedFunctorPlus.mapIso i).symm)

end

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [EnoughInjectives A]

section

variable {B : Type*} [Category* B] [Abelian B] {E R : B ⥤ A} {L : A ⥤ B} (adj : E ⊣ L)
  (adj' : L ⊣ R) [∀ Y, Mono (adj.counit.app Y)] [IsIso adj'.counit] [E.Additive] [L.Additive] [R.Additive]

include adj adj' in
/-- An object without restriction to an open part has no derived direct image from it. -/
theorem isZero_derivedDirectImage {X : A} (hX : IsZero (L.obj X)) :
    IsZero ((L ⋙ R).rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj X)) := by
  let := HasDerivedCategory.standard B
  have := preservesFiniteLimits_extension adj adj'
  have := adj.rightAdjoint_preservesLimits
  have := adj'.leftAdjoint_preservesColimits
  exact isZero_rightDerived_comp_of_isZero (fun X _ ↦ Injective.injective_of_adjoint adj X)
    (((Plus.singleFunctor _ 0).map_isZero hX).of_iso ((singlePlusIso L).app X))

end

variable {ι : Type*} [DecidableEq ι] {B : ι → Type*} [∀ a, Category* (B a)] [∀ a, Abelian (B a)]
  {E R : ∀ a, B a ⥤ A} {L : ∀ a, A ⥤ B a} (adj : ∀ a, E a ⊣ L a) (adj' : ∀ a, L a ⊣ R a)
  [∀ a Y, Mono ((adj a).counit.app Y)] [∀ a, IsIso (adj' a).counit] [∀ a, (E a).Additive]
  [∀ a, (L a).Additive] [∀ a, (R a).Additive]

include adj in
/-- The objects `X Z b` belong to the sets `Z` of letters and the integers `b`. They have no
restriction to the open parts of the letters in `Z`, there are no maps between them for different
`b`, and purity gives their sections with support off an open part. Then there are no maps between
them in small degrees. -/
theorem eq_zero_of_purity (X : Finset ι → ℤ → A) (hL : ∀ a Z b, a ∈ Z → IsZero ((L a).obj (X Z b)))
    (hX : ∀ Z b b', b ≠ b' → ∀ f : X Z b ⟶ X Z b', f = 0)
    (h : ∀ a Z b, a ∉ Z → Nonempty ((kernel (adj' a).unit).rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor A 0).obj (X Z b)) ≅
        ((Plus.singleFunctor A 0).obj (X (insert a Z) (b - 1)))⟦(-2 : ℤ)⟧))
    {Z Z' : Finset ι} {b b' m m' n : ℤ} (hm : (Z'.card : ℤ) - Z.card ≤ m - m' - n)
    (hb : Z = Z' → m = m' + n → b ≠ b')
    (f : ((Plus.singleFunctor A 0).obj (X Z b))⟦m⟧ ⟶
      (((Plus.singleFunctor A 0).obj (X Z' b'))⟦m'⟧)⟦n⟧) : f = 0 := by
  let C (a : ι) := (L a ⋙ R a).rightDerivedFunctorPlus
  let _ (a : ι) : (C a).CommShift ℤ := (L a ⋙ R a).rightDerivedPlusCommShift
  refine eq_zero_of_card_le_shift (C := C) (fun Z b ↦ (Plus.singleFunctor A 0).obj (X Z b))
    (fun a ↦ isLocalisation_directImage (adj a) (adj' a))
    (fun a Z b ha ↦ isZero_derivedDirectImage (adj a) (adj' a) (hL a Z b ha)) h
    (fun Z Z' b b' d hd f ↦ ?_) (fun Z b b' hb f ↦ ?_) hm hb f
  · have : (((Plus.singleFunctor A 0).obj (X Z b))⟦d⟧).IsLE (-d) :=
      Plus.TStructure.t.isLE_shift _ 0 d _ (add_neg_cancel d)
    exact Plus.TStructure.t.zero_of_isLE_of_isGE f (-d) 0 (neg_neg_iff_pos.2 hd) this inferInstance
  · have : (Plus.singleFunctor A 0).Full := .of_comp_faithful_iso (Plus.singleFunctorιIso _ 0)
    obtain ⟨f, rfl⟩ := (Plus.singleFunctor _ 0).map_surjective f
    rw [hX Z b b' hb f, Functor.map_zero]

end WebsterWilliamson
