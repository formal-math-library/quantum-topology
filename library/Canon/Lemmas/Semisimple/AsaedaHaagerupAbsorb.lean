import Canon.Lemmas.Semisimple.AsaedaHaagerupCalculus

/-!
# Counting for the Asaeda–Haagerup pair: the ninth object absorbs `S`

Let `K` be a Frobenius class with generator `G` in a linear monoidal category, `S` a member with
`S ⊗ S ≅ 𝟙`, and let `G`, `Y`, `Z`, `V`, `V'` have the Temperley–Lieb structure and `S`, `Y`,
`Z`, `R` the structure of the nine objects (`CategoryTheory.AsaedaHaagerupCount.Nine`). Then
`S ⊗ R ≅ R ≅ R ⊗ S`, and the remainders `V` of `Z ⊗ Y` and `V'` of `Y ⊗ Z` are both isomorphic
to `S ⊗ Z ⊞ R` (`CategoryTheory.AsaedaHaagerupCount.nine_absorb`).

Write `⟨A, B⟩` for the dimension of the space of morphisms `A ⟶ B`. In a Frobenius class
`⟨A ⊗ Y, B⟩ = ⟨A, B ⊗ Y⟩` and `⟨Y ⊗ A, B⟩ = ⟨A, Y ⊗ B⟩`, because `G ≅ 𝟙 ⊞ Y`, and
`⟨S ⊗ A, B⟩ = ⟨A, S ⊗ B⟩`, `⟨A ⊗ S, B⟩ = ⟨A, B ⊗ S⟩`. The proof expands
`(Y ⊗ (S ⊗ Y)) ⊗ Y` in two ways: through `Y ⊗ (S ⊗ Y) ≅ S ⊗ (Y ⊗ S) ⊞ R` and through
`Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ Z`. Against `S ⊗ (Y ⊗ S)` this gives `⟨S ⊗ R, R⟩ ≠ 0`, hence `S ⊗ R ≅ R`;
then it gives `⟨R ⊗ Y, W⟩ = ⟨S ⊗ (Y ⊗ S), W⟩ + ⟨(Y ⊗ S) ⊗ Z, W⟩` for all `W` in `K`, and with
`W = Z` and `W = S ⊗ Z` the numbers `⟨R, V⟩ = ⟨V', S ⊗ Z⟩ = 1`. The mirror image gives
`R ⊗ S ≅ R` and `⟨R, V'⟩ = ⟨V, S ⊗ Z⟩ = 1`. As the endomorphisms of `V` and `V'` have
dimension at most `2`, both are `S ⊗ Z ⊞ R`.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v u

namespace CategoryTheory

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

namespace ObjectProperty

variable [HasBinaryBiproducts C] {K : ObjectProperty C}

/-- Morphisms out of an object that is the direct sum of two members. -/
theorem IsSchurClass.finrank_hom_of_iso_biprod (hK : K.IsSchurClass k) {A B₁ B₂ W : C}
    (e : A ≅ B₁ ⊞ B₂) (h₁ : K B₁) (h₂ : K B₂) (hW : K W) :
    finrank k (A ⟶ W) = finrank k (B₁ ⟶ W) + finrank k (B₂ ⟶ W) := by
  rw [IsSchurClass.finrank_hom_congr e (Iso.refl W), hK.finrank_biprod_hom h₁ h₂ hW]

/-- Morphisms into an object that is the direct sum of two members. -/
theorem IsSchurClass.finrank_hom_of_iso_biprod' (hK : K.IsSchurClass k) {A B₁ B₂ W : C}
    (e : A ≅ B₁ ⊞ B₂) (h₁ : K B₁) (h₂ : K B₂) (hW : K W) :
    finrank k (W ⟶ A) = finrank k (W ⟶ B₁) + finrank k (W ⟶ B₂) := by
  rw [IsSchurClass.finrank_hom_congr (Iso.refl W) e, hK.finrank_hom_biprod h₁ h₂ hW]

/-- A member whose endomorphisms have dimension at most `2` and which receives non-zero
morphisms from two members `A`, `B` with one-dimensional endomorphisms and no non-zero
morphism between them is isomorphic to `A ⊞ B`. -/
theorem IsSchurClass.nonempty_iso_biprod_of_finrank_end_le_two (hK : K.IsSchurClass k)
    {A B V : C} (hA : K A) (hB : K B) (hV : K V) (hAA : finrank k (A ⟶ A) = 1)
    (hBB : finrank k (B ⟶ B) = 1) (hBA : finrank k (B ⟶ A) = 0)
    (hAV : finrank k (A ⟶ V) ≠ 0) (hBV : finrank k (B ⟶ V) ≠ 0)
    (hVV : finrank k (V ⟶ V) ≤ 2) : Nonempty (V ≅ A ⊞ B) := by
  obtain ⟨V₁, hV₁, ⟨e₁⟩⟩ := hK.exists_iso_biprod hA hV hAA hAV
  have h1 : finrank k (B ⟶ V₁) ≠ 0 := by
    rw [hK.finrank_hom_of_iso_biprod' e₁ hA hV₁ hB, hBA, zero_add] at hBV
    exact hBV
  obtain ⟨V₂, hV₂, ⟨e₂⟩⟩ := hK.exists_iso_biprod hB hV₁ hBB h1
  have h2 : finrank k (V ⟶ V) = finrank k (A ⟶ A) + finrank k (A ⟶ V₁)
      + (finrank k (V₁ ⟶ A) + finrank k (V₁ ⟶ V₁)) := by
    rw [IsSchurClass.finrank_hom_congr e₁ e₁, hK.finrank_biprod_hom hA hV₁ (hK.prop_biprod hA hV₁),
      hK.finrank_hom_biprod hA hV₁ hA, hK.finrank_hom_biprod hA hV₁ hV₁]
  have h3 : finrank k (V₁ ⟶ V₁) = finrank k (B ⟶ B) + finrank k (B ⟶ V₂)
      + (finrank k (V₂ ⟶ B) + finrank k (V₂ ⟶ V₂)) := by
    rw [IsSchurClass.finrank_hom_congr e₂ e₂, hK.finrank_biprod_hom hB hV₂ (hK.prop_biprod hB hV₂),
      hK.finrank_hom_biprod hB hV₂ hB, hK.finrank_hom_biprod hB hV₂ hV₂]
  have h4 : IsZero V₂ := hK.isZero_of_finrank_end_eq_zero hV₂ (by omega)
  exact ⟨e₁ ≪≫ biprod.mapIso (Iso.refl A) (e₂ ≪≫ (isoBiprodZero h4).symm)⟩

/-! ### Tensor products with a direct sum in a Frobenius class -/

variable [MonoidalCategory C] [MonoidalPreadditive C] {G : C}

/-- Morphisms out of `X ⊗ A` when `A` is the direct sum of two members. -/
theorem IsFrobeniusClass.finrank_whiskerLeft_of_iso_biprod (hK : K.IsFrobeniusClass k G)
    {A B₁ B₂ : C} (e : A ≅ B₁ ⊞ B₂) (h₁ : K B₁) (h₂ : K B₂) {X W : C} (hX : K X) (hW : K W) :
    finrank k (X ⊗ A ⟶ W) = finrank k (X ⊗ B₁ ⟶ W) + finrank k (X ⊗ B₂ ⟶ W) :=
  hK.toIsSchurClass.finrank_hom_of_iso_biprod
    (whiskerLeftIso X e ≪≫ HaagerupCount.whiskerLeftBiprodIso X B₁ B₂)
    (hK.prop_tensor hX h₁) (hK.prop_tensor hX h₂) hW

/-- Morphisms out of `A ⊗ X` when `A` is the direct sum of two members. -/
theorem IsFrobeniusClass.finrank_whiskerRight_of_iso_biprod (hK : K.IsFrobeniusClass k G)
    {A B₁ B₂ : C} (e : A ≅ B₁ ⊞ B₂) (h₁ : K B₁) (h₂ : K B₂) {X W : C} (hX : K X) (hW : K W) :
    finrank k (A ⊗ X ⟶ W) = finrank k (B₁ ⊗ X ⟶ W) + finrank k (B₂ ⊗ X ⟶ W) :=
  hK.toIsSchurClass.finrank_hom_of_iso_biprod
    (whiskerRightIso e X ≪≫ HaagerupCount.biprodWhiskerRightIso B₁ B₂ X)
    (hK.prop_tensor h₁ hX) (hK.prop_tensor h₂ hX) hW

/-- Morphisms out of `X ⊗ A` when `A` is the direct sum of three members. -/
theorem IsFrobeniusClass.finrank_whiskerLeft_of_iso_biprod₃ (hK : K.IsFrobeniusClass k G)
    {A B₁ B₂ B₃ : C} (e : A ≅ (B₁ ⊞ B₂) ⊞ B₃) (h₁ : K B₁) (h₂ : K B₂) (h₃ : K B₃) {X W : C}
    (hX : K X) (hW : K W) :
    finrank k (X ⊗ A ⟶ W) =
      finrank k (X ⊗ B₁ ⟶ W) + finrank k (X ⊗ B₂ ⟶ W) + finrank k (X ⊗ B₃ ⟶ W) := by
  rw [hK.finrank_whiskerLeft_of_iso_biprod e (hK.prop_biprod h₁ h₂) h₃ hX hW,
    hK.finrank_whiskerLeft_of_iso_biprod (Iso.refl (B₁ ⊞ B₂)) h₁ h₂ hX hW]

/-- Morphisms out of `A ⊗ X` when `A` is the direct sum of three members. -/
theorem IsFrobeniusClass.finrank_whiskerRight_of_iso_biprod₃ (hK : K.IsFrobeniusClass k G)
    {A B₁ B₂ B₃ : C} (e : A ≅ (B₁ ⊞ B₂) ⊞ B₃) (h₁ : K B₁) (h₂ : K B₂) (h₃ : K B₃) {X W : C}
    (hX : K X) (hW : K W) :
    finrank k (A ⊗ X ⟶ W) =
      finrank k (B₁ ⊗ X ⟶ W) + finrank k (B₂ ⊗ X ⟶ W) + finrank k (B₃ ⊗ X ⟶ W) := by
  rw [hK.finrank_whiskerRight_of_iso_biprod e (hK.prop_biprod h₁ h₂) h₃ hX hW,
    hK.finrank_whiskerRight_of_iso_biprod (Iso.refl (B₁ ⊞ B₂)) h₁ h₂ hX hW]

end ObjectProperty

namespace AsaedaHaagerupCount

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasBinaryBiproducts C] {K : ObjectProperty C} {G S Y Z V V' R : C}

/-- **Row L-S2.** `S ⊗ R ≅ R ≅ R ⊗ S`, and the remainders of `Z ⊗ Y` and `Y ⊗ Z` are both
`S ⊗ Z ⊞ R`. -/
theorem nine_absorb (hK : K.IsFrobeniusClass k G) (hS : K S) (hSS : Nonempty (S ⊗ S ≅ 𝟙_ C))
    (hTL : TemperleyLieb k K G Y Z V V') (hN : Nine k K S Y Z R) :
    Nonempty (S ⊗ R ≅ R) ∧ Nonempty (R ⊗ S ≅ R) ∧ Nonempty (V ≅ (S ⊗ Z) ⊞ R) ∧
      Nonempty (V' ≅ (S ⊗ Z) ⊞ R) := by
  obtain ⟨s⟩ := hSS
  obtain ⟨sq⟩ := hTL.sq
  obtain ⟨rt⟩ := hTL.right
  obtain ⟨lt⟩ := hTL.left
  obtain ⟨sp⟩ := hN.split
  obtain ⟨cj⟩ := hN.conj
  have hSch := hK.toIsSchurClass
  have h1 : K (𝟙_ C) := hK.prop_unit
  have hY : K Y := hTL.prop_Y
  have hZ : K Z := hTL.prop_Z
  have hV : K V := hTL.prop_V
  have hV' : K V' := hTL.prop_V'
  have hR : K R := hN.prop_R
  have hSY : K (S ⊗ Y) := hK.prop_tensor hS hY
  have hYS : K (Y ⊗ S) := hK.prop_tensor hY hS
  have hSYS : K (S ⊗ (Y ⊗ S)) := hK.prop_tensor hS hYS
  have hYSY : K (Y ⊗ (S ⊗ Y)) := hK.prop_tensor hY hSY
  have hSZ : K (S ⊗ Z) := hK.prop_tensor hS hZ
  have hSR : K (S ⊗ R) := hK.prop_tensor hS hR
  have hRS : K (R ⊗ S) := hK.prop_tensor hR hS
  have hRY : K (R ⊗ Y) := hK.prop_tensor hR hY
  -- the orthogonality relations that are used
  have o77 : finrank k (S ⊗ (Y ⊗ S) ⟶ S ⊗ (Y ⊗ S)) = 1 := hN.orth 7 7
  have o67 : finrank k (R ⟶ S ⊗ (Y ⊗ S)) = 0 := hN.orth 6 7
  have o87 : finrank k (Y ⊗ S ⟶ S ⊗ (Y ⊗ S)) = 0 := hN.orth 8 7
  have o86 : finrank k (Y ⊗ S ⟶ R) = 0 := hN.orth 8 6
  have o68 : finrank k (R ⟶ Y ⊗ S) = 0 := hN.orth 6 8
  have o66 : finrank k (R ⟶ R) = 1 := hN.orth 6 6
  have o47 : finrank k (S ⊗ Y ⟶ S ⊗ (Y ⊗ S)) = 0 := hN.orth 4 7
  have o46 : finrank k (S ⊗ Y ⟶ R) = 0 := hN.orth 4 6
  have o64 : finrank k (R ⟶ S ⊗ Y) = 0 := hN.orth 6 4
  have o72 : finrank k (S ⊗ (Y ⊗ S) ⟶ Z) = 0 := hN.orth 7 2
  have o82 : finrank k (Y ⊗ S ⟶ Z) = 0 := hN.orth 8 2
  have o32 : finrank k (S ⊗ Z ⟶ Z) = 0 := hN.orth 3 2
  have o73 : finrank k (S ⊗ (Y ⊗ S) ⟶ S ⊗ Z) = 0 := hN.orth 7 3
  have o83 : finrank k (Y ⊗ S ⟶ S ⊗ Z) = 0 := hN.orth 8 3
  have o33 : finrank k (S ⊗ Z ⟶ S ⊗ Z) = 1 := hN.orth 3 3
  have o61 : finrank k (R ⟶ Y) = 0 := hN.orth 6 1
  have o62 : finrank k (R ⟶ Z) = 0 := hN.orth 6 2
  have o42 : finrank k (S ⊗ Y ⟶ Z) = 0 := hN.orth 4 2
  have o43 : finrank k (S ⊗ Y ⟶ S ⊗ Z) = 0 := hN.orth 4 3
  have o63 : finrank k (R ⟶ S ⊗ Z) = 0 := hN.orth 6 3
  -- cancelling `S`, and moving it past `Z`
  let zs : Z ⊗ S ≅ S ⊗ Z := (involTensorIso s (Z ⊗ S)).symm ≪≫ whiskerLeftIso S cj
  -- rebracketing
  let i1 : S ⊗ (Y ⊗ (S ⊗ Y)) ≅ (S ⊗ (Y ⊗ S)) ⊗ Y :=
    whiskerLeftIso S (α_ Y S Y).symm ≪≫ (α_ S (Y ⊗ S) Y).symm
  let i6 : (S ⊗ (Y ⊗ S)) ⊗ S ≅ S ⊗ Y := α_ S (Y ⊗ S) S ≪≫ whiskerLeftIso S (tensorInvolIso s Y)
  let i7 : (Y ⊗ (S ⊗ Y)) ⊗ S ≅ Y ⊗ (S ⊗ (Y ⊗ S)) :=
    α_ Y (S ⊗ Y) S ≪≫ whiskerLeftIso Y (α_ S Y S)
  -- `Y ⊗ (S ⊗ Y) ≅ S ⊗ (Y ⊗ S) ⊞ R` seen from both sides
  have spL : ∀ W, K W → finrank k (Y ⊗ (S ⊗ Y) ⟶ W) =
      finrank k (S ⊗ (Y ⊗ S) ⟶ W) + finrank k (R ⟶ W) := fun W hW =>
    hSch.finrank_hom_of_iso_biprod sp hSYS hR hW
  have spR : ∀ W, K W → finrank k (W ⟶ Y ⊗ (S ⊗ Y)) =
      finrank k (W ⟶ S ⊗ (Y ⊗ S)) + finrank k (W ⟶ R) := fun W hW =>
    hSch.finrank_hom_of_iso_biprod' sp hSYS hR hW
  have hmid : finrank k (Y ⊗ (S ⊗ Y) ⟶ S ⊗ (Y ⊗ S)) = 1 := by
    rw [spL _ hSYS, o77, o67]
  -- the two expansions of `(Y ⊗ (S ⊗ Y)) ⊗ Y` and of `Y ⊗ (Y ⊗ (S ⊗ Y))`
  have expR : ∀ W, K W → finrank k ((Y ⊗ (S ⊗ Y)) ⊗ Y ⟶ W) =
      finrank k (Y ⊗ S ⟶ W) + finrank k (Y ⊗ (S ⊗ Y) ⟶ W) + finrank k ((Y ⊗ S) ⊗ Z ⟶ W) :=
    fun W hW => by
      rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
          (whiskerRightIso (α_ Y S Y).symm Y ≪≫ α_ (Y ⊗ S) Y Y) (Iso.refl W),
        hK.finrank_whiskerLeft_of_iso_biprod₃ sq h1 hY hZ hYS hW,
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (ρ_ (Y ⊗ S)) (Iso.refl W),
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ Y S Y) (Iso.refl W)]
  have expL : ∀ W, K W → finrank k (Y ⊗ (Y ⊗ (S ⊗ Y)) ⟶ W) =
      finrank k (S ⊗ Y ⟶ W) + finrank k (Y ⊗ (S ⊗ Y) ⟶ W) + finrank k (Z ⊗ (S ⊗ Y) ⟶ W) :=
    fun W hW => by
      rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
          (α_ Y Y (S ⊗ Y)).symm (Iso.refl W),
        hK.finrank_whiskerRight_of_iso_biprod₃ sq h1 hY hZ hSY hW,
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (λ_ (S ⊗ Y)) (Iso.refl W)]
  -- `S ⊗ R ≅ R`
  have eSR : Nonempty (S ⊗ R ≅ R) := by
    have ha : finrank k (S ⊗ (Y ⊗ (S ⊗ Y)) ⟶ Y ⊗ (S ⊗ Y)) = finrank k (S ⊗ R ⟶ R) := by
      rw [hK.finrank_whiskerLeft_of_iso_biprod sp hSYS hR hS hYSY,
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (involTensorIso s (Y ⊗ S))
          (Iso.refl _),
        spR _ hYS, o87, o86, spR _ hSR, ObjectProperty.finrank_invol_tensor_hom s R,
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl R)
          (involTensorIso s (Y ⊗ S)),
        o68]
      omega
    have hb : finrank k (S ⊗ (Y ⊗ (S ⊗ Y)) ⟶ Y ⊗ (S ⊗ Y)) =
        finrank k ((Y ⊗ (S ⊗ Y)) ⊗ Y ⟶ S ⊗ (Y ⊗ S)) := by
      rw [hSch.finrank_comm (hK.prop_tensor hS hYSY) hYSY,
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl _) i1,
        hTL.finrank_tensorRight_Y hK hYSY hSYS]
    have hc := expR _ hSYS
    refine hSch.nonempty_iso_of_finrank_ne_zero hSR hR ?_ (o66) (by omega)
    rw [finrank_tensorLeft_hom s s R R]
    exact hN.orth 6 6
  -- `R ⊗ S ≅ R`
  have eRS : Nonempty (R ⊗ S ≅ R) := by
    have ha : finrank k ((Y ⊗ (S ⊗ Y)) ⊗ S ⟶ Y ⊗ (S ⊗ Y)) = finrank k (R ⊗ S ⟶ R) := by
      rw [hK.finrank_whiskerRight_of_iso_biprod sp hSYS hR hS hYSY,
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) i6 (Iso.refl _),
        spR _ hSY, o47, o46, spR _ hRS, ObjectProperty.finrank_tensor_invol_hom s R,
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl R) i6,
        o64]
      omega
    have hb : finrank k ((Y ⊗ (S ⊗ Y)) ⊗ S ⟶ Y ⊗ (S ⊗ Y)) =
        finrank k (Y ⊗ (Y ⊗ (S ⊗ Y)) ⟶ S ⊗ (Y ⊗ S)) := by
      rw [hSch.finrank_comm (hK.prop_tensor hYSY hS) hYSY,
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl _) i7,
        hTL.finrank_tensorLeft_Y hK hYSY hSYS]
    have hc := expL _ hSYS
    refine hSch.nonempty_iso_of_finrank_ne_zero hRS hR ?_ (o66) (by omega)
    rw [finrank_tensorRight_hom s s R R]
    exact hN.orth 6 6
  obtain ⟨eSR'⟩ := eSR
  obtain ⟨eRS'⟩ := eRS
  have hZV : finrank k (Z ⟶ V) = 0 := hTL.hom_V 2
  have hZV' : finrank k (Z ⟶ V') = 0 := hTL.hom_V' 2
  -- the product `R ⊗ Y`, and its morphisms to `Z` and to `S ⊗ Z`
  have prodR : ∀ W, K W → finrank k (R ⊗ Y ⟶ W) = finrank k (S ⊗ (Y ⊗ S) ⟶ W) +
      (finrank k (Y ⊗ S ⟶ W) + finrank k (Z ⊗ S ⟶ W) + finrank k (V' ⊗ S ⟶ W)) := fun W hW => by
    have e1 := hK.finrank_whiskerRight_of_iso_biprod sp hSYS hR hY hW
    have e2 : finrank k ((S ⊗ (Y ⊗ S)) ⊗ Y ⟶ W) =
        finrank k (Y ⊗ S ⟶ W) + finrank k (R ⟶ W) := by
      rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) i1.symm (Iso.refl W),
        hK.finrank_whiskerLeft_of_iso_biprod sp hSYS hR hS hW,
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (involTensorIso s (Y ⊗ S))
          (Iso.refl W),
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) eSR' (Iso.refl W)]
    have e3 := expR W hW
    have e4 := spL W hW
    have e5 : finrank k ((Y ⊗ S) ⊗ Z ⟶ W) =
        finrank k (Y ⊗ S ⟶ W) + finrank k (Z ⊗ S ⟶ W) + finrank k (V' ⊗ S ⟶ W) := by
      rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
          (α_ Y S Z ≪≫ whiskerLeftIso Y zs.symm ≪≫ (α_ Y Z S).symm) (Iso.refl W),
        hK.finrank_whiskerRight_of_iso_biprod₃ lt hY hZ hV' hS hW]
    omega
  have hRYZ : finrank k (R ⊗ Y ⟶ Z) = finrank k (V' ⟶ S ⊗ Z) := by
    rw [prodR Z hZ, o72, o82,
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) zs (Iso.refl Z), o32,
      ObjectProperty.finrank_tensor_invol_hom s V' Z,
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl V') zs]
    omega
  have hRYSZ : finrank k (R ⊗ Y ⟶ S ⊗ Z) = 1 := by
    rw [prodR _ hSZ, o73, o83,
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) zs (Iso.refl (S ⊗ Z)), o33,
      ObjectProperty.finrank_tensor_invol_hom s V' (S ⊗ Z),
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl V') (α_ S Z S ≪≫ cj),
      hSch.finrank_comm hV' hZ, hZV']
  have hRYcomm : finrank k (R ⊗ Y ⟶ S ⊗ Z) = finrank k (R ⊗ Y ⟶ Z) := by
    rw [hSch.finrank_comm hRY hSZ, ObjectProperty.finrank_invol_tensor_hom s Z (R ⊗ Y),
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl Z)
        ((α_ S R Y).symm ≪≫ whiskerRightIso eSR' Y),
      hSch.finrank_comm hZ hRY]
  have hRV : finrank k (R ⊗ Y ⟶ Z) = finrank k (R ⟶ V) := by
    rw [hTL.finrank_tensorRight_Y hK hR hZ,
      hSch.finrank_hom_of_iso_biprod' rt (hSch.prop_biprod hY hZ) hV hR,
      hSch.finrank_hom_biprod hY hZ hR, o61, o62]
    omega
  -- the product `Y ⊗ R`, and its morphisms to `Z` and to `S ⊗ Z`
  have prodL : ∀ W, K W → finrank k (Y ⊗ R ⟶ W) = finrank k (S ⊗ (Y ⊗ S) ⟶ W) +
      (finrank k (S ⊗ Y ⟶ W) + finrank k (S ⊗ Z ⟶ W) + finrank k (S ⊗ V ⟶ W)) := fun W hW => by
    have e1 := hK.finrank_whiskerLeft_of_iso_biprod sp hSYS hR hY hW
    have e2 : finrank k (Y ⊗ (S ⊗ (Y ⊗ S)) ⟶ W) =
        finrank k (S ⊗ Y ⟶ W) + finrank k (R ⟶ W) := by
      rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) i7.symm (Iso.refl W),
        hK.finrank_whiskerRight_of_iso_biprod sp hSYS hR hS hW,
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) i6 (Iso.refl W),
        ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) eRS' (Iso.refl W)]
    have e3 := expL W hW
    have e4 := spL W hW
    have e5 : finrank k (Z ⊗ (S ⊗ Y) ⟶ W) =
        finrank k (S ⊗ Y ⟶ W) + finrank k (S ⊗ Z ⟶ W) + finrank k (S ⊗ V ⟶ W) := by
      rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
          ((α_ Z S Y).symm ≪≫ whiskerRightIso zs Y ≪≫ α_ S Z Y) (Iso.refl W),
        hK.finrank_whiskerLeft_of_iso_biprod₃ rt hY hZ hV hS hW]
    omega
  have hYRZ : finrank k (Y ⊗ R ⟶ Z) = finrank k (V ⟶ S ⊗ Z) := by
    rw [prodL Z hZ, o72, o42, o32, ObjectProperty.finrank_invol_tensor_hom s V Z]
    omega
  have hYRSZ : finrank k (Y ⊗ R ⟶ S ⊗ Z) = 1 := by
    rw [prodL _ hSZ, o73, o43, o33, finrank_tensorLeft_hom s s V Z, hSch.finrank_comm hV hZ, hZV]
  have hYRcomm : finrank k (Y ⊗ R ⟶ S ⊗ Z) = finrank k (Y ⊗ R ⟶ Z) := by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl (Y ⊗ R)) zs.symm,
      ← ObjectProperty.finrank_tensor_invol_hom s (Y ⊗ R) Z,
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
        (α_ Y R S ≪≫ whiskerLeftIso Y eRS') (Iso.refl Z)]
  have hRV' : finrank k (Y ⊗ R ⟶ Z) = finrank k (R ⟶ V') := by
    rw [hTL.finrank_tensorLeft_Y hK hR hZ,
      hSch.finrank_hom_of_iso_biprod' lt (hSch.prop_biprod hY hZ) hV' hR,
      hSch.finrank_hom_biprod hY hZ hR, o61, o62]
    omega
  refine ⟨⟨eSR'⟩, ⟨eRS'⟩, ?_, ?_⟩
  · exact hSch.nonempty_iso_biprod_of_finrank_end_le_two hSZ hR hV o33 o66 o63
      (by rw [hSch.finrank_comm hSZ hV]; omega) (by omega) hTL.end_V
  · exact hSch.nonempty_iso_biprod_of_finrank_end_le_two hSZ hR hV' o33 o66 o63
      (by rw [hSch.finrank_comm hSZ hV']; omega) (by omega) hTL.end_V'

end AsaedaHaagerupCount

end CategoryTheory
