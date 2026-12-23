import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.EvenObjects

/-!
# A generator whose square is met by its rotation

In a Frobenius class with generator `G` and an induction, let `S` have order three, let `G` be the
unit and at most one further object `X`, let `S` and `S ⊗ G` miss `G` and its square, let the
endomorphisms of `G ⊗ G` be at most `14` and let `S ⊗ (G ⊗ G)` meet `G ⊗ G`. Then
`X ⊗ X ≅ 𝟙 ⊞ X ⊞ R` with `R` simple and fixed by `S`, the objects `X ⊗ R` and `S ⊗ X` meet, and
the endomorphisms of the cube of `G` are at least `133`, more than in Temperley–Lieb–Jones.

## Main definitions

* `FarTopology.Subfactor.RotationBounds`: the numbers assumed.
* `FarTopology.Subfactor.RotationSquare`: the objects found in the square.

## Main results

* `FarTopology.Subfactor.RotationBounds.le_finrank_end_cube`
-/

open CategoryTheory Limits Module MonoidalCategory
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)
open CategoryTheory.HaagerupCount (IsInduction)
open SmallIndexSubfactors.Izumi2221 (finrank_gen_split finrank_tensor_complement)

universe v' u' v u

namespace FarTopology.Subfactor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [HasBinaryBiproducts C]

/-- The numbers assumed of the generator `G` and of the object `S` of order three with inverse
`S'`. -/
structure RotationBounds (G S S' : C) : Prop where
  /-- `S'` is a left inverse. -/
  left_inv : Nonempty (S' ⊗ S ≅ 𝟙_ C)
  /-- `S'` is a right inverse. -/
  right_inv : Nonempty (S ⊗ S' ≅ 𝟙_ C)
  /-- `S` has order three. -/
  sq : Nonempty (S ⊗ S ≅ S')
  /-- The unit occurs once in `G`. -/
  hom_unit_G : finrank ℂ (𝟙_ C ⟶ G) = 1
  /-- `G` has at most two summands. -/
  hom_G_G : finrank ℂ (G ⟶ G) ≤ 2
  /-- The bound for the square of `G`. -/
  hom_GG_GG : finrank ℂ (G ⊗ G ⟶ G ⊗ G) ≤ 14
  /-- `S` does not occur in `G`. -/
  hom_S_G : finrank ℂ (S ⟶ G) = 0
  /-- The translate of `G` does not meet `G`. -/
  hom_SG_G : finrank ℂ (S ⊗ G ⟶ G) = 0
  /-- The translate of `G` does not meet its square. -/
  hom_SG_GG : finrank ℂ (S ⊗ G ⟶ G ⊗ G) = 0
  /-- The translate of the square of `G` meets the square. -/
  hom_SGG_GG : finrank ℂ (S ⊗ (G ⊗ G) ⟶ G ⊗ G) ≠ 0

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] {K : ObjectProperty C} {G S S' : C}
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [HasBinaryBiproducts D]
  {L : ObjectProperty D} {I : C ⥤ D} {F : D ⥤ D}

/-- The complement `X` of the unit in `G` and the further object `R` of its square, with their
numbers of morphisms. -/
structure RotationSquare (K : ObjectProperty C) (G S S' X R : C) : Prop where
  /-- `X` is a member. -/
  prop_X : K X
  /-- `R` is a member. -/
  prop_R : K R
  /-- `X` is the complement of the unit. -/
  gen : Nonempty (G ≅ 𝟙_ C ⊞ X)
  /-- The square of `X` is the sum of the unit, `X` and `R`. -/
  square : ∀ {W}, K W → finrank ℂ (X ⊗ X ⟶ W) =
    finrank ℂ (𝟙_ C ⟶ W) + finrank ℂ (X ⟶ W) + finrank ℂ (R ⟶ W)
  /-- The unit, `X`, `R` and the two translates of `X` are orthonormal. -/
  orth : ∀ a b : Fin 5, finrank ℂ (![𝟙_ C, X, R, S ⊗ X, S' ⊗ X] a ⟶
    ![𝟙_ C, X, R, S ⊗ X, S' ⊗ X] b) = if a = b then 1 else 0
  /-- `X ⊗ R` misses the unit. -/
  mul_unit : finrank ℂ (X ⊗ R ⟶ 𝟙_ C) = 0
  /-- `X ⊗ R` meets `X` once. -/
  mul_self : finrank ℂ (X ⊗ R ⟶ X) = 1
  /-- `X ⊗ R` meets the translate of `X` by `S` once. -/
  mul_translate : finrank ℂ (X ⊗ R ⟶ S ⊗ X) = 1
  /-- `X ⊗ R` meets the translate of `X` by `S'` once. -/
  mul_translate' : finrank ℂ (X ⊗ R ⟶ S' ⊗ X) = 1

/-- The square of the generator from the bounds. -/
theorem RotationBounds.exists_rotationSquare (h : RotationBounds G S S')
    (hK : K.IsFrobeniusClass ℂ G) (hS : K S) (hS' : K S') (hI : IsInduction ℂ K G L I F) :
    ∃ X R, RotationSquare K G S S' X R := by
  obtain ⟨e'⟩ := h.left_inv
  obtain ⟨e⟩ := h.right_inv
  obtain ⟨e2⟩ := h.sq
  have h1 := hK.prop_unit
  have hG := hK.prop_gen
  have hGG := hK.prop_tensor hG hG
  obtain ⟨X, hX, ⟨eg⟩⟩ := hK.exists_iso_biprod h1 hG hK.finrank_end_unit
    (by rw [h.hom_unit_G]; exact one_ne_zero)
  have hXX := hK.prop_tensor hX hX
  have hSX := hK.prop_tensor hS hX
  have hS'X := hK.prop_tensor hS' hX
  have split := fun {A B : C} (hA : K A) (hB : K B) => finrank_gen_split hK hX ⟨eg⟩ hA hB
  have recip := fun {A B : C} (hA : K A) (hB : K B) =>
    finrank_tensor_complement hK hX ⟨eg⟩ hA hB
  -- moving `S` and `S'` to the other side
  have tr : ∀ A B : C, finrank ℂ (S ⊗ A ⟶ B) = finrank ℂ (A ⟶ S' ⊗ B) := fun A B => by
    rw [← finrank_tensorLeft_hom e e' (S ⊗ A) B,
      finrank_hom_congr (k := ℂ) ((α_ _ _ _).symm ≪≫ whiskerRightIso e' A ≪≫ λ_ A) (Iso.refl _)]
  have tr' : ∀ A B : C, finrank ℂ (S' ⊗ A ⟶ B) = finrank ℂ (A ⟶ S ⊗ B) := fun A B => by
    rw [← finrank_tensorLeft_hom e' e (S' ⊗ A) B,
      finrank_hom_congr (k := ℂ) ((α_ _ _ _).symm ≪≫ whiskerRightIso e A ≪≫ λ_ A) (Iso.refl _)]
  -- the generator is the unit and `X`
  have toG : ∀ {W}, K W → finrank ℂ (W ⟶ G) = finrank ℂ (W ⟶ 𝟙_ C) + finrank ℂ (W ⟶ X) :=
    fun hW => by
      rw [finrank_hom_congr (k := ℂ) (Iso.refl _) eg, hK.finrank_hom_biprod h1 hX hW]
  have fromG : ∀ {W}, K W → finrank ℂ (G ⟶ W) = finrank ℂ (𝟙_ C ⟶ W) + finrank ℂ (X ⟶ W) :=
    fun hW => by
      rw [finrank_hom_congr (k := ℂ) eg (Iso.refl _), hK.finrank_biprod_hom h1 hX hW]
  have uX : finrank ℂ (𝟙_ C ⟶ X) = 0 := by
    have := toG h1
    have := h.hom_unit_G
    have := hK.finrank_end_unit
    omega
  have Xu : finrank ℂ (X ⟶ 𝟙_ C) = 0 := (hK.finrank_comm hX h1).trans uX
  have eX : finrank ℂ (X ⟶ X) = 1 := by
    have e1 := fromG hG
    have e3 := toG hX
    have e4 := h.hom_unit_G
    have e5 := h.hom_G_G
    refine le_antisymm (by omega) (Nat.pos_of_ne_zero fun h0 => ?_)
    -- otherwise the square of `G` is the unit
    have hz : IsZero X := hK.isZero_of_finrank_end_eq_zero hX h0
    let g : G ≅ 𝟙_ C := eg ≪≫ (isoBiprodZero hz).symm
    have hc : finrank ℂ (S ⊗ (G ⊗ G) ⟶ G ⊗ G) = finrank ℂ (S ⊗ G ⟶ G) :=
      finrank_hom_congr (k := ℂ) (whiskerLeftIso S (whiskerLeftIso G g ≪≫ ρ_ G))
        (whiskerLeftIso G g ≪≫ ρ_ G)
    exact h.hom_SGG_GG (hc.trans h.hom_SG_G)
  -- `S` and its translate of `X` miss the square of `G`
  obtain ⟨S_G, SX_G⟩ : finrank ℂ (S ⟶ G) = 0 ∧ finrank ℂ (S ⊗ X ⟶ G) = 0 := by
    have := (split hS hG).1
    have := h.hom_SG_G
    omega
  obtain ⟨S_GG, SX_GG⟩ : finrank ℂ (S ⟶ G ⊗ G) = 0 ∧ finrank ℂ (S ⊗ X ⟶ G ⊗ G) = 0 := by
    have := (split hS hGG).1
    have := h.hom_SG_GG
    omega
  obtain ⟨Su, SXu, SX_X⟩ : finrank ℂ (S ⟶ 𝟙_ C) = 0 ∧ finrank ℂ (S ⊗ X ⟶ 𝟙_ C) = 0 ∧
      finrank ℂ (S ⊗ X ⟶ X) = 0 := by
    have := toG hS
    have := toG hSX
    omega
  have SX : finrank ℂ (S ⟶ X) = 0 := by
    have := toG hS
    omega
  have SG_XG : finrank ℂ (S ⊗ G ⟶ X ⊗ G) = 0 := by
    have := (split (hK.prop_tensor hS hG) hG).2.2.2
    have := h.hom_SG_GG
    omega
  -- the square of `X`
  let T₀ : Fin 2 → C := ![𝟙_ C, X]
  have hT₀ : ∀ a, K (T₀ a) := Fin.forall_fin_two.2 ⟨h1, hX⟩
  have horth₀ : ∀ a b, finrank ℂ (T₀ a ⟶ T₀ b) = if a = b then 1 else 0 :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨hK.finrank_end_unit, uX⟩,
      Fin.forall_fin_two.2 ⟨Xu, eX⟩⟩
  obtain ⟨R, hR, hR0, hform⟩ := hK.toIsSchurClass.exists_remainder hT₀ horth₀ hXX
  have uR : finrank ℂ (𝟙_ C ⟶ R) = 0 := hR0 0
  have XR0 : finrank ℂ (X ⟶ R) = 0 := hR0 1
  have Ru : finrank ℂ (R ⟶ 𝟙_ C) = 0 := (hK.finrank_comm hR h1).trans uR
  have RX0 : finrank ℂ (R ⟶ X) = 0 := (hK.finrank_comm hR hX).trans XR0
  obtain ⟨n, hn⟩ : ∃ n, finrank ℂ (X ⟶ X ⊗ X) = n := ⟨_, rfl⟩
  have hxx : ∀ {W}, K W → finrank ℂ (X ⊗ X ⟶ W) =
      finrank ℂ (𝟙_ C ⟶ W) + n * finrank ℂ (X ⟶ W) + finrank ℂ (R ⟶ W) := fun {W} hW => by
    have hu : finrank ℂ (𝟙_ C ⟶ X ⊗ X) = 1 := by
      rw [← (recip h1 hX).1, finrank_hom_congr (k := ℂ) (λ_ X) (Iso.refl X), eX]
    rw [hform W hW, Fin.sum_univ_two]
    change finrank ℂ (𝟙_ C ⟶ X ⊗ X) * finrank ℂ (𝟙_ C ⟶ W) +
      finrank ℂ (X ⟶ X ⊗ X) * finrank ℂ (X ⟶ W) + _ = _
    rw [hu, hn, one_mul]
  have hgg : ∀ {W}, K W → finrank ℂ (G ⊗ G ⟶ W) =
      2 * finrank ℂ (𝟙_ C ⟶ W) + (2 + n) * finrank ℂ (X ⟶ W) + finrank ℂ (R ⟶ W) :=
    fun hW => by
      rw [(split hG hW).1, (split hX hW).2.1, fromG hW, hxx hW]
      ring
  obtain ⟨r, hr⟩ : ∃ r, finrank ℂ (R ⟶ R) = r := ⟨_, rfl⟩
  have ggu : finrank ℂ (G ⊗ G ⟶ 𝟙_ C) = 2 := by
    rw [hgg h1, hK.finrank_end_unit, Xu, Ru]
    omega
  have ggX : finrank ℂ (G ⊗ G ⟶ X) = 2 + n := by
    rw [hgg hX, uX, eX, RX0]
    omega
  have ggR : finrank ℂ (G ⊗ G ⟶ R) = r := by
    rw [hgg hR, uR, XR0, hr]
    omega
  have hb : 4 + (2 + n) * (2 + n) + r ≤ 14 := by
    have := h.hom_GG_GG
    rw [hgg hGG, hK.finrank_comm h1 hGG, hK.finrank_comm hX hGG, hK.finrank_comm hR hGG, ggu, ggX,
      ggR] at this
    omega
  -- `S ⊗ R` meets the square of `G`, so `R` is not zero
  have hSR := hK.prop_tensor hS hR
  have SR_GG : finrank ℂ (S ⊗ R ⟶ G ⊗ G) ≠ 0 := by
    intro h0
    have := h.hom_SGG_GG
    rw [tr, hgg (hK.prop_tensor hS' hGG), ← tr, ← tr, ← tr,
      finrank_hom_congr (k := ℂ) (ρ_ S) (Iso.refl (G ⊗ G)), S_GG, SX_GG, h0] at this
    simp at this
  have hr0 : r ≠ 0 := fun h0 => by
    have hz : IsZero R := hK.isZero_of_finrank_end_eq_zero hR (hr.trans h0)
    have hz' : IsZero (S ⊗ R) := (tensorLeft S).map_isZero hz
    have : Subsingleton (S ⊗ R ⟶ G ⊗ G) := ⟨fun f g => hz'.eq_of_src f g⟩
    exact SR_GG Module.finrank_zero_of_subsingleton
  -- numbers of morphisms after induction
  have ind : ∀ {A B : C}, K A → K B → finrank ℂ (I.obj A ⟶ I.obj B) =
      finrank ℂ (A ⟶ B) + finrank ℂ (X ⊗ A ⟶ B) := fun hA hB => by
    rw [hI.finrank_ind hA hB, ← hK.finrank_tensorLeft hA hB, (split hA hB).2.1]
  have endI : finrank ℂ (I.obj (𝟙_ C) ⟶ I.obj (𝟙_ C)) = 1 := by
    rw [ind h1 h1, hK.finrank_end_unit, finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl _), Xu]
  have indUX : finrank ℂ (I.obj (𝟙_ C) ⟶ I.obj X) = 1 := by
    rw [ind h1 hX, uX, finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl _), eX]
  have indUR : finrank ℂ (I.obj (𝟙_ C) ⟶ I.obj R) = 0 := by
    rw [ind h1 hR, uR, finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl _), XR0]
  have indXX : finrank ℂ (I.obj X ⟶ I.obj X) = 1 + n := by
    rw [ind hX hX, eX, hxx hX, uX, eX, RX0]
    omega
  have indXR : finrank ℂ (I.obj X ⟶ I.obj R) = r := by
    rw [ind hX hR, XR0, hxx hR, uR, XR0, hr]
    omega
  obtain rfl : n = 1 := by
    have hn1 : n ≤ 1 := by nlinarith
    by_contra hne
    obtain ⟨f⟩ := hI.schur.nonempty_iso_of_finrank_ne_zero (hI.prop_ind h1) (hI.prop_ind hX) endI
      (by omega) (by omega)
    have := finrank_hom_congr (k := ℂ) f (Iso.refl (I.obj R))
    omega
  obtain rfl : r = 1 := by omega
  -- `S` and `S'` fix `R`
  have hS'X_GG : finrank ℂ (S' ⊗ X ⟶ G ⊗ G) = 0 := by
    rw [tr', hK.finrank_comm hX (hK.prop_tensor hS hGG),
      finrank_hom_congr (k := ℂ) (α_ S G G).symm (Iso.refl X),
      hK.finrank_tensorRight (hK.prop_tensor hS hG) hX, SG_XG]
  have hS'_GG : finrank ℂ (S' ⟶ G ⊗ G) = 0 := by
    rw [finrank_hom_congr (k := ℂ) (ρ_ S').symm (Iso.refl _), tr',
      hK.finrank_comm h1 (hK.prop_tensor hS hGG),
      finrank_hom_congr (k := ℂ) (α_ S G G).symm (Iso.refl (𝟙_ C)),
      hK.finrank_tensorRight (hK.prop_tensor hS hG) h1,
      finrank_hom_congr (k := ℂ) (Iso.refl _) (λ_ G), h.hom_SG_G]
  have R_le : ∀ {W}, K W → finrank ℂ (R ⟶ W) ≤ finrank ℂ (G ⊗ G ⟶ W) := fun hW => by
    rw [hgg hW]
    omega
  obtain ⟨eR⟩ : Nonempty (R ≅ S ⊗ R) := by
    refine hK.nonempty_iso_of_finrank_ne_zero hR hSR hr ?_ ?_
    · rw [finrank_tensorLeft_hom e' e, hr]
    · have hu : finrank ℂ (𝟙_ C ⟶ S ⊗ R) = 0 := by
        have := R_le hS'
        rw [hK.finrank_comm hGG hS', hS'_GG] at this
        rw [hK.finrank_comm h1 hSR, tr, finrank_hom_congr (k := ℂ) (Iso.refl R) (ρ_ S')]
        omega
      have hx : finrank ℂ (X ⟶ S ⊗ R) = 0 := by
        have := R_le hS'X
        rw [hK.finrank_comm hGG hS'X, hS'X_GG] at this
        rw [hK.finrank_comm hX hSR, tr]
        omega
      have := SR_GG
      rw [hK.finrank_comm hSR hGG, hgg hSR, hu, hx] at this
      omega
  let eR' : S' ⊗ R ≅ R :=
    whiskerLeftIso S' eR ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e' R ≪≫ λ_ R
  -- `X` and `R` commute as far as numbers of morphisms go
  have hcomm : ∀ {W}, K W → finrank ℂ (X ⊗ R ⟶ W) = finrank ℂ (R ⊗ X ⟶ W) := fun {W} hW => by
    have hXW := hK.prop_tensor hX hW
    have hWX := hK.prop_tensor hW hX
    have l : finrank ℂ (X ⊗ (X ⊗ X) ⟶ W) = finrank ℂ (X ⟶ W) + finrank ℂ (X ⊗ X ⟶ W) +
        finrank ℂ (X ⊗ R ⟶ W) := by
      rw [(recip hXX hW).2, hxx hXW, ← (recip h1 hW).2, ← (recip hX hW).2, ← (recip hR hW).2,
        finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl W)]
      omega
    have r : finrank ℂ ((X ⊗ X) ⊗ X ⟶ W) = finrank ℂ (X ⟶ W) + finrank ℂ (X ⊗ X ⟶ W) +
        finrank ℂ (R ⊗ X ⟶ W) := by
      rw [(recip hXX hW).1, hxx hWX, ← (recip h1 hW).1, ← (recip hX hW).1, ← (recip hR hW).1,
        finrank_hom_congr (k := ℂ) (λ_ X) (Iso.refl W)]
      omega
    rw [finrank_hom_congr (k := ℂ) (α_ X X X) (Iso.refl W)] at r
    omega
  have R_XX : finrank ℂ (R ⟶ X ⊗ X) = 1 := by
    rw [hK.finrank_comm hR hXX, hxx hR, uR, XR0, hr]
  have XRu : finrank ℂ (X ⊗ R ⟶ 𝟙_ C) = 0 := by
    rw [(recip hR h1).2, finrank_hom_congr (k := ℂ) (Iso.refl R) (ρ_ X), RX0]
  have XRX : finrank ℂ (X ⊗ R ⟶ X) = 1 := by
    rw [(recip hR hX).2, R_XX]
  have XRS : finrank ℂ (X ⊗ R ⟶ S ⊗ X) = 1 := by
    rw [hcomm hSX, (recip hR hSX).1, finrank_hom_congr (k := ℂ) (Iso.refl R) (α_ S X X), ← tr',
      finrank_hom_congr (k := ℂ) eR' (Iso.refl _), R_XX]
  have XRS' : finrank ℂ (X ⊗ R ⟶ S' ⊗ X) = 1 := by
    rw [hcomm hS'X, (recip hR hS'X).1, finrank_hom_congr (k := ℂ) (Iso.refl R) (α_ S' X X), ← tr,
      finrank_hom_congr (k := ℂ) eR.symm (Iso.refl _), R_XX]
  -- the translates of `X` miss `𝟙`, `X` and `R`
  have X_SX : finrank ℂ (X ⟶ S ⊗ X) = 0 := (hK.finrank_comm hX hSX).trans SX_X
  have X_S : finrank ℂ (X ⟶ S) = 0 := (hK.finrank_comm hX hS).trans SX
  have SX_R : finrank ℂ (S ⊗ X ⟶ R) = 0 := by
    rw [tr, finrank_hom_congr (k := ℂ) (Iso.refl X) eR', XR0]
  have S'X_R : finrank ℂ (S' ⊗ X ⟶ R) = 0 := by
    rw [tr', finrank_hom_congr (k := ℂ) (Iso.refl X) eR.symm, XR0]
  have S'X_u : finrank ℂ (S' ⊗ X ⟶ 𝟙_ C) = 0 := by
    rw [tr', finrank_hom_congr (k := ℂ) (Iso.refl X) (ρ_ S), X_S]
  have S'X_X : finrank ℂ (S' ⊗ X ⟶ X) = 0 := by rw [tr', X_SX]
  have SX_S'X : finrank ℂ (S ⊗ X ⟶ S' ⊗ X) = 0 := by
    rw [tr, finrank_hom_congr (k := ℂ) (Iso.refl X) ((α_ S' S' X).symm ≪≫
      whiskerRightIso (whiskerLeftIso S' e2.symm ≪≫ (α_ S' S S).symm ≪≫ whiskerRightIso e' S ≪≫
        λ_ S) X), X_SX]
  refine ⟨X, R, hX, hR, ⟨eg⟩, fun {W} hW => by rw [hxx hW, one_mul], fun a b => ?_, XRu, XRX, XRS,
    XRS'⟩
  fin_cases a <;> fin_cases b
  exacts [hK.finrank_end_unit, uX, uR, (hK.finrank_comm h1 hSX).trans SXu,
      (hK.finrank_comm h1 hS'X).trans S'X_u,
      Xu, eX, XR0, X_SX, (hK.finrank_comm hX hS'X).trans S'X_X,
      Ru, RX0, hr, (hK.finrank_comm hR hSX).trans SX_R, (hK.finrank_comm hR hS'X).trans S'X_R,
      SXu, SX_X, SX_R, (finrank_tensorLeft_hom e' e X X).trans eX, SX_S'X,
      S'X_u, S'X_X, S'X_R, (hK.finrank_comm hS'X hSX).trans SX_S'X,
      (finrank_tensorLeft_hom e e' X X).trans eX]

omit [MonoidalLinear ℂ C] in
/-- `X` occurs in `X ⊗ R`, as otherwise induction would identify translates of `X`. -/
theorem RotationSquare.finrank_mul_ne_zero {X R : C} (h : RotationSquare K G S S' X R)
    (hK : K.IsFrobeniusClass ℂ G) (hS : K S) (hI : IsInduction ℂ K G L I F) :
    finrank ℂ (X ⊗ R ⟶ R) ≠ 0 := by
  obtain ⟨hX, hR, ⟨eg⟩, hxx, horth, XRu, XRX, XRS, XRS'⟩ := h
  have h1 := hK.prop_unit
  have hG := hK.prop_gen
  have hGG := hK.prop_tensor hG hG
  have hSX := hK.prop_tensor hS hX
  have uX : finrank ℂ (𝟙_ C ⟶ X) = 0 := horth 0 1
  have uR : finrank ℂ (𝟙_ C ⟶ R) = 0 := horth 0 2
  have Xu : finrank ℂ (X ⟶ 𝟙_ C) = 0 := horth 1 0
  have eX : finrank ℂ (X ⟶ X) = 1 := horth 1 1
  have XR0 : finrank ℂ (X ⟶ R) = 0 := horth 1 2
  have X_SX : finrank ℂ (X ⟶ S ⊗ X) = 0 := horth 1 3
  have Ru : finrank ℂ (R ⟶ 𝟙_ C) = 0 := horth 2 0
  have RX0 : finrank ℂ (R ⟶ X) = 0 := horth 2 1
  have hr : finrank ℂ (R ⟶ R) = 1 := horth 2 2
  have SXu : finrank ℂ (S ⊗ X ⟶ 𝟙_ C) = 0 := horth 3 0
  have SX_R : finrank ℂ (S ⊗ X ⟶ R) = 0 := horth 3 2
  have split := fun {A B : C} (hA : K A) (hB : K B) => finrank_gen_split hK hX ⟨eg⟩ hA hB
  have ind : ∀ {A B : C}, K A → K B → finrank ℂ (I.obj A ⟶ I.obj B) =
      finrank ℂ (A ⟶ B) + finrank ℂ (X ⊗ A ⟶ B) := fun hA hB => by
    rw [hI.finrank_ind hA hB, ← hK.finrank_tensorLeft hA hB, (split hA hB).2.1]
  have endI : finrank ℂ (I.obj (𝟙_ C) ⟶ I.obj (𝟙_ C)) = 1 := by
    rw [ind h1 h1, hK.finrank_end_unit, finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl _), Xu]
  have indUX : finrank ℂ (I.obj (𝟙_ C) ⟶ I.obj X) = 1 := by
    rw [ind h1 hX, uX, finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl _), eX]
  have indUR : finrank ℂ (I.obj (𝟙_ C) ⟶ I.obj R) = 0 := by
    rw [ind h1 hR, uR, finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl _), XR0]
  have indXX : finrank ℂ (I.obj X ⟶ I.obj X) = 2 := by
    rw [ind hX hX, eX, hxx hX, uX, eX, RX0]
  have indXR : finrank ℂ (I.obj X ⟶ I.obj R) = 1 := by
    rw [ind hX hR, XR0, hxx hR, uR, XR0, hr]
  intro h0
  have endR : finrank ℂ (I.obj R ⟶ I.obj R) = 1 := by rw [ind hR hR, hr, h0]
  obtain ⟨c, hc, ⟨f⟩⟩ := hI.schur.exists_iso_biprod (hI.prop_ind h1) (hI.prop_ind hX) endI
    (by omega)
  have hc1 := finrank_hom_congr (k := ℂ) f (Iso.refl (I.obj R))
  rw [hI.schur.finrank_biprod_hom (hI.prop_ind h1) hc (hI.prop_ind hR)] at hc1
  have hcc := finrank_hom_congr (k := ℂ) f f
  rw [hI.schur.finrank_biprod_hom (hI.prop_ind h1) hc
      (hI.schur.prop_biprod (hI.prop_ind h1) hc),
    hI.schur.finrank_hom_biprod (hI.prop_ind h1) hc (hI.prop_ind h1),
    hI.schur.finrank_hom_biprod (hI.prop_ind h1) hc hc] at hcc
  have hf := finrank_hom_congr (k := ℂ) (Iso.refl (I.obj (𝟙_ C))) f
  rw [hI.schur.finrank_hom_biprod (hI.prop_ind h1) hc (hI.prop_ind h1)] at hf
  have hcomm' := hI.schur.finrank_comm hc (hI.prop_ind h1)
  obtain ⟨g⟩ := hI.schur.nonempty_iso_of_finrank_ne_zero hc (hI.prop_ind hR) (by omega) endR
    (by omega)
  have hW := finrank_hom_congr (k := ℂ) g (Iso.refl (I.obj (S ⊗ X)))
  have hXW := finrank_hom_congr (k := ℂ) f (Iso.refl (I.obj (S ⊗ X)))
  rw [hI.schur.finrank_biprod_hom (hI.prop_ind h1) hc (hI.prop_ind hSX), ind hX hSX,
    hxx hSX, hK.finrank_comm h1 hSX, hK.finrank_comm hR hSX, X_SX, SXu, SX_R] at hXW
  rw [ind hR hSX, XRS] at hW
  omega

/-- **The cube of the generator has more endomorphisms than in Temperley–Lieb–Jones.** -/
theorem RotationBounds.le_finrank_end_cube (h : RotationBounds G S S')
    (hK : K.IsFrobeniusClass ℂ G) (hS : K S) (hS' : K S') (hI : IsInduction ℂ K G L I F) :
    133 ≤ finrank ℂ (G ⊗ (G ⊗ G) ⟶ G ⊗ (G ⊗ G)) := by
  obtain ⟨X, R, h⟩ := h.exists_rotationSquare hK hS hS' hI
  have hm := h.finrank_mul_ne_zero hK hS hI
  obtain ⟨hX, hR, ⟨eg⟩, hxx, horth, XRu, XRX, XRS, XRS'⟩ := h
  have h1 := hK.prop_unit
  have hG := hK.prop_gen
  have hGG := hK.prop_tensor hG hG
  have hSX := hK.prop_tensor hS hX
  have uX : finrank ℂ (𝟙_ C ⟶ X) = 0 := horth 0 1
  have uR : finrank ℂ (𝟙_ C ⟶ R) = 0 := horth 0 2
  have Xu : finrank ℂ (X ⟶ 𝟙_ C) = 0 := horth 1 0
  have eX : finrank ℂ (X ⟶ X) = 1 := horth 1 1
  have XR0 : finrank ℂ (X ⟶ R) = 0 := horth 1 2
  have X_SX : finrank ℂ (X ⟶ S ⊗ X) = 0 := horth 1 3
  have Ru : finrank ℂ (R ⟶ 𝟙_ C) = 0 := horth 2 0
  have RX0 : finrank ℂ (R ⟶ X) = 0 := horth 2 1
  have hr : finrank ℂ (R ⟶ R) = 1 := horth 2 2
  have SXu : finrank ℂ (S ⊗ X ⟶ 𝟙_ C) = 0 := horth 3 0
  have SX_R : finrank ℂ (S ⊗ X ⟶ R) = 0 := horth 3 2
  have split := fun {A B : C} (hA : K A) (hB : K B) => finrank_gen_split hK hX ⟨eg⟩ hA hB
  have hS'X := hK.prop_tensor hS' hX
  have recip := fun {A B : C} (hA : K A) (hB : K B) =>
    finrank_tensor_complement hK hX ⟨eg⟩ hA hB
  have S'X_u : finrank ℂ (S' ⊗ X ⟶ 𝟙_ C) = 0 := horth 4 0
  have S'X_X : finrank ℂ (S' ⊗ X ⟶ X) = 0 := horth 4 1
  have S'X_R : finrank ℂ (S' ⊗ X ⟶ R) = 0 := horth 4 2
  have hgg : ∀ {W}, K W → finrank ℂ (G ⊗ G ⟶ W) =
      2 * finrank ℂ (𝟙_ C ⟶ W) + 3 * finrank ℂ (X ⟶ W) + finrank ℂ (R ⟶ W) := fun hW => by
    rw [(split hG hW).1, (split hX hW).2.1, finrank_hom_congr (k := ℂ) eg (Iso.refl _),
      hK.finrank_biprod_hom h1 hX hW, hxx hW]
    ring
  let T : Fin 5 → C := ![𝟙_ C, X, R, S ⊗ X, S' ⊗ X]
  have hT : ∀ a, K (T a) := by
    intro a
    fin_cases a
    exacts [h1, hX, hR, hSX, hS'X]
  have hGGG := hK.prop_tensor hG hGG
  have cube : ∀ {A}, K A → finrank ℂ (A ⟶ G ⊗ (G ⊗ G)) =
      5 * finrank ℂ (𝟙_ C ⟶ A) + 8 * finrank ℂ (X ⟶ A) + 4 * finrank ℂ (R ⟶ A) +
        finrank ℂ (X ⊗ R ⟶ A) := fun {A} hA => by
    have hXA := hK.prop_tensor hX hA
    rw [(split hA hGG).2.2.2, ← (recip hA hGG).2, hK.finrank_comm hA hGG,
      hK.finrank_comm hXA hGG, hgg hA, hgg hXA, ← (recip h1 hA).2, ← (recip hX hA).2,
      ← (recip hR hA).2, finrank_hom_congr (k := ℂ) (ρ_ X) (Iso.refl A), hxx hA]
    ring
  obtain ⟨R₀, -, -, hend⟩ := hK.toIsSchurClass.exists_remainder_finrank_end hT horth hGGG
  have v0 : finrank ℂ (T 0 ⟶ G ⊗ (G ⊗ G)) = 5 := by
    change finrank ℂ (𝟙_ C ⟶ G ⊗ (G ⊗ G)) = 5
    rw [cube h1, hK.finrank_end_unit, Xu, Ru, XRu]
  have v1 : finrank ℂ (T 1 ⟶ G ⊗ (G ⊗ G)) = 9 := by
    change finrank ℂ (X ⟶ G ⊗ (G ⊗ G)) = 9
    rw [cube hX, uX, eX, RX0, XRX]
  have v2 : 5 ≤ finrank ℂ (T 2 ⟶ G ⊗ (G ⊗ G)) := by
    change 5 ≤ finrank ℂ (R ⟶ G ⊗ (G ⊗ G))
    rw [cube hR, uR, XR0, hr]
    omega
  have v3 : finrank ℂ (T 3 ⟶ G ⊗ (G ⊗ G)) = 1 := by
    change finrank ℂ (S ⊗ X ⟶ G ⊗ (G ⊗ G)) = 1
    rw [cube hSX, hK.finrank_comm h1 hSX, SXu, X_SX, hK.finrank_comm hR hSX, SX_R, XRS]
  have v4 : finrank ℂ (T 4 ⟶ G ⊗ (G ⊗ G)) = 1 := by
    change finrank ℂ (S' ⊗ X ⟶ G ⊗ (G ⊗ G)) = 1
    rw [cube hS'X, hK.finrank_comm h1 hS'X, S'X_u, hK.finrank_comm hX hS'X, S'X_X,
      hK.finrank_comm hR hS'X, S'X_R, XRS']
  rw [hend, Fin.sum_univ_five, v0, v1, v3, v4]
  nlinarith

end FarTopology.Subfactor
