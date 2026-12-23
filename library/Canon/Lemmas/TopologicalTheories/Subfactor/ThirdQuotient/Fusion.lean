/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Fusion

/-!
# The fusion rules of the crossed 2D2 category

Let a Frobenius class have, besides the objects `T` and `S` of the 2D2 rules, an object `E` with
`E E ≅ 𝟙` and `E T ≅ S E`, and let its generator be `(𝟙 ⊞ T) ⊞ (T S) E`. Then the twelve objects
`X`, `X E`, for `X` among the six objects of 2D2, are closed under tensoring with the generator,
on the two sides with the tables `rightTable` and `leftTable`.

## Main definitions

* `FarTopology.Subfactor.ThirdQuotient.Rules`: the fusion rules assumed.
* `FarTopology.Subfactor.ThirdQuotient.family`: the twelve objects.
* `FarTopology.Subfactor.ThirdQuotient.rightTable`, `leftTable`: their products with the generator.

## Main statements

* `FarTopology.Subfactor.ThirdQuotient.Rules.hasMultiplicity_tensor_gen`
* `FarTopology.Subfactor.ThirdQuotient.Rules.hasMultiplicity_gen_tensor`
-/

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.HaagerupCount (whiskerLeftBiprodIso biprodWhiskerRightIso)

namespace FarTopology.Subfactor.ThirdQuotient

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasBinaryBiproducts C]

/-- The fusion rules from which the tables follow. -/
structure Rules (G T S E : C) : Prop where
  /-- `T ⊗ T` is the unit and `T`. -/
  sqT : Nonempty (T ⊗ T ≅ 𝟙_ C ⊞ T)
  /-- `S ⊗ S` is the unit and `S`. -/
  sqS : Nonempty (S ⊗ S ≅ 𝟙_ C ⊞ S)
  /-- The relation between `T` and `S`. -/
  braid : Nonempty ((T ⊗ S) ⊗ T ≅ (S ⊗ T) ⊗ S)
  /-- `E` is an involution. -/
  invol : Nonempty (E ⊗ E ≅ 𝟙_ C)
  /-- `E` carries `T` to `S`. -/
  exchange : Nonempty (E ⊗ T ≅ S ⊗ E)
  /-- The generator. -/
  gen : Nonempty (G ≅ (𝟙_ C ⊞ T) ⊞ (T ⊗ S) ⊗ E)

/-- The twelve objects. -/
def family (T S E : C) (p : Fin 6 × Bool) : C :=
  bif p.2 then TwoDTwo.family T S p.1 ⊗ E else TwoDTwo.family T S p.1

/-- The exchange of `T` and `S` on the six objects. -/
def exchangeIndex : Fin 6 → Fin 6 :=
  ![0, 1, 5, 4, 3, 2]

/-- The products of the six objects with `T` on the right. -/
def tableT : Fin 6 → Fin 6 → ℕ :=
  ![![0, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 0]]

/-- The products of the six objects with `S` on the right. -/
def tableS (i j : Fin 6) : ℕ :=
  tableT (exchangeIndex i) (exchangeIndex j)

/-- The products of the six objects with `T S` on the right. -/
def tableTS (i j : Fin 6) : ℕ :=
  ∑ l, tableT i l * tableS l j

/-- The products of the six objects with `S T` on the right. -/
def tableST (i j : Fin 6) : ℕ :=
  ∑ l, tableS i l * tableT l j

/-- The products of the six objects with `T` on the left. -/
def tableLeftT (i j : Fin 6) : ℕ :=
  tableT (TwoDTwo.swap i) (TwoDTwo.swap j)

/-- The products of the six objects with `T S` on the left. -/
def tableLeftTS (i j : Fin 6) : ℕ :=
  tableST (TwoDTwo.swap i) (TwoDTwo.swap j)

/-- The multiplicities of the twelve objects in their products with the generator on the right. -/
def rightTable (p q : Fin 6 × Bool) : ℕ :=
  (if p = q then 1 else 0) +
    if p.2 = q.2 then bif p.2 then tableS p.1 q.1 else tableT p.1 q.1
    else bif p.2 then tableST p.1 q.1 else tableTS p.1 q.1

/-- The multiplicities of the twelve objects in their products with the generator on the left. -/
def leftTable (p q : Fin 6 × Bool) : ℕ :=
  (if p = q then 1 else 0) +
    if p.2 = q.2 then tableLeftT p.1 q.1 else tableLeftTS (exchangeIndex p.1) q.1

variable {K : ObjectProperty C} {G T S E : C}

omit [MonoidalPreadditive C] in
/-- The twelve objects are members. -/
theorem prop_family (hK : K.IsFrobeniusClass k G) (hT : K T) (hS : K S) (hE : K E) :
    ∀ p, K (family T S E p) := by
  rintro ⟨i, _ | _⟩
  · exact TwoDTwo.prop_family hK hT hS i
  · exact hK.prop_tensor (TwoDTwo.prop_family hK hT hS i) hE

variable (k) in
/-- `Z` is `n i` copies of each of the six objects, and `Z ⊗ E` the same copies of their
products with `E`, as seen by the morphisms among the twelve objects. -/
def SixParts (K : ObjectProperty C) (T S E : C) (n : Fin 6 → ℕ) (Z : C) : Prop :=
  K.HasMultiplicity k (family T S E) (fun p => bif p.2 then 0 else n p.1) Z ∧
    K.HasMultiplicity k (family T S E) (fun p => bif p.2 then n p.1 else 0) (Z ⊗ E)

namespace SixParts

variable (hK : K.IsFrobeniusClass k G)

include hK

omit [MonoidalPreadditive C] in
/-- The copies are invariant under isomorphisms. -/
theorem of_iso {n : Fin 6 → ℕ} {Z Z' : C} (h : SixParts k K T S E n Z) (e : Z' ≅ Z) :
    SixParts k K T S E n Z' :=
  ⟨h.1.of_iso hK.toIsSchurClass e.symm,
    h.2.of_iso hK.toIsSchurClass (whiskerRightIso e.symm E)⟩

/-- The copies add under direct sums. -/
theorem biprod {n n' : Fin 6 → ℕ} {Z Z' : C} (h : SixParts k K T S E n Z)
    (h' : SixParts k K T S E n' Z') : SixParts k K T S E (n + n') (Z ⊞ Z') := by
  have h1 := h.1.biprod hK.toIsSchurClass h'.1
  have h2 := (h.2.biprod hK.toIsSchurClass h'.2).of_iso hK.toIsSchurClass
    (biprodWhiskerRightIso Z Z' E).symm
  refine ⟨?_, ?_⟩
  · convert h1 using 2 with p
    obtain ⟨j, _ | _⟩ := p <;> simp
  · convert h2 using 2 with p
    obtain ⟨j, _ | _⟩ := p <;> simp

omit [MonoidalPreadditive C] in
/-- Each of the six objects is one copy of itself. -/
theorem single (hT : K T) (hS : K S) (hE : K E) (i : Fin 6) :
    SixParts k K T S E (Pi.single i 1) (TwoDTwo.family T S i) := by
  have hs := ObjectProperty.HasMultiplicity.single (k := k) (prop_family hK hT hS hE)
  refine ⟨?_, ?_⟩
  · change K.HasMultiplicity k _ _ (family T S E (i, false))
    convert hs (i, false) using 2 with p
    obtain ⟨j, _ | _⟩ := p <;> simp [Pi.single_apply]
  · change K.HasMultiplicity k _ _ (family T S E (i, true))
    convert hs (i, true) using 2 with p
    obtain ⟨j, _ | _⟩ := p <;> simp [Pi.single_apply]

end SixParts

namespace Rules

variable (h : Rules G T S E)

include h

omit [MonoidalPreadditive C] in
/-- `E` carries `S` to `T`. -/
theorem exchange_symm : Nonempty (E ⊗ S ≅ T ⊗ E) := by
  obtain ⟨w⟩ := h.invol
  obtain ⟨a⟩ := h.exchange
  exact ⟨(ρ_ (E ⊗ S)).symm ≪≫ whiskerLeftIso (E ⊗ S) w.symm ≪≫ (α_ (E ⊗ S) E E).symm ≪≫
    whiskerRightIso (α_ E S E ≪≫ whiskerLeftIso E a.symm ≪≫ (α_ E E T).symm ≪≫
      whiskerRightIso w T ≪≫ λ_ T) E⟩

omit [MonoidalPreadditive C] in
/-- `E` exchanges the six objects. -/
theorem exchange_family (i : Fin 6) :
    Nonempty (E ⊗ TwoDTwo.family T S i ≅ TwoDTwo.family T S (exchangeIndex i) ⊗ E) := by
  obtain ⟨a⟩ := h.exchange
  obtain ⟨b⟩ := h.exchange_symm
  obtain ⟨r⟩ := h.braid
  have ts : E ⊗ (T ⊗ S) ≅ (S ⊗ T) ⊗ E :=
    (α_ E T S).symm ≪≫ whiskerRightIso a S ≪≫ α_ S E S ≪≫ whiskerLeftIso S b ≪≫ (α_ S T E).symm
  have st : E ⊗ (S ⊗ T) ≅ (T ⊗ S) ⊗ E :=
    (α_ E S T).symm ≪≫ whiskerRightIso b T ≪≫ α_ T E T ≪≫ whiskerLeftIso T a ≪≫ (α_ T S E).symm
  exact match i with
  | 0 => ⟨ρ_ E ≪≫ (λ_ E).symm⟩
  | 1 => ⟨(α_ E (T ⊗ S) T).symm ≪≫ whiskerRightIso ts T ≪≫ α_ (S ⊗ T) E T ≪≫
      whiskerLeftIso (S ⊗ T) a ≪≫ (α_ (S ⊗ T) S E).symm ≪≫ whiskerRightIso r.symm E⟩
  | 2 => ⟨a⟩
  | 3 => ⟨ts⟩
  | 4 => ⟨st⟩
  | 5 => ⟨b⟩

variable (hK : K.IsFrobeniusClass k G) (hT : K T) (hS : K S) (hE : K E)

include hK hT hS hE

/-- The six objects times `T` and `S` on the right, and `T` on the left. -/
theorem sixParts_tensor (i : Fin 6) :
    SixParts k K T S E (tableT i) (TwoDTwo.family T S i ⊗ T) ∧
    SixParts k K T S E (tableS i) (TwoDTwo.family T S i ⊗ S) ∧
    SixParts k K T S E (tableLeftT i) (T ⊗ TwoDTwo.family T S i) := by
  have hs := SixParts.single (T := T) (S := S) (E := E) hK hT hS hE
  obtain ⟨eT⟩ := h.sqT
  obtain ⟨eS⟩ := h.sqS
  obtain ⟨r⟩ := h.braid
  obtain ⟨TR⟩ := TwoDTwo.square_tensor_three eT S
  obtain ⟨RT⟩ := TwoDTwo.three_tensor_square eT S
  obtain ⟨RS'⟩ := TwoDTwo.three_tensor_square eS T
  obtain ⟨TTS⟩ := TwoDTwo.square_tensor eT S
  obtain ⟨STT⟩ := TwoDTwo.tensor_square eT S
  obtain ⟨TSS⟩ := TwoDTwo.tensor_square eS T
  have fin : ∀ {n m : Fin 6 → ℕ} {Z Z' : C}, SixParts k K T S E n Z → (Z' ≅ Z) → n = m →
      SixParts k K T S E m Z' := fun hZ e hn => hn ▸ hZ.of_iso hK e
  match i with
  | 0 =>
    exact ⟨fin (hs 2) (λ_ T) (by decide), fin (hs 5) (λ_ S) (by decide),
      fin (hs 2) (ρ_ T) (by decide)⟩
  | 1 =>
    exact ⟨fin ((hs 3).biprod hK (hs 1)) RT (by decide),
      fin ((hs 4).biprod hK (hs 1))
        (whiskerRightIso r S ≪≫ RS' ≪≫ biprod.mapIso (Iso.refl _) r.symm) (by decide),
      fin ((hs 4).biprod hK (hs 1)) TR (by decide)⟩
  | 2 =>
    exact ⟨fin ((hs 0).biprod hK (hs 2)) eT (by decide),
      fin (hs 3) (Iso.refl _) (by decide), fin ((hs 0).biprod hK (hs 2)) eT (by decide)⟩
  | 3 =>
    exact ⟨fin (hs 1) (Iso.refl _) (by decide),
      fin ((hs 2).biprod hK (hs 3)) TSS (by decide),
      fin ((hs 5).biprod hK (hs 3)) TTS (by decide)⟩
  | 4 =>
    exact ⟨fin ((hs 5).biprod hK (hs 4)) STT (by decide),
      fin (hs 1) r.symm (by decide),
      fin (hs 1) (α_ T S T).symm (by decide)⟩
  | 5 =>
    exact ⟨fin (hs 4) (Iso.refl _) (by decide),
      fin ((hs 0).biprod hK (hs 5)) eS (by decide), fin (hs 3) (Iso.refl _) (by decide)⟩

/-- The six objects times `T S` and `S T` on the right, and `T S` on the left. -/
theorem sixParts_tensor_pair (i : Fin 6) :
    SixParts k K T S E (tableTS i) (TwoDTwo.family T S i ⊗ (T ⊗ S)) ∧
    SixParts k K T S E (tableST i) (TwoDTwo.family T S i ⊗ (S ⊗ T)) ∧
    SixParts k K T S E (tableLeftTS i) ((T ⊗ S) ⊗ TwoDTwo.family T S i) := by
  have hp := h.sixParts_tensor hK hT hS hE
  have hs := SixParts.single (T := T) (S := S) (E := E) hK hT hS hE
  obtain ⟨eT⟩ := h.sqT
  obtain ⟨eS⟩ := h.sqS
  obtain ⟨r⟩ := h.braid
  obtain ⟨RT⟩ := TwoDTwo.three_tensor_square eT S
  obtain ⟨RS'⟩ := TwoDTwo.three_tensor_square eS T
  obtain ⟨TR⟩ := TwoDTwo.square_tensor_three eT S
  obtain ⟨SR'⟩ := TwoDTwo.square_tensor_three eS T
  obtain ⟨TTS⟩ := TwoDTwo.square_tensor eT S
  obtain ⟨STT⟩ := TwoDTwo.tensor_square eT S
  obtain ⟨TSS⟩ := TwoDTwo.tensor_square eS T
  obtain ⟨SST⟩ := TwoDTwo.square_tensor eS T
  have RS : ((T ⊗ S) ⊗ T) ⊗ S ≅ S ⊗ T ⊞ (T ⊗ S) ⊗ T :=
    whiskerRightIso r S ≪≫ RS' ≪≫ biprod.mapIso (Iso.refl _) r.symm
  have SR : S ⊗ ((T ⊗ S) ⊗ T) ≅ T ⊗ S ⊞ (T ⊗ S) ⊗ T :=
    whiskerLeftIso S r ≪≫ SR' ≪≫ biprod.mapIso (Iso.refl _) r.symm
  have fin : ∀ {n m : Fin 6 → ℕ} {Z Z' : C}, SixParts k K T S E n Z → (Z' ≅ Z) → n = m →
      SixParts k K T S E m Z' := fun hZ e hn => hn ▸ hZ.of_iso hK e
  match i with
  | 0 =>
    exact ⟨fin (hs 3) (λ_ _) (by decide), fin (hs 4) (λ_ _) (by decide),
      fin (hs 3) (ρ_ _) (by decide)⟩
  | 1 =>
    exact ⟨fin ((hp 3).2.1.biprod hK (hp 1).2.1)
        ((α_ _ T S).symm ≪≫ whiskerRightIso RT S ≪≫ biprodWhiskerRightIso _ _ S) (by decide),
      fin ((hp 4).1.biprod hK (hp 1).1)
        ((α_ _ S T).symm ≪≫ whiskerRightIso RS T ≪≫ biprodWhiskerRightIso _ _ T) (by decide),
      fin ((hp 3).2.2.biprod hK (hp 1).2.2)
        (α_ T S _ ≪≫ whiskerLeftIso T SR ≪≫ whiskerLeftBiprodIso T _ _) (by decide)⟩
  | 2 =>
    exact ⟨fin ((hs 5).biprod hK (hs 3)) TTS (by decide),
      fin (hs 1) (α_ T S T).symm (by decide),
      fin (hs 1) (Iso.refl _) (by decide)⟩
  | 3 =>
    exact ⟨fin (hp 1).2.1 ((α_ _ T S).symm) (by decide),
      fin ((hp 2).1.biprod hK (hp 3).1)
        ((α_ _ S T).symm ≪≫ whiskerRightIso TSS T ≪≫ biprodWhiskerRightIso _ _ T) (by decide),
      fin (hp 1).2.1 ((α_ _ T S).symm) (by decide)⟩
  | 4 =>
    exact ⟨fin ((hp 5).2.1.biprod hK (hp 4).2.1)
        ((α_ _ T S).symm ≪≫ whiskerRightIso STT S ≪≫ biprodWhiskerRightIso _ _ S) (by decide),
      fin (hp 1).1 ((α_ _ S T).symm ≪≫ whiskerRightIso r.symm T) (by decide),
      fin ((hp 2).2.2.biprod hK (hp 4).2.2)
        (α_ T S _ ≪≫ whiskerLeftIso T SST ≪≫ whiskerLeftBiprodIso T _ _) (by decide)⟩
  | 5 =>
    exact ⟨fin (hs 1) ((α_ S T S).symm ≪≫ r.symm) (by decide),
      fin ((hs 2).biprod hK (hs 4)) SST (by decide),
      fin ((hs 2).biprod hK (hs 3)) TSS (by decide)⟩

/-- The table of the products with the generator on the right. -/
theorem hasMultiplicity_tensor_gen (p : Fin 6 × Bool) :
    K.HasMultiplicity k (family T S E) (rightTable p) (family T S E p ⊗ G) := by
  obtain ⟨i, a⟩ := p
  have hK' := hK.toIsSchurClass
  have h1 := SixParts.single (T := T) (S := S) (E := E) hK hT hS hE i
  obtain ⟨hT', hS', -⟩ := h.sixParts_tensor hK hT hS hE i
  obtain ⟨hTS, hST, -⟩ := h.sixParts_tensor_pair hK hT hS hE i
  obtain ⟨g⟩ := h.gen
  obtain ⟨w⟩ := h.invol
  obtain ⟨x⟩ := h.exchange
  obtain ⟨ts⟩ := h.exchange_family 3
  have split : ∀ X : C, X ⊗ G ≅ (X ⊞ X ⊗ T) ⊞ X ⊗ ((T ⊗ S) ⊗ E) := fun X =>
    whiskerLeftIso X g ≪≫ whiskerLeftBiprodIso X _ _ ≪≫
      biprod.mapIso (whiskerLeftBiprodIso X _ _ ≪≫ biprod.mapIso (ρ_ X) (Iso.refl _)) (Iso.refl _)
  let X := TwoDTwo.family T S i
  cases a
  · change K.HasMultiplicity k _ _ (X ⊗ G)
    convert (((h1.1.biprod hK' hT'.1).biprod hK' hTS.2).of_iso hK'
      (split X ≪≫ biprod.mapIso (Iso.refl _) (α_ X (T ⊗ S) E).symm).symm) using 2
    clear * -
    revert i
    decide +kernel
  · change K.HasMultiplicity k _ _ ((X ⊗ E) ⊗ G)
    convert (((h1.2.biprod hK' hS'.2).biprod hK' hST.1).of_iso hK'
      (split (X ⊗ E) ≪≫ biprod.mapIso (biprod.mapIso (Iso.refl _)
          (α_ X E T ≪≫ whiskerLeftIso X x ≪≫ (α_ X S E).symm))
        (α_ X E _ ≪≫ whiskerLeftIso X ((α_ E (T ⊗ S) E).symm ≪≫ whiskerRightIso ts E ≪≫
          α_ _ E E ≪≫ whiskerLeftIso _ w ≪≫ ρ_ _))).symm) using 2
    clear * -
    revert i
    decide +kernel

/-- The table of the products with the generator on the left. -/
theorem hasMultiplicity_gen_tensor (p : Fin 6 × Bool) :
    K.HasMultiplicity k (family T S E) (leftTable p) (G ⊗ family T S E p) := by
  obtain ⟨i, a⟩ := p
  have hK' := hK.toIsSchurClass
  have h1 := SixParts.single (T := T) (S := S) (E := E) hK hT hS hE i
  obtain ⟨-, -, hT'⟩ := h.sixParts_tensor hK hT hS hE i
  obtain ⟨-, -, hTS⟩ := h.sixParts_tensor_pair hK hT hS hE (exchangeIndex i)
  obtain ⟨g⟩ := h.gen
  obtain ⟨w⟩ := h.invol
  obtain ⟨x⟩ := h.exchange_family i
  have split : ∀ X : C, G ⊗ X ≅ (X ⊞ T ⊗ X) ⊞ ((T ⊗ S) ⊗ E) ⊗ X := fun X =>
    whiskerRightIso g X ≪≫ biprodWhiskerRightIso _ _ X ≪≫
      biprod.mapIso (biprodWhiskerRightIso _ _ X ≪≫ biprod.mapIso (λ_ X) (Iso.refl _)) (Iso.refl _)
  let X := TwoDTwo.family T S i
  have move : ((T ⊗ S) ⊗ E) ⊗ X ≅
      ((T ⊗ S) ⊗ TwoDTwo.family T S (exchangeIndex i)) ⊗ E :=
    α_ _ E X ≪≫ whiskerLeftIso _ x ≪≫ (α_ _ _ E).symm
  cases a
  · change K.HasMultiplicity k _ _ (G ⊗ X)
    convert (((h1.1.biprod hK' hT'.1).biprod hK' hTS.2).of_iso hK'
      (split X ≪≫ biprod.mapIso (Iso.refl _) move).symm) using 2
    clear * -
    revert i
    decide +kernel
  · change K.HasMultiplicity k _ _ (G ⊗ X ⊗ E)
    convert (((h1.2.biprod hK' hT'.2).biprod hK' hTS.1).of_iso hK'
      (split (X ⊗ E) ≪≫ biprod.mapIso (biprod.mapIso (Iso.refl _) (α_ T X E).symm)
        ((α_ _ X E).symm ≪≫ whiskerRightIso move E ≪≫ α_ _ E E ≪≫ whiskerLeftIso _ w ≪≫
          ρ_ _)).symm) using 2
    clear * -
    revert i
    decide +kernel

end Rules

end FarTopology.Subfactor.ThirdQuotient
