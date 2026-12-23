/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Semisimple.FrobeniusClass
import Canon.Lemmas.Semisimple.HaagerupFusionIso

/-!
# The fusion rules of the even part of 2D2

Let a Frobenius class with generator `G` have two objects `T`, `S` of the golden ratio type,
`T T ≅ 𝟙 ⊞ T` and `S S ≅ 𝟙 ⊞ S`, with the relation `T S T ≅ S T S`, and let
`G ≅ 𝟙 ⊞ T S T`. Then the six objects `𝟙`, `T S T`, `T`, `T S`, `S T`, `S` are closed under
tensoring with `G`, on the right with the table `rightTable`, on the left with the same table
after exchanging `T S` and `S T`.

## Main definitions

* `FarTopology.Subfactor.TwoDTwo.Rules`: the four isomorphisms assumed.
* `FarTopology.Subfactor.TwoDTwo.family`: the six objects.
* `FarTopology.Subfactor.TwoDTwo.rightTable`: their products with the generator.

## Main statements

* `FarTopology.Subfactor.TwoDTwo.Rules.hasMultiplicity_tensor_gen`
* `FarTopology.Subfactor.TwoDTwo.Rules.hasMultiplicity_gen_tensor`
-/

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.HaagerupCount (whiskerLeftBiprodIso biprodWhiskerRightIso)

namespace FarTopology.Subfactor.TwoDTwo

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasBinaryBiproducts C]

/-- The fusion rules from which the table follows. -/
structure Rules (G T S : C) : Prop where
  /-- `T ⊗ T` is the unit and `T`. -/
  sqT : Nonempty (T ⊗ T ≅ 𝟙_ C ⊞ T)
  /-- `S ⊗ S` is the unit and `S`. -/
  sqS : Nonempty (S ⊗ S ≅ 𝟙_ C ⊞ S)
  /-- The relation between `T` and `S`. -/
  braid : Nonempty ((T ⊗ S) ⊗ T ≅ (S ⊗ T) ⊗ S)
  /-- The generator. -/
  gen : Nonempty (G ≅ 𝟙_ C ⊞ (T ⊗ S) ⊗ T)

/-- The six objects. -/
def family (T S : C) : Fin 6 → C :=
  ![𝟙_ C, (T ⊗ S) ⊗ T, T, T ⊗ S, S ⊗ T, S]

/-- The multiplicities of the six objects in their products with the generator on the right. -/
def rightTable : Fin 6 → Fin 6 → ℕ :=
  ![![1, 1, 0, 0, 0, 0], ![1, 3, 1, 1, 1, 1], ![0, 1, 1, 0, 1, 0], ![0, 1, 0, 2, 1, 1],
    ![0, 1, 1, 1, 2, 0], ![0, 1, 0, 1, 0, 1]]

/-- The exchange of `T ⊗ S` and `S ⊗ T`. -/
def swap : Fin 6 → Fin 6 :=
  ![0, 1, 2, 4, 3, 5]

variable {X Y : C}

/-- For a square `X ⊗ X ≅ 𝟙 ⊞ X`: `X (X Y) ≅ Y ⊞ X Y`. -/
theorem square_tensor (e : X ⊗ X ≅ 𝟙_ C ⊞ X) (Y : C) :
    Nonempty (X ⊗ (X ⊗ Y) ≅ Y ⊞ X ⊗ Y) :=
  ⟨(α_ X X Y).symm ≪≫ whiskerRightIso e Y ≪≫ biprodWhiskerRightIso (𝟙_ C) X Y ≪≫
    biprod.mapIso (λ_ Y) (Iso.refl _)⟩

/-- The mirror of `square_tensor`. -/
theorem tensor_square (e : X ⊗ X ≅ 𝟙_ C ⊞ X) (Y : C) :
    Nonempty ((Y ⊗ X) ⊗ X ≅ Y ⊞ Y ⊗ X) :=
  ⟨α_ Y X X ≪≫ whiskerLeftIso Y e ≪≫ whiskerLeftBiprodIso Y (𝟙_ C) X ≪≫
    biprod.mapIso (ρ_ Y) (Iso.refl _)⟩

/-- `X (X Y X) ≅ Y X ⊞ X Y X`. -/
theorem square_tensor_three (e : X ⊗ X ≅ 𝟙_ C ⊞ X) (Y : C) :
    Nonempty (X ⊗ ((X ⊗ Y) ⊗ X) ≅ Y ⊗ X ⊞ (X ⊗ Y) ⊗ X) := by
  obtain ⟨i⟩ := square_tensor e Y
  exact ⟨(α_ X (X ⊗ Y) X).symm ≪≫ whiskerRightIso i X ≪≫ biprodWhiskerRightIso Y (X ⊗ Y) X⟩

/-- `(X Y X) X ≅ X Y ⊞ X Y X`. -/
theorem three_tensor_square (e : X ⊗ X ≅ 𝟙_ C ⊞ X) (Y : C) :
    Nonempty (((X ⊗ Y) ⊗ X) ⊗ X ≅ X ⊗ Y ⊞ (X ⊗ Y) ⊗ X) :=
  tensor_square e (X ⊗ Y)

variable {G T S : C} {K : ObjectProperty C}

omit [MonoidalPreadditive C] in
/-- The six objects are members. -/
theorem prop_family (hK : K.IsFrobeniusClass k G) (hT : K T) (hS : K S) :
    ∀ i, K (family T S i) :=
  fun i => match i with
  | 0 => hK.prop_unit
  | 1 => hK.prop_tensor (hK.prop_tensor hT hS) hT
  | 2 => hT
  | 3 => hK.prop_tensor hT hS
  | 4 => hK.prop_tensor hS hT
  | 5 => hS

namespace Rules

variable (h : Rules G T S)

include h

/-- `T R ≅ S T ⊞ R` and `R T ≅ T S ⊞ R` for `R = T S T`, and the same for `S`. -/
theorem tensor_middle :
    Nonempty (T ⊗ ((T ⊗ S) ⊗ T) ≅ S ⊗ T ⊞ (T ⊗ S) ⊗ T) ∧
    Nonempty (S ⊗ ((T ⊗ S) ⊗ T) ≅ T ⊗ S ⊞ (T ⊗ S) ⊗ T) ∧
    Nonempty (((T ⊗ S) ⊗ T) ⊗ T ≅ T ⊗ S ⊞ (T ⊗ S) ⊗ T) ∧
    Nonempty (((T ⊗ S) ⊗ T) ⊗ S ≅ S ⊗ T ⊞ (T ⊗ S) ⊗ T) := by
  obtain ⟨eT⟩ := h.sqT
  obtain ⟨eS⟩ := h.sqS
  obtain ⟨b⟩ := h.braid
  obtain ⟨i₁⟩ := square_tensor_three eT S
  obtain ⟨i₂⟩ := square_tensor_three eS T
  obtain ⟨i₃⟩ := three_tensor_square eT S
  obtain ⟨i₄⟩ := three_tensor_square eS T
  exact ⟨⟨i₁⟩, ⟨whiskerLeftIso S b ≪≫ i₂ ≪≫ biprod.mapIso (Iso.refl _) b.symm⟩, ⟨i₃⟩,
    ⟨whiskerRightIso b S ≪≫ i₄ ≪≫ biprod.mapIso (Iso.refl _) b.symm⟩⟩

/-- The products of `T S` and `S T` with `R` on the two sides. -/
theorem tensor_pairs :
    Nonempty ((T ⊗ S) ⊗ ((T ⊗ S) ⊗ T) ≅ (S ⊞ T ⊗ S) ⊞ (S ⊗ T ⊞ (T ⊗ S) ⊗ T)) ∧
    Nonempty ((S ⊗ T) ⊗ ((T ⊗ S) ⊗ T) ≅ (T ⊞ S ⊗ T) ⊞ (T ⊗ S ⊞ (T ⊗ S) ⊗ T)) ∧
    Nonempty (((T ⊗ S) ⊗ T) ⊗ (T ⊗ S) ≅ (T ⊞ T ⊗ S) ⊞ (S ⊗ T ⊞ (T ⊗ S) ⊗ T)) ∧
    Nonempty (((T ⊗ S) ⊗ T) ⊗ (S ⊗ T) ≅ (S ⊞ S ⊗ T) ⊞ (T ⊗ S ⊞ (T ⊗ S) ⊗ T)) := by
  obtain ⟨eT⟩ := h.sqT
  obtain ⟨eS⟩ := h.sqS
  obtain ⟨⟨tR⟩, ⟨sR⟩, ⟨Rt⟩, ⟨Rs⟩⟩ := h.tensor_middle
  obtain ⟨tts⟩ := square_tensor eT S
  obtain ⟨sst⟩ := square_tensor eS T
  obtain ⟨tss⟩ := tensor_square eS T
  obtain ⟨stt⟩ := tensor_square eT S
  exact ⟨⟨α_ T S _ ≪≫ whiskerLeftIso T sR ≪≫ whiskerLeftBiprodIso T _ _ ≪≫
      biprod.mapIso tts tR⟩,
    ⟨α_ S T _ ≪≫ whiskerLeftIso S tR ≪≫ whiskerLeftBiprodIso S _ _ ≪≫ biprod.mapIso sst sR⟩,
    ⟨(α_ _ T S).symm ≪≫ whiskerRightIso Rt S ≪≫ biprodWhiskerRightIso _ _ S ≪≫
      biprod.mapIso tss Rs⟩,
    ⟨(α_ _ S T).symm ≪≫ whiskerRightIso Rs T ≪≫ biprodWhiskerRightIso _ _ T ≪≫
      biprod.mapIso stt Rt⟩⟩

/-- `R R ≅ 𝟙 ⊞ T ⊞ R ⊞ S ⊞ T S ⊞ S T ⊞ R` for `R = T S T`. -/
theorem middle_sq :
    Nonempty (((T ⊗ S) ⊗ T) ⊗ ((T ⊗ S) ⊗ T) ≅
      ((𝟙_ C ⊞ T) ⊞ (T ⊗ S) ⊗ T) ⊞ ((S ⊞ T ⊗ S) ⊞ (S ⊗ T ⊞ (T ⊗ S) ⊗ T))) := by
  obtain ⟨eT⟩ := h.sqT
  obtain ⟨eS⟩ := h.sqS
  obtain ⟨⟨tR⟩, -, -, -⟩ := h.tensor_middle
  obtain ⟨⟨tsR⟩, -, -, -⟩ := h.tensor_pairs
  obtain ⟨sst⟩ := square_tensor eS T
  exact ⟨α_ (T ⊗ S) T _ ≪≫ whiskerLeftIso (T ⊗ S) tR ≪≫ whiskerLeftBiprodIso _ _ _ ≪≫
    biprod.mapIso (α_ T S _ ≪≫ whiskerLeftIso T sst ≪≫ whiskerLeftBiprodIso T _ _ ≪≫
      biprod.mapIso eT (α_ T S T).symm) tsR⟩

variable (hK : K.IsFrobeniusClass k G) (hT : K T) (hS : K S)

include hK hT hS

/-- The table of the products with the generator on the right. -/
theorem hasMultiplicity_tensor_gen (i : Fin 6) :
    K.HasMultiplicity k (family T S) (rightTable i) (family T S i ⊗ G) := by
  have hs := ObjectProperty.HasMultiplicity.single (k := k) (prop_family hK hT hS)
  have hK' := hK.toIsSchurClass
  obtain ⟨g⟩ := h.gen
  obtain ⟨⟨tR⟩, ⟨sR⟩, -, -⟩ := h.tensor_middle
  obtain ⟨⟨tsR⟩, ⟨stR⟩, -, -⟩ := h.tensor_pairs
  obtain ⟨RR⟩ := h.middle_sq
  have split : ∀ X : C, X ⊗ G ≅ X ⊞ X ⊗ ((T ⊗ S) ⊗ T) := fun X =>
    whiskerLeftIso X g ≪≫ whiskerLeftBiprodIso X _ _ ≪≫ biprod.mapIso (ρ_ X) (Iso.refl _)
  have fin : ∀ {n : Fin 6 → ℕ} {Z Z' : C}, K.HasMultiplicity k (family T S) n Z →
      (Z' ≅ Z) → n = rightTable i → K.HasMultiplicity k (family T S) (rightTable i) Z' :=
    fun hZ e hn => hn ▸ hZ.of_iso hK' e.symm
  match i with
  | 0 =>
    exact fin ((hs 0).biprod hK' (hs 1)) (split _ ≪≫ biprod.mapIso (Iso.refl _) (λ_ _))
      (by decide)
  | 1 =>
    exact fin ((hs 1).biprod hK' ((((hs 0).biprod hK' (hs 2)).biprod hK' (hs 1)).biprod hK'
      (((hs 5).biprod hK' (hs 3)).biprod hK' ((hs 4).biprod hK' (hs 1)))))
      (split _ ≪≫ biprod.mapIso (Iso.refl _) RR) (by decide)
  | 2 =>
    exact fin ((hs 2).biprod hK' ((hs 4).biprod hK' (hs 1)))
      (split _ ≪≫ biprod.mapIso (Iso.refl _) tR) (by decide)
  | 3 =>
    exact fin ((hs 3).biprod hK' (((hs 5).biprod hK' (hs 3)).biprod hK'
      ((hs 4).biprod hK' (hs 1)))) (split _ ≪≫ biprod.mapIso (Iso.refl _) tsR) (by decide)
  | 4 =>
    exact fin ((hs 4).biprod hK' (((hs 2).biprod hK' (hs 4)).biprod hK'
      ((hs 3).biprod hK' (hs 1)))) (split _ ≪≫ biprod.mapIso (Iso.refl _) stR) (by decide)
  | 5 =>
    exact fin ((hs 5).biprod hK' ((hs 3).biprod hK' (hs 1)))
      (split _ ≪≫ biprod.mapIso (Iso.refl _) sR) (by decide)

/-- The table of the products with the generator on the left. -/
theorem hasMultiplicity_gen_tensor (i : Fin 6) :
    K.HasMultiplicity k (family T S) (fun j => rightTable (swap i) (swap j))
      (G ⊗ family T S i) := by
  have hs := ObjectProperty.HasMultiplicity.single (k := k) (prop_family hK hT hS)
  have hK' := hK.toIsSchurClass
  obtain ⟨g⟩ := h.gen
  obtain ⟨-, -, ⟨Rt⟩, ⟨Rs⟩⟩ := h.tensor_middle
  obtain ⟨-, -, ⟨Rts⟩, ⟨Rst⟩⟩ := h.tensor_pairs
  obtain ⟨RR⟩ := h.middle_sq
  have split : ∀ X : C, G ⊗ X ≅ X ⊞ ((T ⊗ S) ⊗ T) ⊗ X := fun X =>
    whiskerRightIso g X ≪≫ biprodWhiskerRightIso _ _ X ≪≫ biprod.mapIso (λ_ X) (Iso.refl _)
  have fin : ∀ {n : Fin 6 → ℕ} {Z Z' : C}, K.HasMultiplicity k (family T S) n Z →
      (Z' ≅ Z) → n = (fun j => rightTable (swap i) (swap j)) →
      K.HasMultiplicity k (family T S) (fun j => rightTable (swap i) (swap j)) Z' :=
    fun hZ e hn => hn ▸ hZ.of_iso hK' e.symm
  match i with
  | 0 =>
    exact fin ((hs 0).biprod hK' (hs 1)) (split _ ≪≫ biprod.mapIso (Iso.refl _) (ρ_ _))
      (by decide)
  | 1 =>
    exact fin ((hs 1).biprod hK' ((((hs 0).biprod hK' (hs 2)).biprod hK' (hs 1)).biprod hK'
      (((hs 5).biprod hK' (hs 3)).biprod hK' ((hs 4).biprod hK' (hs 1)))))
      (split _ ≪≫ biprod.mapIso (Iso.refl _) RR) (by decide)
  | 2 =>
    exact fin ((hs 2).biprod hK' ((hs 3).biprod hK' (hs 1)))
      (split _ ≪≫ biprod.mapIso (Iso.refl _) Rt) (by decide)
  | 3 =>
    exact fin ((hs 3).biprod hK' (((hs 2).biprod hK' (hs 3)).biprod hK'
      ((hs 4).biprod hK' (hs 1)))) (split _ ≪≫ biprod.mapIso (Iso.refl _) Rts) (by decide)
  | 4 =>
    exact fin ((hs 4).biprod hK' (((hs 5).biprod hK' (hs 4)).biprod hK'
      ((hs 3).biprod hK' (hs 1)))) (split _ ≪≫ biprod.mapIso (Iso.refl _) Rst) (by decide)
  | 5 =>
    exact fin ((hs 5).biprod hK' ((hs 4).biprod hK' (hs 1)))
      (split _ ≪≫ biprod.mapIso (Iso.refl _) Rs) (by decide)

end Rules

end FarTopology.Subfactor.TwoDTwo
