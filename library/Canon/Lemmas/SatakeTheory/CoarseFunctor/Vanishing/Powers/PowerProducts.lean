import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.HookPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.NegativeMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.SymExact

/-!
# Products of symmetric or exterior powers

The symmetric and the exterior powers of an object of a symmetric monoidal category are summands of
its tensor powers.  So they have natural products and coproducts, and a power is a summand of the
product of two smaller ones.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.charPow.mul`, `SatakeTheory.CoarseFunctor.charPow.comul`: products and
  coproducts.
* `SatakeTheory.CoarseFunctor.charPow.comul_mul`: their composite is the identity.
* `SatakeTheory.CoarseFunctor.DiesOnPower`: maps from symmetric or exterior powers that die.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated Equiv

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Products

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Products of powers of a morphism. -/
@[reassoc]
theorem tensorPowMap_tensorPowMul {X Y : D} (f : X ⟶ Y) (a b : ℕ) :
    (tensorPowMap f a ⊗ₘ tensorPowMap f b) ≫ (tensorPowMul Y a b).hom =
      (tensorPowMul X a b).hom ≫ tensorPowMap f (b + a) := by
  induction a with
  | zero =>
    change (𝟙 (𝟙_ D) ⊗ₘ tensorPowMap f b) ≫ (λ_ _).hom = (λ_ _).hom ≫ tensorPowMap f b
    simp
  | succ a ih =>
    change ((f ⊗ₘ tensorPowMap f a) ⊗ₘ tensorPowMap f b) ≫ (α_ _ _ _).hom ≫
        Y ◁ (tensorPowMul Y a b).hom =
      ((α_ _ _ _).hom ≫ X ◁ (tensorPowMul X a b).hom) ≫ (f ⊗ₘ tensorPowMap f (b + a))
    rw [associator_naturality_assoc, Category.assoc, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih, Category.comp_id, Category.id_comp]

variable [SymmetricCategory D] [Preadditive D]

/-- Permutations act by a character on a map if the transpositions of neighbours do. -/
theorem permPow_comp_eq_of_genNat (χ : ℤˣ →* ℤˣ) (X : D) {a : ℕ} (F : D ⥤ D) [F.Additive] {Y : D}
    {f : F.obj (tensorPow X a) ⟶ Y}
    (h : ∀ i, i + 1 < a → F.map (genNat X a i) ≫ f = ((χ (-1) : ℤˣ) : ℤ) • f) (σ : Perm (Fin a)) :
    F.map (permPow X a σ).hom ≫ f = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • f := by
  have h₁ : F.map (permPow X a 1).hom ≫ f = ((χ (Perm.sign (1 : Perm (Fin a))) : ℤˣ) : ℤ) • f := by
    rw [map_one, map_one, map_one, Units.val_one, one_smul]
    exact (congrArg (· ≫ f) (F.map_id _)).trans (Category.id_comp f)
  obtain _ | a := a
  · rwa [Subsingleton.elim σ 1]
  induction σ using perm_induction with
  | swap i =>
    rw [permPow_swap_castSucc, Perm.sign_swap (by simp [Fin.ext_iff]), ← genNat_eq_gen]
    exact h i (Nat.succ_lt_succ i.2)
  | one => exact h₁
  | mul σ τ hσ hτ =>
    have h : (permPow X (a + 1) (σ * τ)).hom =
        (permPow X (a + 1) τ).hom ≫ (permPow X (a + 1) σ).hom := by
      rw [map_mul]
      rfl
    rw [h, F.map_comp, Category.assoc, hσ, Preadditive.comp_zsmul, hτ, smul_smul, map_mul, map_mul,
      Units.val_mul]

variable [Linear ℚ D] [IsIdempotentComplete D] (χ : ℤˣ →* ℤˣ) (X : D) (a b : ℕ)

/-- Products of symmetric or exterior powers. -/
def charPow.mul : charPow χ X a ⊗ charPow χ X b ⟶ charPow χ X (b + a) :=
  (charPow.ι χ X a ⊗ₘ charPow.ι χ X b) ≫ (tensorPowMul X a b).hom ≫ charPow.π χ X (b + a)

/-- Coproducts of symmetric or exterior powers. -/
def charPow.comul : charPow χ X (b + a) ⟶ charPow χ X a ⊗ charPow χ X b :=
  charPow.ι χ X (b + a) ≫ (tensorPowMul X a b).inv ≫ (charPow.π χ X a ⊗ₘ charPow.π χ X b)

variable [MonoidalPreadditive D]

@[reassoc]
theorem charPow.π_mul : (charPow.π χ X a ⊗ₘ charPow.π χ X b) ≫ charPow.mul χ X a b =
    (tensorPowMul X a b).hom ≫ charPow.π χ X (b + a) := by
  have h₁ : tensorPow X a ◁ average χ X b ≫ (tensorPowMul X a b).hom ≫ charPow.π χ X (b + a) =
      (tensorPowMul X a b).hom ≫ charPow.π χ X (b + a) := by
    refine map_average_comp χ (tensorLeft (tensorPow X a))
      (permPow_comp_eq_of_genNat χ X _ fun i hi => ?_)
    have h := tensorPowMul_conj_whiskerLeft_placeNat X (β_ X X).hom b i a
    rw [← genNat_eq_placeNat, ← genNat_eq_placeNat, Iso.inv_comp_eq] at h
    change tensorPow X a ◁ genNat X b i ≫ _ = _
    rw [← Category.assoc, h, Category.assoc, genNat_comp_π _ (by omega), Preadditive.comp_zsmul]
  have h₂ : average χ X a ▷ tensorPow X b ≫ (tensorPowMul X a b).hom ≫ charPow.π χ X (b + a) =
      (tensorPowMul X a b).hom ≫ charPow.π χ X (b + a) := by
    refine map_average_comp χ (tensorRight (tensorPow X b))
      (permPow_comp_eq_of_genNat χ X _ fun i hi => ?_)
    have h := tensorPowMul_conj_whiskerRight_placeNat X (β_ X X).hom b a i hi
    rw [← genNat_eq_placeNat, ← genNat_eq_placeNat, Iso.inv_comp_eq] at h
    change genNat X a i ▷ tensorPow X b ≫ _ = _
    rw [← Category.assoc, h, Category.assoc, genNat_comp_π _ (by omega), Preadditive.comp_zsmul]
  rw [charPow.mul, tensorHom_comp_tensorHom_assoc, charPow.π_ι, charPow.π_ι, tensorHom_def,
    Category.assoc, h₁, h₂]

@[reassoc (attr := simp)]
theorem charPow.comul_mul : charPow.comul χ X a b ≫ charPow.mul χ X a b = 𝟙 _ := by
  rw [charPow.comul, Category.assoc, Category.assoc, charPow.π_mul, Iso.inv_hom_id_assoc,
    charPow.ι_π]

variable {X} {Y : D} (f : X ⟶ Y)

omit [MonoidalPreadditive D] in
@[reassoc]
theorem charPowMap_ι (n : ℕ) :
    charPowMap χ f n ≫ charPow.ι χ Y n = charPow.ι χ X n ≫ tensorPowMap f n := by
  rw [charPowMap, Category.assoc, Category.assoc, charPow.π_ι, ← average_naturality,
    ← charPow.π_ι, ← Category.assoc, ← Category.assoc, charPow.ι_π, Category.id_comp]

omit [MonoidalPreadditive D] in
@[reassoc]
theorem charPow.comul_naturality : charPowMap χ f (b + a) ≫ charPow.comul χ Y a b =
    charPow.comul χ X a b ≫ (charPowMap χ f a ⊗ₘ charPowMap χ f b) := by
  have h : tensorPowMap f (b + a) ≫ (tensorPowMul Y a b).inv =
      (tensorPowMul X a b).inv ≫ (tensorPowMap f a ⊗ₘ tensorPowMap f b) := by
    rw [Iso.comp_inv_eq, Category.assoc, tensorPowMap_tensorPowMul, Iso.inv_hom_id_assoc]
  rw [charPow.comul, charPowMap_ι_assoc, reassoc_of% h, tensorHom_comp_tensorHom, ← π_charPowMap,
    ← π_charPowMap, charPow.comul, Category.assoc, Category.assoc, tensorHom_comp_tensorHom]

end Products

/-- The maps from a symmetric or exterior power of `B` to the objects of a class die on the tensor
power of `T`. -/
def DiesOnPower {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]
    [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D] (P : ObjectProperty D)
    (χ : ℤˣ →* ℤˣ) {T B : D} (τ : T ⟶ B) (n : ℕ) : Prop :=
  ∀ N, P N → ∀ f : charPow χ B n ⟶ N, tensorPowMap τ n ≫ charPow.π χ B n ≫ f = 0

namespace BuiltFrom

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]
  {κ : Type*} {C : κ → D}

/-- Products of built objects are built. -/
theorem tensor_built {X Y : D} (hX : BuiltFrom C X) (hY : BuiltFrom C Y) :
    BuiltFrom C (X ⊗ Y) := by
  induction hX with
  | unit => exact .retract (.ofIso (λ_ Y)) hY
  | tensor a _ ih => exact .retract (.ofIso (α_ _ _ _)) (.tensor a ih)
  | retract r _ ih => exact .retract (r.map (tensorRight Y)) ih
  | extension hT _ _ ih₁ ih₃ =>
    exact .extension ((tensorRight Y).map_distinguished _ hT) ih₁ ih₃

omit [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated] in
theorem tensorPow_built (a : κ) (n : ℕ) : BuiltFrom C (tensorPow (C a) n) := by
  induction n with
  | zero => exact .unit
  | succ n ih => exact .tensor a ih

omit [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated] in
theorem charPow_built [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D]
    (χ : ℤˣ →* ℤˣ) (a : κ) (n : ℕ) : BuiltFrom C (charPow χ (C a) n) :=
  .retract ⟨charPow.ι χ _ n, charPow.π χ _ n, charPow.ι_π χ _ n⟩ (tensorPow_built a n)

end BuiltFrom

end SatakeTheory.CoarseFunctor

end
