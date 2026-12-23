import Canon.Other.Proofs.Category.ModularExtension.Stacking
import Canon.Other.Proofs.Lemmas.Category.DoubleDual
import Canon.Other.Proofs.Lemmas.Category.Fusion.Tensor
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Canon.Other.Proofs.Lemmas.Category.Pointed.Invertible
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Morphisms after condensing a boson

Let `F` exhibit `P` as the local modules over `𝟙 ⊞ φ`. Then `F φ` is the unit of `P`, and a
morphism `F A ⟶ F B` is uniquely the sum of the image of a morphism `A ⟶ B` and the image of a
morphism `A ⟶ B ⊗ φ` followed by the trivialisation of `F φ`.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ u₁ u₂

section Coordinates

variable {k : Type w} [Field k]
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {P : Type u₂} [Category.{v₂} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  (F : D ⥤ P) [F.Monoidal] [F.Additive] [F.Linear k]

/-- A morphism `A ⟶ B ⊗ φ` followed by a morphism `u` from the image of `φ` to the unit. -/
def condensedTerm {φ : D} (u : F.obj φ ⟶ 𝟙_ P) {A B : D} (y : A ⟶ B ⊗ φ) : F.obj A ⟶ F.obj B :=
  F.map y ≫ δ F B φ ≫ F.obj B ◁ u ≫ (ρ_ (F.obj B)).hom

variable (k) in
/-- The morphism between images given by a pair of morphisms `A ⟶ B` and `A ⟶ B ⊗ φ`. -/
def condensedHom {φ : D} (u : F.obj φ ⟶ 𝟙_ P) (A B : D) :
    (A ⟶ B) × (A ⟶ B ⊗ φ) →ₗ[k] (F.obj A ⟶ F.obj B) :=
  LinearMap.coprod (F.mapLinearMap k)
    { toFun := fun y => condensedTerm F u y
      map_add' := fun y y' => by simp [condensedTerm]
      map_smul' := fun c y => by simp [condensedTerm] }

/-- The value of the map on pairs. -/
@[simp]
theorem condensedHom_apply {φ : D} (u : F.obj φ ⟶ 𝟙_ P) {A B : D} (x : A ⟶ B) (y : A ⟶ B ⊗ φ) :
    condensedHom k F u A B (x, y) = F.map x + condensedTerm F u y :=
  rfl

end Coordinates

section Condensation

variable {k : Type w} [Field k] [IsAlgClosed k]
  {Q : Type u₁} [Category.{v₁} Q] [Abelian Q] [Linear k Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear k Q] [RigidCategory Q] [BraidedCategory Q]
  [IsFusionCategory k Q]
  {P : Type u₂} [Category.{v₂} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] [RigidCategory P] [BraidedCategory P]
  [IsFusionCategory k P] {φ : Q}
  {F : (centralizer (ObjectProperty.singleton φ)).FullSubcategory ⥤ P} [F.Braided] [F.Additive]
  [F.Linear k] (hF : IsCondensation k φ F)

include hF

omit [IsAlgClosed k] in
/-- A condensed object centralizes itself. -/
theorem IsCondensation.centralizer_self : centralizer (ObjectProperty.singleton φ) φ := by
  obtain ⟨-, -, R, -, ⟨e⟩⟩ := hF
  exact (centralizer (ObjectProperty.singleton φ)).prop_of_retract
    ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩ (R.obj (𝟙_ P)).property

omit [IsAlgClosed k] in
/-- A condensed object is simple. -/
theorem IsCondensation.simple : Simple φ := by
  have := simple_unit k (C := Q)
  have := (show IsInvertibleObject φ from ⟨φ, hF.1, hF.1⟩).simple_tensor_right (𝟙_ Q)
  exact Simple.of_iso (λ_ φ).symm

omit [IsAlgClosed k] in
/-- The morphisms from an image to the unit, and a trivialisation of the condensed object. -/
theorem IsCondensation.exists_hom_unit (h : centralizer (ObjectProperty.singleton φ) φ) :
    ∃ u : F.obj ⟨φ, h⟩ ⟶ 𝟙_ P, u ≠ 0 ∧
      ∀ Z, Function.Bijective fun p : (Z ⟶ 𝟙_ _) × (Z ⟶ ⟨φ, h⟩) =>
        F.map p.1 ≫ η F + F.map p.2 ≫ u := by
  have := hF.simple
  have := simple_unit k (C := Q)
  have : HasScalarEnd_o k (𝟙_ P) :=
    HasScalarEnd_o.of_finrank k (IsFusionCategory.finrank_end_unit (k := k) (C := P))
  obtain ⟨-, -, R, ⟨adj⟩, ⟨e⟩⟩ := hF
  let w : 𝟙_ _ ⟶ R.obj (𝟙_ P) :=
    ObjectProperty.homMk (biprod.inl ≫ e.inv : 𝟙_ Q ⟶ (R.obj (𝟙_ P)).obj)
  let v : (⟨φ, h⟩ : (centralizer (ObjectProperty.singleton φ)).FullSubcategory) ⟶ R.obj (𝟙_ P) :=
    ObjectProperty.homMk (biprod.inr ≫ e.inv : φ ⟶ (R.obj (𝟙_ P)).obj)
  let w' : F.obj (𝟙_ _) ⟶ 𝟙_ P := (adj.homEquiv _ _).symm w
  let c : k := endScalar k (ε F ≫ w')
  have hw' : w' = c • η F := by
    calc w' = η F ≫ (ε F ≫ w') := (Functor.Monoidal.η_ε_assoc F w').symm
      _ = η F ≫ (c • 𝟙 (𝟙_ P)) := by rw [endScalar_smul_id (k := k)]
      _ = c • η F := by simp
  have hzero : ∀ {A : (centralizer (ObjectProperty.singleton φ)).FullSubcategory} {Y : P},
      (adj.homEquiv A Y).symm 0 = 0 := fun {A Y} => by
    simp [Adjunction.homEquiv_counit]
  have hc : c ≠ 0 := fun hc => by
    have h0 : w = 0 := (adj.homEquiv _ _).symm.injective <| by
      rw [show (adj.homEquiv _ _).symm w = w' from rfl, hw', hc, zero_smul, hzero]
    refine id_nonzero (𝟙_ Q) ?_
    have h1 := congrArg (fun t => t.hom ≫ e.hom ≫ biprod.fst) h0
    simpa [w] using h1
  refine ⟨(adj.homEquiv _ _).symm v, fun h0 => id_nonzero φ ?_, fun Z => ?_⟩
  · have hv : v = 0 := (adj.homEquiv _ _).symm.injective (h0.trans hzero.symm)
    have h1 := congrArg (fun t => t.hom ≫ e.hom ≫ biprod.snd) hv
    simpa [v] using h1
  · have key : ∀ (x : Z ⟶ 𝟙_ _) (y : Z ⟶ ⟨φ, h⟩),
        adj.homEquiv _ _ (F.map x ≫ η F + F.map y ≫ (adj.homEquiv _ _).symm v) =
          c⁻¹ • (x ≫ w) + y ≫ v := fun x y => by
      refine ((Equiv.eq_symm_apply _).1 ?_)
      have hw : F.map w ≫ adj.counit.app (𝟙_ P) = c • η F :=
        (adj.homEquiv_counit _ _ w).symm.trans hw'
      simp only [Adjunction.homEquiv_counit, Functor.map_add, Functor.map_smul, F.map_comp,
        Preadditive.add_comp, Linear.smul_comp, Category.assoc, hw, Linear.comp_smul, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
    refine ⟨fun p q hpq => ?_, fun g => ?_⟩
    · obtain ⟨x, y⟩ := p
      obtain ⟨x', y'⟩ := q
      have h1 := congrArg (adj.homEquiv _ _) hpq
      rw [key, key] at h1
      have hx := congrArg (fun t => t.hom ≫ e.hom ≫ biprod.fst) h1
      have hy := congrArg (fun t => t.hom ≫ e.hom ≫ biprod.snd) h1
      refine Prod.ext (ObjectProperty.hom_ext _ ?_) (ObjectProperty.hom_ext _ ?_)
      · change (c⁻¹ • (x.hom ≫ biprod.inl ≫ e.inv) + y.hom ≫ biprod.inr ≫ e.inv) ≫ _ =
          (c⁻¹ • (x'.hom ≫ biprod.inl ≫ e.inv) + y'.hom ≫ biprod.inr ≫ e.inv) ≫ _ at hx
        simpa [smul_right_inj (inv_ne_zero hc)] using hx
      · change (c⁻¹ • (x.hom ≫ biprod.inl ≫ e.inv) + y.hom ≫ biprod.inr ≫ e.inv) ≫ _ =
          (c⁻¹ • (x'.hom ≫ biprod.inl ≫ e.inv) + y'.hom ≫ biprod.inr ≫ e.inv) ≫ _ at hy
        simpa using hy
    · refine ⟨(c • ObjectProperty.homMk ((adj.homEquiv _ _ g).hom ≫ e.hom ≫ biprod.fst :
          Z.obj ⟶ 𝟙_ Q),
        ObjectProperty.homMk ((adj.homEquiv _ _ g).hom ≫ e.hom ≫ biprod.snd : Z.obj ⟶ φ)), ?_⟩
      refine (adj.homEquiv _ _).injective ((key _ _).trans (ObjectProperty.hom_ext _ ?_))
      rw [Linear.smul_comp, smul_smul, inv_mul_cancel₀ hc, one_smul]
      change ((adj.homEquiv _ _ g).hom ≫ e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv +
        ((adj.homEquiv _ _ g).hom ≫ e.hom ≫ biprod.snd) ≫ biprod.inr ≫ e.inv = _
      simp only [Category.assoc, ← Preadditive.comp_add]
      rw [← Category.assoc biprod.fst, ← Category.assoc biprod.snd, ← Preadditive.add_comp,
        biprod.total]
      simp

/-- The condensed object can be trivialised compatibly with a given `φ ⊗ φ ≅ 𝟙`, and then pairs
of morphisms `A ⟶ B` and `A ⟶ B ⊗ φ` give exactly the morphisms between the images. -/
theorem IsCondensation.exists_trivialisation (h : centralizer (ObjectProperty.singleton φ) φ)
    (e : (⟨φ, h⟩ : (centralizer (ObjectProperty.singleton φ)).FullSubcategory) ⊗ ⟨φ, h⟩ ≅ 𝟙_ _) :
    ∃ u : F.obj ⟨φ, h⟩ ⟶ 𝟙_ P, IsIso u ∧
      δ F _ _ ≫ (u ⊗ₘ u) ≫ (λ_ (𝟙_ P)).hom = F.map e.hom ≫ η F ∧
      ∀ A B, Function.Bijective (condensedHom k F u A B) := by
  let D := (centralizer (ObjectProperty.singleton φ)).FullSubcategory
  let φ' : D := ⟨φ, h⟩
  have : Simple (𝟙_ P) := simple_unit k
  have : HasScalarEnd_o k (𝟙_ P) :=
    HasScalarEnd_o.of_finrank k (IsFusionCategory.finrank_end_unit (k := k) (C := P))
  have eP : F.obj φ' ⊗ F.obj φ' ≅ 𝟙_ P :=
    Functor.Monoidal.μIso F φ' φ' ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm
  have : Simple (F.obj φ') := by
    have := (show IsInvertibleObject (F.obj φ') from
      ⟨_, ⟨eP⟩, ⟨eP⟩⟩).simple_tensor_right (𝟙_ P)
    exact Simple.of_iso (λ_ (F.obj φ')).symm
  obtain ⟨u₀, hu₀, hbij⟩ := hF.exists_hom_unit h
  have : IsIso u₀ := isIso_of_hom_simple hu₀
  let a : F.obj (φ' ⊗ φ') ⟶ 𝟙_ P := δ F _ _ ≫ (u₀ ⊗ₘ u₀) ≫ (λ_ (𝟙_ P)).hom
  let b : F.obj (φ' ⊗ φ') ⟶ 𝟙_ P := F.map e.hom ≫ η F
  let c : k := endScalar k (inv a ≫ b)
  have hab : b = c • a := by
    calc b = a ≫ inv a ≫ b := (IsIso.hom_inv_id_assoc a b).symm
      _ = a ≫ (c • 𝟙 (𝟙_ P)) := by rw [endScalar_smul_id (k := k)]
      _ = c • a := by simp
  have hc : c ≠ 0 := fun hc => by
    rw [hc, zero_smul] at hab
    refine id_nonzero (𝟙_ P) ?_
    rw [← IsIso.inv_hom_id b]
    simp [hab]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
  have ht0 : t ≠ 0 := fun h0 => hc (by rw [← ht, h0]; simp)
  refine ⟨t • u₀, isIso_of_hom_simple (smul_ne_zero ht0 hu₀), ?_, fun A B => ?_⟩
  · change _ = b
    rw [hab, ← ht, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp,
      Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, ← tensorHom_def, pow_two]
  · have : ExactPairing ((centralizer _).ι.obj B)
        ((centralizer _).ι.obj (⟨B.objᘁ, centralizer_rightDual _ B.property⟩ : D)) :=
      inferInstanceAs (ExactPairing B.obj B.objᘁ)
    let B' : D := ⟨B.objᘁ, centralizer_rightDual _ B.property⟩
    let pB : ExactPairing B B' :=
      ExactPairing.ofFullyFaithful (centralizer (ObjectProperty.singleton φ)).ι B B'
    let pFB := mapExactPairing F B B'
    let T : (F.obj A ⟶ F.obj B) → (F.obj (B' ⊗ A) ⟶ 𝟙_ P) := fun g =>
      δ F B' A ≫ (tensorLeftHomEquiv _ (F.obj B) (F.obj B') (𝟙_ P)).symm (g ≫ (ρ_ _).inv)
    have hT : Function.Injective T := fun g g' hg =>
      (cancel_mono (ρ_ _).inv).1 ((Equiv.injective _) ((cancel_epi (δ F B' A)).1 hg))
    let S₁ : (A ⟶ B) → (B' ⊗ A ⟶ 𝟙_ D) := fun x =>
      (tensorLeftHomEquiv A B B' (𝟙_ D)).symm (x ≫ (ρ_ B).inv)
    let S₂ : (A ⟶ B ⊗ φ') → (B' ⊗ A ⟶ φ') := (tensorLeftHomEquiv A B B' φ').symm
    have hev : ε_ (F.obj B) (F.obj B') = μ F B' B ≫ F.map (ε_ B B') ≫ η F := rfl
    have hTS : ∀ (x : A ⟶ B) (y : A ⟶ B ⊗ φ'),
        T (condensedHom k F (t • u₀) A B (x, y)) =
          F.map (S₁ x) ≫ η F + F.map (S₂ y) ≫ (t • u₀) := by
      intro x y
      have hsymm : ∀ {W : P} (g : F.obj A ⟶ F.obj B ⊗ W),
          (tensorLeftHomEquiv _ (F.obj B) (F.obj B') W).symm g =
            F.obj B' ◁ g ≫ (α_ _ _ _).inv ≫ ε_ (F.obj B) (F.obj B') ▷ W ≫ (λ_ W).hom :=
        fun _ => rfl
      simp only [condensedHom_apply, T, Preadditive.add_comp, hsymm,
          MonoidalPreadditive.whiskerLeft_add,
        Preadditive.comp_add]
      congr 1
      · have : S₁ x = B' ◁ x ≫ ε_ B B' := by
          change B' ◁ (x ≫ (ρ_ B).inv) ≫ (α_ _ _ _).inv ≫ ε_ B B' ▷ 𝟙_ D ≫ (λ_ _).hom = _
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_rightUnitor_inv,
            Category.assoc, Iso.hom_inv_id_assoc, unitors_equal, rightUnitor_naturality,
            Iso.inv_hom_id_assoc]
        rw [this, hev, F.map_comp, Functor.Monoidal.map_whiskerLeft,
          MonoidalCategory.whiskerLeft_comp, Category.assoc (F.obj B' ◁ F.map x),
          whiskerLeft_rightUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc, unitors_equal,
          rightUnitor_naturality, Iso.inv_hom_id_assoc]
        simp only [Category.assoc]
      · have : S₂ y = B' ◁ y ≫ (α_ _ _ _).inv ≫ ε_ B B' ▷ φ' ≫ (λ_ φ').hom := rfl
        rw [this]
        simp only [F.map_comp, Functor.Monoidal.map_whiskerLeft,
          Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
          Functor.Monoidal.map_leftUnitor, condensedTerm, hev, comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc]
        congr 2
        rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
          ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc, unitors_equal,
          whiskerLeft_hom_inv_assoc]
    have hS : Function.Bijective fun p : (A ⟶ B) × (A ⟶ B ⊗ φ') => (S₁ p.1, S₂ p.2) := by
      refine Function.Bijective.prodMap (f := S₁) (g := S₂) ?_ (Equiv.bijective _)
      exact (Equiv.bijective _).comp
        ⟨fun x x' hx => (cancel_mono (ρ_ B).inv).1 hx, fun z =>
            ⟨z ≫ (ρ_ B).hom, by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩⟩
    have hbij' : Function.Bijective fun p : (B' ⊗ A ⟶ 𝟙_ D) × (B' ⊗ A ⟶ φ') =>
        F.map p.1 ≫ η F + F.map p.2 ≫ (t • u₀) := by
      have h2 : Function.Bijective fun p : (B' ⊗ A ⟶ 𝟙_ D) × (B' ⊗ A ⟶ φ') => (p.1, t • p.2) :=
        Function.Bijective.prodMap (f := id) Function.bijective_id
          ⟨fun _ _ h => smul_right_injective _ ht0 h, fun z => ⟨t⁻¹ • z, smul_inv_smul₀ ht0 z⟩⟩
      have := (hbij (B' ⊗ A)).comp h2
      simpa [Function.comp_def] using this
    constructor
    · intro p q hpq
      refine hS.1 (hbij'.1 ?_)
      simp only [← hTS]
      exact congrArg T hpq
    · intro g
      obtain ⟨p, hp⟩ := (hbij'.comp hS).2 (T g)
      exact ⟨p, hT ((hTS _ _).trans hp)⟩

end Condensation

end Canon
