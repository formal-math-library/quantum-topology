import Canon.Other.Proofs.Category.Modular.DeligneProduct
import Canon.Other.Proofs.Category.ModularExtension.Stacking
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.RepresentedComparison
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.RepresentedEtale
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.PairHom
import Canon.Other.Proofs.Lemmas.Category.Modular.MapTwist
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.Reversed

/-!
# The Lagrangian algebra of the tensor product inside a Deligne product

Let `K₁ : B ⥤ C₁` and `K₂ : B ⥤ C₂` be fully faithful braided functors and `G` exhibit `Q` as
`C₁ ⊠ C₂ʳᵉᵛ`. The functionals `a ⊗ c ⟶ 𝟙` on the pairs `K₁ a ⊠ K₂ c` are represented by the sum
of `K₁ b ⊠ K₂ bᘁ` over the simple objects `b` of `B`. In positive dimensions this is a connected
commutative separable algebra with trivial twist, over which `K₁ a ⊠ 𝟙` and `𝟙 ⊠ K₂ a` give
monoidally isomorphic free modules.

## Main statements

* `Canon.TensorAlgebra.exists_representation`
* `Canon.TensorAlgebra.isCommMonObj_and_separable`
* `Canon.TensorAlgebra.exists_free_natIso`
-/

open CategoryTheory MonoidalCategory Limits ExactPairing
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

namespace Canon

universe v v₁ v₂ v₃ u u₁ u₂ u₃

section Factor

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D]
  [MonoidalCategory D]

/-- The inclusion `Y ↦ (𝟙, Y)` of the second factor in a product of monoidal categories. -/
def secondFactor : D ⥤ C × D :=
  ((Functor.const D).obj (𝟙_ C)).prod' (𝟭 D)

instance : (secondFactor C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso X Y := Iso.prod (λ_ (𝟙_ C)) (Iso.refl (X ⊗ Y))
      μIso_hom_natural_left _ _ := by ext <;> simp [secondFactor]
      μIso_hom_natural_right _ _ := by ext <;> simp [secondFactor]
      associativity _ _ _ := by ext <;> simp [secondFactor, unitors_equal]
      left_unitality _ := by ext <;> simp [secondFactor, unitors_equal]
      right_unitality _ := by ext <;> simp [secondFactor, unitors_equal] }

end Factor

namespace Reversed

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C]

/-- A functor into `C`, read into the copy with the reverse braiding. -/
def lift (K : B ⥤ C) : B ⥤ Reversed C := K

instance (K : B ⥤ C) [K.Monoidal] : (lift K).Monoidal := inferInstanceAs K.Monoidal

instance (K : B ⥤ C) [K.Full] : (lift K).Full := inferInstanceAs K.Full

instance (K : B ⥤ C) [K.Faithful] : (lift K).Faithful := inferInstanceAs K.Faithful

instance [Abelian B] [Abelian C] (K : B ⥤ C) [K.Additive] : (lift K).Additive :=
  inferInstanceAs K.Additive

instance [Abelian B] [Abelian C] [Linear ℂ B] [Linear ℂ C] (K : B ⥤ C) [K.Linear ℂ] :
    (lift K).Linear ℂ :=
  inferInstanceAs (K.Linear ℂ)

end Reversed

/-- The tensor product functor of a braided category, monoidal by the inverse braiding: it is
central on `B` times the reverse of `B`. -/
def centralTensor (B : Type u) [Category.{v} B] [MonoidalCategory B] : B × B ⥤ B :=
  tensor B

namespace TensorAlgebra

section Central

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

instance : (centralTensor B).Monoidal :=
  @tensorMonoidal B _ _ (reverseBraidedCategory B)

/-- The crossing of pairs in `B` times the reverse of `B`. -/
def pairBraiding (x y : B × B) : x ⊗ y ⟶ y ⊗ x :=
  Prod.mkHom (β_ x.1 y.1).hom (β_ y.2 x.2).inv

/-- The half-braiding of the tensor product of a pair. -/
def halfBraiding (x : B × B) (Z : B) : (x.1 ⊗ x.2) ⊗ Z ⟶ Z ⊗ (x.1 ⊗ x.2) :=
  (α_ x.1 x.2 Z).hom ≫ x.1 ◁ (β_ Z x.2).inv ≫ (α_ x.1 Z x.2).inv ≫ (β_ x.1 Z).hom ▷ x.2 ≫
    (α_ Z x.1 x.2).hom

/-- The half-braiding is natural. -/
theorem halfBraiding_naturality (x : B × B) {Z Z' : B} (f : Z ⟶ Z') :
    (x.1 ⊗ x.2) ◁ f ≫ halfBraiding x Z' = halfBraiding x Z ≫ f ▷ (x.1 ⊗ x.2) := by
  simp only [halfBraiding]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    BraidedCategory.braiding_inv_naturality_right, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc, Category.assoc,
    associator_naturality_left]
  simp

/-- The half-braiding with the unit is trivial. -/
theorem halfBraiding_unit (x : B × B) :
    halfBraiding x (𝟙_ B) = (ρ_ _).hom ≫ (λ_ _).inv := by
  simp only [halfBraiding, braiding_inv_tensorUnit_left, braiding_tensorUnit_right]
  monoidal

/-- The tensor product takes the crossing of pairs to the half-braiding. -/
theorem map_pairBraiding (x y : B × B) :
    (centralTensor B).map (pairBraiding x y) ≫ δ (centralTensor B) y x =
      δ (centralTensor B) x y ≫ halfBraiding x ((centralTensor B).obj y) := by
  change ((β_ x.1 y.1).hom ⊗ₘ (β_ y.2 x.2).inv) ≫
      ((α_ y.1 x.1 (y.2 ⊗ x.2)).hom ≫ y.1 ◁ (α_ x.1 y.2 x.2).inv ≫
        y.1 ◁ (β_ x.1 y.2).hom ▷ x.2 ≫ y.1 ◁ (α_ y.2 x.1 x.2).hom ≫
          (α_ y.1 y.2 (x.1 ⊗ x.2)).inv) =
    ((α_ x.1 y.1 (x.2 ⊗ y.2)).hom ≫ x.1 ◁ (α_ y.1 x.2 y.2).inv ≫
        x.1 ◁ (β_ y.1 x.2).hom ▷ y.2 ≫ x.1 ◁ (α_ x.2 y.1 y.2).hom ≫
          (α_ x.1 x.2 (y.1 ⊗ y.2)).inv) ≫
      ((α_ x.1 x.2 (y.1 ⊗ y.2)).hom ≫ x.1 ◁ (β_ (y.1 ⊗ y.2) x.2).inv ≫
        (α_ x.1 (y.1 ⊗ y.2) x.2).inv ≫ (β_ x.1 (y.1 ⊗ y.2)).hom ▷ x.2 ≫
          (α_ (y.1 ⊗ y.2) x.1 x.2).hom)
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_inv]
  symm
  calc _ = 𝟙 _ ⊗≫ x.1 ◁ ((β_ y.1 x.2).hom ≫ (β_ y.1 x.2).inv) ▷ y.2 ⊗≫
        (x.1 ⊗ y.1) ◁ (β_ y.2 x.2).inv ⊗≫ (β_ x.1 y.1).hom ▷ y.2 ▷ x.2 ⊗≫
          y.1 ◁ (β_ x.1 y.2).hom ▷ x.2 ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((x.1 ⊗ y.1) ◁ (β_ y.2 x.2).inv ≫ (β_ x.1 y.1).hom ▷ (y.2 ⊗ x.2)) ⊗≫
          y.1 ◁ (β_ x.1 y.2).hom ▷ x.2 ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; monoidal
    _ = _ := by rw [← tensorHom_def']; monoidal

end Central

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [RibbonCategory B] [IsFusionCategory ℂ B]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear ℂ C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁] [IsFusionCategory ℂ C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear ℂ C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂] [IsFusionCategory ℂ C₂]
  {Q : Type u₃} [Category.{v₃} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [RibbonCategory Q] [IsFusionCategory ℂ Q]
  (K₁ : B ⥤ C₁) [K₁.Braided] [K₁.Additive] [K₁.Linear ℂ] [K₁.Full] [K₁.Faithful]
  (K₂ : B ⥤ C₂) [K₂.Braided] [K₂.Additive] [K₂.Linear ℂ] [K₂.Full] [K₂.Faithful]
  (G : C₁ × Reversed C₂ ⥤ Q) [G.Monoidal]

/-- The images of pairs of objects of `B`. -/
abbrev pairs : B × B ⥤ Q :=
  K₁.prod (Reversed.lift K₂) ⋙ G

variable {G} (hG : IsRibbonDeligneProduct ℂ G)

include hG

omit [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B]
  [BraidedCategory B] [RibbonCategory B] [IsFusionCategory ℂ B] [K₁.Braided] [K₂.Braided] in
/-- Between images of pairs the morphisms are the tensor products of those between the
components. -/
theorem exists_pairs_equiv : ∃ e : ∀ x y : B × B,
    TensorProduct ℂ (x.1 ⟶ y.1) (x.2 ⟶ y.2) ≃ₗ[ℂ] ((pairs K₁ K₂ G).obj x ⟶ (pairs K₁ K₂ G).obj y),
    ∀ x y f g, e x y (f ⊗ₜ g) = (pairs K₁ K₂ G).map (Prod.mkHom f g) := by
  let e₁ : ∀ a b : B, (a ⟶ b) ≃ₗ[ℂ] (K₁.obj a ⟶ K₁.obj b) := fun a b =>
    LinearEquiv.ofBijective (K₁.mapLinearMap ℂ) ⟨K₁.map_injective, K₁.map_surjective⟩
  let e₂ : ∀ a b : B,
      (a ⟶ b) ≃ₗ[ℂ] ((Reversed.lift K₂).obj a ⟶ (Reversed.lift K₂).obj b) := fun a b =>
    LinearEquiv.ofBijective ((Reversed.lift K₂).mapLinearMap ℂ)
      ⟨(Reversed.lift K₂).map_injective, (Reversed.lift K₂).map_surjective⟩
  refine ⟨fun x y => (TensorProduct.congr (e₁ x.1 y.1) (e₂ x.2 y.2)).trans
    (LinearEquiv.ofBijective _ (pairTensorHom_bijective hG.isDeligneProduct
      ((K₁.prod (Reversed.lift K₂)).obj x) ((K₁.prod (Reversed.lift K₂)).obj y))),
    fun x y f g => ?_⟩
  rfl

omit [RibbonCategory B] [K₁.Braided] [K₂.Braided] in
/-- The functionals `a ⊗ c ⟶ 𝟙` on the images of pairs are represented by an object, whose
summands are the images of the pairs of a simple object and its dual, with the evaluation. -/
theorem exists_representation :
    ∃ (L : Q) (R : HomRepresentation ℂ (pairs K₁ K₂ G) (centralTensor B) L),
      ∀ i, ∃ b : B, ∃ h : R.index i = (b, (bᘁ : B)),
        (centralTensor B).map (eqToHom h.symm) ≫ R.functional i =
          (β_ b (bᘁ : B)).hom ≫ ε_ b (bᘁ : B) := by
  classical
  obtain ⟨e, he⟩ := exists_pairs_equiv K₁ K₂ hG
  have : Finite (SimpleClass B) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := B)
  have := Abelian.hasFiniteBiproducts (C := Q)
  let n := Fintype.card (SimpleClass B)
  let q := Fintype.equivFin (SimpleClass B)
  let idx : Fin n → B × B := fun i => ((q.symm i).rep, ((q.symm i).repᘁ : B))
  let L : Q := ⨁ fun i => (pairs K₁ K₂ G).obj (idx i)
  let ev : ∀ i, (idx i).1 ⊗ (idx i).2 ⟶ 𝟙_ B := fun i => (β_ _ _).hom ≫ ε_ _ _
  let c : ∀ (x : B × B) (i : Fin n),
      TensorProduct ℂ (x.1 ⟶ (idx i).1) (x.2 ⟶ (idx i).2) →ₗ[ℂ] (x.1 ⊗ x.2 ⟶ 𝟙_ B) := fun x i =>
    TensorProduct.lift (LinearMap.mk₂ ℂ (fun f g => (f ⊗ₘ g) ≫ ev i)
      (fun f f' g => by simp [tensorHom_def])
      (fun r f g => by simp [tensorHom_def])
      (fun f g g' => by simp [tensorHom_def])
      (fun r f g => by simp [tensorHom_def]))
  let Φ : ∀ x, ((pairs K₁ K₂ G).obj x ⟶ L) →ₗ[ℂ] (x.1 ⊗ x.2 ⟶ 𝟙_ B) := fun x =>
    ∑ i, c x i ∘ₗ (e x (idx i)).symm.toLinearMap ∘ₗ
      Linear.rightComp ℂ _ (biproduct.π (fun i => (pairs K₁ K₂ G).obj (idx i)) i)
  have hΦ : ∀ (x : B × B) (i : Fin n) (f : x.1 ⟶ (idx i).1) (g : x.2 ⟶ (idx i).2),
      Φ x ((pairs K₁ K₂ G).map (Prod.mkHom f g) ≫
        biproduct.ι (fun i => (pairs K₁ K₂ G).obj (idx i)) i) = (f ⊗ₘ g) ≫ ev i := by
    intro x i f g
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, Linear.rightComp_apply,
      LinearEquiv.coe_coe, Category.assoc]
    rw [Finset.sum_eq_single i]
    · rw [biproduct.ι_π_self, Category.comp_id, ← he, LinearEquiv.symm_apply_apply]
      rfl
    · intro j _ hj
      rw [biproduct.ι_π_ne _ hj.symm, comp_zero, map_zero, map_zero]
    · simp
  have hnat : ∀ {x y : B × B} (h : x ⟶ y) (f : (pairs K₁ K₂ G).obj y ⟶ L),
      Φ x ((pairs K₁ K₂ G).map h ≫ f) = (h.1 ⊗ₘ h.2) ≫ Φ y f := by
    intro x y h f
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, Linear.rightComp_apply,
      LinearEquiv.coe_coe, Category.assoc, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, ht⟩ := (e y (idx i)).surjective
      (f ≫ biproduct.π (fun i => (pairs K₁ K₂ G).obj (idx i)) i)
    rw [← ht, LinearEquiv.symm_apply_apply]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, comp_zero]
    | tmul a b =>
      rw [he, ← Functor.map_comp,
        show h ≫ Prod.mkHom a b = Prod.mkHom (h.1 ≫ a) (h.2 ≫ b) from rfl, ← he,
        LinearEquiv.symm_apply_apply]
      simp [c, tensorHom_comp_tensorHom_assoc]
    | add a b ha hb => simp only [map_add, Preadditive.comp_add, ha, hb]
  have transpose : ∀ (i : Fin n) (d : B) (w : (idx i).1 ⊗ d ⟶ 𝟙_ B),
      ∃! g : d ⟶ (idx i).2, (idx i).1 ◁ g ≫ ev i = w := by
    intro i d w
    let : ExactPairing (idx i).2 (idx i).1 :=
      BraidedCategory.exactPairing_swap (idx i).1 (idx i).2
    let E := tensorLeftHomEquiv d (idx i).2 (idx i).1 (𝟙_ B)
    have hE : ∀ g, E.symm (g ≫ (ρ_ _).inv) = (idx i).1 ◁ g ≫ ev i := fun g => by
      simp only [E, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
      change _ = (idx i).1 ◁ g ≫ ε_ (idx i).2 (idx i).1
      monoidal
    refine ⟨E w ≫ (ρ_ _).hom, ?_, fun g hg => ?_⟩
    · show (idx i).1 ◁ (E w ≫ (ρ_ _).hom) ≫ ev i = w
      rw [← hE]
      simp
    · rw [← hg, ← hE, Equiv.apply_symm_apply]
      simp
  have hs := isSplittingFamily_simpleRep ℂ (C := B)
  have bij : ∀ x, Function.Bijective (Φ x) := by
    intro x
    obtain ⟨m, s, p, r, hpr⟩ := hs.exists_sum_eq_id x.1
    have hid : ∑ k, (p k ⊗ₘ 𝟙 x.2) ≫ (r k ⊗ₘ 𝟙 x.2) = 𝟙 (x.1 ⊗ x.2) := by
      simp only [tensorHom_id, ← comp_whiskerRight]
      rw [← sum_whiskerRight, hpr, id_whiskerRight]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro f hf
      have hk : ∀ k, (pairs K₁ K₂ G).map
          (Prod.mkHom (r k) (𝟙 x.2) : ((s k).rep, x.2) ⟶ x) ≫ f = 0 := by
        intro k
        set f' := (pairs K₁ K₂ G).map (Prod.mkHom (r k) (𝟙 x.2) : ((s k).rep, x.2) ⟶ x) ≫ f
        have hf' : Φ _ f' = 0 := by rw [hnat, hf, comp_zero]
        obtain ⟨g, hg, huniq⟩ := transpose (q (s k)) x.2 0
        refine biproduct.hom_ext _ _ fun i => ?_
        rw [zero_comp]
        obtain ⟨t, ht⟩ := (e ((s k).rep, x.2) (idx i)).surjective
          (f' ≫ biproduct.π (fun i => (pairs K₁ K₂ G).obj (idx i)) i)
        rw [← ht]
        have hz : ∀ j, q.symm j ≠ s k →
            (e ((s k).rep, x.2) (idx j)).symm
              (f' ≫ biproduct.π (fun i => (pairs K₁ K₂ G).obj (idx i)) j) = 0 := by
          intro j hj
          generalize (e ((s k).rep, x.2) (idx j)).symm _ = t
          induction t using TensorProduct.induction_on with
          | zero => rfl
          | tmul a b => rw [hs.eq_zero _ _ (Ne.symm hj) a, TensorProduct.zero_tmul]
          | add a b ha hb => rw [ha, hb, add_zero]
        by_cases hi : q.symm i = s k
        · have hΦf : Φ _ f' = c _ i t := by
            simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, Linear.rightComp_apply,
              LinearEquiv.coe_coe]
            rw [Finset.sum_eq_single i (fun j _ hj => by
              rw [hz j fun h => hj (q.symm.injective (h.trans hi.symm)), map_zero]) (by simp),
              ← ht, LinearEquiv.symm_apply_apply]
          obtain ⟨b, hb⟩ : ∃ b : x.2 ⟶ (idx i).2,
              t = (eqToHom (congrArg SimpleClass.rep hi.symm) : (s k).rep ⟶ (idx i).1) ⊗ₜ b := by
            clear hΦf ht
            induction t using TensorProduct.induction_on with
            | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
            | tmul a b =>
              obtain ⟨z, hz⟩ := hs.exists_smul (s k)
                (a ≫ eqToHom (congrArg SimpleClass.rep hi))
              refine ⟨z • b, ?_⟩
              have ha : a = z • eqToHom (congrArg SimpleClass.rep hi.symm) := by
                have := congrArg (· ≫ eqToHom (congrArg SimpleClass.rep hi.symm)) hz
                simpa [idx] using this
              rw [ha, TensorProduct.smul_tmul]
            | add a b ha hb =>
              obtain ⟨a', rfl⟩ := ha
              obtain ⟨b', rfl⟩ := hb
              exact ⟨a' + b', (TensorProduct.tmul_add _ _ _).symm⟩
          have hb0 : b = 0 := by
            obtain ⟨g', -, hu⟩ := transpose i x.2 0
            refine (hu b ?_).trans (hu 0 (by simp)).symm
            have h0 : c _ i t = 0 := hΦf.symm.trans hf'
            rw [hb] at h0
            have h1 := congrArg
              ((eqToHom (congrArg SimpleClass.rep hi) : (idx i).1 ⟶ (s k).rep) ▷ x.2 ≫ ·) h0
            simpa [c, tensorHom_def, ← comp_whiskerRight_assoc] using h1
          rw [hb, hb0, TensorProduct.tmul_zero, map_zero]
        · have := hz i hi
          rw [← ht, LinearEquiv.symm_apply_apply] at this
          rw [this, map_zero]
      obtain ⟨t, ht⟩ := (e x x).surjective (𝟙 _)
      have hone : 𝟙 ((pairs K₁ K₂ G).obj x) =
          ∑ k, (pairs K₁ K₂ G).map (Prod.mkHom (p k) (𝟙 x.2) : x ⟶ ((s k).rep, x.2)) ≫
            (pairs K₁ K₂ G).map (Prod.mkHom (r k) (𝟙 x.2) : ((s k).rep, x.2) ⟶ x) := by
        simp only [← Functor.map_comp]
        calc 𝟙 _ = e x x (𝟙 x.1 ⊗ₜ 𝟙 x.2) := by
              rw [he]; exact ((pairs K₁ K₂ G).map_id x).symm
          _ = _ := by
              rw [← hpr, TensorProduct.sum_tmul, map_sum]
              refine Finset.sum_congr rfl fun k _ => (he _ _ _ _).trans (congrArg _ ?_)
              exact Prod.ext rfl (Category.comp_id _).symm
      rw [← Category.id_comp f, hone, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun k _ => by rw [Category.assoc, hk, comp_zero]
    · intro w
      choose g hg using fun k => (transpose (q (s k)) x.2
        ((eqToHom (by simp [idx]) : (idx (q (s k))).1 ⟶ (s k).rep) ▷ x.2 ≫ r k ▷ x.2 ≫ w)).exists
      refine ⟨∑ k, (pairs K₁ K₂ G).map (Prod.mkHom
        (p k ≫ eqToHom (by simp [idx]) : x.1 ⟶ (idx (q (s k))).1) (g k)) ≫
        biproduct.ι (fun i => (pairs K₁ K₂ G).obj (idx i)) (q (s k)), ?_⟩
      rw [map_sum]
      conv_rhs => rw [← Category.id_comp w, ← hid, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hΦ, tensorHom_def, Category.assoc, hg, tensorHom_id, tensorHom_id,
        ← comp_whiskerRight_assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Category.assoc]
  refine ⟨L, ⟨fun x => (LinearEquiv.ofBijective (Φ x) (bij x)).symm, ?_, n, idx,
    fun i => biproduct.π _ i,
    fun i => Φ (idx i) (biproduct.ι (fun i => (pairs K₁ K₂ G).obj (idx i)) i), ?_, ?_⟩, ?_⟩
  · intro x y h u
    refine (LinearEquiv.eq_symm_apply _).2 ?_
    refine (hnat h _).trans ?_
    refine congrArg (_ ≫ ·) ?_
    exact (LinearEquiv.ofBijective (Φ y) (bij y)).apply_symm_apply u
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (biproduct.π _ i ≫ ·) ?_)
      biproduct.total
    exact (LinearEquiv.ofBijective (Φ (idx i)) (bij (idx i))).symm_apply_apply _
  · intro x y f
    obtain ⟨t, rfl⟩ := (e x y).surjective f
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [he]; exact Submodule.subset_span ⟨_, rfl⟩
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro i
    refine ⟨(q.symm i).rep, rfl, ?_⟩
    have h0 := hΦ (idx i) i (𝟙 _) (𝟙 _)
    have e1 : (pairs K₁ K₂ G).map (Prod.mkHom (𝟙 (idx i).1) (𝟙 (idx i).2) : idx i ⟶ idx i) = 𝟙 _ :=
      (pairs K₁ K₂ G).map_id (idx i)
    rw [e1, Category.id_comp, id_tensorHom_id, Category.id_comp] at h0
    exact ((congrArg (· ≫ _) ((centralTensor B).map_id (idx i))).trans
        (Category.id_comp _)).trans h0

variable {K₁ K₂}

omit [Abelian B] [Linear ℂ B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B]
  [RibbonCategory B] [IsFusionCategory ℂ B] [IsFusionCategory ℂ C₁] [IsFusionCategory ℂ C₂]
  [IsFusionCategory ℂ Q] [K₁.Additive] [K₁.Linear ℂ] [K₁.Full] [K₁.Faithful] [K₂.Additive]
  [K₂.Linear ℂ] [K₂.Full] [K₂.Faithful] in
/-- The pair of crossings goes to the braiding of the product. -/
theorem map_pairBraiding_pairs (x y : B × B) :
    μ (pairs K₁ K₂ G) x y ≫ (pairs K₁ K₂ G).map (pairBraiding x y) =
      (β_ ((pairs K₁ K₂ G).obj x) ((pairs K₁ K₂ G).obj y)).hom ≫ μ (pairs K₁ K₂ G) y x := by
  simp only [pairs, Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, ← G.map_comp]
  have h1 : μ K₁ x.1 y.1 ≫ K₁.map (β_ x.1 y.1).hom =
      (β_ (K₁.obj x.1) (K₁.obj y.1)).hom ≫ μ K₁ y.1 x.1 :=
    (Functor.LaxBraided.braided x.1 y.1)
  have h2 : μ K₂ x.2 y.2 ≫ K₂.map (β_ y.2 x.2).inv =
      (β_ (K₂.obj y.2) (K₂.obj x.2)).inv ≫ μ K₂ y.2 x.2 := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← Functor.LaxBraided.braided, Category.assoc,
      ← K₂.map_comp, Iso.hom_inv_id, K₂.map_id, Category.comp_id]
  have h : μ (K₁.prod (Reversed.lift K₂)) x y ≫
      (K₁.prod (Reversed.lift K₂)).map (pairBraiding x y) =
      Prod.mkHom (β_ ((K₁.prod (Reversed.lift K₂)).obj x).1
        ((K₁.prod (Reversed.lift K₂)).obj y).1).hom
        (β_ ((K₁.prod (Reversed.lift K₂)).obj x).2
          ((K₁.prod (Reversed.lift K₂)).obj y).2).hom ≫ μ (K₁.prod (Reversed.lift K₂)) y x :=
    Prod.ext h1 h2
  rw [h, G.map_comp, ← Category.assoc (μ G _ _), ← Category.assoc (β_ _ _).hom]
  exact congrArg (· ≫ _) (hG.map_braiding _ _)

variable {L : Q} (R : HomRepresentation ℂ (pairs K₁ K₂ G) (centralTensor B) L)

omit [RigidCategory B] [RibbonCategory B] [IsFusionCategory ℂ B] [IsFusionCategory ℂ C₁]
  [IsFusionCategory ℂ C₂] [IsFusionCategory ℂ Q] [K₁.Additive] [K₁.Linear ℂ] [K₁.Full]
  [K₁.Faithful] [K₂.Additive] [K₂.Linear ℂ] [K₂.Full] [K₂.Faithful] in
/-- The algebra is commutative. -/
theorem isCommMonObj : letI := R.monObj; IsCommMonObj L :=
  R.isCommMonObj pairBraiding halfBraiding (map_pairBraiding_pairs hG)
    (fun x {_ _} f => halfBraiding_naturality x f) halfBraiding_unit map_pairBraiding

omit hG [Abelian B] [Linear ℂ B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory B]
  [RibbonCategory B] [IsFusionCategory ℂ B] in
/-- Pairs of objects have duals. -/
theorem exists_exactPairing (x : B × B) : ∃ y, Nonempty (ExactPairing x y) :=
  ⟨((x.1ᘁ : B), (x.2ᘁ : B)), ⟨prodExactPairing x.1 _ x.2 _⟩⟩

omit [IsFusionCategory ℂ Q] [K₁.Full] [K₁.Faithful] [K₂.Full] [K₂.Faithful] in
/-- In positive dimensions the twist fixes the functional on a pair of an object and its dual. -/
theorem twist_comp_ι (hB : HasPositiveDimensions B) (h₁ : HasPositiveDimensions C₁)
    (h₂ : HasPositiveDimensions C₂) (b : B) :
    (RibbonCategory.twist ((pairs K₁ K₂ G).obj (b, (bᘁ : B)))).hom ≫
        R.ι (b, (bᘁ : B)) ((β_ b (bᘁ : B)).hom ≫ ε_ b (bᘁ : B)) =
      R.ι (b, (bᘁ : B)) ((β_ b (bᘁ : B)).hom ≫ ε_ b (bᘁ : B)) := by
  let t : (b, (bᘁ : B)) ⟶ (b, (bᘁ : B)) :=
    Prod.mkHom (RibbonCategory.twist b).hom (RibbonCategory.twist (bᘁ : B)).inv
  have ht : (pairs K₁ K₂ G).map t =
      (RibbonCategory.twist ((pairs K₁ K₂ G).obj (b, (bᘁ : B)))).hom :=
    by
    refine Eq.trans (congrArg G.map (Prod.ext ?_ ?_)) (hG.map_twist _)
    · exact map_twist_of_braided hB h₁ K₁ b
    · change K₂.map (RibbonCategory.twist (bᘁ : B)).inv =
        (RibbonCategory.twist (K₂.obj (bᘁ : B))).inv
      rw [← cancel_mono (RibbonCategory.twist (K₂.obj (bᘁ : B))).hom, Iso.inv_hom_id,
        ← map_twist_of_braided hB h₂ K₂, ← K₂.map_comp, Iso.inv_hom_id, K₂.map_id]
  rw [← ht, R.natural]
  refine congrArg _ ?_
  change ((RibbonCategory.twist b).hom ⊗ₘ (RibbonCategory.twist (bᘁ : B)).inv) ≫ _ ≫ _ = _
  rw [BraidedCategory.braiding_naturality_assoc, tensorHom_def, Category.assoc,
    ← rightAdjointMate_comp_evaluation, ← RibbonCategory.twist_rightDual,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rfl

omit [K₁.Full] [K₁.Faithful] [K₂.Full] [K₂.Faithful] in
/-- In positive dimensions the algebra is commutative, connected, separable and self-dual, with
trivial twist. -/
theorem isCommMonObj_and_separable (hB : HasPositiveDimensions B)
    (h₁ : HasPositiveDimensions C₁) (h₂ : HasPositiveDimensions C₂)
    (hQ : HasPositiveDimensions Q)
    (hR : ∀ i, ∃ b : B, ∃ h : R.index i = (b, (bᘁ : B)),
      (centralTensor B).map (eqToHom h.symm) ≫ R.functional i =
        (β_ b (bᘁ : B)).hom ≫ ε_ b (bᘁ : B)) :
    letI := R.monObj
    IsCommMonObj L ∧ Module.finrank ℂ (𝟙_ Q ⟶ L) = 1 ∧ (RibbonCategory.twist L).hom = 𝟙 L ∧
      IsSeparableAlgebraObject L ∧ ∃ (t : L ⟶ 𝟙_ Q) (p : ExactPairing L L),
        R.one ≫ t = 𝟙 _ ∧ p.evaluation' = R.mul ≫ t := by
  have hθ : ∀ i, (RibbonCategory.twist ((pairs K₁ K₂ G).obj (R.index i))).hom ≫
      R.ι _ (R.functional i) = R.ι _ (R.functional i) := fun i => by
    have key : ∀ (x : B × B) (u : (centralTensor B).obj x ⟶ 𝟙_ B) (b : B) (h : x = (b, (bᘁ : B))),
        (centralTensor B).map (eqToHom h.symm) ≫ u = (β_ b (bᘁ : B)).hom ≫ ε_ b (bᘁ : B) →
        (RibbonCategory.twist ((pairs K₁ K₂ G).obj x)).hom ≫ R.ι x u = R.ι x u := by
      intro x u b h hu
      subst h
      have hu' : u = (β_ b (bᘁ : B)).hom ≫ ε_ b (bᘁ : B) :=
        ((Category.id_comp u).symm.trans (congrArg (· ≫ u) ((centralTensor B).map_id _).symm)).trans
          hu
      subst hu'
      exact twist_comp_ι hG R hB h₁ h₂ b
    obtain ⟨b, h, hb⟩ := hR i
    exact key _ _ b h hb
  exact ⟨isCommMonObj hG R, R.finrank_hom_unit, R.twist_eq_id hθ,
    R.isSeparableAlgebraObject hQ exists_exactPairing (isCommMonObj hG R) hθ⟩

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [RibbonCategory B] [IsFusionCategory ℂ B] [K₁.Braided] [K₁.Additive] [K₁.Linear ℂ] [K₁.Full]
  [K₁.Faithful] [K₂.Braided] [K₂.Additive] [K₂.Linear ℂ] [K₂.Full] [K₂.Faithful] in
include R in
/-- Pairs outside the images of `B` have no morphism to the algebra. -/
theorem hom_eq_zero {x : C₁} {y : Reversed C₂}
    (h : (∀ (b : B) (f : x ⟶ K₁.obj b), f = 0) ∨
      ∀ (b : B) (g : y ⟶ (Reversed.lift K₂).obj b), g = 0)
    (f : G.obj (x, y) ⟶ L) : f = 0 := by
  rw [← Category.comp_id f, ← R.total, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨t, ht⟩ := (pairTensorHom_bijective hG.isDeligneProduct (x, y)
    (K₁.obj (R.index i).1, (Reversed.lift K₂).obj (R.index i).2)).2 (f ≫ R.proj i)
  have ht0 : t = 0 := by
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
      rcases h with h | h
      · rw [h _ a, TensorProduct.zero_tmul]
      · rw [h _ b, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [← Category.assoc]
  exact (congrArg (· ≫ _) (ht.symm.trans (by rw [ht0, map_zero]))).trans zero_comp

omit hG [Abelian B] [Linear ℂ B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B]
  [RibbonCategory B] [IsFusionCategory ℂ B] in
/-- The two inclusions of `B` followed by the tensor product are monoidally isomorphic. -/
theorem exists_factor_natIso :
    ∃ i : firstFactor B B ⋙ centralTensor B ≅ secondFactor B B ⋙ centralTensor B,
      NatTrans.IsMonoidal i.hom := by
  refine ⟨NatIso.ofComponents (fun a => ρ_ a ≪≫ (λ_ a).symm) fun {a c} f => ?_, ?_, fun a c => ?_⟩
  · change (f ⊗ₘ 𝟙 (𝟙_ B)) ≫ (ρ_ c).hom ≫ (λ_ c).inv = ((ρ_ a).hom ≫ (λ_ a).inv) ≫ (𝟙 (𝟙_ B) ⊗ₘ f)
    simp
  · change ((λ_ (𝟙_ B)).inv ≫ (𝟙 (𝟙_ B) ⊗ₘ 𝟙 (𝟙_ B))) ≫ (ρ_ (𝟙_ B)).hom ≫ (λ_ (𝟙_ B)).inv =
      (λ_ (𝟙_ B)).inv ≫ (𝟙 (𝟙_ B) ⊗ₘ 𝟙 (𝟙_ B))
    monoidal
  · change (((α_ a (𝟙_ B) (c ⊗ 𝟙_ B)).hom ≫ a ◁ (α_ (𝟙_ B) c (𝟙_ B)).inv ≫
        a ◁ (β_ c (𝟙_ B)).inv ▷ 𝟙_ B ≫ a ◁ (α_ c (𝟙_ B) (𝟙_ B)).hom ≫
          (α_ a c (𝟙_ B ⊗ 𝟙_ B)).inv) ≫ (𝟙 (a ⊗ c) ⊗ₘ (λ_ (𝟙_ B)).hom)) ≫
        (ρ_ (a ⊗ c)).hom ≫ (λ_ (a ⊗ c)).inv =
      (((ρ_ a).hom ≫ (λ_ a).inv) ⊗ₘ ((ρ_ c).hom ≫ (λ_ c).inv)) ≫
        ((α_ (𝟙_ B) a (𝟙_ B ⊗ c)).hom ≫ 𝟙_ B ◁ (α_ a (𝟙_ B) c).inv ≫
          𝟙_ B ◁ (β_ (𝟙_ B) a).inv ▷ c ≫ 𝟙_ B ◁ (α_ (𝟙_ B) a c).hom ≫
            (α_ (𝟙_ B) (𝟙_ B) (a ⊗ c)).inv) ≫ ((λ_ (𝟙_ B)).hom ⊗ₘ 𝟙 (a ⊗ c))
    simp only [braiding_inv_tensorUnit_left, braiding_inv_tensorUnit_right]
    monoidal

omit [RibbonCategory B] [IsFusionCategory ℂ B] [IsFusionCategory ℂ C₁] [IsFusionCategory ℂ C₂]
  [IsFusionCategory ℂ Q] [K₁.Additive] [K₁.Linear ℂ] [K₁.Full] [K₁.Faithful] [K₂.Additive]
  [K₂.Linear ℂ] [K₂.Full] [K₂.Faithful] in
/-- Over the algebra the free modules on `K₁ a ⊠ 𝟙` and on `𝟙 ⊠ K₂ a` are monoidally isomorphic. -/
theorem exists_free_natIso :
    letI := R.monObj
    letI := isCommMonObj hG R
    ∃ θ : K₁ ⋙ firstFactor C₁ (Reversed C₂) ⋙ G ⋙ FreeModule.free (CentralAlgebra.centralOf L) ≅
        Reversed.lift K₂ ⋙ secondFactor C₁ (Reversed C₂) ⋙ G ⋙
          FreeModule.free (CentralAlgebra.centralOf L),
      NatTrans.IsMonoidal θ.hom := by
  let := R.monObj
  have := isCommMonObj hG R
  obtain ⟨i, hi⟩ := exists_factor_natIso (B := B)
  obtain ⟨θ, hθ⟩ := R.exists_monoidal_natIso rfl rfl exists_exactPairing pairBraiding halfBraiding
    (map_pairBraiding_pairs hG) (fun x {_ _} f => halfBraiding_naturality x f) map_pairBraiding i
  let i₁ : K₁ ⋙ firstFactor C₁ (Reversed C₂) ≅ firstFactor B B ⋙ K₁.prod (Reversed.lift K₂) :=
    NatIso.ofComponents
      (fun a => Iso.prod (Iso.refl (K₁.obj a)) (Functor.Monoidal.εIso (Reversed.lift K₂)))
      fun f => Prod.ext (by simp [firstFactor]) (by simp [firstFactor])
  let i₂ : Reversed.lift K₂ ⋙ secondFactor C₁ (Reversed C₂) ≅
      secondFactor B B ⋙ K₁.prod (Reversed.lift K₂) :=
    NatIso.ofComponents
      (fun a => Iso.prod (Functor.Monoidal.εIso K₁) (Iso.refl ((Reversed.lift K₂).obj a)))
      fun f => Prod.ext (by simp [secondFactor]) (by simp [secondFactor])
  have : NatTrans.IsMonoidal i₁.hom := by
    refine ⟨Prod.ext ?_ ?_, fun a c => Prod.ext ?_ ?_⟩
    · change (𝟙 _ ≫ ε K₁) ≫ 𝟙 _ = ε K₁ ≫ K₁.map (𝟙 (𝟙_ B))
      simp
    · change (𝟙 _ ≫ 𝟙 _) ≫ ε (Reversed.lift K₂) =
        ε (Reversed.lift K₂) ≫ (Reversed.lift K₂).map (𝟙 (𝟙_ B))
      simp
    · change (𝟙 _ ≫ μ K₁ a c) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ K₁ a c ≫ K₁.map (𝟙 _)
      simp
    · change ((λ_ (𝟙_ (Reversed C₂))).hom ≫ 𝟙 _) ≫ ε (Reversed.lift K₂) =
        (ε (Reversed.lift K₂) ⊗ₘ ε (Reversed.lift K₂)) ≫ μ (Reversed.lift K₂) (𝟙_ B) (𝟙_ B) ≫
          (Reversed.lift K₂).map (λ_ (𝟙_ B)).hom
      simp [tensorHom_def']
  have : NatTrans.IsMonoidal i₂.hom := by
    refine ⟨Prod.ext ?_ ?_, fun a c => Prod.ext ?_ ?_⟩
    · change (𝟙 _ ≫ 𝟙 _) ≫ ε K₁ = ε K₁ ≫ K₁.map (𝟙 (𝟙_ B))
      simp
    · change (𝟙 _ ≫ ε (Reversed.lift K₂)) ≫ 𝟙 _ =
        ε (Reversed.lift K₂) ≫ (Reversed.lift K₂).map (𝟙 (𝟙_ B))
      simp
    · change ((λ_ (𝟙_ C₁)).hom ≫ 𝟙 _) ≫ ε K₁ =
        (ε K₁ ⊗ₘ ε K₁) ≫ μ K₁ (𝟙_ B) (𝟙_ B) ≫ K₁.map (λ_ (𝟙_ B)).hom
      simp [tensorHom_def']
    · change (𝟙 _ ≫ μ (Reversed.lift K₂) a c) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (Reversed.lift K₂) a c ≫ (Reversed.lift K₂).map (𝟙 _)
      simp
  let F := FreeModule.free (CentralAlgebra.centralOf L)
  refine ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₁ (G ⋙ F) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫ θ ≪≫
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
      (Functor.isoWhiskerRight i₂ (G ⋙ F)).symm ≪≫ Functor.associator _ _ _, ?_⟩
  simp only [F, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_hom]
  repeat' refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  all_goals infer_instance

end TensorAlgebra

end Canon
