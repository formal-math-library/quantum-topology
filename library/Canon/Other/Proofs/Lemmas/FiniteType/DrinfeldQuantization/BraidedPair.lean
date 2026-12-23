import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.LegIntertwiners

/-!
# Braided monoidal pairs and their equations in legs

An invariant pair `(Φ, R)` satisfying the pentagon, both hexagons and the middle counit relation
makes topologically free modules braided monoidal. Conversely the forward hexagon and the three
counit relations hold for such a pair.

## Main results

* `Canon.FiniteType.BraidedPair.exists_braided_of_relations`
* `Canon.FiniteType.BraidedPair.isBraidedMonoidalPair_of_relations`
* `Canon.FiniteType.BraidedPair.hexagon_of_isBraidedMonoidalPair`
* `Canon.FiniteType.BraidedPair.counit_of_isBraidedMonoidalPair`
* `Canon.FiniteType.BraidedPair.isBraidedMonoidalPair_abelian`
-/

open scoped TensorProduct
open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.BraidedPair

open Canon.FiniteType.EnvelopingPower Canon.FiniteType.TopologicallyFreeModule
open LinearSeries (ser ser_mul const_comp_const const_comp_const_assoc const_whisker)

universe u

-- the actions on fourfold tensor products need a deeper search for instances
set_option maxSynthPendingDepth 2

section Relations

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  (W X Y Z : TopologicallyFreeModule k g)

theorem associatorSeries_eq (u : PowerSeries (EnvelopingPower k g 3)) :
    associatorSeries X Y Z u = LinearSeries.comp (actSeries (tripleAction X Y Z) u)
      (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap) :=
  (LinearSeries.comp_const _ _).symm

/-- The pentagon of composites reduces to an equation of series on the first module. -/
theorem comp_pentagon {A B C D E : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]
    {q₁ q₂ q₃ q₄ q₅ : ℕ → Module.End k A} {p₂ : ℕ → Module.End k B} {p₃ : ℕ → Module.End k C}
    {p₅ : ℕ → Module.End k E} {φ₁ : A →ₗ[k] B} {a₂ : B →ₗ[k] C} {a₃ : C →ₗ[k] D}
    {φ₄ : A →ₗ[k] E} {a₅ : E →ₗ[k] D}
    (e₂ : LinearSeries.comp q₂ (LinearSeries.const φ₁) =
      LinearSeries.comp (LinearSeries.const φ₁) p₂)
    (e₃ : LinearSeries.comp q₃ (LinearSeries.const (a₂ ∘ₗ φ₁)) =
      LinearSeries.comp (LinearSeries.const (a₂ ∘ₗ φ₁)) p₃)
    (e₅ : LinearSeries.comp q₅ (LinearSeries.const φ₄) =
      LinearSeries.comp (LinearSeries.const φ₄) p₅)
    (hq : LinearSeries.comp q₁ (LinearSeries.comp q₂ q₃) = LinearSeries.comp q₄ q₅)
    (hφ : a₃ ∘ₗ a₂ ∘ₗ φ₁ = a₅ ∘ₗ φ₄) :
    LinearSeries.comp (LinearSeries.comp q₁ (LinearSeries.const φ₁))
        (LinearSeries.comp (LinearSeries.comp p₂ (LinearSeries.const a₂))
          (LinearSeries.comp p₃ (LinearSeries.const a₃))) =
      LinearSeries.comp (LinearSeries.comp q₄ (LinearSeries.const φ₄))
        (LinearSeries.comp p₅ (LinearSeries.const a₅)) := by
  simp only [LinearSeries.comp_assoc]
  rw [← LinearSeries.comp_assoc (LinearSeries.const φ₁), ← e₂,
    ← LinearSeries.comp_assoc (LinearSeries.const φ₄), ← e₅]
  simp only [LinearSeries.comp_assoc, const_comp_const_assoc]
  rw [← LinearSeries.comp_assoc (LinearSeries.const _) p₃, ← e₃]
  simp only [LinearSeries.comp_assoc, const_comp_const, hφ]
  simp only [← LinearSeries.comp_assoc] at hq ⊢
  rw [hq]

theorem associatorSeries_pentagon {Φ : PowerSeries (EnvelopingPower k g 3)}
    (hp : legMapSeries ![none, some 0, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 2, none] Φ =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ) :
    LinearSeries.comp (fun N ↦ (associatorSeries W X Y Φ N).rTensor Z.space)
        (LinearSeries.comp (associatorSeries W (tensor X Y) Z Φ)
          fun N ↦ (associatorSeries X Y Z Φ N).lTensor W.space) =
      LinearSeries.comp (associatorSeries (tensor W X) Y Z Φ)
        (associatorSeries W X (tensor Y Z) Φ) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := quadAction_comparisons W X Y Z Φ
  simp only [associatorSeries_eq, ← LinearSeries.comp_rTensor, ← LinearSeries.comp_lTensor,
    (const_whisker _).1, (const_whisker _).2, h₁, h₄]
  refine comp_pentagon h₂ h₃ h₅ ?_ (TensorProduct.ext_fourfold fun a b c d ↦ rfl)
  rw [← actSeries_mul, ← actSeries_mul, ← actSeries_mul, hp]

theorem tripleIso_natural {X' Y' Z' : TopologicallyFreeModule k g}
    (Φ : (PowerSeries (EnvelopingPower k g 3))ˣ) (h : IsInvariantSeries Φ.val)
    (f₁ : X ⟶ X') (f₂ : Y ⟶ Y') (f₃ : Z ⟶ Z') :
    (whiskerRight (whiskerRight f₁ Y ≫ whiskerLeft X' f₂) Z ≫
        whiskerLeft (tensor X' Y') f₃) ≫ (tripleIso X' Y' Z' Φ h).hom =
      (tripleIso X Y Z Φ h).hom ≫ (whiskerRight (whiskerRight f₁ Y ≫ whiskerLeft X' f₂) Z ≫
        whiskerLeft (tensor X' Y') f₃) := by
  refine hom_ext ?_
  change LinearSeries.comp (LinearSeries.comp
      (fun N ↦ (LinearSeries.comp (fun M ↦ (f₁.series M).rTensor Y.space)
        (fun M ↦ (f₂.series M).lTensor X'.space) N).rTensor Z.space)
      (fun N ↦ (f₃.series N).lTensor (X'.space ⊗[k] Y'.space)))
      (actSeries (tripleAction X' Y' Z') Φ.val) =
    LinearSeries.comp (actSeries (tripleAction X Y Z) Φ.val) (LinearSeries.comp
      (fun N ↦ (LinearSeries.comp (fun M ↦ (f₁.series M).rTensor Y.space)
        (fun M ↦ (f₂.series M).lTensor X'.space) N).rTensor Z.space)
      (fun N ↦ (f₃.series N).lTensor (X'.space ⊗[k] Y'.space)))
  rw [← LinearSeries.comp_rTensor]
  simp only [LinearSeries.comp_assoc]
  rw [← (tripleAction_natural (X := X') (Y := Y') (Z := Z) (X' := X') (Y' := Y') Φ.val).2.2 f₃,
    ← LinearSeries.comp_assoc (fun N ↦ ((f₂.series N).lTensor X'.space).rTensor Z.space),
    ← (tripleAction_natural (X := X') (Y := Y) (Z := Z) (X' := X') (Z' := Z') Φ.val).2.1 f₂,
    LinearSeries.comp_assoc,
    ← LinearSeries.comp_assoc (fun N ↦ ((f₁.series N).rTensor Y.space).rTensor Z.space),
    ← (tripleAction_natural (X := X) (Y := Y) (Z := Z) (Y' := Y') (Z' := Z') Φ.val).1 f₁,
    LinearSeries.comp_assoc]

theorem associator_natural {X' Y' Z' : TopologicallyFreeModule k g}
    (Φ : (PowerSeries (EnvelopingPower k g 3))ˣ) (h : IsInvariantSeries Φ.val)
    (f₁ : X ⟶ X') (f₂ : Y ⟶ Y') (f₃ : Z ⟶ Z') :
    (whiskerRight (whiskerRight f₁ Y ≫ whiskerLeft X' f₂) Z ≫ whiskerLeft (tensor X' Y') f₃) ≫
        (tripleIso X' Y' Z' Φ h ≪≫ assocIso X' Y' Z').hom =
      (tripleIso X Y Z Φ h ≪≫ assocIso X Y Z).hom ≫
        (whiskerRight f₁ (tensor Y Z) ≫
          whiskerLeft X' (whiskerRight f₂ Z ≫ whiskerLeft Y' f₃)) := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, tripleIso_natural X Y Z Φ h f₁ f₂ f₃,
    Category.assoc, Category.assoc (tripleIso X Y Z Φ h).hom]
  exact congrArg ((tripleIso X Y Z Φ h).hom ≫ ·)
    ((monoidal k g).associator_naturality f₁ f₂ f₃)

theorem braiding_natural_right {Y' : TopologicallyFreeModule k g} (f : Y ⟶ Y')
    (R : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (h : ∀ i, IsInvariant (PowerSeries.coeff i R.val)) :
    whiskerLeft X f ≫ (pairIso X Y' R h ≪≫ flipIso X Y').hom =
      (pairIso X Y R h ≪≫ flipIso X Y).hom ≫ whiskerRight f X := by
  refine hom_ext ?_
  change LinearSeries.comp (fun N ↦ (f.series N).lTensor X.space)
      (LinearSeries.comp (actSeries (pairAction X Y') R.val)
        (LinearSeries.const (TensorProduct.comm k X.space Y'.space).toLinearMap)) =
    LinearSeries.comp (LinearSeries.comp (actSeries (pairAction X Y) R.val)
      (LinearSeries.const (TensorProduct.comm k X.space Y.space).toLinearMap))
      (fun N ↦ (f.series N).rTensor X.space)
  rw [← LinearSeries.comp_assoc, ← pairAction_natural_right, LinearSeries.comp_assoc,
    LinearSeries.comp_assoc]
  congr 1
  rw [LinearSeries.comp_const, LinearSeries.const_comp]
  exact funext fun N ↦ TensorProduct.ext' fun a b ↦ rfl

theorem braiding_natural_left {X' : TopologicallyFreeModule k g} (f : X ⟶ X')
    (R : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (h : ∀ i, IsInvariant (PowerSeries.coeff i R.val)) :
    whiskerRight f Z ≫ (pairIso X' Z R h ≪≫ flipIso X' Z).hom =
      (pairIso X Z R h ≪≫ flipIso X Z).hom ≫ whiskerLeft Z f := by
  refine hom_ext ?_
  change LinearSeries.comp (fun N ↦ (f.series N).rTensor Z.space)
      (LinearSeries.comp (actSeries (pairAction X' Z) R.val)
        (LinearSeries.const (TensorProduct.comm k X'.space Z.space).toLinearMap)) =
    LinearSeries.comp (LinearSeries.comp (actSeries (pairAction X Z) R.val)
      (LinearSeries.const (TensorProduct.comm k X.space Z.space).toLinearMap))
      (fun N ↦ (f.series N).lTensor Z.space)
  rw [← LinearSeries.comp_assoc, ← pairAction_natural_left, LinearSeries.comp_assoc,
    LinearSeries.comp_assoc]
  congr 1
  rw [LinearSeries.comp_const, LinearSeries.const_comp]
  exact funext fun N ↦ TensorProduct.ext' fun a b ↦ rfl

theorem lTensor_actSeries_pairAction (u : PowerSeries (EnvelopingPower k g 2)) :
    (fun N ↦ (actSeries (pairAction Y Z) u N).lTensor X.space) =
      LinearSeries.comp
        (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).symm.toLinearMap)
        (LinearSeries.comp
          (actSeries (tripleAction X Y Z) (legMapSeries ![none, some 0, some 1] u))
          (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap)) := by
  rw [legMapSeries, pairAction_first, ← LinearSeries.comp_assoc, const_comp_const,
    LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
    LinearSeries.const_comp]
  simp only [LinearMap.comp_id]

/-- Both sides of the hexagon are the action of a series in three legs. -/
theorem associatorSeries_braiding (Φ : PowerSeries (EnvelopingPower k g 3))
    (R : PowerSeries (EnvelopingPower k g 2)) :
    LinearSeries.comp (associatorSeries X Y Z Φ)
        (LinearSeries.comp (LinearSeries.comp (pairRight X Y Z R)
          (LinearSeries.const (TensorProduct.comm k X.space (Y.space ⊗[k] Z.space)).toLinearMap))
          (associatorSeries Y Z X Φ)) =
      LinearSeries.comp
        (associatorSeries X Y Z (legMapSeries ![some 2, some 0, some 1] Φ *
          legMapSeries ![some 0, some 1, some 1] R * Φ))
        (LinearSeries.const ((TensorProduct.comm k X.space (Y.space ⊗[k] Z.space)).trans
          (TensorProduct.assoc k Y.space Z.space X.space)).toLinearMap) ∧
    LinearSeries.comp (B := (Y.space ⊗[k] X.space) ⊗[k] Z.space)
        (fun N ↦ (LinearSeries.comp (actSeries (pairAction X Y) R)
          (LinearSeries.const (TensorProduct.comm k X.space Y.space).toLinearMap)
              N).rTensor Z.space)
        (LinearSeries.comp (B := Y.space ⊗[k] (X.space ⊗[k] Z.space)) (associatorSeries Y X Z Φ)
          (fun N ↦ (LinearSeries.comp (actSeries (pairAction X Z) R)
            (LinearSeries.const (TensorProduct.comm k X.space Z.space).toLinearMap) N).lTensor
              Y.space)) =
      LinearSeries.comp
        (associatorSeries X Y Z (legMapSeries ![some 0, none, some 1] R *
          legMapSeries ![some 1, some 0, some 2] Φ * legMapSeries ![some 0, some 1, none] R))
        (LinearSeries.const ((TensorProduct.comm k X.space (Y.space ⊗[k] Z.space)).trans
          (TensorProduct.assoc k Y.space Z.space X.space)).toLinearMap) := by
  obtain ⟨hs, -, hc, -⟩ := tripleAction_permute X Y Z Φ
  rw [← LinearSeries.comp_rTensor, ← LinearSeries.comp_lTensor, (const_whisker _).1,
    (const_whisker _).2, pairAction_whiskerRight]
  simp only [associatorSeries_eq, LinearSeries.comp_assoc, const_comp_const]
  constructor
  · rw [← LinearSeries.comp_assoc (LinearSeries.const _) (pairRight X Y Z R), pairRight_eq,
      LinearSeries.comp_assoc, const_comp_const_assoc,
      ← LinearSeries.comp_assoc (LinearSeries.const _) (actSeries (tripleAction Y Z X) Φ), ← hc]
    simp only [LinearSeries.comp_assoc, const_comp_const]
    simp only [legMapSeries, ← LinearSeries.comp_assoc, ← actSeries_mul]
    exact congrArg (LinearSeries.comp _) (congrArg LinearSeries.const
      (TensorProduct.ext_threefold fun a b c ↦ rfl))
  · rw [← LinearSeries.comp_assoc (LinearSeries.const _) (actSeries (tripleAction Y X Z) Φ), ← hs]
    simp only [LinearSeries.comp_assoc, const_comp_const_assoc]
    rw [show (TensorProduct.assoc k Y.space X.space Z.space).toLinearMap ∘ₗ
        (TensorProduct.comm k X.space Y.space).toLinearMap.rTensor Z.space = moveFirst X Y Z from
        rfl,
      ← LinearSeries.comp_assoc (LinearSeries.const (moveFirst X Y Z)),
      ← (pairAction_outer X Y Z R).1]
    simp only [LinearSeries.comp_assoc, const_comp_const]
    simp only [legMapSeries, ← LinearSeries.comp_assoc, ← actSeries_mul]
    exact congrArg (LinearSeries.comp _) (congrArg LinearSeries.const
      (TensorProduct.ext_threefold fun a b c ↦ rfl))

theorem associatorSeries_hexagon_reverse {Ψ : PowerSeries (EnvelopingPower k g 3)}
    {R : PowerSeries (EnvelopingPower k g 2)}
    (hh : legMapSeries ![some 1, some 2, some 0] Ψ * legMapSeries ![some 0, some 0, some 1] R * Ψ =
      legMapSeries ![some 0, none, some 1] R * legMapSeries ![some 0, some 2, some 1] Ψ *
        legMapSeries ![none, some 0, some 1] R) :
    LinearSeries.comp (LinearSeries.comp
      (LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).symm.toLinearMap)
      (actSeries (tripleAction X Y Z) Ψ))
        (LinearSeries.comp (LinearSeries.comp (pairLeft X Y Z R)
          (LinearSeries.const (TensorProduct.comm k (X.space ⊗[k] Y.space) Z.space).toLinearMap))
          (LinearSeries.comp
            (LinearSeries.const (TensorProduct.assoc k Z.space X.space Y.space).symm.toLinearMap)
            (actSeries (tripleAction Z X Y) Ψ))) =
      LinearSeries.comp (B := X.space ⊗[k] (Z.space ⊗[k] Y.space))
        (fun N ↦ (LinearSeries.comp (actSeries (pairAction Y Z) R)
          (LinearSeries.const (TensorProduct.comm k Y.space Z.space).toLinearMap)
              N).lTensor X.space)
        (LinearSeries.comp (B := (X.space ⊗[k] Z.space) ⊗[k] Y.space) (LinearSeries.comp
          (LinearSeries.const (TensorProduct.assoc k X.space Z.space Y.space).symm.toLinearMap)
          (actSeries (tripleAction X Z Y) Ψ))
          (fun N ↦ (LinearSeries.comp (actSeries (pairAction X Z) R)
            (LinearSeries.const (TensorProduct.comm k X.space Z.space).toLinearMap) N).rTensor
              Y.space)) := by
  obtain ⟨-, hm, -, hc⟩ := tripleAction_permute X Y Z Ψ
  rw [pairLeft_eq, ← LinearSeries.comp_rTensor, ← LinearSeries.comp_lTensor,
    (const_whisker _).1, (const_whisker _).2, lTensor_actSeries_pairAction]
  simp only [LinearSeries.comp_assoc, const_comp_const_assoc]
  rw [LinearMap.comp_assoc _ _ (TensorProduct.assoc k X.space Z.space Y.space).symm.toLinearMap,
    show (TensorProduct.assoc k X.space Z.space Y.space).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k Y.space Z.space).toLinearMap.lTensor X.space ∘ₗ
        (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap = moveLast X Y Z from rfl,
    ← LinearSeries.comp_assoc (LinearSeries.const (moveLast X Y Z)), ← hm,
    LinearSeries.comp_assoc, ← LinearSeries.comp_assoc (LinearSeries.const (moveLast X Y Z)),
    ← (pairAction_outer X Y Z R).2, ← hc]
  simp only [LinearSeries.comp_assoc, const_comp_const]
  simp only [legMapSeries] at hh ⊢
  simp only [← LinearSeries.comp_assoc (actSeries _ _), ← actSeries_mul, hh]
  exact congrArg (LinearSeries.comp _) (congrArg (LinearSeries.comp _) (congrArg
    LinearSeries.const (TensorProduct.ext_threefold fun a b c ↦ rfl)))

/-- An invariant invertible `Φ` with middle counit `1` satisfying the pentagon and an invariant
invertible `R` satisfying both hexagons are the constraints of a braided monoidal structure on
topologically free modules. -/
theorem exists_braided_of_relations (Φ : (PowerSeries (EnvelopingPower k g 3))ˣ)
    (R : (PowerSeries (EnvelopingPower k g 2))ˣ) (hΦ : IsInvariantSeries Φ.val)
    (hR : IsInvariantSeries R.val) (hε : legMapSeries ![some 0, some 2] Φ.val = 1)
    (hp : legMapSeries ![none, some 0, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 2, none] Φ.val =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ.val *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ.val)
    (hf : legMapSeries ![some 2, some 0, some 1] Φ.val *
        legMapSeries ![some 0, some 1, some 1] R.val * Φ.val =
      legMapSeries ![some 0, none, some 1] R.val *
        legMapSeries ![some 1, some 0, some 2] Φ.val *
        legMapSeries ![some 0, some 1, none] R.val)
    (hb : legMapSeries ![some 1, some 2, some 0] Φ⁻¹.val *
        legMapSeries ![some 0, some 0, some 1] R.val * Φ⁻¹.val =
      legMapSeries ![some 0, none, some 1] R.val *
        legMapSeries ![some 0, some 2, some 1] Φ⁻¹.val *
        legMapSeries ![none, some 0, some 1] R.val) :
    ∃ (α : ∀ X Y Z : TopologicallyFreeModule k g, tensor (tensor X Y) Z ≅ tensor X (tensor Y Z))
      (c : ∀ X Y : TopologicallyFreeModule k g, tensor X Y ≅ tensor Y X)
      (M : MonoidalCategory (TopologicallyFreeModule k g))
      (B : @BraidedCategory (TopologicallyFreeModule k g) _ M),
      (∀ X Y Z, (α X Y Z).hom.series = associatorSeries X Y Z Φ.val) ∧
        (∀ X Y, (c X Y).hom.series = braidingSeries X Y R.val) ∧
        M.toMonoidalCategoryStruct = tensorStruct α ∧
        ∀ X Y, HEq (B.braiding X Y) (c X Y) := by
  let α (X Y Z : TopologicallyFreeModule k g) : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
    tripleIso X Y Z Φ hΦ ≪≫ assocIso X Y Z
  have hα : ∀ X Y Z, (α X Y Z).hom.series = associatorSeries X Y Z Φ.val := fun X Y Z ↦
    (associatorSeries_eq X Y Z Φ.val).symm
  let M₀ := monoidal k g
  let M : MonoidalCategory (TopologicallyFreeModule k g) :=
    { tensorStruct α with
      tensorHom_def := M₀.tensorHom_def
      id_tensorHom_id := M₀.id_tensorHom_id
      tensorHom_comp_tensorHom := M₀.tensorHom_comp_tensorHom
      whiskerLeft_id := M₀.whiskerLeft_id
      id_whiskerRight := M₀.id_whiskerRight
      associator_naturality := fun f₁ f₂ f₃ ↦ associator_natural _ _ _ Φ hΦ f₁ f₂ f₃
      leftUnitor_naturality := M₀.leftUnitor_naturality
      rightUnitor_naturality := M₀.rightUnitor_naturality
      pentagon := fun W X Y Z ↦ hom_ext <| by
        change LinearSeries.comp (fun N ↦ ((α W X Y).hom.series N).rTensor Z.space)
            (LinearSeries.comp (α W (tensor X Y) Z).hom.series
              fun N ↦ ((α X Y Z).hom.series N).lTensor W.space) =
          LinearSeries.comp (α (tensor W X) Y Z).hom.series (α W X (tensor Y Z)).hom.series
        simp only [hα]
        exact associatorSeries_pentagon W X Y Z hp
      triangle := fun X Y ↦ by
        have h := @MonoidalCategory.triangle _ _ M₀ X Y
        change ((tripleIso X (unit k g) Y Φ hΦ).hom ≫ (assocIso X (unit k g) Y).hom) ≫
          whiskerLeft X (leftUnitor Y).hom = whiskerRight (rightUnitor X).hom Y
        rw [Category.assoc]
        refine (congrArg (_ ≫ ·) h).trans (hom_ext ?_)
        change LinearSeries.comp (actSeries (tripleAction X (unit k g) Y) Φ.val)
            (fun N ↦ (LinearSeries.const (TensorProduct.rid k X.space).toLinearMap N).rTensor
              Y.space) =
          fun N ↦ (LinearSeries.const (TensorProduct.rid k X.space).toLinearMap N).rTensor Y.space
        rw [(const_whisker _).1]
        refine (actSeries_tripleAction_unit X Y Φ.val).2.1.trans ?_
        rw [hε, actSeries_one, const_comp_const, LinearMap.id_comp] }
  refine ⟨α, fun X Y ↦ pairIso X Y R hR ≪≫ flipIso X Y, M,
    @BraidedCategory.mk _ _ M (fun X Y ↦ pairIso X Y R hR ≪≫ flipIso X Y)
      (fun X {_ _} f ↦ braiding_natural_right X _ f R hR)
      (fun {_ _} f Z ↦ braiding_natural_left _ Z f R hR) ?_ ?_,
    hα, fun X Y ↦ ?_, rfl, fun _ _ ↦ HEq.rfl⟩
  · intro X Y Z
    refine hom_ext ?_
    change LinearSeries.comp (α X Y Z).hom.series
        (LinearSeries.comp (LinearSeries.comp (pairRight X Y Z R.val)
          (LinearSeries.const (TensorProduct.comm k X.space (Y.space ⊗[k] Z.space)).toLinearMap))
          (α Y Z X).hom.series) =
      LinearSeries.comp (B := (Y.space ⊗[k] X.space) ⊗[k] Z.space)
        (fun N ↦ (LinearSeries.comp (actSeries (pairAction X Y) R.val)
          (LinearSeries.const (TensorProduct.comm k X.space Y.space).toLinearMap)
              N).rTensor Z.space)
        (LinearSeries.comp (B := Y.space ⊗[k] (X.space ⊗[k] Z.space)) (α Y X Z).hom.series
          (fun N ↦ (LinearSeries.comp (actSeries (pairAction X Z) R.val)
            (LinearSeries.const (TensorProduct.comm k X.space Z.space).toLinearMap) N).lTensor
              Y.space))
    simp only [hα]
    obtain ⟨h₁, h₂⟩ := associatorSeries_braiding X Y Z Φ.val R.val
    rw [hf] at h₁
    exact h₁.trans h₂.symm
  · intro X Y Z
    exact hom_ext (associatorSeries_hexagon_reverse X Y Z hb)
  · funext N
    exact congrFun (LinearSeries.comp_const _ _) N

end Relations

section Field

variable {k : Type u} [Field k] [CharZero k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- Over a field of characteristic zero the relations make a braided monoidal pair. -/
theorem isBraidedMonoidalPair_of_relations (Φ : (PowerSeries (EnvelopingPower k g 3))ˣ)
    (R : (PowerSeries (EnvelopingPower k g 2))ˣ) (hΦ : IsInvariantSeries Φ.val)
    (hR : IsInvariantSeries R.val) (hε : legMapSeries ![some 0, some 2] Φ.val = 1)
    (hp : legMapSeries ![none, some 0, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 2, none] Φ.val =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ.val *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ.val)
    (hf : legMapSeries ![some 2, some 0, some 1] Φ.val *
        legMapSeries ![some 0, some 1, some 1] R.val * Φ.val =
      legMapSeries ![some 0, none, some 1] R.val *
        legMapSeries ![some 1, some 0, some 2] Φ.val *
        legMapSeries ![some 0, some 1, none] R.val)
    (hb : legMapSeries ![some 1, some 2, some 0] Φ⁻¹.val *
        legMapSeries ![some 0, some 0, some 1] R.val * Φ⁻¹.val =
      legMapSeries ![some 0, none, some 1] R.val *
        legMapSeries ![some 0, some 2, some 1] Φ⁻¹.val *
        legMapSeries ![none, some 0, some 1] R.val) :
    IsBraidedMonoidalPair Φ.val R.val :=
  exists_braided_of_relations Φ R hΦ hR hε hp hf hb

omit [CharZero k] in
/-- A series in three legs is determined by its action on the regular module. -/
theorem associatorSeries_regular_injective :
    Function.Injective (associatorSeries (regular k g) (regular k g) (regular k g)) := by
  intro u v huv
  let e : ((regular k g).space ⊗[k] (regular k g).space) ⊗[k] (regular k g).space :=
    ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) ⊗ₜ[k]
      (1 : UniversalEnvelopingAlgebra k g)
  have he : tensorMul (tensorMul (single (k := k) (g := g) (0 : Fin 3)).toLinearMap
      (single 1).toLinearMap) (single 2).toLinearMap e = 1 := by
    change single 0 1 * single 1 1 * single 2 1 = 1
    rw [map_one, map_one, map_one, one_mul, one_mul]
  refine PowerSeries.ext fun N ↦ ?_
  have h := (tensorMul_associatorSeries_regular u N e).symm.trans ((congrArg _
    (LinearMap.congr_fun (congrFun huv N) e)).trans (tensorMul_associatorSeries_regular v N e))
  rwa [he, mul_one, mul_one] at h

omit [CharZero k] in
theorem comp_const_injective {A B C : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (e : B ≃ₗ[k] C) {f f' : ℕ → A →ₗ[k] B}
    (h : LinearSeries.comp f (LinearSeries.const e.toLinearMap) =
      LinearSeries.comp f' (LinearSeries.const e.toLinearMap)) : f = f' := by
  rw [LinearSeries.comp_const, LinearSeries.comp_const] at h
  exact funext fun N ↦ LinearMap.ext fun v ↦ e.injective (LinearMap.congr_fun (congrFun h N) v)

theorem hexagon_of_isBraidedMonoidalPair {Φ : PowerSeries (EnvelopingPower k g 3)}
    {R : PowerSeries (EnvelopingPower k g 2)} (h : IsBraidedMonoidalPair Φ R) :
    legMapSeries ![some 2, some 0, some 1] Φ * legMapSeries ![some 0, some 1, some 1] R * Φ =
      legMapSeries ![some 0, none, some 1] R * legMapSeries ![some 1, some 0, some 2] Φ *
        legMapSeries ![some 0, some 1, none] R := by
  let U := regular k g
  have hh := (pentagon_and_hexagon U U U U h).2
  have hb : ∀ P Q : TopologicallyFreeModule k g, braidingSeries P Q R =
      LinearSeries.comp (actSeries (pairAction P Q) R)
        (LinearSeries.const (TensorProduct.comm k P.space Q.space).toLinearMap) := fun P Q ↦
    (LinearSeries.comp_const _ _).symm
  simp only [hb] at hh
  obtain ⟨h₁, h₂⟩ := associatorSeries_braiding U U U Φ R
  exact associatorSeries_regular_injective (comp_const_injective _ (h₁.symm.trans (hh.trans h₂)))

/-- The associativity constraint of a braided monoidal pair is trivial next to the unit. -/
theorem actSeries_unit_of_isBraidedMonoidalPair {Φ : PowerSeries (EnvelopingPower k g 3)}
    {R : PowerSeries (EnvelopingPower k g 2)} (h : IsBraidedMonoidalPair Φ R)
    (X Y : TopologicallyFreeModule k g) :
    LinearSeries.comp (actSeries (tripleAction (unit k g) X Y) Φ)
        (LinearSeries.const ((TensorProduct.lid k X.space).toLinearMap.rTensor Y.space)) =
      LinearSeries.const ((TensorProduct.lid k X.space).toLinearMap.rTensor Y.space) ∧
    LinearSeries.comp (actSeries (tripleAction X (unit k g) Y) Φ)
        (LinearSeries.const ((TensorProduct.rid k X.space).toLinearMap.rTensor Y.space)) =
      LinearSeries.const ((TensorProduct.rid k X.space).toLinearMap.rTensor Y.space) ∧
    LinearSeries.comp (actSeries (tripleAction X Y (unit k g)) Φ)
        (LinearSeries.const (TensorProduct.rid k (X.space ⊗[k] Y.space)).toLinearMap) =
      LinearSeries.const (TensorProduct.rid k (X.space ⊗[k] Y.space)).toLinearMap := by
  obtain ⟨α, c, M, B, hα, hc, hM, hB⟩ := h
  have ht := @MonoidalCategory.triangle _ _ M X Y
  have hl := @MonoidalCategory.leftUnitor_tensor_hom _ _ M X Y
  have hr := @MonoidalCategory.rightUnitor_tensor_hom _ _ M X Y
  obtain @⟨S, _, _, _, _, _, _, _, _, _, _⟩ := M
  change S = tensorStruct α at hM
  subst hM
  have hl' : (α (unit k g) X Y).hom ≫ (leftUnitor (tensor X Y)).hom =
      whiskerRight (leftUnitor X).hom Y := (Iso.eq_inv_comp _).1 hl
  have t₁ := congrArg TopologicallyFreeModule.Hom.series ht
  have t₀ := congrArg TopologicallyFreeModule.Hom.series hl'
  have t₂ := congrArg TopologicallyFreeModule.Hom.series hr.symm
  change LinearSeries.comp (α X (unit k g) Y).hom.series
      (fun N ↦ (LinearSeries.const (TensorProduct.lid k Y.space).toLinearMap N).lTensor X.space) =
    fun N ↦ (LinearSeries.const (TensorProduct.rid k X.space).toLinearMap N).rTensor Y.space at t₁
  change LinearSeries.comp (α (unit k g) X Y).hom.series
      (LinearSeries.const (TensorProduct.lid k (X.space ⊗[k] Y.space)).toLinearMap) =
    fun N ↦ (LinearSeries.const (TensorProduct.lid k X.space).toLinearMap N).rTensor Y.space at t₀
  change LinearSeries.comp (α X Y (unit k g)).hom.series
      (fun N ↦ (LinearSeries.const (TensorProduct.rid k Y.space).toLinearMap N).lTensor X.space) =
    LinearSeries.const (TensorProduct.rid k (X.space ⊗[k] Y.space)).toLinearMap at t₂
  simp only [hα, associatorSeries_eq, (const_whisker _).1, (const_whisker _).2] at t₀ t₁ t₂
  have key : ∀ {A B C : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      [AddCommGroup C] [Module k C] {T : ℕ → Module.End k A} {a : A →ₗ[k] B} {b : B →ₗ[k] C}
      {η : A →ₗ[k] C},
      LinearSeries.comp (LinearSeries.comp T (LinearSeries.const a)) (LinearSeries.const b) =
          LinearSeries.const η →
        b ∘ₗ a = η → LinearSeries.comp T (LinearSeries.const η) = LinearSeries.const η := by
    intro A B C _ _ _ _ _ _ T a b η e he
    rwa [LinearSeries.comp_assoc, const_comp_const, he] at e
  exact ⟨key t₀ (TensorProduct.ext_threefold fun (r : k) a b ↦ TensorProduct.smul_tmul' r a b),
    key t₁ (TensorProduct.ext_threefold fun a (r : k) b ↦ (TensorProduct.smul_tmul r a b).symm),
    key t₂ (TensorProduct.ext_threefold fun a b (r : k) ↦ TensorProduct.tmul_smul r a b)⟩

/-- The associator of a braided monoidal pair has counit `1` in each leg. -/
theorem counit_of_isBraidedMonoidalPair {Φ : PowerSeries (EnvelopingPower k g 3)}
    {R : PowerSeries (EnvelopingPower k g 2)} (h : IsBraidedMonoidalPair Φ R) (i : Fin 3) :
    legMapSeries (fun j : Fin 2 ↦ some (i.succAbove j)) Φ = 1 := by
  let U := regular k g
  obtain ⟨e₀, e₁, e₂⟩ := actSeries_unit_of_isBraidedMonoidalPair h U U
  obtain ⟨d₀, d₁, d₂⟩ := actSeries_tripleAction_unit U U Φ
  have cancel : ∀ {A : Type u} [AddCommGroup A] [Module k A]
      (e : A ≃ₗ[k] U.space ⊗[k] U.space) (f : Fin 2 → Option (Fin 3)),
      LinearSeries.comp (LinearSeries.const e.toLinearMap)
          (actSeries (pairAction U U) (legMapSeries f Φ)) =
        LinearSeries.const e.toLinearMap → legMapSeries f Φ = 1 := fun {A} _ _ e f he ↦ by
    have hp : actSeries (pairAction U U) (legMapSeries f Φ) = LinearSeries.const LinearMap.id := by
      rw [LinearSeries.const_comp] at he
      refine funext fun N ↦ LinearMap.ext fun v ↦ ?_
      obtain ⟨w, rfl⟩ := e.surjective v
      refine (LinearMap.congr_fun (congrFun he N) w).trans ?_
      simp only [LinearSeries.const]
      split_ifs <;> rfl
    have hw := pairAction_whiskerRight U U U (legMapSeries f Φ)
    rw [hp, (const_whisker _).1, LinearMap.rTensor_id, ← actSeries_one (tripleAction U U U)] at hw
    have hi := associatorSeries_regular_injective (funext fun N ↦ congrArg
      (LinearMap.comp (TensorProduct.assoc k U.space U.space U.space).toLinearMap)
      (congrFun hw N) : associatorSeries U U U 1 =
        associatorSeries U U U (legMapSeries ![some 0, some 1, none] (legMapSeries f Φ)))
    have hleft : (legMap ![some 0, some 1]).comp (legMap ![some 0, some 1, none]) =
        AlgHom.id k (EnvelopingPower k g 2) :=
      algHom_ext fun c y ↦ by
        fin_cases c <;>
          simp [legMap, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_three]
    have h' := congrArg (legMapSeries ![some 0, some 1]) hi
    rw [map_one] at h'
    refine Eq.trans (PowerSeries.ext fun N ↦ ?_) h'.symm
    simp only [legMapSeries, PowerSeries.coeff_map]
    exact (AlgHom.congr_fun hleft _).symm
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · rw [show (fun j : Fin 2 ↦ some ((0 : Fin 3).succAbove j)) = ![some 1, some 2] by decide]
    exact cancel (LinearEquiv.rTensor U.space (TensorProduct.lid k U.space)) _ (d₀.symm.trans e₀)
  · rw [show (fun j : Fin 2 ↦ some ((1 : Fin 3).succAbove j)) = ![some 0, some 2] by decide]
    exact cancel (LinearEquiv.rTensor U.space (TensorProduct.rid k U.space)) _ (d₁.symm.trans e₁)
  · rw [show (fun j : Fin 2 ↦ some ((2 : Fin 3).succAbove j)) = ![some 0, some 1] by decide]
    exact cancel (TensorProduct.rid k (U.space ⊗[k] U.space)) _ (d₂.symm.trans e₂)

/-- An invariant `R` with the two coproduct rules gives a pair with the trivial associator. -/
theorem isBraidedMonoidalPair_one (R : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (hinv : ∀ i, IsInvariant (PowerSeries.coeff i R.val))
    (hr : legMapSeries ![some 0, some 1, some 1] R.val =
      legMapSeries ![some 0, none, some 1] R.val * legMapSeries ![some 0, some 1, none] R.val)
    (hl : legMapSeries ![some 0, some 0, some 1] R.val =
      legMapSeries ![some 0, none, some 1] R.val * legMapSeries ![none, some 0, some 1] R.val) :
    IsBraidedMonoidalPair (1 : PowerSeries (EnvelopingPower k g 3)) R.val := by
  refine isBraidedMonoidalPair_of_relations 1 R (fun i x ↦ ?_) hinv ?_ ?_ ?_ ?_
  · rw [Units.val_one, PowerSeries.coeff_one]
    split_ifs
    exacts [Commute.one_right _, Commute.zero_right _]
  all_goals simp [hr, hl]

/-- An abelian Lie algebra has the trivial associator for every tensor. -/
theorem isBraidedMonoidalPair_abelian [IsLieAbelian g] (t : g ⊗[k] g) :
    IsBraidedMonoidalPair (1 : PowerSeries (EnvelopingPower k g 3)) (halfExp t) := by
  have he : halfExp t = expOf (k := k) (placeTwo 0 1 t) := rfl
  have hz : expOf (k := k) (0 : EnvelopingPower k g 2) = 1 :=
    PowerSeries.ext fun m ↦ by cases m <;> simp [expOf, PowerSeries.coeff_one]
  refine isBraidedMonoidalPair_one
    ⟨halfExp t, expOf (k := k) (-placeTwo 0 1 t),
      by rw [he, ← expOf_add (Commute.neg_right (Commute.refl _)), add_neg_cancel, hz],
      by rw [he, ← expOf_add (Commute.neg_left (Commute.refl _)), neg_add_cancel, hz]⟩
    (fun i x ↦ commute_of_abelian _ _) ?_ ?_
  · simp only [legMapSeries, map_halfExp]
    rw [(legMap_placeTwo t).1, (legMap_placeTwo t).2.2.1, (legMap_placeTwo t).2.2.2.1]
    exact expOf_add (commute_of_abelian _ _)
  · simp only [legMapSeries, map_halfExp]
    rw [(legMap_placeTwo t).2.1, (legMap_placeTwo t).2.2.1, (legMap_placeTwo t).2.2.2.2]
    exact expOf_add (commute_of_abelian _ _)

end Field

end Canon.FiniteType.BraidedPair
