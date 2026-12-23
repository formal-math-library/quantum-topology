/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Transport.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RepresentationTheory.FDRep

open CategoryTheory Limits MonoidalCategory TensorProduct

noncomputable section

namespace Canon.Models

/-- Pairs of coordinate spaces `(ℚ^(⊕ p), ℚ^(⊕ q))` with the pointwise `⊗`: a small model of
finite-dimensional modules over `ℚ × ℚ`. -/
structure FinPair : Type where
  /-- The dimension of the first part. -/
  p : ℕ
  /-- The dimension of the second part. -/
  q : ℕ

namespace FinPair

/-- The first part `Fin p →₀ ℚ`. -/
abbrev E (X : FinPair) : Type := Fin X.p →₀ ℚ
/-- The second part `Fin q →₀ ℚ`. -/
abbrev O (X : FinPair) : Type := Fin X.q →₀ ℚ

/-- Morphisms are pairs of `ℚ`-linear maps, composed part by part. -/
instance : Category FinPair where
  Hom X Y := (X.E →ₗ[ℚ] Y.E) × (X.O →ₗ[ℚ] Y.O)
  id _ := (LinearMap.id, LinearMap.id)
  comp f g := (g.1 ∘ₗ f.1, g.2 ∘ₗ f.2)

/-- Morphisms agreeing on both parts are equal. -/
theorem hom_ext {X Y : FinPair} {f g : X ⟶ Y} (h1 : f.1 = g.1) (h2 : f.2 = g.2) : f = g :=
  Prod.ext h1 h2

/-- Morphisms add part by part. -/
instance (X Y : FinPair) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup ((X.E →ₗ[ℚ] Y.E) × (X.O →ₗ[ℚ] Y.O)))
/-- `ℚ` acts on morphisms part by part. -/
instance (X Y : FinPair) : Module ℚ (X ⟶ Y) :=
  inferInstanceAs (Module ℚ ((X.E →ₗ[ℚ] Y.E) × (X.O →ₗ[ℚ] Y.O)))

/-- `FinPair` is preadditive. -/
instance : Preadditive FinPair where
  add_comp _ _ _ f f' g :=
    Prod.ext (LinearMap.comp_add f.1 f'.1 g.1) (LinearMap.comp_add f.2 f'.2 g.2)
  comp_add _ _ _ f g g' :=
    Prod.ext (LinearMap.add_comp f.1 g'.1 g.1) (LinearMap.add_comp f.2 g'.2 g.2)

/-- `FinPair` is `ℚ`-linear. -/
instance : Linear ℚ FinPair where
  smul_comp _ _ _ c f g := Prod.ext (LinearMap.comp_smul g.1 c f.1) (LinearMap.comp_smul g.2 c f.2)
  comp_smul _ _ _ f c g := Prod.ext (LinearMap.smul_comp c g.1 f.1) (LinearMap.smul_comp c g.2 f.2)

/-- The coordinate isomorphism `ℚ^m ⊗ ℚ^n ≃ ℚ^(m n)`, `eᵢ ⊗ eⱼ ↦ e_{(i, j)}`. -/
noncomputable def κ (m n : ℕ) : (Fin m →₀ ℚ) ⊗[ℚ] (Fin n →₀ ℚ) ≃ₗ[ℚ] (Fin (m * n) →₀ ℚ) :=
  (finsuppTensorFinsupp' ℚ (Fin m) (Fin n)).trans (Finsupp.domLCongr finProdFinEquiv)

/-- The coordinate isomorphism `ℚ ≃ ℚ^1`. -/
noncomputable def κ₁ : ℚ ≃ₗ[ℚ] (Fin 1 →₀ ℚ) :=
  (Finsupp.uniqueLinearEquiv ℚ ℚ (0 : Fin 1)).symm

/-- `FinPair` as pairs of vector spaces. -/
def G : FinPair ⥤ ModuleCat.{0} ℚ × ModuleCat.{0} ℚ where
  obj X := (ModuleCat.of ℚ X.E, ModuleCat.of ℚ X.O)
  map f := (ModuleCat.ofHom f.1, ModuleCat.ofHom f.2)

/-- `G` is fully faithful, with the preimage written out. -/
def fullyFaithfulG : G.FullyFaithful where
  preimage φ := (φ.1.hom, φ.2.hom)

/-- `G` is faithful. -/
instance : G.Faithful := fullyFaithfulG.faithful

/-- `G` is full. -/
instance : G.Full := fullyFaithfulG.full

/-- The tensor product of objects, `(p, q) ⊗ (p', q') = (p p', q q')`. -/
abbrev tens (X Y : FinPair) : FinPair := ⟨X.p * Y.p, X.q * Y.q⟩

/-- `G X ⊗ G Y ≅ G (X ⊗ Y)`, the coordinate isomorphisms `κ` on both parts. -/
noncomputable def μIso (X Y : FinPair) : G.obj X ⊗ G.obj Y ≅ G.obj (tens X Y) :=
  Iso.prod (κ X.p Y.p).toModuleIso (κ X.q Y.q).toModuleIso

/-- `𝟙 ≅ G (1, 1)`. -/
noncomputable def εIso : 𝟙_ (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) ≅ G.obj ⟨1, 1⟩ :=
  Iso.prod κ₁.toModuleIso κ₁.toModuleIso

/-- The monoidal data of `FinPair`: `(p, q) ⊗ (p', q') = (p p', q q')`, unit `(1, 1)`; on
morphisms the conjugates of `⊗`, the associator and the unitors of `Vect` by `κ`, on each part. -/
noncomputable instance : MonoidalCategoryStruct FinPair where
  tensorObj := tens
  whiskerLeft X _ _ f :=
    fullyFaithfulG.preimage ((μIso _ _).inv ≫ (G.obj X ◁ G.map f) ≫ (μIso _ _).hom)
  whiskerRight f Y :=
    fullyFaithfulG.preimage ((μIso _ _).inv ≫ (G.map f ▷ G.obj Y) ≫ (μIso _ _).hom)
  tensorHom f g :=
    fullyFaithfulG.preimage ((μIso _ _).inv ≫ (G.map f ⊗ₘ G.map g) ≫ (μIso _ _).hom)
  tensorUnit := ⟨1, 1⟩
  associator X Y Z := fullyFaithfulG.preimageIso
    (((μIso _ _).symm ≪≫ ((μIso _ _).symm ⊗ᵢ .refl _)) ≪≫ α_ (G.obj X) (G.obj Y) (G.obj Z) ≪≫
      ((.refl _ ⊗ᵢ μIso _ _) ≪≫ μIso _ _))
  leftUnitor X := fullyFaithfulG.preimageIso
    (((μIso _ _).symm ≪≫ (εIso.symm ⊗ᵢ .refl _)) ≪≫ λ_ (G.obj X))
  rightUnitor X := fullyFaithfulG.preimageIso
    (((μIso _ _).symm ≪≫ (.refl _ ⊗ᵢ εIso.symm)) ≪≫ ρ_ (G.obj X))

/-- `G` carries the hand-written data to that of `Vect × Vect`, through `μIso`. -/
noncomputable def inducingData : Monoidal.InducingFunctorData G where
  μIso := μIso
  whiskerLeft_eq _ _ _ _ := fullyFaithfulG.map_preimage _
  whiskerRight_eq _ _ := fullyFaithfulG.map_preimage _
  tensorHom_eq _ _ := fullyFaithfulG.map_preimage _
  εIso := εIso
  associator_eq _ _ _ := fullyFaithfulG.map_preimage _
  leftUnitor_eq _ := fullyFaithfulG.map_preimage _
  rightUnitor_eq _ := fullyFaithfulG.map_preimage _

/-- `FinPair` is monoidal: the hand-written data, the laws checked through `G`. -/
noncomputable instance : MonoidalCategory FinPair := Monoidal.induced G inducingData

/-- `G : FinPair ⥤ Vect × Vect` is monoidal. -/
noncomputable instance : G.Monoidal := Monoidal.fromInducedMonoidal G inducingData

/-- The tensor product of objects, on its parts. -/
theorem tensorObj_def (X Y : FinPair) : X ⊗ Y = ⟨X.p * Y.p, X.q * Y.q⟩ := rfl

/-- The unit is `(1, 1)`. -/
theorem tensorUnit_def : 𝟙_ FinPair = ⟨1, 1⟩ := rfl

/-- Left whiskering, first part. -/
theorem whiskerLeft_fst (X : FinPair) {Y Z : FinPair} (f : Y ⟶ Z) :
    (X ◁ f).1 = (κ X.p Z.p).toLinearMap ∘ₗ f.1.lTensor X.E ∘ₗ (κ X.p Y.p).symm.toLinearMap :=
  rfl

/-- Left whiskering, second part. -/
theorem whiskerLeft_snd (X : FinPair) {Y Z : FinPair} (f : Y ⟶ Z) :
    (X ◁ f).2 = (κ X.q Z.q).toLinearMap ∘ₗ f.2.lTensor X.O ∘ₗ (κ X.q Y.q).symm.toLinearMap :=
  rfl

/-- Right whiskering, first part. -/
theorem whiskerRight_fst {X Y : FinPair} (f : X ⟶ Y) (Z : FinPair) :
    (f ▷ Z).1 = (κ Y.p Z.p).toLinearMap ∘ₗ f.1.rTensor Z.E ∘ₗ (κ X.p Z.p).symm.toLinearMap :=
  rfl

/-- Right whiskering, second part. -/
theorem whiskerRight_snd {X Y : FinPair} (f : X ⟶ Y) (Z : FinPair) :
    (f ▷ Z).2 = (κ Y.q Z.q).toLinearMap ∘ₗ f.2.rTensor Z.O ∘ₗ (κ X.q Z.q).symm.toLinearMap :=
  rfl

/-- The parts of a sum are the sums of the parts. -/
theorem add_parts {X Y : FinPair} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 ∧ (f + g).2 = f.2 + g.2 :=
  ⟨rfl, rfl⟩

/-- The parts of a multiple are the multiples of the parts. -/
theorem smul_parts {X Y : FinPair} (r : ℚ) (f : X ⟶ Y) :
    (r • f).1 = r • f.1 ∧ (r • f).2 = r • f.2 :=
  ⟨rfl, rfl⟩

/-- The parts of zero are zero. -/
theorem zero_parts (X Y : FinPair) : (0 : X ⟶ Y).1 = 0 ∧ (0 : X ⟶ Y).2 = 0 := ⟨rfl, rfl⟩

/-- `⊗` on `FinPair` is additive in each variable. -/
instance : MonoidalPreadditive FinPair where
  whiskerLeft_zero {X Y Z} := hom_ext
    (by rw [whiskerLeft_fst, (zero_parts Y Z).1, (zero_parts _ _).1, LinearMap.lTensor_zero,
      LinearMap.zero_comp, LinearMap.comp_zero])
    (by rw [whiskerLeft_snd, (zero_parts Y Z).2, (zero_parts _ _).2, LinearMap.lTensor_zero,
      LinearMap.zero_comp, LinearMap.comp_zero])
  zero_whiskerRight {X Y Z} := hom_ext
    (by rw [whiskerRight_fst, (zero_parts Y Z).1, (zero_parts _ _).1, LinearMap.rTensor_zero,
      LinearMap.zero_comp, LinearMap.comp_zero])
    (by rw [whiskerRight_snd, (zero_parts Y Z).2, (zero_parts _ _).2, LinearMap.rTensor_zero,
      LinearMap.zero_comp, LinearMap.comp_zero])
  whiskerLeft_add {X Y Z} f g := hom_ext
    (by rw [(add_parts _ _).1, whiskerLeft_fst, whiskerLeft_fst, whiskerLeft_fst,
      (add_parts f g).1, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add])
    (by rw [(add_parts _ _).2, whiskerLeft_snd, whiskerLeft_snd, whiskerLeft_snd,
      (add_parts f g).2, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add])
  add_whiskerRight {Z X Y} f g := hom_ext
    (by rw [(add_parts _ _).1, whiskerRight_fst, whiskerRight_fst, whiskerRight_fst,
      (add_parts f g).1, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add])
    (by rw [(add_parts _ _).2, whiskerRight_snd, whiskerRight_snd, whiskerRight_snd,
      (add_parts f g).2, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add])

/-- `⊗` on `FinPair` is `ℚ`-linear in each variable. -/
instance : MonoidalLinear ℚ FinPair where
  whiskerLeft_smul X {Y Z} r f := hom_ext
    (by rw [(smul_parts _ _).1, whiskerLeft_fst, whiskerLeft_fst, (smul_parts r f).1,
      LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul])
    (by rw [(smul_parts _ _).2, whiskerLeft_snd, whiskerLeft_snd, (smul_parts r f).2,
      LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul])
  smul_whiskerRight r {X Y} f Z := hom_ext
    (by rw [(smul_parts _ _).1, whiskerRight_fst, whiskerRight_fst, (smul_parts r f).1,
      LinearMap.rTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul])
    (by rw [(smul_parts _ _).2, whiskerRight_snd, whiskerRight_snd, (smul_parts r f).2,
      LinearMap.rTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul])

/-- ROW T6: `End(𝟙_FinPair)` has dimension `2` over `ℚ` (the pointwise `⊗`, not a convolution). -/
theorem finrank_end_tensorUnit : Module.finrank ℚ (𝟙_ FinPair ⟶ 𝟙_ FinPair) = 2 := by
  change Module.finrank ℚ (((Fin 1 →₀ ℚ) →ₗ[ℚ] (Fin 1 →₀ ℚ)) ×
    ((Fin 1 →₀ ℚ) →ₗ[ℚ] (Fin 1 →₀ ℚ))) = 2
  rw [Module.finrank_prod, Module.finrank_linearMap, Module.finrank_finsupp_self,
    Fintype.card_fin]

end FinPair

end Canon.Models

end
