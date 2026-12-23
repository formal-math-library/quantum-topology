import Canon.Other.Proofs.Category.Fusion.FPDim
import Canon.Other.Proofs.Lemmas.Category.BasedRing.FPDim

/-!
# Properties of Frobenius–Perron dimensions in fusion categories

The Frobenius–Perron dimension of objects is multiplicative, additive, equal to one on the unit
object, at least one on simple objects and invariant under duality.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

noncomputable section

namespace Canon

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

theorem fpDim_congr {X Y : C} (e : X ≅ Y) : fpDim k X = fpDim k Y := by
  rw [fpDim, fpDim, GrothendieckRing.classOf_congr k e]

theorem fpDim_unit : fpDim k (𝟙_ C) = 1 := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  have := Fintype.ofFinite (SimpleClass C)
  rw [fpDim, ← GrothendieckRing.one_eq_classOf k,
    BasedRing.fpDim_one (GrothendieckRing.isFusionRing k C)]

theorem fpDim_tensor (X Y : C) : fpDim k (X ⊗ Y) = fpDim k X * fpDim k Y := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  have := Fintype.ofFinite (SimpleClass C)
  rw [fpDim, fpDim, fpDim, GrothendieckRing.classOf_tensor,
    BasedRing.fpDim_mul (GrothendieckRing.isFusionRing k C)]

theorem fpDim_biproduct [HasFiniteBiproducts C] {J : Type} [Fintype J] (f : J → C) :
    fpDim k (⨁ f) = ∑ j, fpDim k (f j) := by
  simp only [fpDim]
  rw [← map_sum, ← GrothendieckRing.classOf_biproduct]

theorem one_le_fpDim_of_simple (X : C) [Simple X] : 1 ≤ fpDim k X := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  have := Fintype.ofFinite (SimpleClass C)
  rw [fpDim, GrothendieckRing.classOf_simple]
  exact BasedRing.one_le_fpDim_basis (GrothendieckRing.isFusionRing k C) _

theorem fpDim_rightDual (X : C) : fpDim k (Xᘁ) = fpDim k X := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  have := Fintype.ofFinite (SimpleClass C)
  rw [fpDim, fpDim, ← GrothendieckRing.constr_dualClass_classOf k X (Xᘁ)]
  have h : (BasedRing.fpDim (GrothendieckRing.basis k C)).comp
      ((GrothendieckRing.basis k C).constr ℤ fun u =>
        GrothendieckRing.basis k C (GrothendieckRing.dualClass k u)) =
      BasedRing.fpDim (GrothendieckRing.basis k C) :=
    (GrothendieckRing.basis k C).ext fun s => by
      rw [LinearMap.comp_apply, Module.Basis.constr_basis,
        BasedRing.fpDim_dual (GrothendieckRing.isBasedInvolution_dualClass k)]
  exact LinearMap.congr_fun h _

/-- The Frobenius–Perron dimension of a category is at least its rank. -/
theorem simpleRank_le_fpDimCategory : (simpleRank C : ℝ) ≤ fpDimCategory k C := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  have := Fintype.ofFinite (SimpleClass C)
  rw [simpleRank, Nat.card_eq_fintype_card]
  exact BasedRing.card_le_fpDimTotal (GrothendieckRing.isFusionRing k C)

/-- An integral fusion category is weakly integral. -/
theorem isWeaklyIntegralFusion_of_isIntegralFusion (h : IsIntegralFusion k C) :
    IsWeaklyIntegralFusion k C := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  have := Fintype.ofFinite (SimpleClass C)
  choose n hn using h
  refine ⟨∑ s : SimpleClass C, n s.rep ^ 2, ?_⟩
  rw [fpDimCategory_eq_finsum, finsum_eq_sum_of_fintype]
  simp [hn]

end Canon
