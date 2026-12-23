/-
Modules induced along a map of differential graded algebras.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Additive
import Canon.Lemmas.StatementNotions.DerivedInduction.Action
import Canon.Lemmas.StatementNotions.DerivedInduction.Bar
import Canon.Lemmas.StatementNotions.DerivedInduction.Contraction
import Mathlib.Algebra.Homology.BifunctorHomotopy

/-!
# Induced modules

Let `ι : A ⟶ A'` be a map of differential graded algebras and `M` a module over `A`.  The total
complex of the bar complex of `A'` and `M` is a module over `A'`, the derived tensor product of `A'`
and `M` over `A`.

## Main definitions

* `StatementNotions.DerivedInduction.inducedModule ι act hact`: the complex.
* `StatementNotions.DerivedInduction.inducedAct ι act hact`: the action of `A'`.
* `StatementNotions.DerivedInduction.toInduced ι act hact`: the map from `M`.
-/

open CategoryTheory MonoidalCategory StatementNotions.ChainPairing
open scoped MonObj

universe u

noncomputable section

namespace StatementNotions.DerivedInduction

attribute [local instance] monoidalPreadditive

variable {R : Type u} [CommRing R] {A A' : Mon (ChainComplex (ModuleCat.{u} R) ℕ)} (ι : A ⟶ A')
  {M : ChainComplex (ModuleCat.{u} R) ℕ} {act : A.X ⊗ M ⟶ M}
  (hact : μ[A.X] ▷ M ≫ act = (α_ A.X A.X M).hom ≫ A.X ◁ act ≫ act)

/-- The action of `A` on `A'` from the right. -/
def rightMul : A'.X ⊗ A.X ⟶ A'.X :=
  A'.X ◁ ι.hom ≫ μ[A'.X]

theorem mul_rightMul : μ[A'.X] ▷ A.X ≫ rightMul ι =
    (α_ A'.X A'.X A.X).hom ≫ A'.X ◁ rightMul ι ≫ μ[A'.X] := by
  rw [rightMul, ← whisker_exchange_assoc, MonObj.mul_assoc]
  simp

theorem mul_hom : μ[A.X] ≫ ι.hom = ι.hom ▷ A.X ≫ rightMul ι := by
  rw [IsMonHom.mul_hom, tensorHom_def, Category.assoc, rightMul]

theorem rightMul_assoc : rightMul ι ▷ A.X ≫ rightMul ι =
    (α_ A'.X A.X A.X).hom ≫ A'.X ◁ μ[A.X] ≫ rightMul ι := by
  have h : A'.X ◁ μ[A.X] ≫ rightMul ι = A'.X ◁ (ι.hom ▷ A.X ≫ rightMul ι) ≫ μ[A'.X] := by
    rw [← mul_hom, rightMul, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h]
  conv_lhs => rw [rightMul, comp_whiskerRight, Category.assoc]
  rw [← rightMul, mul_rightMul]
  simp

/-- The bar complex of `A'` and a module over `A`. -/
abbrev inducedBar : ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ :=
  bar (rightMul_assoc ι) hact

/-- The **module induced** along a map of differential graded algebras. -/
def inducedModule : ChainComplex (ModuleCat.{u} R) ℕ :=
  tot (inducedBar ι hact)

/-- The **action** on an induced module. -/
def inducedAct : A'.X ⊗ inducedModule ι hact ⟶ inducedModule ι hact :=
  totAct (barAct (rightMul_assoc ι) hact μ[A'.X])
    (barAct_comp_d (rightMul_assoc ι) hact μ[A'.X] (mul_rightMul ι))

theorem inducedAct_assoc : μ[A'.X] ▷ inducedModule ι hact ≫ inducedAct ι hact =
    (α_ _ _ _).hom ≫ A'.X ◁ inducedAct ι hact ≫ inducedAct ι hact :=
  totAct_assoc _ _ (barAct_assoc (rightMul_assoc ι) hact μ[A'.X] (MonObj.mul_assoc A'.X))

/-- The map from a module to the induced one. -/
def toInduced : M ⟶ inducedModule ι hact :=
  unitFactor A'.X M ≫ column (inducedBar ι hact)

theorem barLevelMap_id {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] (B N : 𝒞) :
    ∀ q, barLevelMap (𝟙 B) (𝟙 N) q = 𝟙 (barLevel B N q)
  | 0 => rfl
  | q + 1 => by
    rw [barLevelMap, barLevelMap_id B N q]
    exact id_tensorHom_id _ _

/-- A deformation retract, tensored with a complex. -/
theorem exists_retraction_tensorHom {X X' : ChainComplex (ModuleCat.{u} R) ℕ} {i : X ⟶ X'}
    {r : X' ⟶ X} (hr : i ≫ r = 𝟙 X) (h : Homotopy (r ≫ i) (𝟙 X'))
    (Y : ChainComplex (ModuleCat.{u} R) ℕ) :
    ∃ s, (i ⊗ₘ 𝟙 Y) ≫ s = 𝟙 _ ∧ Nonempty (Homotopy (s ≫ (i ⊗ₘ 𝟙 Y)) (𝟙 _)) := by
  refine ⟨r ⊗ₘ 𝟙 Y, ?_, ⟨?_⟩⟩
  · rw [tensorHom_comp_tensorHom, hr, Category.comp_id, id_tensorHom_id]
  · rw [tensorHom_comp_tensorHom, Category.comp_id]
    exact (HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 Y) (curriedTensor (ModuleCat.{u} R))
      (.down ℕ)).trans (.ofEq (show (𝟙 X' ⊗ₘ 𝟙 Y) = 𝟙 (X' ⊗ Y) from id_tensorHom_id _ _))

/-- The bar complex of `A` itself in that of `A'`. -/
def selfInclusion : bar (MonObj.mul_assoc A.X) hact ⟶ inducedBar ι hact :=
  barMap (α := 𝟙 A.X) (f := 𝟙 M) (φ := ι.hom) (MonObj.mul_assoc A.X) hact (by simp) (by simp)
    (rightMul_assoc ι) hact ((mul_hom ι).trans (by simp))

theorem selfInclusion_f (q : ℕ) :
    (selfInclusion ι hact).f q = (ι.hom ⊗ₘ 𝟙 (barLevel A.X M q)) :=
  congrArg (ι.hom ⊗ₘ ·) (barLevelMap_id A.X M q)

/-- The columns of the bar complexes are equivalent if the algebras are. -/
theorem exists_retraction_selfInclusion {r : A'.X ⟶ A.X} (hr : ι.hom ≫ r = 𝟙 A.X)
    (h : Homotopy (r ≫ ι.hom) (𝟙 A'.X)) (q : ℕ) :
    ∃ s, (selfInclusion ι hact).f q ≫ s = 𝟙 _ ∧
      Nonempty (Homotopy (s ≫ (selfInclusion ι hact).f q) (𝟙 _)) :=
  (congrArg (fun g => ∃ s, g ≫ s = 𝟙 _ ∧ Nonempty (Homotopy (s ≫ g) (𝟙 _)))
    (selfInclusion_f ι hact q)).mpr (exists_retraction_tensorHom hr h _)

/-- **Induction along an equivalence**: if `A` is a deformation retract of `A'`, then a module over
`A` with a unit law is equivalent to the induced one. -/
theorem exists_homotopyEquiv_toInduced {r : A'.X ⟶ A.X} (hr : ι.hom ≫ r = 𝟙 A.X)
    (h : Homotopy (r ≫ ι.hom) (𝟙 A'.X)) (hunit : unitFactor A.X M ≫ act = 𝟙 M) :
    ∃ e : HomotopyEquiv M (inducedModule ι hact), e.hom = toInduced ι hact := by
  obtain ⟨r₁, h₁, ⟨H₁⟩⟩ := exists_retraction_column (barη_ε hact hunit)
    (barη_contraction hact hunit) (barContraction_zero hact hunit) (barContraction_succ hact)
  obtain ⟨r₂, h₂, ⟨H₂⟩⟩ := exists_retraction_mapTot (selfInclusion ι hact)
    (exists_retraction_selfInclusion ι hact hr h)
  let e₁ : HomotopyEquiv M _ := ⟨_, r₁, .ofEq h₁, H₁⟩
  let e₂ : HomotopyEquiv _ (inducedModule ι hact) := ⟨_, r₂, .ofEq h₂, H₂⟩
  refine ⟨e₁.trans e₂, ?_⟩
  show (barη hact ≫ column _) ≫ mapTot (selfInclusion ι hact) = _
  rw [Category.assoc, column_mapTot, ← Category.assoc]
  exact congrArg (· ≫ column (inducedBar ι hact))
    ((unitFactor_tensorHom (IsMonHom.one_hom ι.hom) (𝟙 M)).trans (Category.id_comp _))

end StatementNotions.DerivedInduction
