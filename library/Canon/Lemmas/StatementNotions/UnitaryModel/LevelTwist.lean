/-
The twist of a tilting module at the root of unity `exp(πi/l)`.
-/
import Canon.Lemmas.Hopf.FDRepGroupAlgebra
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.Tilting.LowRank.Twist
import Canon.Tilting.RibbonStructure

/-!
# The twist at `exp(πi/l)`

Let `C` be the Cartan datum of a simple Lie algebra, `D` the determinant of its Cartan matrix and
`s = exp(πi/(l D))`, so that `q = s ^ D = exp(πi/l)`.  A twist `θ` of the ribbon structure of the
tilting modules at `q` that acts as a scalar on a tilting module of highest weight `x` acts there as
`q ^ (x, x + 2ρ)`, as one sees on a vector of weight `x`.

## Main results

* `StatementNotions.UnitaryModel.eq_exp_of_twist_app_eq`: the scalar is `exp(πi (x, x + 2ρ) / l)`.
* `StatementNotions.UnitaryModel.twist_app_of_simple`: so the twist of a simple tilting module is
  this scalar;
* `StatementNotions.UnitaryModel.twist_app_of_mem_alcove`: and so is that of a tilting module whose
  highest weight lies in the alcove.
-/

namespace StatementNotions.UnitaryModel

open QuantumGroup CategoryTheory MonoidalCategory Tilting

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- With `s = exp(πi/(l D))`, the number `s ^ (D (x, x) + 2 D (x, ρ))` is
`exp(πi (x, x + 2ρ) / l)`. -/
theorem zpow_scaledWeightForm_eq_exp (hC : C.IsSimple) {l : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (l * C.index))) (x : I → ℤ) :
    (s : ℂ) ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) =
      Complex.exp (Real.pi * Complex.I * (C.weightForm x (x + 2 • C.rho) : ℂ) / l) := by
  have hD : (C.index : ℂ) ≠ 0 := by exact_mod_cast C.index_ne_zero hC.1
  have hx : ∀ y : I → ℤ, (C.scaledWeightForm x y : ℂ) = C.index * (C.weightForm x y : ℂ) :=
    fun y => by exact_mod_cast (hC.index_mul_weightForm x y).symm
  rw [hs, ← Complex.exp_int_mul, two_nsmul, C.weightForm_add_right, C.weightForm_add_right]
  push_cast
  rw [hx, hx]
  congr 1
  rcases eq_or_ne (l : ℂ) 0 with hl | hl
  · simp [hl]
  · field_simp
    ring

/-- A twist of the ribbon structure at `q = exp(πi/l)` that acts on a tilting module of highest
weight `x` as the scalar `a` has `a = exp(πi (x, x + 2ρ) / l)`. -/
theorem eq_exp_of_twist_app_eq (hC : C.IsSimple) {l : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (l * C.index))) [Fact C.IsFiniteType]
    {c : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
    {θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (isTilting C (s ^ C.index)).FullSubcategory}
    (hrib : IsRibbonStructure C s c θ) {x : I → ℤ}
    {T : (isTilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) {a : ℂ}
    (ha : (θ.hom.app T).hom = a • 𝟙 T.obj) :
    a = Complex.exp (Real.pi * Complex.I * (C.weightForm x (x + 2 • C.rho) : ℂ) / l) := by
  obtain ⟨_, hβ, -⟩ := hrib.exists_braidedCategory_isRibbon
  obtain rfl : (fun X Y => β_ X Y) = c := funext fun X => funext fun Y => hβ X Y
  obtain ⟨w, hw⟩ := (Fact.out : C.IsFiniteType).exists_isLongestWord
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hT.2.2.1
  have h := twist_apply_of_maximal C s hC.1 hw hT.1.1 hv fun y hy hyx =>
    (hC.1.eq_of_sub_mem_closure (hT.2.2.2 y hy) hyx).symm
  rw [← hrib.twist_hom_val hw T, ha, Units.val_zpow_eq_zpow_val,
    zpow_scaledWeightForm_eq_exp hC hs] at h
  exact smul_left_injective ℂ hv0 h

/-- **The twist of a simple tilting module** at `q = exp(πi/l)`: on a simple tilting module of
highest weight `x` every twist of the ribbon structure is the scalar `q ^ (x, x + 2ρ)`. -/
theorem twist_app_of_simple (hC : C.IsSimple) {l : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (l * C.index))) [Fact C.IsFiniteType]
    {c : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
    {θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (isTilting C (s ^ C.index)).FullSubcategory}
    (hrib : IsRibbonStructure C s c θ) {x : I → ℤ}
    {T : (isTilting C (s ^ C.index)).FullSubcategory} (h : Simple T.obj)
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    θ.hom.app T =
      Complex.exp (Real.pi * Complex.I * (C.weightForm x (x + 2 • C.rho) : ℂ) / l) • 𝟙 T := by
  obtain ⟨a, ha⟩ := (Hopf.FDRep.isSimpleObject_of_simple T.obj).2 (θ.hom.app T).hom
  rw [Algebra.algebraMap_eq_smul_one] at ha
  rw [← eq_exp_of_twist_app_eq hC hs hrib hT ha.symm]
  exact ObjectProperty.hom_ext _ ha.symm

/-- **The twist of a tilting module of the alcove** at `q = exp(πi/l)`: on an indecomposable tilting
module whose highest weight `x` lies in the alcove every twist of the ribbon structure is the scalar
`q ^ (x, x + 2ρ)`. -/
theorem twist_app_of_mem_alcove (hC : C.IsSimple) {l : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (l * C.index))) [Fact C.IsFiniteType]
    {c : ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory, X ⊗ Y ≅ Y ⊗ X}
    {θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (isTilting C (s ^ C.index)).FullSubcategory}
    (hrib : IsRibbonStructure C s c θ) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : (isTilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    θ.hom.app T =
      Complex.exp (Real.pi * Complex.I * (C.weightForm x (x + 2 • C.rho) : ℂ) / l) • 𝟙 T := by
  obtain ⟨a, ha⟩ := hT.exists_eq_smul_id_of_mem_alcove C hC s hx (θ.hom.app T).hom
  rw [← eq_exp_of_twist_app_eq hC hs hrib hT ha]
  exact ObjectProperty.hom_ext _ ha

end StatementNotions.UnitaryModel
