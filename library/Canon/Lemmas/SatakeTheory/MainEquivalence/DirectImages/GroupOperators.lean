import Canon.Lemmas.InvariantTheory.Comodule.RowProjection
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Operators from an action of a group on an object

Let a linearly reductive group act on an object of a linear category.  The functionals on its
coordinate ring act on the object, and the rows that transform by a comatrix are a summand of a
power of the object.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsFunctionObject`: functions on the group with values in an object.
* `SatakeTheory.MainEquivalence.exists_operators`: the operators of an action.
* `SatakeTheory.MainEquivalence.exists_rowObject`: the rows for a comatrix.
-/

noncomputable section

open CategoryTheory Limits TensorProduct Coalgebra HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {C : Type*} [Category* C]
  [Preadditive C] [Linear k C] {X X₂ X₃ : C}

/-- The object `X₂` consists of the functions on the group with values in `X`. -/
def IsFunctionObject (c : X ⟶ X₂) (s : H →ₐ[k] End X₂) : Prop :=
  ∀ (Z : C) (f : H →ₗ[k] (X ⟶ Z)), ∃! g : X₂ ⟶ Z, ∀ h, c ≫ (s h).asHom ≫ g = f h

/-- **An action of the group gives operators**: a functional on the coordinate ring is applied to
the functions on the group that the action `e` makes of `X`. -/
theorem exists_operators {c e : X ⟶ X₂} {c₂ a d : X₂ ⟶ X₃} {r : X₂ ⟶ X} {s : H →ₐ[k] End X₂}
    {t : H ⊗[k] H →ₐ[k] End X₃} (hc : IsFunctionObject c s)
    (hc₂ : IsFunctionObject c₂ (t.comp Algebra.TensorProduct.includeRight))
    (hc₂' : ∀ h, (s h).asHom ≫ c₂ = c₂ ≫ (t (h ⊗ₜ 1)).asHom)
    (ha : ∀ h, (s h).asHom ≫ a = a ≫ (t (1 ⊗ₜ h)).asHom) (hac : c ≫ a = e ≫ c₂)
    (hd : ∀ h, (s h).asHom ≫ d = d ≫ (t (comul h)).asHom) (hdc : c ≫ d = c ≫ c₂)
    (had : e ≫ a = e ≫ d) (hr : ∀ h, (s h).asHom ≫ r = counit (R := k) h • r)
    (hrc : c ≫ r = 𝟙 X) (hre : e ≫ r = 𝟙 X) :
    ∃ T : (H →ₗ[k] k) →ₗ[k] (X ⟶ X),
      (∀ ξ, ∃ κ : X₂ ⟶ X, (∀ h, c ≫ (s h).asHom ≫ κ = ξ h • 𝟙 X) ∧ T ξ = e ≫ κ) ∧
        T counit = 𝟙 X ∧ ∀ ξ η, T ξ ≫ T η =
          T (LinearMap.mul' k k ∘ₗ TensorProduct.map η ξ ∘ₗ comul) := by
  choose κ hκ hκ' using fun ξ : H →ₗ[k] k => hc X (ξ.smulRight (𝟙 X))
  choose κ₂ hκ₂ _ using fun ξ : H →ₗ[k] k => hc₂ X₂ (ξ.smulRight (𝟙 X₂))
  let T : (H →ₗ[k] k) →ₗ[k] (X ⟶ X) :=
    { toFun ξ := e ≫ κ ξ
      map_add' ξ η := by
        rw [← hκ' (ξ + η) (κ ξ + κ η) fun h => by simp [hκ, add_smul], Preadditive.comp_add]
      map_smul' z ξ := by
        rw [← hκ' (z • ξ) (z • κ ξ) fun h => by simp [hκ, mul_smul], Linear.comp_smul]
        rfl }
  refine ⟨T, fun ξ => ⟨κ ξ, hκ ξ, rfl⟩, ?_, fun ξ η => ?_⟩
  · rw [← hre]
    exact congrArg (e ≫ ·) (hκ' _ r fun h => by simp [hr, hrc]).symm
  -- the operators commute with the action
  have h₁ : κ ξ ≫ e = a ≫ κ₂ ξ := (hc X₂ (ξ.smulRight e)).unique (fun h => by
      simpa using congrArg (· ≫ e) (hκ ξ h)) fun h => by
    rw [reassoc_of% (ha h), reassoc_of% hac]
    exact (congrArg (e ≫ ·) (hκ₂ ξ h)).trans (by simp)
  have h₂ : d ≫ κ₂ ξ ≫ κ η = κ (LinearMap.mul' k k ∘ₗ TensorProduct.map η ξ ∘ₗ comul) := by
    have h₃ : Linear.leftComp k X (c ≫ c₂) ∘ₗ Linear.rightComp k X₃ (κ₂ ξ ≫ κ η) ∘ₗ t.toLinearMap =
        (LinearMap.mul' k k ∘ₗ TensorProduct.map η ξ).smulRight (𝟙 X) := by
      refine TensorProduct.ext' fun f g => ?_
      have h₄ : c₂ ≫ (t (f ⊗ₜ g)).asHom = (s f).asHom ≫ c₂ ≫ (t (1 ⊗ₜ g)).asHom := by
        rw [reassoc_of% (hc₂' f), ← one_mul f, ← mul_one g, ← Algebra.TensorProduct.tmul_mul_tmul,
          map_mul]
        simp [End.asHom, End.mul_def]
      have h₅ : c₂ ≫ (t (1 ⊗ₜ g)).asHom ≫ κ₂ ξ = ξ g • 𝟙 X₂ := hκ₂ ξ g
      have h₆ : c ≫ (s f).asHom ≫ κ η = η f • 𝟙 X := hκ η f
      change (c ≫ c₂) ≫ (t (f ⊗ₜ g)).asHom ≫ κ₂ ξ ≫ κ η = (η f * ξ g) • 𝟙 X
      rw [Category.assoc, reassoc_of% h₄, reassoc_of% h₅, mul_comm, mul_smul, ← h₆]
      simp
    refine hκ' _ _ fun h => ?_
    rw [reassoc_of% (hd h), reassoc_of% hdc]
    exact (Category.assoc _ _ _).symm.trans (LinearMap.congr_fun h₃ (comul h))
  calc (e ≫ κ ξ) ≫ e ≫ κ η = e ≫ (κ ξ ≫ e) ≫ κ η := by simp
    _ = (e ≫ a) ≫ κ₂ ξ ≫ κ η := by simp [h₁]
    _ = _ := by rw [had, Category.assoc, h₂]; rfl

/-- **The rows for a comatrix**, as a summand of a power. -/
theorem exists_rowObject [HasFiniteBiproducts C] [IsIdempotentComplete C]
    {T : (H →ₗ[k] k) →ₗ[k] (X ⟶ X)} (hT : ∀ ξ η, T ξ ≫ T η =
      T (LinearMap.mul' k k ∘ₗ TensorProduct.map η ξ ∘ₗ comul)) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (E : C) (ι : E ⟶ ⨁ fun _ : Fin n => X) (π : (⨁ fun _ : Fin n => X) ⟶ E), ι ≫ π = 𝟙 E ∧
      ∀ i j, biproduct.ι _ i ≫ π ≫ ι ≫ biproduct.π _ j = T (rowCoefficient μ c i j) := by
  let ξ := rowCoefficient μ c
  -- the coefficients are an idempotent matrix
  have h₁ (φ ψ : H →ₗ[k] k) : LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ =
      φ ∘ₗ (TensorProduct.rid k H).toLinearMap ∘ₗ ψ.lTensor H :=
    TensorProduct.ext' fun x y => by simp [mul_comm]
  have h₂ (i j) : ∑ l, LinearMap.mul' k k ∘ₗ TensorProduct.map (ξ l j) (ξ i l) ∘ₗ comul =
      ξ i j := by
    ext h
    have h₃ (l : Fin n) : LinearMap.mul' k k (TensorProduct.map (ξ l j) (ξ i l) (comul h)) =
        ∑ m, ξ i m h * μ (c m l * antipode k (c l j)) := by
      refine (LinearMap.congr_fun (h₁ _ _) _).trans
        ((congrArg (ξ l j) (rid_lTensor_rowCoefficient hμ hc i l h)).trans ?_)
      simp [ξ, rowCoefficient, mul_comm]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, h₃]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← map_sum, hc.sum_mul_antipode]
    simp [apply_ite μ, hμ.map_one]
  let P : (⨁ fun _ : Fin n => X) ⟶ ⨁ fun _ : Fin n => X := biproduct.matrix fun i j => T (ξ i j)
  have hP : P ≫ P = P := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp [P, biproduct.lift_desc, hT, ← map_sum, h₂]
  obtain ⟨E, ι, π, h, h'⟩ := IsIdempotentComplete.idempotents_split _ P hP
  refine ⟨E, ι, π, h, fun i j => ?_⟩
  rw [reassoc_of% h']
  simp [P, ξ]

end SatakeTheory.MainEquivalence

end
