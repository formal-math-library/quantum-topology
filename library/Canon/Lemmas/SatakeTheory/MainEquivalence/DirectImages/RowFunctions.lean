import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.GroupOperators

/-!
# Functions on the rows for a comatrix

Let a linearly reductive group act on an object of a linear category and on an algebra that acts on
it.  On the rows for a comatrix an element of the algebra acts, after the projection, as its
invariant part.

## Main result

* `SatakeTheory.MainEquivalence.comp_rowObject`
-/

noncomputable section

open CategoryTheory Limits TensorProduct Coalgebra HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k H B : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C] {X X₂ : C} {c e : X ⟶ X₂}
  {s : H →ₐ[k] End X₂} (hc : IsFunctionObject c s) {T : (H →ₗ[k] k) →ₗ[k] (X ⟶ X)}
  (hT : ∀ ξ, ∃ κ : X₂ ⟶ X, (∀ h, c ≫ (s h).asHom ≫ κ = ξ h • 𝟙 X) ∧ T ξ = e ≫ κ)
  (hT' : ∀ ξ η, T ξ ≫ T η = T (LinearMap.mul' k k ∘ₗ TensorProduct.map η ξ ∘ₗ comul))
  {β : B →ₐ[k] End X} {β₂ : B ⊗[k] H →ₐ[k] End X₂} (hs : ∀ h, β₂ (1 ⊗ₜ h) = s h)
  (hβ : ∀ b, c ≫ (β₂ (b ⊗ₜ 1)).asHom = (β b).asHom ≫ c)

include hc hs hβ in
/-- Functions on the group with values in an object: contraction with a functional. -/
theorem functions_comp_contraction {ξ : H →ₗ[k] k} {κ : X₂ ⟶ X}
    (hκ : ∀ h, c ≫ (s h).asHom ≫ κ = ξ h • 𝟙 X) (b : B) (h : H) {κ' : X₂ ⟶ X}
    (hκ' : ∀ g, c ≫ (s g).asHom ≫ κ' = ξ (h * g) • 𝟙 X) :
    (β₂ (b ⊗ₜ h)).asHom ≫ κ = κ' ≫ (β b).asHom := by
  refine (hc X ((ξ ∘ₗ LinearMap.mulLeft k h).smulRight (β b).asHom)).unique (fun g => ?_)
    fun g => ?_
  · have h₁ : (s g).asHom ≫ (β₂ (b ⊗ₜ h)).asHom = (β₂ (b ⊗ₜ 1)).asHom ≫ (s (h * g)).asHom := by
      rw [← hs, ← hs]
      change β₂ (b ⊗ₜ h) * β₂ (1 ⊗ₜ g) = β₂ (1 ⊗ₜ (h * g)) * β₂ (b ⊗ₜ 1)
      rw [← map_mul, ← map_mul]
      simp
    rw [reassoc_of% h₁, reassoc_of% (hβ b), hκ]
    simp
  · rw [reassoc_of% (hκ' g)]
    simp

variable {ρ : B →ₐ[k] B ⊗[k] H} (hρ : ∀ b, e ≫ (β₂ (ρ b)).asHom = (β b).asHom ≫ e)
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) {n : ℕ} {c' : Fin n → Fin n → H}
  (hc' : FDComod.IsComatrix (k := k) c')

include hμ hc' in
/-- The coefficients of the projection, multiplied by a function in between. -/
theorem sum_rowCoefficient_mulLeft (i l : Fin n) (h : H) :
    ∑ j, LinearMap.mul' k k ∘ₗ TensorProduct.map (rowCoefficient μ c' j l ∘ₗ LinearMap.mulLeft k h)
      (rowCoefficient μ c' i j) ∘ₗ comul = μ h • rowCoefficient μ c' i l := by
  let ξ := rowCoefficient μ c'
  have h₁ (φ ψ : H →ₗ[k] k) : LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ =
      φ ∘ₗ (TensorProduct.rid k H).toLinearMap ∘ₗ ψ.lTensor H :=
    TensorProduct.ext' fun x y => by simp [mul_comm]
  ext g
  have h₃ (j : Fin n) : LinearMap.mul' k k (TensorProduct.map (ξ j l ∘ₗ LinearMap.mulLeft k h)
      (ξ i j) (comul g)) = ∑ m, ξ i m g * μ (h * (c' m j * antipode k (c' j l))) := by
    refine (LinearMap.congr_fun (h₁ _ _) _).trans ((congrArg (ξ j l ∘ₗ LinearMap.mulLeft k h)
      (rid_lTensor_rowCoefficient hμ hc' i j g)).trans ?_)
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => congrArg (ξ i m g * μ ·) ?_
    simp only [LinearMap.mulLeft_apply]
    ring
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  refine (Finset.sum_congr rfl fun j _ => h₃ j).trans ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, hc'.sum_mul_antipode]
  simp [ξ, apply_ite μ, mul_comm]

include hc hT hT' hs hβ hρ hμ hc'

/-- The entries of the product of the projection, a function and the projection. -/
theorem sum_comp_rowCoefficient (i l : Fin n) (b : B) :
    ∑ j, T (rowCoefficient μ c' i j) ≫ (β b).asHom ≫ T (rowCoefficient μ c' j l) =
      T (rowCoefficient μ c' i l) ≫ (β (TensorProduct.rid k B (μ.lTensor B (ρ b)))).asHom := by
  choose κ hκ hκ' using hT
  let ξ := rowCoefficient μ c'
  have key : ∑ j, Linear.leftComp k X (T (ξ i j) ≫ e) ∘ₗ Linear.rightComp k X₂ (κ (ξ j l)) ∘ₗ
      β₂.toLinearMap = Linear.leftComp k X (T (ξ i l)) ∘ₗ β.toLinearMap ∘ₗ
        (TensorProduct.rid k B).toLinearMap ∘ₗ μ.lTensor B := by
    refine TensorProduct.ext' fun b h => ?_
    have h₁ (j) : (T (ξ i j) ≫ e) ≫ (β₂ (b ⊗ₜ h)).asHom ≫ κ (ξ j l) =
        (T (ξ i j) ≫ T (ξ j l ∘ₗ LinearMap.mulLeft k h)) ≫ (β b).asHom := by
      rw [functions_comp_contraction hc hs hβ (hκ (ξ j l)) b h
        (hκ (ξ j l ∘ₗ LinearMap.mulLeft k h)), hκ' (ξ j l ∘ₗ LinearMap.mulLeft k h)]
      simp
    have h₂ : (β (μ h • b)).asHom = μ h • (β b).asHom := map_smul β _ _
    calc _ = ∑ j, (T (ξ i j) ≫ e) ≫ (β₂ (b ⊗ₜ h)).asHom ≫ κ (ξ j l) := by
          simp [End.asHom]
      _ = T (ξ i l) ≫ (β (μ h • b)).asHom := by
          simp_rw [h₁, hT']
          rw [← Preadditive.sum_comp, ← map_sum, sum_rowCoefficient_mulLeft hμ hc', map_smul, h₂]
          simp [ξ]
      _ = _ := congrArg (fun b => T (ξ i l) ≫ (β b).asHom) (by simp)
  calc _ = ∑ j, (T (ξ i j) ≫ e) ≫ (β₂ (ρ b)).asHom ≫ κ (ξ j l) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hκ' (rowCoefficient μ c' j l), ← reassoc_of% (hρ b)]
        simp [ξ]
    _ = _ := by simpa [End.asHom] using LinearMap.congr_fun key (ρ b)

/-- **Functions act on the rows through invariants**, after the projection. -/
theorem comp_rowObject [HasFiniteBiproducts C] {E : C} {ι : E ⟶ ⨁ fun _ : Fin n => X}
    {π : (⨁ fun _ : Fin n => X) ⟶ E} (h : ι ≫ π = 𝟙 E)
    (h' : ∀ i j, biproduct.ι _ i ≫ π ≫ ι ≫ biproduct.π _ j = T (rowCoefficient μ c' i j)) (b : B) :
    ι ≫ biproduct.map (fun _ => (β b).asHom) ≫ π = ι ≫ biproduct.map (fun _ =>
      (β (TensorProduct.rid k B (μ.lTensor B (ρ b)))).asHom) ≫ π := by
  let P : (⨁ fun _ : Fin n => X) ⟶ ⨁ fun _ : Fin n => X :=
    biproduct.matrix fun i j => T (rowCoefficient μ c' i j)
  have hP : π ≫ ι = P := biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by
    simpa [P] using h' i j
  have h₁ : P ≫ biproduct.map (fun _ => (β b).asHom) ≫ P = P ≫ biproduct.map fun _ =>
      (β (TensorProduct.rid k B (μ.lTensor B (ρ b)))).asHom := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun l => ?_
    simpa [P, biproduct.lift_desc] using
      sum_comp_rowCoefficient hc hT hT' hs hβ hρ hμ hc' i l b
  have h₂ (f : (⨁ fun _ : Fin n => X) ⟶ ⨁ fun _ : Fin n => X) : ι ≫ f ≫ π = ι ≫ P ≫ f ≫ π := by
    rw [← hP, Category.assoc, reassoc_of% h]
  have h₃ : π = P ≫ π := by rw [← hP, Category.assoc, h, Category.comp_id]
  rw [h₂, h₂ (biproduct.map _), ← reassoc_of% h₁, ← h₃]

end SatakeTheory.MainEquivalence

end
