/-
Tensor products of modules of two levels.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxTriple
import Canon.Lemmas.ConformalBlock.Integrable.RootLoops

/-!
# Blocks are multiplicative in the level

The tensor product of two modules of the affine algebra has the sum of the levels, and the
product of two blocks at three points is a block of the tensor products.

## Main definitions

* `LieAlgebra.AffineLaurent.LevelModule.tensor`: the tensor product.

## Main results

* `LieAlgebra.AffineLaurent.exists_pow_tensor`: local nilpotence.
* `CFT.Propagation.exists_conformalBlocks_tensor`: the product of two blocks.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ₁ ℓ₂ ℓ : ℂ}
  {M₁ : Type*} [AddCommGroup M₁] [Module ℂ M₁] {M₂ : Type*} [AddCommGroup M₂] [Module ℂ M₂]

/-- **The tensor product** of modules of two levels. -/
def LevelModule.tensor (ρ₁ : LevelModule hκ hκs ℓ₁ M₁) (ρ₂ : LevelModule hκ hκs ℓ₂ M₂)
    (hℓ : ℓ₁ + ℓ₂ = ℓ) : LevelModule hκ hκs ℓ (M₁ ⊗[ℂ] M₂) :=
  ⟨{ toLinearMap := LinearMap.rTensorHom M₂ ∘ₗ ρ₁.toLieHom.toLinearMap +
        LinearMap.lTensorHom M₁ ∘ₗ ρ₂.toLieHom.toLinearMap
     map_lie' := fun {u v} => TensorProduct.ext' fun a b => by
      show TensorProduct.map (ρ₁.toLieHom ⁅u, v⁆) LinearMap.id (a ⊗ₜ b) +
        TensorProduct.map LinearMap.id (ρ₂.toLieHom ⁅u, v⁆) (a ⊗ₜ b) = _
      simp [LieHom.map_lie, LieRing.of_associative_ring_bracket, Module.End.mul_apply,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel }, TensorProduct.ext' fun a b => by
    show TensorProduct.map (ρ₁.toLieHom (center hκ hκs)) LinearMap.id (a ⊗ₜ b) +
      TensorProduct.map LinearMap.id (ρ₂.toLieHom (center hκ hκs)) (a ⊗ₜ b) = _
    simp [ρ₁.map_center, ρ₂.map_center, ← hℓ, add_smul, TensorProduct.smul_tmul']⟩

variable (ρ₁ : LevelModule hκ hκs ℓ₁ M₁) (ρ₂ : LevelModule hκ hκs ℓ₂ M₂) (hℓ : ℓ₁ + ℓ₂ = ℓ)

/-- An element of the affine algebra on a product of vectors. -/
theorem tensor_apply_tmul (u : AffineLaurent κ hκ hκs) (a : M₁) (b : M₂) :
    (ρ₁.tensor ρ₂ hℓ).toLieHom u (a ⊗ₜ b) =
      ρ₁.toLieHom u a ⊗ₜ b + a ⊗ₜ ρ₂.toLieHom u b := rfl

/-- **Local nilpotence** passes to tensor products. -/
theorem exists_pow_tensor {u : AffineLaurent κ hκ hκs}
    (h₁ : ∀ a, ∃ p, (ρ₁.toLieHom u ^ p) a = 0) (h₂ : ∀ b, ∃ q, (ρ₂.toLieHom u ^ q) b = 0)
    (w : M₁ ⊗[ℂ] M₂) : ∃ r, ((ρ₁.tensor ρ₂ hℓ).toLieHom u ^ r) w = 0 := by
  have key : ∀ r p q, ∀ a b, p + q ≤ r → (ρ₁.toLieHom u ^ p) a = 0 →
      (ρ₂.toLieHom u ^ q) b = 0 → ((ρ₁.tensor ρ₂ hℓ).toLieHom u ^ r) (a ⊗ₜ b) = 0 := by
    intro r
    induction r with
    | zero =>
      intro p q a b hpq ha _
      obtain rfl : p = 0 := by omega
      simp [show a = 0 by simpa using ha]
    | succ r ih =>
      intro p q a b hpq ha hb
      rcases p with _ | p
      · rw [show a = 0 by simpa using ha, TensorProduct.zero_tmul, map_zero]
      rcases q with _ | q
      · rw [show b = 0 by simpa using hb, TensorProduct.tmul_zero, map_zero]
      rw [pow_succ, Module.End.mul_apply, tensor_apply_tmul, map_add,
        ih p (q + 1) _ b (by omega) (by rwa [pow_succ, Module.End.mul_apply] at ha) hb,
        ih (p + 1) q a _ (by omega) ha (by rwa [pow_succ, Module.End.mul_apply] at hb), add_zero]
  induction w with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a b =>
    obtain ⟨p, hp⟩ := h₁ a
    obtain ⟨q, hq⟩ := h₂ b
    exact ⟨p + q, key _ p q a b le_rfl hp hq⟩
  | add x y hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    refine ⟨p + q, ?_⟩
    rw [map_add, Module.End.pow_map_zero_of_le (Nat.le_add_right p q) hp,
      Module.End.pow_map_zero_of_le (Nat.le_add_left q p) hq, add_zero]

end LieAlgebra.AffineLaurent

namespace CFT.Propagation

open LieAlgebra LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ₁ ℓ₂ ℓ : ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {H : Option (Option Unit) → Type*} [∀ j, AddCommGroup (H j)]
  [∀ j, Module ℂ (H j)] {H' : Option (Option Unit) → Type*} [∀ j, AddCommGroup (H' j)]
  [∀ j, Module ℂ (H' j)] {P : InsertionData X (Option (Option Unit))}

/-- **The product of two blocks** is a block of the tensor products. -/
theorem exists_conformalBlocks_tensor (ρ : ∀ j, AffineLaurent.LevelModule hκ hκs ℓ₁ (H j))
    (σ : ∀ j, AffineLaurent.LevelModule hκ hκs ℓ₂ (H' j)) (hℓ : ℓ₁ + ℓ₂ = ℓ)
    {φ : Module.Dual ℂ (⨂[ℂ] j, H j)} (hφ : φ ∈ conformalBlocks P ρ)
    {χ : Module.Dual ℂ (⨂[ℂ] j, H' j)} (hχ : χ ∈ conformalBlocks P σ) :
    ∃ ψ ∈ conformalBlocks P (fun j => (ρ j).tensor (σ j) hℓ), ∀ m m' a a' w w',
      threePointForm (H := fun j => H j ⊗[ℂ] H' j) ψ (m ⊗ₜ m') (a ⊗ₜ a') (w ⊗ₜ w') =
        threePointForm φ m a w * threePointForm χ m' a' w' := by
  let T : H none ⊗[ℂ] H' none →ₗ[ℂ] H (some none) ⊗[ℂ] H' (some none) →ₗ[ℂ]
      H (some (some ())) ⊗[ℂ] H' (some (some ())) →ₗ[ℂ] ℂ :=
    LinearMap.llcomp ℂ _ _ _ (TensorProduct.dualDistrib ℂ (H (some (some ())))
        (H' (some (some ())))) ∘ₗ
      TensorProduct.homTensorHomMap (RingHom.id ℂ) _ _ _ _ ∘ₗ
        TensorProduct.map (threePointForm φ) (threePointForm χ)
  have hT : ∀ m m' a a' w w', T (m ⊗ₜ m') (a ⊗ₜ a') (w ⊗ₜ w') =
      threePointForm φ m a w * threePointForm χ m' a' w' := fun m m' a a' w w' => by
    simp [T]
  refine ⟨ofThreePoint T, mem_conformalBlocks_iff_threePointForm.2 fun c hc x => ?_,
    fun m m' a a' w w' => by rw [threePointForm_ofThreePoint, hT]⟩
  have h₁ := fun m a w => (mem_conformalBlocks_iff_threePointForm (ρ := ρ)).1 hφ c hc x m a w
  have h₂ := fun m a w => (mem_conformalBlocks_iff_threePointForm (ρ := σ)).1 hχ c hc x m a w
  rw [threePointForm_ofThreePoint]
  intro M A W
  induction M with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply]
    linear_combination hp + hq
  | tmul m m' =>
    induction A with
    | zero => simp
    | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply]
      linear_combination hp + hq
    | tmul a a' =>
      induction W with
      | zero => simp
      | add p q hp hq =>
        simp only [map_add]
        linear_combination hp + hq
      | tmul w w' =>
        simp only [op, tensor_apply_tmul, map_add, LinearMap.add_apply, hT]
        linear_combination (threePointForm χ m' a' w') * h₁ m a w +
          (threePointForm φ m a w) * h₂ m' a' w'

end CFT.Propagation

end
