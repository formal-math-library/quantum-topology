import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RightFactor
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RootSystem

/-!
# Square roots of the factors of a product of lines

When a product of two lines and one of its factors have square roots, so has the other factor, and
maps of these square roots come from one map of it.

## Main results

* `SatakeTheory.exists_second_square`, `SatakeTheory.exists_first_square`: the square roots;
* `SatakeTheory.exists_second_map`, `SatakeTheory.exists_first_map`: their maps.
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral LanglandsTheory.Hecke
open scoped TensorProduct

namespace SatakeTheory

section Lines

variable {R : Type u} [CommRing R] {L₁ L₂ L₃ : Type u} [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂] [AddCommGroup L₃] [Module R L₃] [Module.Invertible R L₁]

/-- **The square root of a quotient of lines** is the quotient of their square roots. -/
theorem exists_second_square {m : L₁ ⊗[R] L₂ →ₗ[R] L₃} (hm : Function.Bijective m)
    (M₁ M₃ : ModuleCat.{u} R) [Module.Invertible R M₁] [Module.Invertible R M₃]
    {s₁ : M₁ ⊗[R] M₁ →ₗ[R] L₁} (hs₁ : Function.Bijective s₁) {s₃ : M₃ ⊗[R] M₃ →ₗ[R] L₃}
    (hs₃ : Function.Bijective s₃) :
    ∃ (M₂ : ModuleCat.{u} R) (s₂ : M₂ ⊗[R] M₂ →ₗ[R] L₂) (μ : M₁ ⊗[R] M₂ ≃ₗ[R] M₃),
      Module.Invertible R M₂ ∧ Function.Bijective s₂ ∧ ∀ x₁ y₁ x₂ y₂,
        s₃ (μ (x₁ ⊗ₜ x₂) ⊗ₜ μ (y₁ ⊗ₜ y₂)) = m (s₁ (x₁ ⊗ₜ y₁) ⊗ₜ s₂ (x₂ ⊗ₜ y₂)) := by
  obtain ⟨M₂, h₂, ⟨μ⟩⟩ : ∃ M₂ : ModuleCat.{u} R, Module.Invertible R M₂ ∧
      Nonempty (M₁ ⊗[R] M₂ ≃ₗ[R] M₃) :=
    ⟨ModuleCat.of R (Module.Dual R M₁ ⊗[R] M₃), inferInstanceAs (Module.Invertible R (_ ⊗[R] _)),
      ⟨Module.Invertible.leftCancelEquiv M₃
        (TensorProduct.comm _ _ _ ≪≫ₗ Module.Invertible.linearEquiv R M₁)⟩⟩
  let e := TensorProduct.tensorTensorTensorComm R M₁ M₁ M₂ M₂ ≪≫ₗ TensorProduct.congr μ μ ≪≫ₗ
    LinearEquiv.ofBijective s₃ hs₃ ≪≫ₗ (LinearEquiv.ofBijective m hm).symm
  obtain ⟨s₂, hs₂, -⟩ := existsUnique_right_factor (σ := RingHom.id R)
    (M₁ := M₁ ⊗[R] M₁) (M₂ := M₂ ⊗[R] M₂) (N₂ := L₂) (r₁ := s₁)
    (top_unique fun z _ => Submodule.subset_span (hs₁.surjective z)) e.toLinearMap
  have key : (LinearMap.lTensor L₁ s₂).comp (LinearMap.rTensor (M₂ ⊗[R] M₂) s₁) =
    e.toLinearMap := TensorProduct.ext' fun a b => (hs₂ a b).symm
  refine ⟨M₂, s₂, μ, h₂, (Module.Invertible.lTensor_bijective_iff (R := R) (M := L₁)).1
    ((Function.Bijective.of_comp_iff _ ((LinearEquiv.ofBijective s₁ hs₁).rTensor _).bijective).1
      (show Function.Bijective ((LinearMap.lTensor L₁ s₂).comp (LinearMap.rTensor _ s₁)) from
        key ▸ e.bijective)), fun x₁ y₁ x₂ y₂ => ?_⟩
  exact ((LinearEquiv.ofBijective m hm).apply_symm_apply _).symm.trans
    (congrArg m (hs₂ (x₁ ⊗ₜ y₁) (x₂ ⊗ₜ y₂)))

/-- The same for the first factor. -/
theorem exists_first_square {m : L₂ ⊗[R] L₁ →ₗ[R] L₃} (hm : Function.Bijective m)
    (M₁ M₃ : ModuleCat.{u} R) [Module.Invertible R M₁] [Module.Invertible R M₃]
    {s₁ : M₁ ⊗[R] M₁ →ₗ[R] L₁} (hs₁ : Function.Bijective s₁) {s₃ : M₃ ⊗[R] M₃ →ₗ[R] L₃}
    (hs₃ : Function.Bijective s₃) :
    ∃ (M₂ : ModuleCat.{u} R) (s₂ : M₂ ⊗[R] M₂ →ₗ[R] L₂) (μ : M₂ ⊗[R] M₁ ≃ₗ[R] M₃),
      Module.Invertible R M₂ ∧ Function.Bijective s₂ ∧ ∀ x₂ y₂ x₁ y₁,
        s₃ (μ (x₂ ⊗ₜ x₁) ⊗ₜ μ (y₂ ⊗ₜ y₁)) = m (s₂ (x₂ ⊗ₜ y₂) ⊗ₜ s₁ (x₁ ⊗ₜ y₁)) := by
  obtain ⟨M₂, s₂, μ, h₂, hs₂, hμ⟩ := exists_second_square
    (m := m.comp (TensorProduct.comm R L₁ L₂).toLinearMap)
    (hm.comp (TensorProduct.comm R L₁ L₂).bijective) M₁ M₃ hs₁ hs₃
  exact ⟨M₂, s₂, TensorProduct.comm R M₂ M₁ ≪≫ₗ μ, h₂, hs₂, fun x₂ y₂ x₁ y₁ => hμ x₁ y₁ x₂ y₂⟩

end Lines

section Factors

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {M₁ M₂ M₃ L₁ L₂ L₃ N₁ N₂ N₃ K₁ K₂ K₃ : Type u}
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂] [AddCommGroup L₃] [Module R L₃]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S N₂] [AddCommGroup N₃] [Module S N₃]
  [AddCommGroup K₁] [Module S K₁] [AddCommGroup K₂] [Module S K₂] [AddCommGroup K₃] [Module S K₃]
  [Module.Invertible R M₁] [Module.Invertible S N₁] [Module.Invertible S K₁]
  {a₁ : M₁ ⊗[R] M₁ →ₗ[R] L₁} {a₂ : M₂ ⊗[R] M₂ →ₗ[R] L₂} {a₃ : M₃ ⊗[R] M₃ →ₗ[R] L₃}
  {b₁ : N₁ ⊗[S] N₁ →ₗ[S] K₁} {b₂ : N₂ ⊗[S] N₂ →ₗ[S] K₂} {b₃ : N₃ ⊗[S] N₃ →ₗ[S] K₃}
  {p₁ : L₁ →ₛₗ[σ] K₁} {p₂ : L₂ →ₛₗ[σ] K₂} {p₃ : L₃ →ₛₗ[σ] K₃}
  {r₁ : M₁ →ₛₗ[σ] N₁} {r₃ : M₃ →ₛₗ[σ] N₃}
  (ha₁ : Function.Surjective a₁) (hb₁ : Function.Surjective b₁)
  (hp₁ : Submodule.span S (Set.range p₁) = ⊤)
  (hr₁ : ∀ x y, b₁ (r₁ x ⊗ₜ r₁ y) = p₁ (a₁ (x ⊗ₜ y)))
  (hr₃ : ∀ x y, b₃ (r₃ x ⊗ₜ r₃ y) = p₃ (a₃ (x ⊗ₜ y)))

include ha₁ hb₁ hp₁ hr₁ hr₃

/-- **Maps of a product of lines and of its first factor that square to given maps come from one
map of the second factor**, which squares to a given map. -/
theorem exists_second_map {μ : M₁ ⊗[R] M₂ →ₗ[R] M₃} {ν : N₁ ⊗[S] N₂ →ₗ[S] N₃}
    (hν : Function.Bijective ν) {m : L₁ ⊗[R] L₂ →ₗ[R] L₃} {m' : K₁ ⊗[S] K₂ →ₗ[S] K₃}
    (hm' : Function.Injective m') (hm : ∀ x y, p₃ (m (x ⊗ₜ y)) = m' (p₁ x ⊗ₜ p₂ y))
    (hμ : ∀ x₁ y₁ x₂ y₂, a₃ (μ (x₁ ⊗ₜ x₂) ⊗ₜ μ (y₁ ⊗ₜ y₂)) = m (a₁ (x₁ ⊗ₜ y₁) ⊗ₜ a₂ (x₂ ⊗ₜ y₂)))
    (hν' : ∀ x₁ y₁ x₂ y₂,
      b₃ (ν (x₁ ⊗ₜ x₂) ⊗ₜ ν (y₁ ⊗ₜ y₂)) = m' (b₁ (x₁ ⊗ₜ y₁) ⊗ₜ b₂ (x₂ ⊗ₜ y₂))) :
    ∃ r₂ : M₂ →ₛₗ[σ] N₂, (∀ x y, b₂ (r₂ x ⊗ₜ r₂ y) = p₂ (a₂ (x ⊗ₜ y))) ∧
      (∀ x y, r₃ (μ (x ⊗ₜ y)) = ν (r₁ x ⊗ₜ r₂ y)) ∧
      ∀ r : M₂ →ₛₗ[σ] N₂, (∀ x y, r₃ (μ (x ⊗ₜ y)) = ν (r₁ x ⊗ₜ r y)) → r = r₂ := by
  have hspan : Submodule.span S (Set.range r₁) = ⊤ := span_range_of_square ha₁ hb₁ hp₁ hr₁
  let e := LinearEquiv.ofBijective ν hν
  obtain ⟨r₂, hr₂, hu⟩ := existsUnique_right_factor hspan
    (semilinearComp (ν := σ) e.symm.toLinearMap (semilinearComp (ν := σ) r₃ μ fun _ => rfl)
      fun _ => rfl)
  replace hr₂ : ∀ x y, r₃ (μ (x ⊗ₜ y)) = ν (r₁ x ⊗ₜ r₂ y) := fun x y =>
    (e.apply_symm_apply _).symm.trans (congrArg ν (hr₂ x y))
  refine ⟨r₂, fun x y => tmul_left_cancel hp₁ fun z => ?_, hr₂, fun r hr => hu r fun x y =>
    (congrArg e.symm (hr x y)).trans (e.symm_apply_apply _)⟩
  obtain ⟨t, rfl⟩ := ha₁ z
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | tmul a b =>
    apply hm'
    rw [← hm, ← hμ, ← hr₃, hr₂, hr₂, hν', hr₁]

/-- The same for the first factor. -/
theorem exists_first_map {μ : M₂ ⊗[R] M₁ →ₗ[R] M₃} {ν : N₂ ⊗[S] N₁ →ₗ[S] N₃}
    (hν : Function.Bijective ν) {m : L₂ ⊗[R] L₁ →ₗ[R] L₃} {m' : K₂ ⊗[S] K₁ →ₗ[S] K₃}
    (hm' : Function.Injective m') (hm : ∀ x y, p₃ (m (x ⊗ₜ y)) = m' (p₂ x ⊗ₜ p₁ y))
    (hμ : ∀ x₂ y₂ x₁ y₁, a₃ (μ (x₂ ⊗ₜ x₁) ⊗ₜ μ (y₂ ⊗ₜ y₁)) = m (a₂ (x₂ ⊗ₜ y₂) ⊗ₜ a₁ (x₁ ⊗ₜ y₁)))
    (hν' : ∀ x₂ y₂ x₁ y₁,
      b₃ (ν (x₂ ⊗ₜ x₁) ⊗ₜ ν (y₂ ⊗ₜ y₁)) = m' (b₂ (x₂ ⊗ₜ y₂) ⊗ₜ b₁ (x₁ ⊗ₜ y₁))) :
    ∃ r₂ : M₂ →ₛₗ[σ] N₂, (∀ x y, b₂ (r₂ x ⊗ₜ r₂ y) = p₂ (a₂ (x ⊗ₜ y))) ∧
      (∀ x y, r₃ (μ (x ⊗ₜ y)) = ν (r₂ x ⊗ₜ r₁ y)) ∧
      ∀ r : M₂ →ₛₗ[σ] N₂, (∀ x y, r₃ (μ (x ⊗ₜ y)) = ν (r x ⊗ₜ r₁ y)) → r = r₂ := by
  obtain ⟨r₂, h₁, h₂, h₃⟩ := exists_second_map (a₂ := a₂) (b₂ := b₂) (p₂ := p₂) ha₁ hb₁ hp₁
    hr₁ hr₃ (μ := μ.comp (TensorProduct.comm R M₁ M₂).toLinearMap)
    (ν := ν.comp (TensorProduct.comm S N₁ N₂).toLinearMap)
    (hν.comp (TensorProduct.comm S N₁ N₂).bijective)
    (m := m.comp (TensorProduct.comm R L₁ L₂).toLinearMap)
    (m' := m'.comp (TensorProduct.comm S K₁ K₂).toLinearMap)
    (hm'.comp (TensorProduct.comm S K₁ K₂).injective) (fun x y => hm y x)
    (fun x₁ y₁ x₂ y₂ => hμ x₂ y₂ x₁ y₁) fun x₁ y₁ x₂ y₂ => hν' x₂ y₂ x₁ y₁
  exact ⟨r₂, h₁, fun x y => h₂ y x, fun r hr => h₃ r fun x y => hr y x⟩

end Factors

end SatakeTheory

end
