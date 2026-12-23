/-
The part of weight zero of a map of weight modules that commutes with `E`, `F` and `K`.
-/
import Canon.Lemmas.QuantumGroup.UnrolledDecomposition

/-!
# Maps commuting with `E`, `F`, `K` and their parts of weight zero

A linear map between weight modules of `U_q^H sl(2)` that commutes with `E`, `F` and `K` need not
commute with `H`: it may shift the weights by multiples of `2 r`.  Its part that preserves the
weights commutes with all five generators, so is a morphism of weight modules.

## Main results

* `QuantumGroup.SemiRestricted.exists_weightPart`: the part of weight zero.
-/

open CategoryTheory Module.End

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ}

/-- For a linear map `f` between weight modules commuting with `E`, `F` and `K` there is a morphism
`f₀` of weight modules which sends a vector `x` of weight `μ` to the component of weight `μ` of
`f x`, in any basis `c` of weight vectors of the target. -/
theorem exists_weightPart {X Y : WeightModuleB r} (f : X.obj.V →ₗ[ℂ] Y.obj.V)
    (hE : f ∘ₗ X.obj.ρ E = Y.obj.ρ E ∘ₗ f) (hF : f ∘ₗ X.obj.ρ F = Y.obj.ρ F ∘ₗ f)
    (hK : f ∘ₗ X.obj.ρ K = Y.obj.ρ K ∘ₗ f)
    {κ : Type*} [Fintype κ] (c : Module.Basis κ ℂ Y.obj.V) (wt' : κ → ℂ)
    (hc : ∀ j, Y.obj.ρ H (c j) = wt' j • c j) :
    ∃ f₀ : X ⟶ Y, ∀ (μ : ℂ) (x : X.obj.V), X.obj.ρ H x = μ • x →
      f₀.hom.1 x = classProj c wt' id μ (f x) := by
  classical
  obtain ⟨ι, _, b, wt, hb, -⟩ := exists_weightBasis X.obj.ρ X.property.1 X.property.2.1
  have hext : ∀ {g g' : X.obj.V →ₗ[ℂ] Y.obj.V},
      (∀ μ x, X.obj.ρ H x = μ • x → g x = g' x) → g = g' :=
    fun h => b.ext fun i => h _ _ (hb i)
  have hext' : ∀ {g g' : Module.End ℂ Y.obj.V},
      (∀ μ y, Y.obj.ρ H y = μ • y → g y = g' y) → g = g' :=
    fun h => c.ext fun j => h _ _ (hc j)
  have hP : ∀ {μ ν : ℂ} {y : Y.obj.V}, Y.obj.ρ H y = ν • y →
      classProj c wt' id μ y = if ν = μ then y else 0 := fun hy =>
    classProj_apply_of_apply_eq_smul _ c wt' hc id _ hy
  let g : X.obj.V →ₗ[ℂ] Y.obj.V := b.constr ℂ fun i => classProj c wt' id (wt i) (f (b i))
  have hg : ∀ μ x, X.obj.ρ H x = μ • x → g x = classProj c wt' id μ (f x) := by
    intro μ x hx
    conv_lhs => rw [← b.sum_repr x]
    conv_rhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show g (b i) = classProj c wt' id (wt i) (f (b i)) from b.constr_basis ℂ _ i]
    have h1 := repr_apply_of_basis _ b wt hb x i
    rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    by_cases h0 : b.repr x i = 0
    · simp [h0]
    · rw [mul_right_cancel₀ h0 h1]
  refine ⟨ObjectProperty.homMk ⟨g,
    Hopf.isRepHom_of_adjoin_eq_top adjoin_generators_eq_top ?_⟩, hg⟩
  rintro a (rfl | rfl | rfl | rfl | rfl)
  · refine hext fun μ x hx => ?_
    simp only [LinearMap.comp_apply]
    rw [hg _ _ (H_apply_E hx), hg _ _ hx, ← LinearMap.comp_apply f, hE, LinearMap.comp_apply]
    exact LinearMap.congr_fun (hext' (g := classProj c wt' id (μ + 2) ∘ₗ Y.obj.ρ E)
      (g' := Y.obj.ρ E ∘ₗ classProj c wt' id μ) fun ν y hy => by
        simp only [LinearMap.comp_apply, hP (H_apply_E hy), hP hy, add_left_inj]
        split_ifs <;> simp) (f x)
  · refine hext fun μ x hx => ?_
    simp only [LinearMap.comp_apply]
    rw [hg _ _ (H_apply_F hx), hg _ _ hx, ← LinearMap.comp_apply f, hF, LinearMap.comp_apply]
    exact LinearMap.congr_fun (hext' (g := classProj c wt' id (μ - 2) ∘ₗ Y.obj.ρ F)
      (g' := Y.obj.ρ F ∘ₗ classProj c wt' id μ) fun ν y hy => by
        simp only [LinearMap.comp_apply, hP (H_apply_F hy), hP hy, sub_left_inj]
        split_ifs <;> simp) (f x)
  · refine hext fun μ x hx => ?_
    simp only [LinearMap.comp_apply]
    rw [X.K_apply hx, map_smul, hg _ _ hx, ← map_smul, ← map_smul f, ← X.K_apply hx,
      ← LinearMap.comp_apply f, hK, LinearMap.comp_apply]
    exact LinearMap.congr_fun (hext' (g := classProj c wt' id μ ∘ₗ Y.obj.ρ K)
      (g' := Y.obj.ρ K ∘ₗ classProj c wt' id μ) fun ν y hy => by
        simp only [LinearMap.comp_apply, Y.K_apply hy, map_smul, hP hy]
        split_ifs <;> simp [Y.K_apply hy]) (f x)
  · refine hext fun μ x hx => ?_
    have hK' : f (X.obj.ρ Kinv x) = Y.obj.ρ Kinv (f x) := by
      have h := LinearMap.congr_fun hK (X.obj.ρ Kinv x)
      simp only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, K_mul_Kinv, map_one,
        Module.End.one_apply] at h
      rw [h, ← Module.End.mul_apply (Y.obj.ρ Kinv), ← map_mul, Kinv_mul_K, map_one,
        Module.End.one_apply]
    simp only [LinearMap.comp_apply]
    rw [X.Kinv_apply hx, map_smul, hg _ _ hx, ← map_smul, ← map_smul f, ← X.Kinv_apply hx, hK']
    exact LinearMap.congr_fun (hext' (g := classProj c wt' id μ ∘ₗ Y.obj.ρ Kinv)
      (g' := Y.obj.ρ Kinv ∘ₗ classProj c wt' id μ) fun ν y hy => by
        simp only [LinearMap.comp_apply, Y.Kinv_apply hy, map_smul, hP hy]
        split_ifs <;> simp [Y.Kinv_apply hy]) (f x)
  · refine hext fun μ x hx => ?_
    simp only [LinearMap.comp_apply]
    rw [hx, map_smul, hg _ _ hx]
    exact (LinearMap.congr_fun (hext' (g := Y.obj.ρ H ∘ₗ classProj c wt' id μ)
      (g' := μ • classProj c wt' id μ) fun ν y hy => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, hP hy]
        split_ifs with h <;> simp [hy, h]) (f x)).symm

end SemiRestricted

end QuantumGroup
