/-
Fillings of the annulus times the circle along linear curves.
-/
import Canon.Lemmas.Manifold3.DehnFillingAnnulus
import Canon.Lemmas.Surgery.SolidTorusLensSpace
import Canon.Manifold3.LensSpace

/-!
# Linear fillings of the thickened torus

Two solid tori glued to the two ends of the round annulus times the circle, with linear meridians,
give the 3-sphere, a lens space or the product of the 2-sphere and the circle.

## Main results

* `Manifold3.AnnulusFilling.sphere_or_lensSpace_or_product_of_gluing`: the three cases.
-/

open Set Metric Topology

namespace Manifold3.AnnulusFilling

/-- A filling of the solid torus along a linear curve is the 3-sphere, a lens space or
`S² × S¹`. -/
theorem sphere_or_lensSpace_or_product_of_solidTorus {W : Type*} [TopologicalSpace W] {a b : ℤ}
    (h : IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩,
        u ^ b)) W) :
    Nonempty (W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ (p : ℕ) (q : ℤ), 2 ≤ p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (W ≃ₜ LensSpace p q)) ∨
      Nonempty (W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact Or.inr (Or.inr (Surgery.Unknot.nonempty_homeomorph_sphere_prod_circle_of_isDehnFilling h))
  by_cases h1 : b = 1 ∨ b = -1
  · exact Or.inl (h.nonempty_homeomorph
      ((Surgery.Unknot.isDehnFilling_solidTorus_sphere_iff a b).2 h1))
  have hcop := Surgery.Unknot.isCoprime_of_isDehnFilling_solidTorus h
  refine Or.inr (Or.inl ?_)
  rcases le_total 0 b with hb' | hb'
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hb'
    refine ⟨p, a, by omega, hcop.symm, ?_⟩
    obtain ⟨e⟩ := (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff p (by omega) a
      hcop.symm).1 h
    exact ⟨e.symm⟩
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hb')
    obtain rfl : b = -(p : ℤ) := by omega
    have h' := Surgery.Unknot.isDehnFilling_solidTorus_neg h
    simp only [neg_neg] at h'
    have hcop' := Surgery.Unknot.isCoprime_of_isDehnFilling_solidTorus h'
    refine ⟨p, -a, by omega, hcop'.symm, ?_⟩
    obtain ⟨e⟩ := (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff p (by omega) (-a)
      hcop'.symm).1 h'
    exact ⟨e.symm⟩

/-- Two solid tori glued to the ends of the thickened torus along linear curves give the 3-sphere,
a lens space or `S² × S¹`. -/
theorem sphere_or_lensSpace_or_product_of_gluing {M : Type*} [TopologicalSpace M]
    {j : annulus × Circle → M} {g : Fin 2 → closedBall (0 : ℂ) 1 × Circle → M}
    {T : Fin 2 → Set (annulus × Circle)} {c : Fin 2 → Circle → annulus × Circle}
    {α₁ β₁ α₂ β₂ : ℤ} (h₁ : IsCoprime α₁ β₁) (h₂ : IsCoprime α₂ β₂)
    (hT₀ : T 0 = {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hc₀ : ∀ t : Circle, ((c 0 t).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (c 0 t).2 = t ^ α₁)
    (hc₁ : ∀ t : Circle,
      ((c 1 t).1 : ℂ) = 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (c 1 t).2 = t ^ α₂)
    (h : IsDehnFillingGluing j g T c) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ (p : ℕ) (q : ℤ), 2 ≤ p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  obtain ⟨b, a, hab⟩ := h₂
  have hab' : a * β₂ + b * α₂ = 1 := by linear_combination hab
  let e := Homeomorph.refl (annulus × Circle)
  have hqp : IsCoprime (a * β₁ + b * α₁) (α₁ * β₂ - α₂ * β₁) := by
    obtain ⟨y, x, hxy⟩ := h₁
    exact ⟨x * β₂ + y * α₂, y * a - x * b, by
      linear_combination hxy + (x * β₁ + y * α₁) * hab'⟩
  obtain ⟨Y, _, hY⟩ := exists_isDehnFilling_solidTorus hqp
  obtain ⟨hN, hTc, -⟩ := isDehnFilling_of_solidTorus e hab' (T := T) (c := c) hT₀ hT₁ hc₀ hc₁ hY
  exact sphere_or_lensSpace_or_product_of_solidTorus
    ((isDehnFilling_iff_solidTorus e hab' hT₀ hT₁ hc₀ hc₁).1 ⟨hN, hTc, j, g, h⟩)

end Manifold3.AnnulusFilling
