import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# Choosing the gluing maps of a filling

The solid tori of a Dehn filling can be reparametrised so that they are glued by any given
homeomorphisms of the torus that carry the meridian to curves of the filling slopes, in particular
by linear ones.

## Main results

* `Canon.IsDehnFillingBy.exists_gluing`
* `Canon.linearGluing`
-/

noncomputable section

open Set Topology

namespace Canon

open SolidTorus

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  {e : ι → Torus → M} {s : ι → Slope} {j : M → N} {h : ι → SolidTorus → N}

/-- The solid tori of a filling can be reparametrised to be glued by given maps. -/
theorem IsDehnFillingBy.exists_gluing (hf : IsDehnFillingBy e s j h) (A : ι → Torus ≃ₜ Torus)
    (hA : ∀ i, (s i).IsRepresentedBy (A i '' meridian)) :
    ∃ h' : ι → SolidTorus → N, IsDehnFillingBy e s j h' ∧
      ∀ i t, j (e i (A i t)) = h' i (boundaryMap t) := by
  choose φ hφ using hf.exists_gluingMap
  choose Ψ hΨ using fun i =>
    exists_extension_of_isRepresentedBy (hA i) (hf.isRepresentedBy_gluingMap i (hφ i))
  have key : ∀ i t, j (e i (A i t)) = h i (Ψ i (boundaryMap t)) := fun i t => by
    rw [hΨ, ← hφ, (φ i).apply_symm_apply]
  have hrange : ∀ i, range (h i ∘ Ψ i) = range (h i) := fun i => (Ψ i).surjective.range_comp _
  have hb : ∀ i, (h i ∘ Ψ i) '' SolidTorus.boundary = h i '' SolidTorus.boundary := fun i => by
    rw [← hf.image_torus i]
    show (h i ∘ Ψ i) '' range boundaryMap = _
    rw [← range_comp,
      show (h i ∘ Ψ i) ∘ boundaryMap = (j ∘ e i) ∘ A i from funext fun t => (key i t).symm,
      (A i).surjective.range_comp, range_comp]
  refine ⟨fun i => h i ∘ Ψ i,
    { isEmbedding := hf.isEmbedding
      isClosedEmbedding := hf.isClosedEmbedding
      isClosedEmbedding_solidTorus := fun i =>
        (hf.isClosedEmbedding_solidTorus i).comp (Ψ i).isClosedEmbedding
      disjoint := fun i k hik => by simpa [Function.onFun, hrange] using hf.disjoint hik
      union_eq_univ := by simpa only [hrange] using hf.union_eq_univ
      inter_eq := fun i => by rw [hrange, hb]; exact hf.inter_eq i
      image_torus := fun i => by rw [hb]; exact hf.image_torus i
      meridian_slope := fun i => ?_ }, key⟩
  convert hA i using 1
  ext x
  constructor
  · rintro ⟨t, ht, htx⟩
    refine ⟨t, ht, (hf.isEmbedding i).injective (hf.isClosedEmbedding.injective ?_)⟩
    exact (key i t).trans htx
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (key i t).symm⟩

/-- The linear homeomorphism of the torus that takes the meridian to the curve `p μ + q λ`, given
integers with `α p + β q = 1`. -/
def linearGluing (p q α β : ℤ) (hαβ : α * p + β * q = 1) : Torus ≃ₜ Torus where
  toFun x := (x.1 ^ α * x.2 ^ q, x.1 ^ (-β) * x.2 ^ p)
  invFun x := (x.1 ^ p * x.2 ^ (-q), x.1 ^ β * x.2 ^ α)
  left_inv x := by
    refine Prod.ext ?_ ?_ <;>
      simp only [mul_zpow, ← zpow_mul] <;> rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
    · rw [show α * p + -β * -q = 1 by linear_combination hαβ,
        show q * p + p * -q = 0 by ring, zpow_one, zpow_zero, mul_one]
    · rw [show α * β + -β * α = 0 by ring, show q * β + p * α = 1 by linear_combination hαβ,
        zpow_one, zpow_zero, one_mul]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;>
      simp only [mul_zpow, ← zpow_mul] <;> rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
    · rw [show p * α + β * q = 1 by linear_combination hαβ,
        show -q * α + α * q = 0 by ring, zpow_one, zpow_zero, mul_one]
    · rw [show p * -β + β * p = 0 by ring, show -q * -β + α * p = 1 by linear_combination hαβ,
        zpow_one, zpow_zero, one_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The linear gluing takes the meridian to a curve of slope `p μ + q λ`. -/
theorem isRepresentedBy_linearGluing {p q α β : ℤ} (hαβ : α * p + β * q = 1)
    (h : IsCoprime p q) :
    (Slope.ofCoprime p q h).IsRepresentedBy (linearGluing p q α β hαβ '' meridian) := by
  refine Slope.ofCoprime_isRepresentedBy h ?_
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, by simp [linearGluing, torusCurve, show y.1 = 1 from hy]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(1, z), rfl, by simp [linearGluing, torusCurve]⟩

end Canon

end
