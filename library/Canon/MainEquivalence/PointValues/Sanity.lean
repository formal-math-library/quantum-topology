/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.PointValues.Coverings

/-!
# Tests of nilpotent covectors at a point of a curve

A bundle on a curve over an algebra need not have a frame on the disc at the point, but it has one
after a covering of the base. So there is always a frame in which a covector is tested.
-/

noncomputable section

universe u

open ComplementaryLemmas CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LaurentSeries TensorProduct
open DerivedGeometry.ClassicalPrestack (Covector)
open SatakeTheory.CoarseFunctor (existsUnique_isMap_bunStack)
open scoped LaurentSeries PowerSeries

namespace SatakeTheory.MainEquivalence.PointValuesSanity

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {E : BunPoint X (hopfGroup k H)}

/-- **The test is never empty.** After a covering of the base there is a frame, and the covector is
nilpotent if and only if its value in this frame is. -/
theorem exists_isNilpotentAt_iff [CharZero k] [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (ht : IsUniformizerAt x t)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) :
    ∃ (E₁ : BunPoint X (hopfGroup k H)) (u : E ⟶ E₁)
      (ξ₁ : Covector (X := bunStack X (hopfGroup k H)) E₁) (r₁ : DiscFrame ht E₁)
      (s₁ : E₁.algebra ⊗[k] Module.Dual k (PointDerivation k H)),
      u.map.hom.toRingHom.FaithfullyFlat ∧ ξ.IsMap u ξ₁ ∧
        (∀ v, coadjointValue s₁ v = loopForm r₁ ξ₁
          (pole (tangentBaseChange (Algebra.ofId k E₁.algebra) (toTangent v)))) ∧
        (IsNilpotentAt ht ξ ↔ IsNilpotentCoadjoint s₁) := by
  obtain ⟨E₁, u, hu, ⟨r₁⟩⟩ := exists_hom_discFrame ht E
  obtain ⟨ξ₁, h₁, -⟩ := existsUnique_isMap_bunStack hμ ξ u
  obtain ⟨s₁, hs₁⟩ := exists_coadjointValue_eq_loopForm r₁ ξ₁
  exact ⟨E₁, u, ξ₁, r₁, s₁, hu, h₁, hs₁, fun h => h u ξ₁ h₁ r₁ s₁ hs₁,
    isNilpotentAt_of_faithfullyFlat hμ hu h₁ hs₁⟩

/-- Covectors stay nilpotent under a change of the base. -/
theorem isNilpotentAt_of_isMap {E' : BunPoint X (hopfGroup k H)} {u : E ⟶ E'}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) E}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) E'} (h : ξ.IsMap u ξ')
    (hξ : IsNilpotentAt ht ξ) : IsNilpotentAt ht ξ' :=
  fun _ v _ hv => hξ (u ≫ v) _ (h.comp hv)

omit [IsAlgClosed k] in
/-- The zero form is nilpotent. -/
theorem isNilpotentCoadjoint_of_value_eq_zero {A : Type u} [CommRing A] [Algebra k A]
    {s : A ⊗[k] Module.Dual k (PointDerivation k H)} (hs : ∀ v, coadjointValue s v = 0) :
    IsNilpotentCoadjoint s := by
  intro n hn f hf _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ] at hf
  refine Submodule.mul_induction_on hf (fun a _ b hb => ?_) fun a b ha hb => by
    rw [map_add, ha, hb, add_zero]
  obtain ⟨v, rfl⟩ := hb
  rw [map_mul, SymmetricAlgebra.lift_ι_apply, hs, mul_zero]

/-- The zero covector. -/
def zeroCovector (E : BunPoint X (hopfGroup k H)) : Covector (X := bunStack X (hopfGroup k H)) E :=
  ⟨fun _ _ => 0, fun _ _ _ _ _ => rfl⟩

/-- The zero covector is nilpotent. -/
theorem isNilpotentAt_zeroCovector [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) : IsNilpotentAt ht (zeroCovector E) := by
  intro E' u ξ' hξ' r s hs
  have h₀ : (zeroCovector E).IsMap u (zeroCovector E') := fun _ _ _ => (map_zero u.map.hom).symm
  obtain rfl := (existsUnique_isMap_bunStack hμ (zeroCovector E) u).unique hξ' h₀
  exact isNilpotentCoadjoint_of_value_eq_zero fun v => (hs v).trans rfl

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A commutative group acts trivially on its Lie algebra. -/
theorem lieAdjointRepresentation_of_isCocomm [Coalgebra.IsCocomm k H] (g : WithConv (H →ₐ[k] k))
    (v : PointDerivation k H) : lieAdjointRepresentation k H g v = v := by
  have h := PointDerivation.toConv_toForm_adjoint g.ofConv v
  have hg : WithConv.toConv g.ofConv.toLinearMap *
      WithConv.toConv (pointInv g.ofConv).toLinearMap = (1 : WithConv (H →ₗ[k] k)) := by
    have h₁ := congrArg (fun f : WithConv (H →ₐ[k] k) => WithConv.toConv f.ofConv.toLinearMap)
      (mul_inv_cancel g)
    simp only [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne] at h₁
    exact h₁
  rw [mul_comm (WithConv.toConv g.ofConv.toLinearMap), mul_assoc, hg, mul_one] at h
  exact PointDerivation.ext fun a => LinearMap.congr_fun (congrArg WithConv.ofConv h) a

/-- If the adjoint coaction is trivial on linear polynomials, a covector of a bundle with a frame is
nilpotent if and only if its value is zero. -/
theorem isNilpotentAt_iff_of_coact_eq [CharZero k] [Algebra.Smooth k H]
    (hc : ∀ v : PointDerivation k H,
      adjointPolynomialCoact k H (SymmetricAlgebra.ι k (PointDerivation k H) v) =
        SymmetricAlgebra.ι k (PointDerivation k H) v ⊗ₜ[k] (1 : H))
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) (r : DiscFrame ht E)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) :
    IsNilpotentAt ht ξ ↔ ∀ v : PointDerivation k H, loopForm r ξ
      (pole (tangentBaseChange (Algebra.ofId k E.algebra) (toTangent v))) = 0 := by
  obtain ⟨s, hs⟩ := exists_coadjointValue_eq_loopForm r ξ
  rw [isNilpotentAt_iff hμ r hs]
  refine ⟨fun h v => ?_, fun h => isNilpotentCoadjoint_of_value_eq_zero fun v => (hs v).trans (h v)⟩
  have h₁ := h 1 Nat.one_pos (SymmetricAlgebra.ι k _ v) (by simp) (hc v)
  rw [← hs, ← h₁, SymmetricAlgebra.lift_ι_apply]

end SatakeTheory.MainEquivalence.PointValuesSanity

end
