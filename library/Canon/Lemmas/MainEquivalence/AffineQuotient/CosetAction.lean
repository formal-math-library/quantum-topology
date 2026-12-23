import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Quotient
import Canon.MainEquivalence.RightInvariants

/-!
# A subgroup acts on the quotient of a group by it

Let `H` be a linearly reductive subgroup of an affine group `G`, so that `G` is a torsor over the
affine scheme `G / H`.  The subgroup acts on `G / H` by left translations, and a point of `G / H`
that comes from `G` does so from one coset.

## Main definitions

* `MainEquivalence.pullbackCoaction c φ`: a group acts through a homomorphism.

## Main results

* `MainEquivalence.isTorsor_rightInvariants`: the torsor.
* `MainEquivalence.translate_pullback_invariantCoaction`: the left translations, on points.
* `MainEquivalence.comp_val_eq_iff`: the points of a coset.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra SatakeTheory.DerivedFoundations TensorProduct WithConv
open Algebra.TensorProduct (map)

namespace MainEquivalence

section Pullback

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']

/-- A group acts through a homomorphism. -/
def pullbackCoaction (c : AffineCoaction k H R) (φ : H →ₐc[k] H') : AffineCoaction k H' R where
  coact := (map (φ : H →ₐ[k] H') (.id k R)).comp c.coact
  counit_coact := by
    rw [← AlgHom.comp_assoc]
    refine (congrArg (AlgHom.comp · c.coact) ?_).trans c.counit_coact
    ext <;> simp
  comul_coact := by
    let f : H →ₐ[k] H' := φ
    have h₁ : (map (Bialgebra.comulAlgHom k H') (.id k R)).comp (map f (.id k R)) =
        (map (map f f) (.id k R)).comp (map (Bialgebra.comulAlgHom k H) (.id k R)) := by
      refine Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_) (AlgHom.ext fun r => by simp)
      exact congrArg (· ⊗ₜ[k] (1 : R)) (CoalgHomClass.map_comp_comul_apply φ a).symm
    have h₂ : (map (map f f) (.id k R)).comp
        (Algebra.TensorProduct.assoc k k k H H R).symm.toAlgHom =
          (Algebra.TensorProduct.assoc k k k H' H' R).symm.toAlgHom.comp
            (map f (map f (.id k R))) := by
      ext <;> simp [Algebra.TensorProduct.one_def]
    have h₃ : (map (.id k H') ((map f (.id k R)).comp c.coact)).comp (map f (.id k R)) =
        (map f (map f (.id k R))).comp (map (.id k H) c.coact) := by
      simp only [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
    change (map (Bialgebra.comulAlgHom k H') (.id k R)).comp ((map f (.id k R)).comp c.coact) =
      (Algebra.TensorProduct.assoc k k k H' H' R).symm.toAlgHom.comp
        ((map (.id k H') ((map f (.id k R)).comp c.coact)).comp ((map f (.id k R)).comp c.coact))
    rw [← AlgHom.comp_assoc, h₁, AlgHom.comp_assoc, c.comul_coact, ← AlgHom.comp_assoc, h₂]
    simp only [AlgHom.comp_assoc]
    exact congrArg (AlgHom.comp _) (congrArg (AlgHom.comp · c.coact) h₃).symm

end Pullback

variable {k A H : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]
  {π : A →ₐc[k] H} (hπ : Function.Surjective π) {μ : H →ₗ[k] k}
  (hμ : RightComodule.IsNormalizedIntegral μ) {T : CommAlgCat.{u} k}

include hπ hμ in
/-- **A group is a torsor over its quotient by a linearly reductive subgroup.** -/
theorem isTorsor_rightInvariants :
    (isAlgebraCoaction_subgroupCoaction π).IsTorsor (rightInvariants π) :=
  (isAlgebraCoaction_subgroupCoaction π).isTorsor_invariantSubalgebra hμ
    (surjective_shear_subgroupCoaction π hπ)

/-- The subgroup acts on the quotient by left translations. -/
theorem translate_pullback_invariantCoaction (g : Points k H T) (p : Points k A T) :
    translate (pullbackCoaction (invariantCoaction π) π).coact (algHom g)
      ((algHom p).comp (rightInvariants π).val) =
        (algHom (pointsPrecomp π T g * p)).comp (rightInvariants π).val := by
  have h : (Algebra.TensorProduct.productMap (algHom g)
      ((algHom p).comp (rightInvariants π).val)).comp (map (π : A →ₐ[k] H) (.id k _)) =
        (Algebra.TensorProduct.productMap (algHom (pointsPrecomp π T g)) (algHom p)).comp
          (map (.id k A) (rightInvariants π).val) := by
    ext <;> simp
    rfl
  rw [algHom_mul, translate]
  change ((Algebra.TensorProduct.productMap _ _).comp (map _ _)).comp (invariantCoact π) = _
  rw [h]
  exact AlgHom.ext fun b => congrArg (Algebra.TensorProduct.productMap _ _)
    (map_val_invariantCoact π b)

include hπ hμ in
/-- **The points of the group over one point of the quotient** are a coset. -/
theorem comp_val_eq_iff {p q : Points k A T} :
    (algHom p).comp (rightInvariants π).val = (algHom q).comp (rightInvariants π).val ↔
      ∃ s, p * pointsPrecomp π T s = q := by
  have h := isTorsor_rightInvariants hπ hμ
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨s, hs, -⟩ := h.existsUnique_act_eq (algHom p) (algHom q) fun r => DFunLike.congr_fun e r
    exact ⟨.ofAlgHom k H s.ofConv, algHom_injective
      ((act_subgroupCoaction π (algHom p) (.ofAlgHom k H s.ofConv)).symm.trans hs)⟩
  · rintro ⟨s, rfl⟩
    refine AlgHom.ext fun r => (RightComodule.IsAlgebraCoaction.act_algebraMap
      (isAlgebraCoaction_subgroupCoaction π) h.isInvariantOver (algHom p)
        (s : WithConv (H →ₐ[k] T)) r).symm.trans ?_
    rw [act_subgroupCoaction]
    rfl

end MainEquivalence

end
