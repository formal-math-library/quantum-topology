import Canon.PlanarAlgebra.PlanarHom
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Homomorphisms of planar algebras from maps of labels

A map from the labels of a planar algebra to another planar algebra, labelled by its own elements,
extends to all tangles. It gives a homomorphism of planar algebras exactly when the extension
vanishes on the relations of the first one (Jones, Definition 1.17).

## Main results

* `PlanarAlgebraB.Presentation.existsUnique_isPlanarHom_iff`
-/

universe u v v' w

namespace PlanarAlgebraB.Presentation

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} {P' : ℕ → Type v'}
  [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] [∀ k, Ring (P' k)] [∀ k, Algebra K (P' k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} {incl' : ∀ k, P' k →ₐ[K] P' (k + 1)}

/-- **Homomorphisms of planar algebras from maps of labels.** Let the boxes of the target have their
labels as values. A map `α` from the labels of the source to the target gives a homomorphism of
planar algebras, and then exactly one, if and only if its extension to combinations of tangles,
which replaces each label `l` by `α l`, vanishes on the kernel of the presentation of the source. -/
theorem existsUnique_isPlanarHom_iff (Φ : Presentation K L P incl) (Φ' : Presentation K P' P' incl')
    (hΦ' : ∀ (k : ℕ) (x : P' k), Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x)
    (α : ∀ k, L k → P' k) :
    (∃! Γ : ∀ k, P k →ₗ[K] P' k, Φ.IsPlanarHom Φ' Γ ∧
        ∀ k l, Γ k (Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box l))) = α k l) ↔
      ∀ k x, Φ.toFun k x = 0 →
        Φ'.toFun k (MonoidAlgebra.mapDomain (TangleB.relabel α) x) = 0 := by
  let Θ (k : ℕ) : MonoidAlgebra K (TangleB L false k k) →ₗ[K] P' k :=
    (Φ'.toFun k).toLinearMap ∘ₗ MonoidAlgebra.mapDomainLinearMap K K (TangleB.relabel α)
  have hΘ (k : ℕ) (T : TangleB L false k k) :
      Θ k (MonoidAlgebra.of K _ T) = Φ'.toFun k (MonoidAlgebra.of K _ (T.relabel α)) :=
    congrArg (Φ'.toFun k) (MonoidAlgebra.mapDomain_single ..)
  have key (Γ : ∀ k, P k →ₗ[K] P' k) : (Φ.IsPlanarHom Φ' Γ ∧
      ∀ k l, Γ k (Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box l))) = α k l) ↔
        ∀ k x, Γ k (Φ.toFun k x) = Θ k x := by
    refine ⟨fun ⟨h, hα⟩ k x => ?_, fun h => ?_⟩
    · induction x using MonoidAlgebra.induction_on with
      | of T =>
        rw [hΘ, h.2 k T]
        simp only [hα]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | smul r x hx => rw [map_smul, map_smul, map_smul, hx]
    · have hα (k : ℕ) (l : L k) :
          Γ k (Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box l))) = α k l :=
        (h k _).trans ((hΘ k _).trans (hΦ' k _))
      refine ⟨⟨hΦ', fun k T => ?_⟩, hα⟩
      rw [h, hΘ]
      simp only [hα]
  simp only [key]
  refine ⟨fun ⟨Γ, h, _⟩ k x hx => (h k x).symm.trans (by rw [hx, map_zero]), fun h => ?_⟩
  let Γ (k : ℕ) : P k →ₗ[K] P' k :=
    (LinearMap.ker (Φ.toFun k).toLinearMap).liftQ (Θ k) (h k) ∘ₗ
      ((Φ.toFun k).toLinearMap.quotKerEquivOfSurjective (Φ.surjective k)).symm
  have hΓ (k : ℕ) (x) : Γ k (Φ.toFun k x) = Θ k x :=
    (congrArg ((LinearMap.ker (Φ.toFun k).toLinearMap).liftQ (Θ k) (h k))
      ((Φ.toFun k).toLinearMap.quotKerEquivOfSurjective_symm_apply (Φ.surjective k) x)).trans
        (Submodule.liftQ_apply _ _ _)
  refine ⟨Γ, hΓ, fun Γ' h' => funext fun k => LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := Φ.surjective k y
  exact (h' k x).trans (hΓ k x).symm

end PlanarAlgebraB.Presentation
