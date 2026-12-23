import Canon.Lemmas.TopologicalTheories.Subfactor.FreeComposition.Restrict
import Canon.PlanarAlgebra.PlanarHom

/-!
# Planar subalgebras

`FarTopology.Subfactor.FreeComposition.IsRestriction` says that a presentation of star-subalgebras
on their own elements restricts one of the whole algebras. This is so exactly when the inclusion of
the subalgebras is a homomorphism of planar algebras.

## Main results

* `Published3.Links.isRestriction_iff_isPlanarHom`
-/

namespace Published3.Links

open PlanarAlgebraB FarTopology.Subfactor.FreeComposition

universe v

variable {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
  [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)}

/-- **A presentation of subalgebras is a restriction when the inclusion is a homomorphism of planar
algebras**, for planar algebras in which every box has its label as value. -/
theorem isRestriction_iff_isPlanarHom (Φ : Presentation ℂ P P incl)
    (hΦ : ∀ k x, Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (S : ∀ k, StarSubalgebra ℂ (P k)) {ι : ∀ k, S k →ₐ[ℂ] S (k + 1)}
    (Ψ : Presentation ℂ (fun k => S k) (fun k => S k) ι) :
    IsRestriction Φ S Ψ ↔ Ψ.IsPlanarHom Φ (fun k => (S k).toSubalgebra.val.toLinearMap) ∧
      ∀ k x, Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x := by
  have key : (∀ k x, Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) →
      (IsRestriction Φ S Ψ ↔ Ψ.IsPlanarHom Φ fun k => (S k).toSubalgebra.val.toLinearMap) := by
    intro h
    refine Iff.trans (forall_congr' fun k => forall_congr' fun T => ?_)
      (and_iff_right (a := ∀ k x, Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) hΦ).symm
    simp only [h]
    rfl
  refine ⟨fun h => ?_, fun h => (key h.2).2 h.1⟩
  have hb : ∀ k x, Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x := fun k x =>
    Subtype.ext (by rw [h, tangleValue, TangleB.relabel_box, hΦ])
  exact ⟨(key hb).1 h, hb⟩

end Published3.Links
