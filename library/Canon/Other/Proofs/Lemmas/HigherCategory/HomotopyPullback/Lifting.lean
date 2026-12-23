import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Homotopy pullback squares by lifting

A square over a Kan fibration is a homotopy pullback square when compatible simplices of the two
upper corners lift to the corner above them relative to a boundary.

## Main results

* `Canon.isHomotopyPullback_of_exists_lift`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- A square over a Kan fibration in which compatible simplices lift relative to boundaries is a
homotopy pullback square. -/
theorem isHomotopyPullback_of_exists_lift {W X Y Z : SSet.{u}} [SSet.KanComplex Z] {f : X ⟶ Z}
    {g : Y ⟶ Z} [Fibration f] {p : W ⟶ X} {q : W ⟶ Y} (w : p ≫ f = q ≫ g)
    (h : ∀ (k : ℕ) (s : (∂Δ[k] : SSet.{u}) ⟶ W) (a : Δ[k] ⟶ X) (b : Δ[k] ⟶ Y),
      s ≫ p = (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ a →
      s ≫ q = (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ b → a ≫ f = b ≫ g →
        ∃ t : Δ[k] ⟶ W, (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ t = s ∧ t ≫ p = a ∧
          t ≫ q = b) :
    IsHomotopyPullback p q w := by
  refine isHomotopyPullback_of_lift _ (IsPullback.of_hasPullback _ _)
    (IsWeakEquivalence.of_rlp ?_)
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  refine ⟨fun {s t} sq ↦ ?_⟩
  obtain ⟨r, hr, hra, hrb⟩ := h k s (t ≫ pullback.fst _ _) (t ≫ pullback.snd _ _)
    (by rw [← sq.w_assoc, IsPullback.lift_fst]) (by rw [← sq.w_assoc, IsPullback.lift_snd])
    (by rw [Category.assoc, Category.assoc, pullback.condition])
  refine CommSq.HasLift.mk' ⟨r, hr, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, IsPullback.lift_fst, hra]
  · rw [Category.assoc, IsPullback.lift_snd, hrb]

end Canon
