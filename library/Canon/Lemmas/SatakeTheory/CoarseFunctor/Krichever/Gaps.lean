/-
Gaps at a rational point of a curve.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PlaceGaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Residue

/-!
# Gaps at a rational point

On a smooth projective connected curve over an algebraically closed field of characteristic zero
the expansions at a rational point of the functions regular away from it have a complement spanned
by powers of the coordinate; only zero in this complement is orthogonal to all forms regular away
from the point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_gaps`.
-/

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory ClassicalLanglands CurveField LaurentSeries

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- **Gaps.**  The expansions at a point of the functions regular away from it have a complement
spanned by powers of the coordinate, and only zero in this complement is orthogonal to all forms
regular away from the point. -/
theorem exists_gaps {U : X.left.Opens} [Nonempty U] (hU : ∀ y, y ∈ U ↔ y ≠ ratPointImage x)
    {e : Γ(X.left, U) → k⸨X⸩}
    (he : ∀ a, e a = ht.laurentExpansion (X.left.germToFunctionField U a)) :
    ∃ (J : Set ℤ) (M : ℤ), (∀ m, M ≤ m → m ∈ J) ∧ (∀ m ∈ J, -M ≤ m) ∧
      (∀ w : k⸨X⸩, ∃ a, ∀ m ∉ J, (e a).coeff m = w.coeff m) ∧
      (∀ a, (∀ m ∉ J, (e a).coeff m = 0) → a = 0) ∧
      ∀ l : k⸨X⸩, (∀ m ∉ J, l.coeff m = 0) →
        (∀ a b, (l * (e a * derivative k (e b))).coeff (-1) = 0) → l = 0 := by
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  let P := CurveBridge.toPlace X.hom ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  have hmem (a : Γ(X.left, U)) (Q) (hQ : Q ≠ P) : X.left.germToFunctionField U a ∈ Q.ring := by
    obtain ⟨q, rfl⟩ := CurveBridge.toPlace_surjective X.hom Q
    exact germToFunctionField_mem_ring ((hU _).2 fun h => hQ (congrArg _ (Subtype.ext h))) a
  have hsec (f : X.left.functionField) (hf : ∀ Q, Q ≠ P → f ∈ Q.ring) :
      ∃ a, X.left.germToFunctionField U a = f := by
    refine CurveBridge.exists_germToFunctionField_eq f fun y hy => ?_
    rcases CurveBridge.eq_genericPoint_or_isClosed X.hom y with rfl | hcl
    · exact ⟨f, congrArg (fun e => (e : X.left.presheaf.stalk _ ⟶ _) f)
        (X.left.presheaf.stalkSpecializes_refl (genericPoint X.left))⟩
    · exact (CurveBridge.mem_toPlace_ring_iff X.hom ⟨y, hcl⟩ f).1
        (hf _ fun h => (hU y).1 hy (congrArg Subtype.val (CurveBridge.toPlace_injective X.hom h)))
  obtain ⟨hπ, hc, hreg, heπ⟩ := isExpansion_laurentExpansion ht
  obtain ⟨J, M, h₁, h₂, h₃, h₄, h₅⟩ := exists_gaps_expansion (P := P) hπ hc hreg heπ
  refine ⟨J, M, h₁, h₂, fun w => ?_, fun a ha => ?_, fun l hl hab => h₅ l hl fun f g hf hg => ?_⟩
  · obtain ⟨f, hf, h⟩ := h₃ w
    obtain ⟨a, rfl⟩ := hsec f hf
    exact ⟨a, fun m hm => by rw [he, h m hm]⟩
  · refine X.left.germToFunctionField_injective U ?_
    rw [map_zero]
    exact h₄ _ (hmem a) fun m hm => by rw [← he, ha m hm]
  · obtain ⟨a, rfl⟩ := hsec f hf
    obtain ⟨b, rfl⟩ := hsec g hg
    rw [← he, ← he]
    exact hab a b

end SatakeTheory.CoarseFunctor
