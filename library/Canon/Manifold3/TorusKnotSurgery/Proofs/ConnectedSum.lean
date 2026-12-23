/-
The reducible surgery on a torus knot, proved.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Sum
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumUnknot
import Canon.Manifold3.TorusKnotSurgery.Statements

/-!
# The reducible surgery on a torus knot

The proof of `Manifold3.torusKnot_surgery_isConnectedSum`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The reducible case of Moser's theorem.

Route: the source takes the result from Moser's paper. Here the tube is moved to one whose meridian
sections are straight in the orbit plane, so the surgery is along the slope of the orbits, and the
sphere whose two halves hold one exceptional fibre each is the equator of a latitude on a model
3-sphere (`TorusKnotSum.exists_isConnectedSum`); the summands are identified with lens spaces by
`TorusKnotSurgery.nonempty_homeomorph_lensSpace_and_card_of_unknot`. -/
theorem torusKnot_surgery_isConnectedSum_proved (r s : ℤ) (hr : 2 ≤ |r|) (hs : 2 ≤ |s|)
    (hrs : Int.gcd s r = 1) (T : Knot.Tube (Knot.torusKnot s r hrs))
    (hT : T.IsZeroFramed) (p q : ℤ) (hpq : IsCoprime p q) (hq : 0 < q) (hp : p = r * s * q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    (U : Knot.Tube Knot.unknot.toSphere) (hU : U.IsZeroFramed)
    (hU' : U.PreservesOrientation (Manifold.sphereOrientation 3)) :
    q = 1 ∧ p = r * s ∧
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) A)
      (_ : IsManifold (𝓡 3) ∞ A) (oA : Manifold.Orientation (𝓡 3) A)
      (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) B)
      (_ : IsManifold (𝓡 3) ∞ B) (oB : Manifold.Orientation (𝓡 3) B),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![r] ![s] oA ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![s] ![r] oB ∧
      IsConnectedSum oA oB oM ∧
      Nonempty (A ≃ₜ LensSpace r.natAbs s) ∧ Nonempty (B ≃ₜ LensSpace s.natAbs r) ∧
      (∀ a : A, Nat.card (FundamentalGroup A a) = r.natAbs) ∧
      ∀ b : B, Nat.card (FundamentalGroup B b) = s.natAbs := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hq1 : q = 1 := by
    obtain h1 | h1 := Int.isUnit_iff.1 (hpq.isUnit_of_dvd' (hp ▸ dvd_mul_left q _) dvd_rfl)
    · exact h1
    · omega
  subst hq1
  rw [mul_one] at hp
  subst hp
  obtain ⟨A, tA, cA, mA, oA, B, tB, cB, mB, oB, hA, hB, hsum⟩ :=
    TorusKnotSum.exists_isConnectedSum hrs T hT hM U hU hU'
  obtain ⟨hA1, hA2⟩ :=
    TorusKnotSurgery.nonempty_homeomorph_lensSpace_and_card_of_unknot hr0 hA hU
  obtain ⟨hB1, hB2⟩ :=
    TorusKnotSurgery.nonempty_homeomorph_lensSpace_and_card_of_unknot hs0 hB hU
  exact ⟨rfl, rfl, A, tA, cA, mA, oA, B, tB, cB, mB, oB, hA, hB, hsum, hA1, hB1, hA2, hB2⟩

end Manifold3
