/-
Faces of Euler characteristic zero are annuli.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.Port.Manifold.Surface.AnnulusRecognition
import Canon.Lemmas.Port.Topology.SingularHomology.EulerBridge
import Canon.Lemmas.SingularHomology.Betti

/-!
# Bordered surfaces of Euler characteristic zero

A compact connected orientable surface with non-empty boundary and Euler characteristic zero is an
annulus: the rank condition of the classification computes the singular Euler characteristic, and
`2 - 2g - b = 0` with `b > 0` leaves only the type `(0, 2)`.

## Main results

* `Manifold3.SeifertIsotopy.eulerCharacteristic_eq_of_hasEulerChar`
* `Manifold3.SeifertIsotopy.nonempty_homeomorph_annulus_of_eulerCharacteristic_eq_zero`
-/

noncomputable section

open Set CategoryTheory
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

open Port

/-- The rank condition `Port.HasEulerChar` computes the singular Euler characteristic. -/
theorem eulerCharacteristic_eq_of_hasEulerChar {X : Type} [TopologicalSpace X] {χ : ℤ}
    (h : HasEulerChar X χ) : AlgebraicTopology.eulerCharacteristic X = χ := by
  obtain ⟨r, N, hr, hN, rfl⟩ := h
  have hb : ∀ n, (AlgebraicTopology.bettiNumber n X).toNat = r n := by
    rintro (_ | n)
    · rw [AlgebraicTopology.toNat_bettiNumber_zero_eq_card_zerothHomotopy, Nat.card,
        ← rank_reducedHomology_addPoint, hr, Cardinal.toNat_natCast]
    · rw [AlgebraicTopology.toNat_bettiNumber]
      let e : ModuleCat.of ℤ (ULift ℤ) ≅ ModuleCat.of ℤ ℤ :=
        ULift.moduleEquiv.toModuleIso
      let i := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).mapIso e).app
        (TopCat.of X)).toLinearEquiv
      rw [i.finrank_eq]
      show Cardinal.toNat (Module.rank ℤ (singularHomology (n + 1) X)) = _
      rw [← rank_reducedHomology_addPoint_succ, hr, Cardinal.toNat_natCast]
  unfold AlgebraicTopology.eulerCharacteristic alternatingRankSum
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun n hn => ?_]
  · exact Finset.sum_congr rfl fun n _ => by rw [hb]
  · simp only [Finset.coe_range, mem_Iio]
    by_contra hnN
    exact hn (by simp [hb, hN n (not_lt.1 hnN)])

/-- **Faces of Euler characteristic zero are annuli.** -/
theorem nonempty_homeomorph_annulus_of_eulerCharacteristic_eq_zero {S : Type} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] (h : IsOrientableManifold 2 S)
    (hb : (manifoldBoundary 2 S).Nonempty)
    (hχ : AlgebraicTopology.eulerCharacteristic S = 0) : Nonempty (Circle × I ≃ₜ S) := by
  obtain ⟨x, hx⟩ := hb
  obtain ⟨g, b, hT, -, -⟩ := h.exists_isSurfaceOfType x
  have hb0 : 0 < b := by
    obtain ⟨q⟩ := hT.boundaryComponents
    exact Fin.pos_iff_nonempty.2 ⟨q (ConnectedComponents.mk ⟨x, hx⟩)⟩
  have h0 := eulerCharacteristic_eq_of_hasEulerChar (hT.hasEulerChar hb0)
  rw [hχ] at h0
  simp only [surfaceEulerChar] at h0
  obtain ⟨rfl, rfl⟩ : g = 0 ∧ b = 2 := by omega
  exact hT.nonempty_homeomorph_annulus

end Manifold3.SeifertIsotopy

end
