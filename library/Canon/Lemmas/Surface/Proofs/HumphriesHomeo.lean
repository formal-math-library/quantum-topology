/-
Humphries' bound on the number of Dehn twists, for isotopy classes of homeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.FurtherProofs.PrintedClaims.Proofs.AlekseevSchomerus.Curves
import Canon.Surface.HumphriesSystem.Proofs.LowerBound

/-!
# Humphries' bound for homeomorphisms

The mapping class group of a closed oriented surface may be formed with homeomorphisms instead of
diffeomorphisms.  Then it contains the Dehn twists about all simple closed curves, smooth or not.
Humphries' lower bound on the number of twists that generate the group is the same.

## Main result

* `Surface.two_mul_add_one_le_of_closure_leftDehnTwists_eq_top`: the bound.
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- **Humphries' bound for homeomorphisms.**  If the Dehn twists about `k` simple closed curves
generate the group of isotopy classes of orientation-preserving homeomorphisms of a closed surface
of genus `g ≥ 2`, then `k ≥ 2 g + 1`. -/
theorem two_mul_add_one_le_of_closure_leftDehnTwists_eq_top (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    {k : ℕ} (c : Fin k → Set S) (T : Fin k → HomeoMod Sg.orientation (∅ : Set S))
    (hT : ∀ i, IsLeftDehnTwist Sg.orientation (c i) (T i))
    (h : Subgroup.closure (Set.range T) = ⊤) : 2 * g + 1 ≤ k := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  choose e m _ hm hmT using fun i =>
    FurtherProofs.AlekseevSchomerus.exists_isDehnTwist_of_isLeftDehnTwist (t := (T i)⁻¹)
      (by rw [inv_inv]; exact hT i)
  obtain ⟨a, ha, hatw⟩ := Sg.exists_humphriesSystem (by omega)
  refine two_mul_add_one_le_of_isHumphriesSystem Sg hg ha hatw (fun i => e i '' c i) m hm ?_
  refine Subgroup.map_injective (Sg.bijective_toHomeoMod (by omega)).1 ?_
  rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective _
    (Sg.bijective_toHomeoMod (by omega)).2, eq_top_iff, ← h, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  rw [← inv_inv (T i), ← hmT i]
  exact inv_mem (Subgroup.subset_closure ⟨i, rfl⟩)

end Surface
