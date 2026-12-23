import Canon.Lemmas.StableMappingClass.Assembly.Proofs.BoundaryCircle
import Canon.Lemmas.StableMappingClass.Assembly.Range
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.ModEquiv
import Canon.Lemmas.StableMappingClass.Classifying.Nerve
import Canon.Lemmas.StableMappingClass.GroupCompletion.Cohomology
import Canon.Lemmas.StableMappingClass.HomSpaces.BarHomology
import Canon.Lemmas.StableMappingClass.Tower.Exactness

/-!
# The rank of rational cohomology in the stable range does not depend on the genus

## Main results

* `StableMappingClass.UpperBound.rank_groupCohomology_mod_eq`: surfaces with one boundary circle of
  genus in the range have equal ranks.
-/

open CategoryTheory Simplicial Opposite
open Surface.Johnson (wordStabilizer)
open scoped Manifold ContDiff
open StableMappingClass.Classifying StableMappingClass.GroupStability

noncomputable section

namespace StableMappingClass.UpperBound

variable {G H : Type} [Group G] [Group H]

/-- A homomorphism bijective in rational cohomology of classifying spaces keeps the rank. -/
theorem rank_groupCohomology_eq_of_bijective (φ : G →* H) (d : ℕ)
    (h : Function.Bijective (cohomologyMap ℚ (barMap φ) d)) :
    Module.rank ℚ (groupCohomology (Rep.trivial ℚ H ℚ) d) =
      Module.rank ℚ (groupCohomology (Rep.trivial ℚ G ℚ) d) :=
  (((LinearEquiv.ofBijective _ (bijective_barClass (k := ℚ) (G := H) d)).trans
    (LinearEquiv.ofBijective _ h)).trans
      (LinearEquiv.ofBijective _ (bijective_barClass (k := ℚ) (G := G) d)).symm).rank_eq

/-- An isomorphism of groups keeps the rank. -/
theorem rank_groupCohomology_eq_of_mulEquiv (e : G ≃* H) (d : ℕ) :
    Module.rank ℚ (groupCohomology (Rep.trivial ℚ H ℚ) d) =
      Module.rank ℚ (groupCohomology (Rep.trivial ℚ G ℚ) d) := by
  refine rank_groupCohomology_eq_of_bijective e.toMonoidHom d
    ((IsHomologyIso.of_bijective fun l => ?_).bijective_cohomologyMap d)
  refine ⟨fun a b hab => ?_, fun b => ⟨(barMap e.symm.toMonoidHom).app l b, ?_⟩⟩
  · have := congrArg ((barMap e.symm.toMonoidHom).app l) hab
    refine (Subtype.ext (funext fun i => funext fun j => ?_))
    exact (e.symm_apply_apply _).symm.trans
      ((congrFun (congrFun (congrArg Subtype.val this) i) j).trans (e.symm_apply_apply _))
  · exact Subtype.ext (funext fun i => funext fun j => e.apply_symm_apply _)

/-- A homomorphism bijective on integral homology keeps the rank of rational cohomology. -/
theorem rank_groupCohomology_eq_of_trivialMap (φ : G →* H) (d : ℕ)
    (h : Function.Bijective (trivialMap φ d)) :
    Module.rank ℚ (groupCohomology (Rep.trivial ℚ H ℚ) d) =
      Module.rank ℚ (groupCohomology (Rep.trivial ℚ G ℚ) d) :=
  have hℚ := HomSpaces.isHomologyIsoIn_rat (HomSpaces.isHomologyIsoIn_barMap φ d h)
  rank_groupCohomology_eq_of_bijective φ d
    ⟨injective_cohomologyMap_of_cycles _ hℚ.1, surjective_cohomologyMap_of_boundaries _ hℚ.2⟩

/-- In the stable range the stabilisers of the surface words have equal ranks. -/
theorem rank_groupCohomology_wordStabilizer_eq {g d : ℕ} (hd : 3 * d + 3 ≤ g) {g' : ℕ}
    (hg : g ≤ g') :
    Module.rank ℚ (groupCohomology (Rep.trivial ℚ (wordStabilizer g') ℚ) d) =
      Module.rank ℚ (groupCohomology (Rep.trivial ℚ (wordStabilizer g) ℚ) d) := by
  induction g', hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact (rank_groupCohomology_eq_of_trivialMap _ d
      (Assembly.bijective_stabExt_back_of_exact Tower.isExactInRange
        (g := n) (hd.trans hn))).trans ih

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The mapping class group of a surface with one boundary circle is isomorphic to the stabiliser
of the surface word. -/
theorem nonempty_modEquiv (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) :
    Nonempty (Surface.Mod o (∅ : Set S) ≃* wordStabilizer g) := by
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨c, hci, hcr⟩ := Assembly.exists_boundaryCircle_of_isOfType o hS
  have hx : c 1 ∈ (𝓡∂ 2).boundary S := hcr.subset (Set.mem_range_self 1)
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci fun z => hcr.subset (Set.mem_range_self z)
  obtain ⟨e, -⟩ := exists_modEquiv (o := o) hS hg hx μ c rfl hci hcr (ε := 1)
    (by simpa [FundamentalGroup.circleClass] using hμ)
  exact ⟨e⟩

/-- The mapping class group has the rank of the stabiliser of the surface word. -/
theorem rank_groupCohomology_mod (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) (d : ℕ) :
    Module.rank ℚ (groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) d) =
      Module.rank ℚ (groupCohomology (Rep.trivial ℚ (wordStabilizer g) ℚ) d) := by
  obtain ⟨e⟩ := nonempty_modEquiv o hS hg
  exact (rank_groupCohomology_eq_of_mulEquiv e d).symm

/-- **In the stable range the rank does not depend on the genus.** -/
theorem rank_groupCohomology_mod_eq {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
    (o : Manifold.Orientation (𝓡∂ 2) S) (o' : Manifold.Orientation (𝓡∂ 2) S') {g g' d : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hS' : Surface.IsOfType S' g' 1 0) (hd : 3 * d + 3 ≤ g)
    (hg : g ≤ g') :
    Module.rank ℚ (groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) d) =
      Module.rank ℚ (groupCohomology (Rep.trivial ℚ (Surface.Mod o' (∅ : Set S')) ℚ) d) := by
  rw [rank_groupCohomology_mod o hS (by omega), rank_groupCohomology_mod o' hS' (by omega),
    rank_groupCohomology_wordStabilizer_eq hd hg]

end StableMappingClass.UpperBound
