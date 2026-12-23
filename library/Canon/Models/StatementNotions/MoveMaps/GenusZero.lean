/-
The maps of moves between diagrams of genus zero.
-/
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.Lemmas.FloerTheory.Naturality.System.EdgeValues
import Canon.Lemmas.FloerTheory.Naturality.System.InducedMaps
import Canon.Lemmas.FloerTheory.TriangleStepTests.GenusZeroMaps
import Canon.Lemmas.StatementNotions.StepMap.Genus
import Canon.Lemmas.StatementNotions.StepMap.GenusZero
import Canon.StatementNotions.MoveMaps

/-!
# Moves in genus zero

Every move between two diagrams of genus zero has exactly one map, an isomorphism that carries the
generator at each level to the generator at that level.

## Main results

* `StatementNotions.exists_eq_singleton_of_genus_eq_zero`: the maps of a move in genus zero.
-/

open FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s} {M : Set (n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup)}

/-- Matching the generators of two diagrams of genus zero, which both have one or both have none,
induces exactly one map, an isomorphism that keeps the level of the generator. -/
theorem exists_matching (h0 : n.diagram.genus = 0) (h1 : n'.diagram.genus = 0)
    (hs : Nonempty (n.diagram.spinGenerators s) ↔ Nonempty (n'.diagram.spinGenerators s)) :
    ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
      (∀ (r : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → Prop) (_ : ∀ x y, r x y)
        (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup),
        InducesOnHomology (levelMap (pointCoefficient r) f.levels) m ↔ m = e.toLinearMap) ∧
      ∀ x y j, e (generatorClass n h0 x j) = generatorClass n' h1 y j := by
  have hn := subsingleton_spinGenerators (s := s) h0
  have hn' := subsingleton_spinGenerators (s := s) h1
  have hc := fun (x y : n.diagram.spinGenerators s) =>
    levelCount_eq_zero_of_genus_eq_zero h0 n.path x.1 y.1
  have hc' := fun (x y : n'.diagram.spinGenerators s) =>
    levelCount_eq_zero_of_genus_eq_zero h1 n'.path x.1 y.1
  suffices ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, InducesOnHomology (levelMap
      (pointCoefficient fun (_ : n.diagram.spinGenerators s) (_ : n'.diagram.spinGenerators s) =>
        True) f.levels) e.toLinearMap by
    obtain ⟨e, he⟩ := this
    refine ⟨e, fun r hr m => ?_, fun x y j =>
      apply_single hc hc' he trivial (fun _ _ => Subsingleton.elim _ _) j⟩
    obtain rfl : r = fun _ _ => True := funext fun x => funext fun y => eq_true (hr x y)
    exact ⟨fun hm => LevelMapSanity.inducesOnHomology_unique hm he, fun h => h ▸ he⟩
  rcases isEmpty_or_nonempty (n.diagram.spinGenerators s) with h | ⟨⟨x⟩⟩
  · have h' : IsEmpty (n'.diagram.spinGenerators s) := not_nonempty_iff.1 fun h' =>
      not_nonempty_iff.2 h (hs.2 h')
    have : Subsingleton n.floerGroup := subsingleton_levelHomology h _ _
    have : Subsingleton n'.floerGroup := subsingleton_levelHomology h' _ _
    obtain ⟨m, hm⟩ := @StabilisationTests.exists_inducesOnHomology_pointCoefficient _ _
      (@Fintype.ofIsEmpty _ h') (fun _ _ => True) f.levels _ _ hc hc'
    exact ⟨0, (LinearMap.ext fun v => Subsingleton.elim (α := n'.floerGroup) _ _ :
      m = (0 : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup).toLinearMap) ▸ hm⟩
  · obtain ⟨y⟩ := hs.1 ⟨x⟩
    exact @SystemSanity.exists_linearEquiv_matching _ _ ⟨⟨x⟩, fun _ => hn.elim _ _⟩
      ⟨⟨y⟩, fun _ => hn'.elim _ _⟩ _ _ _ hc hc'

/-- **The maps of a move in genus zero**: a move between two diagrams of genus zero, which both have
one generator or both have none, has exactly one map, an isomorphism that keeps the level. -/
theorem exists_eq_singleton_of_genus_eq_zero (h : IsMoveMaps n n' M) (h0 : n.diagram.genus = 0)
    (h1 : n'.diagram.genus = 0)
    (hs : Nonempty (n.diagram.spinGenerators s) ↔ Nonempty (n'.diagram.spinGenerators s)) :
    ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, M = {e.toLinearMap} ∧
      ∀ x y j, e (generatorClass n h0 x j) = generatorClass n' h1 y j := by
  have hcarries : ∀ {n n' : FloerVertex X f s} (_ : n.diagram.genus = 0) (_ : n'.diagram.genus = 0)
      (h : n.diagram.Surface → n'.diagram.Surface) (x : n.diagram.spinGenerators s)
      (y : n'.diagram.spinGenerators s), Carries h x.1.1 y.1.1 := fun h0 h1 h _ _ =>
    carries_of_eq_zero (by omega) (by omega) h _ _
  induction h with
  | @diffeomorphism n n' d hd image =>
    obtain ⟨e, he, hv⟩ := exists_matching h0 h1 hs
    obtain ⟨h, hh⟩ := image
    exact ⟨e, Set.ext fun m => ⟨fun ⟨_, h, _, hi⟩ => (he _ (hcarries h0 h1 h) m).1 hi, fun hm =>
      ⟨FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId hd s, h, hh,
        (he _ (hcarries h0 h1 h) m).2 hm⟩⟩, hv⟩
  | @continuation n J hJ =>
    have := subsingleton_spinGenerators (s := s) h0
    obtain rfl : n.path = J := FloerTheory.NaturalitySystem.path_eq_of_genus_eq_zero h0 _ _
    exact ⟨.refl _ _, Set.ext fun m =>
      FloerTheory.NaturalitySystem.isMap_continuation_iff_of_genus_eq_zero n h0 m, fun x y j => by
        rw [Subsingleton.elim x y]
        rfl⟩
  | @perturbation n n' _ h =>
    obtain ⟨e, he, hv⟩ := exists_matching h0 h1 hs
    exact ⟨e, Set.ext fun m => he _ (hcarries h0 h1 h) m, hv⟩
  | @upper n n' σ =>
    obtain ⟨e, he, hv⟩ := exists_matching h0 h1 hs
    exact ⟨e, Set.ext fun m => (FloerTheory.TriangleStepTests.isMap_upper_iff σ h0 m).trans
      (he _ (hcarries h0 h1 _) m), hv⟩
  | @lower n n' σ =>
    obtain ⟨e, he, hv⟩ := exists_matching h0 h1 hs
    exact ⟨e, Set.ext fun m => (FloerTheory.TriangleStepTests.isMap_lower_iff σ h0 m).trans
      (he _ (hcarries h0 h1 _) m), hv⟩
  | stabilisation K _ _ ε J' hst =>
    have := hst.1
    omega
  | symm _ ih =>
    obtain ⟨e, rfl, hv⟩ := ih h1 h0 hs.symm
    refine ⟨e.symm, Set.ext fun m => ⟨?_, ?_⟩, fun x y j => e.symm_apply_eq.2 (hv y x j).symm⟩
    · rintro ⟨e', he', rfl⟩
      rw [LinearEquiv.toLinearMap_injective he']
      rfl
    · rintro rfl
      exact ⟨e, rfl, rfl⟩

end StatementNotions

end
