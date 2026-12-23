/-
The classes of a solution, in the manifold and in its infinite cyclic covering.
-/
import Canon.Lemmas.Knot.Solvable.CyclicCovering
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Knot.Solvable.LagrangianTower
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.TubeClasses

/-!
# The classes of a solution

Let `W` be an `(m/2)`-solution, with a Lagrangian and duals.  Then half of the second homology of
`W` comes from classes with intersection numbers zero that have duals.  If `m` is positive, these
classes come from the infinite cyclic covering of `W`, with equivariant intersection numbers zero.

## Main results

* `MixedLemmas.HalfSolvable.exists_classes_of_isSolution`: the classes in `W`.
* `MixedLemmas.HalfSolvable.exists_coverClasses_of_isSolution`: the classes in the covering.
-/

open AlgebraicTopology CategoryTheory SingularHomology TopManifold Topology

namespace MixedLemmas.HalfSolvable

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {i : C(M, W)} {m : ℕ}

/-- The classes in a covering to which the covering of the Lagrangian maps, with duals in the
manifold. -/
private theorem exists_classes (h : IsSolution m i) (o : Orientation (2 + 2) W)
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {p : C(E, W)} (hp : IsNormalCovering p)
    (hs : Function.Surjective p) {n : ℕ} (hn : n ≤ (m + 1) / 2)
    (hlift : ∀ (T : Type) [TopologicalSpace T] [PathConnectedSpace T]
      [LocallyPathConnectedSpace T] (g : C(T, W)) (s : T) (e : E), p e = g s →
        (FundamentalGroup.map g s).range ≤ derivedSeries (FundamentalGroup W (g s)) n →
          ∃ F : C(T, E), F s = e ∧ p.comp F = g) (o' : Orientation (2 + 2) E) :
    ∃ (k : ℕ) (l : Fin k → H₂ E) (d : Fin k → H₂ W),
      (∀ i j (τ : deckTransformations p),
        IsIntersectionNumber o' (l i) (push₂ (τ.1 : C(E, E)) (l j)) 0) ∧
      (∀ i j, IsIntersectionNumber o (push₂ p (l i)) (d j) (if i = j then 1 else 0)) ∧
      Module.rank ℤ (H₂ W) = 2 * k := by
  classical
  obtain ⟨⟨hW, _, -⟩, _, -⟩ := h.isH1Bordism
  have := hW.pathConnectedSpace
  obtain ⟨k, l, d, hll, hld, -, -, hk⟩ := (Supplements.hasDualClasses_of_isSolution
    h).exists_piece (V := W) hW hW (f := .id W) (b' := 0) (r := p) (q := .id W)
    hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
    (fun v => (map_derivedSeries_le_derivedSeries _ _).trans (derivedSeries_antitone _ hn))
    (fun v => (map_derivedSeries_le_derivedSeries _ _).trans (derivedSeries_antitone _ bot_le))
    hp hs ⟨(Homeomorph.refl W).isCoveringMap, fun x y h => ⟨1, rfl, h⟩⟩ hlift
    (fun T _ _ _ g s e he _ => ⟨g, he.symm, rfl⟩) o' o
  refine ⟨k, l, d, hll, fun i j => ?_, hk⟩
  have h1 : integralH2Map (ContinuousMap.id W) (d j) = d j := by
    rw [integralH2Map, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
    rfl
  have h2 := hld i j 1
  rw [if_congr (and_iff_left rfl) rfl rfl] at h2
  exact (congrArg (fun y => IsIntersectionNumber o (push₂ p (l i)) y _) h1).mp h2

/-- **The classes in the manifold**, for a solution of any level. -/
theorem exists_classes_of_isSolution (h : IsSolution m i) (o : Orientation (2 + 2) W) :
    ∃ (k : ℕ) (l d : Fin k → H₂ W), (∀ i j, IsIntersectionNumber o (l i) (l j) 0) ∧
      (∀ i j, IsIntersectionNumber o (l i) (d j) (if i = j then 1 else 0)) ∧
      Module.rank ℤ (H₂ W) = 2 * k := by
  obtain ⟨⟨hW, -⟩, _, -⟩ := h.isH1Bordism
  have := hW.pathConnectedSpace
  have hid : ∀ x : H₂ W, push₂ (ContinuousMap.id W) x = x := fun x => by
    rw [push₂, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨k, l, d, hll, hld, hk⟩ := exists_classes h o (p := .id W)
    ⟨(Homeomorph.refl W).isCoveringMap, fun x y h => ⟨1, rfl, h⟩⟩ Function.surjective_id bot_le
    (fun T _ _ _ g s e he _ => ⟨g, he.symm, rfl⟩) o
  refine ⟨k, l, d, fun i j => ?_, fun i j => ?_, hk⟩
  · rw [← hid (l j)]
    exact hll i j 1
  · rw [← hid (l i)]
    exact hld i j

/-- **The classes in the infinite cyclic covering**, for a solution of positive level of a space
with infinite cyclic first homology. -/
theorem exists_coverClasses_of_isSolution (hm : 0 < m) (h : IsSolution m i)
    (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) ≃+ ℤ) (o : Orientation (2 + 2) W) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, W)) (t : E ≃ₜ E) (o' : Orientation (2 + 2) E)
      (k : ℕ) (l : Fin k → H₂ E) (d : Fin k → H₂ W), IsInfiniteCyclicCovering p t ∧
      (∀ i j, IsEquivariantIntersectionNumber o' p t (l i) (l j) 0) ∧
      (∀ i j, IsIntersectionNumber o (push₂ p (l i)) (d j) (if i = j then 1 else 0)) ∧
      Module.rank ℤ (H₂ W) = 2 * k := by
  obtain ⟨⟨hW, -⟩, _, -, -, hb⟩ := h.isH1Bordism
  let a := (AddEquiv.ofBijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)).hom.toAddMonoidHom hb).symm.trans e
  obtain ⟨E, _, p, t, hp, -⟩ := exists_oriented_covering hW o a
  have := hp.2.2.1
  have := hW.t2Space
  have := hp.1.t2Space
  obtain ⟨o', ho', -⟩ := FurtherNotions.LocalPreservation.existsUnique_orientation_of_isLocalHomeomorph
    hp.1.isLocalHomeomorph o
  obtain ⟨k, l, d, hll, hld, hk⟩ := exists_classes h o hp.isNormalCovering hp.2.1 (n := 1)
    (by omega) (fun T _ _ _ g s e => exists_lift_of_range_eq_derivedSeries hp.1
      (hp.range_eq_derivedSeries a (Classical.arbitrary E)) g) o'
  exact ⟨E, _, p, t, o', k, l, d, hp, fun i j => ⟨hp, ⟨o, fun c =>
    have ⟨U, hU, hc, h⟩ := ho' c; ⟨U, hU.mem_nhds hc, h⟩⟩, fun n => hll i j
      ⟨t ^ n, funext (t.apply_zpow_eq_of_apply_eq_iff hp.2.2.2.1 n)⟩⟩, hld, hk⟩

end MixedLemmas.HalfSolvable
