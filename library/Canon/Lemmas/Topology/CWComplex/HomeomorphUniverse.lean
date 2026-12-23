/-
Lemmas only: finite CW structures along homeomorphisms between universes.
-/
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# Finite CW structures along homeomorphisms between universes

A space homeomorphic to a finite CW complex, in any universe, has a finite CW structure.

## Main results

* `Topology.CWComplex.exists_finite_of_homeomorph`
-/

universe u v

open Metric Set Topology.RelCWComplex

namespace Topology.CWComplex

/-- A space homeomorphic to a finite CW complex in any universe has a finite CW structure. -/
theorem exists_finite_of_homeomorph {X : Type u} [TopologicalSpace X] {Y : Type v}
    [TopologicalSpace Y] [CWComplex (univ : Set X)] [hX : Finite (univ : Set X)] (e : X ≃ₜ Y) :
    ∃ _ : CWComplex (univ : Set Y), Finite (univ : Set Y) := by
  have := hX.finite_cell
  let f (n : ℕ) : Shrink.{v} (cell (univ : Set X) n) ≃ cell (univ : Set X) n :=
    (equivShrink _).symm
  let g (n : ℕ) (i : Shrink.{v} (cell (univ : Set X) n)) : PartialEquiv (Fin n → ℝ) Y :=
    (map n (f n i)).trans e.toEquiv.toPartialEquiv
  have hg (n : ℕ) (i) (s : Set (Fin n → ℝ)) : g n i '' s = e '' (map n (f n i) '' s) :=
    (image_image e (map n (f n i)) s).symm
  refine ⟨_, finite_mkFinite univ (fun n => Shrink.{v} (cell (univ : Set X) n)) g
    (hX.eventually_isEmpty_cell.mono fun n hn => (f n).isEmpty) (fun n => .of_equiv _ (f n).symm)
    (fun n i => ?_) (fun n i => e.continuous.comp_continuousOn (continuousOn n _))
    (fun n i => ?_) (fun a _ b _ hab => ?_) (fun n i x hx => ?_) (eq_univ_of_forall fun y => ?_)⟩
  · simp [g, source_eq]
  · exact (continuousOn_symm n (f n i)).comp e.symm.continuous.continuousOn fun y hy => by
      simpa [g] using hy
  · have hne : (⟨a.1, f a.1 a.2⟩ : Σ n, cell (univ : Set X) n) ≠ ⟨b.1, f b.1 b.2⟩ := fun h =>
      hab ((Equiv.sigmaCongrRight f).injective h)
    simp only [Function.onFun, hg]
    exact (disjoint_image_iff e.injective).2
      (pairwiseDisjoint (mem_univ _) (mem_univ _) hne)
  · obtain ⟨I, hI⟩ := mapsTo n (f n i)
    obtain ⟨m, hm, j, -, z, hz, hzx⟩ := by simpa only [mem_iUnion, exists_prop] using hI hx
    exact mem_iUnion₂.2 ⟨m, hm, mem_iUnion.2 ⟨(f m).symm j, z, hz, by simp [g, hzx]⟩⟩
  · obtain ⟨n, j, z, hz, hzy⟩ := by
      simpa only [mem_iUnion] using (union (C := (univ : Set X))).ge (mem_univ (e.symm y))
    exact mem_iUnion₂.2 ⟨n, (f n).symm j, z, hz, by simp [g, hzy]⟩

end Topology.CWComplex
