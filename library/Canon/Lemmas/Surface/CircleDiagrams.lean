/-
Topological circles on a surface as diagrams, and their general position.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Basic
import Canon.Lemmas.MarkedSurface.DiskTangle.Monogon.Flat
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main
import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion

/-!
# General position of embedded circles

An embedded circle of a surface is locally flat, with no smoothness assumed, so it is a diagram
without marked points, and so is the union of two circles that cross. An isotopy of the surface
moves one such diagram to meet a second one in finitely many crossings.

## Main results

* `Surface.isCurveDiagram_range_circle`
* `Surface.isCurveDiagram_union_of_transverse`
* `Surface.exists_finite_crossings`
-/

open Set Function Topology Port
open scoped unitInterval

namespace Surface

open MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- An embedded circle is locally a line. -/
theorem planarAt_range_circle (hS : HasPlaneCharts S) {e : Circle → S} (he : Continuous e)
    (hi : Injective e) (z : Circle) : PlanarAt (range e) (e z) {w | w.im = 0} := by
  obtain ⟨f, hf⟩ := hS (e z)
  exact planarAt_range_circle_of_mem_source f he hi hf

/-- An embedded circle is a diagram. -/
theorem isCurveDiagram_range_circle (hS : HasPlaneCharts S) {e : Circle → S} (he : Continuous e)
    (hi : Injective e) : IsCurveDiagram ∅ (range e) where
  isCompact := isCompact_range he
  unmarked := by
    rintro _ ⟨z, rfl⟩ -
    exact Or.inl (planarAt_range_circle hS he hi z)
  marked _ _ h := absurd h (notMem_empty _)
  finite_marked := by simp

/-- Two diagrams without crossings of their own that cross form a diagram. -/
theorem isCurveDiagram_union_of_transverse {A B : Set S} (hA : IsCompact A) (hB : IsCompact B)
    (hA' : ∀ x ∈ A, PlanarAt A x {w | w.im = 0}) (hB' : ∀ x ∈ B, PlanarAt B x {w | w.im = 0})
    (ht : Transverse ∅ A B) : IsCurveDiagram ∅ (A ∪ B) where
  isCompact := hA.union hB
  unmarked x hx _ := by
    by_cases hboth : x ∈ A ∩ B
    · obtain ⟨c, hxc, hc0, hcA, hcB⟩ := ht.1 x hboth (notMem_empty x)
      refine Or.inr ⟨c, hxc, hc0, ?_⟩
      rw [union_inter_distrib_right, image_union, hcA, hcB, ← union_inter_distrib_right]
      congr 1
      ext w
      simp [cross, or_comm]
    · rcases hx with hx | hx
      · refine Or.inl ((hA' x hx).of_inter_eq (U := Bᶜ) hB.isClosed.isOpen_compl
          (fun h => hboth ⟨hx, h⟩) ?_)
        ext y
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        tauto
      · refine Or.inl ((hB' x hx).of_inter_eq (U := Aᶜ) hA.isClosed.isOpen_compl
          (fun h => hboth ⟨h, hx⟩) ?_)
        ext y
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        tauto
  marked _ _ h := absurd h (notMem_empty _)
  finite_marked := by simp

/-- Transverse diagrams without marked points meet finitely often. -/
theorem finite_inter_of_transverse {K L : Set S} (ht : Transverse ∅ K L)
    (hu : IsCurveDiagram ∅ (K ∪ L)) : (K ∩ L).Finite := by
  refine hu.finite_setOf_planarAt_cross.subset fun x hx => ?_
  obtain ⟨c, hxc, hc0, hcA, hcB⟩ := ht.1 x hx (notMem_empty x)
  refine ⟨c, hxc, hc0, ?_⟩
  rw [union_inter_distrib_right, image_union, hcA, hcB, ← union_inter_distrib_right]
  congr 1
  ext w
  simp [cross, or_comm]

/-- **General position.** An isotopy of the surface carries a diagram without marked points to
meet another one in finitely many crossings, all of them simple. -/
theorem exists_finite_crossings {K L : Set S} (hK : IsCurveDiagram ∅ K)
    (hL : IsCurveDiagram ∅ L) :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      InGeneralPosition ∅ K (H 1 '' L) ∧ (K ∩ H 1 '' L).Finite := by
  obtain ⟨L', ⟨H, hc, h0, -, rfl⟩, hgp⟩ :=
    exists_ambientIsotopic_inGeneralPosition finite_empty hK hL
  exact ⟨H, hc, h0, hgp, finite_inter_of_transverse hgp.1 hgp.2⟩

end Surface
