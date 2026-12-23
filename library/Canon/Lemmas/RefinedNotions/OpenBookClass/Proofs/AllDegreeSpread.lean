/-
Lemmas only: the spread of the degrees over the integers, for all systems of orientations.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.CanonicalSystems
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.IntegralDegreeSpread

/-!
# The spread of the degrees for all systems of orientations

In a rational homology sphere every system of orientations is canonical.  So one number bounds the
differences of the degrees of cycles over the integers that are no boundaries, on all diagrams, for
all structures, paths and systems of orientations.

## Main results

* `RefinedNotions.OpenBookClass.exists_forall_abs_sub_le`: the bound.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis SingularHomology

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold}

/-- A cycle that is no boundary contains a generator of its degree. -/
theorem IsEssentialCycle.exists_eq {D : AnalyticDiagram X.orientation} {o : D.Orientations}
    {J : D.StructurePath} {G : Set D.Generator} {M : D.Generator → ℤ}
    {v : G × Flavour.hat.levels →₀ ℤ} {e : ℤ} (h : IsEssentialCycle o J M v e) :
    ∃ x ∈ G, M x = e := by
  obtain ⟨y, hy⟩ := Finsupp.ne_iff.1 fun h0 : v = 0 => h.2.2 0 ((map_zero _).trans h0.symm)
  exact ⟨y.1, y.1.2, h.2.1 y hy⟩

/-- **The bound for all systems of orientations** of the diagrams of a rational homology sphere. -/
theorem exists_forall_abs_sub_le (hX : Finite (integralH1 X.carrier)) :
    ∃ w : ℤ, ∀ (s : X.SpinClass) (n : FloerVertex X .hat s) (o : n.diagram.Orientations)
      (M : n.diagram.Generator → ℤ), n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M →
      ∀ (v v' : n.diagram.spinGenerators s × Flavour.hat.levels →₀ ℤ) (e e' : ℤ),
        IsEssentialCycle o n.path M v e → IsEssentialCycle o n.path M v' e' → |e - e'| ≤ w := by
  obtain ⟨w, hw⟩ := exists_abs_sub_le_of_finite_homology hX
  refine ⟨w, fun s n o M hM v v' e e' h h' => ?_⟩
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | h0
  · obtain ⟨-, ⟨u⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero h0
      (n.diagram.spinGenerators s)
    obtain ⟨x, -, rfl⟩ := h.exists_eq
    obtain ⟨y, -, rfl⟩ := h'.exists_eq
    rw [(u.uniq x).trans (u.uniq y).symm, sub_self, abs_zero]
    exact w.cast_nonneg
  · have hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier :=
      ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, hX⟩
    exact hw s n o (isCanonicalOrientation hY h0 o s) M hM v v' e e' h h'

end RefinedNotions.OpenBookClass

end
