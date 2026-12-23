/-
Ideal vertices as vertices of the space glued from the whole tetrahedra.
-/
import Canon.Lemmas.SharedLemmasB.TetrahedralGluings
import Canon.Lemmas.NormalSurface.Gluing.CoordinateVectors
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# Ideal vertices as vertices

The ideal vertices of a triangulation are classes of corners of the tetrahedra.  In the space that
is glued from the whole tetrahedra they are points.

* `ComparisonTheorems.NormalEfficiency.vertex_eq_vertex_iff`: two corners give one point exactly when they
  lie at one ideal vertex.
-/

open TuraevViro

namespace ComparisonTheorems.NormalEfficiency

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

/-- Two corners give one point of the space glued from the whole tetrahedra exactly when they lie at
one ideal vertex. -/
theorem vertex_eq_vertex_iff (hg : T.HasSamePairings g) (t s : T.Tet) (a b : Fin 4) :
    g.vertex t a = g.vertex s b ↔ T.cuspAt t a = T.cuspAt s b := by
  constructor
  · intro h
    have h' := (g.vertex_eq_vertex_iff (t, a) (s, b)).1 h
    refine congrArg (Quot.lift (fun x : T.Tet × Fin 4 × Fin 4 => T.cuspAt x.1 x.2.1) ?_) h'
    rintro ⟨t, i, j⟩ _ ⟨a, hi, hj, rfl⟩
    obtain ⟨⟨f, _ | _⟩, hf⟩ := T.side.surjective (t, a)
    · rw [← hf, (hg f).1, (hg f).2]
      exact Quot.sound ⟨f, by rw [hf], by rw [hf]; exact hi.symm, rfl⟩
    · have h1 := SharedLemmasB.TetrahedralGluings.partner_side_true hg f
      rw [← hf, h1.1, h1.2]
      refine (Quot.sound ⟨f, rfl, fun e => hi ?_, ?_⟩).symm
      · rw [Equiv.Perm.inv_eq_iff_eq, T.perm_apex, hf] at e
        exact e.symm
      · simp [hf]
  · intro h
    refine congrArg (Quot.lift (fun x : T.Tet × Fin 4 => g.vertex x.1 x.2) ?_) h
    rintro ⟨t, a⟩ _ ⟨f, rfl, ha, rfl⟩
    refine (g.vertex_eq_vertex_iff _ (_, _)).2 ?_
    have := g.endPair_map (t := (T.side (f, false)).1) (a := (T.side (f, false)).2) ha.symm ha.symm
    rw [(hg f).1, (hg f).2] at this
    exact this.symm

end ComparisonTheorems.NormalEfficiency
