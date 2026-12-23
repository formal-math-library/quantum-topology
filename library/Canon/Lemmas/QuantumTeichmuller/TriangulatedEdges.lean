import Canon.QuantumTeichmuller.OrderedTriangulation
import Canon.TuraevViro.GluedTetrahedra

/-!
# The edges of a space glued by an ordered triangulation

If the sides of the tetrahedra of a triangulation `T` by glued tetrahedra are glued as in an ordered
triangulation `X`, by the maps that keep the order of the vertices, then the edges of `T` are those
of `X`.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.edge_eq_edge_iff_of_gluing`.
-/

open TuraevViro

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation} {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
  {φ : X.Tet ≃ T.Tet}

/-- Two edges of tetrahedra form one edge of `X` exactly if they form one edge of `T`, when `T` has
the gluings of `X`. -/
theorem edge_eq_edge_iff_of_gluing
    (h : ∀ f : T.Face,
      X.partner (φ.symm (T.side (f, false)).1, (T.side (f, false)).2) =
          (φ.symm (T.side (f, true)).1, (T.side (f, true)).2) ∧
        ∀ k : Fin 3,
          T.perm f ((T.side (f, false)).2.succAbove k) = (T.side (f, true)).2.succAbove k)
    {t t' : X.Tet} {s s' : TetEdge} :
    X.edge t s = X.edge t' s' ↔ T.edge (φ t) s = T.edge (φ t') s' := by
  constructor
  · refine fun e => congrArg (Quot.lift (fun x : X.Tet × TetEdge => T.edge (φ x.1) x.2) ?_) e
    rintro ⟨u, a⟩ ⟨u', a'⟩ ⟨i, j, k, -, hu, ha, ha'⟩
    obtain ⟨⟨f, b⟩, hf⟩ := T.side.surjective (φ u, i)
    obtain ⟨hpart, hperm⟩ := h f
    simp only at hu ha ha'
    cases b
    · rw [hf] at hpart hperm
      simp only [Equiv.symm_apply_apply] at hpart hperm
      rw [hpart] at hu ha'
      refine Quot.sound ⟨f, by rw [hf], ?_, by simp [hu], ?_⟩
      · rw [hf]
        simp [ha, Fin.ne_succAbove]
      · simp only [ha, ha', Finset.image_insert, Finset.image_singleton, hperm]
    · rw [hf] at hpart hperm
      simp only [Equiv.symm_apply_apply] at hpart hperm
      have hp := (congrArg X.partner hpart).symm.trans (X.partner_involutive _)
      rw [hp] at hu ha'
      refine (Quot.sound ⟨f, by simp [hu], ?_, by rw [hf], ?_⟩).symm
      · simp [ha', Fin.ne_succAbove]
      · simp only [ha, ha', Finset.image_insert, Finset.image_singleton, hperm]
  · intro e
    have key := congrArg (Quot.lift (fun x : T.Tet × TetEdge => X.edge (φ.symm x.1) x.2) ?_) e
    · simpa [GluedTetrahedra.edge] using key
    rintro ⟨u, a⟩ ⟨u', a'⟩ ⟨f, hu, ha, hu', ha'⟩
    obtain ⟨hpart, hperm⟩ := h f
    simp only at hu ha hu' ha'
    obtain ⟨p, q, -, hpq⟩ := Finset.card_eq_two.1 a.2
    have hp : p ≠ (T.side (f, false)).2 := fun hp => ha (by simp [hpq, ← hp])
    have hq : q ≠ (T.side (f, false)).2 := fun hq => ha (by simp [hpq, ← hq])
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hp
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
    refine Quot.sound ⟨(T.side (f, false)).2, j, k, ?_, ?_, hpq, ?_⟩
    · simp only [hu, hpart]
      intro he
      rw [Prod.ext_iff] at he
      have : T.side (f, true) = T.side (f, false) := Prod.ext (φ.symm.injective he.1) he.2
      simpa using T.side.injective this
    · simp only [hu, hpart, hu']
    · simp only [hu, hpart, ha', hpq, Finset.image_insert, Finset.image_singleton, hperm]

end QuantumTeichmuller.OrderedTriangulation
