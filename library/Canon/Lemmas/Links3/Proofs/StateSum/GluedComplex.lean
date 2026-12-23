/-
The complexes of H-triangulations have the edges and vertices that the gluings make.
-/
import Canon.Lemmas.Links3.Proofs.StateSum.FacePairing
import Canon.Lemmas.Links3.Proofs.StateSum.LinkedComplex
import Canon.Lemmas.Links3.Proofs.StateSum.TetComplexGluing

/-!
# The complexes of H-triangulations are glued

The edges and the vertices of a complex of tetrahedra that triangulates a manifold are those that
the gluings make, so such a complex is known from its linked gluing.

## Main results

* `Published3.Links.LinkedComplexes.isGlued_of_isHTriangulationBy`: complexes of H-triangulations.
-/

open SpineCalculus TuraevViro
open scoped Manifold

noncomputable section

namespace Published3.Links.LinkedComplexes

variable (K : TetComplex)

/-- The two ends of an edge that the gluings make. -/
def gluedEnds (e : (gluing K).Edge) :
    Sym2 (Set.range fun x : K.Tet × Fin 4 => (gluing K).vertex x.1 x.2) :=
  s(⟨_, ((exists_edge_eq e).choose, (exists_edge_eq e).choose_spec.choose), rfl⟩,
    ⟨_, ((exists_edge_eq e).choose, (exists_edge_eq e).choose_spec.choose_spec.choose), rfl⟩)

/-- The two ends of an edge of a tetrahedron. -/
theorem gluedEnds_edge (t : K.Tet) (a b : Fin 4) (h : a ≠ b) :
    gluedEnds K ((gluing K).edge t a b h) = s(⟨_, (t, a), rfl⟩, ⟨_, (t, b), rfl⟩) :=
  eq_of_edge_eq
    (F := fun t a b => (s(⟨_, (t, a), rfl⟩, ⟨_, (t, b), rfl⟩) :
      Sym2 (Set.range fun x : K.Tet × Fin 4 => (gluing K).vertex x.1 x.2)))
    (fun _ _ _ => Sym2.eq_swap)
    (fun _ _ _ _ _ ha hb => congrArg₂ (s(·, ·)) (Subtype.ext (vertex_across _ ha rfl rfl))
      (Subtype.ext (vertex_across _ hb rfl rfl)))
    (exists_edge_eq ((gluing K).edge t a b h)).choose_spec.choose_spec.choose_spec.choose_spec

/-- The complex with the edges and the vertices that the gluings make. -/
@[reducible] def reglued : TetComplex where
  Tet := K.Tet
  Face := K.Face
  Edge := (gluing K).Edge
  Vertex := Set.range fun x : K.Tet × Fin 4 => (gluing K).vertex x.1 x.2
  fintypeEdge := @Fintype.ofFinite _ (inferInstanceAs (Finite (Quot _)))
  fintypeVertex := Fintype.ofFinite _
  side := K.side
  perm := K.perm
  perm_apex := K.perm_apex
  sign_perm := K.sign_perm
  vertex t a := ⟨_, (t, a), rfl⟩
  vertex_injective t _ _ h := K.vertex_injective t (vertex_eq_of_eq (congrArg Subtype.val h))
  vertex_perm f b hb := Subtype.ext <| vertex_across (gluing K) hb
    (by simp [gluing, TetComplex.mate]) (by
      change K.gluing (K.side (f, false)) = _
      rw [FacePairing.gluing_eq_gluingMap, FacePairing.gluingMap_side_false])
  edge t a b := if h : a = b then
    (gluing K).edge t a (a + 1) ((by decide : ∀ a : Fin 4, a ≠ a + 1) a)
    else (gluing K).edge t a b h
  edge_symm t a b := by
    by_cases h : a = b
    · rw [h]
    · rw [dif_neg h, dif_neg (Ne.symm h), edge_comm]
  edge_perm f a b h ha hb := by
    rw [dif_neg h, dif_neg ((K.perm f).injective.ne h)]
    exact edge_across (gluing K) h ha hb (by simp [gluing, TetComplex.mate]) (by
      change K.gluing (K.side (f, false)) = _
      rw [FacePairing.gluing_eq_gluingMap, FacePairing.gluingMap_side_false])
  ends := gluedEnds K
  ends_edge t a b h := by rw [dif_neg h, gluedEnds_edge]
  exists_edge_eq e := by
    obtain ⟨t, a, b, h, rfl⟩ := exists_edge_eq e
    exact ⟨t, a, b, h, dif_neg h⟩
  link := {e | ∃ t a b h, K.edge t a b ∈ K.link ∧ (gluing K).edge t a b h = e}

variable {K} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {L : Set M} {o : Manifold.Orientation (𝓡 3) M}

/-- **The complexes of H-triangulations** have the edges and vertices that the gluings make. -/
theorem isGlued_of_isHTriangulationBy {h : TetComplexes.complexSpace K ≃ₜ M}
    (hK : TetComplexes.IsHTriangulationBy L o K h) : IsGlued K where
  edge_eq t a b hab t' a' b' hab' e := by
    have := TetComplexes.edge_eq_of_edgeOf_eq (reglued K) h hab hab'
      (hK.edge_glued t a b t' a' b' hab hab' e)
    simpa only [reglued, dif_neg hab, dif_neg hab'] using this
  vertex_eq t a t' a' e := congrArg Subtype.val <|
    TetComplexes.vertex_eq_of_cornerPoint_eq (reglued K) h (hK.vertex_glued t a t' a' e)

end Published3.Links.LinkedComplexes
