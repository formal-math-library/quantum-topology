import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Published3.PolyhedralGluing.Truncation

/-!
# The first stage of a hierarchy is a gluing of truncated tetrahedra

The certificate of knottedness starts from a triangulation whose tetrahedra are truncated at their
vertices. This is the official truncation of the gluing of the tetrahedra.

## Main result

* `Published3.Links.TruncatedStage.exists_equiv_truncate`
-/

namespace Published3.Links.TruncatedStage

open NormalSurfaces.Knottedness Simplicial PatternedComplex
open TruncatedTetrahedron (region mapDart)

/-- The sides of the faces of a truncated tetrahedron, from those of the tetrahedron: what is left
of a side, and the two sides at the edge that cuts off the corner at its start. -/
def sideDart (x : EdgeDart × Fin 3) : TruncatedTetrahedron.Dart :=
  (x.1.1, ![(x.1.2, x.1.2), ((rot (rot x.1)).2, x.1.2), (x.1.2, (rot (rot x.1)).2)] x.2)

theorem bijective_sideDart : Function.Bijective sideDart := by decide +kernel

/-- The next sides. -/
theorem sideDart_next : ∀ x : EdgeDart,
    TruncatedTetrahedron.rot (TruncatedTetrahedron.flip (sideDart (x, 0))) =
        sideDart (rot (flip x), 1) ∧
      TruncatedTetrahedron.rot (TruncatedTetrahedron.flip (sideDart (x, 1))) = sideDart (x, 0) ∧
      TruncatedTetrahedron.rot (TruncatedTetrahedron.flip (sideDart (rot (flip x), 2))) =
        sideDart (flip x, 2) := by
  decide +kernel

/-- The same edges as sides of the other faces. -/
theorem sideDart_flip : ∀ x : EdgeDart,
    TruncatedTetrahedron.flip (sideDart (x, 0)) = sideDart (flip x, 0) ∧
      TruncatedTetrahedron.flip (sideDart (x, 1)) = sideDart (x, 2) ∧
      TruncatedTetrahedron.flip (sideDart (x, 2)) = sideDart (x, 1) := by
  decide +kernel

/-- The faces of the sides. -/
theorem region_sideDart : ∀ x : EdgeDart, region (sideDart (x, 0)) = .hexagon (apex x) ∧
    region (sideDart (x, 1)) = .hexagon (apex x) ∧ region (sideDart (x, 2)) = .triangle x.1 := by
  decide +kernel

/-- Relabellings of the vertices. -/
theorem mapDart_sideDart : ∀ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = -1 → ∀ x : EdgeDart,
    mapDart π (TruncatedTetrahedron.flip (sideDart (x, 0))) = sideDart (mapEdge π (flip x), 0) ∧
      mapDart π (TruncatedTetrahedron.flip (sideDart (x, 1))) =
        sideDart (rot (flip (mapEdge π (flip x))), 1) := by
  decide +kernel

section Truncation

variable {D : Type*} [Finite D] (G : PolyhedralGluing D) (d : D)

theorem truncate_next : G.truncate.next (d, 0) = (G.next d, 1) ∧ G.truncate.next (d, 1) = (d, 0) ∧
    G.truncate.next (G.next d, 2) = (G.flip d, 2) :=
  ⟨rfl, rfl, congrArg (fun x => (G.flip x, 2)) (G.next.symm_apply_apply d)⟩

theorem truncate_flip : G.truncate.flip (d, 0) = (G.flip d, 0) ∧
    G.truncate.flip (d, 1) = (d, 2) ∧ G.truncate.flip (d, 2) = (d, 1) :=
  ⟨rfl, rfl, rfl⟩

theorem truncate_glue : G.truncate.glue (d, 0) = (G.glue d, 0) ∧ G.truncate.glue (d, 2) = (d, 2) ∧
    (G.glue d = d → G.truncate.glue (d, 1) = (d, 1)) ∧
    (G.glue d ≠ d → G.truncate.glue (d, 1) = (G.next (G.glue d), 1)) :=
  ⟨rfl, rfl, fun h => if_pos h, fun h => if_neg h⟩

end Truncation

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

/-- The sides of the faces of the tetrahedra in coordinates. -/
def sides : Fin h.simplicialComplex.size ≃ Fin n × EdgeDart :=
  edgeDartEquiv n

/-- The sides of the faces of the truncated tetrahedra in coordinates. -/
def stageSides : Fin (stage v h).size ≃ Fin n × TruncatedTetrahedron.Dart :=
  Stage.dartEquiv n

theorem sides_flip (d : Fin h.simplicialComplex.size) :
    sides h (h.simplicialComplex.flip d) = ((sides h d).1, flip (sides h d).2) :=
  edgeDartEquiv_lift _ _

theorem sides_rot (d : Fin h.simplicialComplex.size) :
    sides h (h.simplicialComplex.rot d) = ((sides h d).1, rot (sides h d).2) :=
  edgeDartEquiv_lift _ _

theorem sides_next (d : Fin h.simplicialComplex.size) :
    sides h (h.simplicialComplex.next d) = ((sides h d).1, rot (flip (sides h d).2)) := by
  rw [PatternedComplex.next_apply, sides_rot, sides_flip]

theorem sides_glue (d : Fin h.simplicialComplex.size) :
    sides h (h.simplicialComplex.glue d) = glueFun v (sides h d) :=
  edgeDartEquiv_gluePerm h _

theorem stageSides_flip (d : Fin (stage v h).size) : stageSides h ((stage v h).flip d) =
    ((stageSides h d).1, TruncatedTetrahedron.flip (stageSides h d).2) :=
  Stage.dartEquiv_lift _ _

theorem stageSides_rot (d : Fin (stage v h).size) : stageSides h ((stage v h).rot d) =
    ((stageSides h d).1, TruncatedTetrahedron.rot (stageSides h d).2) :=
  Stage.dartEquiv_lift _ _

theorem stageSides_next (d : Fin (stage v h).size) : stageSides h ((stage v h).next d) =
    ((stageSides h d).1,
      TruncatedTetrahedron.rot (TruncatedTetrahedron.flip (stageSides h d).2)) := by
  rw [PatternedComplex.next_apply, stageSides_rot, stageSides_flip]

theorem stageSides_glue (d : Fin (stage v h).size) :
    stageSides h ((stage v h).glue d) = Stage.glueFun v (stageSides h d) :=
  Stage.dartEquiv_gluePerm h _

/-- The sides of the faces of the truncated tetrahedra, from those of the tetrahedra. -/
noncomputable def sideEquiv : Fin h.simplicialComplex.size × Fin 3 ≃ Fin (stage v h).size :=
  ((sides h).prodCongr (Equiv.refl _)).trans <| (Equiv.prodAssoc _ _ _).trans <|
    ((Equiv.refl _).prodCongr (Equiv.ofBijective _ bijective_sideDart)).trans (stageSides h).symm

theorem stageSides_sideEquiv (d : Fin h.simplicialComplex.size) (i : Fin 3) :
    stageSides h (sideEquiv h (d, i)) = ((sides h d).1, sideDart ((sides h d).2, i)) := by
  simp [sideEquiv]

theorem sideEquiv_next (x : Fin h.simplicialComplex.size × Fin 3) :
    sideEquiv h ((PatternedComplex.gluing h.simplicialComplex).truncate.next x) =
      (stage v h).next (sideEquiv h x) := by
  obtain ⟨d, i⟩ := x
  refine (stageSides h).injective ?_
  rw [stageSides_next, stageSides_sideEquiv h d i]
  match i with
  | 0 =>
    rw [(truncate_next _ d).1, stageSides_sideEquiv, (sideDart_next _).1]
    exact congrArg (fun y => (y.1, sideDart (y.2, 1))) (sides_next h d)
  | 1 => rw [(truncate_next _ d).2.1, stageSides_sideEquiv, (sideDart_next _).2.1]
  | 2 =>
    obtain ⟨d, rfl⟩ := (PatternedComplex.gluing h.simplicialComplex).next.surjective d
    rw [(truncate_next _ d).2.2, stageSides_sideEquiv]
    refine (congrArg (fun y => (y.1, sideDart (y.2, 2))) (sides_flip h d)).trans ?_
    refine Eq.trans ?_ (congrArg (fun y : Fin n × EdgeDart => (y.1, TruncatedTetrahedron.rot
      (TruncatedTetrahedron.flip (sideDart (y.2, 2))))) (sides_next h d)).symm
    rw [(sideDart_next _).2.2]

theorem sideEquiv_flip (x : Fin h.simplicialComplex.size × Fin 3) :
    sideEquiv h ((PatternedComplex.gluing h.simplicialComplex).truncate.flip x) =
      (stage v h).flip (sideEquiv h x) := by
  obtain ⟨d, i⟩ := x
  refine (stageSides h).injective ?_
  rw [stageSides_flip, stageSides_sideEquiv h d i]
  match i with
  | 0 =>
    rw [(truncate_flip _ d).1, stageSides_sideEquiv, (sideDart_flip _).1]
    exact congrArg (fun y => (y.1, sideDart (y.2, 0))) (sides_flip h d)
  | 1 => rw [(truncate_flip _ d).2.1, stageSides_sideEquiv, (sideDart_flip _).2.1]
  | 2 => rw [(truncate_flip _ d).2.2, stageSides_sideEquiv, (sideDart_flip _).2.2]

include h in
/-- The sides to which those of the truncated tetrahedra are glued, in coordinates. -/
theorem glueFun_sideDart (y : Fin n × EdgeDart) :
    Stage.glueFun v (y.1, sideDart (y.2, 0)) = ((glueFun v y).1, sideDart ((glueFun v y).2, 0)) ∧
      Stage.glueFun v (y.1, sideDart (y.2, 2)) = (y.1, sideDart (y.2, 2)) ∧
      (glueFun v y = y → Stage.glueFun v (y.1, sideDart (y.2, 1)) = (y.1, sideDart (y.2, 1))) ∧
      (glueFun v y ≠ y → Stage.glueFun v (y.1, sideDart (y.2, 1)) =
        ((glueFun v y).1, sideDart (rot (flip (glueFun v y).2), 1))) := by
  obtain ⟨h0, h1, h2⟩ := region_sideDart y.2
  have h3 : Stage.glueFun v (y.1, sideDart (y.2, 2)) = (y.1, sideDart (y.2, 2)) := by
    simp [Stage.glueFun, h2]
  by_cases hk : kindOf v y = .glued
  · obtain ⟨q, e⟩ := exists_matched_of_kind h hk
    have hg := (glueFun_of_matched h e).2.1
    have hm := mapDart_sideDart _ (Stage.sign_matchPerm h e) y.2
    have hy : glueFun v y ≠ y := fun hy => e.1 (congrArg (·.1) (hg.symm.trans hy) :)
    refine ⟨?_, h3, fun h => absurd h hy, fun _ => ?_⟩
    · rw [(Stage.glueFun_of_matched h (d := (y.1, sideDart (y.2, 0))) h0 e).2.1, hg, ← hm.1]
    · rw [(Stage.glueFun_of_matched h (d := (y.1, sideDart (y.2, 1))) h1 e).2.1, hg, ← hm.2]
  · have hg := glueFun_eq_self hk
    have hp : Stage.partner v (y.1, apex y.2) = none := by
      simpa [kindOf] using hk
    rw [hg]
    exact ⟨by simp [Stage.glueFun, h0, hp], h3, fun _ => by simp [Stage.glueFun, h1, hp],
      fun h => absurd rfl h⟩

theorem sideEquiv_glue (x : Fin h.simplicialComplex.size × Fin 3) :
    sideEquiv h ((PatternedComplex.gluing h.simplicialComplex).truncate.glue x) =
      (stage v h).glue (sideEquiv h x) := by
  obtain ⟨d, i⟩ := x
  refine (stageSides h).injective ?_
  rw [stageSides_glue, stageSides_sideEquiv h d i]
  have key := glueFun_sideDart h (sides h d)
  have hs : sides h ((PatternedComplex.gluing h.simplicialComplex).glue d) =
    glueFun v (sides h d) := sides_glue h d
  match i with
  | 0 => rw [(truncate_glue _ d).1, stageSides_sideEquiv, key.1, hs]
  | 1 =>
    by_cases hd : (PatternedComplex.gluing h.simplicialComplex).glue d = d
    · rw [(truncate_glue _ d).2.2.1 hd, stageSides_sideEquiv, key.2.2.1 (by rw [← hs, hd])]
    · rw [(truncate_glue _ d).2.2.2 hd, stageSides_sideEquiv,
        key.2.2.2 fun e => hd ((sides h).injective (hs.trans e)), ← hs]
      exact congrArg (fun y => (y.1, sideDart (y.2, 1))) (sides_next h _)
  | 2 => rw [(truncate_glue _ d).2.1, stageSides_sideEquiv, key.2.1]

/-- **The first stage is the truncation** of the gluing of the tetrahedra: the sides of the faces
correspond, with the next sides, the other sides of the edges and the sides to which they are
glued. -/
theorem exists_equiv_truncate :
    ∃ e : Fin h.simplicialComplex.size × Fin 3 ≃ Fin (stage v h).size, ∀ x,
      e ((PatternedComplex.gluing h.simplicialComplex).truncate.next x) = (stage v h).next (e x) ∧
      e ((PatternedComplex.gluing h.simplicialComplex).truncate.flip x) = (stage v h).flip (e x) ∧
      e ((PatternedComplex.gluing h.simplicialComplex).truncate.glue x) = (stage v h).glue (e x) :=
  ⟨sideEquiv h, fun x => ⟨sideEquiv_next h x, sideEquiv_flip h x, sideEquiv_glue h x⟩⟩

end Published3.Links.TruncatedStage
