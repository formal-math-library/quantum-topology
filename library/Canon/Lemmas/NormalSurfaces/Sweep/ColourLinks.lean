/-
Colouring a vertex gives a linked state.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.MoveLinked
import Canon.Lemmas.NormalSurfaces.Pattern.Birth
import Canon.Lemmas.NormalSurfaces.Sweep.ColourStep

/-!
# Colouring a vertex and the moves of states

A vertex whose points get coloured next to exactly one coloured vertex along the edges of the
gluing moves ends of runs.  Colouring it beside no coloured vertex creates a small sphere, and
removing that again is a step.

## Main results

* `NormalSurfaces.SweepStage.isMoveLinked_of_one_neighbour`: moving ends.
* `NormalSurfaces.SweepStage.isMoveLinked_of_no_neighbour`: a new small sphere.
-/

namespace NormalSurfaces

variable {τ : Type} {V : Type*} {g : TetrahedralGluing τ} {N : ℕ}
  {D : SweptSkeleton g N V}

namespace SweepStage

variable [Finite τ] {S S' : SweepStage D} {w : V}

/-- **One coloured neighbour: the ends move.**  The vertex `w` gets coloured with `n` as its one
coloured neighbour along the edges of the gluing. -/
theorem isMoveLinked_of_one_neighbour {n : V} (hC : S'.coloured = insert w S.coloured)
    (hw : w ∉ S.coloured) (hnC : n ∈ S.coloured) (hn : D.Along w n)
    (hone : ∀ x ∈ S.coloured, D.Along w x → x = n)
    (hstate : S'.state = S.state.fill (D.vertexPoints w) (D.isGlueInvariant_vertexPoints w))
    (hS : S.state.IsSpherical) :
    S'.state.IsSpherical ∧ S.state.IsMoveLinked S'.state := by
  obtain ⟨t, x, y, hxy, hx, hy⟩ := id hn
  have hxC : D.proj t (D.pos t x) ∈ S'.coloured := by rw [hC, hx]; exact Set.mem_insert w _
  subst hx
  obtain ⟨q, r, hrun, hr⟩ := SweptSkeleton.exists_run_to (inner_of_coloured hxC) hn
    fun e => hw (e ▸ hnC)
  replace hrun := hrun.symm
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hrun.between
  obtain ⟨z, hz, hzq⟩ := hrun.exists_adj
  have hqw : D.Along (D.proj t (D.pos t x)) (D.proj t (D.pos t q)) :=
    ⟨t, z, q, hzq, by rw [hz], rfl⟩
  have hqC : D.proj t (D.pos t q) ∉ S.coloured := fun e =>
    hrun.neighbours.2.1 (hr.trans (hone _ e hqw).symm)
  have hend : q ∉ gapPoints g t r q t := by
    rw [SweptSkeleton.gapPoints_eq_vertexPoints hrun]
    exact hrun.neighbours.1
  have key := S.state.reflTransGen_endMove (t := t) hab
    (fun c ha hb => ⟨(h0 c ha hb).1, (h0 c ha hb).2.2⟩) (h1.trans h2)
    (show D.proj t (D.pos t r) ∈ S.coloured from hr ▸ hnC) hqC
    (fun u hu => show D.proj t (D.pos t u) ∉ S.coloured from ((hrun.pos_iff u).1 hu).symm ▸ hw)
    (fun u v hu hv huv => hrun.eq_of_mem_pointClass hu hv huv) hend
  have hfill : S.state.fill (gapPoints g t r q) (isGlueInvariant_gapPoints t r q) = S'.state := by
    rw [hstate]
    simp only [SweptSkeleton.gapPoints_eq_vertexPoints hrun]
  rw [hfill] at key
  exact State.isMoveLinked_of_endMoves key hS

/-- **No coloured neighbour: a small sphere appears.** -/
theorem isMoveLinked_of_no_neighbour
    (hC : S'.coloured = insert w S.coloured) (hw : w ∉ S.coloured)
    (hnone : ∀ x ∈ S.coloured, ¬D.Along w x)
    (hstate : S'.state = S.state.fill (D.vertexPoints w) (D.isGlueInvariant_vertexPoints w))
    (hS : S.state.IsSpherical) :
    S'.state.IsSpherical ∧ S.state.IsMoveLinked S'.state := by
  by_cases hex : ∃ t x, D.proj t (D.pos t x) = w
  swap
  · rw [hstate, S.state.fill_empty (P := D.vertexPoints w) _ fun t =>
      Set.eq_empty_iff_forall_notMem.2 fun x hx => hex ⟨t, x, hx⟩]
    exact ⟨hS, Relation.EqvGen.refl _⟩
  obtain ⟨t, x, rfl⟩ := hex
  have hxC : D.proj t (D.pos t x) ∈ S'.coloured := by rw [hC]; exact Set.mem_insert _ _
  obtain ⟨q, r, hrun⟩ := SweptSkeleton.exists_run (D := D) (inner_of_coloured hxC)
  have hout : ∀ {q r : Point N}, D.IsRun t q x r → r ∉ S.state.pts t := fun {q r} h e => by
    obtain ⟨z, hz, hzr⟩ := h.exists_adj
    exact hnone _ e ⟨t, z, r, hzr, by rw [hz], rfl⟩
  have hgap := SweptSkeleton.gapPoints_eq_vertexPoints hrun
  have hbirth : S.state.IsBirth t q r :=
    { exists_between := ⟨x, hrun.between⟩
      left_notMem := hout hrun.symm
      right_notMem := hout hrun
      notMem_of_between := fun z hz => show D.proj t (D.pos t z) ∉ S.coloured from
        ((hrun.pos_iff z).1 hz).symm ▸ hw
      left_notMem_gap := by rw [hgap]; exact hrun.symm.neighbours.1
      right_notMem_gap := by rw [hgap]; exact hrun.neighbours.1
      ends_ne := fun e => hrun.neighbours.2.1 (D.proj_eq_of_mem_pointClass e).symm }
  have hborn : S.state.fillGap t q r = S'.state := by
    rw [hstate]
    simp only [State.fillGap, hgap]
  have hS' : S'.state.IsSpherical := hborn ▸ hbirth.isSpherical hS
  exact ⟨hS', Relation.EqvGen.symm _ _
    (Relation.EqvGen.rel _ _ ⟨hS', hS, .inl (hborn ▸ hbirth.step)⟩)⟩

end SweepStage

end NormalSurfaces
