import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Induced
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Sections
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Kinds

/-!
# The maps in homology between sections of a column

Between sections of a pair of cuts with at most one critical point in its time, the maps in homology
to be composed are induced by pure maps over the disc, relative to its outside, of the kind of what
happens between the two times: equivalences where no critical point is passed, and where one is
passed morphisms of the degree of that point that are not null. Composites are of these kinds again.

## Main definitions

* `LinkHomology.KhovanovRozansky.IsInducedByKindMap`.

## Main results

* `LinkHomology.KhovanovRozansky.IsInducedByKindMap.comp`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.KhovanovRozansky

open LinkCobordism LinkCobordism.ColumnCut

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  {K : T.ColumnCut c r a b X.drawing Y.drawing} {n : ℕ} {d : ℤ} {s t u : ℝ}
  {W W' W'' : DrawnDiagram}

/-- A map in homology between the diagrams of two sections that is induced, relative to the outside
of the disc, by a pure map over the disc of the kind of the time between them, with `d` the degree
of a critical point. -/
def IsInducedByKindMap (n : ℕ) (d : ℤ) (S : K.Section s W) (S' : K.Section t W')
    (φ : GradedMap n W.diagram W'.diagram) : Prop :=
  ∃ e f, T.HasLocalDegree d c r s t e ∧ IsKindMap T n d c r s t (S.replacement S') f ∧
    (DiscCut.innerTangle (S.sharesPieces S')).source.IsPure
      (DiscCut.innerTangle (S.sharesPieces S')).target f ∧
    (S.replacement S').Induces n ((1 - n) * e) f φ

/-- A map over the disc of the kind of the time is a morphism of the degree of that kind. -/
theorem IsKindMap.isChainMap {D D' : LinkDiagram} {L : DiagramMatching D D'}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {e : ℤ} (h : IsKindMap T n d c r s t L f)
    (he : T.HasLocalDegree d c r s t e) :
    L.IsChainMap n (resolutionParity D' - resolutionParity D) ((1 - n) * e) f := by
  rcases he with ⟨hreg, rfl⟩ | ⟨hcrit, rfl⟩
  · simpa using (h.1 hreg).1
  · exact (h.2 hcrit).1

variable {S : K.Section s W} {S' : K.Section t W'} {S'' : K.Section u W''}
  {φ : GradedMap n W.diagram W'.diagram} {ψ : GradedMap n W'.diagram W''.diagram}

/-- Maps of these kinds compose where only one critical point is passed. -/
theorem IsInducedByKindMap.comp
    (hone : ∀ p ∈ T.columnPiece c r a b, ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    (hst : s ≤ t) (htu : t ≤ u) (hφ : IsInducedByKindMap n d S S' φ)
    (hψ : IsInducedByKindMap n d S' S'' ψ) :
    IsInducedByKindMap n d S S'' (GradedMap.comp φ ψ) := by
  obtain ⟨e, f, he, hf, hfp, hfi⟩ := hφ
  obtain ⟨e', g, he', hg, hgp, hgi⟩ := hψ
  have hmid : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p → p.2 ≠ t := fun p hp hpc e =>
    (S'.isGenericOver.1 p ⟨hp.1, e, mem_univ _⟩).1 hpc
  have hsub := S.time_mem.1
  have hk := hf.comp hg rfl (DiscCut.sharesOutside (S.sharesPieces S') (S'.sharesPieces S'')) hone
      hmid hsub hst htu S''.time_mem.2
  have hc := (DiscCut.crossings_trans_replacement (S.sharesPieces S') (S'.sharesPieces S'')).ge
  have hm := (DiscCut.marks_trans_replacement (S.sharesPieces S') (S'.sharesPieces S'')).ge
  have ha := (DiscCut.arcs_trans_replacement (S.sharesPieces S') (S'.sharesPieces S'')).ge
  let L := S.replacement S'
  let L' := S'.replacement S''
  let M := S.replacement S''
  refine ⟨e + e', _, he.add he' hone hmid hsub hst htu S''.time_mem.2,
    ⟨fun hreg => (hk.1 hreg).restrict (L := L.trans L' rfl) (hσ := hc) (hslot := M.slot_eq)
      (harc := M.arc_eq) hm ha, fun hcrit => ⟨(hk.2 hcrit).1.restrict (L := L.trans L' rfl)
        (hσ := hc) (hslot := M.slot_eq) (harc := M.arc_eq) hm ha, fun h => (hk.2 hcrit).2
        (h.restrict (L := M) (hσ := (DiscCut.crossings_trans_replacement (S.sharesPieces S')
            (S'.sharesPieces S'')).le)
          (hslot := (L.trans L' rfl).slot_eq) (harc := (L.trans L' rfl).arc_eq)
          (DiscCut.marks_trans_replacement (S.sharesPieces S') (S'.sharesPieces S'')).le
              (DiscCut.arcs_trans_replacement (S.sharesPieces S') (S'.sharesPieces S'')).le)⟩⟩,
              TangleEmbedding.IsPure.comp (ι' := (DiscCut.innerTangle
              (S.sharesPieces S')).target) hgp hfp, ?_⟩
  have h₂ := hgi.comp rfl hfi (hg.isChainMap he') (hf.isChainMap he) (add_sub_cancel _ _)
    (add_sub_cancel _ _)
  rw [← mul_add] at h₂
  exact h₂

end Canon.LinkHomology.KhovanovRozansky
