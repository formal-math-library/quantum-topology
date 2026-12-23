/-
The darts of a complex seen in the complex with plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Refinements
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.RefinedFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapDiscs
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseEdge

/-!
# The darts of the boundary over those of a complex with plates

A lake dart is hidden when it is off the rim in its part; any other lake dart lies over a lake dart
of the complex with plates, a kept one over itself and one of the rim over the edge in whose path it
is. Mates of hidden darts are hidden, and those of the others lie over mates.

## Main definitions

* `PatternedComplex.CollapseSetting.Refinements.IsHidden`,
  `PatternedComplex.CollapseSetting.Refinements.below`,
  `PatternedComplex.CollapseSetting.Refinements.IsHead`.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.below_boundaryMate`,
  `PatternedComplex.CollapseSetting.Refinements.exists_isHead`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv StateCircles PlateData

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D}

/-- A dart of the plated complex off the lakes is kept or beside a region of a chain. -/
theorem eq_old_or_across {a : Fin (C.plated D).size} (ha : (C.plated D).kind a ≠ .lake) :
    (∃ d ∈ D.kept, S.old d = a) ∨
      ∃ k, ∃ x ∈ (S.part k).quadDarts (S.out k), S.across (S.emb k x) = a := by
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective a
  rw [plated_kind_apply] at ha
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩
  · exact .inl ⟨d, hd, S.old_of_mem hd⟩
  · rcases D.exists_isCorner_or_none (i, j) with ⟨c, hc⟩ | hn
    · obtain ⟨e, he, hce⟩ := id hc
      have hg : C.glue c ∉ D.kept := hce ▸ D.glue_side_not_mem i e j he
      obtain ⟨k, x, hx, hxc⟩ := S.exists_quad_of_glue hc.mem hg
      refine .inr ⟨k, x, hx, ?_⟩
      rw [hxc]
      exact S.across_of_isCorner (by rwa [C.glue_glue])
    · exact absurd (by simp [plateKind, hn]) ha
  · exact absurd rfl ha

namespace Refinements

variable (R : S.Refinements)

/-- A lake of a part off its chain and off the rim of its plate. -/
def IsHidden (d : Fin C.size) : Prop :=
  ∃ k x, (S.part k).IsOffChain (S.out k) x ∧ ¬ (S.part k).IsRim (R.cell k) (R.path k) x ∧
    S.emb k x = d

/-- The dart of the plated complex below a dart. -/
noncomputable def below : Fin C.size → Fin (C.plated D).size :=
  S.byPart S.old fun k x => IsRefinement.owner (R.cell k) (R.path k) (R.face k) x

/-- A lake dart that begins what lies below it. -/
def IsHead (d : Fin C.size) : Prop :=
  C.kind d = .lake ∧ (d ∈ D.kept ∨ ∃ k, ∃ a, R.cell k a ∧
    ∃ x, (R.path k a).head? = some x ∧ S.emb k x = d)

/-- A kept dart lies over itself. -/
theorem below_of_mem {d : Fin C.size} (hd : d ∈ D.kept) : R.below d = S.old d :=
  S.byPart_of_mem _ _ hd

/-- A dart of a path lies over its edge. -/
theorem below_emb {k : Fin S.count} {a : Fin (C.plated D).size} (ha : R.cell k a)
    {x : Fin (S.part k).size} (hx : x ∈ R.path k a) : R.below (S.emb k x) = a :=
  (S.byPart_emb _ _ k x).trans ((R.isRefinement k).owner_eq ha hx)

/-- A kept dart is not hidden. -/
theorem not_isHidden_of_mem {d : Fin C.size} (hd : d ∈ D.kept) : ¬ R.IsHidden d := by
  rintro ⟨k, x, -, -, rfl⟩
  exact S.emb_notMem k x hd

/-- A dart of a rim is not hidden. -/
theorem not_isHidden_emb {k : Fin S.count} {x : Fin (S.part k).size}
    (hx : (S.part k).IsRim (R.cell k) (R.path k) x) : ¬ R.IsHidden (S.emb k x) := by
  rintro ⟨l, y, -, hy, e⟩
  obtain rfl := S.eq_of_emb_eq l k y x e
  exact hy (S.emb_injective l e ▸ hx)

/-- A lake is kept or of a part, off its chain. -/
theorem lake_cases (S : C.CollapseSetting D) {d : Fin C.size} (hd : C.kind d = .lake) :
    d ∈ D.kept ∨ ∃ k x, (S.part k).IsOffChain (S.out k) x ∧ S.emb k x = d := by
  by_cases h : d ∈ D.kept
  · exact .inl h
  obtain ⟨k, x, rfl⟩ := S.exists_emb h
  have hq : x ∉ (S.part k).quadDarts (S.out k) := fun hq => by
    rw [(S.chain_dart k hq).1] at hd
    exact RegionKind.noConfusion hd
  exact .inr ⟨k, x, ⟨(S.kind_emb k x hq).trans hd, hq⟩, rfl⟩

/-- A region of a chain is on the rim, across from its side. -/
theorem face_quad {k : Fin S.count} {w : Fin (S.part k).size}
    (hw : w ∈ (S.part k).quadDarts (S.out k)) :
    (S.part k).IsRim (R.cell k) (R.path k) w ∧
      (C.plated D).SameRegion (S.across (S.emb k w)) (R.face k w) ∧
      (C.plated D).kind (S.across (S.emb k w)) = .glued := by
  obtain ⟨hc, hp⟩ := R.path_across k w hw
  refine ⟨⟨_, hc, by simp [hp]⟩, (R.isRefinement k).face_path _ hc w (by simp [hp]), ?_⟩
  obtain ⟨hk, hkept, -⟩ := S.chain_dart k hw
  rw [across, (C.plated D).kind_glue, S.kind_old hkept, C.kind_glue, hk]

/-- **Off the chain the lakes are in lakes of the plate.** -/
theorem kind_face {k : Fin S.count} {x : Fin (S.part k).size}
    (hx : (S.part k).IsOffChain (S.out k) x) : (C.plated D).kind (R.face k x) = .lake := by
  by_contra hne
  have hr := R.isRefinement k
  have hcell := hr.face_cell x hx.1
  obtain ⟨d, hd, e⟩ | ⟨l, w, hw, e⟩ := S.eq_old_or_across hne
  · exact R.not_cell_old k d hd (e ▸ hcell)
  obtain rfl := R.eq_of_cell l k _ (e ▸ (R.path_across l w hw).1) hcell
  have hreg := (R.face_quad hw).2.1
  rw [e] at hreg
  have hjoin := hr.face_connected x w hx.1 (S.chain_dart l hw).2.2.2 hreg
  refine hx.2 ((Iff.of_eq (Setoid.eqvGen_le (s := Setoid.ker fun y => y ∈
    (S.part l).quadDarts (S.out l)) (fun u v huv => propext ?_) hjoin)).2 hw)
  obtain ⟨-, rfl | ⟨hr', rfl⟩⟩ := huv
  · exact (S.shape l).chain.next_mem_quadDarts_iff.symm
  · refine iff_of_false (fun hq => hr' (R.face_quad hq).1) fun hq => hr' ?_
    exact (hr.isRim_boundaryMate_iff).1 (R.face_quad hq).1

/-- The edge of a dart of a rim off the chain is a lake. -/
theorem kind_owner {k : Fin S.count} {a : Fin (C.plated D).size} (ha : R.cell k a)
    {x : Fin (S.part k).size} (hx : (S.part k).IsOffChain (S.out k) x) (hxa : x ∈ R.path k a) :
    (C.plated D).kind a = .lake :=
  ((C.plated D).kind_eq_of_sameRegion ((R.isRefinement k).face_path a ha x hxa)).symm.trans
    (R.kind_face hx)

/-- A dart beside a chain is alone in the path of the dart beside it. -/
theorem path_exitImage {k : Fin S.count} {x : Fin (S.part k).size} (hx : S.IsExit k x) :
    R.cell k (S.exitImage k x) ∧ R.path k (S.exitImage k x) = [x] := by
  obtain ⟨hc, hp⟩ := R.path_across k _ hx.2
  refine ⟨((R.isRefinement k).cell_flip _).2 hc, ?_⟩
  rw [exitImage, (R.isRefinement k).path_flip _ hc, hp]
  simp [boundaryMate_boundaryMate]

/-- A lake that is not hidden is visible or of a rim inside its part. -/
theorem not_isHidden_cases {d : Fin C.size} (hd : C.kind d = .lake) (hh : ¬ R.IsHidden d) :
    (S.IsVisible d ∧ R.below d = S.outside d) ∨
      ∃ k a, R.cell k a ∧ ∃ x ∈ R.path k a, (S.part k).IsOffChain (S.out k) x ∧
        (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate x) ∧ S.emb k x = d := by
  rcases lake_cases S hd with hk | ⟨k, x, hx, rfl⟩
  · exact .inl ⟨⟨by rw [hd]; decide, .inl hk⟩, by rw [R.below_of_mem hk, S.outside_of_mem hk]⟩
  by_cases hm : (S.part k).boundaryMate x ∈ (S.part k).quadDarts (S.out k)
  · refine .inl ⟨⟨by rw [hd]; decide, .inr ⟨k, x, ⟨hx, hm⟩, rfl⟩⟩, ?_⟩
    obtain ⟨hc, hp⟩ := R.path_exitImage ⟨hx, hm⟩
    rw [S.outside_emb, R.below_emb hc (by simp [hp])]
  · obtain ⟨a, ha, hxa⟩ : (S.part k).IsRim (R.cell k) (R.path k) x :=
      by_contra fun hr => hh ⟨k, x, hx, hr, rfl⟩
    exact .inr ⟨k, a, ha, x, hxa, hx, ⟨(S.shape k).kind_mate x hx.1, hm⟩, rfl⟩

/-- What lies below a lake that is not hidden is a lake. -/
theorem kind_below {d : Fin C.size} (hd : C.kind d = .lake) (hh : ¬ R.IsHidden d) :
    (C.plated D).kind (R.below d) = .lake := by
  rcases R.not_isHidden_cases hd hh with ⟨hv, e⟩ | ⟨k, a, ha, x, hxa, hx, -, rfl⟩
  · rw [e, S.kind_outside hv, hd]
  · rw [R.below_emb ha hxa]
    exact R.kind_owner ha hx hxa

/-- The mate of a hidden dart is the hidden mate in its part. -/
theorem boundaryMate_of_isHidden {k : Fin S.count} {x : Fin (S.part k).size}
    (hx : (S.part k).IsOffChain (S.out k) x)
    (hr : ¬ (S.part k).IsRim (R.cell k) (R.path k) x) :
    (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate x) ∧
      C.boundaryMate (S.emb k x) = S.emb k ((S.part k).boundaryMate x) ∧
      R.IsHidden (C.boundaryMate (S.emb k x)) := by
  have hrm := mt ((R.isRefinement k).isRim_boundaryMate_iff).1 hr
  have hq : (S.part k).boundaryMate x ∉ (S.part k).quadDarts (S.out k) := fun hq =>
    hrm (R.face_quad hq).1
  have ho : (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate x) :=
    ⟨(S.shape k).kind_mate x hx.1, hq⟩
  have e := S.boundaryMate_emb hx.2 (by rw [hx.1]; decide) hq
  exact ⟨ho, e, k, _, ho, hrm, e.symm⟩

/-- **Mates of lakes that are not hidden lie over mates.** -/
theorem below_boundaryMate {d : Fin C.size}
    (hd : C.kind d = .lake) (hh : ¬ R.IsHidden d) :
    ¬ R.IsHidden (C.boundaryMate d) ∧
      R.below (C.boundaryMate d) = (C.plated D).boundaryMate (R.below d) := by
  have hh' : ¬ R.IsHidden (C.boundaryMate d) := by
    rintro ⟨k, x, hx, hr, e⟩
    have h := (R.boundaryMate_of_isHidden hx hr).2.2
    rw [e, boundaryMate_boundaryMate] at h
    exact hh h
  refine ⟨hh', ?_⟩
  rcases R.not_isHidden_cases hd hh with ⟨hv, e⟩ | ⟨k, a, ha, x, hxa, hx, hxm, rfl⟩
  · obtain ⟨hv', e'⟩ := S.boundaryMate_outside hv
    rw [e, e']
    rcases hv'.2 with hk | ⟨l, y, hy, ey⟩
    · rw [R.below_of_mem hk, S.outside_of_mem hk]
    · obtain ⟨hc, hp⟩ := R.path_exitImage hy
      rw [← ey, S.outside_emb, R.below_emb hc (by simp [hp])]
  · have hmem : (S.part k).boundaryMate x ∈ R.path k ((C.plated D).flip a) := by
      rw [(R.isRefinement k).path_flip a ha, List.mem_map]
      exact ⟨x, List.mem_reverse.2 hxa, rfl⟩
    have hflip := ((R.isRefinement k).cell_flip a).2 ha
    rw [S.boundaryMate_emb hx.2 (by rw [hx.1]; decide) hxm.2, R.below_emb ha hxa,
      R.below_emb hflip hmem, boundaryMate_eq_flip (by rw [R.kind_owner ha hx hxa]; decide)
        (by rw [R.kind_owner hflip hxm hmem]; decide)]

/-- A head is not hidden. -/
theorem IsHead.not_isHidden {d : Fin C.size} (h : R.IsHead d) : ¬ R.IsHidden d := by
  obtain ⟨-, hd | ⟨k, a, ha, x, hx, rfl⟩⟩ := h
  · exact R.not_isHidden_of_mem hd
  · exact R.not_isHidden_emb ⟨a, ha, List.mem_of_mem_head? hx⟩

/-- **Over each lake of the plated complex begins one dart.** -/
theorem exists_isHead {a : Fin (C.plated D).size} (ha : (C.plated D).kind a = .lake) :
    ∃ d, R.IsHead d ∧ R.below d = a := by
  by_cases ho : ∃ d ∈ D.kept, S.old d = a
  · obtain ⟨d, hd, rfl⟩ := ho
    exact ⟨d, ⟨(S.kind_old hd).symm.trans ha, .inl hd⟩, R.below_of_mem hd⟩
  obtain ⟨k, hc⟩ := R.exists_cell a fun d hd e => ho ⟨d, hd, e⟩
  have hr := R.isRefinement k
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hr.path_ne_nil a hc)
  have hne := hr.path_ne_nil a hc
  refine ⟨S.emb k ((R.path k a).head hne), ⟨?_, .inr ⟨k, a, hc, _,
    List.head?_eq_some_head hne, rfl⟩⟩, R.below_emb hc (List.head_mem hne)⟩
  have hq : (R.path k a).head hne ∉ (S.part k).quadDarts (S.out k) := fun hq => by
    obtain ⟨hc', hp⟩ := R.path_across k _ hq
    have e := hr.eq_of_mem_path a _ hc hc' _ (List.head_mem hne) (by simp [hp])
    rw [e, (R.face_quad hq).2.2] at ha
    exact RegionKind.noConfusion ha
  rw [← S.kind_emb k _ hq]
  exact hr.kind_path a hc _ (List.head_mem hne)

/-- Heads over one dart are one. -/
theorem IsHead.eq_of_below {d e : Fin C.size} (hd : R.IsHead d) (he : R.IsHead e)
    (h : R.below d = R.below e) : d = e := by
  obtain ⟨-, hd | ⟨k, a, ha, x, hx, rfl⟩⟩ := hd <;>
    obtain ⟨-, he | ⟨l, b, hb, y, hy, rfl⟩⟩ := he
  · rw [R.below_of_mem hd, R.below_of_mem he] at h
    exact S.old_inj hd he h
  · rw [R.below_of_mem hd, R.below_emb hb (List.mem_of_mem_head? hy)] at h
    exact absurd (h ▸ hb) (R.not_cell_old l d hd)
  · rw [R.below_of_mem he, R.below_emb ha (List.mem_of_mem_head? hx)] at h
    exact absurd (h ▸ ha) (R.not_cell_old k e he)
  · rw [R.below_emb ha (List.mem_of_mem_head? hx),
      R.below_emb hb (List.mem_of_mem_head? hy)] at h
    subst h
    obtain rfl := R.eq_of_cell k l a ha hb
    rw [Option.some_inj.1 (hx.symm.trans hy)]

end Refinements

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
