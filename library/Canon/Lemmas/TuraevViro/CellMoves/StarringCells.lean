/-
The walls and the spokes of a starred edge are removed.
-/
import Canon.Lemmas.TuraevViro.CellMoves.RemovableEdges
import Canon.Lemmas.TuraevViro.CellMoves.Starring

/-!
# The walls and the spokes of a starred edge

After an edge `uv` of a triangulated 3-manifold has been starred at a new vertex `w`, the walls,
which cut the tetrahedra at `uv` in two halves, can be removed.  Then two 2-cells meet at every
spoke, an edge between `w` and a vertex of the link of `uv`, so that the spokes can be removed.

## Main results

* `TuraevViro.IsStarring.hasRemovableFaces`: the walls can be removed.
* `TuraevViro.IsStarring.hasRemovableEdges`: after that the spokes can be removed.
-/

open Function Equiv

namespace TuraevViro.IsStarring

variable {V : Type} {P P' : V → V → V → V → Prop} {u v w p a b c d : V}
  (hs : IsStarring P P' u v w) (h : IsPositiveOrder P) (h' : IsPositiveOrder P')
  (hp : p ∉ s(u, v))
include hs h' hp

/-- The walls can be removed. -/
theorem hasRemovableFaces : (h'.darts p).HasRemovableFaces {t | IsWall u v w t.1} := by
  refine ⟨fun t ht => ?_, fun t => ?_, fun t ht hd => hp (hs.mem_of_isWall h' ht hd),
    fun t ht e => ?_, fun t ht t' ht' e => ?_, fun t _ => h'.injOn_vertex t,
    fun t _ => h'.injOn_edge t⟩
  · obtain ⟨hw, hu, hv⟩ := ht
    change w ∈ [t.1.2.1, t.1.1, t.1.2.2] ∧ u ∉ [t.1.2.1, t.1.1, t.1.2.2] ∧
      v ∉ [t.1.2.1, t.1.1, t.1.2.2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    tauto
  · change w ∈ [t.1.2.1, t.1.2.2, t.1.1] ∧ u ∉ [t.1.2.1, t.1.2.2, t.1.1] ∧
      v ∉ [t.1.2.1, t.1.2.2, t.1.1] ↔ w ∈ _ ∧ u ∉ _ ∧ v ∉ _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · obtain ⟨d, hd⟩ := t.2.2.2.2
    have hn := h'.nodup hd
    have := ((h'.iff_of_cell_eq e d).2 ⟨fun hdp => hp (hs.mem_of_isWall h' ht hdp),
      .inr (.inr (.inr hd))⟩).2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases this with rfl | rfl | rfl | hd'
    exacts [by tauto, by tauto, by tauto, h'.not_swap hd hd']
  · obtain ⟨d, hd⟩ := t.2.2.2.2
    have hd₁ := hs.mem_of_isWall h' ht hd
    refine h'.sameCycle_of_cell_eq hd (fun e => hp (e ▸ hd₁)) ?_ e
    rcases Sym2.mem_iff.1 hd₁ with rfl | rfl
    exacts [ht'.2.1, ht'.2.2]

variable {Y : Type} {B : DartComplex Y} {ι : Y → OrderedTriangle P' p}
  (hB : (h'.darts p).IsFacesDeletion B ι) (hι : ∀ t, t ∈ Set.range ι ↔ ¬ IsWall u v w t.1) {y : Y}
include hB hι

omit hs hp in
/-- Where no wall comes between them, the triangles follow each other as before. -/
theorem val_flip (hy : (ι y).1 = (a, b, c)) (hd : Follows P' p a b c d)
    (hW : ¬ IsWall u v w (b, a, d)) : (ι (B.flip y)).1 = (b, a, d) := by
  have e : ((h'.darts p).flip (ι y)).1 = (b, a, d) := by
    rw [h'.val_flip_darts (t := ι y) (d := d) (by rwa [hy]), hy]
  rw [hB.flip_apply y ((hι _).2 (e ▸ hW)), e]

omit hs hp in
/-- A wall between the triangles is gone. -/
theorem val_flip_of_isWall {x : V} (hy : (ι y).1 = (a, b, c)) (hx : Follows P' p a b c x)
    (hW : IsWall u v w (b, a, x)) (hd : Follows P' p a b x d) : (ι (B.flip y)).1 = (b, a, d) := by
  have e₁ : ((h'.darts p).flip (ι y)).1 = (b, a, x) := by
    rw [h'.val_flip_darts (t := ι y) (d := x) (by rwa [hy]), hy]
  have e₂ : ((h'.darts p).glue ((h'.darts p).flip (ι y))).1 = (a, b, x) :=
    congrArg (fun t : V × V × V => (t.2.1, t.1, t.2.2)) e₁
  rw [hB.flip_apply_of_notMem y fun hr => (hι _).1 hr (e₁ ▸ hW),
    h'.val_flip_darts (d := d) (by rwa [e₂]), e₂]

include h

omit hp in
/-- The triangles follow each other around half of the starred edge. -/
theorem val_flip_fst (hab : s(a, b) = s(u, v)) (hy : (ι y).1 = (a, w, c))
    (hd : Follows P p a b c d) : (ι (B.flip y)).1 = (w, a, d) := by
  refine val_flip h' hB hι hy (hd.imp (And.imp_left (hs.snd_iff h h' hab).2)
    (And.imp (hs.snd_iff h h' hab).2 (hs.snd_iff h h' hab).2)) fun ⟨_, hu, hv⟩ => ?_
  rcases Sym2.eq_iff.1 hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [hu (by simp), hv (by simp)]

variable (hw : w ≠ p)
include hw

/-- Away from the starred edge the triangles follow each other as before. -/
theorem val_flip_half (hab : s(a, b) ≠ s(u, v)) (hy : (ι y).1 = (a, b, half u v w a b c))
    (hd : Follows P p a b c d) : (ι (B.flip y)).1 = (b, a, half u v w b a d) := by
  have hhp {c : V} (hc : c ≠ p) : half u v w a b c ≠ p := by
    unfold half
    split_ifs
    exacts [hw, hc]
  have hne {a b c d : V} (hP : P a b c d) : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d := by
    have := hs.notMem_of_pos h hP
    simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using this
  rw [half_comm]
  rcases hd with ⟨hP, hdp⟩ | ⟨hP, hP₂⟩
  · have hn := hne hP
    by_cases hcd : s(c, d) = s(u, v)
    · have hn' := h.nodup hP
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn'
      have hc : half u v w a b c = c := if_neg (by
        rw [← hcd]
        simp only [Sym2.eq_iff]
        grind)
      have hd : half u v w a b d = d := if_neg (by
        rw [← hcd]
        simp only [Sym2.eq_iff]
        grind)
      rw [hc] at hy
      rw [hd]
      refine val_flip_of_isWall h' hB hι hy
        (.inl ⟨(hs.fourth_iff h h' (.inr (.inr hcd))).2 hP, hw⟩) ?_
        (.inl ⟨(hs.third_iff h h' (.inr (.inr hcd))).2 hP, hdp⟩)
      have := hs.notMem
      simp only [IsWall, Sym2.mem_iff, Sym2.eq_iff, List.mem_cons, List.not_mem_nil, or_false] at *
      grind
    · exact val_flip h' hB hι hy (.inl ⟨hs.half_half h h' hP hab hcd, hhp hdp⟩)
        (half_comm u v w b a d ▸ hs.not_isWall_half hn.2.1 hn.1 hn.2.2.2)
  · have hpp : half u v w a b p = p := if_neg (by
      rw [not_or]
      exact ⟨fun e => hp (e ▸ Sym2.mem_mk_right a p), fun e => hp (e ▸ Sym2.mem_mk_right b p)⟩)
    have h₁ := hs.half_half h h' hP hab fun e => hp (e ▸ Sym2.mem_mk_right c p)
    have h₂ := hs.half_half h h' hP₂ hab fun e => hp (e ▸ Sym2.mem_mk_left p d)
    rw [hpp] at h₁ h₂
    exact val_flip h' hB hι hy (.inr ⟨h₁, h₂⟩) (half_comm u v w b a d ▸
      hs.not_isWall_half (hne hP₂).2.1 (hne hP₂).1 (hne hP₂).2.2.2)

/-- Around a spoke there are two triangles. -/
theorem val_flip_spoke {x z : V} (hab : s(a, b) = s(u, v)) (hxz : w ∈ s(x, z))
    (hy : (ι y).1 = (x, z, a)) : (ι (B.flip y)).1 = (z, x, b) := by
  have key {a b c : V} {y : Y} (hab : s(a, b) = s(u, v)) (hc : c ∉ s(u, v))
      (hy : (ι y).1 = (c, w, a)) : (ι (B.flip y)).1 = (w, c, b) := by
    have hba : s(b, a) = s(u, v) := Sym2.eq_swap.trans hab
    have hm : u ∈ [w, c, b] ∨ v ∈ [w, c, b] := by
      rcases Sym2.eq_iff.1 hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
    obtain ⟨d, hd⟩ := (ι y).2.2.2.2
    rw [hy] at hd
    have hP : P b a c d := (hs.fst_iff h h' hba).1 (h'.step hd)
    have hd' : P' c w d b := h'.flip (h'.step ((hs.snd_iff h h' hba).2 hP))
    by_cases hdp : d = p
    · exact val_flip h' hB hι hy (.inr ⟨hdp ▸ hd, hdp ▸ hd'⟩) fun ⟨_, hu, hv⟩ => hm.elim hu hv
    · refine val_flip_of_isWall h' hB hι hy (.inl ⟨hd, hdp⟩) ?_
        (.inl ⟨hd', fun e => hp (hab ▸ e ▸ Sym2.mem_mk_right a b)⟩)
      have := hs.notMem
      have hn := h.nodup hP
      simp only [IsWall, Sym2.mem_iff, Sym2.eq_iff, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false] at *
      grind
  obtain ⟨a', b', c, hab', hc, hy'⟩ := hs.exists_of_isSpoke h h' (t := ι y)
    (hy ▸ ⟨hab ▸ Sym2.mem_mk_left a b, hxz⟩)
  rw [hy] at hy'
  rcases hy' with e | e <;> cases e
  · exact key hab hc hy
  · have hg {y : Y} {a b c : V} (hy : (ι y).1 = (a, b, c)) : (ι (B.glue y)).1 = (b, a, c) :=
      (congrArg Subtype.val (hB.glue_apply y)).trans
        (congrArg (fun t : V × V × V => (t.2.1, t.1, t.2.2)) hy)
    have h₁ := hg (key hab hc (hg hy))
    have h₂ := key (Sym2.eq_swap.trans hab) hc h₁
    rw [← B.flip_flip (B.glue _), hB.injective (Subtype.ext (h₂.trans hy.symm))] at h₁
    exact h₁

/-- The spokes can be removed. -/
theorem hasRemovableEdges : B.HasRemovableEdges {y | IsSpoke u v w (ι y).1} := by
  have hg {y : Y} {a b c : V} (hy : (ι y).1 = (a, b, c)) : (ι (B.glue y)).1 = (b, a, c) :=
    (congrArg Subtype.val (hB.glue_apply y)).trans
      (congrArg (fun t : V × V × V => (t.2.1, t.1, t.2.2)) hy)
  have hS {x z : V} (hxz : w ∈ s(x, z)) : w ∈ s(z, x) := (Sym2.eq_swap (a := x)) ▸ hxz
  have key {y : Y} (hy : IsSpoke u v w (ι y).1) : ∃ a b x z, s(a, b) = s(u, v) ∧ w ∈ s(x, z) ∧
      (ι y).1 = (x, z, a) ∧ (ι (B.flip y)).1 = (z, x, b) :=
    have ⟨⟨b, hb⟩, hw'⟩ := hy
    ⟨_, b, _, _, hb.symm, hw', rfl, hs.val_flip_spoke h h' hp hB hι hw hb.symm hw' rfl⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => hB.injective (Subtype.ext ?_),
    fun y hy e => ?_, fun t ht y hy e => ?_, fun y hy e => ?_⟩
  · obtain ⟨a, b, x, z, hab, hxz, -, hy⟩ := key hy
    exact (congrArg (IsSpoke u v w) hy).mpr ⟨hab ▸ Sym2.mem_mk_right a b, hS hxz⟩
  · obtain ⟨a, b, x, z, hab, hxz, hy, -⟩ := key hy
    exact (congrArg (IsSpoke u v w) (hg hy)).mpr ⟨hab ▸ Sym2.mem_mk_left a b, hS hxz⟩
  · obtain ⟨a, b, x, z, hab, hxz, hy, hy'⟩ := key hy
    exact (hg hy').trans (hs.val_flip_spoke h h' hp hB hι hw hab (hS hxz) (hg hy)).symm
  · obtain ⟨a, b, x, z, hab, -, hy, hy'⟩ := key hy
    rw [← e, hg hy] at hy'
    simp only [Prod.mk.injEq] at hy'
    exact hs.ne (Sym2.mk_isDiag_iff.1 (hab ▸ Sym2.mk_isDiag_iff.2 hy'.2.2))
  · obtain ⟨a, b, c, hab, hc, ht⟩ := hs.exists_of_isSpoke h h' ht
    obtain ⟨a', b', c', hab', hc', hy⟩ := hs.exists_of_isSpoke h h' hy
    have hw' := hs.notMem
    rw [← hab] at hc hc' hab' hw'
    refine hB.injective (Subtype.ext ?_)
    simp only [Sym2.mem_iff, Sym2.eq_iff] at *
    rcases h'.eq_or_eq_of_sameCycle (hB.sameCycle_iff.1 e) with e | e | e
    · exact e.symm
    · rcases ht with ht | ht <;> rcases hy with hy | hy <;> rw [ht, hy] at e <;>
        simp only [Prod.mk.injEq] at e <;> grind
    · rcases ht with ht | ht <;> rcases hy with hy | hy <;> rw [ht, hy] at e <;>
        simp only [Prod.mk.injEq] at e <;> grind
  · obtain ⟨a, b, x, z, -, -, hy, hy'⟩ := key hy
    have e := h'.fst_eq_of_vertex_eq (hB.vertex_eq e)
    obtain ⟨d, hd⟩ := (ι y).2.2.2.2
    rw [hy, hy'] at e
    rw [hy] at hd
    exact h'.ne hd e.symm

end TuraevViro.IsStarring
