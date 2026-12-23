/-
Starring an edge is undone by the moves of Balsam and Kirillov.
-/
import Canon.Lemmas.TuraevViro.CellMoves.StarringCells

/-!
# Starring an edge is undone by deletions

After an edge `uv` of a triangulated 3-manifold has been starred at a new vertex `w`, the walls, the
spokes and at last the vertex `w` are removed.  This is the triangulation before.

## Main results

* `TuraevViro.IsStarring.exists_isReduction`: deletions lead from the starred triangulation to the
  one before.
* `TuraevViro.IsStarring.exists_isReduction_of_boundary`: when the edge is on the boundary, there
  are deletions inside, and then two edges and the vertex are removed on the boundary.
-/

open Function Equiv

namespace TuraevViro.IsStarring

variable {V : Type} {P P' : V → V → V → V → Prop} {u v w p : V}
  (hs : IsStarring P P' u v w) (h : IsPositiveOrder P) (h' : IsPositiveOrder P')
  (hp : p ∉ s(u, v)) (hw : w ≠ p)

section

variable {Y Z : Type} {B : DartComplex Y} {ι : Y → OrderedTriangle P' p}
  (hB : (h'.darts p).IsFacesDeletion B ι)
  (hι : ∀ t, t ∈ Set.range ι ↔ ¬ IsWall u v w t.1) {C : DartComplex Z} {κ : Z → Y}
  (hC : B.IsEdgesDeletion C κ) (hκ : ∀ y, y ∈ Set.range κ ↔ ¬ IsSpoke u v w (ι y).1) {a b c : V}
include hs h hp hw hB hι hC hκ

omit hs h hp hw hι hκ in
/-- The other side of a triangle. -/
theorem val_glue {z : Z} (hz : (ι (κ z)).1 = (a, b, c)) : (ι (κ (C.glue z))).1 = (b, a, c) := by
  rw [hC.glue_apply, hB.glue_apply]
  exact congrArg (fun t : V × V × V => (t.2.1, t.1, t.2.2)) hz

omit hs h hp hw hι in
/-- Where no spoke comes between them, the sides of the triangles follow each other as before. -/
theorem val_step {z : Z} (hz : (ι (κ z)).1 = (a, b, c)) (ht : ¬ IsSpoke u v w (b, c, a)) :
    (ι (κ (C.step z))).1 = (b, c, a) := by
  have e : (ι (B.step (κ z))).1 = (b, c, a) := by
    rw [hB.step_apply]
    exact congrArg (fun t : V × V × V => (t.2.1, t.2.2, t.1)) hz
  rw [hC.step_apply z ((hκ _).2 (e ▸ ht)), e]

/-- A spoke between the sides of two triangles is gone. -/
theorem val_step_of_isSpoke {z : Z} (hz : (ι (κ z)).1 = (a, b, c)) {a' : V}
    (ha : s(a, a') = s(u, v)) (hbc : w ∈ s(b, c)) : (ι (κ (C.step z))).1 = (b, a', c) := by
  have e : (ι (B.step (κ z))).1 = (b, c, a) := by
    rw [hB.step_apply]
    exact congrArg (fun t : V × V × V => (t.2.1, t.2.2, t.1)) hz
  have hS : IsSpoke u v w (b, c, a) := ⟨ha ▸ Sym2.mem_mk_left a a', hbc⟩
  rw [hC.step_apply_of_notMem z fun hr => (hκ _).1 hr (e ▸ hS), hB.step_apply]
  exact congrArg (fun t : V × V × V => (t.2.1, t.2.2, t.1))
    (hs.val_flip_spoke h h' hp hB hι hw ha hbc e)

/-- The starred edge is undivided when the new vertex is removed. -/
theorem exists_isVertexDeletion {t₀ : OrderedTriangle P p} (h₀ : s(t₀.1.1, t₀.1.2.1) = s(u, v)) :
    ∃ ε : OrderedTriangle P p → Z, C.IsVertexDeletion (h.darts p) ε (C.flip (ε t₀)) ∧
      ∀ t, (ι (κ (ε t))).1 = halved u v w t.1 := by
  have hn (t : OrderedTriangle P p) : ∃ z, (ι (κ z)).1 = halved u v w t.1 := by
    obtain ⟨t', h₁, h₂, h₃⟩ := hs.exists_eq_halved h h' hp hw t
    obtain ⟨y, rfl⟩ := (hι t').2 h₂
    obtain ⟨z, rfl⟩ := (hκ y).2 h₃
    exact ⟨z, h₁⟩
  choose ε hε using hn
  have hinj : Injective fun z => (ι (κ z)).1 :=
    Subtype.val_injective.comp (hB.injective.comp hC.injective)
  have h₁ {t : OrderedTriangle P p} (ht : s(t.1.1, t.1.2.1) = s(u, v)) :
      (ι (κ (ε t))).1 = (t.1.1, w, t.1.2.2) := (hε t).trans (if_pos ht)
  have h₂ {t : OrderedTriangle P p} (ht : s(t.1.1, t.1.2.1) ≠ s(u, v)) :
      (ι (κ (ε t))).1 = (t.1.1, t.1.2.1, half u v w t.1.1 t.1.2.1 t.1.2.2) :=
    (hε t).trans (if_neg ht)
  have hflip (t : OrderedTriangle P p) : s(((h.darts p).flip t).1.1, ((h.darts p).flip t).1.2.1) =
      s(t.1.1, t.1.2.1) := Sym2.eq_swap
  have hglue (t : OrderedTriangle P p) : s(((h.darts p).glue t).1.1, ((h.darts p).glue t).1.2.1) =
      s(t.1.1, t.1.2.1) := Sym2.eq_swap
  -- the darts on the starred edge
  have hstep {t : OrderedTriangle P p} (ht : s(t.1.1, t.1.2.1) = s(u, v)) :
      (ι (κ (C.step (ε t)))).1 = (w, t.1.2.1, t.1.2.2) :=
    hs.val_step_of_isSpoke h h' hp hw hB hι hC hκ (h₁ ht) ht (Sym2.mem_mk_left _ _)
  have k₁ {t : OrderedTriangle P p} (ht : s(t.1.1, t.1.2.1) = s(u, v)) :
      C.step (ε ((h.darts p).flip t)) = C.flip (ε t) := by
    refine hinj ((hstep ((hflip t).trans ht)).trans ?_)
    change _ = (ι (κ (C.flip (ε t)))).1
    rw [hC.flip_apply]
    exact (hs.val_flip_fst h h' hB hι ht (h₁ ht) (h.follows_flipTriangle t)).symm
  have k₂ {t : OrderedTriangle P p} (ht : s(t.1.1, t.1.2.1) = s(u, v)) :
      C.step (ε ((h.darts p).glue t)) = C.glue (ε t) :=
    hinj ((hstep ((hglue t).trans ht)).trans (val_glue h' hB hC (h₁ ht)).symm)
  have k₃ {t : OrderedTriangle P p} (ht : s(t.1.1, t.1.2.1) ≠ s(u, v)) :
      ε ((h.darts p).flip t) = C.flip (ε t) := by
    refine hinj ((h₂ ((hflip t).trans_ne ht)).trans ?_)
    change _ = (ι (κ (C.flip (ε t)))).1
    rw [hC.flip_apply, hs.val_flip_half h h' hp hB hι hw ht (h₂ ht) (h.follows_flipTriangle t)]
    rfl
  have k₄ {t : OrderedTriangle P p} (ht : s(t.1.1, t.1.2.1) ≠ s(u, v)) :
      ε ((h.darts p).glue t) = C.glue (ε t) := by
    refine hinj ((h₂ ((hglue t).trans_ne ht)).trans ?_)
    rw [half_comm]
    exact (val_glue h' hB hC (h₂ ht)).symm
  have k₅ {t : OrderedTriangle P p} (ht : s(t.1.1, t.1.2.1) = s(u, v)) :
      C.step (ε t) = C.flip (ε ((h.darts p).flip t)) := by
    rw [← k₁ ((hflip t).trans ht), (h.darts p).flip_flip]
  have hr (z : Z) : z ∈ Set.range ε ↔ (ι (κ z)).1.1 ≠ w := by
    constructor
    · rintro ⟨t, rfl⟩ e
      obtain ⟨d, hd⟩ := t.2.2.2.2
      refine hs.notMem_of_pos h hd (List.mem_cons.2 (.inl (e.symm.trans ?_)))
      rw [hε, halved]
      split_ifs <;> rfl
    · intro hz
      obtain ⟨t, ht⟩ := hs.exists_halved_eq h h' hp hw ((hι _).1 ⟨κ z, rfl⟩) ((hκ _).1 ⟨z, rfl⟩) hz
      exact ⟨t, hinj ((hε t).trans ht)⟩
  have hr' {z : Z} (hz : z ∉ Set.range ε) : ∃ t : OrderedTriangle P p,
      s(t.1.1, t.1.2.1) = s(u, v) ∧ C.step (ε t) = z := by
    rw [hr, not_not] at hz
    have h₃ := (hι _).1 ⟨κ z, rfl⟩
    have h₄ := (hκ _).1 ⟨z, rfl⟩
    obtain ⟨-, hb, hc, d, hd⟩ := (ι (κ z)).2
    have hw' := hs.notMem
    obtain ⟨a, ha⟩ : (ι (κ z)).1.2.1 ∈ s(u, v) := by
      simp only [IsWall, IsSpoke, List.mem_cons, List.not_mem_nil, or_false, Sym2.mem_iff] at *
      grind
    rw [hz] at hd
    have ha' := Sym2.eq_swap.trans ha.symm
    have hap : a ≠ p := ne_of_mem_of_not_mem (ha ▸ Sym2.mem_mk_right _ a) hp
    exact ⟨⟨(a, (ι (κ z)).1.2.1, (ι (κ z)).1.2.2), hap, hb, hc, d, (hs.fst_iff h h' ha').1 hd⟩, ha',
      hinj ((hstep ha').trans (Prod.ext hz.symm rfl))⟩
  have hv {t : OrderedTriangle P p} (ht : s(t.1.1, t.1.2.1) = s(u, v)) :
      C.vertex (C.flip (ε t)) = C.vertex (C.flip (ε t₀)) := by
    refine (DartComplex.apply_eq_of_edge_eq (φ := fun t : OrderedTriangle P p =>
      s(t.1.1, t.1.2.1) = s(u, v) → C.vertex (C.flip (ε t)) = C.vertex (C.flip (ε t₀)))
      (fun t => propext ?_) (fun t => propext ?_) (h.edge_eq_iff.2 (ht.trans h₀.symm))).mpr
      (fun _ => rfl) ht
    · rw [hflip]
      refine forall_congr' fun ht => ?_
      rw [← k₅ ht, C.vertex_step]
    · rw [hglue]
      refine forall_congr' fun ht => ?_
      rw [← C.vertex_step, k₂ ht, C.vertex_glue, C.vertex_step]
  have hw' {t : OrderedTriangle P p} (ht : s(t.1.1, t.1.2.1) = s(u, v)) :
      (ι (κ (C.flip (ε t)))).1.1 = w := by
    rw [← k₁ ht, hstep ((hflip t).trans ht)]
  refine ⟨ε, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hε⟩
  · exact fun t t' e => hs.halved_injective h
      ((hε t).symm.trans ((congrArg (fun z => (ι (κ z)).1) e).trans (hε t')))
  · intro z
    constructor
    · exact fun hz e => (hr z).1 hz
        ((h'.fst_eq_of_vertex_eq (hB.vertex_eq (hC.vertex_eq e))).trans (hw' h₀))
    · intro hz
      by_contra hz'
      obtain ⟨t, ht, rfl⟩ := hr' hz'
      refine hz ?_
      rw [← hv ht, C.vertex_step]
  · intro t
    refine (hC.mem_outer_iff _).symm.trans ((hB.mem_outer_iff _).symm.trans ?_)
    refine Iff.trans ?_ (hs.halved_iff h h' hp hw t)
    rw [← hε]
    rfl
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := hr' hz
    have e : C.rot (C.step (ε t)) = C.flip (ε t) := congrArg C.flip (C.step.symm_apply_apply _)
    rw [e, ← k₁ ht]
    exact (congrArg C.flip (C.step.symm_apply_apply _)).trans (k₅ ht).symm
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := hr' hz
    rw [k₅ ht, C.flip_flip]
    exact ⟨_, rfl⟩
  · intro t
    refine hinj ((hε _).trans ?_)
    obtain ⟨d, hd⟩ := t.2.2.2.2
    have hn := h.nodup hd
    have hn' := hs.notMem_of_pos h hd
    have hw' := hs.notMem
    obtain ⟨⟨a, b, c⟩, ht⟩ := t
    change halved u v w (a, c, b) = (ι (κ (C.step (C.glue _)))).1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn hn'
    by_cases e₁ : s(a, b) = s(u, v)
    · have e₂ : s(a, c) ≠ s(u, v) := by
        rw [← e₁]
        simp only [ne_eq, Sym2.eq_iff]
        grind
      rw [val_step h' hB hC hκ (val_glue h' hB hC (h₁ e₁)) fun hS => hw' hS.1]
      exact (if_neg e₂).trans (congrArg (fun b => (a, c, b)) (if_pos (.inl e₁)))
    · have hg := val_glue h' hB hC (h₂ (t := ⟨(a, b, c), ht⟩) e₁)
      by_cases e₂ : s(a, c) = s(u, v)
      · have hb : b ∉ s(u, v) := by
          rw [← e₂, Sym2.mem_iff]
          grind
        rw [show half u v w a b c = w from if_pos (.inl e₂)] at hg
        rw [val_step h' hB hC hκ hg fun hS => hb hS.1]
        exact if_pos e₂
      · by_cases e₃ : s(b, c) = s(u, v)
        · rw [show half u v w a b c = w from if_pos (.inr e₃)] at hg
          rw [hs.val_step_of_isSpoke h h' hp hw hB hι hC hκ hg e₃ (Sym2.mem_mk_right _ _)]
          exact (if_neg e₂).trans (congrArg (fun b => (a, c, b))
            (if_pos (.inr (Sym2.eq_swap.trans e₃))))
        · rw [show half u v w a b c = c from if_neg (not_or.2 ⟨e₂, e₃⟩)] at hg
          rw [val_step h' hB hC hκ hg fun hS => ?_]
          · exact (if_neg e₂).trans (congrArg (fun b => (a, c, b))
              (if_neg (not_or.2 ⟨e₁, Sym2.eq_swap.trans_ne e₃⟩)))
          · have := Sym2.mem_iff.1 hS.2
            grind
  · intro t
    change _ = C.flip (C.glue (ε t))
    by_cases ht : s(t.1.1, t.1.2.1) = s(u, v)
    · rw [← k₂ ht, k₅ ((hglue t).trans ht), C.flip_flip]
      rfl
    · rw [← k₄ ht, ← k₃ ((hglue t).trans_ne ht)]
      rfl
  · intro t ht
    by_cases ht' : s(t.1.1, t.1.2.1) = s(u, v)
    · exact absurd (hw' ht') ((hr _).1 ht)
    · exact k₃ ht'
  · intro t ht
    by_cases ht' : s(t.1.1, t.1.2.1) = s(u, v)
    · rw [k₅ ht', C.flip_flip]
    · exact absurd ⟨_, k₃ ht'⟩ ht

end

include hs h h' hp hw

/-- **Starring an edge is undone by deletions.** -/
theorem exists_isReduction [Finite (OrderedTriangle P' p)] {c d : V} (hP : P u v c d) :
    ∃ ε : OrderedTriangle P p → OrderedTriangle P' p,
      DartComplex.IsReduction (h'.darts p) (h.darts p) ε ∧ ∀ t, (ε t).1 = halved u v w t.1 := by
  obtain ⟨Y, B, ι, h₁, hB, hι⟩ := (hs.hasRemovableFaces h' hp).exists_isFacesDeletion
  have hι' (t : OrderedTriangle P' p) : t ∈ Set.range ι ↔ ¬ IsWall u v w t.1 := hι ▸ Iff.rfl
  have hS := hs.hasRemovableEdges h h' hp hB hι' hw
  have : Finite Y := Finite.of_injective ι hB.injective
  obtain ⟨Z, C, κ, h₂, hC, hκ, -⟩ := hS.exists_isEdgesDeletion subset_rfl hS.flip_mem hS.glue_mem
  obtain ⟨t₀, h₀⟩ : ∃ t : OrderedTriangle P p, s(t.1.1, t.1.2.1) = s(u, v) := by
    have hu := ne_of_mem_of_not_mem (Sym2.mem_mk_left u v) hp
    have hv := ne_of_mem_of_not_mem (Sym2.mem_mk_right u v) hp
    by_cases hc : c = p
    · obtain ⟨d', -, hd'⟩ := h.exists_glue hP
      exact ⟨⟨(u, v, d'), hu, hv, hc ▸ h.ne₃₄ (h.flip hd'), c, h.flip hd'⟩, rfl⟩
    · exact ⟨⟨(u, v, c), hu, hv, hc, d, hP⟩, rfl⟩
  obtain ⟨ε, h₃, hε⟩ := hs.exists_isVertexDeletion h h' hp hw hB hι' hC (fun y => hκ ▸ Iff.rfl) h₀
  exact ⟨_, (h₁.trans h₂).trans (.head (.vertex h₃) (.refl _)), hε⟩

section

variable {Y : Type} {B : DartComplex Y} {ι : Y → OrderedTriangle P' p}
  (hB : (h'.darts p).IsFacesDeletion B ι) (hι : ∀ t, t ∈ Set.range ι ↔ ¬ IsWall u v w t.1)
include hB hι

/-- An edge at the new vertex has four darts. -/
theorem eq_or_eq_of_isSpoke {a b c : V} {d y : Y} (hd : (ι d).1 = (c, w, a))
    (hab : s(a, b) = s(u, v)) (hy : IsSpoke u v w (ι y).1)
    (hc : s((ι y).1.1, (ι y).1.2.1) = s(c, w)) :
    y = d ∨ y = B.flip d ∨ y = B.glue d ∨ y = B.flip (B.glue d) := by
  have hf := hs.val_flip_spoke h h' hp hB hι hw hab (Sym2.mem_mk_right _ _) hd
  have hg : (ι (B.glue d)).1 = (w, c, a) := (congrArg Subtype.val (hB.glue_apply d)).trans
    (congrArg (fun t : V × V × V => (t.2.1, t.1, t.2.2)) hd)
  have hfg := hs.val_flip_spoke h h' hp hB hι hw hab (Sym2.mem_mk_left _ _) hg
  have ha := hy.1
  rw [← hab, Sym2.mem_iff] at ha
  have hy' {x z r : V} (h₁ : (ι y).1.1 = x) (h₂ : (ι y).1.2.1 = z) (h₃ : (ι y).1.2.2 = r) {d : Y}
      (hd : (ι d).1 = (x, z, r)) : y = d :=
    hB.injective (Subtype.ext ((Prod.ext h₁ (Prod.ext h₂ h₃)).trans hd.symm))
  rcases Sym2.eq_iff.1 hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases ha with ha | ha
  exacts [.inl (hy' h₁ h₂ ha hd), .inr (.inr (.inr (hy' h₁ h₂ ha hfg))),
    .inr (.inr (.inl (hy' h₁ h₂ ha hg))), .inr (.inl (hy' h₁ h₂ ha hf))]

end

/-- Starring an edge `uv` on the boundary is undone by moves inside, followed by the removal of the
two edges `wx` and `wy` and of the vertex `w` on the boundary. -/
theorem exists_isReduction_of_boundary [Finite (OrderedTriangle P' p)] {x y : V}
    (hx : P u v x p) (hy : P v u y p) :
    ∃ (X₁ X₂ X₃ : Type) (A₁ : DartComplex X₁) (A₂ : DartComplex X₂) (A₃ : DartComplex X₃)
      (ι₁ : X₁ → OrderedTriangle P' p) (ι₂ : X₂ → X₁) (ι₃ : X₃ → X₂) (ε : OrderedTriangle P p → X₃)
      (d₁ : X₁) (d₂ : X₂) (d₃ : X₃),
      DartComplex.IsReduction (h'.darts p) A₁ ι₁ ∧ (h'.darts p).outer ⊆ Set.range ι₁ ∧
      A₁.IsEdgeDeletion A₂ ι₂ d₁ ∧ (ι₁ d₁).1 = (x, w, v) ∧
      A₂.IsEdgeDeletion A₃ ι₃ d₂ ∧ (ι₁ (ι₂ d₂)).1 = (y, w, u) ∧
      A₃.IsVertexDeletion (h.darts p) ε d₃ ∧ (ι₁ (ι₂ (ι₃ d₃))).1 = (w, u, y) ∧
      ∀ t, (ι₁ (ι₂ (ι₃ (ε t)))).1 = halved u v w t.1 := by
  let t₀ : OrderedTriangle P p := ⟨(u, v, x), ne_of_mem_of_not_mem (Sym2.mem_mk_left u v) hp,
    ne_of_mem_of_not_mem (Sym2.mem_mk_right u v) hp, h.ne₃₄ hx, p, hx⟩
  obtain ⟨Y, B, ι, r₁, hB, hι⟩ := (hs.hasRemovableFaces h' hp).exists_isFacesDeletion
  have hι' (t : OrderedTriangle P' p) : t ∈ Set.range ι ↔ ¬ IsWall u v w t.1 := hι ▸ Iff.rfl
  have hS := hs.hasRemovableEdges h h' hp hB hι' hw
  have : Finite Y := Finite.of_injective ι hB.injective
  let T : Set Y := {z | IsSpoke u v w (ι z).1 ∧ s((ι z).1.1, (ι z).1.2.1) ≠ s(x, w) ∧
    s((ι z).1.1, (ι z).1.2.1) ≠ s(y, w)}
  have hT {z z' : Y} (hz : z ∈ T) (hz' : IsSpoke u v w (ι z').1) (e : B.edge z' = B.edge z) :
      z' ∈ T := by
    have := h'.mk_eq_of_edge_eq (hB.edge_eq e)
    exact ⟨hz', this.trans_ne hz.2.1, this.trans_ne hz.2.2⟩
  obtain ⟨X₁, A₁, κ₁, r₂, h₁, hκ₁, hS₁⟩ := hS.exists_isEdgesDeletion (T := T) (fun z hz => hz.1)
    (fun z hz => hT hz (hS.flip_mem z hz.1) (B.edge_flip z))
    fun z hz => hT hz (hS.glue_mem z hz.1) (B.edge_glue z)
  have : Finite X₁ := Finite.of_injective κ₁ h₁.injective
  have hwx : s(y, w) ≠ s(x, w) := fun e => h.not_swap hx (Sym2.congr_left.1 e ▸ hy)
  have hκ {t : OrderedTriangle P' p} (ht : ¬ IsWall u v w t.1)
      (ht' : IsSpoke u v w t.1 → s(t.1.1, t.1.2.1) = s(x, w) ∨ s(t.1.1, t.1.2.1) = s(y, w)) :
      ∃ z, ι (κ₁ z) = t := by
    obtain ⟨z, rfl⟩ := (hι' t).2 ht
    obtain ⟨z, rfl⟩ : z ∈ Set.range κ₁ :=
      hκ₁ ▸ fun hz => (ht' hz.1).elim hz.2.1 hz.2.2
    exact ⟨z, rfl⟩
  obtain ⟨d₁, hd₁⟩ := hκ (t := ⟨(x, w, v), h.ne₃₄ hx, hw,
    ne_of_mem_of_not_mem (Sym2.mem_mk_right u v) hp, p, h'.step (h'.step (hs.right.2 hx))⟩)
    (fun hW => hW.2.2 (by simp)) fun _ => .inl rfl
  replace hd₁ := congrArg Subtype.val hd₁
  have hd₁S : IsSpoke u v w (ι (κ₁ d₁)).1 :=
    hd₁ ▸ ⟨Sym2.mem_mk_right u v, Sym2.mem_mk_right x w⟩
  obtain ⟨X₂, _, A₂, ι₂, h₂, hS₂⟩ := hS₁.exists_isEdgeDeletion (d := d₁) hd₁S
  obtain ⟨z, hz⟩ := hκ (t := ⟨(y, w, u), h.ne₃₄ hy, hw,
    ne_of_mem_of_not_mem (Sym2.mem_mk_left u v) hp, p,
    h'.step (h'.step ((hs.fst_iff h h' Sym2.eq_swap).2 hy))⟩)
    (fun hW => hW.2.1 (by simp)) fun _ => .inr rfl
  obtain ⟨d₂, rfl⟩ : z ∈ Set.range ι₂ := by
    by_contra hz'
    have e : A₁.edge z = A₁.edge d₁ := by
      rcases (h₂.notMem_range_iff z).1 hz' with rfl | rfl | rfl | rfl <;>
        simp only [A₁.edge_flip, A₁.edge_glue]
    have := h'.mk_eq_of_edge_eq (hB.edge_eq (h₁.edge_eq e))
    rw [hz, hd₁] at this
    exact hwx this
  have hd₂ := congrArg Subtype.val hz
  have hd₂S : IsSpoke u v w (ι (κ₁ (ι₂ d₂))).1 :=
    hd₂ ▸ ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right y w⟩
  obtain ⟨X₃, _, A₃, ι₃, h₃, -⟩ := hS₂.exists_isEdgeDeletion (d := d₂) hd₂S
  obtain ⟨k₁, hk₁⟩ := hS.comp h₁ (hκ₁ ▸ Set.compl_subset_compl.2 fun z hz => hz.1) h₂ hd₁S
  obtain ⟨k₂, hk₂⟩ := hS.comp k₁ hk₁ h₃ hd₂S
  have hk₃ (z : Y) : z ∈ Set.range ((κ₁ ∘ ι₂) ∘ ι₃) ↔ ¬ IsSpoke u v w (ι z).1 := by
    refine ⟨?_, fun hz => hk₂ hz⟩
    rintro ⟨z, rfl⟩ hz
    by_cases e₁ : s((ι (κ₁ (ι₂ (ι₃ z)))).1.1, (ι (κ₁ (ι₂ (ι₃ z)))).1.2.1) = s(x, w)
    · have := hs.eq_or_eq_of_isSpoke h h' hp hw hB hι' hd₁ Sym2.eq_swap hz e₁
      rw [← h₁.flip_apply, ← h₁.glue_apply, ← h₁.flip_apply] at this
      exact (h₂.notMem_range_iff _).2 (this.imp (@h₁.injective _ _) (Or.imp (@h₁.injective _ _)
        (Or.imp (@h₁.injective _ _) (@h₁.injective _ _)))) ⟨_, rfl⟩
    · by_cases e₂ : s((ι (κ₁ (ι₂ (ι₃ z)))).1.1, (ι (κ₁ (ι₂ (ι₃ z)))).1.2.1) = s(y, w)
      · have := hs.eq_or_eq_of_isSpoke h h' hp hw hB hι' hd₂ rfl hz e₂
        rw [← h₁.flip_apply, ← h₁.glue_apply, ← h₁.flip_apply, ← h₂.flip_apply, ← h₂.glue_apply,
          ← h₂.flip_apply] at this
        have hi := h₁.injective.comp h₂.injective
        exact (h₃.notMem_range_iff _).2 (this.imp (@hi _ _) (Or.imp (@hi _ _)
          (Or.imp (@hi _ _) (@hi _ _)))) ⟨_, rfl⟩
      · have : κ₁ (ι₂ (ι₃ z)) ∈ Tᶜ := hκ₁ ▸ ⟨_, rfl⟩
        exact this ⟨hz, e₁, e₂⟩
  obtain ⟨ε, hv, hε⟩ := hs.exists_isVertexDeletion h h' hp hw hB hι' k₂ hk₃ (t₀ := t₀) rfl
  refine ⟨X₁, X₂, X₃, A₁, A₂, A₃, ι ∘ κ₁, ι₂, ι₃, ε, d₁, d₂, _, r₁.trans r₂, fun t ht => ?_, h₂,
    hd₁, h₃, hd₂, hv, ?_, hε⟩
  · refine hκ (fun hW => hp (hs.mem_of_isWall h' hW ht)) fun hS => ?_
    have ht : P' t.1.1 t.1.2.1 t.1.2.2 p := ht
    obtain ⟨a, b, c, hab, -, e⟩ := hs.exists_of_isSpoke h h' hS
    have key (hP : P a b c p) : c = x ∨ c = y := by
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl (h.eq (h.flip hP) (h.flip hx)), .inr (h.eq (h.flip hP) (h.flip hy))]
    have key' (hP : P b a c p) : c = x ∨ c = y := by
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inr (h.eq (h.flip hP) (h.flip hy)), .inl (h.eq (h.flip hP) (h.flip hx))]
    rcases e with e | e <;> rw [e] at ht ⊢
    · have := key' ((hs.fst_iff h h' (Sym2.eq_swap.trans hab)).1 (h'.step ht))
      exact this.imp (congrArg (s(·, w))) (congrArg (s(·, w)))
    · have := key ((hs.snd_iff h h' hab).1 (h'.step (h'.step ht)))
      rw [Sym2.eq_swap]
      exact this.imp (congrArg (s(·, w))) (congrArg (s(·, w)))
  · change (ι (((κ₁ ∘ ι₂) ∘ ι₃) (A₃.flip (ε t₀)))).1 = (w, u, y)
    rw [k₂.flip_apply]
    exact hs.val_flip_fst h h' hB hι' rfl ((hε t₀).trans (if_pos rfl)) (.inr ⟨hx, h.flip hy⟩)

end TuraevViro.IsStarring
