/-
The tails of the lakes over a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Lakes
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Vertices
import Canon.Lemmas.NormalSurfaces.Knottedness.PatternGraph

/-!
# The tails of the lakes over a band disc

Each lake dart over the disc begins at a corner of the upper copy, at one of the sheet above the
rim, or in the side `true` of the parallel. At the first two a lake leaves with the colour `false`,
and at each corner of an unglued region one of them lies. So a vertex of the side `true` is the same
before and after ungluing, and all vertices keep to the lakes over the disc.

## Main results

* `IsBallRim.exists_tail_of_isCapLake`: the three places.
* `IsBallRim.vertexSetoid_opened_of_col_eq_true`: the vertices of the side `true`.
* `IsBallRim.isCapLake_of_vertexSetoid`: the lakes over the disc fill their vertices.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

omit h in
/-- One turn round the tail. -/
private theorem rot_beside (r : Point P.count) :
    (C.cut P).rot (cutEquiv P (.beside r)) = cutEquiv P (.seg (P.arc r).place) := by
  rw [cut_rot]; rfl

/-- A step round the tail stays at the vertex. -/
theorem vertexSetoid_opened_rot (d : Fin (C.cut P).size) :
    h.opened.vertexSetoid d ((C.cut P).rot d) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- The upper copy is seen from the lake beside it round the tail of a downward side. -/
theorem exists_beside_upper {u : Point P.count} (hu : A u) (hud : s u = false) :
    ∃ r, A r ∧ s r = false ∧
      h.opened.vertexSetoid (cutEquiv P (.along u)) (cutEquiv P (.beside r)) := by
  refine ⟨P.arc (P.flipPoint u), (h.disc.arc _).2 ((h.disc.flip u).2 hu), ?_, ?_⟩
  · rw [h.coorient.arc, h.coorient.flip, hud]; rfl
  · have := h.vertexSetoid_opened_rot (cutEquiv P (.along u))
    rwa [show (C.cut P).rot (cutEquiv P (.along u)) =
      cutEquiv P (.beside (P.arc (P.flipPoint u))) by rw [cut_rot]; rfl] at this

/-- At the top of a rim corner leaves a far edge or a tail of the parallel. -/
theorem exists_beside_top {u : Point P.count} (hu : A u) (hr : P.IsRim A u) (hud : s u = false) :
    ∃ r, P.gapBefore u = (P.arc r).place ∧
      h.opened.vertexSetoid (P.riseDart s u) (cutEquiv P (.beside r)) ∧
      (P.IsFarEdge s A (.beside r) ∨
        P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) (.beside r)) := by
  obtain ⟨r, hr'⟩ := h.exists_beside (x := u) (Or.inr hr)
  have e : P.gapBefore u = (P.arc r).place := by
    have := congrArg (C.cut P).rot hr'
    rw [(C.cut P).rot_rot_rot, rot_beside, riseDart, upperGap_of_down hud] at this
    exact CutDart.seg.inj ((cutEquiv P).injective this)
  refine ⟨r, e, ?_, h.isFarEdge_or_discTail hu hr hud e⟩
  rw [← hr']
  exact Setoid.trans' _ (h.vertexSetoid_opened_rot _) (h.vertexSetoid_opened_rot _)

/-- The corner at the lake beside a point where the sheet above turns round. -/
private theorem top_of_beside {a r : Point P.count} (hsa : s a = false)
    (e : P.gapBefore a = (P.arc r).place) :
    h.opened.vertexSetoid (P.riseDart s a) (cutEquiv P (.beside r)) := by
  have := h.vertexSetoid_opened_rot (cutEquiv P (.beside r))
  rw [rot_beside, ← e, ← upperGap_of_down hsa] at this
  exact Setoid.symm' _ this

/-- The corner at the sheet above over an upward side. -/
private theorem top_of_along {p q : Point P.count} (hsp : s p = true)
    (e : P.gapBefore q = p.place) :
    h.opened.vertexSetoid (P.riseDart s (P.flipPoint p)) (cutEquiv P (.along q)) := by
  have := h.vertexSetoid_opened_rot (P.riseDart s (P.flipPoint p))
  obtain ⟨e₁, e₂⟩ := P.gapBefore_eq_iff.1 e
  rwa [rot_riseDart h.coorient, P.flipPoint_flipPoint, upperGap_of_up hsp,
    P.cutNext_seg_eq_along e₁ e₂] at this

/-- The corner of the upper copy under an upward side. -/
private theorem bottom_of_up {p : Point P.count} (hsp : s p = true) :
    h.opened.vertexSetoid (cutEquiv P (.along (P.flipPoint p))) (P.riseDart s p) := by
  have := h.vertexSetoid_opened_rot (P.riseDart s p)
  have e := h.rot_riseDart_flipPoint (u := P.flipPoint p) (by rw [h.coorient.flip, hsp]; rfl)
  rw [P.flipPoint_flipPoint] at e
  rw [e] at this
  exact Setoid.symm' _ this

/-- **The tail of a quad is at the upper copy or at the sheet above.** -/
theorem exists_tail_of_isRimQuadDart {v : P.CutDart} (hv : P.IsRimQuadDart s A v) :
    (∃ u, A u ∧ s u = false ∧
      h.opened.vertexSetoid (cutEquiv P (.along u)) (cutEquiv P v)) ∨
    ∃ u, A u ∧ P.IsRim A u ∧ s u = false ∧
      h.opened.vertexSetoid (P.riseDart s u) (cutEquiv P v) := by
  obtain ⟨p, hp, hd, q, -, hgq, e⟩ := h.exists_quad_cases hv
  have hf := h.isFrontier_arc hp
  have hup : s (P.arc p) = true := by rw [h.coorient.arc, hd]; rfl
  have hfd : s (P.flipPoint (P.arc p)) = false := by rw [h.coorient.flip, hup]; rfl
  have hfA : A (P.flipPoint (P.arc p)) := (h.disc.flip _).2 hf.1
  rcases e with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨p, hp.1, hd, Setoid.refl' _ _⟩
  · exact Or.inl ⟨_, hfA, hfd, h.bottom_of_up hup⟩
  · exact Or.inr ⟨_, hfA, (isRim_congr (circleSetoid_left _ _ _)).1 hf.isRim, hfd,
      h.top_of_along hup (hgq.trans (upperGap_of_up hup))⟩
  · exact Or.inr ⟨p, hp.1, hp.isRim, hd, Setoid.refl' _ _⟩

variable (hG : C.IsGoodStage) {col : Place h.parallel.count → Bool}
  (hcol : h.parallel.IsColouring col)
  (hfalse : ∀ u, P.cutKind u = .lake → P.IsRimSideDart s A u → col ⟨cutEquiv P u, 0⟩ = false)
include hcol hfalse

/-- **The lakes over the disc begin at the upper copy, at the sheet above or in the side
`true`.** -/
theorem exists_tail_of_isCapLake {d : Fin (C.cut P).size} (hd : IsCapLake s A col d) :
    (∃ u, A u ∧ s u = false ∧ h.opened.vertexSetoid (cutEquiv P (.along u)) d) ∨
    (∃ u, A u ∧ P.IsRim A u ∧ s u = false ∧ h.opened.vertexSetoid (P.riseDart s u) d) ∨
    ((C.cut P).kind d = .lake ∧ col ⟨d, 0⟩ = true) := by
  rcases hd with hd | ⟨r, hA, hdr, rfl⟩ | hd
  · obtain ⟨v, rfl⟩ := (cutEquiv P).surjective d
    rw [symm_apply_apply] at hd
    exact (h.exists_tail_of_isRimQuadDart hd).imp_right Or.inl
  · refine Or.inl ⟨P.flipPoint (P.arc r), (h.disc.flip _).2 ((h.disc.arc r).2 hA),
      by rw [h.coorient.flip, h.coorient.arc, hdr]; rfl, ?_⟩
    have := h.vertexSetoid_opened_rot (cutEquiv P (.along (P.flipPoint (P.arc r))))
    rwa [show (C.cut P).rot (cutEquiv P (.along (P.flipPoint (P.arc r)))) =
      cutEquiv P (.beside r) by
        rw [cut_rot]
        show cutEquiv P (.beside (P.arc (P.flipPoint (P.flipPoint (P.arc r))))) = _
        rw [P.flipPoint_flipPoint, P.arc_arc]] at this
  obtain ⟨v, rfl⟩ := (cutEquiv P).surjective d
  rcases h.isRunEdge_or_isTrueDart hcol hfalse hd with he | ht
  · rw [symm_apply_apply] at he
    rcases he with ⟨p, q, hp, hup, hq, rfl⟩ | ⟨p, hA, -, ⟨hdp, rfl⟩ | ⟨hr, rfl⟩⟩
    · have hd' : s (P.arc p) = false := by rw [h.coorient.arc, hup]; rfl
      obtain ⟨q', -, hq', -, -, e₃, -⟩ := h.cutNext_quad (h.isFrontier_arc hp) hd'
      rw [P.arc_arc] at hq'
      obtain rfl : q' = q := eq_of_gapBefore_eq (by rw [hq', upperGap_of_up hup, hq])
      refine Or.inr (Or.inl ⟨P.arc p, (h.disc.arc p).2 hp.1, (h.isFrontier_arc hp).isRim, hd', ?_⟩)
      have := h.vertexSetoid_opened_rot (cutEquiv P (.beside q'))
      rw [rot_beside] at this
      have e : CutDart.seg (P.arc q').place = .seg (P.upperGap s (P.arc p)) := e₃
      rw [e] at this
      exact Setoid.symm' _ this
    · exact Or.inl ⟨p, hA, hdp, Setoid.refl' _ _⟩
    · cases hsp : s p
      · exact Or.inr (Or.inl ⟨p, hA, hr, hsp, Setoid.refl' _ _⟩)
      · exact Or.inl ⟨_, (h.disc.flip p).2 hA, by rw [h.coorient.flip, hsp]; rfl,
          h.bottom_of_up hsp⟩
  by_cases h0 : col ⟨cutEquiv P v, 0⟩ = true
  · exact Or.inr (Or.inr ⟨hd.1, h0⟩)
  rw [Bool.not_eq_true] at h0
  have hk : P.cutKind v = .lake := (cut_kind P v).symm.trans hd.1
  have hv := h.discTail_of_col_eq_false hcol hfalse hk ht h0
  rcases v with x | q | r
  · obtain ⟨p, hA, -, hsp, rfl⟩ := hv
    refine Or.inl ⟨_, (h.disc.flip p).2 hA, by rw [h.coorient.flip, hsp]; rfl, ?_⟩
    rw [← upperGap_of_up hsp]
    exact h.bottom_of_up hsp
  · obtain ⟨p, hA, hr, -, hsp, e⟩ := hv
    exact Or.inr (Or.inl ⟨_, (h.disc.flip p).2 hA,
      (isRim_congr (circleSetoid_left _ _ p)).1 ((isCutRim_iff_isRim h.disc.flip).1 hr),
      by rw [h.coorient.flip, hsp]; rfl, h.top_of_along hsp e.symm⟩)
  · obtain ⟨a, hA, hr, -, hsa, e⟩ := hv
    exact Or.inr (Or.inl ⟨a, hA, (isCutRim_iff_isRim h.disc.flip).1 hr, hsa,
      h.top_of_beside hsa e⟩)

omit hcol in
/-- At a corner of the upper copy a lake over the disc leaves with the colour `false`. -/
theorem exists_false_upper {u : Point P.count} (hu : A u) (hud : s u = false) :
    ∃ w, IsCapLake s A col w ∧ (C.cut P).kind w = .lake ∧ col ⟨w, 0⟩ = false ∧
      h.opened.vertexSetoid (cutEquiv P (.along u)) w := by
  obtain ⟨r, hA, hdr, hv⟩ := h.exists_beside_upper hu hud
  exact ⟨_, Or.inr (Or.inl ⟨r, hA, hdr, rfl⟩), by rw [cut_kind]; rfl,
    hfalse _ rfl (Or.inr (Or.inr ⟨r, hA, hdr, Or.inr rfl⟩)), hv⟩

/-- At a corner of the sheet above a lake over the disc leaves with the colour `false`. -/
theorem exists_false_top {u : Point P.count} (hu : A u) (hr : P.IsRim A u) (hud : s u = false) :
    ∃ w, IsCapLake s A col w ∧ (C.cut P).kind w = .lake ∧ col ⟨w, 0⟩ = false ∧
      h.opened.vertexSetoid (P.riseDart s u) w := by
  obtain ⟨r, -, hv, hfar | ht⟩ := h.exists_beside_top hu hr hud
  · exact ⟨_, Or.inr (Or.inr ⟨by rw [cut_kind]; rfl, _, Perm.SameCycle.refl _ _,
      Or.inl (by rw [symm_apply_apply]; exact Or.inl hfar)⟩), by rw [cut_kind]; rfl,
      hfalse _ rfl (Or.inl (h.discBand_of_isRunEdge (Or.inl hfar))), hv⟩
  · exact ⟨_, Or.inr (Or.inr ⟨by rw [cut_kind]; rfl, _, Perm.SameCycle.refl _ _,
      Or.inr (h.isTrueDart_of_discTail hcol hfalse rfl ht)⟩), by rw [cut_kind]; rfl,
      hfalse _ rfl (Or.inr (Or.inl ht)), hv⟩

include hG

omit hfalse in
/-- The colour at the tails of lakes at one vertex is one. -/
theorem col_eq_of_vertexSetoid {d e : Fin (C.cut P).size} (hd : (C.cut P).kind d = .lake)
    (he : (C.cut P).kind e = .lake) (hde : (C.cut P).vertexSetoid d e) :
    col ⟨e, 0⟩ = col ⟨d, 0⟩ :=
  hcol.apply_eq_of_vertexSetoid (hG.separateCaps.cut hG.steady P)
    ((hG.steady.cut P).hasRegularVertices (hG.capped.cut P)) hd (by rw [he]; decide) hde

/-- **No unglued region has a corner at a vertex of the side `true`.** -/
theorem notMem_of_col_eq_true {d v : Fin (C.cut P).size} (hd : (C.cut P).kind d = .lake)
    (h0 : col ⟨d, 0⟩ = true) (hv : (C.cut P).vertexSetoid d v) : v ∉ P.rimRegions s A := by
  intro hW
  have key : ∀ x, P.IsRimQuadDart s A x →
      ¬ (C.cut P).vertexSetoid d (cutEquiv P x) := fun x hx hdx => by
    obtain ⟨w, hk, hw, hxw⟩ : ∃ w, (C.cut P).kind w = .lake ∧ col ⟨w, 0⟩ = false ∧
        (C.cut P).vertexSetoid (cutEquiv P x) w := by
      rcases h.exists_tail_of_isRimQuadDart hx with ⟨u, hu, hud, hv⟩ | ⟨u, hu, hr, hud, hv⟩
      · obtain ⟨w, -, hk, hw, hvw⟩ := h.exists_false_upper hfalse hu hud
        exact ⟨w, hk, hw, h.vertexSetoid_of_opened
          (Setoid.trans' _ (Setoid.symm' _ hv) hvw)⟩
      · obtain ⟨w, -, hk, hw, hvw⟩ := h.exists_false_top hcol hfalse hu hr hud
        exact ⟨w, hk, hw, h.vertexSetoid_of_opened
          (Setoid.trans' _ (Setoid.symm' _ hv) hvw)⟩
    rw [h.col_eq_of_vertexSetoid hG hcol hd hk (Setoid.trans' _ hdx hxw), h0] at hw
    cases hw
  obtain ⟨x, rfl⟩ := (cutEquiv P).surjective v
  rcases mem_rimRegions.1 hW with hx | hx
  · exact key x hx hv
  · refine key _ ((h.isRimQuadDart_cutNext_iff _).2 hx) (Setoid.trans' _ hv ?_)
    refine Relation.EqvGen.rel _ _ (Or.inr ⟨h.isUngluable_rimRegions.kind _ hW, ?_⟩)
    rw [cut_glue, cut_next]

/-- **At the vertices of the side `true` ungluing changes nothing.** -/
theorem vertexSetoid_opened_of_col_eq_true {d e : Fin (C.cut P).size}
    (hd : (C.cut P).kind d = .lake) (h0 : col ⟨d, 0⟩ = true)
    (hde : (C.cut P).vertexSetoid d e) : h.opened.vertexSetoid d e := by
  suffices key : ∀ a b, (C.cut P).vertexSetoid a b → (C.cut P).vertexSetoid d a →
      h.opened.vertexSetoid a b from key d e hde (Setoid.refl' _ _)
  intro a b hab
  induction hab with
  | rel a b e =>
    intro ha
    rcases e with rfl | ⟨hk, rfl⟩
    · exact h.vertexSetoid_opened_rot a
    · have hW := h.notMem_of_col_eq_true hG hcol hfalse hd h0 ha
      refine Relation.EqvGen.rel _ _ (Or.inr ⟨(kind_unglue_of_not_mem _ hW).trans hk, ?_⟩)
      show _ = (C.cut P).next (h.opened.glue a)
      rw [h.glue_opened hW]
  | refl => exact fun _ => Setoid.refl' _ _
  | symm a b hab ih =>
    exact fun hb => Setoid.symm' _ (ih (Setoid.trans' _ hb (Setoid.symm' _ hab)))
  | trans a b c hab _ ih ih' =>
    exact fun ha => Setoid.trans' _ (ih ha) (ih' (Setoid.trans' _ ha hab))

/-- **The lakes over the disc fill their vertices.** -/
theorem isCapLake_of_vertexSetoid {d e : Fin (C.cut P).size} (hd : IsCapLake s A col d)
    (he : h.opened.kind e = .lake) (hde : h.opened.vertexSetoid d e) :
    IsCapLake s A col e := by
  have hreg := h.hasRegularVertices_opened hG
  obtain ⟨n, hn⟩ := ((sameCycle_turn_iff_vertexSetoid hreg
    (by rw [h.kind_of_isCapLake hd]; decide) (by rw [he]; decide)).2 hde).exists_nat_pow_eq
  subst hn
  clear he hde
  induction n with
  | zero => exact hd
  | succ n ih =>
    have e : ∀ x : Fin h.opened.size,
        (h.opened.turn ^ (n + 1)) x = h.opened.turn ((h.opened.turn ^ n) x) := fun x => by
      rw [pow_succ', Perm.mul_apply]
    exact (e d).symm ▸ h.isCapLake_next (h.isCapLake_boundaryMate hcol hfalse hG ih)

/-- The lakes over the disc fill the corners of the upper copy. -/
theorem isCapLake_of_upper {u : Point P.count} (hu : A u) (hud : s u = false)
    {e : Fin (C.cut P).size} (he : h.opened.kind e = .lake)
    (hue : h.opened.vertexSetoid (cutEquiv P (.along u)) e) : IsCapLake s A col e := by
  obtain ⟨w, hw, -, -, hv⟩ := h.exists_false_upper hfalse hu hud
  exact h.isCapLake_of_vertexSetoid hG hcol hfalse hw he
    (Setoid.trans' _ (Setoid.symm' _ hv) hue)

/-- The lakes over the disc fill the corners of the sheet above. -/
theorem isCapLake_of_top {u : Point P.count} (hu : A u) (hr : P.IsRim A u) (hud : s u = false)
    {e : Fin (C.cut P).size} (he : h.opened.kind e = .lake)
    (hue : h.opened.vertexSetoid (P.riseDart s u) e) : IsCapLake s A col e := by
  obtain ⟨w, hw, -, -, hv⟩ := h.exists_false_top hcol hfalse hu hr hud
  exact h.isCapLake_of_vertexSetoid hG hcol hfalse hw he
    (Setoid.trans' _ (Setoid.symm' _ hv) hue)

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
