/-
The faces over a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.LakeArcs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PartCap
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Lakes
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Vertices

/-!
# The faces over a band disc

With the quads over the frontier of a band disc unglued, the upper copy of the disc is one face,
and marks lead from it to the quads and to its sides in the lakes only. The quads are one face. If
the far edges are one face, the lake sides lead to the rim and every lake beyond the parallel
comes to an edge of a run, then these and the sides at the two rim points in lakes are all faces,
so the cells over the disc are a cap.

## Main results

* `IsBallRim.faceSetoid_beside`: the upper copy is one face.
* `IsBallRim.exists_lakeEnd_of_mark`: where the chain stops is a lake.
* `IsBallRim.isCap_over`: the cells over the disc are a cap.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

/-- Along a rim of the upper copy. -/
private theorem next_beside (r : Point P.count) :
    h.opened.next (cutEquiv P (.beside r)) = cutEquiv P (.beside (P.arc (P.flipPoint r))) :=
  cut_next P _

variable (hG : C.IsGoodStage)
include hG

/-- The upper copy is marked at the ends of its curves only. -/
private theorem mark_beside {r : Point P.count} (hA : A r) (hd : s r = false) :
    h.opened.mark (cutEquiv P (.beside r)) = true ↔ (C.kind r.1 = .lake ∨ P.IsFrontier A r) := by
  rw [← h.mark_along hG hA hd]
  have e : h.opened.flip (cutEquiv P (.along r)) = cutEquiv P (.beside r) := cut_flip P _
  exact iff_of_eq (congrArg (· = true) ((congrArg h.opened.mark e.symm).trans
    (h.opened.mark_flip _)))

/-- **The upper copy is one face.** -/
theorem faceSetoid_beside {p r : Point P.count} (hp : A p) (hdp : s p = false) (hr : A r)
    (hdr : s r = false) :
    h.opened.faceSetoid (cutEquiv P (.beside p)) (cutEquiv P (.beside r)) := by
  let ρ : Point P.count → Point P.count := fun x => if s x then P.arc x else x
  let G : Point P.count → Quotient h.opened.faceSetoid := fun x =>
    Quotient.mk _ (cutEquiv P (.beside (ρ x)))
  have hk : ∀ x, h.opened.kind (cutEquiv P (.beside x)) = .lake := fun x =>
    h.kind_opened_of_cutKind rfl
  have harc : ∀ x, G (P.arc x) = G x := fun x => by
    cases hx : s x <;> simp [G, ρ, h.coorient.arc, hx, P.arc_arc]
  have hflip : ∀ x, s x = false → G (P.flipPoint x) = G x := fun x hx => by
    refine (Quotient.sound ?_).symm
    rw [show ρ x = x by simp [ρ, hx],
      show ρ (P.flipPoint x) = P.arc (P.flipPoint x) by simp [ρ, h.coorient.flip, hx]]
    exact Relation.EqvGen.rel _ _ ⟨hk _, hk _, Or.inl (h.next_beside x).symm⟩
  have hglue : ∀ x, A x → A (P.gluePoint x) → s x = false → G (P.gluePoint x) = G x := by
    intro x hA hg hx
    by_cases hkx : C.kind x.1 = .glued
    swap
    · rw [P.gluePoint_eq_self hkx]
    refine (Quotient.sound ?_).symm
    rw [show ρ x = x by simp [ρ, hx],
      show ρ (P.gluePoint x) = P.gluePoint (P.arc x) by
        simp [ρ, h.coorient.glue x hkx, hx, P.arc_gluePoint]]
    have hn : ¬ (C.kind x.1 = .lake ∨ P.IsFrontier A x) := by
      rintro (e | e)
      · rw [hkx] at e
        cases e
      · exact e.2 hg
    rcases h.boundaryMate_opened_beside hA hx with ⟨-, -, e⟩ | ⟨e, -⟩
    · exact Relation.EqvGen.rel _ _ ⟨hk _, hk _, Or.inr
        ⟨Bool.eq_false_iff.2 (mt (h.mark_beside hG hA hx).1 hn), e.symm⟩⟩
    · exact absurd e hn
  have key : ∀ u v, Relation.EqvGen (P.IsPieceStep A) u v → G u = G v := by
    intro u v huv
    induction huv with
    | rel u v e =>
      obtain ⟨hu, hv, rfl | rfl | rfl⟩ := e
      · exact (harc u).symm
      · cases hs : s u
        · exact (hflip u hs).symm
        · have := hflip (P.flipPoint u) (by rw [h.coorient.flip, hs]; rfl)
          rwa [P.flipPoint_flipPoint] at this
      · by_cases hk' : C.kind u.1 = .glued
        swap
        · rw [P.gluePoint_eq_self hk']
        cases hs : s u
        · exact (hglue u hu hv hs).symm
        · have := hglue (P.gluePoint u) hv (by rwa [P.gluePoint_gluePoint])
            (by rw [h.coorient.glue u hk', hs]; rfl)
          rwa [P.gluePoint_gluePoint] at this
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have := Quotient.exact (key p r (h.disc.connected p r hp hr))
  simpa [ρ, hdp, hdr] using this

/-- The face of the upper copy has nothing else. -/
private theorem exists_beside_of_faceSetoid {p : Point P.count} (hp : A p) (hdp : s p = false)
    {d : Fin (C.cut P).size} (hd : h.opened.faceSetoid (cutEquiv P (.beside p)) d) :
    ∃ r, A r ∧ s r = false ∧ d = cutEquiv P (.beside r) := by
  let T : Fin h.opened.size → Prop := fun d =>
    ∃ r, A r ∧ s r = false ∧ d = cutEquiv P (.beside r)
  have hnext : ∀ d, T (h.opened.next d) ↔ T d := fun d => by
    constructor
    · rintro ⟨r, hA, hs, e⟩
      refine ⟨P.flipPoint (P.arc r), (h.disc.flip _).2 ((h.disc.arc r).2 hA),
        by rw [h.coorient.flip, h.coorient.arc, hs]; rfl, h.opened.next.injective ?_⟩
      rw [e, h.next_beside, P.flipPoint_flipPoint, P.arc_arc]
    · rintro ⟨r, hA, hs, rfl⟩
      exact ⟨_, (h.disc.arc _).2 ((h.disc.flip r).2 hA),
        by rw [h.coorient.arc, h.coorient.flip, hs]; rfl, h.next_beside r⟩
  have hmate : ∀ d, h.opened.mark d = false → T d → T (h.opened.boundaryMate d) := by
    rintro _ hm ⟨r, hA, hs, rfl⟩
    rcases h.boundaryMate_opened_beside hA hs with ⟨hg, hk, e⟩ | ⟨hend, -⟩
    · refine ⟨_, ?_, ?_, e⟩
      · rw [← P.arc_gluePoint, h.disc.arc]
        exact hg
      · rw [h.coorient.glue _ ((P.kind_arc r).trans hk), h.coorient.arc, hs]
        rfl
    · rw [(h.mark_beside hG hA hs).2 hend] at hm
      cases hm
  suffices key : ∀ x y, h.opened.faceSetoid x y → (T x ↔ T y) from
    (key _ _ hd).1 ⟨p, hp, hdp, rfl⟩
  intro x y hxy
  induction hxy with
  | rel x y e =>
    obtain ⟨-, -, rfl | ⟨hm, rfl⟩⟩ := e
    · exact (hnext x).symm
    · refine ⟨hmate x hm, fun e => ?_⟩
      have := hmate _ ((h.opened.mark_boundaryMate x).trans hm) e
      rwa [boundaryMate_boundaryMate] at this
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A marked side of a quad is the rim segment of a lake.** -/
theorem exists_lakeEnd_of_mark {p : Point P.count} (hp : P.IsFrontier A p)
    (hm : h.opened.mark (cutEquiv P (.seg (P.upperGap s p))) = true) :
    ∃ y, A y ∧ C.kind y.1 = .lake ∧ P.IsRim A y ∧
      h.opened.boundaryMate (cutEquiv P (.seg (P.upperGap s p))) =
        cutEquiv P (.seg (P.upperGap s y)) := by
  rcases (h.mark_seg_upperGap hG hp.1).1 hm with e | ⟨-, hk⟩ | ⟨-, hk⟩
  · have := (hG.marksOnSeams _ e).1
    rw [hp.kind_eq] at this
    cases this
  · have hA := (h.disc.flip p).2 hp.1
    have hk' : C.kind (P.flipPoint p).1 = .lake := by rwa [fst_flipPoint]
    exact ⟨P.flipPoint p, hA, hk', (isRim_congr (circleSetoid_left _ _ p)).1 hp.isRim,
      h.boundaryMate_seg_upperGap ⟨hp.1, Or.inr hp⟩ ⟨hA, Or.inl hk'⟩ (circleSetoid_left _ _ p)
        (P.flipPoint_ne p)⟩
  · rw [hp.kind_eq] at hk
    cases hk

omit hG in
/-- The sides of a quad, and what lies across its name and across its far end. -/
private theorem exists_quad_across {v : Point P.count} (hv : P.IsFrontier A v) (hd : s v = false) :
    ∃ q, h.opened.next (cutEquiv P (.along v)) = cutEquiv P (.seg (P.upperGap s (P.arc v))) ∧
      h.opened.next (h.opened.next (h.opened.next (cutEquiv P (.along v)))) =
        cutEquiv P (.seg (P.upperGap s v)) ∧
      h.opened.boundaryMate (cutEquiv P (.along v)) = cutEquiv P (.beside v) ∧
      P.IsFarEdge s A (.beside q) ∧
      h.opened.boundaryMate (h.opened.next (h.opened.next (cutEquiv P (.along v)))) =
        cutEquiv P (.beside q) := by
  obtain ⟨q, -, hq, e₁, e₂, e₃, -⟩ := h.cutNext_quad hv hd
  have hn : ∀ u, h.opened.next (cutEquiv P u) = cutEquiv P (P.cutNext u) := fun u => cut_next P u
  have hup : s (P.arc v) = true := by rw [h.coorient.arc, hd]; rfl
  have hfar' : P.gapBefore q = (P.arc v).place := hq.trans (upperGap_of_up hup)
  refine ⟨q, by rw [hn, e₁], by rw [hn, e₁, hn, e₂, hn, e₃], ?_,
    ⟨P.arc v, q, h.isFrontier_arc hv, hup, hfar', rfl⟩, ?_⟩
  · rcases h.boundaryMate_opened_beside hv.1 hd with ⟨hg, -, -⟩ | ⟨-, e⟩
    · exact absurd hg hv.2
    · exact (congrArg h.opened.boundaryMate e.symm).trans (boundaryMate_boundaryMate _)
  · rw [hn, e₁, hn, e₂, ← (h.boundaryMate_opened_far (h.isFrontier_arc hv) hup hfar').2]
    exact boundaryMate_boundaryMate _

/-- **The two rim points in lakes are where the chain stops**: with marked sides at both ends of a
chain, each of them rises in the face across one. -/
private theorem faceSetoid_lakeEnd (hne : P.lakeEnds A ≠ 0) {v w y : Point P.count}
    (hv : P.IsFrontier A v) (hdv : s v = false) (hw : P.IsFrontier A w) (hdw : s w = false)
    (hm₁ : h.opened.mark (cutEquiv P (.seg (P.upperGap s (P.arc v)))) = true)
    (hm₂ : h.opened.mark (cutEquiv P (.seg (P.upperGap s w))) = true) (hy : A y)
    (hky : C.kind y.1 = .lake) (hry : P.IsRim A y) :
    h.opened.faceSetoid (h.opened.boundaryMate (cutEquiv P (.seg (P.upperGap s (P.arc v)))))
        (P.riseDart s y) ∨
      h.opened.faceSetoid (h.opened.boundaryMate (cutEquiv P (.seg (P.upperGap s w))))
        (P.riseDart s y) := by
  obtain ⟨x₁, hA₁, hk₁, hr₁, e₁⟩ := h.exists_lakeEnd_of_mark hG (h.isFrontier_arc hv) hm₁
  obtain ⟨x₂, hA₂, hk₂, hr₂, e₂⟩ := h.exists_lakeEnd_of_mark hG hw hm₂
  have hx : x₂ ≠ x₁ := by
    rintro rfl
    have e := CutDart.seg.inj ((cutEquiv P).injective
      (h.opened.boundaryMate.injective (e₁.trans e₂.symm)))
    have := h.disc.apart _ _ (h.isFrontier_arc hv).isRim hw.1 e
    rw [this, h.coorient.arc, hdv] at hdw
    cases hdw
  have hcard : Nat.card {p // A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p} = 2 :=
    (lakeEnds_eq_zero_or_two h.disc.arc h.disc.crossings_le).resolve_left hne
  obtain ⟨_, -, huniq⟩ := (Nat.card_eq_two_iff' (⟨x₁, hA₁, hk₁, hr₁⟩ :
    {p // A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p})).1 hcard
  by_cases hy₁ : y = x₁
  · exact Or.inl (by rw [e₁, hy₁]; exact Setoid.refl' _ _)
  · have : y = x₂ := congrArg Subtype.val
      ((huniq ⟨y, hy, hky, hry⟩ fun e => hy₁ (congrArg Subtype.val e)).trans
        (huniq ⟨x₂, hA₂, hk₂, hr₂⟩ fun e => hx (congrArg Subtype.val e)).symm)
    exact Or.inr (by rw [e₂, this]; exact Setoid.refl' _ _)

/-- Every lake over the disc has in its face the outer side of the head of the chain, a side over
the upper copy or across the far edges, or a side where the chain stops. -/
private theorem exists_capFace {col : Place h.parallel.count → Bool}
    (hfar : ∀ {u v}, P.IsFarEdge s A u → P.IsFarEdge s A v →
      h.opened.faceSetoid (cutEquiv P u) (cutEquiv P v))
    (hside : ∀ {p}, A p → C.kind p.1 = .lake → s p = false →
      ∃ x, A x ∧ C.kind x.1 = .lake ∧ P.IsRim A x ∧
        h.opened.faceSetoid (cutEquiv P (.along p)) (P.riseDart s x))
    (hrun : ∀ {d}, IsFarSide s A col d →
      ∃ u, P.IsRunEdge s A u ∧ h.opened.faceSetoid d (cutEquiv P u))
    {v q : Point P.count} (hv : A v) (hdv : s v = false) {a z : Fin h.opened.size} {lakes : Fin 3}
    (ea : h.opened.boundaryMate a = cutEquiv P (.beside v)) (hqa : P.IsFarEdge s A (.beside q))
    (ea' : h.opened.boundaryMate (h.opened.next (h.opened.next a)) = cutEquiv P (.beside q))
    (hchain : ∀ p, P.IsFrontier A p → s p = false → ∀ u,
      (u = cutEquiv P (.along p) ∨ u = h.opened.next (cutEquiv P (.along p)) ∨
        u = h.opened.next (h.opened.next (cutEquiv P (.along p))) ∨
        u = h.opened.next (h.opened.next (h.opened.next (cutEquiv P (.along p))))) →
            h.opened.faceSetoid a u)
    (hrim : ∀ y, A y → C.kind y.1 = .lake → P.IsRim A y →
      ∃ x ∈ h.opened.capFaces a z lakes, h.opened.faceSetoid x (P.riseDart s y))
    {d : Fin h.opened.size} (hd : IsCapLake s A col d) :
    ∃ x ∈ h.opened.capFaces a z lakes, h.opened.faceSetoid x d := by
  rcases hd with hq | ⟨r, hA, hdr, rfl⟩ | hfs
  · obtain ⟨p, hp, hdp, i, hi, e⟩ := hq
    refine ⟨a, by simp [capFaces], hchain p hp hdp d ?_⟩
    have hd' : d = cutEquiv P (P.cutNext^[i] (.along p)) := by
      rw [← e]
      exact ((cutEquiv P).apply_symm_apply d).symm
    have hn : ∀ u, h.opened.next (cutEquiv P u) = cutEquiv P (P.cutNext u) := fun u =>
      cut_next P u
    rw [hd', hn, hn, hn]
    match i, hi with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  · exact ⟨h.opened.boundaryMate a, by simp [capFaces, -next_apply],
      ea ▸ h.faceSetoid_beside hG hv hdv hA hdr⟩
  · obtain ⟨u, hu, hdu⟩ := hrun hfs
    suffices ∃ x ∈ h.opened.capFaces a z lakes, h.opened.faceSetoid x (cutEquiv P u) from
      this.imp fun x hx => ⟨hx.1, Setoid.trans' _ hx.2 (Setoid.symm' _ hdu)⟩
    rcases hu with hu | ⟨p, hA, hkp, ⟨hdp, rfl⟩ | ⟨hr, rfl⟩⟩
    · exact ⟨h.opened.boundaryMate (h.opened.next (h.opened.next a)),
        by simp [capFaces, -next_apply], ea' ▸ hfar hqa hu⟩
    · obtain ⟨x, hx, hkx, hrx, hrd⟩ := hside hA hkp hdp
      exact (hrim x hx hkx hrx).imp fun _ hy =>
        ⟨hy.1, Setoid.trans' _ hy.2 (Setoid.symm' _ hrd)⟩
    · exact hrim p hA hkp hr

/-- A marked side over the upper copy is the other side of an arc in the lakes or of a quad. -/
private theorem boundaryMate_beside_of_mark {r : Point P.count} (hA : A r) (hdr : s r = false)
    (hm : h.opened.mark (cutEquiv P (.beside r)) = true) :
    h.opened.boundaryMate (cutEquiv P (.beside r)) = cutEquiv P (.along r) ∧
      (C.kind r.1 = .lake ∨ P.IsFrontier A r) := by
  have hend := (h.mark_beside hG hA hdr).1 hm
  refine ⟨?_, hend⟩
  rcases h.boundaryMate_opened_beside hA hdr with ⟨hg, hk, -⟩ | ⟨-, e⟩
  · rcases hend with e | e
    · rw [hk] at e
      cases e
    · exact absurd hg e.2
  · exact e

/-- At both ends of an open chain is a rim point in the lakes, and every such point lies in the
face of one of the two. -/
private theorem faceSetoid_chainEnds {out : List (Fin h.opened.size)} {closed : Bool}
    (hch : h.opened.IsOuterChain out closed)
    (hout : ∀ o, o ∈ out ↔ ∃ p, P.IsFrontier A p ∧ s p = false ∧ o = cutEquiv P (.along p))
    (hclosed : closed = true ↔ P.lakeEnds A = 0) (hne : P.lakeEnds A ≠ 0)
    {a z : Fin h.opened.size} (ha : a ∈ out.head?) (hz : z ∈ out.getLast?) :
    (∀ y, A y → C.kind y.1 = .lake → P.IsRim A y →
      h.opened.faceSetoid (h.opened.boundaryMate (h.opened.next a)) (P.riseDart s y) ∨
        h.opened.faceSetoid (h.opened.boundaryMate
          (h.opened.next (h.opened.next (h.opened.next z)))) (P.riseDart s y)) ∧
      ∃ x₁ x₂, (A x₁ ∧ C.kind x₁.1 = .lake ∧ P.IsRim A x₁) ∧
        (A x₂ ∧ C.kind x₂.1 = .lake ∧ P.IsRim A x₂) ∧
        h.opened.boundaryMate (h.opened.next a) = P.riseDart s x₁ ∧
        h.opened.boundaryMate (h.opened.next (h.opened.next (h.opened.next z))) =
          P.riseDart s x₂ := by
  have he := hch.ends a ha z hz
  rw [if_neg fun e => hne (hclosed.1 e)] at he
  obtain ⟨v, hv, hdv, rfl⟩ := (hout a).1 (List.mem_of_mem_head? ha)
  obtain ⟨w, hw, hdw, rfl⟩ := (hout z).1 (List.mem_of_mem_getLast? hz)
  obtain ⟨-, hav, -⟩ := h.exists_quad_across hv hdv
  obtain ⟨-, -, hzw, -⟩ := h.exists_quad_across hw hdw
  rw [hav, hzw] at he ⊢
  obtain ⟨x₁, hA₁, hk₁, hr₁, e₁⟩ := h.exists_lakeEnd_of_mark hG (h.isFrontier_arc hv) he.1
  obtain ⟨x₂, hA₂, hk₂, hr₂, e₂⟩ := h.exists_lakeEnd_of_mark hG hw he.2
  exact ⟨fun y hy hky hry => h.faceSetoid_lakeEnd hG hne hv hdv hw hdw he.1 he.2 hy hky hry,
    x₁, x₂, ⟨hA₁, hk₁, hr₁⟩, ⟨hA₂, hk₂, hr₂⟩, e₁, e₂⟩

open Classical in
/-- **The cells over the disc are a cap**: the chain of the quads, the far edges as the far end and
the sides in the lakes. -/
theorem isCap_over {col : Place h.parallel.count → Bool}
    (hfar : ∀ {u v}, P.IsFarEdge s A u → P.IsFarEdge s A v →
      h.opened.faceSetoid (cutEquiv P u) (cutEquiv P v))
    (hside : ∀ {p}, A p → C.kind p.1 = .lake → s p = false →
      ∃ x, A x ∧ C.kind x.1 = .lake ∧ P.IsRim A x ∧
        h.opened.faceSetoid (cutEquiv P (.along p)) (P.riseDart s x))
    (hsides : P.innerMarks A = 0 → ∀ {x y}, A x → C.kind x.1 = .lake → P.IsRim A x → A y →
      C.kind y.1 = .lake → P.IsRim A y →
      h.opened.faceSetoid (P.riseDart s x) (P.riseDart s y))
    (hrun : ∀ {d}, IsFarSide s A col d →
      ∃ u, P.IsRunEdge s A u ∧ h.opened.faceSetoid d (cutEquiv P u))
    (hdeg : ∀ {d}, IsCapLake s A col d → h.opened.markDegree d ∈ ({0, 2, 3} : Finset ℕ))
    (hbranch : {d | IsCapLake s A col d ∧ h.opened.mark d = true ∧
        h.opened.markDegree d = 3}.ncard =
      if P.lakeEnds A = 0 then 0 else if P.innerMarks A = 0 then 12 else 18)
    (hlakes : ∀ d, h.opened.kind d = .lake ∧ h.IsOver d ↔ IsCapLake s A col d)
    {X : PatternedComplex} {f : Fin X.size → Fin h.opened.size} (hf : IsPartMap f)
    (hfN : ∀ d, h.IsOver d ↔ ∃ x, f x = d) (hsphere : X.lakeEuler = 2)
    {out : List (Fin X.size)} {closed : Bool}
    (hch : h.opened.IsOuterChain (out.map f) closed)
    (hout : ∀ o, o ∈ out.map f ↔
      ∃ p, P.IsFrontier A p ∧ s p = false ∧ o = cutEquiv P (.along p))
    (hclosed : closed = true ↔ P.lakeEnds A = 0) :
    X.IsCap out (if P.lakeEnds A = 0 then 0 else if P.innerMarks A = 0 then 1 else 2) := by
  set lakes : Fin 3 := if P.lakeEnds A = 0 then 0 else if P.innerMarks A = 0 then 1 else 2
    with hlk
  have hl₀ : lakes = 0 ↔ P.lakeEnds A = 0 := by rw [hlk]; split_ifs <;> simp [*]
  have hl₁ : lakes = 1 → P.innerMarks A = 0 := by rw [hlk]; split_ifs <;> simp [*]
  have hcl : closed = decide (lakes = 0) := by
    rw [Bool.eq_iff_iff, hclosed, decide_eq_true_iff, hl₀]
  clear_value lakes
  -- the sides of a quad, and the face across its far edge
  have hquad : ∀ o ∈ out.map f, ∃ v q, P.IsFrontier A v ∧ s v = false ∧
      h.opened.boundaryMate o = cutEquiv P (.beside v) ∧ P.IsFarEdge s A (.beside q) ∧
      h.opened.boundaryMate (h.opened.next (h.opened.next o)) = cutEquiv P (.beside q) :=
    fun o ho => by
      obtain ⟨v, hv, hd, rfl⟩ := (hout o).1 ho
      exact (h.exists_quad_across hv hd).elim fun q e => ⟨v, q, hv, hd, e.2.2⟩
  have hchain : ∀ a ∈ (out.map f).head?, ∀ p, P.IsFrontier A p → s p = false → ∀ u,
      (u = cutEquiv P (.along p) ∨ u = h.opened.next (cutEquiv P (.along p)) ∨
        u = h.opened.next (h.opened.next (cutEquiv P (.along p))) ∨
        u = h.opened.next (h.opened.next (h.opened.next (cutEquiv P (.along p))))) →
            h.opened.faceSetoid a u :=
    fun a ha p hp hd u hu => hch.faceSetoid_head ha
      (mem_quadDarts.2 ⟨_, (hout _).2 ⟨p, hp, hd, rfl⟩, hu⟩)
  -- the two rim points in lakes are where the chain stops
  have hsidesList : P.lakeEnds A ≠ 0 → ∀ a ∈ (out.map f).head?, ∀ z ∈ (out.map f).getLast?, _ :=
    fun hne a ha z hz => h.faceSetoid_chainEnds hG hch hout hclosed hne ha hz
  have hne : ∀ {y}, A y → C.kind y.1 = .lake → P.lakeEnds A ≠ 0 := fun {y} hy hky e =>
    kind_ne_lake_of_lakeEnds_lt h.disc.arc h.disc.flip h.disc.connected h.disc.exists_frontier
      h.disc.openEuler_eq h.disc.crossings_le (by omega) hy hky
  have hmemSides : ∀ a z, lakes ≠ 0 →
      h.opened.boundaryMate (h.opened.next a) ∈ h.opened.capFaces a z lakes ∧
        (h.opened.boundaryMate (h.opened.next (h.opened.next (h.opened.next z))) ∈
          h.opened.capFaces a z lakes ∨ lakes = 1) :=
    fun a z hl => by
      fin_cases lakes <;> simp [capFaces, -next_apply] at hl ⊢
  have hone : lakes = 1 → ∀ a ∈ (out.map f).head?, ∀ z ∈ (out.map f).getLast?,
      h.opened.faceSetoid (h.opened.boundaryMate (h.opened.next a))
        (h.opened.boundaryMate (h.opened.next (h.opened.next (h.opened.next z)))) := by
    intro hl a ha z hz
    obtain ⟨-, x₁, x₂, ⟨hA₁, hk₁, hr₁⟩, ⟨hA₂, hk₂, hr₂⟩, e₁, e₂⟩ :=
      hsidesList (fun e => by simp [hl₀.2 e] at hl) a ha z hz
    rw [e₁, e₂]
    exact hsides (hl₁ hl) hA₁ hk₁ hr₁ hA₂ hk₂ hr₂
  refine hf.isCap_of_beside (h.hasSeparateCaps_opened hG) (h.hasRegularVertices_opened hG)
    (hcl ▸ hch) (fun a ha o ho => ?_) (fun a ha z hz d hd hk => ?_) hone
    (fun a ha z hz d hm hnear _ => ?_) hsphere
    (fun d hd hk => hdeg ((hlakes d).1 ⟨hk, (hfN d).2 hd⟩)) ?_
  · obtain ⟨v, q, hv, hdv, ea, hqa, ea'⟩ := hquad a (List.mem_of_mem_head? ha)
    obtain ⟨w, q', hw, hdw, eo, hqo, eo'⟩ := hquad o ho
    rw [ea, ea', eo, eo']
    exact ⟨h.faceSetoid_beside hG hv.1 hdv hw.1 hdw, hfar hqa hqo⟩
  · have hside' : ∀ y, A y → C.kind y.1 = .lake → P.IsRim A y →
        ∃ x ∈ h.opened.capFaces a z lakes, h.opened.faceSetoid x (P.riseDart s y) := fun y hy hky
            hry => by
      have hl : lakes ≠ 0 := fun e => hne hy hky (hl₀.1 e)
      rcases (hsidesList (hne hy hky) a ha z hz).1 y hy hky hry with e | e
      · exact ⟨_, (hmemSides a z hl).1, e⟩
      · rcases (hmemSides a z hl).2 with hm | hl'
        exacts [⟨_, hm, e⟩, ⟨_, (hmemSides a z hl).1, Setoid.trans' _ (hone hl' a ha z hz) e⟩]
    obtain ⟨v, q, hv, hdv, ea, hqa, ea'⟩ := hquad a (List.mem_of_mem_head? ha)
    exact h.exists_capFace hG hfar hside hrun hv.1 hdv ea hqa ea' (hchain a ha) hside'
      ((hlakes d).1 ⟨hk, (hfN d).2 hd⟩)
  · obtain ⟨v, -, hv, hdv, ea, -⟩ := hquad a (List.mem_of_mem_head? ha)
    rw [ea] at hnear
    obtain ⟨r, hA, hdr, rfl⟩ := h.exists_beside_of_faceSetoid hG hv.1 hdv hnear
    refine ⟨_, Or.inr rfl, ?_⟩
    obtain ⟨e, hend⟩ := h.boundaryMate_beside_of_mark hG hA hdr hm
    rw [e]
    rcases hend with hk | hfr
    · obtain ⟨x, hx, hkx, hrx, hrd⟩ := hside hA hk hdr
      exact Or.inr ⟨fun e => hne hx hkx (hl₀.1 e),
        ((hsidesList (hne hx hkx) a ha z hz).1 x hx hkx hrx).imp
          (Setoid.trans' _ · (Setoid.symm' _ hrd)) (Setoid.trans' _ · (Setoid.symm' _ hrd))⟩
    · exact Or.inl (hchain a ha r hfr hdr _ (Or.inl rfl))
  · refine Eq.trans ?_ (hbranch.trans (by rw [hlk]; split_ifs <;> rfl))
    congr 1
    ext d
    exact ⟨fun ⟨hd, hk, hm⟩ => ⟨(hlakes d).1 ⟨hk, (hfN d).2 hd⟩, hm⟩,
      fun ⟨hd, hm⟩ => ⟨(hfN d).1 ((hlakes d).2 hd).2, ((hlakes d).2 hd).1, hm⟩⟩

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
