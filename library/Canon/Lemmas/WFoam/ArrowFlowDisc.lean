import Canon.Lemmas.WFoam.ArrowFlowOps
import Canon.Lemmas.WFoam.ArrowFlowUnzip

/-!
# Flows on foam skeleta: the unzip of a capped edge

Over a field in which `2 ≠ 0`, the subspace `ArrowFlow.Nc K` of the formal combinations of
arrow diagrams on which all weights vanish is preserved by the unzip of an edge, taken on
valid diagrams (`ArrowFlow.unzip_mem`).

The unzip of a capped edge from the stem of a vertex removes the vertex, replaces the edge
by two copies, each with its own cap, and joins strands at the two other legs
(`ArrowFlow.discUnzipWith_eq`). The weights of its terms, added over all ways to distribute
the arrow ends of the edge between the two copies, give the weight of the diagram for the
pair of functions whose value at the cap of the edge is the sum of the values at the caps of
the two copies, and whose value at the stem is the sum of its values at the two other legs
(`ArrowFlow.dPb`, `ArrowFlow.discUnzip_spec`, `ArrowFlow.discUnzip_sum`). When the capped
edge stops at the stem, the three edges at the vertex are reversed first and the two new
capped edges are reversed afterwards; reversing an edge changes the weight by the sign `-1`
for every arrow end on the edge (`ArrowFlow.Vc_switch`, `ArrowFlow.Vc_sw3`), and the signs
cancel (`ArrowFlow.disc2_term`, `ArrowFlow.disc2_sum`).

Which of the cases of the unzip applies at an end is read off the class of the diagram: an
edge between two stems (`ArrowFlow.kPair`), a capped edge that starts at the stem
(`ArrowFlow.kDiscPair`, `ArrowFlow.discUnzippable_iff`), a capped edge that stops at the
stem (`ArrowFlow.kDisc2Pair`), or none of them, where the unzip returns the diagram
(`ArrowFlow.unzip_of_none`). The unzip is accordingly the sum of four linear maps
(`ArrowFlow.unzipOn`), each of which preserves the subspace.
-/

namespace WFoamB

open Diagram

namespace ArrowFlow

variable {K : Type*} [Field K]

/-! ### The arrow ends of the two copies of an unzipped edge -/

/-- The number of wens of a word is at most its length. -/
theorem wenCount_le_length (w : List Mark) : wenCount w ≤ w.length := by
  unfold wenCount
  exact List.count_le_length

/-- In every distribution of the arrow ends of a word, the two copies carry together the arrow
ends of the word. -/
theorem arrows_of_mem_splitWord {w : List Mark} {q : List Mark × List Mark}
    (hq : q ∈ ArrowOp.splitWord w) :
    (q.1.length - wenCount q.1) + (q.2.length - wenCount q.2) = w.length - wenCount w := by
  induction w generalizing q with
  | nil =>
    unfold ArrowOp.splitWord at hq
    rw [List.mem_singleton] at hq
    subst hq
    rfl
  | cons x t ih =>
    unfold ArrowOp.splitWord at hq
    rcases mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · have hx : Mark.over c ≠ Mark.wen := Sum.inl_ne_inr
      rw [if_neg hx] at hq
      obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have h1 := ih hp
      have a1 := wenCount_le_length p.1
      have a2 := wenCount_le_length p.2
      have a3 := wenCount_le_length t
      rcases hq with rfl | rfl
      · simp only [wenCount_over, List.length_cons]
        omega
      · simp only [wenCount_over, List.length_cons]
        omega
    · have hx : Mark.under c ≠ Mark.wen := Sum.inl_ne_inr
      rw [if_neg hx] at hq
      obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have h1 := ih hp
      have a1 := wenCount_le_length p.1
      have a2 := wenCount_le_length p.2
      have a3 := wenCount_le_length t
      rcases hq with rfl | rfl
      · simp only [wenCount_under, List.length_cons]
        omega
      · simp only [wenCount_under, List.length_cons]
        omega
    · rw [if_pos rfl] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      have h1 := ih hp
      simp only [wenCount_wen, List.length_cons]
      omega

/-! ### The orientation switch, class by class -/

open Classical in
/-- The key of the strand that starts or stops at the end `ε`, read off the keys of the
strands. -/
noncomputable def kAt (ε : End) (M : Multiset (End × K × End)) : Option (End × K × End) :=
  if h : ∃ k ∈ M, k.1 = ε ∨ k.2.2 = ε then some (Classical.choose h) else none

/-- In a valid diagram the key read off at an end is the key of the strand at that end. -/
theorem kAt_cls {d : Diagram Unit} (hd : d.Valid) (ε : End) :
    kAt ε (cls K d).2.2.2 = (d.strandAt ε).map (key K d.vertices) := by
  unfold kAt
  cases hs : d.strandAt ε with
  | none =>
    rw [dif_neg, Option.map_none]
    rintro ⟨k, hk, he⟩
    obtain ⟨s, hsm, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hk)
    rw [strandAt_eq_some hd hsm he] at hs
    cases hs
  | some s =>
    obtain ⟨hsm, he⟩ := strandAt_some hs
    have h : ∃ k ∈ (cls K d).2.2.2, k.1 = ε ∨ k.2.2 = ε :=
      ⟨key K d.vertices s, Multiset.mem_coe.2 (List.mem_map.2 ⟨s, hsm, rfl⟩), he⟩
    rw [dif_pos h, Option.map_some]
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    obtain ⟨s', hsm', e⟩ := List.mem_map.1 (Multiset.mem_coe.1 h1)
    rw [← e] at h2 ⊢
    have h3 := strandAt_eq_some hd hsm' h2
    rw [hs] at h3
    rw [Option.some.inj h3]

open Classical in
/-- The class of a diagram with the strand at the end `ε` reversed, from the class of the
diagram. -/
noncomputable def kSw (ε : End) (C : Cls K) : Cls K :=
  match kAt ε C.2.2.2 with
  | some k => (C.1, C.2.1, C.2.2.1, (k.2.2, k.2.1, k.1) ::ₘ C.2.2.2.erase k)
  | none => C

open Classical in
/-- The class of a valid diagram with the strand at the end `ε` reversed. -/
theorem cls_switch {d : Diagram Unit} (hd : d.Valid) (ε : End) :
    cls K (d.switch id ε) = kSw ε (cls K d) := by
  unfold kSw
  rw [kAt_cls hd]
  cases hs : d.strandAt ε with
  | none =>
    rw [switch_of_none ε hs]
    rfl
  | some s =>
    rw [(switch_spec ε hd hs).2]
    rfl

/-- The pair of functions that the reversal of the strand at the end `ε` pulls `θ` back to,
from the class of the diagram. -/
noncomputable def swPbOf (ε : End) (C : Cls K) (θ : End → K × K) : End → K × K :=
  match kAt ε C.2.2.2 with
  | some k => swPb θ k.1 k.2.2
  | none => θ

/-- The number of arrow ends on the strand that starts or stops at the end `ε`. -/
def aAt (ε : End) (d : Diagram Unit) : ℕ :=
  match d.strandAt ε with
  | some s => s.2.1.length - wenCount s.2.1
  | none => 0

/-- The weight of a valid diagram with the strand at the end `ε` reversed: up to the sign
`-1` for every arrow end on the strand, a weight of the diagram. -/
theorem Vc_switch {d : Diagram Unit} (hd : d.Valid) (ε : End) (θ : End → K × K) :
    Vc θ (d.switch id ε) = (-1) ^ aAt ε d * Vc (swPbOf ε (cls K d) θ) d := by
  unfold swPbOf aAt
  rw [kAt_cls hd]
  cases hs : d.strandAt ε with
  | none =>
    rw [switch_of_none ε hs]
    simp
  | some s =>
    simp only [Option.map_some]
    rw [show (key K d.vertices s).1 = s.1 from rfl,
      show (key K d.vertices s).2.2 = s.2.2 from rfl, (switch_spec ε hd hs).1 θ, ← mul_assoc,
      neg_one_pow_mul_self, one_mul]

/-- Reversing a strand of a valid diagram does not change the number of arrow ends on the
strand at any end. -/
theorem aAt_switch {d : Diagram Unit} (hd : d.Valid) (ε ε' : End) :
    aAt ε' (d.switch id ε) = aAt ε' d := by
  cases hs : d.strandAt ε with
  | none => rw [switch_of_none ε hs]
  | some s =>
    have hv : (d.switch id ε).Valid := (valid_switch id ε d).2 hd
    rw [switch_of_some ε hs] at hv ⊢
    set f : Strand → Strand := fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t with hf
    have hends : ∀ t : Strand, ((f t).1 = ε' ∨ (f t).2.2 = ε') ↔ (t.1 = ε' ∨ t.2.2 = ε') := by
      intro t
      by_cases hts : t = s
      · rw [hf]
        simp only [if_pos hts]
        rw [hts]
        exact Or.comm
      · rw [hf]
        simp only [if_neg hts]
    have hlen : ∀ t : Strand, (f t).2.1.length - wenCount (f t).2.1 =
        t.2.1.length - wenCount t.2.1 := by
      intro t
      by_cases hts : t = s
      · rw [hf]
        simp only [if_pos hts]
        rw [List.length_reverse, wenCount_reverse, hts]
      · rw [hf]
        simp only [if_neg hts]
    unfold aAt
    cases ht : d.strandAt ε' with
    | none =>
      have hnone : ((d.setStrands (d.strands.map f)).setChords
          (d.chords.zipIdx.map fun a =>
            if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else id a.1)).strandAt ε' =
          none := by
        cases h' : ((d.setStrands (d.strands.map f)).setChords
          (d.chords.zipIdx.map fun a =>
            if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else id a.1)).strandAt ε'
          with
        | none => rfl
        | some t' =>
          obtain ⟨hm', he'⟩ := strandAt_some h'
          obtain ⟨t, htm, rfl⟩ := List.mem_map.1 hm'
          rw [strandAt_eq_some hd htm ((hends t).1 he')] at ht
          cases ht
      rw [hnone]
    | some t =>
      obtain ⟨htm, hte⟩ := strandAt_some ht
      have hsome : ((d.setStrands (d.strands.map f)).setChords
          (d.chords.zipIdx.map fun a =>
            if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else id a.1)).strandAt ε' =
          some (f t) :=
        strandAt_eq_some hv (List.mem_map.2 ⟨t, htm, rfl⟩) ((hends t).2 hte)
      rw [hsome]
      exact hlen t

/-! ### The unzip of a capped edge: the strands of the terms -/

/-- The renumbering of the vertices after the removal of `v`. -/
def dRho (v : ℕ) : End → End := End.map id (shiftDown [v]) id

/-- The type of a vertex other than `v` is found at its new number after `v` is removed. -/
theorem getD_eraseIdx_single (vs : List Bool) {v u : ℕ} (hu : u ≠ v) :
    (vs.eraseIdx v).getD (shiftDown [v] u) true = vs.getD u true := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx,
    shiftDown_single]
  congr 1
  by_cases h : v < u
  · rw [if_pos h, if_neg (by omega)]
    congr 1
    omega
  · rw [if_neg h, if_pos (by omega)]
    rfl

/-- The renumbering of the vertices after the removal of `v` keeps the sign at every end that
is not a leg of `v`. -/
theorem tau_dRho (vs : List Bool) {v : ℕ} {e : End} (he : ∀ l : Leg, e ≠ End.leg v l) :
    tau K (vs.eraseIdx v) (dRho v e) = tau K vs e := by
  rcases e with i | ⟨u, l⟩ | c
  · rfl
  · have hu : u ≠ v := fun h => he l (by rw [h]; rfl)
    change tau K _ (End.leg (shiftDown [v] u) l) = tau K vs (End.leg u l)
    rw [tau_leg, tau_leg, getD_eraseIdx_single vs hu]
  · rfl

/-- The unzip of a capped edge of a valid diagram, in terms of the strands: the stem is
removed, the strands that stop at the two other legs of the vertex are continued up to the
cap and to the new cap, and the vertices are renumbered. -/
theorem discUnzipWith_eq {d : Diagram Unit} (hd : d.Valid) {v c : ℕ} {w u₁ u₂ : List Mark}
    {a₁ a₂ : End} (hS : (End.leg v 0, w, End.cap c) ∈ d.strands)
    (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands) (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands)
    (wi wo : List Mark) :
    discUnzipWith v c wi wo d =
      Diagram.mk d.ends (d.vertices.eraseIdx v) (d.caps + 1)
        (((a₂, u₂ ++ wo, End.cap d.caps) :: (a₁, u₁ ++ wi, End.cap c) ::
          ((d.strands.erase (End.leg v 0, w, End.cap c)).erase (a₁, u₁, End.leg v 1)).erase
            (a₂, u₂, End.leg v 2)).map (smap (dRho v)))
        d.loops d.chords := by
  have hsep := sep2_of_valid hd
  have hsf : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c) :=
    strandFrom_eq_some hsep hS rfl
  set R := d.strands.erase (End.leg v 0, w, End.cap c) with hR
  have l12 : End.leg v 1 ≠ End.leg v 2 := fun h => absurd (leg_inj.1 h).2 (by decide)
  have hSx1 : ((a₁, u₁, End.leg v 1) : Strand) ≠ (End.leg v 0, w, End.cap c) := fun h =>
    leg_ne_cap v 1 c (congrArg (fun s : Strand => s.2.2) h)
  have hSx2 : ((a₂, u₂, End.leg v 2) : Strand) ≠ (End.leg v 0, w, End.cap c) := fun h =>
    leg_ne_cap v 2 c (congrArg (fun s : Strand => s.2.2) h)
  have hx12 : ((a₂, u₂, End.leg v 2) : Strand) ≠ (a₁, u₁, End.leg v 1) := fun h =>
    l12 (congrArg (fun s : Strand => s.2.2) h).symm
  have hx1R : (a₁, u₁, End.leg v 1) ∈ R := (List.mem_erase_of_ne hSx1).2 h1
  have hx2R : (a₂, u₂, End.leg v 2) ∈ R := (List.mem_erase_of_ne hSx2).2 h2
  have hx2R' : (a₂, u₂, End.leg v 2) ∈ R.erase (a₁, u₁, End.leg v 1) :=
    (List.mem_erase_of_ne hx12).2 hx2R
  have hc : c < d.caps :=
    lt_of_cap_mem_skeletonEnds ((hd.1.mem_iff).1 (mem_strandEnds.2 ⟨_, hS, Or.inr rfl⟩))
  have hcn : End.cap c ≠ End.cap d.caps := fun h => by
    have : c = d.caps := Sum.inr.inj (Sum.inr.inj h)
    omega
  have hRs : ∀ e, e ∈ R.map (fun s => s.1) ↔ e ∈ d.starts ∧ e ≠ End.leg v 0 :=
    fun e => mem_starts_erase hd hS
  have hRt : ∀ e, e ∈ R.map (fun s => s.2.2) ↔ e ∈ d.stops ∧ e ≠ End.cap c :=
    fun e => mem_stops_erase hd hS
  have m1 : End.leg v 1 ∈ d.stops := List.mem_map.2 ⟨_, h1, rfl⟩
  have m2 : End.leg v 2 ∈ d.stops := List.mem_map.2 ⟨_, h2, rfl⟩
  have n1 : End.leg v 1 ∉ d.starts := fun h => not_mem_stops_of_mem_starts hd h m1
  have n2 : End.leg v 2 ∉ d.starts := fun h => not_mem_stops_of_mem_starts hd h m2
  have nn : End.cap d.caps ∉ d.stops := fun h => by
    have := lt_of_cap_mem_skeletonEnds ((hd.1.mem_iff).1 (mem_strandEnds_of_mem_stops h))
    omega
  have F1 : Sep2 ((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) :: R) := by
    constructor
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨l12, fun h => n1 ((hRs _).1 h).1⟩, fun h => n2 ((hRs _).1 h).1,
        hsep.1.sublist ((List.erase_sublist).map _)⟩
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hcn, fun h => ((hRt _).1 h).2 rfl⟩, fun h => nn ((hRt _).1 h).1,
        hsep.2.sublist ((List.erase_sublist).map _)⟩
  set D₁ : Diagram Unit := Diagram.mk d.ends d.vertices (d.caps + 1)
    ((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) :: R) d.loops d.chords
    with hD₁
  have hE : discUnzipWith v c wi wo d =
      ((fuse (End.leg v 2) (fuse (End.leg v 1) D₁)).mapEnds (dRho v)).setVertices
        (d.vertices.eraseIdx v) := by
    unfold discUnzipWith
    rw [hsf]
    rfl
  have hy1x1 : ((End.leg v 1, wi, End.cap c) : Strand) ≠ (a₁, u₁, End.leg v 1) := fun h =>
    leg_ne_cap v 1 c (congrArg (fun s : Strand => s.2.2) h).symm
  have hy2x1 : ((End.leg v 2, wo, End.cap d.caps) : Strand) ≠ (a₁, u₁, End.leg v 1) := fun h =>
    leg_ne_cap v 1 d.caps (congrArg (fun s : Strand => s.2.2) h).symm
  have hy2x2 : ((End.leg v 2, wo, End.cap d.caps) : Strand) ≠ (a₂, u₂, End.leg v 2) := fun h =>
    leg_ne_cap v 2 d.caps (congrArg (fun s : Strand => s.2.2) h).symm
  have hm1x2 : ((a₁, u₁ ++ wi, End.cap c) : Strand) ≠ (a₂, u₂, End.leg v 2) := fun h =>
    leg_ne_cap v 2 c (congrArg (fun s : Strand => s.2.2) h).symm
  have hm1y2 : ((a₁, u₁ ++ wi, End.cap c) : Strand) ≠ (End.leg v 2, wo, End.cap d.caps) :=
    fun h => hcn (congrArg (fun s : Strand => s.2.2) h)
  have hx1L : (a₁, u₁, End.leg v 1) ∈ D₁.strands :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx1R)
  have hy1L : (End.leg v 1, wi, End.cap c) ∈ D₁.strands := List.mem_cons_self
  have e1 : ((((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) :: R).erase
      (a₁, u₁, End.leg v 1)).erase (End.leg v 1, wi, End.cap c)) =
      (End.leg v 2, wo, End.cap d.caps) :: R.erase (a₁, u₁, End.leg v 1) := by
    rw [List.erase_cons_tail (by simpa using hy1x1), List.erase_cons_head,
      List.erase_cons_tail (by simpa using hy2x1)]
  have hf1 : fuse (End.leg v 1) D₁ = D₁.setStrands ((a₁, u₁ ++ wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: R.erase (a₁, u₁, End.leg v 1)) := by
    have h' : fuse (End.leg v 1) D₁ = D₁.setStrands ((a₁, u₁ ++ wi, End.cap c) ::
        ((((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) :: R).erase
          (a₁, u₁, End.leg v 1)).erase (End.leg v 1, wi, End.cap c))) :=
      fuse_of_ne (d := D₁) F1 hx1L rfl hy1L rfl (Ne.symm hy1x1)
    rw [h', e1]
  have F2 : Sep2 ((a₁, u₁ ++ wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) ::
      R.erase (a₁, u₁, End.leg v 1)) := by
    have h' : Sep2 ((a₁, u₁ ++ wi, End.cap c) ::
        ((((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) :: R).erase
          (a₁, u₁, End.leg v 1)).erase (End.leg v 1, wi, End.cap c))) :=
      (fuse_step (K := ℚ) d.vertices F1 hx1L rfl hy1L rfl (Ne.symm hy1x1)).1
    rwa [e1] at h'
  have e2 : ((((a₁, u₁ ++ wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) ::
      R.erase (a₁, u₁, End.leg v 1)).erase (a₂, u₂, End.leg v 2)).erase
        (End.leg v 2, wo, End.cap d.caps)) =
      (a₁, u₁ ++ wi, End.cap c) :: (R.erase (a₁, u₁, End.leg v 1)).erase (a₂, u₂, End.leg v 2) := by
    rw [List.erase_cons_tail (a := (a₂, u₂, End.leg v 2)) (b := (a₁, u₁ ++ wi, End.cap c))
        (by simpa using hm1x2),
      List.erase_cons_tail (a := (End.leg v 2, wo, End.cap d.caps))
        (b := (a₁, u₁ ++ wi, End.cap c)) (by simpa using hm1y2),
      List.erase_cons_tail (a := (a₂, u₂, End.leg v 2)) (b := (End.leg v 2, wo, End.cap d.caps))
        (by simpa using hy2x2), List.erase_cons_head]
  have hf2 : fuse (End.leg v 2) (D₁.setStrands ((a₁, u₁ ++ wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: R.erase (a₁, u₁, End.leg v 1))) =
      D₁.setStrands ((a₂, u₂ ++ wo, End.cap d.caps) :: (a₁, u₁ ++ wi, End.cap c) ::
        (R.erase (a₁, u₁, End.leg v 1)).erase (a₂, u₂, End.leg v 2)) := by
    have h := fuse_of_ne (d := D₁.setStrands ((a₁, u₁ ++ wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: R.erase (a₁, u₁, End.leg v 1))) F2
      (x := (a₂, u₂, End.leg v 2)) (y := (End.leg v 2, wo, End.cap d.caps))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2R')) rfl
      (List.mem_cons_of_mem _ List.mem_cons_self) rfl (Ne.symm hy2x2)
    have h' : fuse (End.leg v 2) (D₁.setStrands ((a₁, u₁ ++ wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: R.erase (a₁, u₁, End.leg v 1))) =
        D₁.setStrands ((a₂, u₂ ++ wo, End.cap d.caps) ::
          ((((a₁, u₁ ++ wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) ::
            R.erase (a₁, u₁, End.leg v 1)).erase (a₂, u₂, End.leg v 2)).erase
              (End.leg v 2, wo, End.cap d.caps))) := h
    rw [h', e2]
  rw [hE, hf1, hf2]
  rfl

/-! ### The unzip of a capped edge: the weights of the terms -/

/-- The renumbering after the removal of one of the first `n` numbers sends the others to the
first `n - 1` numbers. -/
theorem shiftDown_one_lt {n v u : ℕ} (hv : v < n) (hu : u < n) (huv : u ≠ v) :
    shiftDown [v] u < n - 1 := by
  rw [shiftDown_single]
  split_ifs <;> omega

/-- The renumbering after the removal of one number is injective on the other numbers. -/
theorem shiftDown_one_inj {v a b : ℕ} (h : shiftDown [v] a = shiftDown [v] b) (ha : a ≠ v)
    (hb : b ≠ v) : a = b := by
  revert h
  rw [shiftDown_single, shiftDown_single]
  split_ifs <;> intro h <;> omega

/-- Each of the first `n - 1` numbers is the new number of one of the first `n` numbers, after
the removal of one of them. -/
theorem exists_shiftDown_one {n v u' : ℕ} (hv : v < n) (hu' : u' < n - 1) :
    ∃ u, u < n ∧ u ≠ v ∧ shiftDown [v] u = u' := by
  by_cases h : u' < v
  · refine ⟨u', by omega, by omega, ?_⟩
    rw [shiftDown_single, if_neg (by omega)]
    rfl
  · refine ⟨u' + 1, by omega, by omega, ?_⟩
    rw [shiftDown_single, if_pos (by omega)]
    rfl

open Classical in
/-- The pair of functions on the ends of a diagram that induces `θ` on the unzip of the
capped edge from the stem of the vertex `v` to the cap `c`, where `n` is the new cap and `χ`
the sign of the edge: the values at the inner and outer legs of `v` are those that the flows
along the two copies of the edge prescribe, the value at the stem is their sum, and the value
at the cap `c` is the sum of the values of `θ` at the two caps. If the second component of
`θ` does not vanish at the new cap, the value at the stem is changed, so that the law of
Kirchhoff fails. -/
noncomputable def dPb (v c n : ℕ) (χ : K) (θ : End → K × K) (e : End) : K × K :=
  if e = End.leg v 1 then (χ * (θ (End.cap c)).1, (θ (End.cap c)).2)
  else if e = End.leg v 2 then (χ * (θ (End.cap n)).1, (θ (End.cap n)).2)
  else if e = End.leg v 0 then
    (χ * ((θ (End.cap c)).1 + (θ (End.cap n)).1) + (if (θ (End.cap n)).2 = 0 then 0 else 1),
      (θ (End.cap c)).2 + (θ (End.cap n)).2)
  else if e = End.cap c then
    ((θ (End.cap c)).1 + (θ (End.cap n)).1, (θ (End.cap c)).2 + (θ (End.cap n)).2)
  else θ (dRho v e)

open Classical in
/-- The class of the terms of the unzip of the capped edge from the stem of the vertex `v` to
the cap `c`, from the class of the diagram. -/
noncomputable def dCls (v c : ℕ) (C : Cls K) : Cls K :=
  match kAt (End.leg v 0) C.2.2.2, kAt (End.leg v 1) C.2.2.2, kAt (End.leg v 2) C.2.2.2 with
  | some kS, some k₁, some k₂ =>
    (C.1, C.2.1 - 1, C.2.2.1 + 1,
      ((k₂.1, k₂.2.1 * kS.2.1, End.cap C.2.2.1) ::ₘ (k₁.1, k₁.2.1 * kS.2.1, End.cap c) ::ₘ
        ((C.2.2.2.erase kS).erase k₁).erase k₂).map (kmap (dRho v)))
  | _, _, _ => C

open Classical in
/-- The unzip of a capped edge of a valid diagram, the marks of the edge being distributed
between its two copies: the class of the result is given by the class of the diagram, and
the weight of the result is the product of the weights of the two copies with the weight of
the rest of the diagram, for the pullback of the pair of functions. -/
theorem discUnzip_spec {d : Diagram Unit} (hd : d.Valid) {v c : ℕ} {w u₁ u₂ : List Mark}
    {a₁ a₂ : End} (hS : (End.leg v 0, w, End.cap c) ∈ d.strands)
    (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands) (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands)
    {wi wo : List Mark} (hwi : wenCount wi = wenCount w) (hwo : wenCount wo = wenCount w)
    (ht : (discUnzipWith v c wi wo d).Valid) :
    cls K (discUnzipWith v c wi wo d) = dCls v c (cls K d) ∧
    ∀ θ : End → K × K, Vc θ (discUnzipWith v c wi wo d) =
      wordWt ((dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ
            (End.leg v 1)).1 * tau K d.vertices (End.leg v 1))
          (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ (End.leg v 1)).2 wi *
        wordWt ((dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ
            (End.leg v 2)).1 * tau K d.vertices (End.leg v 2))
          (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ (End.leg v 2)).2 wo *
        (if d.Valid ∧
            CapL (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ) d.caps ∧
            d.loops = [] ∧
            KirL (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ)
              d.vertices.length d.strands ∧
            SFlow (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ)
              d.vertices d.strands then
          SWt (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ) d.vertices
            (d.strands.erase (End.leg v 0, w, End.cap c))
        else 0) := by
  have hsep := sep2_of_valid hd
  have hnd := nodup_strands_of_valid hd
  set S : Strand := (End.leg v 0, w, End.cap c) with hSdef
  set x₁ : Strand := (a₁, u₁, End.leg v 1) with hx₁def
  set x₂ : Strand := (a₂, u₂, End.leg v 2) with hx₂def
  set χ : K := chi K d.vertices S with hχ
  set vs' := d.vertices.eraseIdx v with hvs'
  set R₂ := ((d.strands.erase S).erase x₁).erase x₂ with hR₂def
  have l12 : End.leg v 1 ≠ End.leg v 2 := fun h => absurd (leg_inj.1 h).2 (by decide)
  have l10 : End.leg v 1 ≠ End.leg v 0 := fun h => absurd (leg_inj.1 h).2 (by decide)
  have l20 : End.leg v 2 ≠ End.leg v 0 := fun h => absurd (leg_inj.1 h).2 (by decide)
  have hSx1 : x₁ ≠ S := fun h => leg_ne_cap v 1 c (congrArg (fun s : Strand => s.2.2) h)
  have hSx2 : x₂ ≠ S := fun h => leg_ne_cap v 2 c (congrArg (fun s : Strand => s.2.2) h)
  have hx12 : x₂ ≠ x₁ := fun h => l12 (congrArg (fun s : Strand => s.2.2) h).symm
  have hx1R : x₁ ∈ d.strands.erase S := (List.mem_erase_of_ne hSx1).2 h1
  have hx2R : x₂ ∈ d.strands.erase S := (List.mem_erase_of_ne hSx2).2 h2
  have hx2R' : x₂ ∈ (d.strands.erase S).erase x₁ := (List.mem_erase_of_ne hx12).2 hx2R
  have hperm : d.strands.Perm (S :: x₁ :: x₂ :: R₂) :=
    (List.perm_cons_erase hS).trans (((List.perm_cons_erase hx1R).trans
      ((List.perm_cons_erase hx2R').cons x₁)).cons S)
  have hpermR : (d.strands.erase S).Perm (x₁ :: x₂ :: R₂) :=
    (List.perm_cons_erase hx1R).trans ((List.perm_cons_erase hx2R').cons x₁)
  have hc : c < d.caps :=
    lt_of_cap_mem_skeletonEnds ((hd.1.mem_iff).1 (mem_strandEnds.2 ⟨_, hS, Or.inr rfl⟩))
  have hcn : End.cap c ≠ End.cap d.caps := fun h => by
    have : c = d.caps := Sum.inr.inj (Sum.inr.inj h)
    omega
  have m1 : End.leg v 1 ∈ d.stops := List.mem_map.2 ⟨_, h1, rfl⟩
  have m2 : End.leg v 2 ∈ d.stops := List.mem_map.2 ⟨_, h2, rfl⟩
  have m5 : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hS, rfl⟩
  have n5 : End.leg v 0 ∉ d.stops := not_mem_stops_of_mem_starts hd m5
  have hvV : v < d.vertices.length :=
    lt_of_leg_mem_skeletonEnds ((hd.1.mem_iff).1 (mem_strandEnds_of_mem_starts m5))
  -- the strands other than the stem and the two strands into the vertex
  have hR₂ : ∀ s ∈ R₂, s ∈ d.strands ∧ s.1 ≠ End.leg v 0 ∧ s.1 ≠ End.leg v 1 ∧
      s.1 ≠ End.leg v 2 ∧ s.1 ≠ End.cap c ∧ s.2.2 ≠ End.leg v 0 ∧ s.2.2 ≠ End.leg v 1 ∧
      s.2.2 ≠ End.leg v 2 ∧ s.2.2 ≠ End.cap c := by
    intro s hs
    obtain ⟨hs2, hs'⟩ := (List.Nodup.mem_erase_iff ((hnd.erase S).erase x₁)).1 hs
    obtain ⟨hs1, hs''⟩ := (List.Nodup.mem_erase_iff (hnd.erase S)).1 hs'
    obtain ⟨hs0, hsm⟩ := (List.Nodup.mem_erase_iff hnd).1 hs''
    refine ⟨hsm, fun h => hs0 (hsep.eq_of_start hsm hS h),
      start_ne_stop_of_valid hd hsm h1, start_ne_stop_of_valid hd hsm h2,
      start_ne_stop_of_valid hd hsm hS, fun h => start_ne_stop_of_valid hd hS hsm h.symm,
      fun h => hs1 (hsep.eq_of_stop hsm h1 h), fun h => hs2 (hsep.eq_of_stop hsm h2 h),
      fun h => hs0 (hsep.eq_of_stop hsm hS h)⟩
  have ha₁ : a₁ ≠ End.leg v 0 ∧ a₁ ≠ End.leg v 1 ∧ a₁ ≠ End.leg v 2 ∧ a₁ ≠ End.cap c :=
    ⟨fun h => hSx1 (hsep.eq_of_start h1 hS h), start_ne_stop_of_valid hd h1 h1,
      start_ne_stop_of_valid hd h1 h2, start_ne_stop_of_valid hd h1 hS⟩
  have ha₂ : a₂ ≠ End.leg v 0 ∧ a₂ ≠ End.leg v 1 ∧ a₂ ≠ End.leg v 2 ∧ a₂ ≠ End.cap c :=
    ⟨fun h => hSx2 (hsep.eq_of_start h2 hS h), start_ne_stop_of_valid hd h2 h1,
      start_ne_stop_of_valid hd h2 h2, start_ne_stop_of_valid hd h2 hS⟩
  have hleg : ∀ e : End, e ≠ End.leg v 0 → e ≠ End.leg v 1 → e ≠ End.leg v 2 →
      ∀ l : Leg, e ≠ End.leg v l := by
    intro e e0 e1 e2 l
    fin_cases l
    · exact e0
    · exact e1
    · exact e2
  have hcapleg : ∀ (k : ℕ) (l : Leg), End.cap k ≠ End.leg v l :=
    fun k l => (leg_ne_cap v l k).symm
  -- the signs of the new strands
  have htl : tau K d.vertices (End.leg v 1) = tau K d.vertices (End.leg v 0) := rfl
  have htl2 : tau K d.vertices (End.leg v 2) = tau K d.vertices (End.leg v 0) := rfl
  have hχχ : χ * χ = 1 := chi_mul_self d.vertices S
  have hχ1 : chi K d.vertices (End.leg v 1, wi, End.cap c) = χ := by
    rw [hχ]
    unfold chi
    rw [hwi]
    rfl
  have hχ2 : chi K d.vertices (End.leg v 2, wo, End.cap d.caps) = χ := by
    rw [hχ]
    unfold chi
    rw [hwo]
    rfl
  have hm1 : chi K d.vertices (a₁, u₁ ++ wi, End.cap c) = chi K d.vertices x₁ * χ := by
    rw [← hχ1]
    exact chi_merge (K := K) d.vertices (x := x₁) (y := (End.leg v 1, wi, End.cap c)) rfl
  have hm2 : chi K d.vertices (a₂, u₂ ++ wo, End.cap d.caps) = chi K d.vertices x₂ * χ := by
    rw [← hχ2]
    exact chi_merge (K := K) d.vertices (x := x₂) (y := (End.leg v 2, wo, End.cap d.caps)) rfl
  -- the renumbering keeps the signs at the ends of the strands of the result
  have htau : ∀ s ∈ (a₂, u₂ ++ wo, End.cap d.caps) :: (a₁, u₁ ++ wi, End.cap c) :: R₂,
      tau K vs' (dRho v s.1) = tau K d.vertices s.1 ∧
        tau K vs' (dRho v s.2.2) = tau K d.vertices s.2.2 := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨tau_dRho d.vertices (hleg _ ha₂.1 ha₂.2.1 ha₂.2.2.1),
        tau_dRho d.vertices (hcapleg _)⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨tau_dRho d.vertices (hleg _ ha₁.1 ha₁.2.1 ha₁.2.2.1),
          tau_dRho d.vertices (hcapleg _)⟩
      · obtain ⟨-, b1, b2, b3, -, b5, b6, b7, -⟩ := hR₂ s hs
        exact ⟨tau_dRho d.vertices (hleg _ b1 b2 b3), tau_dRho d.vertices (hleg _ b5 b6 b7)⟩
  set L₂ : List Strand := (a₂, u₂ ++ wo, End.cap d.caps) :: (a₁, u₁ ++ wi, End.cap c) :: R₂
    with hL₂
  set T : Diagram Unit := Diagram.mk d.ends vs' (d.caps + 1) (L₂.map (smap (dRho v))) d.loops
    d.chords with hT
  rw [discUnzipWith_eq hd hS h1 h2 wi wo] at ht ⊢
  have hTv : T.Valid := ht
  constructor
  · -- the class
    unfold dCls
    rw [kAt_cls hd, kAt_cls hd, kAt_cls hd, strandAt_eq_some hd hS (Or.inl rfl),
      strandAt_eq_some hd h1 (Or.inr rfl), strandAt_eq_some hd h2 (Or.inr rfl)]
    simp only [Option.map_some]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · change (d.vertices.eraseIdx v).length = d.vertices.length - 1
      rw [List.length_eraseIdx, if_pos hvV]
    · change (((((a₂, u₂ ++ wo, End.cap d.caps) :: (a₁, u₁ ++ wi, End.cap c) :: R₂).map
        (smap (dRho v))).map (key K vs') : List _) : Multiset (End × K × End)) = _
      rw [List.map_map]
      have hk : ∀ s ∈ (a₂, u₂ ++ wo, End.cap d.caps) :: (a₁, u₁ ++ wi, End.cap c) :: R₂,
          (key K vs' ∘ smap (dRho v)) s = (kmap (dRho v) ∘ key K d.vertices) s :=
        fun s hs => key_smap (htau s hs).1 (htau s hs).2
      rw [List.map_congr_left hk, ← List.map_map, ← Multiset.map_coe]
      rw [List.map_cons, List.map_cons, ← Multiset.cons_coe, ← Multiset.cons_coe,
        keys_erase hx2R', keys_erase hx1R, keys_erase hS]
      have k1 : key K d.vertices (a₁, u₁ ++ wi, End.cap c) =
          ((key K d.vertices x₁).1, (key K d.vertices x₁).2.1 * (key K d.vertices S).2.1,
            End.cap c) := by
        unfold key
        rw [hm1]
      have k2 : key K d.vertices (a₂, u₂ ++ wo, End.cap d.caps) =
          ((key K d.vertices x₂).1, (key K d.vertices x₂).2.1 * (key K d.vertices S).2.1,
            End.cap d.caps) := by
        unfold key
        rw [hm2]
      rw [k1, k2]
      rfl
  · intro θ
    change Vc θ T = _
    set θ₀ := dPb v c d.caps χ θ with hθ₀
    have p1 : θ₀ (End.leg v 1) = (χ * (θ (End.cap c)).1, (θ (End.cap c)).2) := by
      rw [hθ₀]
      unfold dPb
      rw [if_pos rfl]
    have p2 : θ₀ (End.leg v 2) = (χ * (θ (End.cap d.caps)).1, (θ (End.cap d.caps)).2) := by
      rw [hθ₀]
      unfold dPb
      rw [if_neg l12.symm, if_pos rfl]
    have p0 : θ₀ (End.leg v 0) =
        (χ * ((θ (End.cap c)).1 + (θ (End.cap d.caps)).1) +
          (if (θ (End.cap d.caps)).2 = 0 then 0 else 1),
          (θ (End.cap c)).2 + (θ (End.cap d.caps)).2) := by
      rw [hθ₀]
      unfold dPb
      rw [if_neg l10.symm, if_neg l20.symm, if_pos rfl]
    have pc : θ₀ (End.cap c) = ((θ (End.cap c)).1 + (θ (End.cap d.caps)).1,
        (θ (End.cap c)).2 + (θ (End.cap d.caps)).2) := by
      rw [hθ₀]
      unfold dPb
      rw [if_neg (hcapleg c 1), if_neg (hcapleg c 2), if_neg (hcapleg c 0), if_pos rfl]
    have pe : ∀ e, e ≠ End.leg v 1 → e ≠ End.leg v 2 → e ≠ End.leg v 0 → e ≠ End.cap c →
        θ₀ e = θ (dRho v e) := by
      intro e e1 e2 e0 ec
      rw [hθ₀]
      unfold dPb
      rw [if_neg e1, if_neg e2, if_neg e0, if_neg ec]
    have n5' : End.leg v 0 ∉ d.strands.map (fun s => s.2.2) := n5
    have m1' : End.leg v 1 ∈ d.strands.map (fun s => s.2.2) := m1
    have m2' : End.leg v 2 ∈ d.strands.map (fun s => s.2.2) := m2
    by_cases hB : (θ (End.cap d.caps)).2 = 0
    swap
    · -- the second component does not vanish at the new cap: both sides are zero
      have hnk : ¬ (d.Valid ∧ CapL θ₀ d.caps ∧ d.loops = [] ∧
          KirL θ₀ d.vertices.length d.strands ∧ SFlow θ₀ d.vertices d.strands) := by
        rintro ⟨-, -, -, hk, -⟩
        have hkv : KirAt θ₀ d.strands v := hk v hvV
        unfold KirAt at hkv
        rw [Fin.sum_univ_three, if_neg n5', if_pos m1', if_pos m2', p0, p1, p2, if_neg hB] at hkv
        have h10 := congrArg Prod.fst hkv
        simp only [neg_smul, one_smul, Prod.fst_add, Prod.fst_neg, Prod.fst_zero] at h10
        have h10' : (1 : K) = 0 := by linear_combination -h10
        exact one_ne_zero h10'
      rw [Vc_of_not_capL (d := T) (fun h => hB (h d.caps (Nat.lt_succ_self _))), if_neg hnk,
        mul_zero]
    · have p0' : θ₀ (End.leg v 0) = θ₀ (End.leg v 1) + θ₀ (End.leg v 2) := by
        rw [p0, p1, p2, if_pos hB]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add]
          ring
        · simp only [Prod.snd_add]
      have hcap : CapL θ (d.caps + 1) ↔ CapL θ₀ d.caps := by
        constructor
        · intro H k hk
          by_cases hkc : k = c
          · rw [hkc, pc]
            change (θ (End.cap c)).2 + (θ (End.cap d.caps)).2 = 0
            rw [H c (by omega), hB, add_zero]
          · rw [pe _ (hcapleg k 1) (hcapleg k 2) (hcapleg k 0)
              (fun h => hkc (Sum.inr.inj (Sum.inr.inj h)))]
            exact H k (by omega)
        · intro H k hk
          by_cases hkn : k = d.caps
          · rw [hkn]
            exact hB
          · have hk' : k < d.caps := by omega
            by_cases hkc : k = c
            · have h := H c hc
              rw [pc] at h
              change (θ (End.cap c)).2 + (θ (End.cap d.caps)).2 = 0 at h
              rw [hB, add_zero] at h
              rw [hkc]
              exact h
            · have h := H k hk'
              rw [pe _ (hcapleg k 1) (hcapleg k 2) (hcapleg k 0)
                (fun h => hkc (Sum.inr.inj (Sum.inr.inj h)))] at h
              exact h
      have kv : KirAt θ₀ d.strands v := by
        unfold KirAt
        rw [Fin.sum_univ_three, if_neg n5', if_pos m1', if_pos m2', p0']
        simp only [neg_smul, one_smul]
        abel
      have hstopL : ∀ e, e ∈ L₂.map (fun s => s.2.2) ↔
          e = End.cap d.caps ∨ e = End.cap c ∨ e ∈ R₂.map (fun s => s.2.2) := by
        intro e
        simp only [hL₂, List.map_cons, List.mem_cons]
      have hkir : ∀ u, u ≠ v →
          (KirAt θ (L₂.map (smap (dRho v))) (shiftDown [v] u) ↔ KirAt θ₀ d.strands u) := by
        intro u huv
        refine kirAt_congr fun l => ⟨?_, ?_⟩
        · rw [stops_smap]
          constructor
          · intro h
            obtain ⟨e, he, hρ⟩ := List.mem_map.1 h
            rcases (hstopL e).1 he with rfl | rfl | he'
            · cases hρ
            · cases hρ
            · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he'
              obtain ⟨hsm, -, -, -, -, b5, b6, b7, -⟩ := hR₂ s hs
              rcases hse : s.2.2 with i | ⟨u'', l''⟩ | k
              · rw [hse] at hρ
                cases hρ
              · rw [hse] at hρ
                have hρ' : End.leg (shiftDown [v] u'') l'' = End.leg (shiftDown [v] u) l := hρ
                obtain ⟨e1, e2⟩ := leg_inj.1 hρ'
                have hu'' : u'' ≠ v := fun h => (hleg _ b5 b6 b7 l'') (by rw [hse, h]; rfl)
                have huu := shiftDown_one_inj e1 hu'' huv
                subst huu
                subst e2
                exact List.mem_map.2 ⟨s, hsm, hse⟩
              · rw [hse] at hρ
                cases hρ
          · intro h
            have h' : End.leg u l ∈ (S :: x₁ :: x₂ :: R₂).map (fun s => s.2.2) :=
              (hperm.map _).mem_iff.1 h
            simp only [List.map_cons, List.mem_cons] at h'
            rcases h' with h' | h' | h' | h'
            · exact absurd h' (leg_ne_cap _ _ _)
            · exact absurd (leg_inj.1 h').1 huv
            · exact absurd (leg_inj.1 h').1 huv
            · exact List.mem_map.2 ⟨End.leg u l, (hstopL _).2 (Or.inr (Or.inr h')), rfl⟩
        · change θ (dRho v (End.leg u l)) = θ₀ (End.leg u l)
          rw [pe _ (fun h => huv (leg_inj.1 h).1) (fun h => huv (leg_inj.1 h).1)
            (fun h => huv (leg_inj.1 h).1) (leg_ne_cap _ _ _)]
      have hlen : vs'.length = d.vertices.length - 1 := by
        rw [hvs', List.length_eraseIdx, if_pos hvV]
      have hkl : KirL θ vs'.length (L₂.map (smap (dRho v))) ↔
          KirL θ₀ d.vertices.length d.strands := by
        rw [hlen]
        constructor
        · intro H u hu
          by_cases huv : u = v
          · rw [huv]
            exact kv
          · exact (hkir u huv).1 (H _ (shiftDown_one_lt hvV hu huv))
        · intro H u' hu'
          obtain ⟨u, hu, huv, rfl⟩ := exists_shiftDown_one hvV hu'
          exact (hkir u huv).2 (H u hu)
      have hR' : SFlow (θ ∘ dRho v) d.vertices R₂ ↔ SFlow θ₀ d.vertices R₂ :=
        sflow_congr fun s hs => by
          obtain ⟨-, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hR₂ s hs
          exact ⟨(pe _ b2 b3 b1 b4).symm, (pe _ b6 b7 b5 b8).symm⟩
      have pa₁ : θ₀ a₁ = θ (dRho v a₁) := pe _ ha₁.2.1 ha₁.2.2.1 ha₁.1 ha₁.2.2.2
      have pa₂ : θ₀ a₂ = θ (dRho v a₂) := pe _ ha₂.2.1 ha₂.2.2.1 ha₂.1 ha₂.2.2.2
      have hS0 : (θ₀ (End.cap c)).1 = χ * (θ₀ (End.leg v 0)).1 ∧
          (θ₀ (End.cap c)).2 = (θ₀ (End.leg v 0)).2 := by
        rw [pc, p0, if_pos hB]
        refine ⟨?_, rfl⟩
        change (θ (End.cap c)).1 + (θ (End.cap d.caps)).1 =
          χ * (χ * ((θ (End.cap c)).1 + (θ (End.cap d.caps)).1) + 0)
        linear_combination (-((θ (End.cap c)).1 + (θ (End.cap d.caps)).1)) * hχχ
      have c1 : ((θ (End.cap c)).1 = chi K d.vertices (a₁, u₁ ++ wi, End.cap c) *
            (θ (dRho v a₁)).1 ∧ (θ (End.cap c)).2 = (θ (dRho v a₁)).2) ↔
          ((θ₀ (End.leg v 1)).1 = chi K d.vertices x₁ * (θ₀ a₁).1 ∧
            (θ₀ (End.leg v 1)).2 = (θ₀ a₁).2) := by
        rw [hm1, p1, pa₁]
        refine and_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
        · change χ * (θ (End.cap c)).1 = chi K d.vertices x₁ * (θ (dRho v a₁)).1
          linear_combination χ * h + chi K d.vertices x₁ * (θ (dRho v a₁)).1 * hχχ
        · change χ * (θ (End.cap c)).1 = chi K d.vertices x₁ * (θ (dRho v a₁)).1 at h
          linear_combination χ * h - (θ (End.cap c)).1 * hχχ
      have c2 : ((θ (End.cap d.caps)).1 = chi K d.vertices (a₂, u₂ ++ wo, End.cap d.caps) *
            (θ (dRho v a₂)).1 ∧ (θ (End.cap d.caps)).2 = (θ (dRho v a₂)).2) ↔
          ((θ₀ (End.leg v 2)).1 = chi K d.vertices x₂ * (θ₀ a₂).1 ∧
            (θ₀ (End.leg v 2)).2 = (θ₀ a₂).2) := by
        rw [hm2, p2, pa₂]
        refine and_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
        · change χ * (θ (End.cap d.caps)).1 = chi K d.vertices x₂ * (θ (dRho v a₂)).1
          linear_combination χ * h + chi K d.vertices x₂ * (θ (dRho v a₂)).1 * hχχ
        · change χ * (θ (End.cap d.caps)).1 = chi K d.vertices x₂ * (θ (dRho v a₂)).1 at h
          linear_combination χ * h - (θ (End.cap d.caps)).1 * hχχ
      have hfl : SFlow θ vs' (L₂.map (smap (dRho v))) ↔ SFlow θ₀ d.vertices d.strands := by
        rw [sflow_map htau, hL₂, sflow_cons, sflow_cons, SFlow.perm hperm, sflow_cons,
          sflow_cons, sflow_cons, hR']
        exact ⟨fun h => ⟨hS0, c1.1 h.2.1, c2.1 h.1, h.2.2⟩,
          fun h => ⟨c2.2 h.2.2.1, c1.2 h.2.1, h.2.2.2⟩⟩
      have hwt : SFlow θ₀ d.vertices d.strands → SWt θ vs' (L₂.map (smap (dRho v))) =
          wordWt ((θ₀ (End.leg v 1)).1 * tau K d.vertices (End.leg v 1))
              (θ₀ (End.leg v 1)).2 wi *
            wordWt ((θ₀ (End.leg v 2)).1 * tau K d.vertices (End.leg v 2))
              (θ₀ (End.leg v 2)).2 wo *
            SWt θ₀ d.vertices (d.strands.erase S) := by
        intro hf
        rw [SFlow.perm hperm, sflow_cons, sflow_cons, sflow_cons] at hf
        obtain ⟨-, f1, f2, -⟩ := hf
        have g1 : (-1) ^ wenCount u₁ * ((θ (dRho v a₁)).1 * tau K d.vertices a₁) =
            (θ₀ (End.leg v 1)).1 * tau K d.vertices (End.leg v 1) := by
          rw [f1.1, pa₁]
          change _ = tau K d.vertices a₁ * (-1) ^ wenCount u₁ * tau K d.vertices (End.leg v 1) *
            (θ (dRho v a₁)).1 * tau K d.vertices (End.leg v 1)
          have h := tau_mul_self (K := K) d.vertices (End.leg v 1)
          linear_combination
            (-(tau K d.vertices a₁ * (-1) ^ wenCount u₁ * (θ (dRho v a₁)).1)) * h
        have g2 : (-1) ^ wenCount u₂ * ((θ (dRho v a₂)).1 * tau K d.vertices a₂) =
            (θ₀ (End.leg v 2)).1 * tau K d.vertices (End.leg v 2) := by
          rw [f2.1, pa₂]
          change _ = tau K d.vertices a₂ * (-1) ^ wenCount u₂ * tau K d.vertices (End.leg v 2) *
            (θ (dRho v a₂)).1 * tau K d.vertices (End.leg v 2)
          have h := tau_mul_self (K := K) d.vertices (End.leg v 2)
          linear_combination
            (-(tau K d.vertices a₂ * (-1) ^ wenCount u₂ * (θ (dRho v a₂)).1)) * h
        have g3 : (θ (dRho v a₁)).2 = (θ₀ (End.leg v 1)).2 := by rw [f1.2, pa₁]
        have g4 : (θ (dRho v a₂)).2 = (θ₀ (End.leg v 2)).2 := by rw [f2.2, pa₂]
        rw [swt_map (fun s hs => (htau s hs).1), hL₂, swt_cons, swt_cons,
          SWt.perm _ _ hpermR, swt_cons, swt_cons,
          swt_congr (θ := θ ∘ dRho v) (θ' := θ₀) (L := R₂) (fun s hs => by
            obtain ⟨-, b1, b2, b3, b4, -⟩ := hR₂ s hs
            exact (pe _ b2 b3 b1 b4).symm)]
        change wordWt ((θ (dRho v a₂)).1 * tau K d.vertices a₂) (θ (dRho v a₂)).2 (u₂ ++ wo) *
            (wordWt ((θ (dRho v a₁)).1 * tau K d.vertices a₁) (θ (dRho v a₁)).2 (u₁ ++ wi) *
              SWt θ₀ d.vertices R₂) =
          wordWt ((θ₀ (End.leg v 1)).1 * tau K d.vertices (End.leg v 1))
              (θ₀ (End.leg v 1)).2 wi *
            wordWt ((θ₀ (End.leg v 2)).1 * tau K d.vertices (End.leg v 2))
              (θ₀ (End.leg v 2)).2 wo *
            (wordWt ((θ₀ a₁).1 * tau K d.vertices a₁) (θ₀ a₁).2 u₁ *
              (wordWt ((θ₀ a₂).1 * tau K d.vertices a₂) (θ₀ a₂).2 u₂ * SWt θ₀ d.vertices R₂))
        rw [wordWt_append, wordWt_append, g1, g2, g3, g4, pa₁, pa₂, g3, g4]
        ring
      have hcond : (T.Valid ∧ CapL θ T.caps ∧ T.loops = [] ∧
          KirL θ T.vertices.length T.strands ∧ SFlow θ T.vertices T.strands) ↔
          (d.Valid ∧ CapL θ₀ d.caps ∧ d.loops = [] ∧ KirL θ₀ d.vertices.length d.strands ∧
            SFlow θ₀ d.vertices d.strands) :=
        and_congr (iff_of_true hTv hd) (and_congr hcap (and_congr Iff.rfl (and_congr hkl hfl)))
      unfold Vc
      by_cases hcd : d.Valid ∧ CapL θ₀ d.caps ∧ d.loops = [] ∧
          KirL θ₀ d.vertices.length d.strands ∧ SFlow θ₀ d.vertices d.strands
      · rw [if_pos (hcond.2 hcd), if_pos hcd]
        exact hwt hcd.2.2.2.2
      · rw [if_neg (fun h => hcd (hcond.1 h)), if_neg hcd, mul_zero]

/-- The unzip, from the stem of a vertex, of a capped edge that can be unzipped. -/
theorem unzipFrom_of_discUnzippable {d : Diagram Unit} {v c : ℕ} (hu : DiscUnzippable v c d)
    {w : List Mark} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) :
    ArrowOp.unzipFrom v d =
      (ArrowOp.splitWord w).map fun q => (1, discUnzipWith v c q.1 q.2 d) := by
  unfold ArrowOp.unzipFrom
  rw [hs]
  change (if DiscUnzippable v c d then _ else _) = _
  rw [if_pos hu]

/-- The unzip of a capped edge that can be unzipped, at the stem where it starts. -/
theorem unzip_of_discUnzippable {d : Diagram Unit} {v c : ℕ} (hu : DiscUnzippable v c d)
    {w : List Mark} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) :
    ArrowOp.unzip (End.leg v 0) d =
      (ArrowOp.splitWord w).map fun q => (1, discUnzipWith v c q.1 q.2 d) := by
  change (if (0 : Leg) = 0 then
    (match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
    | some _, _ => ArrowOp.unzipFrom v d
    | none, some (End.leg v' l', _, _) =>
      if l' = 0 then ArrowOp.unzipFrom v' d else [(1, d)]
    | none, some (End.cap c, _, _) =>
      if DiscUnzippable v c
          (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2)) then
        (ArrowOp.unzipFrom v
          (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
            (End.leg v 2))).map
          fun t => (t.1, (t.2.switch id (End.cap c)).switch id (End.cap d.caps))
      else [(1, d)]
    | _, _ => [(1, d)]) else [(1, d)]) = _
  rw [if_pos rfl, hs]
  exact unzipFrom_of_discUnzippable hu hs

/-- The strands that stop at the inner and the outer leg of a vertex whose capped stem can be
unzipped. -/
theorem exists_strands_of_discUnzippable {d : Diagram Unit} {v c : ℕ}
    (hu : DiscUnzippable v c d) :
    ∃ (a₁ a₂ : End) (u₁ u₂ : List Mark), (a₁, u₁, End.leg v 1) ∈ d.strands ∧
      (a₂, u₂, End.leg v 2) ∈ d.strands := by
  obtain ⟨ho1, ho2, -⟩ := hu
  obtain ⟨⟨a₁, u₁, b₁⟩, hx1, e1⟩ := List.mem_map.1 (isOut_iff.1 ho1)
  obtain ⟨⟨a₂, u₂, b₂⟩, hx2, e2⟩ := List.mem_map.1 (isOut_iff.1 ho2)
  have e1' : b₁ = End.leg v 1 := e1
  have e2' : b₂ = End.leg v 2 := e2
  subst e1' e2'
  exact ⟨a₁, a₂, u₁, u₂, hx1, hx2⟩

open Classical in
/-- The weights of the terms of the unzip of a capped edge of a valid diagram, added over all
ways to distribute the arrow ends of the edge between its two copies, give the weight of the
diagram for the pullback of the pair of functions. -/
theorem discUnzip_sum {d : Diagram Unit} (hd : d.Valid) {v c : ℕ} (hu : DiscUnzippable v c d)
    {w : List Mark} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (θ : End → K × K) :
    ((ArrowOp.splitWord w).map fun q => Vc θ (discUnzipWith v c q.1 q.2 d)).sum =
      Vc (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ) d := by
  obtain ⟨a₁, a₂, u₁, u₂, h1, h2⟩ := exists_strands_of_discUnzippable hu
  have hS := (strandFrom_some hs).1
  have hterm : ∀ q ∈ ArrowOp.splitWord w, Vc θ (discUnzipWith v c q.1 q.2 d) =
      wordWt ((dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ
            (End.leg v 1)).1 * tau K d.vertices (End.leg v 1))
          (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ (End.leg v 1)).2
          q.1 *
        wordWt ((dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ
            (End.leg v 2)).1 * tau K d.vertices (End.leg v 2))
          (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ (End.leg v 2)).2
          q.2 *
        (if d.Valid ∧
            CapL (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ) d.caps ∧
            d.loops = [] ∧
            KirL (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ)
              d.vertices.length d.strands ∧
            SFlow (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ)
              d.vertices d.strands then
          SWt (dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ) d.vertices
            (d.strands.erase (End.leg v 0, w, End.cap c))
        else 0) := by
    intro q hq
    have hv : (discUnzipWith v c q.1 q.2 d).Valid :=
      ArrowOp.valid_of_mem_unzipFrom hd v (by
        rw [unzipFrom_of_discUnzippable hu hs]
        exact List.mem_map.2 ⟨q, hq, rfl⟩ :
        ((1 : ℤ), discUnzipWith v c q.1 q.2 d) ∈ ArrowOp.unzipFrom v d)
    exact (discUnzip_spec (K := K) hd hS h1 h2 (wenCount_of_mem_splitWord hq).1
      (wenCount_of_mem_splitWord hq).2 hv).2 θ
  rw [List.map_congr_left hterm, List.sum_map_mul_right, sum_splitWord, Vc_strand hS]
  generalize dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ = θ₀
  by_cases hcd : d.Valid ∧ CapL θ₀ d.caps ∧ d.loops = [] ∧
      KirL θ₀ d.vertices.length d.strands ∧ SFlow θ₀ d.vertices d.strands
  · rw [if_pos hcd]
    have m1 : End.leg v 1 ∈ d.strands.map (fun s => s.2.2) := List.mem_map.2 ⟨_, h1, rfl⟩
    have m2 : End.leg v 2 ∈ d.strands.map (fun s => s.2.2) := List.mem_map.2 ⟨_, h2, rfl⟩
    have m5 : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hS, rfl⟩
    have n5 : End.leg v 0 ∉ d.strands.map (fun s => s.2.2) := not_mem_stops_of_mem_starts hd m5
    have hvV : v < d.vertices.length :=
      lt_of_leg_mem_skeletonEnds ((hd.1.mem_iff).1 (mem_strandEnds_of_mem_starts m5))
    have hkv : KirAt θ₀ d.strands v := hcd.2.2.2.1 v hvV
    unfold KirAt at hkv
    rw [Fin.sum_univ_three, if_neg n5, if_pos m1, if_pos m2] at hkv
    simp only [neg_smul, one_smul] at hkv
    have h0 : θ₀ (End.leg v 0) = θ₀ (End.leg v 1) + θ₀ (End.leg v 2) := by
      have : θ₀ (End.leg v 1) + θ₀ (End.leg v 2) - θ₀ (End.leg v 0) = 0 := by
        rw [← hkv]
        abel
      exact (sub_eq_zero.1 this).symm
    congr 2
    · change _ = (θ₀ (End.leg v 0)).1 * tau K d.vertices (End.leg v 0)
      rw [h0]
      simp only [Prod.fst_add, tau_leg]
      ring
    · change _ = (θ₀ (End.leg v 0)).2
      rw [h0]
      rfl
  · rw [if_neg hcd, mul_zero, mul_zero]

/-- The strands at the cap of an unzipped capped edge and at the new cap carry together the
arrow ends of the edge and of the two strands that stopped at the vertex. -/
theorem aAt_discUnzipWith {d : Diagram Unit} (hd : d.Valid) {v c : ℕ}
    (hu : DiscUnzippable v c d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    {q : List Mark × List Mark} (hq : q ∈ ArrowOp.splitWord w) :
    aAt (End.cap c) (discUnzipWith v c q.1 q.2 d) +
        aAt (End.cap d.caps) (discUnzipWith v c q.1 q.2 d) =
      aAt (End.leg v 0) d + aAt (End.leg v 1) d + aAt (End.leg v 2) d := by
  obtain ⟨a₁, a₂, u₁, u₂, h1, h2⟩ := exists_strands_of_discUnzippable hu
  have hS := (strandFrom_some hs).1
  have hv : (discUnzipWith v c q.1 q.2 d).Valid :=
    ArrowOp.valid_of_mem_unzipFrom hd v (by
      rw [unzipFrom_of_discUnzippable hu hs]
      exact List.mem_map.2 ⟨q, hq, rfl⟩ :
      ((1 : ℤ), discUnzipWith v c q.1 q.2 d) ∈ ArrowOp.unzipFrom v d)
  rw [discUnzipWith_eq hd hS h1 h2 q.1 q.2] at hv ⊢
  have hc1 := strandAt_eq_some hv (x := smap (dRho v) (a₁, u₁ ++ q.1, End.cap c))
    (ε := End.cap c) (List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
    (Or.inr rfl)
  have hc2 := strandAt_eq_some hv (x := smap (dRho v) (a₂, u₂ ++ q.2, End.cap d.caps))
    (ε := End.cap d.caps) (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩) (Or.inr rfl)
  unfold aAt
  rw [hc1, hc2, strandAt_eq_some hd hS (Or.inl rfl), strandAt_eq_some hd h1 (Or.inr rfl),
    strandAt_eq_some hd h2 (Or.inr rfl)]
  change ((u₁ ++ q.1).length - wenCount (u₁ ++ q.1)) +
    ((u₂ ++ q.2).length - wenCount (u₂ ++ q.2)) =
    (w.length - wenCount w) + (u₁.length - wenCount u₁) + (u₂.length - wenCount u₂)
  rw [List.length_append, List.length_append, wenCount_append, wenCount_append]
  have := arrows_of_mem_splitWord hq
  have b1 := wenCount_le_length u₁
  have b2 := wenCount_le_length u₂
  have b3 := wenCount_le_length q.1
  have b4 := wenCount_le_length q.2
  omega

/-! ### The three edges at a vertex reversed -/

/-- The diagram with the three edges at the vertex `v` reversed. -/
def sw3 (v : ℕ) (d : Diagram Unit) : Diagram Unit :=
  ((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2)

/-- Reversing the three edges at a vertex of a valid diagram gives a valid diagram. -/
theorem valid_sw3 {d : Diagram Unit} (hd : d.Valid) (v : ℕ) : (sw3 v d).Valid :=
  (valid_switch _ _ _).2 ((valid_switch _ _ _).2 ((valid_switch _ _ _).2 hd))

/-- Reversing the three edges at a vertex keeps the number of caps. -/
theorem caps_sw3 (v : ℕ) (d : Diagram Unit) : (sw3 v d).caps = d.caps := by
  unfold sw3
  rw [caps_switch, caps_switch, caps_switch]

/-- The class of a diagram with the three edges at the vertex `v` reversed, from the class of
the diagram. -/
noncomputable def kSw3 (v : ℕ) (C : Cls K) : Cls K :=
  kSw (End.leg v 2) (kSw (End.leg v 1) (kSw (End.leg v 0) C))

/-- The class of a valid diagram with the three edges at a vertex reversed. -/
theorem cls_sw3 {d : Diagram Unit} (hd : d.Valid) (v : ℕ) :
    cls K (sw3 v d) = kSw3 v (cls K d) := by
  have h1 : (d.switch id (End.leg v 0)).Valid := (valid_switch _ _ _).2 hd
  have h2 : ((d.switch id (End.leg v 0)).switch id (End.leg v 1)).Valid :=
    (valid_switch _ _ _).2 h1
  unfold sw3 kSw3
  rw [cls_switch h2, cls_switch h1, cls_switch hd]

/-- Reversing the three edges at a vertex of a valid diagram does not change the number of
arrow ends on the strand at any end. -/
theorem aAt_sw3 {d : Diagram Unit} (hd : d.Valid) (v : ℕ) (ε : End) :
    aAt ε (sw3 v d) = aAt ε d := by
  have h1 : (d.switch id (End.leg v 0)).Valid := (valid_switch _ _ _).2 hd
  have h2 : ((d.switch id (End.leg v 0)).switch id (End.leg v 1)).Valid :=
    (valid_switch _ _ _).2 h1
  unfold sw3
  rw [aAt_switch h2, aAt_switch h1, aAt_switch hd]

/-- The pair of functions that the reversal of the three edges at the vertex `v` pulls `θ`
back to, from the class of the diagram. -/
noncomputable def sw3Pb (v : ℕ) (C : Cls K) (θ : End → K × K) : End → K × K :=
  swPbOf (End.leg v 0) C (swPbOf (End.leg v 1) (kSw (End.leg v 0) C)
    (swPbOf (End.leg v 2) (kSw (End.leg v 1) (kSw (End.leg v 0) C)) θ))

/-- The weight of a valid diagram with the three edges at a vertex reversed: up to the sign
`-1` for every arrow end on these edges, a weight of the diagram. -/
theorem Vc_sw3 {d : Diagram Unit} (hd : d.Valid) (v : ℕ) (θ : End → K × K) :
    Vc θ (sw3 v d) =
      (-1) ^ (aAt (End.leg v 0) d + aAt (End.leg v 1) d + aAt (End.leg v 2) d) *
        Vc (sw3Pb v (cls K d) θ) d := by
  have h1 : (d.switch id (End.leg v 0)).Valid := (valid_switch _ _ _).2 hd
  have h2 : ((d.switch id (End.leg v 0)).switch id (End.leg v 1)).Valid :=
    (valid_switch _ _ _).2 h1
  unfold sw3 sw3Pb
  rw [Vc_switch h2, Vc_switch h1, Vc_switch hd, cls_switch h1, cls_switch hd,
    aAt_switch h1, aAt_switch hd, aAt_switch hd, pow_add, pow_add]
  ring

/-! ### The cases of the unzip, class by class -/

/-- The condition for the unzip of the capped edge from the stem of the vertex `v` to the cap
`c`, read off the keys of the strands. -/
def kDisc (v c : ℕ) (M : Multiset (End × K × End)) : Prop :=
  (∃ k ∈ M, k.2.2 = End.leg v 1) ∧ (∃ k ∈ M, k.2.2 = End.leg v 2) ∧
    ∃ k ∈ M, k.1 = End.leg v 0 ∧ k.2.2 = End.cap c

/-- Whether a capped edge of a valid diagram can be unzipped is seen by the keys of the
strands. -/
theorem discUnzippable_iff {d : Diagram Unit} (hd : d.Valid) (v c : ℕ) :
    DiscUnzippable v c d ↔ kDisc v c (cls K d).2.2.2 := by
  have hsep := sep2_of_valid hd
  have hstop : ∀ e : End, (∃ k ∈ (cls K d).2.2.2, k.2.2 = e) ↔ e ∈ d.stops := by
    intro e
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hk)
      exact List.mem_map.2 ⟨s, hs, rfl⟩
    · intro h
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      exact ⟨_, Multiset.mem_coe.2 (List.mem_map.2 ⟨s, hs, rfl⟩), rfl⟩
  unfold DiscUnzippable kDisc
  rw [hstop, hstop, isOut_iff, isOut_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨key K d.vertices (End.leg v 0, w, End.cap c),
      Multiset.mem_coe.2 (List.mem_map.2 ⟨_, (strandFrom_some hw).1, rfl⟩), rfl, rfl⟩
  · rintro ⟨k, hk, h1, h2⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hk)
    obtain ⟨s1, w, s2⟩ := s
    have e1 : s1 = End.leg v 0 := h1
    have e2 : s2 = End.cap c := h2
    subst e1 e2
    exact ⟨w, strandFrom_eq_some hsep hs rfl⟩

open Classical in
/-- The vertex and the cap of the capped edge that is unzipped from the stem `ε`, if any, read
off the keys of the strands. -/
noncomputable def kDiscPair (ε : End) (M : Multiset (End × K × End)) : Option (ℕ × ℕ) :=
  if h : ∃ p : ℕ × ℕ, ε = End.leg p.1 0 ∧ kDisc p.1 p.2 M then some (Classical.choose h)
  else none

omit [Field K] in
/-- The vertex and the cap read off at the end `ε` satisfy the condition for the unzip of a
capped edge, and `ε` is the stem of the vertex. -/
theorem kDiscPair_some {ε : End} {M : Multiset (End × K × End)} {p : ℕ × ℕ}
    (h : kDiscPair ε M = some p) : ε = End.leg p.1 0 ∧ kDisc p.1 p.2 M := by
  unfold kDiscPair at h
  split_ifs at h with h'
  have := Classical.choose_spec h'
  rwa [Option.some.inj h] at this

omit [Field K] in
/-- If no vertex and cap are read off at the end `ε`, no capped edge is unzipped from the stem
`ε`. -/
theorem kDiscPair_none {ε : End} {M : Multiset (End × K × End)} (h : kDiscPair ε M = none)
    (v c : ℕ) (hε : ε = End.leg v 0) : ¬ kDisc v c M := by
  unfold kDiscPair at h
  split_ifs at h with h'
  exact fun hk => h' ⟨(v, c), hε, hk⟩

/-- The condition for the unzip of the capped edge from the cap `c` to the stem of the vertex
`v`, read off the class of the diagram: the edge can be unzipped once the three edges at `v`
are reversed. -/
def kDisc2 (v c : ℕ) (C : Cls K) : Prop :=
  (∃ k ∈ C.2.2.2, k.1 = End.cap c ∧ k.2.2 = End.leg v 0) ∧ kDisc v c (kSw3 v C).2.2.2

open Classical in
/-- The vertex and the cap of the capped edge that is unzipped at the stem `ε` where it
stops, if any, read off the class of the diagram. -/
noncomputable def kDisc2Pair (ε : End) (C : Cls K) : Option (ℕ × ℕ) :=
  if h : ∃ p : ℕ × ℕ, ε = End.leg p.1 0 ∧ kDisc2 p.1 p.2 C then some (Classical.choose h)
  else none

/-- The vertex and the cap read off at the end `ε` satisfy the condition for the unzip of a
capped edge that stops at the stem `ε`. -/
theorem kDisc2Pair_some {ε : End} {C : Cls K} {p : ℕ × ℕ}
    (h : kDisc2Pair ε C = some p) : ε = End.leg p.1 0 ∧ kDisc2 p.1 p.2 C := by
  unfold kDisc2Pair at h
  split_ifs at h with h'
  have := Classical.choose_spec h'
  rwa [Option.some.inj h] at this

/-- If no vertex and cap are read off at the end `ε`, no capped edge that stops at the stem
`ε` is unzipped. -/
theorem kDisc2Pair_none {ε : End} {C : Cls K} (h : kDisc2Pair ε C = none)
    (v c : ℕ) (hε : ε = End.leg v 0) : ¬ kDisc2 v c C := by
  unfold kDisc2Pair at h
  split_ifs at h with h'
  exact fun hk => h' ⟨(v, c), hε, hk⟩

/-- The unzip of a capped edge at the stem where it stops: the three edges at the vertex are
reversed, the edge is unzipped from the stem, and the two new capped edges are reversed. -/
theorem unzip_of_discUnzippable_sw3 {d : Diagram Unit} (hd : d.Valid) {v c : ℕ} {w : List Mark}
    (hS : (End.cap c, w, End.leg v 0) ∈ d.strands) (hu : DiscUnzippable v c (sw3 v d))
    {w' : List Mark}
    (hs' : (sw3 v d).strandFrom (End.leg v 0) = some (End.leg v 0, w', End.cap c)) :
    ArrowOp.unzip (End.leg v 0) d = (ArrowOp.splitWord w').map fun q =>
      (1, ((discUnzipWith v c q.1 q.2 (sw3 v d)).switch id (End.cap c)).switch id
        (End.cap d.caps)) := by
  have hfrom : d.strandFrom (End.leg v 0) = none := by
    cases h : d.strandFrom (End.leg v 0) with
    | none => rfl
    | some x =>
      obtain ⟨hx, hx1⟩ := strandFrom_some h
      exact absurd hx1 (start_ne_stop_of_valid hd hx hS)
  have hinto : d.strandInto (End.leg v 0) = some (End.cap c, w, End.leg v 0) :=
    strandInto_eq_some (sep2_of_valid hd) hS rfl
  change (if (0 : Leg) = 0 then
    (match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
    | some _, _ => ArrowOp.unzipFrom v d
    | none, some (End.leg v' l', _, _) =>
      if l' = 0 then ArrowOp.unzipFrom v' d else [(1, d)]
    | none, some (End.cap c, _, _) =>
      if DiscUnzippable v c
          (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2)) then
        (ArrowOp.unzipFrom v
          (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
            (End.leg v 2))).map
          fun t => (t.1, (t.2.switch id (End.cap c)).switch id (End.cap d.caps))
      else [(1, d)]
    | _, _ => [(1, d)]) else [(1, d)]) = _
  rw [if_pos rfl, hfrom, hinto]
  change (if DiscUnzippable v c (sw3 v d) then
    (ArrowOp.unzipFrom v (sw3 v d)).map
      fun t => (t.1, (t.2.switch id (End.cap c)).switch id (End.cap d.caps))
    else [(1, d)]) = _
  rw [if_pos hu, unzipFrom_of_discUnzippable hu hs', List.map_map]
  rfl

/-! ### The unzip preserves the subspace -/

open Classical in
/-- The unzip at the end `ε`, on the valid diagrams whose class satisfies `P`. -/
noncomputable def unzipOn (K : Type*) [Field K] (ε : End) (P : Cls K → Prop) :
    (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K) :=
  termLin K fun d => if d.Valid ∧ P (cls K d) then ArrowOp.unzip ε d else []

open Classical in
/-- The case in which the unzip of an edge between two vertices is not considered or has
terms of weight zero, from the class of the diagram: no such edge is unzipped, or a closed
component appears. -/
def uZ (ε : End) (c : Cls K) : Prop :=
  kPair ε c.2.2.2 = none ∨ ∃ p, kPair ε c.2.2.2 = some p ∧
    kfuseAll (uEs p.1 p.2) (uM0 p.1 p.2 c.2.2.2) = none

open Classical in
/-- The class of the terms of the unzip of an edge between two vertices, from the class of
the diagram. -/
noncomputable def uCls (ε : End) (c : Cls K) : Cls K :=
  match kPair ε c.2.2.2 with
  | some p => (c.1, c.2.1 - 2, c.2.2.1,
      ((kfuseAll (uEs p.1 p.2) (uM0 p.1 p.2 c.2.2.2)).getD 0).map (kmap (uRho p.1 p.2)))
  | none => c

/-- The pair of functions that the unzip of an edge between two vertices pulls `θ` back to,
from the class of the diagram. -/
noncomputable def uPbOf (ε : End) (c : Cls K) (θ : End → K × K) : End → K × K :=
  match kPair ε c.2.2.2 with
  | some p => uPb p.1 p.2 c.2.2.2 θ
  | none => θ

open Classical in
/-- Outside characteristic two, the unzip of the edges between two vertices preserves the
subspace. -/
theorem unzipOn_edge_mem (h2 : (2 : K) ≠ 0) (ε : End) {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) :
    unzipOn K ε (fun C => kPair ε C.2.2.2 ≠ none) x ∈ Nc K := by
  unfold unzipOn
  refine transfer_terms (termLin K _) _
    (fun d => termLin_single _ d) (fun d hd => if_neg (fun h => hd h.1))
    (fun d => uZ ε (cls K d)) (fun d => uCls ε (cls K d)) (fun θ d => uPbOf ε (cls K d) θ)
    ?_ ?_ ?_ ?_ hx
  · intro d hd hz t ht
    have hne : kPair ε (cls K d).2.2.2 ≠ none := fun h => hz (Or.inl h)
    rw [if_pos ⟨hd, hne⟩] at ht
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨hu, w, hw, hterms⟩ := unzip_of_kPair h2 hd hp
    rw [hterms] at ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
    have hv : (edgeUnzipWith p.1 p.2 q.1 q.2 d).Valid :=
      ArrowOp.valid_of_mem_unzip hd ε (by rw [hterms]; exact List.mem_map.2 ⟨q, hq, rfl⟩)
    obtain ⟨-, hspec⟩ := edgeUnzip_spec (K := K) hd hu hw (wenCount_of_mem_splitWord hq).1
      (wenCount_of_mem_splitWord hq).2 hv rfl
    have hsome : kfuseAll (uEs p.1 p.2) (uM0 p.1 p.2 ((d.strands.map (key K d.vertices) :
        List _) : Multiset (End × K × End))) ≠ none :=
      fun hn => hz (Or.inr ⟨p, hp, hn⟩)
    obtain ⟨M', hM'⟩ := Option.ne_none_iff_exists'.1 hsome
    rw [(hspec M' hM').1]
    unfold uCls
    rw [hp]
    rw [show (cls K d).2.2.2 = ((d.strands.map (key K d.vertices) : List _) :
      Multiset (End × K × End)) from rfl]
    simp only [hM', Option.getD_some]
    rfl
  · intro θ d hd hz
    have hne : kPair ε (cls K d).2.2.2 ≠ none := fun h => hz (Or.inl h)
    rw [if_pos ⟨hd, hne⟩]
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨hu, w, hw, hterms⟩ := unzip_of_kPair h2 hd hp
    have hsome : kfuseAll (uEs p.1 p.2) (uM0 p.1 p.2 ((d.strands.map (key K d.vertices) :
        List _) : Multiset (End × K × End))) ≠ none :=
      fun hn => hz (Or.inr ⟨p, hp, hn⟩)
    obtain ⟨M', hM'⟩ := Option.ne_none_iff_exists'.1 hsome
    have hpb : uPbOf ε (cls K d) θ = uPb p.1 p.2 ((d.strands.map (key K d.vertices) :
        List _) : Multiset (End × K × End)) θ := by
      unfold uPbOf
      rw [hp]
      rfl
    rw [hpb, hterms, List.map_map]
    have hsm : (End.leg p.1 0, w, End.leg p.2 0) ∈ d.strands := (strandFrom_some hw).1
    rw [Vc_strand hsm, uPb_leg_zero hu.1]
    have hterm : ∀ q ∈ ArrowOp.splitWord w,
        ((fun t : ℤ × Diagram Unit => (t.1 : K) * Vc θ t.2) ∘
          fun q : List Mark × List Mark => ((1 : ℤ), edgeUnzipWith p.1 p.2 q.1 q.2 d)) q =
        wordWt ((uPb p.1 p.2 ((d.strands.map (key K d.vertices) : List _) :
            Multiset (End × K × End)) θ (End.leg p.1 1)).1 * tau K d.vertices (End.leg p.1 1))
            (uPb p.1 p.2 ((d.strands.map (key K d.vertices) : List _) :
              Multiset (End × K × End)) θ (End.leg p.1 1)).2 q.1 *
          wordWt ((uPb p.1 p.2 ((d.strands.map (key K d.vertices) : List _) :
            Multiset (End × K × End)) θ (End.leg p.1 2)).1 * tau K d.vertices (End.leg p.1 2))
            (uPb p.1 p.2 ((d.strands.map (key K d.vertices) : List _) :
              Multiset (End × K × End)) θ (End.leg p.1 2)).2 q.2 *
          (if d.Valid ∧ CapL (uPb p.1 p.2 ((d.strands.map (key K d.vertices) : List _) :
                Multiset (End × K × End)) θ) d.caps ∧ d.loops = [] ∧
              KirL (uPb p.1 p.2 ((d.strands.map (key K d.vertices) : List _) :
                Multiset (End × K × End)) θ) d.vertices.length d.strands ∧
              SFlow (uPb p.1 p.2 ((d.strands.map (key K d.vertices) : List _) :
                Multiset (End × K × End)) θ) d.vertices d.strands then
            SWt (uPb p.1 p.2 ((d.strands.map (key K d.vertices) : List _) :
              Multiset (End × K × End)) θ) d.vertices
              (d.strands.erase (End.leg p.1 0, w, End.leg p.2 0)) else 0) := by
      intro q hq
      have hv : (edgeUnzipWith p.1 p.2 q.1 q.2 d).Valid :=
        ArrowOp.valid_of_mem_unzip hd ε (by rw [hterms]; exact List.mem_map.2 ⟨q, hq, rfl⟩)
      obtain ⟨-, hspec⟩ := edgeUnzip_spec (K := K) hd hu hw (wenCount_of_mem_splitWord hq).1
        (wenCount_of_mem_splitWord hq).2 hv rfl
      simp only [Function.comp_apply, Int.cast_one, one_mul]
      exact (hspec M' hM').2 θ
    rw [List.map_congr_left hterm, List.sum_map_mul_right, sum_splitWord]
    congr 2
    simp only [Prod.fst_add, tau_leg]
    ring
  · intro θ d hd hz t ht
    rcases hz with hnone | ⟨p, hp, hnone⟩
    · rw [if_neg (fun h => h.2 hnone)] at ht
      exact absurd ht List.not_mem_nil
    · have hne : kPair ε (cls K d).2.2.2 ≠ none := by
        rw [hp]
        exact Option.some_ne_none p
      rw [if_pos ⟨hd, hne⟩] at ht
      obtain ⟨hu, w, hw, hterms⟩ := unzip_of_kPair h2 hd hp
      rw [hterms] at ht
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
      have hv : (edgeUnzipWith p.1 p.2 q.1 q.2 d).Valid :=
        ArrowOp.valid_of_mem_unzip hd ε (by rw [hterms]; exact List.mem_map.2 ⟨q, hq, rfl⟩)
      obtain ⟨hloop, -⟩ := edgeUnzip_spec (K := K) hd hu hw (wenCount_of_mem_splitWord hq).1
        (wenCount_of_mem_splitWord hq).2 hv rfl
      exact Vc_of_loops θ (hloop hnone)
  · intro d d' _ _ hc
    rw [hc]
    exact ⟨Iff.rfl, fun _ => ⟨rfl, fun θ => rfl⟩⟩

/-- The pair of functions that the unzip of the capped edge from the stem of the vertex `v`
to the cap `c` pulls `θ` back to, from the class of the diagram. -/
noncomputable def dPbOf (v c : ℕ) (C : Cls K) (θ : End → K × K) : End → K × K :=
  match kAt (End.leg v 0) C.2.2.2 with
  | some kS => dPb v c C.2.2.1 kS.2.1 θ
  | none => θ

/-- The pair of functions of the unzip of a capped edge of a valid diagram. -/
theorem dPbOf_cls {d : Diagram Unit} (hd : d.Valid) {v c : ℕ} {w : List Mark}
    (hS : (End.leg v 0, w, End.cap c) ∈ d.strands) (θ : End → K × K) :
    dPbOf v c (cls K d) θ =
      dPb v c d.caps (chi K d.vertices (End.leg v 0, w, End.cap c)) θ := by
  unfold dPbOf
  rw [kAt_cls hd, strandAt_eq_some hd hS (Or.inl rfl)]
  rfl

/-- The class of the terms of the unzip of a capped edge from the stem `ε`, from the class of
the diagram. -/
noncomputable def uDCls (ε : End) (C : Cls K) : Cls K :=
  match kDiscPair ε C.2.2.2 with
  | some p => dCls p.1 p.2 C
  | none => C

/-- The pair of functions that the unzip of a capped edge from the stem `ε` pulls `θ` back
to, from the class of the diagram. -/
noncomputable def uDPb (ε : End) (C : Cls K) (θ : End → K × K) : End → K × K :=
  match kDiscPair ε C.2.2.2 with
  | some p => dPbOf p.1 p.2 C θ
  | none => θ

open Classical in
/-- The unzip of the capped edges, from the stem where they start, preserves the subspace. -/
theorem unzipOn_disc_mem (ε : End) {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) :
    unzipOn K ε (fun C => kPair ε C.2.2.2 = none ∧ kDiscPair ε C.2.2.2 ≠ none) x ∈ Nc K := by
  unfold unzipOn
  refine transfer_terms (termLin K _) _
    (fun d => termLin_single _ d) (fun d hd => if_neg (fun h => hd h.1))
    (fun d => ¬ (kPair ε (cls K d).2.2.2 = none ∧ kDiscPair ε (cls K d).2.2.2 ≠ none))
    (fun d => uDCls ε (cls K d)) (fun θ d => uDPb ε (cls K d) θ) ?_ ?_ ?_ ?_ hx
  · intro d hd hz t ht
    have hP := not_not.1 hz
    rw [if_pos ⟨hd, hP⟩] at ht
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hP.2
    obtain ⟨hε, hk⟩ := kDiscPair_some hp
    have hu : DiscUnzippable p.1 p.2 d := (discUnzippable_iff hd p.1 p.2).2 hk
    obtain ⟨w, hw⟩ := hu.2.2
    unfold uDCls
    rw [hp]
    rw [hε, unzip_of_discUnzippable hu hw] at ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
    obtain ⟨a₁, a₂, u₁, u₂, h1, h2⟩ := exists_strands_of_discUnzippable hu
    have hv : (discUnzipWith p.1 p.2 q.1 q.2 d).Valid :=
      ArrowOp.valid_of_mem_unzipFrom hd p.1 (by
        rw [unzipFrom_of_discUnzippable hu hw]
        exact List.mem_map.2 ⟨q, hq, rfl⟩ :
        ((1 : ℤ), discUnzipWith p.1 p.2 q.1 q.2 d) ∈ ArrowOp.unzipFrom p.1 d)
    exact (discUnzip_spec (K := K) hd (strandFrom_some hw).1 h1 h2
      (wenCount_of_mem_splitWord hq).1 (wenCount_of_mem_splitWord hq).2 hv).1
  · intro θ d hd hz
    have hP := not_not.1 hz
    rw [if_pos ⟨hd, hP⟩]
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hP.2
    obtain ⟨hε, hk⟩ := kDiscPair_some hp
    have hu : DiscUnzippable p.1 p.2 d := (discUnzippable_iff hd p.1 p.2).2 hk
    obtain ⟨w, hw⟩ := hu.2.2
    unfold uDPb
    rw [hp]
    rw [hε, unzip_of_discUnzippable hu hw, List.map_map]
    change _ = Vc (dPbOf p.1 p.2 (cls K d) θ) d
    rw [dPbOf_cls hd (strandFrom_some hw).1, ← discUnzip_sum hd hu hw θ]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply, Int.cast_one, one_mul]
  · intro θ d hd hz t ht
    rw [if_neg (fun h => hz h.2)] at ht
    exact absurd ht List.not_mem_nil
  · intro d d' _ _ hc
    rw [hc]
    exact ⟨Iff.rfl, fun _ => ⟨rfl, fun θ => rfl⟩⟩

/-- A capped edge of a valid diagram that satisfies the condition for the unzip at the stem
where it stops: the edge, and the edge from the stem once the three edges at the vertex are
reversed. -/
theorem exists_of_kDisc2 {d : Diagram Unit} (hd : d.Valid) {v c : ℕ}
    (hk : kDisc2 v c (cls K d)) :
    DiscUnzippable v c (sw3 v d) ∧ ∃ w w' : List Mark,
      (End.cap c, w, End.leg v 0) ∈ d.strands ∧
      (sw3 v d).strandFrom (End.leg v 0) = some (End.leg v 0, w', End.cap c) := by
  obtain ⟨⟨k, hkm, hk1, hk2⟩, hk'⟩ := hk
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hkm)
  obtain ⟨s1, w, s2⟩ := s
  have e1 : s1 = End.cap c := hk1
  have e2 : s2 = End.leg v 0 := hk2
  subst e1 e2
  have hu : DiscUnzippable v c (sw3 v d) :=
    (discUnzippable_iff (K := K) (valid_sw3 hd v) v c).2 (by rw [cls_sw3 hd]; exact hk')
  obtain ⟨w', hw'⟩ := hu.2.2
  exact ⟨hu, w, w', hs, hw'⟩

/-- A term of the unzip of a capped edge at the stem where it stops: its class is given by the
class of the diagram, and its weight is, up to the sign `-1` for every arrow end on the three
edges at the vertex, a weight of the corresponding term of the unzip from the stem of the
diagram with these three edges reversed. -/
theorem disc2_term {d : Diagram Unit} (hd : d.Valid) {v c : ℕ}
    (hu : DiscUnzippable v c (sw3 v d)) {w' : List Mark}
    (hs' : (sw3 v d).strandFrom (End.leg v 0) = some (End.leg v 0, w', End.cap c))
    {q : List Mark × List Mark} (hq : q ∈ ArrowOp.splitWord w') :
    cls K (((discUnzipWith v c q.1 q.2 (sw3 v d)).switch id (End.cap c)).switch id
        (End.cap d.caps)) =
      kSw (End.cap d.caps) (kSw (End.cap c) (dCls v c (kSw3 v (cls K d)))) ∧
    ∀ θ : End → K × K,
      Vc θ (((discUnzipWith v c q.1 q.2 (sw3 v d)).switch id (End.cap c)).switch id
          (End.cap d.caps)) =
        (-1) ^ (aAt (End.leg v 0) d + aAt (End.leg v 1) d + aAt (End.leg v 2) d) *
          Vc (swPbOf (End.cap c) (dCls v c (kSw3 v (cls K d)))
            (swPbOf (End.cap d.caps) (kSw (End.cap c) (dCls v c (kSw3 v (cls K d)))) θ))
            (discUnzipWith v c q.1 q.2 (sw3 v d)) := by
  have hd' := valid_sw3 hd v
  obtain ⟨a₁, a₂, u₁, u₂, h1, h2⟩ := exists_strands_of_discUnzippable hu
  have hS := (strandFrom_some hs').1
  have hv : (discUnzipWith v c q.1 q.2 (sw3 v d)).Valid :=
    ArrowOp.valid_of_mem_unzipFrom hd' v (by
      rw [unzipFrom_of_discUnzippable hu hs']
      exact List.mem_map.2 ⟨q, hq, rfl⟩ :
      ((1 : ℤ), discUnzipWith v c q.1 q.2 (sw3 v d)) ∈ ArrowOp.unzipFrom v (sw3 v d))
  have hcls := (discUnzip_spec (K := K) hd' hS h1 h2 (wenCount_of_mem_splitWord hq).1
    (wenCount_of_mem_splitWord hq).2 hv).1
  rw [cls_sw3 hd] at hcls
  have hv1 : ((discUnzipWith v c q.1 q.2 (sw3 v d)).switch id (End.cap c)).Valid :=
    (valid_switch _ _ _).2 hv
  constructor
  · rw [cls_switch hv1, cls_switch hv, hcls]
  · intro θ
    have ha := aAt_discUnzipWith hd' hu hs' hq
    rw [caps_sw3, aAt_sw3 hd, aAt_sw3 hd, aAt_sw3 hd] at ha
    rw [Vc_switch hv1, cls_switch hv, hcls, Vc_switch hv, hcls, aAt_switch hv, ← mul_assoc,
      ← pow_add, add_comm (aAt (End.cap d.caps) _), ha]

/-- The weights of the terms of the unzip of a capped edge at the stem where it stops, added
over all ways to distribute the arrow ends of the edge between its two copies, give a weight
of the diagram. -/
theorem disc2_sum {d : Diagram Unit} (hd : d.Valid) {v c : ℕ}
    (hu : DiscUnzippable v c (sw3 v d)) {w' : List Mark}
    (hs' : (sw3 v d).strandFrom (End.leg v 0) = some (End.leg v 0, w', End.cap c))
    (θ : End → K × K) :
    ((ArrowOp.splitWord w').map fun q =>
      Vc θ (((discUnzipWith v c q.1 q.2 (sw3 v d)).switch id (End.cap c)).switch id
        (End.cap d.caps))).sum =
      Vc (sw3Pb v (cls K d) (dPbOf v c (kSw3 v (cls K d))
        (swPbOf (End.cap c) (dCls v c (kSw3 v (cls K d)))
          (swPbOf (End.cap d.caps) (kSw (End.cap c) (dCls v c (kSw3 v (cls K d)))) θ)))) d := by
  rw [List.map_congr_left (fun q hq => (disc2_term hd hu hs' hq).2 θ), List.sum_map_mul_left,
    discUnzip_sum (valid_sw3 hd v) hu hs', ← dPbOf_cls (valid_sw3 hd v) (strandFrom_some hs').1,
    cls_sw3 hd, Vc_sw3 hd, ← mul_assoc, neg_one_pow_mul_self, one_mul]

/-- The class of the terms of the unzip of a capped edge at the stem `ε` where it stops, from
the class of the diagram. -/
noncomputable def uD2Cls (ε : End) (C : Cls K) : Cls K :=
  match kDisc2Pair ε C with
  | some p => kSw (End.cap C.2.2.1) (kSw (End.cap p.2) (dCls p.1 p.2 (kSw3 p.1 C)))
  | none => C

/-- The pair of functions that the unzip of a capped edge at the stem `ε` where it stops pulls
`θ` back to, from the class of the diagram. -/
noncomputable def uD2Pb (ε : End) (C : Cls K) (θ : End → K × K) : End → K × K :=
  match kDisc2Pair ε C with
  | some p => sw3Pb p.1 C (dPbOf p.1 p.2 (kSw3 p.1 C)
      (swPbOf (End.cap p.2) (dCls p.1 p.2 (kSw3 p.1 C))
        (swPbOf (End.cap C.2.2.1) (kSw (End.cap p.2) (dCls p.1 p.2 (kSw3 p.1 C))) θ)))
  | none => θ

open Classical in
/-- The unzip of the capped edges, at the stem where they stop, preserves the subspace. -/
theorem unzipOn_disc2_mem (ε : End) {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) :
    unzipOn K ε (fun C => kPair ε C.2.2.2 = none ∧ kDiscPair ε C.2.2.2 = none ∧
      kDisc2Pair ε C ≠ none) x ∈ Nc K := by
  unfold unzipOn
  refine transfer_terms (termLin K _) _
    (fun d => termLin_single _ d) (fun d hd => if_neg (fun h => hd h.1))
    (fun d => ¬ (kPair ε (cls K d).2.2.2 = none ∧ kDiscPair ε (cls K d).2.2.2 = none ∧
      kDisc2Pair ε (cls K d) ≠ none))
    (fun d => uD2Cls ε (cls K d)) (fun θ d => uD2Pb ε (cls K d) θ) ?_ ?_ ?_ ?_ hx
  · intro d hd hz t ht
    have hP := not_not.1 hz
    rw [if_pos ⟨hd, hP⟩] at ht
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hP.2.2
    obtain ⟨hε, hk⟩ := kDisc2Pair_some hp
    obtain ⟨hu, w, w', hS, hs'⟩ := exists_of_kDisc2 hd hk
    unfold uD2Cls
    rw [hp]
    rw [hε, unzip_of_discUnzippable_sw3 hd hS hu hs'] at ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
    exact (disc2_term hd hu hs' hq).1
  · intro θ d hd hz
    have hP := not_not.1 hz
    rw [if_pos ⟨hd, hP⟩]
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hP.2.2
    obtain ⟨hε, hk⟩ := kDisc2Pair_some hp
    obtain ⟨hu, w, w', hS, hs'⟩ := exists_of_kDisc2 hd hk
    unfold uD2Pb
    rw [hp]
    rw [hε, unzip_of_discUnzippable_sw3 hd hS hu hs', List.map_map]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun q _ => ?_))
      (disc2_sum hd hu hs' θ)
    simp only [Function.comp_apply, Int.cast_one, one_mul]
  · intro θ d hd hz t ht
    rw [if_neg (fun h => hz h.2)] at ht
    exact absurd ht List.not_mem_nil
  · intro d d' _ _ hc
    rw [hc]
    exact ⟨Iff.rfl, fun _ => ⟨rfl, fun θ => rfl⟩⟩

/-- Outside characteristic two, the unzip of a valid diagram at an end where no edge between
two vertices and no capped edge is unzipped returns the diagram. -/
theorem unzip_of_none (h2 : (2 : K) ≠ 0) {d : Diagram Unit} (hd : d.Valid) {ε : End}
    (hE : kPair ε (cls K d).2.2.2 = none) (hD : kDiscPair ε (cls K d).2.2.2 = none)
    (hD2 : kDisc2Pair ε (cls K d) = none) : ArrowOp.unzip ε d = [(1, d)] := by
  have hno : ∀ a b, (ε = End.leg a 0 ∨ ε = End.leg b 0) → ¬ EdgeUnzippable a b d :=
    fun a b hε hu => kPair_none hE a b hε ((edgeUnzippable_iff h2 hd a b).1 hu)
  have hnoD : ∀ v c, ε = End.leg v 0 → ¬ DiscUnzippable v c d :=
    fun v c hε hu => kDiscPair_none hD v c hε ((discUnzippable_iff hd v c).1 hu)
  have hfrom : ∀ v, (∀ b, ¬ EdgeUnzippable v b d) → (∀ c, ¬ DiscUnzippable v c d) →
      ArrowOp.unzipFrom v d = [(1, d)] := by
    intro v hv1 hv2
    unfold ArrowOp.unzipFrom
    cases hs : d.strandFrom (End.leg v 0) with
    | none => rfl
    | some s =>
      obtain ⟨a, w, b⟩ := s
      cases b with
      | inl k => rfl
      | inr b =>
        cases b with
        | inl vl =>
          obtain ⟨v', l⟩ := vl
          change (if l = 0 ∧ EdgeUnzippable v v' d then _ else _) = _
          rw [if_neg fun hh => hv1 v' hh.2]
        | inr c =>
          change (if DiscUnzippable v c d then _ else _) = _
          rw [if_neg (hv2 c)]
  unfold ArrowOp.unzip
  cases ε with
  | inl k => rfl
  | inr b =>
    cases b with
    | inr c => rfl
    | inl vl =>
      obtain ⟨v, l⟩ := vl
      change (if l = 0 then
        (match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
        | some _, _ => ArrowOp.unzipFrom v d
        | none, some (End.leg v' l', _, _) =>
          if l' = 0 then ArrowOp.unzipFrom v' d else [(1, d)]
        | none, some (End.cap c, _, _) =>
          if DiscUnzippable v c
              (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2)) then
            (ArrowOp.unzipFrom v
              (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
                (End.leg v 2))).map
              fun t => (t.1, (t.2.switch id (End.cap c)).switch id (End.cap d.caps))
          else [(1, d)]
        | _, _ => [(1, d)]) else [(1, d)]) = _
      by_cases hl : l = 0
      · subst hl
        rw [if_pos rfl]
        cases hf : d.strandFrom (End.leg v 0) with
        | some s => exact hfrom v (fun b => hno v b (Or.inl rfl)) (fun c => hnoD v c rfl)
        | none =>
          cases hi : d.strandInto (End.leg v 0) with
          | none => rfl
          | some s =>
            obtain ⟨hm, hs2⟩ := strandInto_some hi
            obtain ⟨a, w, b⟩ := s
            have hb : b = End.leg v 0 := hs2
            subst hb
            cases a with
            | inl k => rfl
            | inr a =>
              cases a with
              | inl vl =>
                obtain ⟨v', l'⟩ := vl
                change (if l' = 0 then ArrowOp.unzipFrom v' d else [(1, d)]) = _
                by_cases hl' : l' = 0
                · subst hl'
                  rw [if_pos rfl]
                  have hsf : d.strandFrom (End.leg v' 0) =
                      some (End.leg v' 0, w, End.leg v 0) :=
                    strandFrom_eq_some (sep2_of_valid hd) hm rfl
                  unfold ArrowOp.unzipFrom
                  rw [hsf]
                  change (if (0 : Leg) = 0 ∧ EdgeUnzippable v' v d then _ else _) = _
                  rw [if_neg fun hh => hno v' v (Or.inr rfl) hh.2]
                · rw [if_neg hl']
              | inr c =>
                change (if DiscUnzippable v c (sw3 v d) then _ else [(1, d)]) = _
                rw [if_neg]
                intro hu
                refine kDisc2Pair_none hD2 v c rfl
                  ⟨⟨key K d.vertices (End.cap c, w, End.leg v 0),
                    Multiset.mem_coe.2 (List.mem_map.2 ⟨_, hm, rfl⟩), rfl, rfl⟩, ?_⟩
                rw [← cls_sw3 hd]
                exact (discUnzippable_iff (valid_sw3 hd v) v c).1 hu
      · rw [if_neg hl]

open Classical in
/-- Outside characteristic two, the unzip preserves the subspace. -/
theorem unzip_mem (h2 : (2 : K) ≠ 0) (ε : End) {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) :
    termLin K (fun d => if d.Valid then ArrowOp.unzip ε d else []) x ∈ Nc K := by
  have h0 := restrict_mem (K := K)
    (fun d => kPair ε (cls K d).2.2.2 = none ∧ kDiscPair ε (cls K d).2.2.2 = none ∧
      kDisc2Pair ε (cls K d) = none)
    (fun d d' _ _ hc => by rw [hc]) hx
  have hsplit : termLin K (fun d => if d.Valid then ArrowOp.unzip ε d else []) =
      unzipOn K ε (fun C => kPair ε C.2.2.2 ≠ none) +
      unzipOn K ε (fun C => kPair ε C.2.2.2 = none ∧ kDiscPair ε C.2.2.2 ≠ none) +
      unzipOn K ε (fun C => kPair ε C.2.2.2 = none ∧ kDiscPair ε C.2.2.2 = none ∧
        kDisc2Pair ε C ≠ none) +
      termLin K (fun d => if d.Valid ∧ (kPair ε (cls K d).2.2.2 = none ∧
        kDiscPair ε (cls K d).2.2.2 = none ∧ kDisc2Pair ε (cls K d) = none) then [(1, d)]
        else []) := by
    refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply]
    unfold unzipOn
    rw [termLin_single, termLin_single, termLin_single, termLin_single, termLin_single]
    by_cases hd : d.Valid
    · by_cases hE : kPair ε (cls K d).2.2.2 = none
      · by_cases hD : kDiscPair ε (cls K d).2.2.2 = none
        · by_cases hD2 : kDisc2Pair ε (cls K d) = none
          · rw [if_pos hd, if_neg (fun h => h.2 hE), if_neg (fun h => h.2.2 hD),
              if_neg (fun h => h.2.2.2 hD2), if_pos ⟨hd, hE, hD, hD2⟩,
              unzip_of_none h2 hd hE hD hD2, formalSum_nil, zero_add, zero_add, zero_add]
          · rw [if_pos hd, if_neg (fun h => h.2 hE), if_neg (fun h => h.2.2 hD),
              if_pos ⟨hd, hE, hD, hD2⟩, if_neg (fun h => hD2 h.2.2.2), formalSum_nil, zero_add,
              zero_add, add_zero]
        · rw [if_pos hd, if_neg (fun h => h.2 hE), if_pos ⟨hd, hE, hD⟩,
            if_neg (fun h => hD h.2.2.1), if_neg (fun h => hD h.2.2.1), formalSum_nil, zero_add,
            add_zero, add_zero]
      · rw [if_pos hd, if_pos ⟨hd, hE⟩, if_neg (fun h => hE h.2.1), if_neg (fun h => hE h.2.1),
          if_neg (fun h => hE h.2.1), formalSum_nil, add_zero, add_zero, add_zero]
    · rw [if_neg hd, if_neg (fun h => hd h.1), if_neg (fun h => hd h.1),
        if_neg (fun h => hd h.1), if_neg (fun h => hd h.1), formalSum_nil, add_zero, add_zero,
        add_zero]
  rw [hsplit]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (unzipOn_edge_mem h2 ε hx) (unzipOn_disc_mem ε hx)) (unzipOn_disc2_mem ε hx)) h0

end ArrowFlow

end WFoamB
