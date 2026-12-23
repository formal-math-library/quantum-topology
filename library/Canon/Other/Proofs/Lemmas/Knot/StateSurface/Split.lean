import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Word

/-!
# Band paths of a split set of bands

A split of a set of bands has two parts that share one circle, and a map of the faces into the
free product of the free groups on the faces of the parts that turns each run along a side into
the two runs seen by the parts. A band path is cut into segments in one part; a segment that reads
trivially lets its neighbours join, and otherwise the syllables alternate. So if band paths inject
in both parts they inject in the whole.
-/

namespace Canon.UnorientedDiagram

/-- A splitting of a set of bands into two parts along one circle. -/
structure BandSplit (D : UnorientedDiagram) (S : Finset (Fin D.numCrossings)) where
  /-- The two parts. -/
  part : Bool → Finset (Fin D.numCrossings)
  part_subset : ∀ P, part P ⊆ S
  cover : ∀ c ∈ S, ∃ P, c ∈ part P
  /-- The circle that the parts share. -/
  centre : Sym2 D.Side
  /-- The value of a face in the free product. -/
  eval : D.GluedFace S → FreeGroup (Σ P, D.GluedFace (part P))
  eval_left : ∀ P a b, D.side a = D.side b → a.1 ∈ part P →
    eval (D.leftFace S a) * (eval (D.leftFace S b))⁻¹ =
      syllable P (D.transfer (part P) a b) * syllable (!P) (D.transfer (part !P) a b)
  eval_right : ∀ P a b, D.side a = D.side b → b.1 ∈ part P →
    eval (D.leftFace S a) * (eval (D.leftFace S b))⁻¹ =
      syllable (!P) (D.transfer (part !P) a b) * syllable P (D.transfer (part P) a b)
  const : ∀ P a b, D.side a = D.side b → D.circleAt a ≠ centre → a.1 ∈ part P →
    D.leftFace (part !P) a = D.leftFace (part !P) b
  cross : ∀ P k a b, D.side a = D.side k → D.side b = D.side k → a.1 ∈ part P → b.1 ∈ part (!P) →
    D.leftFace (part P) k ≠ D.leftFace (part P) b →
      D.leftFace (part !P) k = D.leftFace (part !P) a
  either : ∀ P a b, D.side a = D.side b → a.1 ∈ part P → b.1 ∈ part P →
    D.leftFace (part !P) a ≠ D.leftFace (part !P) b →
      ∀ k, D.side k = D.side a → D.leftFace (part P) k = D.leftFace (part P) a
  separate : ∀ P a b, D.circleAt a = D.circleAt b → a.1 ∈ part P → b.1 ∈ part (!P) →
    D.circleAt a = centre

variable {D : UnorientedDiagram} {S : Finset (Fin D.numCrossings)}

/-- A joined run may end at any slot of the side where it ends. -/
theorem SidesJoin.congr_right {k k' k'' : Fin D.numCrossings × Fin 4}
    {L : List (Fin D.numCrossings × Fin 4)} (h : D.SidesJoin k L k')
    (he : D.side k' = D.side k'') : D.SidesJoin k L k'' := by
  induction L generalizing k with
  | nil => exact h.trans he
  | cons x L ih => exact ⟨h.1, ih h.2⟩

/-- A reading followed by a run along a side is the reading to the end of that run. -/
theorem reading_mul_transfer {k m k' : Fin D.numCrossings × Fin 4}
    {L : List (Fin D.numCrossings × Fin 4)} :
    D.reading S k L m * D.transfer S m k' = D.reading S k L k' := by
  induction L generalizing k with
  | nil => simp [reading]
  | cons x L ih => simp [reading, mul_assoc, ih]

/-- A segment of a band path: its part, its first slot and the others. -/
structure Segment (D : UnorientedDiagram) where
  /-- The part of the segment. -/
  part : Bool
  /-- Its first slot. -/
  head : Fin D.numCrossings × Fin 4
  /-- Its other slots. -/
  tail : List (Fin D.numCrossings × Fin 4)

private theorem not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

namespace Segment

/-- The slots of a segment. -/
def slots (e : Segment D) : List (Fin D.numCrossings × Fin 4) := e.head :: e.tail

/-- The slot at which a segment arrives. -/
def out (e : Segment D) : Fin D.numCrossings × Fin 4 :=
  D.arcPartner true (e.slots.getLast (List.cons_ne_nil _ _))

end Segment

namespace BandSplit

variable (σ : D.BandSplit S)

open Segment

/-- The image of a reading in the free product. -/
def hom : FreeGroup (D.GluedFace S) →* FreeGroup (Σ P, D.GluedFace (σ.part P)) :=
  FreeGroup.lift σ.eval

/-- A part as a free factor. -/
abbrev inj (P : Bool) : FreeGroup (D.GluedFace (σ.part P)) →* FreeGroup (Σ P,
    D.GluedFace (σ.part P)) :=
  syllable (β := fun P => D.GluedFace (σ.part P)) P

/-- The inner reading of a segment in its part. -/
def inner (e : Segment D) : FreeGroup (D.GluedFace (σ.part e.part)) :=
  D.reading (σ.part e.part) (D.arcPartner true e.head) e.tail e.out

/-- The reading of a segment in its part between two slots. -/
def segmentReading (a : Fin D.numCrossings × Fin 4) (e : Segment D)
    (b : Fin D.numCrossings × Fin 4) : FreeGroup (D.GluedFace (σ.part e.part)) :=
  D.reading (σ.part e.part) a e.slots b

/-- The reading of a list of segments, the runs between them read in both parts. -/
def segmentsReading : (Fin D.numCrossings × Fin 4) → List (Segment D) →
    (Fin D.numCrossings × Fin 4) → FreeGroup (Σ P, D.GluedFace (σ.part P))
  | k, [], k' => σ.hom (D.transfer S k k')
  | k, e :: es, k' =>
    σ.hom (D.transfer S k e.head) * σ.inj e.part (σ.inner e) * segmentsReading e.out es k'

/-- All slots of a list of segments. -/
def slotsOf (es : List (Segment D)) : List (Fin D.numCrossings × Fin 4) :=
  es.flatMap Segment.slots

variable {σ} {k k' a b : Fin D.numCrossings × Fin 4} {e : Segment D} {es : List (Segment D)}

/-- A run that starts in a part reads first in that part and then in the other. -/
theorem hom_transfer_left {P : Bool} (h : D.side a = D.side b) (ha : a.1 ∈ σ.part P) :
    σ.hom (D.transfer S a b) =
      σ.inj P (D.transfer (σ.part P) a b) * σ.inj (!P) (D.transfer (σ.part !P) a b) := by
  exact Eq.trans (by simp [hom, transfer]) (σ.eval_left P a b h ha)

/-- A run that ends in a part reads first in the other part and then in that one. -/
theorem hom_transfer_right {P : Bool} (h : D.side a = D.side b) (hb : b.1 ∈ σ.part P) :
    σ.hom (D.transfer S a b) =
      σ.inj (!P) (D.transfer (σ.part !P) a b) * σ.inj P (D.transfer (σ.part P) a b) := by
  exact Eq.trans (by simp [hom, transfer]) (σ.eval_right P a b h hb)

open scoped Classical in
/-- A non-trivial reading in one part before an element that begins in the other begins in its
own. -/
theorem startsIn_inj_mul {P : Bool} {x : FreeGroup (D.GluedFace (σ.part P))}
    {g : FreeGroup (Σ P, D.GluedFace (σ.part P))} (hx : x ≠ 1)
    (hg : g = 1 ∨ ∃ P', P' ≠ P ∧ StartsIn P' g) : StartsIn P (σ.inj P x * g) :=
  startsIn_syllable_mul (β := fun P => D.GluedFace (σ.part P)) hx hg

/-- The reading of a segment between two slots, split at its first and last slot. -/
theorem segmentReading_eq : σ.segmentReading a e b =
    D.transfer (σ.part e.part) a e.head * σ.inner e * D.transfer (σ.part e.part) e.out b := by
  rw [segmentReading, Segment.slots, reading, inner, mul_assoc, reading_mul_transfer]

/-- A segment arrives at the crossing of its last slot. -/
theorem out_fst (e : Segment D) : e.out.1 = (e.slots.getLast (List.cons_ne_nil _ _)).1 := rfl

/-- Good segments: every slot lies in the part of its segment. -/
def Good (σ : D.BandSplit S) (es : List (Segment D)) : Prop :=
  ∀ e ∈ es, ∀ x ∈ e.slots, x.1 ∈ σ.part e.part

/-- A good segment starts in its part. -/
theorem Good.head (h : σ.Good es) (he : e ∈ es) : e.head.1 ∈ σ.part e.part :=
  h e he _ (List.mem_cons_self ..)

/-- A good segment ends in its part. -/
theorem Good.out (h : σ.Good es) (he : e ∈ es) : e.out.1 ∈ σ.part e.part := by
  rw [out_fst]
  exact h e he _ (List.getLast_mem _)

/-- The later segments of good segments are good. -/
theorem Good.tail (h : σ.Good (e :: es)) : σ.Good es :=
  fun f hf => h f (List.mem_cons_of_mem _ hf)

/-- Joining past a segment is joining along it and from where it arrives. -/
theorem sidesJoin_slots (e : Segment D) (L : List (Fin D.numCrossings × Fin 4)) :
    D.SidesJoin k (e.slots ++ L) k' ↔ D.SidesJoin k e.slots e.out ∧ D.SidesJoin e.out L k' := by
  obtain ⟨A, y, hy⟩ : ∃ A y, e.slots = A ++ [y] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil e.head e.tail)).symm⟩
  have ho : e.out = D.arcPartner true y := by simp [Segment.out, hy]
  rw [hy, ho, List.append_assoc, List.singleton_append, sidesJoin_append, sidesJoin_append]
  simp [SidesJoin]

/-- The slots of segments, the first segment first. -/
theorem slotsOf_cons (e : Segment D) (es : List (Segment D)) :
    BandSplit.slotsOf (e :: es) = e.slots ++ BandSplit.slotsOf es := List.flatMap_cons ..

/-- A joined list of segments joins along its first segment and along the rest. -/
theorem sidesJoin_slotsOf_cons (h : D.SidesJoin k (slotsOf (e :: es)) k') :
    D.side k = D.side e.head ∧ D.SidesJoin k e.slots e.out ∧
      D.SidesJoin e.out (slotsOf es) k' := by
  rw [slotsOf_cons, sidesJoin_slots] at h
  exact ⟨h.1.1, h⟩

/-- Two segments of one part, joined into one. -/
def join (e₁ e₂ : Segment D) : Segment D := ⟨e₁.part, e₁.head, e₁.tail ++ e₂.slots⟩

/-- A joined segment arrives where its second one does. -/
theorem out_join (e₁ e₂ : Segment D) : (join e₁ e₂).out = e₂.out := by
  simp [Segment.out, join, Segment.slots]

/-- Joining two segments keeps the slots. -/
theorem slotsOf_join (e₁ e₂ : Segment D) (post : List (Segment D)) :
    slotsOf (join e₁ e₂ :: post) = slotsOf (e₁ :: e₂ :: post) := by
  simp [slotsOf, join, Segment.slots]

/-- A middle segment whose neighbours share a side may be dropped. -/
theorem sidesJoin_drop {pre post : List (Segment D)} {e₁ e e₂ : Segment D} :
    ∀ {k}, D.SidesJoin k (slotsOf (pre ++ e₁ :: e :: e₂ :: post)) k' →
      D.side e₁.out = D.side e₂.head →
        D.SidesJoin k (slotsOf (pre ++ join e₁ e₂ :: post)) k' := by
  induction pre with
  | nil =>
    intro k h hs
    simp only [List.nil_append] at h ⊢
    rw [slotsOf_cons] at h
    rw [slotsOf_join, slotsOf_cons, sidesJoin_slots]
    rw [sidesJoin_slots] at h
    obtain ⟨h1, h2⟩ := h
    have h3 := (sidesJoin_slotsOf_cons h2).2.2
    rw [slotsOf_cons, sidesJoin_slots] at h3
    refine ⟨h1, ?_⟩
    rw [slotsOf_cons, sidesJoin_slots]
    exact ⟨⟨hs, h3.1.2⟩, h3.2⟩
  | cons f pre ih =>
    intro k h hs
    rw [List.cons_append, slotsOf_cons, sidesJoin_slots] at h ⊢
    exact ⟨h.1, ih h.2 hs⟩

/-- Dropping a middle segment creates no backtracking unless the neighbours form one band. -/
theorem noBacktrack_drop {pre post : List (Segment D)} {e₁ e e₂ : Segment D}
    (h : D.NoBacktrack (slotsOf (pre ++ e₁ :: e :: e₂ :: post))) (hne : e₂.head ≠ e₁.out) :
    D.NoBacktrack (slotsOf (pre ++ join e₁ e₂ :: post)) := by
  have e1 : slotsOf (pre ++ join e₁ e₂ :: post) =
      (slotsOf pre ++ e₁.slots) ++ (e₂.slots ++ slotsOf post) := by
    simp [slotsOf, join, Segment.slots]
  have e2 : slotsOf (pre ++ e₁ :: e :: e₂ :: post) =
      (slotsOf pre ++ e₁.slots) ++ (e.slots ++ (e₂.slots ++ slotsOf post)) := by
    simp [slotsOf, List.append_assoc]
  rw [e1]
  rw [e2] at h
  unfold NoBacktrack at h ⊢
  refine List.isChain_append.2 ⟨h.left_of_append, h.right_of_append.right_of_append, ?_⟩
  intro a ha b hb
  obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast ha
  simp [Segment.slots] at hb
  subst hb
  simpa [Segment.out, Segment.slots, List.getLast_append] using hne

/-- Equal readings of the later segments give equal readings after a common start. -/
theorem segmentsReading_congr {X Y : List (Segment D)}
    (h : ∀ k, σ.segmentsReading k X k' = σ.segmentsReading k Y k') (pre : List (Segment D)) :
    ∀ k, σ.segmentsReading k (pre ++ X) k' = σ.segmentsReading k (pre ++ Y) k' := by
  induction pre with
  | nil => exact h
  | cons e pre ih => intro k; simp only [List.cons_append, segmentsReading, ih]

/-- The reading from a segment joined of two of one part. -/
theorem segmentsReading_join {P : Bool} {h₁ h₂ : Fin D.numCrossings × Fin 4}
    {t₁ t₂ : List (Fin D.numCrossings × Fin 4)} {post : List (Segment D)} (m : Segment D)
    (hm : m = join ⟨P, h₁, t₁⟩ ⟨P, h₂, t₂⟩) :
    σ.segmentsReading k (m :: post) k' = σ.hom (D.transfer S k h₁) *
      (σ.inj P (σ.inner ⟨P, h₁, t₁⟩) *
        σ.inj P (D.transfer (σ.part P) (Segment.out ⟨P, h₁, t₁⟩) h₂) *
        σ.inj P (σ.inner ⟨P, h₂, t₂⟩)) *
      σ.segmentsReading (Segment.out ⟨P, h₂, t₂⟩) post k' := by
  subst hm
  rw [segmentsReading, out_join]
  simp only [join, inner, Segment.slots, reading_append, ← map_mul]
  have : (Segment.out ⟨P, h₁, t₁ ++ h₂ :: t₂⟩ : Fin D.numCrossings × Fin 4) =
      Segment.out ⟨P, h₂, t₂⟩ := out_join ⟨P, h₁, t₁⟩ ⟨P, h₂, t₂⟩
  rw [reading_mul_transfer, this]
  rfl

/-- Joining two good segments of one part gives good segments. -/
theorem Good.join {pre post : List (Segment D)} {e₁ e₂ : Segment D}
    (hp : e₂.part = e₁.part) (h : ∀ e ∈ pre ++ e₁ :: e₂ :: post, ∀ x ∈ e.slots,
      x.1 ∈ σ.part e.part) : σ.Good (pre ++ BandSplit.join e₁ e₂ :: post) := by
  intro e he x hx
  rcases List.mem_append.1 he with he | he
  · exact h e (by simp [he]) x hx
  rcases List.mem_cons.1 he with rfl | he
  · simp only [BandSplit.join, Segment.slots, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact h e₁ (by simp) _ (by simp [Segment.slots])
    · exact h e₁ (by simp) _ (by simp [Segment.slots, hx])
    · have := h e₂ (by simp) x (by simpa [Segment.slots] using hx)
      rwa [hp] at this
  · exact h e (by simp [he]) x hx

/-- Segments are joined as far as they can be: runs between segments of one part are seen in the
other one, and no segment between two others reads trivially. -/
def Joined (σ : D.BandSplit S) (es : List (Segment D)) : Prop :=
  (∀ pre e₁ e₂ post, es = pre ++ e₁ :: e₂ :: post → e₁.part = e₂.part →
    D.leftFace (σ.part !e₁.part) e₁.out ≠ D.leftFace (σ.part !e₁.part) e₂.head) ∧
  ∀ pre e₁ e e₂ post, es = pre ++ e₁ :: e :: e₂ :: post →
    σ.segmentReading e₁.out e e₂.head ≠ 1

/-- The later segments of joined segments are joined. -/
theorem Joined.tail (h : σ.Joined (e :: es)) : σ.Joined es :=
  ⟨fun pre e₁ e₂ post he => h.1 (e :: pre) e₁ e₂ post (by rw [he, List.cons_append]),
    fun pre e₁ e' e₂ post he => h.2 (e :: pre) e₁ e' e₂ post (by rw [he, List.cons_append])⟩

/-- Two neighbours in joined good segments meet at the circle of the split. -/
theorem Joined.junction_circle {e₁ e₂ : Segment D} (h : σ.Joined (e₁ :: e₂ :: es))
    (hg : σ.Good (e₁ :: e₂ :: es)) (hs : D.side e₁.out = D.side e₂.head) :
    D.circleAt e₁.out = σ.centre := by
  have h1 := hg.out (e := e₁) (by simp)
  have h2 := hg.head (e := e₂) (by simp)
  by_cases hp : e₁.part = e₂.part
  · by_contra hc
    exact h.1 [] e₁ e₂ es rfl hp (σ.const _ _ _ hs hc h1)
  · rw [← not_eq_of_ne hp] at h2
    exact σ.separate _ _ _ (circleAt_eq_of_side_eq hs) h1 h2

open scoped Classical in
/-- The segments after the first read as an element that begins in their part, or the last one
reads trivially. -/
theorem tail_reading (hin : ∀ P, D.PathsInject (σ.part P)) :
    ∀ (es : List (Segment D)) (e₀ e : Segment D), σ.Good (e₀ :: e :: es) →
      σ.Joined (e₀ :: e :: es) → D.SidesJoin e₀.out (slotsOf (e :: es)) k' →
      D.NoBacktrack (slotsOf (e :: es)) →
      (es = [] ∧ σ.segmentReading e₀.out e k' = 1 ∧
          σ.inj e.part (D.transfer (σ.part e.part) e₀.out e.head * σ.inner e) *
            σ.segmentsReading e.out es k' = 1) ∨
        StartsIn e.part (σ.inj e.part (D.transfer (σ.part e.part) e₀.out e.head * σ.inner e) *
          σ.segmentsReading e.out es k') := by
  intro es
  induction es with
  | nil =>
    intro e₀ e hg hj hjoin hnb
    obtain ⟨hh, hje, hk⟩ := sidesJoin_slotsOf_cons hjoin
    replace hk : D.side e.out = D.side k' := hk
    rw [segmentsReading, hom_transfer_left hk (hg.out (by simp)), ← mul_assoc,
      ← map_mul, ← segmentReading_eq]
    by_cases h1 : σ.segmentReading e₀.out e k' = 1
    · refine Or.inl ⟨rfl, h1, ?_⟩
      rw [h1, map_one, one_mul, transfer_eq_one_iff.2, map_one]
      by_cases hv : D.circleAt e.out = σ.centre
      swap; · exact σ.const _ _ _ hk hv (hg.out (by simp))
      have hc₀ := hj.junction_circle hg hh
      have hck : D.circleAt e₀.out = D.circleAt k' := by
        rw [hc₀, ← hv]; exact circleAt_eq_of_side_eq hk
      have hs := hg e (by simp)
      obtain ⟨hsk, hne⟩ := hin e.part e₀.out e.slots k' (List.cons_ne_nil _ _)
        (SidesJoin.congr_right hje hk) (by rwa [slotsOf_cons,
          show slotsOf ([] : List (Segment D)) = [] from rfl, List.append_nil] at hnb) hs hck h1
      have hout := hg.out (e := e) (by simp)
      by_cases hp : e₀.part = e.part
      · exfalso
        have hx := hg.head (e := e) (by simp)
        have ho := hg.out (e := e₀) (by simp)
        rw [hp] at ho
        have hd := hj.1 [] e₀ e [] rfl hp
        rw [hp] at hd
        exact hne (σ.either _ _ _ hh ho hx hd k' hsk.symm).symm
      · have ho := hg.out (e := e₀) (by simp)
        rw [(not_eq_of_ne (Ne.symm hp) : (!e.part) = e₀.part).symm] at ho
        exact (σ.cross e.part k' e.out e₀.out hk hsk hout ho hne.symm).symm
    · refine Or.inr (startsIn_inj_mul h1 ?_)
      by_cases h2 : D.transfer (σ.part !e.part) e.out k' = 1
      · exact Or.inl (by rw [h2, map_one])
      · refine Or.inr ⟨!e.part, by simp, ?_⟩
        rw [← mul_one (σ.inj (!e.part) _)]
        exact startsIn_inj_mul h2 (Or.inl rfl)
  | cons e' es ih =>
    intro e₀ e hg hj hjoin hnb
    obtain ⟨-, -, hrest⟩ := sidesJoin_slotsOf_cons hjoin
    have hnb' : D.NoBacktrack (slotsOf (e' :: es)) := by
      rw [slotsOf_cons] at hnb; exact hnb.right_of_append
    have hs : D.side e.out = D.side e'.head := (sidesJoin_slotsOf_cons hrest).1
    have hv := hj.2 [] e₀ e e' es rfl
    have hout := hg.out (e := e) (by simp)
    have hhead := hg.head (e := e') (by simp)
    have hih := ih e e' hg.tail hj.tail hrest hnb'
    refine Or.inr ?_
    rw [segmentsReading]
    by_cases hp : e.part = e'.part
    · have hd := hj.1 [e₀] e e' es rfl hp
      have hone : D.transfer (σ.part e.part) e.out e'.head = 1 := transfer_eq_one_iff.2
        (σ.either _ _ _ hs hout (hp ▸ hhead) hd _ hs.symm).symm
      have hone' : D.transfer (σ.part e'.part) e.out e'.head = 1 := hp ▸ hone
      rw [hone', one_mul] at hih
      rw [hom_transfer_left hs hout, hone, map_one, one_mul]
      have hv' : σ.segmentReading e₀.out e e'.head =
          D.transfer (σ.part e.part) e₀.out e.head * σ.inner e := by
        rw [segmentReading_eq, hone, mul_one]
      rw [← hv', mul_assoc (σ.inj (!e.part) _)]
      refine startsIn_inj_mul hv (Or.inr ⟨!e.part, by simp, startsIn_inj_mul
        (mt transfer_eq_one_iff.1 hd) ?_⟩)
      rcases hih with ⟨-, -, hih⟩ | hih
      · exact Or.inl hih
      · exact Or.inr ⟨e'.part, by simp [hp], hih⟩
    · have hne : (!e.part) = e'.part := not_eq_of_ne hp
      have hT : σ.hom (D.transfer S e.out e'.head) =
          σ.inj e.part (D.transfer (σ.part e.part) e.out e'.head) *
            σ.inj e'.part (D.transfer (σ.part e'.part) e.out e'.head) := by
        rw [hom_transfer_left hs hout]
        congr 1
        rw [hne]
      rw [hT, show ∀ u v w x y : FreeGroup (Σ P, D.GluedFace (σ.part P)),
        u * (v * w * x * y) = u * v * (w * x * y) from fun u v w x y => by group,
        ← map_mul, ← segmentReading_eq, ← map_mul]
      refine startsIn_inj_mul hv ?_
      rcases hih with ⟨-, -, hih⟩ | hih
      · exact Or.inl hih
      · exact Or.inr ⟨e'.part, Ne.symm hp, hih⟩

open scoped Classical in
/-- Joined segments that read trivially run from one face of a side to another one. -/
theorem concl_of_joined (hin : ∀ P, D.PathsInject (σ.part P)) (hne : es ≠ []) (hg : σ.Good es)
    (hj : σ.Joined es) (hjoin : D.SidesJoin k (slotsOf es) k')
    (hnb : D.NoBacktrack (slotsOf es)) (hc : D.circleAt k = D.circleAt k')
    (h1 : σ.segmentsReading k es k' = 1) :
    D.side k = D.side k' ∧ D.leftFace S k ≠ D.leftFace S k' := by
  obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hh, hje, hrest⟩ := sidesJoin_slotsOf_cons hjoin
  have hhead := hg.head (e := e) (by simp)
  have hout := hg.out (e := e) (by simp)
  have hnbe : D.NoBacktrack e.slots := by rw [slotsOf_cons] at hnb; exact hnb.left_of_append
  rw [segmentsReading, hom_transfer_right hh hhead] at h1
  rcases es with _ | ⟨e', es⟩
  · replace hrest : D.side e.out = D.side k' := hrest
    rw [segmentsReading, hom_transfer_left hrest hout] at h1
    by_cases hv : σ.segmentReading k e k' = 1
    · obtain ⟨hsk, hne'⟩ := hin e.part k e.slots k' (List.cons_ne_nil _ _)
        (SidesJoin.congr_right hje hrest) hnbe (hg e (by simp)) hc hv
      exact ⟨hsk, fun he => hne' (by
        rw [← coarsen_leftFace (σ.part_subset e.part), he, coarsen_leftFace])⟩
    · exfalso
      rw [show ∀ u v w x y : FreeGroup (Σ P, D.GluedFace (σ.part P)),
        u * v * w * (x * y) = u * (v * w * x * y) from fun u v w x y => by group,
        ← map_mul, ← map_mul, ← segmentReading_eq] at h1
      have hst : StartsIn e.part (σ.inj e.part (σ.segmentReading k e k') *
          σ.inj (!e.part) (D.transfer (σ.part !e.part) e.out k')) := by
        refine startsIn_inj_mul hv ?_
        by_cases h2 : D.transfer (σ.part !e.part) e.out k' = 1
        · exact Or.inl (by rw [h2, map_one])
        · refine Or.inr ⟨!e.part, by simp, ?_⟩
          rw [← mul_one (σ.inj (!e.part) _)]
          exact startsIn_inj_mul h2 (Or.inl rfl)
      by_cases h2 : D.transfer (σ.part !e.part) k e.head = 1
      · rw [h2, map_one, one_mul] at h1
        exact hst.ne_one h1
      · exact (startsIn_inj_mul h2 (Or.inr ⟨e.part, by simp, hst⟩)).ne_one h1
  have hs : D.side e.out = D.side e'.head := (sidesJoin_slotsOf_cons hrest).1
  have hnb' : D.NoBacktrack (slotsOf (e' :: es)) := by
    rw [slotsOf_cons] at hnb; exact hnb.right_of_append
  have hv' := hj.junction_circle hg hs
  have htail := tail_reading hin es e e' hg hj hrest hnb'
  have hhead' := hg.head (e := e') (by simp)
  rw [segmentsReading] at h1
  by_cases hp : e.part = e'.part
  · have hd := hj.1 [] e e' es rfl hp
    have hconst := σ.either _ _ _ hs hout (hp ▸ hhead') hd
    have hone : D.transfer (σ.part e.part) e.out e'.head = 1 :=
      transfer_eq_one_iff.2 (hconst _ hs.symm).symm
    have hone' : D.transfer (σ.part e'.part) e.out e'.head = 1 := hp ▸ hone
    rw [hone', one_mul] at htail
    rw [hom_transfer_left hs hout, hone, map_one, one_mul] at h1
    have hval : D.transfer (σ.part e.part) k e.head * σ.inner e =
        σ.segmentReading k e e'.head := by rw [segmentReading_eq, hone, mul_one]
    rw [show ∀ u v w x y z : FreeGroup (Σ P, D.GluedFace (σ.part P)),
      u * v * w * (x * y * z) = u * (v * w * (x * (y * z))) from fun u v w x y z => by group,
      ← map_mul, hval] at h1
    have hins : StartsIn (!e.part) (σ.inj (!e.part) (D.transfer (σ.part !e.part) e.out e'.head)
        * (σ.inj e'.part (σ.inner e') * σ.segmentsReading e'.out es k')) := by
      refine startsIn_inj_mul (mt transfer_eq_one_iff.1 hd) ?_
      rcases htail with ⟨-, -, h⟩ | h
      · exact Or.inl h
      · exact Or.inr ⟨e'.part, by simp [hp], h⟩
    exfalso
    by_cases hv : σ.segmentReading k e e'.head = 1
    · rw [hv, map_one, one_mul, transfer_eq_one_iff.2, map_one, one_mul] at h1
      · exact hins.ne_one h1
      by_cases hck : D.circleAt k = σ.centre
      · obtain ⟨hsk, hne⟩ := hin e.part k e.slots e'.head (List.cons_ne_nil _ _)
          (SidesJoin.congr_right hje hs) hnbe (hg e (by simp))
          (hck.trans (hv'.symm.trans (circleAt_eq_of_side_eq hs))) hv
        exact absurd ((hconst k (hsk.trans hs.symm)).trans (hconst _ hs.symm).symm) hne
      · exact (σ.const _ _ _ hh.symm ((circleAt_eq_of_side_eq hh) ▸ hck) hhead).symm
    · have hst := startsIn_inj_mul hv (Or.inr ⟨!e.part, by simp, hins⟩)
      by_cases h2 : D.transfer (σ.part !e.part) k e.head = 1
      · rw [h2, map_one, one_mul] at h1
        exact hst.ne_one h1
      · exact (startsIn_inj_mul h2 (Or.inr ⟨e.part, by simp, hst⟩)).ne_one h1
  · have hpe : (!e.part) = e'.part := not_eq_of_ne hp
    have hT : σ.hom (D.transfer S e.out e'.head) =
        σ.inj e.part (D.transfer (σ.part e.part) e.out e'.head) *
          σ.inj e'.part (D.transfer (σ.part e'.part) e.out e'.head) := by
      rw [hom_transfer_left hs hout]
      congr 1
      rw [hpe]
    rw [hT, show ∀ u v w x y z t : FreeGroup (Σ P, D.GluedFace (σ.part P)),
      u * v * w * (x * y * z * t) = u * ((v * w * x) * (y * z * t)) from
        fun u v w x y z t => by group, ← map_mul, ← map_mul, ← segmentReading_eq, ← map_mul] at h1
    by_cases hv : σ.segmentReading k e e'.head = 1
    · have hE : D.circleAt k = σ.centre → D.side k = D.side e'.head ∧
          D.leftFace (σ.part !e.part) k = D.leftFace (σ.part !e.part) e.head ∧
          D.leftFace (σ.part !e.part) k = D.leftFace (σ.part !e.part) e.out := fun hck => by
        obtain ⟨hsk, hd⟩ := hin e.part k e.slots e'.head (List.cons_ne_nil _ _)
          (SidesJoin.congr_right hje hs) hnbe (hg e (by simp))
          (hck.trans (hv'.symm.trans (circleAt_eq_of_side_eq hs))) hv
        have hb : e'.head.1 ∈ σ.part !e.part := hpe.symm ▸ hhead'
        exact ⟨hsk, σ.cross _ k _ _ hh.symm hsk.symm hhead hb hd,
          σ.cross _ k _ _ (hs.trans hsk.symm) hsk.symm hout hb hd⟩
      have hpre : D.transfer (σ.part !e.part) k e.head = 1 := by
        refine transfer_eq_one_iff.2 ?_
        by_cases hck : D.circleAt k = σ.centre
        · exact (hE hck).2.1
        · exact (σ.const _ _ _ hh.symm ((circleAt_eq_of_side_eq hh) ▸ hck) hhead).symm
      rw [hv, hpre, map_one, map_one, one_mul, one_mul] at h1
      rcases htail with ⟨rfl, hv2, -⟩ | h
      · obtain ⟨-, hje', hk'⟩ := sidesJoin_slotsOf_cons hrest
        replace hk' : D.side e'.out = D.side k' := hk'
        by_cases hck : D.circleAt k = σ.centre
        · obtain ⟨hsk, -, hk2⟩ := hE hck
          obtain ⟨hs2, hd2⟩ := hin e'.part e.out e'.slots k' (List.cons_ne_nil _ _)
            (SidesJoin.congr_right hje' hk') (by rwa [slotsOf_cons,
              show slotsOf ([] : List (Segment D)) = [] from rfl, List.append_nil] at hnb')
            (hg e' (by simp)) (hv'.trans (hck.symm.trans hc)) hv2
          refine ⟨hsk.trans (hs.symm.trans hs2), fun he => hd2 ?_⟩
          rw [hpe] at hk2
          rw [← hk2, ← coarsen_leftFace (σ.part_subset e'.part), he, coarsen_leftFace]
        · exfalso
          have hck' : D.circleAt e'.out = D.circleAt k :=
            (circleAt_eq_of_side_eq hk').trans hc.symm
          have ho : e'.out.1 ∈ σ.part !e.part := by
            rw [hpe]; exact hg.out (by simp)
          refine hck ((circleAt_eq_of_side_eq hh).trans
              (σ.separate e.part e.head e'.out ?_ hhead ho))
          exact (circleAt_eq_of_side_eq hh).symm.trans hck'.symm
      · exact absurd h1 h.ne_one
    · exfalso
      have hst : StartsIn e.part (σ.inj e.part (σ.segmentReading k e e'.head) *
          (σ.inj e'.part (D.transfer (σ.part e'.part) e.out e'.head * σ.inner e') *
            σ.segmentsReading e'.out es k')) := by
        refine startsIn_inj_mul hv ?_
        rcases htail with ⟨-, -, h⟩ | h
        · exact Or.inl h
        · exact Or.inr ⟨e'.part, Ne.symm hp, h⟩
      by_cases h2 : D.transfer (σ.part !e.part) k e.head = 1
      · rw [h2, map_one, one_mul] at h1
        exact hst.ne_one h1
      · exact (startsIn_inj_mul h2 (Or.inr ⟨e.part, by simp, hst⟩)).ne_one h1

/-- The later segments of a joined list are joined from some slot. -/
theorem exists_sidesJoin_suffix {pre : List (Segment D)} :
    ∀ {k}, D.SidesJoin k (slotsOf (pre ++ es)) k' → ∃ q, D.SidesJoin q (slotsOf es) k' := by
  induction pre with
  | nil => exact fun {k} h => ⟨k, h⟩
  | cons e pre ih => exact fun {k} h => ih (sidesJoin_slotsOf_cons (by simpa using h)).2.2

/-- Segments that read trivially run from one face of a side to another one. -/
theorem concl_of_segments (hin : ∀ P, D.PathsInject (σ.part P)) :
    ∀ n (es : List (Segment D)), es.length ≤ n → es ≠ [] → σ.Good es →
      D.SidesJoin k (slotsOf es) k' → D.NoBacktrack (slotsOf es) →
      D.circleAt k = D.circleAt k' → σ.segmentsReading k es k' = 1 →
      D.side k = D.side k' ∧ D.leftFace S k ≠ D.leftFace S k' := by
  intro n
  induction n with
  | zero => intro es hl hne; exact absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)) hne
  | succ n ih =>
    intro es hl hne hg hjoin hnb hc h1
    by_cases hJ : ∀ pre e₁ e₂ post, es = pre ++ e₁ :: e₂ :: post → e₁.part = e₂.part →
      D.leftFace (σ.part !e₁.part) e₁.out ≠ D.leftFace (σ.part !e₁.part) e₂.head
    swap
    · push Not at hJ
      obtain ⟨pre, ⟨P, x₁, t₁⟩, ⟨P₂, x₂, t₂⟩, post, rfl, hp, hd⟩ := hJ
      dsimp only at hp hd
      subst hp
      refine ih (pre ++ BandSplit.join ⟨P, x₁, t₁⟩ ⟨P, x₂, t₂⟩ :: post) ?_ (by simp)
        (Good.join rfl hg) ?_ ?_ hc ?_
      · simp at hl ⊢; omega
      · simpa [slotsOf, BandSplit.join, Segment.slots] using hjoin
      · simpa [slotsOf, BandSplit.join, Segment.slots] using hnb
      · rw [← h1]
        refine segmentsReading_congr (fun q => ?_) pre k
        rw [segmentsReading_join _ rfl, segmentsReading, segmentsReading]
        obtain ⟨q', hq'⟩ := exists_sidesJoin_suffix hjoin
        have hjs : D.side (Segment.out ⟨P, x₁, t₁⟩) = D.side x₂ :=
          (sidesJoin_slotsOf_cons (sidesJoin_slotsOf_cons hq').2.2).1
        rw [hom_transfer_left hjs (hg.out (e := ⟨P, x₁, t₁⟩) (by simp)),
          transfer_eq_one_iff.2 hd, map_one, mul_one]
        simp [mul_assoc]
    by_cases hK : ∀ pre e₁ e e₂ post, es = pre ++ e₁ :: e :: e₂ :: post →
        σ.segmentReading e₁.out e e₂.head ≠ 1
    · exact concl_of_joined hin hne hg ⟨hJ, hK⟩ hjoin hnb hc h1
    push Not at hK
    obtain ⟨pre, ⟨P₁, x₁, t₁⟩, e, ⟨P₂, x₂, t₂⟩, post, rfl, hv⟩ := hK
    obtain ⟨q', hq'⟩ := exists_sidesJoin_suffix hjoin
    obtain ⟨hq, hj₁, hq1⟩ := sidesJoin_slotsOf_cons hq'
    obtain ⟨hs1, hje, hq2⟩ := sidesJoin_slotsOf_cons hq1
    have hs2 : D.side e.out = D.side x₂ := (sidesJoin_slotsOf_cons hq2).1
    set e₁ : Segment D := ⟨P₁, x₁, t₁⟩ with he₁
    set e₂ : Segment D := ⟨P₂, x₂, t₂⟩ with he₂
    have hnbe : D.NoBacktrack e.slots := by
      rw [slotsOf, List.flatMap_append] at hnb
      have := hnb.right_of_append
      simp only [List.flatMap_cons] at this
      exact this.right_of_append.left_of_append
    have hEin := hg.head (e := e) (by simp)
    have hEout := hg.out (e := e) (by simp)
    have hA := hg.out (e := e₁) (by simp)
    have hB := hg.head (e := e₂) (by simp)
    have hcirc : ∀ f g : Segment D, f ∈ pre ++ e₁ :: e :: e₂ :: post →
        g ∈ pre ++ e₁ :: e :: e₂ :: post → D.side f.out = D.side g.head →
        (f.part = g.part → D.leftFace (σ.part !f.part) f.out ≠ D.leftFace (σ.part !f.part) g.head)
          → D.circleAt f.out = σ.centre := by
      intro f g hf hg' hs hd
      by_cases hp : f.part = g.part
      · by_contra hcc
        exact hd hp (σ.const _ _ _ hs hcc (hg.out hf))
      · have h2 := hg.head hg'
        rw [(not_eq_of_ne hp : (!f.part) = g.part).symm] at h2
        exact σ.separate _ _ _ (circleAt_eq_of_side_eq hs) (hg.out hf) h2
    have hd1 : e₁.part = e.part → D.leftFace (σ.part !e₁.part) e₁.out ≠
        D.leftFace (σ.part !e₁.part) e.head := hJ pre e₁ e (e₂ :: post) rfl
    have hd2 : e.part = e₂.part → D.leftFace (σ.part !e.part) e.out ≠
        D.leftFace (σ.part !e.part) e₂.head := hJ (pre ++ [e₁]) e e₂ post (by simp)
    have hc12 : D.circleAt e₁.out = D.circleAt e₂.head := by
      rw [hcirc e₁ e (by simp) (by simp) hs1 hd1, ← circleAt_eq_of_side_eq hs2,
        hcirc e e₂ (by simp) (by simp) hs2 hd2]
    obtain ⟨hsk, hdiff⟩ := hin e.part e₁.out e.slots e₂.head (List.cons_ne_nil _ _)
      (SidesJoin.congr_right hje hs2) hnbe (hg e (by simp)) hc12 hv
    -- the neighbours are in the other part
    have hp1 : P₁ ≠ e.part := fun hp => by
      have hd := hd1 hp
      have hA' : e₁.out.1 ∈ σ.part e₁.part := hA
      have hX : e.head.1 ∈ σ.part e₁.part := by rw [show e₁.part = e.part from hp]; exact hEin
      have h := σ.either _ _ _ hs1 hA' hX hd e₂.head hsk.symm
      rw [show e₁.part = e.part from hp] at h
      exact hdiff h.symm
    have hp2 : P₂ ≠ e.part := fun hp => by
      have hd := hd2 hp.symm
      have hB' : e₂.head.1 ∈ σ.part e.part := by
        rw [show e.part = e₂.part from hp.symm]; exact hB
      have h := σ.either _ _ _ hs2 hEout hB' hd
      exact hdiff ((h e₁.out (hsk.trans hs2.symm)).trans (h e₂.head hs2.symm).symm)
    obtain rfl : P₁ = !e.part := Bool.eq_not.2 hp1
    obtain rfl : P₂ = !e.part := Bool.eq_not.2 hp2
    have hAe : e₁.out.1 ∈ σ.part !e.part := hA
    have hBe : e₂.head.1 ∈ σ.part !e.part := hB
    -- the segment sees one face of the other part at both of its ends
    have hface : D.leftFace (σ.part !e.part) e.head = D.leftFace (σ.part !e.part) e.out := by
      have h1' := σ.cross e.part e₁.out e.head e₂.head hs1.symm hsk.symm hEin hBe hdiff
      have h2' := σ.cross e.part e₁.out e.out e₂.head (hs2.trans hsk.symm) hsk.symm hEout hBe hdiff
      exact h1'.symm.trans h2'
    refine ih (pre ++ BandSplit.join e₁ e₂ :: post) ?_ (by simp) (Good.join rfl
      fun f hf => hg f (by
        simp only [List.mem_append, List.mem_cons] at hf ⊢
        tauto)) ?_ ?_ hc ?_
    · simp at hl ⊢; omega
    · exact sidesJoin_drop hjoin hsk
    · exact noBacktrack_drop hnb fun h => hdiff (by rw [← h])
    · rw [← h1]
      refine segmentsReading_congr (fun q => ?_) pre k
      rw [segmentsReading_join _ rfl, segmentsReading, segmentsReading, segmentsReading,
        hom_transfer_left hs1 hAe, hom_transfer_right hs2 hBe, Bool.not_not]
      have hv1 : σ.inj e.part (D.transfer (σ.part e.part) e₁.out e.head) *
          σ.inj e.part (σ.inner e) *
          σ.inj e.part (D.transfer (σ.part e.part) e.out x₂) = 1 := by
        rw [← map_mul, ← map_mul, ← segmentReading_eq, hv, map_one]
      have hv2 : σ.inj (!e.part) (D.transfer (σ.part !e.part) e₁.out e.head) *
          σ.inj (!e.part) (D.transfer (σ.part !e.part) e.out x₂) =
          σ.inj (!e.part) (D.transfer (σ.part !e.part) e₁.out x₂) := by
        rw [← map_mul]
        simp [transfer, hface, mul_assoc]
      rw [← hv2]
      simp only [mul_assoc]
      simp only [mul_assoc] at hv1
      congr 3
      rw [← mul_assoc (σ.inj e.part _) (σ.inj e.part _), mul_assoc (σ.inj e.part _)]
      rw [show ∀ u v w x : FreeGroup (Σ P, D.GluedFace (σ.part P)),
        u * (v * (w * x)) = u * (v * w) * x from fun u v w x => by group]
      simp only [mul_assoc]
      rw [show ∀ v : FreeGroup (Σ P, D.GluedFace (σ.part P)),
        σ.inj e.part (D.transfer (σ.part e.part) e₁.out e.head) * (σ.inj e.part (σ.inner e) *
          (σ.inj e.part (D.transfer (σ.part e.part) e.out x₂) * v)) = v from fun v => by
        rw [← mul_assoc, ← mul_assoc, mul_assoc _ _ (σ.inj e.part (D.transfer _ _ _)), hv1,
            one_mul]]

variable (σ) in
/-- If band paths inject in both parts of a split they inject in the whole. -/
theorem pathsInject (hin : ∀ P, D.PathsInject (σ.part P)) : D.PathsInject S := by
  intro k L k' hL hjoin hnb hS hc h1
  classical
  let seg : Fin D.numCrossings × Fin 4 → Segment D := fun x =>
    ⟨if h : x.1 ∈ S then (σ.cover x.1 h).choose else true, x, []⟩
  have hslots : ∀ M : List (Fin D.numCrossings × Fin 4), slotsOf (M.map seg) = M := fun M => by
    induction M with
    | nil => rfl
    | cons x M ih => rw [List.map_cons, slotsOf_cons, ih]; rfl
  have hread : ∀ (M : List (Fin D.numCrossings × Fin 4)) q,
      σ.segmentsReading q (M.map seg) k' = σ.hom (D.reading S q M k') := fun M => by
    induction M with
    | nil => exact fun q => rfl
    | cons x M ih =>
      intro q
      rw [List.map_cons, segmentsReading, ih, reading, map_mul]
      simp only [seg, inner, Segment.out, Segment.slots, reading, List.getLast_singleton,
        transfer_self, map_one, mul_one]
  refine concl_of_segments hin _ (L.map seg) le_rfl (by simpa using hL) ?_ ?_ ?_ hc ?_
  · intro e he y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain rfl : y = x := List.mem_singleton.1 hy
    simp only [seg, dif_pos (hS y hx)]
    exact (σ.cover y.1 (hS y hx)).choose_spec
  · rwa [hslots]
  · rwa [hslots]
  · rw [hread, h1, map_one]

end BandSplit

end Canon.UnorientedDiagram
