import Canon.Lemmas.Links5.Proofs.SliceWord.Slice

/-!
# Coupons of a drawing

Where a drawing of the figure of a layout has a coupon, the chart of the layout shows this coupon
between the same strands.

## Main statements

* `Links5.SliceWord.isGenerator_coupon`
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5 Autonomous.WordCat
open RibbonGraphB (unitSquare)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- There is only one order from left to right. -/
theorem eq_of_isOrdered {y : ℝ} {l l' : List (Fin C.size)} (h : C.IsOrdered y l)
    (h' : C.IsOrdered y l') (hm : ∀ i, i ∈ l ↔ i ∈ l') : l = l' := by
  exact ((List.perm_ext_iff_of_nodup (nodup_of_isOrdered h) (nodup_of_isOrdered h')).2
    hm).eq_of_pairwise (fun _ _ _ _ hab hba => absurd hba hab.not_gt) h h'

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Strands in order between those of two lists. -/
theorem isOrdered_insert {t : ℝ} {A l B : List (Fin C.size)} (hAB : C.IsOrdered t (A ++ B))
    (hl : C.IsOrdered t l) (h : ∀ i ∈ l, (∀ a ∈ A, C.place a t 0 < C.place i t 0) ∧
      ∀ b ∈ B, C.place i t 0 < C.place b t 0) : C.IsOrdered t (A ++ l ++ B) := by
  simp only [Chart.IsOrdered, List.pairwise_append, List.mem_append] at hAB hl ⊢
  refine ⟨⟨hAB.1, hl, fun a ha i hi => (h i hi).1 a ha⟩, hAB.2.1, ?_⟩
  rintro a (ha | ha) b hb
  exacts [hAB.2.2 a ha b hb, (h a ha).2 b hb]

section Slice

variable {p s c d r : ℝ} {σ : Slab (ribbonSig V)} {A N B M M' : List (LevelStrand V)}
  {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)}
  (h : SliceWith (figure L κ ε) s c d r σ A N B K) (hM : SliceEnds N K s c d r σ.gen M M')
  (hL : L.IsAdmissible) (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
  (hκ : IsThickening L κ ε) (hp : p ≤ s) (hcalm : IsCalm L C p s)
include h hM hC hp hcalm

/-- The strands of a piece and those beside it run along different strands of the chart. -/
theorem track_ne_of_mem {a a' : LevelStrand V} (ha : a ∈ N) (ha' : a' ∈ A ++ B) {i : Fin C.size}
    (hi : track C a = some i) : track C a' ≠ some i := fun hi' => by
  obtain ⟨h₁, h₂, h₃⟩ := lo_lt_hi_of_sliceWith h hM a (by simp [ha])
  have := isOrdered_append h hM hC hp hcalm (y := a.lo) ⟨hp.trans h₂, h₁.le.trans h₃⟩ (D := [a])
    (by simpa [max_eq_right h₂] using ⟨ha, h₁.le⟩) (by simp)
  rw [strands_singleton hi] at this
  have key := List.pairwise_middle (R := fun i j => i ≠ j) (fun h => h.symm) |>.1
    (this.imp fun hij => ne_of_apply_ne (fun k => C.place k a.lo 0) hij.ne)
  refine (List.pairwise_cons.1 key).1 i ?_ rfl
  rw [← strands_append]
  exact mem_strands.2 ⟨a', ha', hi'⟩

include hL hs hκ

omit hp hcalm in
/-- A strand of the chart that passes the height of a coupon is one beside the piece. -/
theorem exists_track_of_passes {b : Fin S.numCoupons} (hb : L.coupon b 1 ∈ Icc s r)
    (hN : ∀ a ∈ N, L.coupon b 1 ∉ Icc a.lo a.hi) {i : Fin C.size}
    (hi : L.coupon b 1 ∈ Ioo (C.lo i) (C.hi i)) : ∃ a ∈ A ++ B, track C a = some i := by
  rcases visible_or hL hs hC hκ (Ioo_subset_Icc_self hi) with hv | ⟨b', hb', -, h'⟩
  · obtain ⟨a, ha, j, hj, hay, rfl | h' | h'⟩ := exists_of_visible hC h.drawn
      (exists_track_of_sliceWith h hM hL hs hC hκ) (Ioo_subset_Icc_self hi) hb hv
    · refine ⟨a, ?_, hj⟩
      simp only [List.mem_append] at ha ⊢
      exact ha.imp_left fun ha => ha.resolve_right fun ha => hN a ha hay
    · exact absurd h'.2 hi.1.ne'
    · exact absurd h'.2 hi.2.ne
  · obtain rfl : b = b' := by
      by_contra hne
      have := hκ.far b (.inr (.inl b')) (by simpa using Ne.symm hne)
      change 2 * ε < |L.coupon b' 1 - L.coupon b 1| at this
      rw [abs_sub_comm] at this
      linarith [hκ.pos]
    exact (h'.elim hi.1.ne hi.2.ne').elim

variable {q : ℝ} (hq : q ∈ Ioc d r)
include hq

/-- A coupon of the drawing is one of the layout. -/
theorem isGenerator_coupon {X Y : List (ribbonSig V).Label}
    {f : RibbonGraphB.tensorList (X.map fun a => RibbonDiagramB.signedObj a.down) ⟶
      RibbonGraphB.tensorList (Y.map fun a => RibbonDiagramB.signedObj a.down)}
    (hg : DrawsPiece N K s c d r (.box (.coupon X Y f))) :
    C.IsGenerator L.coupon S.label p q (strands C A) (strands C B) (.coupon (boxColour f)) := by
  have hφ := exists_track_of_sliceWith h hM hL hs hC hκ
  have hlow := h.lt_low
  have hdr := h.top_lt
  have hε := hκ.pos
  obtain ⟨hcd, κ', D, T, hK, ⟨-, -, -, h0, h1, -⟩, rfl, hD, -, hT, -⟩ := hg
  obtain ⟨⟨b, hb⟩, -⟩ : (κ', Arrow.mk f) ∈
      {w ∈ (figure L κ ε).2 | ∃ q, (w.1 q).2.2 ∈ Icc s r} := by
    rw [h.drawn.2.2, hK]
    rfl
  obtain ⟨rfl, hf⟩ := Prod.mk.inj hb
  have hc : c = L.coupon b 1 - ε :=
    (h0 ⟨(0, 0), by simp [unitSquare]⟩ rfl).symm.trans (hκ.lower b _ rfl)
  have hd : d = L.coupon b 1 + ε :=
    (h1 ⟨(0, 1), by simp [unitSquare]⟩ rfl).symm.trans (hκ.upper b _ rfl)
  have hDe : ∀ a ∈ D, a.lo = s ∧ a.hi = c := hD.2.1
  have hTe : ∀ a ∈ T, a.lo = d ∧ a.hi = r := hT.2.1
  have hsides : ∀ {a i}, a ∈ A ++ B → track C a = some i → C.lo i ≤ s ∧ r ≤ C.hi i :=
    fun {a i} ha hi => by
      have hT := tracks_of_track hi
      rcases List.mem_append.1 ha with ha | ha
      · exact ⟨hT.lo_le.trans (h.left.2.1 a ha).1.le, (h.left.2.1 a ha).2.ge.trans hT.le_hi⟩
      · exact ⟨hT.lo_le.trans (h.right.2.1 a ha).1.le, (h.right.2.1 a ha).2.ge.trans hT.le_hi⟩
  have hpass : ∀ {a i}, a ∈ D ++ T → track C a = some i →
      L.coupon b 1 ∉ Ioo (C.lo i) (C.hi i) := fun {a i} ha hi hmem => by
    obtain ⟨a', ha', hi'⟩ := exists_track_of_passes h hM hL hs hC hκ (b := b)
      ⟨by linarith, by linarith⟩ (fun a ha hab => by
        rcases List.mem_append.1 ha with ha | ha
        · linarith [hab.2, (hDe a ha).2]
        · linarith [hab.1, (hTe a ha).1]) hmem
    exact track_ne_of_mem h hM hC hp hcalm ha ha' hi hi'
  have near : ∀ n, |L.pos n 1 - L.coupon b 1| ≤ ε → L.pos n = L.coupon b := fun n hn => by
    by_contra hne
    linarith [hκ.far b n fun e => hne (by rw [e]; rfl)]
  have hDhi : ∀ {a i}, a ∈ D → track C a = some i →
      C.hi i = L.coupon b 1 ∧ C.place i (L.coupon b 1) = L.coupon b := fun {a i} ha hi => by
    have h₁ := (tracks_of_track hi).lo_le
    have h₂ := (tracks_of_track hi).le_hi
    rw [(hDe a ha).1] at h₁
    rw [(hDe a ha).2] at h₂
    have h₃ : C.hi i ≤ L.coupon b 1 := by
      by_contra! h₃
      exact hpass (List.mem_append_left _ ha) hi ⟨by linarith, h₃⟩
    obtain ⟨-, n, hn, hn'⟩ := hC.exists_nodes hs i
    have e := near n (by rw [hn, abs_le]; constructor <;> linarith)
    rw [e] at hn hn'
    exact ⟨hn.symm, hn ▸ hn'.symm⟩
  have hTlo : ∀ {a i}, a ∈ T → track C a = some i →
      C.lo i = L.coupon b 1 ∧ C.place i (L.coupon b 1) = L.coupon b := fun {a i} ha hi => by
    have h₁ := (tracks_of_track hi).lo_le
    have h₂ := (tracks_of_track hi).le_hi
    rw [(hTe a ha).1] at h₁
    rw [(hTe a ha).2] at h₂
    have h₃ : L.coupon b 1 ≤ C.lo i := by
      by_contra! h₃
      exact hpass (List.mem_append_right _ ha) hi ⟨h₃, by linarith⟩
    obtain ⟨⟨n, hn, hn'⟩, -⟩ := hC.exists_nodes hs i
    have e := near n (by rw [hn, abs_le]; constructor <;> linarith)
    rw [e] at hn hn'
    exact ⟨hn.symm, hn ▸ hn'.symm⟩
  have hall : ∀ {i}, C.lo i ≤ r → p ≤ C.hi i → ∃ a, (a ∈ A ++ B ∨ a ∈ D ∨ a ∈ T) ∧
      track C a = some i := fun {i} h₁ h₂ => by
    obtain ⟨a, ha, hi⟩ := mem_strands.1 (mem_strands_of_reaches h hM hL hs hC hκ hcalm h₁ h₂)
    refine ⟨a, ?_, hi⟩
    simp only [List.mem_append] at ha ⊢
    tauto
  have hbelow : strands C D = legsBelow strand b := by
    refine eq_of_isOrdered (y := c) (isOrdered_strands (fun a ha => ?_)
      (hD.sorted (right_mem_Icc.2 hlow.le)))
      (isOrdered_legsBelow hL hs hC hκ ⟨hc.ge, by linarith⟩).1 fun i => ?_
    · rw [(hDe a ha).1, (hDe a ha).2]
      exact right_mem_Icc.2 hlow.le
    · rw [mem_legsBelow hL hs hC hκ, mem_strands]
      refine ⟨fun ⟨a, ha, hi⟩ => (hDhi ha hi).1, fun he => ?_⟩
      have hlt := hC.lo_lt_hi i
      obtain ⟨a, ha | ha | ha, hi⟩ := hall (i := i) (by linarith) (by linarith)
      · linarith [(hsides ha hi).2]
      · exact ⟨a, ha, hi⟩
      · linarith [(hTlo ha hi).1]
  have habove : strands C T = legsAbove strand b := by
    refine eq_of_isOrdered (y := d) (isOrdered_strands (fun a ha => ?_)
      (hT.sorted (left_mem_Icc.2 hdr.le)))
      (isOrdered_legsAbove hL hs hC hκ ⟨by linarith, hd.le⟩).1 fun i => ?_
    · rw [(hTe a ha).1, (hTe a ha).2]
      exact left_mem_Icc.2 hdr.le
    · rw [mem_legsAbove hL hs hC hκ, mem_strands]
      refine ⟨fun ⟨a, ha, hi⟩ => (hTlo ha hi).1, fun he => ?_⟩
      have hlt := hC.lo_lt_hi i
      obtain ⟨a, ha | ha | ha, hi⟩ := hall (i := i) (by linarith) (by linarith)
      · linarith [(hsides ha hi).1]
      · linarith [(hDhi ha hi).1]
      · exact ⟨a, ha, hi⟩
  have hX : (strands C D).map C.strandEnd = X.map ULift.down := by
    rw [map_strands fun a ha => hφ a (by simp [ha]), hD.1]
  have hY : (strands C T).map C.strandEnd = Y.map ULift.down := by
    rw [map_strands fun a ha => hφ a (by simp [ha]), hT.1]
  have hside : ∀ {z : Point}, seen z ∈ range (κ b) → z 1 ∈ Icc s r →
      (∀ i ∈ strands C A, C.place i (z 1) 0 < z 0) ∧
        ∀ i ∈ strands C B, z 0 < C.place i (z 1) 0 := by
    rintro z ⟨x, hx⟩ hz
    have key := h.coupons (κ b, Arrow.mk f) (by rw [hK]; rfl) x
    change (∀ a ∈ A, (a.place (κ b x).2.2).2 < (κ b x).2.1) ∧
      ∀ a ∈ B, (κ b x).2.1 < (a.place (κ b x).2.2).2 at key
    rw [hx] at key
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> obtain ⟨a, ha, hi⟩ := mem_strands.1 hi
    · rw [(tracks_of_track hi).place_zero (by rwa [(h.left.2.1 a ha).1, (h.left.2.1 a ha).2])]
      exact key.1 a ha
    · rw [(tracks_of_track hi).place_zero (by rwa [(h.right.2.1 a ha).1, (h.right.2.1 a ha).2])]
      exact key.2 a ha
  have hsides' : ∀ t ∈ Icc p r, C.IsOrdered t (strands C A ++ strands C B) := fun t ht => by
    have := isOrdered_append h hM hC hp hcalm ht (D := []) (by simp) .nil
    rwa [List.append_nil, strands_append] at this
  have hlow' : ∀ t ∈ Ico p (L.coupon b 1),
      C.IsOrdered t (strands C A ++ strands C D ++ strands C B) := fun t ht => by
    rcases le_or_gt t c with htc | htc
    · have ht' : max s t ∈ Icc s c := ⟨le_max_left _ _, max_le hlow.le htc⟩
      rw [← strands_append, ← strands_append]
      exact isOrdered_append h hM hC hp hcalm ⟨ht.1, by linarith⟩ (fun a ha =>
        ⟨List.mem_append_left _ ha, by rwa [(hDe a ha).1, (hDe a ha).2]⟩) (hD.sorted ht')
    · obtain ⟨h₁, h₂⟩ := isOrdered_legsBelow hL hs hC hκ (c := b) (y := t) ⟨by linarith, ht.2⟩
      rw [← hbelow] at h₁ h₂
      refine isOrdered_insert (hsides' t ⟨ht.1, by linarith [ht.2]⟩) h₁ fun i hi => ?_
      obtain ⟨a, ha, hi'⟩ := mem_strands.1 hi
      have e : C.place i t 1 = t := (hC.isGraphs i).2.2 t
        ⟨by linarith [(lo_le_of_mem h hM hp hcalm (by simp [ha]) (hDe a ha).1 hi').1, ht.1],
          by linarith [(hDhi ha hi').1, ht.2]⟩
      have := hside (h₂ i hi) (by rw [e]; constructor <;> linarith [ht.2])
      rwa [e] at this
  have hhigh' : ∀ t ∈ Ioc (L.coupon b 1) q,
      C.IsOrdered t (strands C A ++ strands C T ++ strands C B) := fun t ht => by
    have htr := ht.2.trans hq.2
    rcases le_or_gt d t with htd | htd
    · have ht' : max s t ∈ Icc d r := ⟨le_max_of_le_right htd, max_le (by linarith) htr⟩
      rw [← strands_append, ← strands_append]
      exact isOrdered_append h hM hC hp hcalm ⟨by linarith, htr⟩ (fun a ha =>
        ⟨List.mem_append_right _ ha, by rwa [(hTe a ha).1, (hTe a ha).2]⟩) (hT.sorted ht')
    · obtain ⟨h₁, h₂⟩ := isOrdered_legsAbove hL hs hC hκ (c := b) (y := t) ⟨ht.1, by linarith⟩
      rw [← habove] at h₁ h₂
      refine isOrdered_insert (hsides' t ⟨by linarith [ht.1], htr⟩) h₁ fun i hi => ?_
      obtain ⟨a, ha, hi'⟩ := mem_strands.1 hi
      have e : C.place i t 1 = t := (hC.isGraphs i).2.2 t ⟨by linarith [(hTlo ha hi').1, ht.1],
        htr.trans ((hTe a ha).2.ge.trans (tracks_of_track hi').le_hi)⟩
      have := hside (h₂ i hi) (by rw [e]; constructor <;> linarith [ht.1])
      rwa [e] at this
  refine ⟨b, strands C D, strands C T, eq_of_labelArrow_eq ?_ ?_ ?_,
    ⟨by linarith, by linarith [hq.1]⟩, fun b' hb' => ?_, hX, hY, ?_, ?_, ?_, ?_, ?_, ?_, hlow',
    hhigh'⟩
  · rw [← map_legsBelow hL hC, ← hbelow, hX]
  · rw [← map_legsAbove hL hC, ← habove, hY]
  · exact hf.trans (labelArrow_boxColour f).symm
  · have hb₁ : s ≤ L.coupon b' 1 := by
      by_contra! hlt
      exact hcalm.noCoupon b' ⟨hb'.1, hlt.le⟩
    have := mem_of_height_mem hκ h.drawn ⟨hb₁, hb'.2.trans hq.2⟩
    rw [hK] at this
    have hκb : κ b' = κ b := congrArg Prod.fst this
    have h₁ := hκ.lower b' ⟨(0, 0), by simp [unitSquare]⟩ rfl
    rw [hκb, hκ.lower b _ rfl, sub_left_inj] at h₁
    simpa using eq_coupon hκ (n := .inr (.inl b')) h₁.symm
  · intro i hi
    obtain ⟨a, ha, hi⟩ := mem_strands.1 hi
    exact ⟨(lo_le_of_mem h hM hp hcalm (by simp [ha]) (hDe a ha).1 hi).1, (hDhi ha hi).1⟩
  · intro i hi
    obtain ⟨a, ha, hi⟩ := mem_strands.1 hi
    exact ⟨(hTlo ha hi).1, hq.2.trans ((hTe a ha).2.ge.trans (tracks_of_track hi).le_hi)⟩
  · intro i hi
    rw [← strands_append] at hi
    obtain ⟨a, ha, hi⟩ := mem_strands.1 hi
    exact (List.mem_append.1 ha).elim (fun ha => (hDhi ha hi).2) fun ha => (hTlo ha hi).2
  · have h₁ := hlow' p ⟨le_rfl, by linarith⟩
    have h₂ := hhigh' q ⟨by linarith [hq.1], le_rfl⟩
    refine ⟨?_, fun i h₁ h₂ => ?_⟩
    · have hdisj : ∀ i ∈ strands C D, ∀ j ∈ strands C T, i ≠ j := by
        rintro i hi _ hj rfl
        obtain ⟨a, ha, hi⟩ := mem_strands.1 hi
        obtain ⟨a', ha', hj⟩ := mem_strands.1 hj
        exact (hC.lo_lt_hi i).ne ((hTlo ha' hj).1.trans (hDhi ha hi).1.symm)
      have n₁ := nodup_of_isOrdered h₁
      have n₂ := nodup_of_isOrdered h₂
      simp only [List.nodup_append, List.mem_append] at n₁ n₂ ⊢
      refine ⟨⟨n₁.1, n₂.1.2.1, ?_⟩, n₁.2.1, ?_⟩
      · rintro i (hi | hi) j hj
        exacts [n₂.1.2.2 i hi j hj, hdisj i hi j hj]
      · rintro i (hi | hi) j hj
        exacts [n₁.2.2 i hi j hj, n₂.2.2 i (.inr hi) j hj]
    · obtain ⟨a, ha, hi⟩ := hall (h₁.trans hq.2) h₂
      simp only [List.mem_append, mem_strands] at ha ⊢
      rcases ha with (ha | ha) | ha | ha
      exacts [.inl (.inl (.inl ⟨a, ha, hi⟩)), .inr ⟨a, ha, hi⟩, .inl (.inl (.inr ⟨a, ha, hi⟩)),
        .inl (.inr ⟨a, ha, hi⟩)]
  · exact (hside (hκ.centre b) ⟨by linarith, by linarith⟩).1
  · exact (hside (hκ.centre b) ⟨by linarith, by linarith⟩).2

end Slice

end Links5.SliceWord
