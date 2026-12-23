import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedArc
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.LegCrossings
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Strand
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.TracedSort

/-!
# The sorting of the legs traced

A link that runs along the strands of the legs, at any places `D` of `n` strands in the disc, and
has over their places no other points than theirs, traces the word that sorts the bundles: each
strand waits at the height of the last step in which it moved.

## Main definitions

* `Canon.ChainMail.lineHeight`, `Canon.ChainMail.meetPoint`: the points on the lines between the
  steps and at the crossings.

## Main results

* `Canon.ChainMail.traced_legs`;
* `Canon.ChainMail.exists_mem_legCrossings`, `Canon.ChainMail.legCrossings_nodup`: the crossings
  are all double points there, each once.
-/

noncomputable section

namespace Canon.ChainMail

open Set SlicedTangle

universe u v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {β : Type u} [DecidableEq β] {n : ℕ} (D : Fin n → ℝ × ℝ) (L L' : List β)

/-- The entry is moved by the step `k`. -/
def IsMoved (k : ℕ) (y : β) : Prop :=
  ∃ z ∈ L, IsPassed L L' k z ∧ (y = z ∨ L'[k]? = some y)

open Classical in
/-- The height at which a strand waits on the line before the step `k`. -/
def lineHeight : ℕ → β → ℝ
  | 0, _ => stepStart 0
  | k + 1, y => if IsMoved L L' k y then stepStart (k + 1) else lineHeight k y

/-- The point of a strand on the line before the step `k`. -/
def linePoint (k : ℕ) (a : β × Fin n) : E := legStrand D L L' a.1 a.2 (lineHeight L L' k a.1)

open Classical in
/-- The height at which the shadows of two strands meet. -/
def meetHeight (a b : β × Fin n) : ℝ :=
  if h : ∃ t, 3 / 2 ≤ t ∧ legShadow L L' a.1 (D a.2).1 t =
      legShadow L L' b.1 (D b.2).1 t then h.choose else 0

/-- The point of the passed strand `a` over the wanted strand `b`. -/
def meetPoint (a b : β × Fin n) : E := legStrand D L L' a.1 a.2 (meetHeight D L L' a b)

/-- The point of the wanted strand `b` under the passed strand `a`. -/
def meetPointBelow (a b : β × Fin n) : E := legStrand D L L' b.1 b.2 (meetHeight D L L' a b)

variable {D L L'}

theorem groundPoint_legStrand (x : β) (m : Fin n) (h : ℝ) :
    groundPoint (legStrand D L L' x m h) = (legShadow L L' x (D m).1 h, h) := by
  simp [groundPoint, legStrand, legPoint, legShadow]

theorem hasDerivAt_groundPoint_legStrand (x : β) (m : Fin n) (h : ℝ) :
    HasDerivAt (fun s => groundPoint (legStrand D L L' x m s))
      (deriv (legShadow L L' x (D m).1) h, 1) h := by
  simp only [groundPoint_legStrand]
  exact ((contDiff_legShadow x _).differentiable (by simp) h).hasDerivAt.prodMk (hasDerivAt_id' h)

theorem stepStart_mono : Monotone stepStart := fun i j h => by
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  simp only [stepStart]
  linarith

theorem lineHeight_mem (k : ℕ) (y : β) :
    ∃ j ≤ k, lineHeight L L' k y = stepStart j := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    rw [lineHeight]
    split_ifs
    · exact ⟨k + 1, le_rfl, rfl⟩
    · obtain ⟨j, hj, e⟩ := ih
      exact ⟨j, hj.trans k.le_succ, e⟩

theorem lineHeight_le (k : ℕ) (y : β) :
    lineHeight L L' k y ≤ stepStart k ∧ 25 ≤ lineHeight L L' k y := by
  obtain ⟨j, hj, e⟩ := lineHeight_mem (L := L) (L' := L') k y
  rw [e]
  exact ⟨stepStart_mono hj, twentyFive_le_stepStart j⟩

theorem stepStart_le_lineHeight {m k : ℕ} {y : β} (hmk : m < k) (h : IsMoved L L' m y) :
    stepStart (m + 1) ≤ lineHeight L L' k y := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [lineHeight]
    split_ifs with hk
    · exact stepStart_mono hmk
    · rcases (Nat.lt_succ_iff.1 hmk).eq_or_lt with rfl | hlt
      exacts [absurd h hk, ih hlt]

variable (hD : IsStrandPlacement D) (hp : L.Perm L') (hn : L'.Nodup)
include hD hp hn

/-- Where two strands' shadows meet, one is wanted and passes the other in one step. -/
theorem exists_step {a b : β × Fin n} (ha : a.1 ∈ L) (hb : b.1 ∈ L) (hab : a ≠ b) {h : ℝ}
    (hh : 3 / 2 ≤ h) (e : legShadow L L' a.1 (D a.2).1 h =
      legShadow L L' b.1 (D b.2).1 h) :
    ∃ (m : ℕ) (hm : m < L'.length), h ∈ Ioo (stepStart m + 1 / 4) (stepStart m + 3 / 4) ∧
      ((a.1 = L'[m] ∧ IsPassed L L' m b.1) ∨ (b.1 = L'[m] ∧ IsPassed L L' m a.1)) := by
  refine exists_step_of_legShadow_eq hp hn ha hb (fun exy => hab ?_) (hD.abs_fst_le _)
    (hD.abs_fst_le _) hh e
  rw [exy, legShadow_inj] at e
  exact Prod.ext exy (hD.strictMono.injective e)

/-- The meeting of a passed strand and a wanted one. -/
theorem meetHeight_spec {k : ℕ} (hk : k < L'.length) {a b : β × Fin n} (ha : a.1 ∈ L)
    (hpass : IsPassed L L' k a.1) (hb : b.1 = L'[k]) :
    meetHeight D L L' a b ∈ Ioo (stepStart k + 1 / 4) (stepStart k + 3 / 4) ∧
      legShadow L L' a.1 (D a.2).1 (meetHeight D L L' a b) =
        legShadow L L' b.1 (D b.2).1 (meetHeight D L L' a b) ∧
      ∀ t, 3 / 2 ≤ t → legShadow L L' a.1 (D a.2).1 t =
        legShadow L L' b.1 (D b.2).1 t → t = meetHeight D L L' a b := by
  obtain ⟨t₀, ⟨h₀, e₀⟩, huniq⟩ := existsUnique_legShadow_eq hp hn hk ha hpass
    (hD.abs_fst_le b.2) (hD.abs_fst_le a.2)
  have hex : ∃ t, 3 / 2 ≤ t ∧ legShadow L L' a.1 (D a.2).1 t =
      legShadow L L' b.1 (D b.2).1 t := ⟨t₀, h₀, by rw [hb]; exact e₀.symm⟩
  obtain ⟨hs, es⟩ := hex.choose_spec
  have hval : meetHeight D L L' a b = t₀ := by
    rw [meetHeight, dif_pos hex]
    exact huniq _ ⟨hs, (congrArg (fun z => legShadow L L' z _ _) hb).symm.trans es.symm⟩
  have hbL : b.1 ∈ L := hb ▸ hp.mem_iff.2 (List.getElem_mem hk)
  have hne : a ≠ b := fun e => by
    obtain ⟨_, -, hlt⟩ := hpass
    rw [e, hb] at hlt
    exact lt_irrefl _ hlt
  rw [hval]
  refine ⟨?_, by rw [hb]; exact e₀.symm, fun t ht e => huniq t ⟨ht, by rw [hb] at e; exact e.symm⟩⟩
  obtain ⟨m, hm, hwin, hpair⟩ := exists_step hD hp hn ha hbL hne h₀ (by rw [hb]; exact e₀.symm)
  obtain rfl : m = k := by
    refine step_unique hn hk hm hpass ?_
    rcases hpair with ⟨e, q⟩ | ⟨e, q⟩
    · exact .inr ⟨e.symm, hb ▸ q⟩
    · exact .inl ⟨e.symm.trans hb, q⟩
  exact hwin

variable {K : Link}
  (hfib : ∀ a : β × Fin n, a.1 ∈ L → ∀ h ∈ Icc (25 : ℝ) (stepStart L'.length), ∀ q ∈ K.image,
    groundPoint q = groundPoint (legStrand D L L' a.1 a.2 h) →
      ∃ b : β × Fin n, b.1 ∈ L ∧ q = legStrand D L L' b.1 b.2 h)
include hfib

/-- A strand above the line before the step `k`, up to the end of the step, is simple but at its
meetings in the step. -/
theorem isSimplePoint_legStrand {k : ℕ} (hk : k < L'.length) {a : β × Fin n} (ha : a.1 ∈ L)
    {h : ℝ} (h₀ : lineHeight L L' k a.1 < h) (h₁ : h ≤ stepStart (k + 1))
    (hmeet : ∀ b, b.1 ∈ L →
      (b.1 = L'[k] ∧ IsPassed L L' k a.1 → h ≠ meetHeight D L L' a b) ∧
      (a.1 = L'[k] ∧ IsPassed L L' k b.1 → h ≠ meetHeight D L L' b a)) :
    K.IsSimplePoint (legStrand D L L' a.1 a.2 h) := by
  refine Link.isSimplePoint_of_forall fun q hq eq => ?_
  have h25 : 25 ≤ h := (lineHeight_le k a.1).2.trans h₀.le
  obtain ⟨b, hb, rfl⟩ := hfib a ha h ⟨h25, h₁.trans (stepStart_mono hk)⟩ q hq eq
  by_contra hne
  have hab : a ≠ b := fun e => hne (by rw [e])
  simp only [groundPoint_legStrand, Prod.mk.injEq, and_true] at eq
  obtain ⟨m, hm, hwin, hpair⟩ := exists_step hD hp hn ha hb hab (by linarith) eq.symm
  have hmk : m ≤ k := by
    by_contra hlt
    have := stepStart_mono (Nat.succ_le_of_lt (not_le.1 hlt))
    linarith [hwin.1]
  rcases hmk.eq_or_lt with rfl | hmk
  · rcases hpair with hab' | hab'
    · exact (hmeet b hb).2 hab'
        ((meetHeight_spec hD hp hn hm hb hab'.2 hab'.1).2.2 h (by linarith) eq)
    · exact (hmeet b hb).1 hab'
        ((meetHeight_spec hD hp hn hm ha hab'.2 hab'.1).2.2 h (by linarith) eq.symm)
  · have hmv : IsMoved L L' m a.1 := by
      rcases hpair with ⟨e, q⟩ | ⟨e, q⟩
      · exact ⟨b.1, hb, q, .inr (by rw [e, List.getElem?_eq_getElem])⟩
      · exact ⟨a.1, ha, q, .inl rfl⟩
    have := stepStart_le_lineHeight hmk hmv
    have : stepStart (m + 1) = stepStart m + 1 := by simp [stepStart]; ring
    linarith [hwin.2]

/-- Between the line before a step and the step a strand is simple. -/
theorem isSimplePoint_above_line {k : ℕ} (hk : k ≤ L'.length) {a : β × Fin n} (ha : a.1 ∈ L)
    {h : ℝ} (h₀ : lineHeight L L' k a.1 < h) (h₁ : h ≤ stepStart k) :
    K.IsSimplePoint (legStrand D L L' a.1 a.2 h) := by
  refine Link.isSimplePoint_of_forall fun q hq eq => ?_
  have h25 : 25 ≤ h := (lineHeight_le k a.1).2.trans h₀.le
  obtain ⟨b, hb, rfl⟩ := hfib a ha h ⟨h25, h₁.trans (stepStart_mono hk)⟩ q hq eq
  by_contra hne
  simp only [groundPoint_legStrand, Prod.mk.injEq, and_true] at eq
  obtain ⟨m, hm, hwin, hpair⟩ :=
    exists_step hD hp hn ha hb (fun e => hne (by rw [e])) (by linarith) eq.symm
  have hmk : m < k := by
    by_contra hlt
    linarith [hwin.1, stepStart_mono (not_lt.1 hlt)]
  have hmv : IsMoved L L' m a.1 := by
    rcases hpair with ⟨e, q⟩ | ⟨e, q⟩
    · exact ⟨b.1, hb, q, .inr (by rw [e, List.getElem?_eq_getElem])⟩
    · exact ⟨a.1, ha, q, .inl rfl⟩
  have := stepStart_le_lineHeight hmk hmv
  have : stepStart (m + 1) = stepStart m + 1 := by simp [stepStart]; ring
  linarith [hwin.2]

theorem isSimplePoint_linePoint {k : ℕ} (hk : k ≤ L'.length) {a : β × Fin n} (ha : a.1 ∈ L) :
    K.IsSimplePoint (linePoint D L L' k a) := by
  obtain ⟨j, hj, e⟩ := lineHeight_mem (L := L) (L' := L') k a.1
  refine Link.isSimplePoint_of_forall fun q hq eq => ?_
  rw [linePoint, e] at eq ⊢
  obtain ⟨b, hb, rfl⟩ := hfib a ha _
    ⟨twentyFive_le_stepStart j, stepStart_mono (hj.trans hk)⟩ q hq eq
  by_contra hne
  simp only [groundPoint_legStrand, Prod.mk.injEq, and_true] at eq
  obtain ⟨m, -, hwin, -⟩ := exists_step hD hp hn ha hb (fun e => hne (by rw [e]))
    (by linarith [twentyFive_le_stepStart j]) eq.symm
  have h₀ : (m : ℝ) < j := by
    have := hwin.1
    simp only [stepStart] at this
    linarith
  have h₁ : (m : ℝ) + 1 ≤ j := by exact_mod_cast (show m < j by exact_mod_cast h₀)
  have := hwin.2
  simp only [stepStart] at this
  linarith

omit hfib in
/-- The passed strands stand in the order of their places. -/
theorem pairwise_passedRow {k : ℕ} (hk : k < L'.length) :
    (rowStrands (passedRow L L' k L'[k])).Pairwise fun a a' =>
      16 * (slot L L' k a.1 : ℝ) + (D a.2).1 <
        16 * (slot L L' k a'.1 : ℝ) + (D a'.2).1 := by
  have hmono := fun {i j : Fin n} (h : i < j) => hD.strictMono h
  have hd := sortedRow_nodup hp hn k
  have hs : (passedRow L L' k L'[k]).Pairwise fun y y' => slot L L' k y < slot L L' k y' := by
    obtain ⟨A, B, eA, -, hA⟩ := sortedRow_step hp hn hk
    have hA' : passedRow L L' k L'[k] = A := by
      rw [passedRow, eA, List.idxOf_append_of_notMem hA, List.idxOf_cons_self, Nat.add_zero,
        List.take_left]
    rw [hA', List.pairwise_iff_getElem]
    rw [sortedRow, eA] at hd
    intro i j hi hj hij
    have hval : ∀ i (hi : i < A.length), slot L L' k A[i] = k + i := fun i hi => by
      have hnot : A[i] ∉ L'.take k := fun h =>
        List.disjoint_of_nodup_append hd h (List.mem_append_left _ (List.getElem_mem hi))
      rw [slot, sortedRow, eA, List.idxOf_append_of_notMem hnot,
        List.idxOf_append_of_mem (List.getElem_mem hi), List.length_take_of_le hk.le,
        (List.nodup_append.1 (List.nodup_append.1 hd).2.1).1.idxOf_getElem]
    rw [hval i hi, hval j hj]
    omega
  rw [rowStrands, List.pairwise_flatMap]
  refine ⟨fun y _ => ?_, hs.imp fun {y y'} hlt a ha a' ha' => ?_⟩
  · rw [List.pairwise_ofFn]
    intro i j hij
    have := hmono hij
    simp only at this ⊢
    linarith
  · have : (slot L L' k y : ℝ) + 1 ≤ slot L L' k y' := by exact_mod_cast hlt
    have h₁ := abs_le.1 (hD.abs_fst_le a.2)
    have h₂ := abs_le.1 (hD.abs_fst_le a'.2)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha'
    simp only at h₁ h₂ ⊢
    linarith

variable {κ : Type v} {e : β × Fin n → TangleEnd κ}
  (hfollow : ∀ a : β × Fin n, a.1 ∈ L →
    K.Follows (e a).2 (legStrand D L L' a.1 a.2) (Icc 25 (stepStart L'.length)))
include hfollow

/-- Above the line before a step a strand runs by its meetings `ts` in the step to the next. -/
theorem visits_step {k : ℕ} (hk : k < L'.length) {a : β × Fin n} (ha : a.1 ∈ L)
    (hmv : IsMoved L L' k a.1) {ts : List ℝ} (hts : ts ≠ []) (hsorted : ts.Pairwise (· < ·))
    (hwin : ∀ t ∈ ts, t ∈ Ioo (stepStart k + 1 / 4) (stepStart k + 3 / 4))
    (hall : ∀ b, b.1 ∈ L →
      (b.1 = L'[k] ∧ IsPassed L L' k a.1 → meetHeight D L L' a b ∈ ts) ∧
      (a.1 = L'[k] ∧ IsPassed L L' k b.1 → meetHeight D L L' b a ∈ ts)) :
    K.Visits (e a).2 (linePoint D L L' k a) (ts.map (legStrand D L L' a.1 a.2))
      (linePoint D L L' (k + 1) a) := by
  have h₀ := lineHeight_le (L := L) (L' := L') k a.1
  have hsucc : lineHeight L L' (k + 1) a.1 = stepStart (k + 1) := by rw [lineHeight, if_pos hmv]
  have hend : stepStart (k + 1) = stepStart k + 1 := by simp [stepStart]; ring
  have hsimp := isSimplePoint_linePoint hD hp hn hfib (k := k + 1) hk ha
  rw [linePoint, hsucc] at hsimp
  rw [linePoint, linePoint, hsucc]
  refine (hfollow a ha).visits
    (Icc_subset_Icc h₀.2 (stepStart_mono hk)) hts ?_ (fun s hs hnot => ?_) hsimp
  · rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun x hx => ?_, hsorted, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · linarith [(hwin x hx).1, h₀.1]
      · rw [List.mem_singleton.1 hx]
        linarith [h₀.1]
    · rw [List.mem_singleton.1 hy]
      linarith [(hwin x hx).2]
  · exact isSimplePoint_legStrand hD hp hn hfib hk ha hs.1 hs.2.le fun b hb =>
      ⟨fun hh e => hnot (e ▸ (hall b hb).1 hh), fun hh e => hnot (e ▸ (hall b hb).2 hh)⟩

/-- **The word that sorts the bundles is traced by the legs.** -/
theorem traced_legs {ends : β → List (TangleEnd κ)}
    (he : ∀ y, ends y = List.ofFn fun m => e (y, m)) :
    Traced K (sortBundles (Coupon := NoCoupon κ) ends L L' hp).slices
      ((rowStrands L).map (linePoint D L L' 0)) ((rowStrands L').map (linePoint D L L' L'.length))
      (sortCrossings L L' (meetPoint D L L') (meetPointBelow D L L') 0) := by
  refine traced_sortBundles he hn hp (fun k hk a ha => isSimplePoint_linePoint hD hp hn hfib hk ha)
    (fun k hk a ha hnp hne => ?_) (fun k hk a ha => ?_) (fun k hk b hb => ?_)
    fun k hk a ha b hb => ?_
  · simp only [linePoint]
    rw [lineHeight, if_neg]
    rintro ⟨z, -, hz, rfl | e⟩
    · exact hnp hz
    · rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e
      exact hne e.symm
  · obtain ⟨haL, hpass⟩ := (mem_passedRow hp hn hk).1 (mem_rowStrands.1 ha)
    have hx : L'[k] ∈ L := hp.mem_iff.2 (List.getElem_mem hk)
    have hwant : ¬IsPassed L L' k L'[k] := ((slot_succ hp hn hk hx).1 rfl).2.2
    have hts : (rowStrands [L'[k]]).map (meetPoint D L L' a) =
        ((List.ofFn fun i : Fin n => (L'[k], i)).map (meetHeight D L L' a)).map
          (legStrand D L L' a.1 a.2) := by
      simp [rowStrands_singleton, List.map_ofFn, Function.comp_def, meetPoint]
    rw [hts]
    refine visits_step hD hp hn hfib hfollow hk haL ⟨a.1, haL, hpass, .inl rfl⟩
      (by simpa using a.2.pos.ne') ?_ ?_ ?_
    · rw [List.pairwise_map, List.pairwise_ofFn]
      have key : ∀ i j : Fin n, i < j →
          meetHeight D L L' a (L'[k], i) < meetHeight D L L' a (L'[k], j) := fun i j hij => by
        obtain ⟨w, ew, -⟩ := meetHeight_spec hD hp hn hk haL hpass (b := (L'[k], i)) rfl
        obtain ⟨w', ew', -⟩ := meetHeight_spec hD hp hn hk haL hpass (b := (L'[k], j)) rfl
        rw [crossing_lt_iff hp hn hk haL haL hpass hpass w w' ew.symm ew'.symm]
        linarith [hD.strictMono hij]
      exact fun i j hij => key i j hij
    · intro t ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
      refine (meetHeight_spec hD hp hn hk haL hpass ?_).1
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      rfl
    · refine fun b _ => ⟨fun ⟨e, _⟩ => List.mem_map.2 ⟨b, ?_, rfl⟩,
        fun ⟨e, _⟩ => absurd (e ▸ hpass) hwant⟩
      obtain ⟨y, i⟩ := b
      cases e
      simp
  · obtain ⟨y, i⟩ := b
    obtain rfl : y = L'[k] := by simpa using mem_rowStrands.1 hb
    set b : β × Fin n := (L'[k], i) with hbdef
    have hbL : b.1 ∈ L := hp.mem_iff.2 (List.getElem_mem hk)
    set S := rowStrands (passedRow L L' k b.1) with hS
    have hts : S.reverse.map (meetPointBelow D L L' · b) =
        (S.reverse.map (meetHeight D L L' · b)).map (legStrand D L L' b.1 b.2) := by
      simp [meetPointBelow, Function.comp_def]
    rw [hts]
    rcases eq_or_ne S [] with hnil | hne
    · have : lineHeight L L' (k + 1) b.1 = lineHeight L L' k b.1 := by
        rw [lineHeight, if_neg]
        rintro ⟨z, hz, hp', -⟩
        have := mem_rowStrands.2 (show ((z, b.2) : β × Fin n).1 ∈ passedRow L L' k b.1 from
          (mem_passedRow hp hn hk).2 ⟨hz, hp'⟩)
        rw [← hS, hnil] at this
        exact List.not_mem_nil this
      simp only [hnil, List.reverse_nil, List.map_nil, linePoint, this]
      exact .nil _
    obtain ⟨a₀, S', hSe⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨ha₀, hp₀⟩ := (mem_passedRow hp hn hk).1
      (mem_rowStrands.1 (show a₀ ∈ S by rw [hSe]; exact List.mem_cons_self))
    refine visits_step hD hp hn hfib hfollow hk hbL
      ⟨a₀.1, ha₀, hp₀, .inr (by rw [List.getElem?_eq_getElem hk])⟩ (by simp [hne]) ?_ ?_ ?_
    · rw [List.pairwise_map, List.pairwise_reverse]
      refine (pairwise_passedRow hD hp hn hk).imp_of_mem fun {a a'} ha ha' hlt => ?_
      obtain ⟨haL, hpa⟩ := (mem_passedRow hp hn hk).1 (mem_rowStrands.1 ha)
      obtain ⟨ha'L, hpa'⟩ := (mem_passedRow hp hn hk).1 (mem_rowStrands.1 ha')
      obtain ⟨w, ew, -⟩ := meetHeight_spec hD hp hn hk haL hpa (b := b) rfl
      obtain ⟨w', ew', -⟩ := meetHeight_spec hD hp hn hk ha'L hpa' (b := b) rfl
      rw [crossing_lt_iff hp hn hk ha'L haL hpa' hpa w' w ew'.symm ew.symm]
      linarith
    · intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      obtain ⟨haL, hpa⟩ := (mem_passedRow hp hn hk).1 (mem_rowStrands.1 (List.mem_reverse.1 ha))
      exact (meetHeight_spec hD hp hn hk haL hpa rfl).1
    · refine fun a haL => ⟨fun ⟨_, hb'⟩ => absurd hb' ((slot_succ hp hn hk hbL).1 rfl).2.2,
        fun ⟨_, hpa⟩ => List.mem_map.2 ⟨a, List.mem_reverse.2 ?_, rfl⟩⟩
      exact mem_rowStrands.2 ((mem_passedRow hp hn hk).2 ⟨haL, hpa⟩)
  · obtain ⟨haL, hpa⟩ := (mem_passedRow hp hn hk).1 (mem_rowStrands.1 ha)
    obtain ⟨y, i⟩ := b
    obtain rfl : y = L'[k] := by simpa using mem_rowStrands.1 hb
    set b : β × Fin n := (L'[k], i) with hbdef
    have hbL : b.1 ∈ L := hp.mem_iff.2 (List.getElem_mem hk)
    obtain ⟨hw, ew, -⟩ := meetHeight_spec hD hp hn hk haL hpa (b := b) rfl
    set h := meetHeight D L L' a b
    have hI : h ∈ Icc 25 (stepStart L'.length) := by
      have h₁ := stepStart_mono (Nat.succ_le_of_lt hk)
      have h₂ : stepStart (k + 1) = stepStart k + 1 := by simp [stepStart]; ring
      constructor <;> linarith [hw.1, hw.2, twentyFive_le_stepStart k]
    refine ⟨?_, ?_, ?_⟩
    · simp only [meetPoint, meetPointBelow, groundPoint_legStrand]
      exact Prod.ext ew rfl
    · simp only [meetPoint, meetPointBelow, legStrand, legPoint, if_true]
      simpa using legLift_add_lt hp hn hk hpa hw (hD.abs_snd_le b.2)
        (hD.abs_snd_le a.2)
    · refine Link.Follows.turnsLeft (hfollow a haL) (hfollow b hbL) hI hI
        (hasDerivAt_groundPoint_legStrand a.1 a.2 h)
        (hasDerivAt_groundPoint_legStrand b.1 b.2 h) ?_
      obtain ⟨d, hd, hder⟩ := exists_legShadow_deriv_neg hp hn hk haL hpa hw
        (D b.2).1 (D a.2).1
      have := hder.unique ((((contDiff_legShadow b.1 _).differentiable (by simp) h).hasDerivAt).sub
        (((contDiff_legShadow a.1 _).differentiable (by simp) h).hasDerivAt))
      simp only [Link.planeCross]
      linarith

omit hfollow

/-- Between the first and the last line every double point on a leg is a crossing of a step. -/
theorem exists_mem_legCrossings {a : β × Fin n} (ha : a.1 ∈ L) {h : ℝ}
    (hh : h ∈ Icc 25 (stepStart L'.length))
    (hd : ¬K.IsSimplePoint (legStrand D L L' a.1 a.2 h)) :
    ∃ x ∈ sortCrossings L L' (meetPoint D L L') (meetPointBelow D L L') 0,
      legStrand D L L' a.1 a.2 h = x.1 ∨ legStrand D L L' a.1 a.2 h = x.2 := by
  by_contra hno
  push Not at hno
  refine hd (Link.isSimplePoint_of_forall fun q hq eq => ?_)
  obtain ⟨b, hb, rfl⟩ := hfib a ha h hh q hq eq
  by_contra hne
  simp only [groundPoint_legStrand, Prod.mk.injEq, and_true] at eq
  obtain ⟨m, hm, hwin, hpair⟩ := exists_step hD hp hn ha hb (fun e => hne (by rw [e]))
    (by linarith [hh.1]) eq.symm
  have mem : ∀ a b : β × Fin n, a.1 ∈ L → IsPassed L L' m a.1 → b.1 = L'[m] →
      (meetPoint D L L' a b, meetPointBelow D L L' a b) ∈
        sortCrossings L L' (meetPoint D L L') (meetPointBelow D L L') 0 := fun a b ha hpa hb => by
    refine List.mem_flatMap.2 ⟨m, by simp [hm], List.mem_flatMap.2 ⟨L'[m], ?_, ?_⟩⟩
    · rw [List.drop_eq_getElem_cons hm, List.take_succ_cons]
      exact List.mem_cons_self
    · refine List.mem_flatMap.2 ⟨a, List.mem_reverse.2
        (mem_rowStrands.2 ((mem_passedRow hp hn hm).2 ⟨ha, hpa⟩)), List.mem_map.2 ⟨b, ?_, rfl⟩⟩
      exact mem_rowStrands.2 (by simp [hb])
  rcases hpair with ⟨e, q⟩ | ⟨e, q⟩
  · have := (meetHeight_spec hD hp hn hm hb q e).2.2 h (by linarith [hh.1]) eq
    exact (hno _ (mem b a hb q e)).2 (by simp [meetPointBelow, ← this])
  · have := (meetHeight_spec hD hp hn hm ha q e).2.2 h (by linarith [hh.1]) eq.symm
    exact (hno _ (mem a b ha q e)).1 (by simp [meetPoint, ← this])

omit hfib

/-- Different crossings of the steps lie over different points of the plane, inside the steps. -/
theorem legCrossings_nodup :
    ((sortCrossings L L' (meetPoint D L L') (meetPointBelow D L L') 0).map
        fun x => groundPoint x.1).Nodup ∧
      ∀ x ∈ sortCrossings L L' (meetPoint D L L') (meetPointBelow D L L') 0,
        (groundPoint x.1).2 ∈ Ioo (25 : ℝ) (stepStart L'.length) := by
  have key : ∀ k, ∀ x ∈ ((L'.drop k).take 1).flatMap (fun x => braidCrossings true
      (rowStrands (passedRow L L' k x)) (rowStrands [x]) (meetPoint D L L')
          (meetPointBelow D L L')),
      ∃ (hk : k < L'.length) (a b : β × Fin n), a.1 ∈ L ∧ IsPassed L L' k a.1 ∧ b.1 = L'[k] ∧
        x = (meetPoint D L L' a b, meetPointBelow D L L' a b) := by
    intro k x hx
    obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
    have hk : k < L'.length := by
      by_contra hlt
      rw [List.drop_eq_nil_of_le (not_lt.1 hlt)] at hz
      simp at hz
    rw [List.drop_eq_getElem_cons hk, List.take_succ_cons, List.take_zero,
      List.mem_singleton] at hz
    subst hz
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨haL, hpa⟩ := (mem_passedRow hp hn hk).1 (mem_rowStrands.1 (List.mem_reverse.1 ha))
    exact ⟨hk, a, b, haL, hpa, by simpa using mem_rowStrands.1 hb, rfl⟩
  refine ⟨?_, fun x hx => ?_⟩
  · rw [sortCrossings, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · rcases lt_or_ge k L'.length with hk | hk
      swap
      · simp [List.drop_eq_nil_of_le hk]
      rw [List.drop_eq_getElem_cons hk, List.take_succ_cons, List.take_zero,
        List.flatMap_singleton, braidCrossings, List.map_flatMap, List.nodup_flatMap]
      have same : ∀ (a a' b b' : β × Fin n), a.1 ∈ L → a'.1 ∈ L → IsPassed L L' k a.1 →
          IsPassed L L' k a'.1 → b.1 = L'[k] → b'.1 = L'[k] →
          groundPoint (meetPoint D L L' a b) = groundPoint (meetPoint D L L' a' b') →
            a = a' ∧ b = b' := by
        intro a a' b b' ha ha' hpa hpa' hb hb' e
        obtain ⟨w, ew, -⟩ := meetHeight_spec hD hp hn hk ha hpa hb
        obtain ⟨-, ew', -⟩ := meetHeight_spec hD hp hn hk ha' hpa' hb'
        simp only [meetPoint, groundPoint_legStrand, Prod.mk.injEq] at e
        obtain ⟨es, eh⟩ := e
        rw [← eh] at es ew'
        have h3 : 3 / 2 ≤ meetHeight D L L' a b := by linarith [w.1, twentyFive_le_stepStart k]
        refine ⟨?_, Prod.ext (hb.trans hb'.symm) (hD.strictMono.injective ?_)⟩
        · by_contra hne
          obtain ⟨m, hm, hwin, hpair⟩ := exists_step hD hp hn ha ha' hne h3 es
          obtain rfl : m = k := by
            have a₀ := hwin.1
            have a₁ := hwin.2
            simp only [stepStart] at a₀ a₁ w
            have h₁ : m < k + 1 := by exact_mod_cast (show (m : ℝ) < k + 1 by linarith [w.2])
            have h₂ : k < m + 1 := by exact_mod_cast (show (k : ℝ) < m + 1 by linarith [w.1])
            omega
          rcases hpair with ⟨e, -⟩ | ⟨e, -⟩
          · exact ((slot_succ hp hn hk ha).1 e).2.2 hpa
          · exact ((slot_succ hp hn hk ha').1 e).2.2 hpa'
        · have := ew.symm.trans (es.trans ew')
          rw [hb, hb', legShadow_inj] at this
          exact this
      have hSd : (rowStrands (passedRow L L' k L'[k]) : List (β × Fin n)).Nodup :=
        (pairwise_passedRow hD hp hn hk).imp fun {a a'} h (e : a = a') => by
          subst e
          exact lt_irrefl _ h
      have hTd : (rowStrands [L'[k]] : List (β × Fin n)).Nodup := by
        rw [rowStrands_singleton, List.nodup_ofFn]
        exact fun i j e => (Prod.mk.inj e).2
      have memS := fun {a : β × Fin n} (ha : a ∈ (rowStrands (passedRow L L' k L'[k])).reverse) =>
        (mem_passedRow hp hn hk).1 (mem_rowStrands.1 (List.mem_reverse.1 ha))
      have memT := fun {b : β × Fin n} (hb : b ∈ rowStrands [L'[k]]) =>
        (show b.1 = L'[k] by simpa using mem_rowStrands.1 hb)
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [List.map_map]
        refine hTd.map_on fun b hb b' hb' e => ?_
        obtain ⟨haL, hpa⟩ := memS ha
        exact (same a a b b' haL haL hpa hpa (memT hb) (memT hb') (by simpa using e)).2
      · refine (List.nodup_reverse.2 hSd).imp_of_mem fun {a a'} ha ha' hne => ?_
        intro x hx hx'
        simp only [List.map_map, List.mem_map, Function.comp_apply, if_true] at hx hx'
        obtain ⟨b, hb, rfl⟩ := hx
        obtain ⟨b', hb', e⟩ := hx'
        exact hne (same a a' b b' (memS ha).1 (memS ha').1 (memS ha).2 (memS ha').2 (memT hb)
          (memT hb') e.symm).1
    · refine (List.nodup_range' (s := 0) (n := L'.length - 0)).imp_of_mem fun {i j} _ _ hij => ?_
      intro p hp₁ hp₂
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp₁
      obtain ⟨x', hx', e⟩ := List.mem_map.1 hp₂
      obtain ⟨hi, a, b, ha, hpa, hb, rfl⟩ := key i x hx
      obtain ⟨hj, a', b', ha', hpa', hb', rfl⟩ := key j x' hx'
      have w := (meetHeight_spec hD hp hn hi ha hpa hb).1
      have w' := (meetHeight_spec hD hp hn hj ha' hpa' hb').1
      simp only [meetPoint, groundPoint_legStrand, Prod.mk.injEq] at e
      rw [e.2] at w'
      simp only [mem_Ioo, stepStart] at w w'
      have h₁ : i < j + 1 := by exact_mod_cast (show (i : ℝ) < j + 1 by linarith)
      have h₂ : j < i + 1 := by exact_mod_cast (show (j : ℝ) < i + 1 by linarith)
      omega
  · obtain ⟨k, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨hk, a, b, ha, hpa, hb, rfl⟩ := key k x hx
    have w := (meetHeight_spec hD hp hn hk ha hpa hb).1
    simp only [meetPoint, groundPoint_legStrand]
    have := stepStart_mono (Nat.succ_le_of_lt hk)
    have h₂ : stepStart (k + 1) = stepStart k + 1 := by simp [stepStart]; ring
    constructor <;> linarith [w.1, w.2, twentyFive_le_stepStart k]

end Canon.ChainMail
