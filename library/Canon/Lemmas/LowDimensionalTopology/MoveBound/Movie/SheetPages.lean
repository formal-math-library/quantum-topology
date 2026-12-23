/-
The pages of the levels of a sheet, read on one line.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.EulerCount
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Refine

/-!
# The pages of the levels of a sheet

When the surface of a sheet makes less than one turn at each vertex, a vertex is met once at most
at each level, so the points of all levels are read on one line: the vertices and the interior
points in their order along the binding.  The chords met before and after a level are two pages,
and the circles of the two pages around each slab are the polygons of the sheet and the points
that are inactive there.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.Slots`: where the points of the levels are on one line.
* `LowDimensionalTopology.Matching.Sheet.Slots.page`: the pages.

## Main results

* `LowDimensionalTopology.Matching.Sheet.nonempty_slots`
* `LowDimensionalTopology.Matching.Sheet.Slots.numCircles_add_eq`, `Slots.card_flag_eq`: the counts.
-/

open Finset Function StateCircles

namespace LowDimensionalTopology

namespace Matching.Sheet

variable {n M : ℕ} {R : Rim n} (S : Sheet R)

/-- Where the points of the levels are on one line of `M` points: at each level a strictly
monotone reading of the line that meets all its points, with the vertices at fixed places. -/
structure Slots (M : ℕ) where
  /-- The point at a place on a level. -/
  pt : ZMod n → Fin M → Point n
  /-- The place of a vertex. -/
  col : Fin n → Fin M
  strictMono_pt : ∀ k, StrictMono fun a => R.key (pt k a)
  exists_pt : ∀ k, ∀ p ∈ R.levelPts S.pts k, ∃ a, pt k a = p
  pt_succ : ∀ k a, pt k a ∈ R.levelPts S.pts k → R.Meets (pt k a) true →
    pt (k + 1) a = next (pt k a)
  strictMono_col : StrictMono col
  pt_col : ∀ s (l : ℤ), R.lo s ≤ l → l < R.lo s + n → pt (l : ZMod n) (col s) = .inr (s, l)
  col_or_interior : ∀ a, (∃ s, col s = a) ∨
    ∀ k, pt k a ∈ R.levelPts S.pts k ∧ ∀ b, R.Meets (pt k a) b

/-- A sheet that makes less than one turn at each vertex fits on one line. -/
theorem nonempty_slots [NeZero n] (hlt : ∀ s, R.hi s < R.lo s + n) :
    Nonempty (S.Slots (S.weight + n)) := by
  classical
  let key₀ : {x // x ∈ S.pts} ⊕ Fin n → ℤ ×ₗ ℤ := Sum.elim
    (fun x => toLex (2 * (x.1.1 : ℤ) + 1, x.1.2)) fun s => toLex (2 * (s : ℤ), 0)
  have hinj : Injective key₀ := by
    rintro (⟨⟨a, i⟩, ha⟩ | a) (⟨⟨b, j⟩, hb⟩ | b) h <;>
      simp only [key₀, Sum.elim_inl, Sum.elim_inr, toLex_inj, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext (by dsimp only; omega)) h.2))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have hcard : (univ.image key₀).card = S.weight + n := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_fin, weight]
  set i := (univ.image key₀).orderIsoOfFin hcard
  choose e he using fun a => mem_image.1 (i a).2
  have heq : ∀ a, key₀ (e a) = (i a : ℤ ×ₗ ℤ) := fun a => (he a).2
  have hmono : StrictMono fun a => key₀ (e a) := fun a b h => by
    simp only [heq]
    exact i.strictMono h
  have hsurj : ∀ x, ∃ a, e a = x := fun x => ⟨i.symm ⟨key₀ x, mem_image_of_mem _ (mem_univ x)⟩,
    hinj (by rw [heq, OrderIso.apply_symm_apply])⟩
  choose d hd using hsurj
  let lift : ZMod n → Fin n → ℤ := fun k s => R.lo s + ((k - (R.lo s : ZMod n)).val : ℤ)
  have hcast : ∀ k s, ((lift k s : ℤ) : ZMod n) = k := fun k s => by simp [lift]
  have hlift : ∀ k s (l : ℤ), R.lo s ≤ l → l < R.lo s + n → (l : ZMod n) = k → lift k s = l := by
    rintro k s l h₁ h₂ rfl
    have : (((l : ZMod n) - (R.lo s : ZMod n)).val : ℤ) = l - R.lo s := by
      rw [← Int.cast_sub, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [lift, this, add_sub_cancel]
  let at' : ZMod n → {x // x ∈ S.pts} ⊕ Fin n → Point n := fun k =>
    Sum.elim (fun x => .inl x.1) fun s => .inr (s, lift k s)
  refine ⟨⟨fun k a => at' k (e a), fun s => d (.inr s), fun k a b h => ?_, fun k p hp => ?_,
    fun k a hmem hm => ?_, fun s t h => ?_, fun s l h₁ h₂ => ?_, fun a => ?_⟩⟩
  · have hk := hmono h
    revert hk
    show key₀ (e a) < key₀ (e b) → R.key (at' k (e a)) < R.key (at' k (e b))
    rcases e a with x | s <;> rcases e b with y | t <;>
      simp only [key₀, at', Rim.key, Sum.elim_inl, Sum.elim_inr, Prod.Lex.toLex_lt_toLex] <;> omega
  · rcases p with x | ⟨s, l⟩
    · exact ⟨d (.inl ⟨x, (Rim.inl_mem_levelPts ..).1 hp⟩), by simp [at', hd]⟩
    · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (Rim.inr_mem_levelPts ..).1 hp
      exact ⟨d (.inr s), by simp [at', hd, hlift k s l h₁ (h₂.trans_lt (hlt s)) h₃]⟩
  · show at' (k + 1) (e a) = next (at' k (e a))
    revert hmem hm
    show at' k (e a) ∈ _ → R.Meets (at' k (e a)) true → _
    rcases e a with x | s
    · intros
      rfl
    · intro hmem hm
      obtain ⟨⟨h₁, h₂⟩, -⟩ := (Rim.inr_mem_levelPts ..).1 hmem
      simp only [at', Sum.elim_inr, Rim.Meets, cond_true, Rim.isEnd_inr] at h₁ h₂ hm
      have := hlt s
      simp only [at', Sum.elim_inr, next_inr]
      rw [hlift (k + 1) s (lift k s + 1) (by omega) (by omega) (by simp [hcast])]
  · refine hmono.lt_iff_lt.1 ?_
    simp only [hd, key₀, Sum.elim_inr, Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by rw [Fin.lt_def] at h; omega)
  · simp [at', hd, hlift _ s l h₁ h₂ rfl]
  · rcases hea : e a with x | s
    · refine Or.inr fun k => ⟨?_, fun b => ?_⟩
      · simp [at', x.2]
      · simp [at', R.meets_inl]
    · exact Or.inl ⟨s, hmono.injective (by simp [hd, hea])⟩

namespace Slots

variable {S} (L : S.Slots M)

/-- The place is met on a side of a level. -/
def Active (k : ZMod n) (b : Bool) (a : Fin M) : Prop :=
  L.pt k a ∈ R.levelPts S.pts k ∧ R.Meets (L.pt k a) b

instance (k : ZMod n) (b : Bool) (a : Fin M) : Decidable (L.Active k b a) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Two places of a level are different. -/
theorem pt_injective (k : ZMod n) : Injective (L.pt k) := fun _ _ h =>
  (L.strictMono_pt k).injective (congrArg R.key h)

/-- The place of a point. -/
noncomputable def idx [Nonempty (Fin M)] (k : ZMod n) (p : Point n) : Fin M := invFun (L.pt k) p

/-- The point at the place of a point. -/
theorem pt_idx [Nonempty (Fin M)] {k : ZMod n} {p : Point n} (hp : p ∈ R.levelPts S.pts k) :
    L.pt k (L.idx k p) = p :=
  invFun_eq (L.exists_pt k p hp)

/-- The place of the point at a place. -/
@[simp]
theorem idx_pt [Nonempty (Fin M)] (k : ZMod n) (a : Fin M) : L.idx k (L.pt k a) = a :=
  leftInverse_invFun (L.pt_injective k) a

variable [Nonempty (Fin M)]

/-- The page on a side of a level. -/
noncomputable def page (k : ZMod n) (b : Bool) (a : Fin M) : Fin M :=
  if L.Active k b a then L.idx k (S.mate k (L.pt k a)) else a

variable {L} {k : ZMod n} {b : Bool} {a : Fin M}

/-- The partner on a page. -/
theorem pt_page (h : L.Active k b a) : L.pt k (L.page k b a) = S.mate k (L.pt k a) := by
  rw [page, if_pos h]
  exact L.pt_idx (S.mate_mem _ _ h.1)

/-- The partner is met on the same side. -/
theorem active_page (h : L.Active k b a) : L.Active k b (L.page k b a) := by
  rw [Active, pt_page h]
  exact ⟨S.mate_mem _ _ h.1, (S.meets_mate_iff h.1 b).2 h.2⟩

/-- The inactive points of a page. -/
theorem page_eq_self_iff : L.page k b a = a ↔ ¬ L.Active k b a := by
  refine ⟨fun e h => S.mate_ne k _ h.1 ?_, fun h => if_neg h⟩
  conv_rhs => rw [← e, pt_page h]

/-- The chords on a side of a level are a page. -/
theorem isPage (L : S.Slots M) (k : ZMod n) (b : Bool) : Movie.IsPage (L.page k b) where
  involutive a := by
    by_cases h : L.Active k b a
    · exact L.pt_injective k (by rw [pt_page (active_page h), pt_page h, S.mate_mate _ _ h.1])
    · rw [page_eq_self_iff.2 h, page_eq_self_iff.2 h]
  noncrossing x y h₁ h₂ h₃ := by
    by_cases hx : L.Active k b x
    swap
    · rw [page_eq_self_iff.2 hx] at h₂; exact (h₁.trans h₂).false
    by_cases hy : L.Active k b y
    swap
    · rw [page_eq_self_iff.2 hy] at h₃; exact (h₂.trans h₃).false
    have h₂' := L.strictMono_pt k h₂
    have h₃' := L.strictMono_pt k h₃
    simp only [pt_page hx, pt_page hy] at h₂' h₃'
    exact (S.noncrossing k _ hx.1 _ hy.1 (L.strictMono_pt k h₁) h₂').2.not_gt h₃'

omit [Nonempty (Fin M)] in
/-- A place met after a level is one met before the next, and there it is one level on. -/
theorem active_succ (L : S.Slots M) (k : ZMod n) (a : Fin M) :
    (L.Active (k + 1) false a ↔ L.Active k true a) ∧
      (L.Active k true a → L.pt (k + 1) a = next (L.pt k a)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => L.pt_succ k a h.1 h.2⟩
  · obtain ⟨x, hx⟩ := next.surjective (L.pt (k + 1) a)
    have h' := (R.next_mem_iff S.pts k x).1 (by rw [hx]; exact h)
    obtain ⟨a', ha'⟩ := L.exists_pt k x h'.1
    have ha : a' = a := L.pt_injective (k + 1) (by
      rw [L.pt_succ k a' (ha' ▸ h'.1) (ha' ▸ h'.2), ha', hx])
    rw [Active, ← ha, ha']
    exact h'
  · rw [Active, L.pt_succ k a h.1 h.2]
    exact (R.next_mem_iff S.pts k _).2 h

/-- The pages around a slab have the same active points. -/
theorem page_succ_eq_self_iff (L : S.Slots M) (k : ZMod n) (a : Fin M) :
    L.page k true a = a ↔ L.page (k + 1) false a = a := by
  rw [page_eq_self_iff, page_eq_self_iff, (active_succ L k a).1]

variable (L)

/-- The slab of a flag. -/
def slab (x : R.Flag S.pts) : ZMod n := cond x.1.2.2 x.1.1 (x.1.1 - 1)

/-- The place of a flag. -/
noncomputable def place (x : R.Flag S.pts) : Fin M := L.idx x.1.1 x.1.2.1

variable {L}

/-- A flag is at a place met on its side. -/
theorem active_place (x : R.Flag S.pts) : L.Active x.1.1 x.1.2.2 (L.place x) := by
  rw [Active, place, L.pt_idx x.2.1]
  exact x.2

/-- The place of a flag is met after the level of its slab. -/
theorem active_slab (x : R.Flag S.pts) : L.Active (slab x) true (L.place x) := by
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  have h := active_place (L := L) ⟨(k, p, b), hx⟩
  cases b
  · exact (active_succ L (k - 1) _).1.1 (by rwa [sub_add_cancel])
  · exact h

/-- The change of side keeps the place. -/
theorem place_changeSide (x : R.Flag S.pts) :
    L.place (R.changeSide S.pts x) = L.place x ∧ slab (R.changeSide S.pts x) = slab x := by
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  cases b <;> refine ⟨L.pt_injective _ ((L.pt_idx (R.changeSide S.pts _).2.1).trans ?_),
    by simp [slab, Rim.changeSide_val, Rim.stepFlag]⟩
  · have h := active_slab (L := L) ⟨(k, p, false), hx⟩
    have e := (active_succ L (k - 1) _).2 h
    rw [sub_add_cancel] at e
    simp only [Rim.changeSide_val, Rim.stepFlag, Equiv.symm_apply_eq]
    rw [← e]
    exact (L.pt_idx hx.1).symm
  · simp only [Rim.changeSide_val, Rim.stepFlag]
    rw [(active_succ L k _).2 (active_slab (L := L) ⟨(k, p, true), hx⟩)]
    exact congrArg next (L.pt_idx hx.1).symm

/-- The change of end is the page. -/
theorem place_changeEnd (x : R.Flag S.pts) :
    L.place (S.changeEnd x) = L.page x.1.1 x.1.2.2 (L.place x) := by
  rw [page, if_pos (active_place x), place, place, changeEnd_val, L.pt_idx x.2.1]

/-- The change of end along a slab joins places on one circle of its two pages. -/
theorem circleSetoid_changeEnd (x : R.Flag S.pts) :
    circleSetoid (L.page (slab x) true) (L.page (slab x + 1) false) (L.place x)
      (L.place (S.changeEnd x)) := by
  rw [place_changeEnd]
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  cases b
  · show circleSetoid (L.page (k - 1) true) (L.page (k - 1 + 1) false) _ (L.page k false _)
    rw [sub_add_cancel]
    exact circleSetoid_apply_right _ _ _
  · exact circleSetoid_apply_left _ _ _

variable (L)

/-- The flag after a level at a place met there. -/
def flagAt (k : ZMod n) (a : Fin M) (h : L.Active k true a) : R.Flag S.pts :=
  ⟨(k, L.pt k a, true), h⟩

/-- A flag is, up to the change of side, the one after the level of its slab. -/
theorem eq_flagAt (x : R.Flag S.pts) :
    x = L.flagAt (slab x) (L.place x) (active_slab x) ∨
      R.changeSide S.pts x = L.flagAt (slab x) (L.place x) (active_slab x) := by
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  cases b
  · refine Or.inr (Subtype.ext ?_)
    have h := (place_changeSide (L := L) ⟨(k, p, false), hx⟩).1
    have e := L.pt_idx (R.changeSide S.pts ⟨(k, p, false), hx⟩).2.1
    rw [← place, h] at e
    simp only [flagAt, slab, cond_false, Rim.changeSide_val, Rim.stepFlag, Prod.mk.injEq,
      and_true, true_and] at e ⊢
    exact e.symm
  · exact Or.inl (Subtype.ext (by simp [flagAt, slab, place, L.pt_idx hx.1]))

variable [NeZero n]

open Classical in
/-- **The circles of all slabs** are the polygons and the inactive points. -/
theorem numCircles_add_eq :
    numCircles S.changeEnd (R.changeSide S.pts) +
        ∑ k, Nat.card {a // L.page (k + 1) false a = a} =
      ∑ k, numCircles (L.page k true) (L.page (k + 1) false) := by
  let C : ∀ k : ZMod n, Setoid (Fin M) := fun k =>
    circleSetoid (L.page k true) (L.page (k + 1) false)
  have hsig : ∀ {k k' : ZMod n} {a a' : Fin M}, k = k' → C k a a' →
      (⟨k, ⟦a⟧⟩ : Σ k, Quotient (C k)) = ⟨k', ⟦a'⟧⟩ := by
    rintro k _ a a' rfl h
    rw [Quotient.sound h]
  have hout : circleSetoid (⇑S.changeEnd) (⇑(R.changeSide S.pts)) ≤
      Setoid.ker fun x => (⟨slab x, ⟦L.place x⟧⟩ : Σ k, Quotient (C k)) := by
    refine circleSetoid_le (fun x => ?_) fun x => ?_
    · refine hsig (by simp [slab, changeEnd_val]) (circleSetoid_changeEnd x)
    · obtain ⟨h₁, h₂⟩ := place_changeSide (L := L) x
      exact hsig h₂.symm (by rw [h₁])
  let Fix := fun k : ZMod n => {a // L.page (k + 1) false a = a}
  have hfix : ∀ k a, ¬ L.Active k true a → L.page (k + 1) false a = a := fun k a h =>
    page_eq_self_iff.2 fun h' => h ((active_succ L k a).1.1 h')
  let Q := Quotient (circleSetoid (⇑S.changeEnd) (⇑(R.changeSide S.pts)))
  let F : ∀ k, Fin M → Q ⊕ (Σ k, Fix k) := fun k a =>
    if h : L.Active k true a then .inl ⟦L.flagAt k a h⟧ else .inr ⟨k, a, hfix k a h⟩
  have hback : ∀ k, C k ≤ Setoid.ker (F k) := by
    intro k
    refine circleSetoid_le (fun a => ?_) fun a => ?_ <;> show F k a = F k _
    · by_cases h : L.Active k true a
      · simp only [F, dif_pos h, dif_pos (active_page h)]
        congr 1
        refine Quotient.sound ?_
        convert circleSetoid_apply_left (⇑S.changeEnd) (⇑(R.changeSide S.pts)) (L.flagAt k a h)
          using 1
        exact Subtype.ext (by simp [flagAt, changeEnd_val, pt_page h])
      · rw [page_eq_self_iff.2 h]
    · by_cases h : L.Active k true a
      · have h' := (active_succ L k a).1.2 h
        have h'' := (active_succ L k _).1.1 (active_page h')
        simp only [F, dif_pos h, dif_pos h'']
        congr 1
        refine Quotient.sound (Setoid.trans' _ (circleSetoid_apply_right _ _ (L.flagAt k a h))
          (Setoid.trans' _ (circleSetoid_apply_left _ _ _) ?_))
        convert circleSetoid_apply_right (⇑S.changeEnd) (⇑(R.changeSide S.pts))
          (S.changeEnd (R.changeSide S.pts (L.flagAt k a h))) using 1
        refine Subtype.ext ?_
        have e := (active_succ L k _).2 h''
        rw [pt_page h', (active_succ L k a).2 h] at e
        simp [flagAt, changeEnd_val, Rim.changeSide_val, Rim.stepFlag, e]
      · rw [hfix k a h]
  let e : Q ⊕ (Σ k, Fix k) ≃ Σ k, Quotient (C k) :=
    { toFun := Sum.elim (Quotient.lift (fun x => ⟨slab x, ⟦L.place x⟧⟩) fun x y h => hout h)
        fun x => ⟨x.1, ⟦x.2.1⟧⟩
      invFun := fun y => Quotient.lift (F y.1) (fun a a' h => hback y.1 h) y.2
      left_inv := by
        rintro (x | ⟨k, a, ha⟩)
        · induction x using Quotient.inductionOn with | _ x => ?_
          show F (slab x) (L.place x) = _
          simp only [F, dif_pos (active_slab x)]
          refine congrArg Sum.inl (Quotient.sound ?_)
          rcases L.eq_flagAt x with h | h <;> rw [← h]
          exact Setoid.symm' _ (circleSetoid_apply_right _ _ x)
        · show F k a = _
          have h : ¬ L.Active k true a := fun h =>
            page_eq_self_iff.1 ha ((active_succ L k a).1.2 h)
          simp only [F, dif_neg h]
      right_inv := by
        rintro ⟨k, y⟩
        induction y using Quotient.inductionOn with | _ a => ?_
        show Sum.elim _ _ (F k a) = _
        by_cases h : L.Active k true a
        · simp only [F, dif_pos h]
          show (⟨slab (L.flagAt k a h), ⟦L.place (L.flagAt k a h)⟧⟩ : Σ k, Quotient (C k)) = _
          simp [slab, place, flagAt]
        · simp only [F, dif_neg h, Sum.elim_inr] }
  have := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_sigma, Nat.card_sigma] at this
  exact this

/-- **The flags are two at each active place of a slab.** -/
theorem card_flag_eq :
    Nat.card (R.Flag S.pts) + 2 * ∑ k, Nat.card {a // L.page (k + 1) false a = a} =
      2 * (n * M) := by
  classical
  let e : R.Flag S.pts ≃ Bool × Σ k, {a // L.Active k true a} :=
    { toFun := fun x => (x.1.2.2, ⟨slab x, L.place x, active_slab x⟩)
      invFun := fun y => if y.1 then L.flagAt y.2.1 y.2.2.1 y.2.2.2
        else R.changeSide S.pts (L.flagAt y.2.1 y.2.2.1 y.2.2.2)
      left_inv := fun x => by
        have hside : (R.changeSide S.pts x).1.2.2 = !x.1.2.2 := by
          obtain ⟨⟨k, p, b⟩, hx⟩ := x
          cases b <;> rfl
        rcases L.eq_flagAt x with h | h
        · have hb : x.1.2.2 = true := by rw [h]; rfl
          simp [hb, ← h]
        · have hb : x.1.2.2 = false := by simpa [hside, flagAt] using congrArg (·.1.2.2) h
          simp [hb, ← h, (S.isBorderedSurface).invol₁]
      right_inv := by
        rintro ⟨b, k, a, h⟩
        have hk : slab (L.flagAt k a h) = k ∧ L.place (L.flagAt k a h) = a := by
          simp [slab, place, flagAt]
        obtain ⟨h₁, h₂⟩ := place_changeSide (L := L) (L.flagAt k a h)
        rw [hk.1] at h₂
        rw [hk.2] at h₁
        cases b
        · refine Prod.ext rfl ?_
          exact Sigma.subtype_ext h₂ h₁
        · exact Prod.ext rfl (Sigma.subtype_ext hk.1 hk.2) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_sigma, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, ← Nat.mul_add, ← sum_add_distrib, sum_congr rfl fun k _ => ?_, sum_const,
    card_univ, ZMod.card, smul_eq_mul]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, show (univ.filter fun a => L.page (k + 1) false a = a) =
      univ.filter fun a => ¬ L.Active k true a from filter_congr fun a _ => by
        rw [page_eq_self_iff, (active_succ L k a).1],
    card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

end Slots

end Matching.Sheet

end LowDimensionalTopology
