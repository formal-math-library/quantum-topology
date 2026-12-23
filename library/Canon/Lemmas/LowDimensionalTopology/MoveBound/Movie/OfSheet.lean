/-
The movie of a disc sheet on the rim of a grid diagram.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GridRim
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.GridOf
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.SheetPages

/-!
# The movie of a sheet

The pages before and after a level of a sheet differ by a birth or a death, and two successive
levels are joined by saddles, as many as the circles that their pages lack.  So a disc sheet on a
rim of a grid diagram gives a disc movie of which it is a grid.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_movie`: a disc sheet on a rim of a grid gives a disc movie
  of that grid, with one point for each vertex and each interior point.

This file contains auxiliary lemmas only.
-/

open Finset Function StateCircles

namespace LowDimensionalTopology

namespace Movie

/-- The circles of a page with itself are its chords and its inactive points. -/
theorem two_mul_numCircles_self {M : ℕ} {g : Fin M → Fin M} (hg : Involutive g) :
    2 * numCircles g g = M + Nat.card {a // g a = a} := by
  classical
  have hmin : ∀ a, min (g a) (g (g a)) = min a (g a) := fun a => by rw [hg, min_comm]
  have hker : circleSetoid g g ≤ Setoid.ker fun a => min a (g a) :=
    circleSetoid_le (fun a => (hmin a).symm) fun a => (hmin a).symm
  let e : Quotient (circleSetoid g g) ≃ {a // a ≤ g a} :=
    { toFun := Quotient.lift
        (fun a => (⟨min a (g a), by
          rcases le_total a (g a) with h | h
          · rwa [min_eq_left h]
          · rw [min_eq_right h, hg]; exact h⟩ : {a // a ≤ g a}))
        fun a b h => Subtype.ext (hker h)
      invFun := fun a => Quotient.mk _ a.1
      left_inv := Quotient.ind fun a => by
        refine Quotient.sound ?_
        show circleSetoid g g (min a (g a)) a
        rcases le_total a (g a) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h]
          exact Setoid.symm' _ (circleSetoid_apply_left g g a)
      right_inv := fun a => Subtype.ext (min_eq_left a.2) }
  rw [numCircles, Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have hge : (univ.filter fun a => g a ≤ a).card = (univ.filter fun a => a ≤ g a).card :=
    card_nbij' g g (fun a ha => by simpa [hg a] using ha) (fun a ha => by simpa [hg a] using ha)
      (fun a _ => hg a) fun a _ => hg a
  have h := card_union_add_card_inter (univ.filter fun a => a ≤ g a)
    (univ.filter fun a => g a ≤ a)
  rw [← filter_or, ← filter_and, hge] at h
  simp only [le_total, filter_true, card_univ, Fintype.card_fin, ← le_antisymm_iff] at h
  rw [two_mul, ← h]
  simp only [eq_comm]

end Movie

/-- **Blocks of pages in cyclic order**, each ending where the next begins. -/
theorem exists_concatenation {α : Type*} {n : ℕ} [NeZero n] (L : ℕ → ℕ) (hL : ∀ k, 0 < L k)
    (B : ℕ → ℕ → α) (hB : ∀ k < n, B k (L k) = B ((k + 1) % n) 0) :
    ∃ _ : NeZero (∑ i ∈ range n, L i), ∃ P : ZMod (∑ i ∈ range n, L i) → α,
      (∀ k < n, ∀ j ≤ L k, P ((∑ i ∈ range k, L i + j : ℕ)) = B k j) ∧
      (∀ k < n, ∀ j < L k, ((∑ i ∈ range k, L i + j : ℕ) : ZMod (∑ i ∈ range n, L i)).val =
        ∑ i ∈ range k, L i + j) ∧
      ∀ t : ZMod (∑ i ∈ range n, L i), ∃ k < n, ∃ j < L k,
        t = ((∑ i ∈ range k, L i + j : ℕ) : ZMod (∑ i ∈ range n, L i)) := by
  set o : ℕ → ℕ := fun k => ∑ i ∈ range k, L i with ho
  have hsucc : ∀ k, o (k + 1) = o k + L k := fun k => sum_range_succ L k
  have hmono : Monotone o := monotone_nat_of_le_succ fun k => by rw [hsucc]; exact le_self_add
  have hbd : ∀ k < n, o k + L k ≤ o n := fun k hk => hsucc k ▸ hmono hk
  have hn := NeZero.pos n
  have hT : NeZero (o n) := ⟨by have := hbd 0 hn; have := hL 0; omega⟩
  have hfind : ∀ i, i < o n → ∃ k < n, o k ≤ i ∧ i < o k + L k := by
    intro i hi
    have hlast : i < o (n - 1 + 1) := by rwa [show n - 1 + 1 = n by omega]
    have hex : ∃ k, i < o (k + 1) := ⟨n - 1, hlast⟩
    refine ⟨Nat.find hex, ?_, ?_, hsucc _ ▸ Nat.find_spec hex⟩
    · exact (Nat.find_min' hex hlast).trans_lt (Nat.sub_lt hn one_pos)
    · rcases h : Nat.find hex with _ | k
      · simp [ho]
      · exact not_lt.1 (Nat.find_min hex (h.symm ▸ Nat.lt_succ_self k))
  have huniq : ∀ k k' j j', j < L k → j' < L k' → o k + j = o k' + j' → k = k' := by
    intro k k' j j' hj hj' he
    rcases lt_trichotomy k k' with h | h | h
    · have := hsucc k ▸ hmono (show k + 1 ≤ k' from h); omega
    · exact h
    · have := hsucc k' ▸ hmono (show k' + 1 ≤ k from h); omega
  have hval : ∀ k < n, ∀ j < L k, ((o k + j : ℕ) : ZMod (o n)).val = o k + j := fun k hk j hj =>
    ZMod.val_natCast_of_lt (by have := hbd k hk; omega)
  choose K hKn hKlo hKhi using fun t : ZMod (o n) => hfind t.val (ZMod.val_lt t)
  have hP : ∀ k < n, ∀ j < L k,
      B (K (o k + j : ℕ)) (((o k + j : ℕ) : ZMod (o n)).val - o (K (o k + j : ℕ))) = B k j := by
    intro k hk j hj
    have hv := hval k hk j hj
    have h₁ := hKlo ((o k + j : ℕ) : ZMod (o n))
    have h₂ := hKhi ((o k + j : ℕ) : ZMod (o n))
    rw [hv] at h₁ h₂ ⊢
    generalize K ((o k + j : ℕ) : ZMod (o n)) = k' at *
    obtain rfl := huniq k k' j (o k + j - o k') hj (by omega) (by omega)
    rw [Nat.add_sub_cancel_left]
  refine ⟨hT, fun t => B (K t) (t.val - o (K t)), fun k hk j hj => ?_, hval, fun t =>
    ⟨K t, hKn t, t.val - o (K t), by have := hKhi t; have := hKlo t; omega, ?_⟩⟩
  · rcases hj.lt_or_eq with hj | rfl
    · exact hP k hk j hj
    · have he : ((o k + L k : ℕ) : ZMod (o n)) = ((o ((k + 1) % n) + 0 : ℕ) : ZMod (o n)) := by
        rw [← hsucc, add_zero]
        rcases (Nat.succ_le_of_lt hk).eq_or_lt with h | h
        · rw [show k + 1 = n from h, Nat.mod_self, ZMod.natCast_self]
          simp [ho]
        · rw [Nat.mod_eq_of_lt h]
      show B (K _) _ = _
      rw [he, hP _ (Nat.mod_lt _ hn) 0 (hL _), hB k hk]
  · show t = ((o (K t) + (t.val - o (K t)) : ℕ) : ZMod (o n))
    rw [Nat.add_sub_cancel' (hKlo t), ZMod.natCast_zmod_val]

namespace Matching.Sheet

variable {n : ℕ} {R : Rim n} {S : Sheet R}

/-- **The movie of a disc sheet.**  A connected spherical sheet on a rim of a grid diagram gives
a disc movie with one point for each vertex and each interior point, of which it is a grid. -/
theorem exists_movie [NeZero n] {G : Grid.Diagram n} (hG : R.IsRimOf G) (hS : S.IsSpherical)
    (hc : S.IsConnected) :
    ∃ (T : ℕ) (_ : NeZero T) (m : Movie (S.weight + n) T), m.IsDisc ∧ Movie.IsGridOf G m := by
  classical
  have : Nonempty (Fin (S.weight + n)) := ⟨⟨0, by have := NeZero.pos n; omega⟩⟩
  obtain ⟨L⟩ := S.nonempty_slots hG.hi_lt
  choose N h h0 hN hpage hfix hsad hcount using fun k : ZMod n =>
    (Slots.isPage L k true).exists_saddles (Slots.isPage L (k + 1) false)
      (Slots.page_succ_eq_self_iff L k)
  obtain ⟨hT, P, hP, hval, hcover⟩ := exists_concatenation (fun k => N (k : ZMod n) + 1)
    (fun _ => Nat.succ_pos _)
    (fun k j => if j = 0 then L.page (k : ZMod n) false else h (k : ZMod n) (j - 1))
    (n := n) fun k _ => by simp [hN]
  let o : ℕ → ℕ := fun k => ∑ i ∈ range k, (N (i : ZMod n) + 1)
  replace hP : ∀ k < n, ∀ j ≤ N (k : ZMod n) + 1, P (o k + j : ℕ) =
      if j = 0 then L.page (k : ZMod n) false else h (k : ZMod n) (j - 1) := hP
  replace hval : ∀ k < n, ∀ j < N (k : ZMod n) + 1,
      ((o k + j : ℕ) : ZMod (o n)).val = o k + j := hval
  replace hcover : ∀ t : ZMod (o n), ∃ k < n, ∃ j < N (k : ZMod n) + 1,
      t = ((o k + j : ℕ) : ZMod (o n)) := hcover
  have hstart : ∀ k < n, P (o k + 0 : ℕ) = L.page (k : ZMod n) false := fun k hk =>
    (hP k hk 0 (Nat.zero_le _)).trans (if_pos rfl)
  have hblock : ∀ k < n, ∀ j ≤ N (k : ZMod n), P (o k + (j + 1) : ℕ) = h (k : ZMod n) j :=
    fun k hk j hj => (hP k hk (j + 1) (by omega)).trans (if_neg (Nat.succ_ne_zero j))
  have hnext : ∀ k j, ((o k + j : ℕ) : ZMod (o n)) + 1 = ((o k + (j + 1) : ℕ) : ZMod (o n)) :=
    fun k j => by push_cast; ring
  have hpages : ∀ t, Movie.IsPage (P t) := fun t => by
    obtain ⟨k, hk, j, hj, rfl⟩ := hcover t
    rcases j with _ | j
    · exact hstart k hk ▸ Slots.isPage L _ _
    · exact hblock k hk j (by omega) ▸ hpage _ j (by omega)
  -- vertices at their levels
  have hlev : ∀ s, L.pt (R.lo s : ZMod n) (L.col s) = R.startPt s ∧
      L.pt (R.hi s : ZMod n) (L.col s) = R.endPt s := fun s =>
    ⟨L.pt_col s _ le_rfl (by have := hG.hi_lt s; have := R.lo_lt_hi s; omega),
      L.pt_col s _ (R.lo_lt_hi s).le (hG.hi_lt s)⟩
  have hcol : ∀ k a, L.pt k a ∈ R.levelPts S.pts k →
      (R.IsStart (L.pt k a) → ∃ s, L.col s = a ∧ (R.lo s : ZMod n) = k) ∧
      (R.IsEnd (L.pt k a) → ∃ s, L.col s = a ∧ (R.hi s : ZMod n) = k) := by
    intro k a hmem
    constructor <;> rintro ⟨s, hs⟩
    · have hk := S.startPt_mem_iff.1 (hs ▸ hmem)
      exact ⟨s, L.pt_injective k (by rw [hs, ← hk, (hlev s).1]), hk⟩
    · have hk := S.endPt_mem_iff.1 (hs ▸ hmem)
      exact ⟨s, L.pt_injective k (by rw [hs, ← hk, (hlev s).2]), hk⟩
  have hlo : ∀ s, L.Active (R.lo s : ZMod n) true (L.col s) ∧
      ¬ L.Active (R.lo s : ZMod n) false (L.col s) := fun s => by
    simp only [Slots.Active, (hlev s).1, S.startPt_mem_iff, Rim.Meets, cond_true, cond_false,
      true_and, not_not]
    exact ⟨R.not_isEnd_of_isStart ⟨s, rfl⟩, s, rfl⟩
  have hhi : ∀ s, L.Active (R.hi s : ZMod n) false (L.col s) ∧
      ¬ L.Active (R.hi s : ZMod n) true (L.col s) := fun s => by
    simp only [Slots.Active, (hlev s).2, S.endPt_mem_iff, Rim.Meets, cond_true, cond_false,
      true_and, not_not]
    exact ⟨fun h => R.not_isEnd_of_isStart h ⟨s, rfl⟩, s, rfl⟩
  -- the event at a level
  have hchanged : ∀ k a, a ∈ Movie.changed (L.page k false) (L.page k true) ↔
      ∃ s, L.col s = a ∧ ((R.lo s : ZMod n) = k ∨ (R.hi s : ZMod n) = k) := by
    intro k a
    rw [Movie.mem_changed]
    constructor
    · intro hne
      have hmeets : ∀ b, ¬ R.Meets (L.pt k a) b → L.pt k a ∈ R.levelPts S.pts k →
          ∃ s, L.col s = a ∧ ((R.lo s : ZMod n) = k ∨ (R.hi s : ZMod n) = k) := by
        intro b hb hmem
        cases b <;> simp only [Rim.Meets, cond_true, cond_false, not_not] at hb
        · exact ((hcol k a hmem).1 hb).imp fun s h => ⟨h.1, Or.inl h.2⟩
        · exact ((hcol k a hmem).2 hb).imp fun s h => ⟨h.1, Or.inr h.2⟩
      by_cases hmem : L.pt k a ∈ R.levelPts S.pts k
      · by_cases hb : R.Meets (L.pt k a) false
        · by_cases hb' : R.Meets (L.pt k a) true
          · exact absurd (by simp [Slots.page, Slots.Active, hmem, hb, hb']) hne
          · exact hmeets _ hb' hmem
        · exact hmeets _ hb hmem
      · exact absurd (by simp [Slots.page, Slots.Active, hmem]) hne
    · rintro ⟨s, rfl, rfl | rfl⟩ e
      · rw [Slots.page_eq_self_iff.2 (hlo s).2] at e
        exact Slots.page_eq_self_iff.1 e.symm (hlo s).1
      · rw [Slots.page_eq_self_iff.2 (hhi s).2] at e
        exact Slots.page_eq_self_iff.1 e (hhi s).1
  have hevent : ∀ k, Movie.IsBirth (L.page k false) (L.page k true) ∨
      Movie.IsDeath (L.page k false) (L.page k true) := by
    intro k
    obtain ⟨s, hs⟩ : ∃ s, (R.lo s : ZMod n) = k ∨ (R.hi s : ZMod n) = k := by
      refine ⟨G.O.symm ⟨k.val, ZMod.val_lt k⟩, ?_⟩
      rcases hG.eq_lo_or_eq_hi (G.O.symm ⟨k.val, ZMod.val_lt k⟩) (r := ⟨k.val, ZMod.val_lt k⟩)
        (Or.inl (by simp)) with e | e
      · exact Or.inl (by simpa using e.symm)
      · exact Or.inr (by simpa using e.symm)
    rcases hs with rfl | rfl
    · have he : Movie.changed (L.page (R.lo s) false) (L.page (R.lo s) true) =
          {L.col s, L.col (R.loMate s)} := by
        ext a
        simp only [hchanged, mem_insert, mem_singleton]
        constructor
        · rintro ⟨t, rfl, e | e⟩
          · exact (R.eq_or_eq_of_lo s t e).imp (congrArg _) (congrArg _)
          · exact absurd e.symm (R.lo_ne_hi s t)
        · rintro (rfl | rfl)
          · exact ⟨s, rfl, Or.inl rfl⟩
          · exact ⟨_, rfl, Or.inl (R.lo_loMate s)⟩
      refine Or.inl ⟨?_, fun a ha => ?_⟩
      · rw [he, card_pair fun e => R.loMate_ne s (L.strictMono_col.injective e).symm]
      · rw [he, mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Slots.page_eq_self_iff.2 (hlo s).2
        · exact Slots.page_eq_self_iff.2 (R.lo_loMate s ▸ (hlo (R.loMate s)).2)
    · have he : Movie.changed (L.page (R.hi s) false) (L.page (R.hi s) true) =
          {L.col s, L.col (R.hiMate s)} := by
        ext a
        simp only [hchanged, mem_insert, mem_singleton]
        constructor
        · rintro ⟨t, rfl, e | e⟩
          · exact absurd e (R.lo_ne_hi t s)
          · exact (R.eq_or_eq_of_hi s t e).imp (congrArg _) (congrArg _)
        · rintro (rfl | rfl)
          · exact ⟨s, rfl, Or.inr rfl⟩
          · exact ⟨_, rfl, Or.inr (R.hi_hiMate s)⟩
      refine Or.inr ⟨?_, fun a ha => ?_⟩
      · rw [he, card_pair fun e => R.hiMate_ne s (L.strictMono_col.injective e).symm]
      · rw [he, mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Slots.page_eq_self_iff.2 (hhi s).2
        · exact Slots.page_eq_self_iff.2 (R.hi_hiMate s ▸ (hhi (R.hiMate s)).2)
  -- the active points of a page
  have hact : ∀ a t, P t a = a → ∃ s, L.col s = a := fun a t e => by
    refine (L.col_or_interior a).resolve_right fun hin => ?_
    obtain ⟨k, hk, j, hj, rfl⟩ := hcover t
    rcases j with _ | j
    · rw [hstart k hk] at e
      exact Slots.page_eq_self_iff.1 e ⟨(hin _).1, (hin _).2 _⟩
    · rw [hblock k hk j (by omega)] at e
      exact Slots.page_eq_self_iff.1 ((hfix _ j (by omega) a).1 e) ⟨(hin _).1, (hin _).2 _⟩
  have hfirst : ∀ k < n, P (o k + (0 + 1) : ℕ) = L.page (k : ZMod n) true := fun k hk => by
    rw [hblock k hk 0 (Nat.zero_le _), h0]
  have hlevel : ∀ k : ZMod n, ∀ b, ∃ t, P t = L.page k b := fun k b => by
    cases b
    · exact ⟨_, (hstart k.val (ZMod.val_lt k)).trans (by rw [ZMod.natCast_zmod_val])⟩
    · exact ⟨_, (hfirst k.val (ZMod.val_lt k)).trans (by rw [ZMod.natCast_zmod_val])⟩
  let m : Movie (S.weight + n) (o n) :=
    { mate := P
      involutive := fun t => (hpages t).involutive
      noncrossing := fun t => (hpages t).isNoncrossing
      step := fun t => by
        obtain ⟨k, hk, j, hj, rfl⟩ := hcover t
        rw [hnext]
        rcases j with _ | j
        · rw [hstart k hk, hfirst k hk]
          exact Or.inr ((hevent _).imp id Or.inl)
        · rw [hblock k hk j (by omega), hblock k hk (j + 1) (by omega)]
          exact Or.inr (Or.inr (Or.inr (hsad _ j (by omega))))
      exists_active := fun a => by
        rcases L.col_or_interior a with ⟨s, rfl⟩ | hin
        · obtain ⟨t, ht⟩ := hlevel (R.lo s) true
          exact ⟨t, fun e => Slots.page_eq_self_iff.1 (ht ▸ e) (hlo s).1⟩
        · obtain ⟨t, ht⟩ := hlevel 0 true
          exact ⟨t, fun e => Slots.page_eq_self_iff.1 (ht ▸ e) ⟨(hin 0).1, (hin 0).2 _⟩⟩
      stop_unique := by
        have key : ∀ a t, P t a ≠ a → P (t + 1) a = a → ∃ s, L.col s = a ∧ ∃ k < n,
            t = ((o k + 0 : ℕ) : ZMod (o n)) ∧ (R.hi s : ZMod n) = k := by
          intro a t h₁ h₂
          obtain ⟨k, hk, j, hj, rfl⟩ := hcover t
          rw [hnext] at h₂
          rcases j with _ | j
          · rw [hstart k hk] at h₁
            rw [hfirst k hk, Slots.page_eq_self_iff] at h₂
            obtain ⟨h₁, hm⟩ := not_not.1 (mt Slots.page_eq_self_iff.2 h₁)
            obtain ⟨s, hs, he⟩ := (hcol _ a h₁).2 (by
              simpa [Slots.Active, h₁, Rim.Meets] using h₂)
            exact ⟨s, hs, k, hk, rfl, he⟩
          · rw [hblock k hk j (by omega)] at h₁
            rw [hblock k hk (j + 1) (by omega), hfix _ _ (by omega)] at h₂
            exact absurd ((hfix _ j (by omega) a).2 h₂) h₁
        intro a t t' h₁ h₂ h₁' h₂'
        obtain ⟨s, rfl, k, hk, rfl, e⟩ := key a t h₁ h₂
        obtain ⟨s', hs', k', hk', rfl, e'⟩ := key _ t' h₁' h₂'
        rw [L.strictMono_col.injective hs', e, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk,
          Nat.mod_eq_of_lt hk'] at e'
        rw [e'] }
  have hlink : m.linkPts = univ.image L.col := by
    ext a
    simp only [Movie.mem_linkPts, mem_image, mem_univ, true_and]
    refine ⟨fun ⟨t, ht⟩ => hact a t ht, ?_⟩
    rintro ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := hlevel (R.lo s) false
    exact ⟨t, (congrFun ht _).trans (Slots.page_eq_self_iff.2 (hlo s).2)⟩
  refine ⟨o n, hT, m, ⟨fun a a' => ?_, ?_, ?_⟩, ⟨?_⟩⟩
  · -- connected
    let K : Setoid (Fin (S.weight + n)) := Relation.EqvGen.setoid fun a b => ∃ t, m.mate t a = b
    have hle : FlagSurface.flagSetoid S.changeEnd (R.changeSide S.pts)
        (R.changePolygon S.pts) ≤ K.comap L.place := by
      have h₀ : ∀ x, K (L.place x) (L.place (S.changeEnd x)) := fun x => by
        rw [Slots.place_changeEnd]
        obtain ⟨t, ht⟩ := hlevel x.1.1 x.1.2.2
        exact Relation.EqvGen.rel _ _ ⟨t, congrFun ht _⟩
      have h₁ : ∀ x, K (L.place x) (L.place (R.changeSide S.pts x)) := fun x => by
        rw [(Slots.place_changeSide x).1]
      have h₂ : ∀ x, K (L.place x) (L.place (R.changePolygon S.pts x)) := fun x => by
        have : L.place (R.changePolygon S.pts x) = L.place x := by
          simp only [Slots.place, Rim.changePolygon_val]
          split <;> rfl
        rw [this]
      exact sup_le (circleSetoid_le h₀ h₁) (circleSetoid_le h₁ h₂)
    have hsurj : ∀ a, ∃ x, L.place x = a := fun a => by
      rcases L.col_or_interior a with ⟨s, rfl⟩ | hin
      · exact ⟨L.flagAt _ _ (hlo s).1, L.idx_pt _ _⟩
      · exact ⟨L.flagAt 0 a ⟨(hin 0).1, (hin 0).2 _⟩, L.idx_pt _ _⟩
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj a'
    exact hle (hc x y)
  · rw [hlink]
    exact ⟨_, mem_image_of_mem _ (mem_univ (⟨0, NeZero.pos n⟩ : Fin n))⟩
  · -- Euler characteristic
    have hn : m.linkPts.card = n := by
      rw [hlink, card_image_of_injective _ L.strictMono_col.injective, card_univ, Fintype.card_fin]
    have h₁ := Movie.card_interior_add_card_linkPts (m := m)
    have h₂ := Movie.card_linkPts (m := m)
    have h₃ : m.saddles.card = ∑ k : ZMod n, N k := by
      have hs : m.saddles = ((range n).sigma fun k => range (N (k : ZMod n))).image
          fun x => ((o x.1 + (x.2 + 1) : ℕ) : ZMod (o n)) := by
        ext t
        simp only [Movie.saddles, mem_filter, mem_univ, true_and, mem_image, mem_sigma, mem_range,
          Sigma.exists]
        constructor
        · intro ht
          obtain ⟨k, hk, j, hj, rfl⟩ := hcover t
          rcases j with _ | j
          · have hd : m.IsBirthAt (o k + 0 : ℕ) ∨ m.IsDeathAt (o k + 0 : ℕ) := by
              simp only [Movie.IsBirthAt, Movie.IsDeathAt, hnext]
              show Movie.IsBirth (P _) (P _) ∨ Movie.IsDeath (P _) (P _)
              rw [hstart k hk, hfirst k hk]
              exact hevent _
            exact absurd ht (hd.elim Movie.not_isSaddleAt_of_isBirthAt
              Movie.not_isSaddleAt_of_isDeathAt)
          · exact ⟨k, j, ⟨hk, by omega⟩, rfl⟩
        · rintro ⟨k, j, ⟨hk, hj⟩, rfl⟩
          show Movie.IsSaddle (P _) (P _)
          rw [hnext, hblock k hk j hj.le, hblock k hk (j + 1) hj]
          exact hsad _ j hj
      rw [hs, card_image_of_injOn, card_sigma]
      · simp only [card_range]
        exact sum_nbij' (fun k => (k : ZMod n)) ZMod.val (fun _ _ => mem_univ _)
          (fun k _ => mem_range.2 (ZMod.val_lt k))
          (fun k hk => ZMod.val_natCast_of_lt (mem_range.1 hk)) (fun k _ => ZMod.natCast_zmod_val k)
          fun _ _ => rfl
      · rintro ⟨k, j⟩ hx ⟨k', j'⟩ hy e
        simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio] at hx hy
        have e' := congrArg ZMod.val e
        simp only at e'
        rw [hval k hx.1 (j + 1) (by omega), hval k' hy.1 (j' + 1) (by omega)] at e'
        have hmono : Monotone o := monotone_nat_of_le_succ fun i => by
          simp [o, sum_range_succ]
        have hs' : ∀ i, o (i + 1) = o i + (N (i : ZMod n) + 1) := fun i => sum_range_succ _ i
        rcases lt_trichotomy k k' with h | rfl | h
        · have := hs' k ▸ hmono (show k + 1 ≤ k' from h); omega
        · obtain rfl : j = j' := by omega
          rfl
        · have := hs' k' ▸ hmono (show k' + 1 ≤ k from h); omega
    have h₄ := S.four_mul_eulerChar
    rw [S.eulerChar_eq_one hS hc] at h₄
    have h₅ := L.numCircles_add_eq
    have h₆ := L.card_flag_eq
    have h₇ : 2 * (∑ k, numCircles (L.page k true) (L.page (k + 1) false) + ∑ k : ZMod n, N k) =
        n * (S.weight + n) + ∑ k, Nat.card {a // L.page (k + 1) false a = a} := by
      rw [← sum_add_distrib, mul_sum, sum_congr rfl fun k _ => by
        rw [hcount k, Movie.two_mul_numCircles_self (Slots.isPage L (k + 1) false).involutive],
        sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul]
    rw [Movie.eulerChar]
    simp only [weight] at *
    omega
  · -- the grid
    have hrow : ∀ r : Fin n, ((o r + 0 : ℕ) : ZMod (o n)).val = o r + 0 := fun r =>
      hval r r.isLt 0 (Nat.succ_pos _)
    have hev : ∀ k < n, m.IsBirthAt (o k + 0 : ℕ) ∨ m.IsDeathAt (o k + 0 : ℕ) := fun k hk => by
      simp only [Movie.IsBirthAt, Movie.IsDeathAt, hnext]
      show Movie.IsBirth (P _) (P _) ∨ Movie.IsDeath (P _) (P _)
      rw [hstart k hk, hfirst k hk]
      exact hevent _
    have hat : ∀ s (r : Fin n),
        (R.lo s : ZMod n) = (r : ℕ) ∨ (R.hi s : ZMod n) = (r : ℕ) →
        L.col s ∈ m.changedAt (o r + 0 : ℕ) := fun s r e => by
      show L.col s ∈ Movie.changed (P _) (P _)
      rw [hnext, hstart r r.isLt, hfirst r r.isLt, hchanged]
      exact ⟨s, rfl, e⟩
    refine
      { col := L.col
        row := fun r => ((o r + 0 : ℕ) : ZMod (o n))
        start := 0
        strictMono_col := L.strictMono_col
        exists_col := fun a => by simp [hlink]
        strictMono_row := fun r r' hr => ?_
        exists_row := fun t => ⟨?_, fun ht => ?_⟩
        col_mem_O := fun i => hat i _ (hG.eq_lo_or_eq_hi i (Or.inl rfl) |>.imp Eq.symm Eq.symm)
        col_mem_X := fun i => hat i _ (hG.eq_lo_or_eq_hi i (Or.inr rfl) |>.imp Eq.symm Eq.symm) }
    · show (((o r + 0 : ℕ) : ZMod (o n)) - 0).val < (((o r' + 0 : ℕ) : ZMod (o n)) - 0).val
      rw [sub_zero, sub_zero, hrow, hrow]
      exact sum_lt_sum_of_subset (f := fun i : ℕ => N (i : ZMod n) + 1)
        (range_subset_range.2 (le_of_lt hr)) (mem_range.2 hr)
        (by simp) (Nat.succ_pos _) fun _ _ _ => Nat.zero_le _
    · rintro ⟨r, rfl⟩
      exact hev r r.isLt
    · obtain ⟨k, hk, j, hj, rfl⟩ := hcover t
      rcases j with _ | j
      · exact ⟨⟨k, hk⟩, rfl⟩
      · refine absurd ?_ (ht.elim Movie.not_isSaddleAt_of_isBirthAt
          Movie.not_isSaddleAt_of_isDeathAt)
        show Movie.IsSaddle (P _) (P _)
        rw [hnext, hblock k hk j (by omega), hblock k hk (j + 1) (by omega)]
        exact hsad _ j (by omega)

end Matching.Sheet

end LowDimensionalTopology
