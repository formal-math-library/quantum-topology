/-
Numberings of the points of a normal surface on the edges of a triangulation exist.
-/
import Canon.Published5.NormalPairing
import Canon.Lemmas.NormalSurfaces.Counting.NoReversedEdge

/-!
# The points of a normal surface on the edges can be numbered

For coordinates that satisfy the matching equations, the edges of the triangulation can be laid out
on the line one after the other, provided that no edge is glued to itself with its ends exchanged.
In a triangulated manifold this never happens.

## Main results

* `Published5.edgePoints_eq_arcsAt_add`: the points on the side of a face are the ends of the arcs
  that cut off one of its ends.
* `Published5.nonempty_pointNumbering`: the numbering, if no edge is reversed.
* `Published5.nonempty_pointNumbering_of_manifold`: the numbering in a triangulated manifold.
* `Published5.exists_mem_pairings`: the arcs that cut off one corner in a face give a pairing.
* `Published5.exists_equiv_numberings`: the choice of the numbering does not matter.
-/

namespace Published5

open NormalSurfaces

variable {n : ℕ}

/-- There are no points between a corner and itself. -/
theorem edgePoints_self (x : Fin n × Fin 7 → ℕ) (t : Fin n) (i : Fin 4) :
    edgePoints x t i i = 0 := by
  simp [edgePoints]

/-- An edge has the same points from both ends. -/
theorem edgePoints_comm (x : Fin n × Fin 7 → ℕ) (t : Fin n) (i j : Fin 4) :
    edgePoints x t i j = edgePoints x t j i := by
  simp only [edgePoints, iff_comm]

/-- Every point on a side of a face is the end of an arc, which cuts off one of the two ends of that
side. -/
theorem edgePoints_eq_arcsAt_add (x : Fin n × Fin 7 → ℕ) (t : Fin n) {a b c : Fin 4}
    (hab : b ≠ a) (hac : c ≠ a) (hbc : b ≠ c) :
    edgePoints x t b c = arcsAt x t a b + arcsAt x t a c := by
  simp only [edgePoints, arcsAt, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | (simp [discSide, Fin.castLE]; try omega)

/-- Glued edges have equally many points. -/
theorem edgePoints_glue {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ} (hx : SatisfiesMatching G x)
    {t a u σ} (h : G.pairing (t, a) = some (u, σ)) {i j : Fin 4} (hi : i ≠ a) (hj : j ≠ a) :
    edgePoints x u.1 (σ i) (σ j) = edgePoints x t i j := by
  by_cases hij : i = j
  · subst hij; simp [edgePoints_self]
  have hσ := G.pairing_opposite _ _ _ h
  have h1 : ∀ k, k ≠ a → σ k ≠ u.2 := fun k hk e => hk (σ.injective (e.trans hσ.symm))
  rw [edgePoints_eq_arcsAt_add x u.1 (h1 i hi) (h1 j hj) (σ.injective.ne hij),
    edgePoints_eq_arcsAt_add x t hi hj hij, hx t a u σ h i hi, hx t a u σ h j hj]

/-- Finitely many intervals can be laid out one after the other. -/
theorem exists_layout {C : Type*} [Finite C] (w : C → ℕ) :
    ∃ (off : C → ℕ) (N : ℕ), (∀ p, p < N ↔ ∃ c q, q < w c ∧ off c + q = p) ∧
      ∀ c c' q q', q < w c → q' < w c' → off c + q = off c' + q' → c = c' ∧ q = q' := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  let F := finSigmaFinEquiv (n := fun i : Fin k => w (e.symm i))
  refine ⟨fun c => ∑ i : Fin (e c : ℕ), w (e.symm (Fin.castLE (e c).2.le i)), ∑ i, w (e.symm i),
    fun p => ⟨fun hp => ?_, ?_⟩, fun c c' q q' hq hq' h => ?_⟩
  · obtain ⟨⟨i, q⟩, hq⟩ := F.surjective ⟨p, hp⟩
    obtain ⟨c, rfl⟩ := e.surjective i
    have h2 := congrArg Fin.val hq
    rw [finSigmaFinEquiv_apply] at h2
    exact ⟨c, q, by simpa using q.2, h2⟩
  · rintro ⟨c, q, hq, rfl⟩
    have h2 := finSigmaFinEquiv_apply (n := fun i : Fin k => w (e.symm i))
      ⟨e c, ⟨q, by simpa using hq⟩⟩
    have h3 := (F ⟨e c, ⟨q, by simpa using hq⟩⟩).2
    simp only at h2
    rw [h2] at h3
    exact h3
  · have h1 : F ⟨e c, ⟨q, by simpa using hq⟩⟩ = F ⟨e c', ⟨q', by simpa using hq'⟩⟩ := by
      apply Fin.ext
      rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
      exact h
    have h2 := F.injective h1
    have h3 : c = c' := e.injective (congrArg Sigma.fst h2)
    subst h3
    refine ⟨rfl, ?_⟩
    omega

/-- The gluing identifies two directed edges of tetrahedra, with their directions. -/
def SameArrow (G : PartialGluing n) : Fin n × Fin 4 × Fin 4 → Fin n × Fin 4 × Fin 4 → Prop :=
  Relation.EqvGen fun (t, i, j) f =>
    ∃ a u σ, G.pairing (t, a) = some (u, σ) ∧ i ≠ a ∧ j ≠ a ∧ f = (u.1, σ i, σ j)

/-- The directed edge in the other direction. -/
def rev (e : Fin n × Fin 4 × Fin 4) : Fin n × Fin 4 × Fin 4 := (e.1, e.2.2, e.2.1)

/-- Identified edges are identified in the other direction too. -/
theorem SameArrow.rev {G : PartialGluing n} {e f} (h : SameArrow G e f) :
    SameArrow G (rev e) (rev f) := by
  induction h with
  | rel e f h =>
    obtain ⟨t, i, j⟩ := e
    obtain ⟨a, u, σ, h, hi, hj, rfl⟩ := h
    exact .rel _ _ ⟨a, u, σ, h, hj, hi, rfl⟩
  | refl e => exact .refl _
  | symm e f _ ih => exact .symm _ _ ih
  | trans e f g _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Identified edges have equally many points. -/
theorem SameArrow.edgePoints_eq {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (hx : SatisfiesMatching G x) {e f} (h : SameArrow G e f) :
    edgePoints x e.1 e.2.1 e.2.2 = edgePoints x f.1 f.2.1 f.2.2 := by
  induction h with
  | rel e f h =>
    obtain ⟨t, i, j⟩ := e
    obtain ⟨a, u, σ, h, hi, hj, rfl⟩ := h
    exact (edgePoints_glue hx h hi hj).symm
  | refl e => rfl
  | symm e f _ ih => exact ih.symm
  | trans e f g _ _ ih ih' => exact ih.trans ih'

/-- Points at one place of identified edges are the same. -/
theorem SameArrow.samePoint {G : PartialGluing n} (x : Fin n × Fin 7 → ℕ) {e f}
    (h : SameArrow G e f) (m : ℕ) :
    SamePoint G x (e.1, e.2.1, e.2.2, m) (f.1, f.2.1, f.2.2, m) := by
  induction h with
  | rel e f h =>
    obtain ⟨t, i, j⟩ := e
    obtain ⟨a, u, σ, h, hi, hj, rfl⟩ := h
    exact .rel _ _ (Or.inr ⟨a, u, σ, h, hi, hj, rfl⟩)
  | refl e => exact .refl _
  | symm e f _ ih => exact .symm _ _ ih
  | trans e f g _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Points can be numbered**: for coordinates that satisfy the matching equations there is a
numbering, provided that no edge of the triangulation is glued to itself with its ends exchanged,
which never happens in a manifold. -/
theorem nonempty_pointNumbering {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (hx : SatisfiesMatching G x) (hG : ∀ t i j, i ≠ j → ¬ SameArrow G (t, i, j) (t, j, i)) :
    Nonempty (PointNumbering G x) := by
  classical
  let w : Fin n × Fin 4 × Fin 4 → ℕ := fun e => edgePoints x e.1 e.2.1 e.2.2
  have hwr : ∀ e, w (rev e) = w e := fun e => edgePoints_comm x _ _ _
  let S : Setoid (Fin n × Fin 4 × Fin 4) :=
    { r := fun e f => SameArrow G e f ∨ SameArrow G e (rev f)
      iseqv :=
        { refl := fun e => Or.inl (.refl _)
          symm := by
            rintro e f (h | h)
            · exact Or.inl (.symm _ _ h)
            · exact Or.inr (.symm _ _ h.rev)
          trans := by
            rintro e f g (h | h) (h' | h')
            · exact Or.inl (.trans _ _ _ h h')
            · exact Or.inr (.trans _ _ _ h h')
            · exact Or.inr (.trans _ _ _ h h'.rev)
            · exact Or.inl (.trans _ _ _ h h'.rev) } }
  let r : Fin n × Fin 4 × Fin 4 → Fin n × Fin 4 × Fin 4 := fun e => (Quotient.mk S e).out
  have hr : ∀ e, SameArrow G e (r e) ∨ SameArrow G e (rev (r e)) := fun e =>
    S.symm (Quotient.mk_out (s := S) e)
  have hwS : ∀ e f, (SameArrow G e f ∨ SameArrow G e (rev f)) → w e = w f := by
    rintro e f (h | h)
    · exact h.edgePoints_eq hx
    · exact (h.edgePoints_eq hx).trans (hwr f)
  obtain ⟨off, N, hN, hoff⟩ := exists_layout fun c : Quotient S => w c.out
  -- the place of a point on the representative of its edge
  let place : Fin n × Fin 4 × Fin 4 → ℕ → ℕ := fun e m =>
    if SameArrow G e (r e) then m else w e - 1 - m
  have hplace : ∀ e m, m < w e → place e m < w e := fun e m hm => by
    simp only [place]; split_ifs <;> omega
  let num : Fin n × Fin 4 × Fin 4 → ℕ → ℕ := fun e m =>
    if w e ≤ m then 0 else off (Quotient.mk S e) + place e m + 1
  have hpoint : ∀ e m, m < w e →
      SamePoint G x (e.1, e.2.1, e.2.2, m) ((r e).1, (r e).2.1, (r e).2.2, place e m) := by
    intro e m hm
    simp only [place]
    split_ifs with h
    · exact h.samePoint x m
    · have h' := (hr e).resolve_left h
      refine .trans _ _ _ (h'.samePoint x m) (.rel _ _ (Or.inl ⟨w e - 1 - m, ?_, rfl⟩))
      have := hwS e (r e) (hr e)
      have h2 : edgePoints x (rev (r e)).1 (rev (r e)).2.1 (rev (r e)).2.2 = w e :=
        (hwr (r e)).trans this.symm
      rw [h2]; omega
  have hinv : ∀ p q, SamePoint G x p q →
      num (p.1, p.2.1, p.2.2.1) p.2.2.2 = num (q.1, q.2.1, q.2.2.1) q.2.2.2 := by
    intro p q h
    induction h with
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q s _ _ ih ih' => exact ih.trans ih'
    | rel p q h =>
      obtain ⟨t, i, j, m⟩ := p
      rcases h with ⟨m', hm, rfl⟩ | ⟨a, u, σ, h, hi, hj, rfl⟩
      · have hw : w (t, i, j) = m + m' + 1 := hm.symm
        have hw' : w (t, j, i) = m + m' + 1 := (hwr (t, i, j)).trans hw
        have hij : i ≠ j := fun e => by
          subst e
          rw [edgePoints_self] at hm
          omega
        have hc : Quotient.mk S (t, i, j) = Quotient.mk S (t, j, i) :=
          Quotient.sound (Or.inr (.refl _))
        have hrr : r (t, j, i) = r (t, i, j) := congrArg Quotient.out hc.symm
        simp only [num, hw, hw', hc, place, hrr]
        by_cases h : SameArrow G (t, i, j) (r (t, i, j))
        · have h' : ¬ SameArrow G (t, j, i) (r (t, i, j)) := fun h' =>
            hG t i j hij (.trans _ _ _ h (.symm _ _ h'))
          simp only [h, h', if_true, if_false]
          split_ifs <;> omega
        · have h' : SameArrow G (t, j, i) (r (t, i, j)) := ((hr (t, i, j)).resolve_left h).rev
          simp only [h, h', if_true, if_false]
          split_ifs <;> omega
      · have hs : SameArrow G (t, i, j) (u.1, σ i, σ j) := .rel _ _ ⟨a, u, σ, h, hi, hj, rfl⟩
        have hw : w (t, i, j) = w (u.1, σ i, σ j) := hwS _ _ (Or.inl hs)
        have hc : Quotient.mk S (t, i, j) = Quotient.mk S (u.1, σ i, σ j) :=
          Quotient.sound (Or.inl hs)
        have hrr : r (t, i, j) = r (u.1, σ i, σ j) := congrArg Quotient.out hc
        have hiff : SameArrow G (t, i, j) (r (u.1, σ i, σ j)) ↔
            SameArrow G (u.1, σ i, σ j) (r (u.1, σ i, σ j)) :=
          ⟨fun h => .trans _ _ _ (.symm _ _ hs) h, fun h => .trans _ _ _ hs h⟩
        simp only [num, place, hw, hc, hrr, hiff]
  refine ⟨⟨N, fun t i j m => num (t, i, j) m, fun t i j m => ?_, fun t i j m u k l m' h0 => ?_,
    fun t i j => ?_, fun p hp => ?_⟩⟩
  · simp only [num]
    split_ifs with h
    · simpa using h
    · simpa using h
  · refine ⟨fun h => ?_, fun h => hinv _ _ h⟩
    have hm : m < w (t, i, j) := by
      by_contra hm
      exact h0 (if_pos (not_lt.1 hm))
    have hm' : m' < w (u, k, l) := by
      by_contra hm'
      exact h0 (h.trans (if_pos (not_lt.1 hm')))
    simp only [num, not_le.2 hm, not_le.2 hm', if_false, add_left_inj] at h
    have h1 : w (Quotient.mk S (t, i, j)).out = w (t, i, j) := (hwS _ _ (hr (t, i, j))).symm
    have h2 : w (Quotient.mk S (u, k, l)).out = w (u, k, l) := (hwS _ _ (hr (u, k, l))).symm
    obtain ⟨hc, hp⟩ := hoff _ _ _ _ (h1.symm ▸ hplace _ _ hm) (h2.symm ▸ hplace _ _ hm') h
    have hrr : r (t, i, j) = r (u, k, l) := congrArg Quotient.out hc
    have h3 := hpoint _ _ hm
    rw [hrr, hp] at h3
    exact .trans _ _ _ h3 (.symm _ _ (hpoint _ _ hm'))
  · by_cases h : SameArrow G (t, i, j) (r (t, i, j))
    · left
      intro m hm
      have hm : m + 1 < w (t, i, j) := hm
      simp only [num, place, h, if_true]
      rw [if_neg (by omega), if_neg (by omega)]
      omega
    · right
      intro m hm
      have hm : m + 1 < w (t, i, j) := hm
      simp only [num, place, h, if_false]
      rw [if_neg (by omega), if_neg (by omega)]
      omega
  · constructor
    · rintro ⟨t, i, j, m, rfl⟩
      have hm : m < w (t, i, j) := by
        by_contra hm
        exact hp (if_pos (not_lt.1 hm))
      have h1 : w (Quotient.mk S (t, i, j)).out = w (t, i, j) := (hwS _ _ (hr (t, i, j))).symm
      have := (hN (off (Quotient.mk S (t, i, j)) + place (t, i, j) m)).2
        ⟨_, _, h1.symm ▸ hplace _ _ hm, rfl⟩
      simp only [num, not_le.2 hm, if_false]
      omega
    · intro hpN
      obtain ⟨c, q, hq, hcq⟩ := (hN (p - 1)).1 (by omega)
      have hc : Quotient.mk S c.out = c := Quotient.out_eq c
      have hrr : r c.out = c.out := congrArg Quotient.out hc
      refine ⟨c.out.1, c.out.2.1, c.out.2.2, q, ?_⟩
      show num c.out q = p
      have hs : SameArrow G c.out (r c.out) := hrr.symm ▸ .refl _
      simp only [num, place, hs, if_true, hc, not_le.2 hq, if_false]
      omega

/-- Identified edges belong to one class of the mirror double. -/
theorem SameArrow.endPair_eq {G : PartialGluing n} {e f} (h : SameArrow G e f) :
    (mirrorDouble G).endPair ((e.1, false), e.2) =
      (mirrorDouble G).endPair ((f.1, false), f.2) := by
  induction h with
  | rel e f h =>
    obtain ⟨t, i, j⟩ := e
    obtain ⟨a, u, σ, h, hi, hj, rfl⟩ := h
    have h' := (mirrorDouble G).endPair_map (t := (t, false)) hi.symm hj.symm
    simp only [mirrorDouble, mirrorPair_of_some G h] at h'
    exact h'.symm
  | refl e => rfl
  | symm e f _ ih => exact ih.symm
  | trans e f g _ _ ih ih' => exact ih.trans ih'

/-- **In a triangulated 3-manifold, with or without boundary, points can be numbered** for all
coordinates that satisfy the matching equations. -/
theorem nonempty_pointNumbering_of_manifold {G : PartialGluing n}
    [ChartedSpace (EuclideanHalfSpace 3) G.space] {x : Fin n × Fin 7 → ℕ}
    (hx : SatisfiesMatching G x) : Nonempty (PointNumbering G x) :=
  nonempty_pointNumbering hx fun t i j hij h =>
    hasNoReversedEdge_mirrorDouble (G := G) (t, false) i j hij h.endPair_eq

/-- A sequence with steps of one in one direction is given by its first term. -/
theorem eq_add_or_add_eq {w : ℕ} {f : ℕ → ℕ}
    (hf : (∀ m, m + 1 < w → f (m + 1) = f m + 1) ∨ ∀ m, m + 1 < w → f m = f (m + 1) + 1) :
    (∀ m < w, f m = f 0 + m) ∨ ∀ m < w, f m + m = f 0 := by
  rcases hf with hf | hf
  · left
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro h; rw [hf m h, ih (by omega)]; ring
  · right
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro h; have := hf m h; have := ih (by omega); omega

/-- Two sequences of consecutive numbers, each with a direction, are paired term by term. -/
theorem exists_intervalPairing {w : ℕ} (hw : 0 < w) {f g : ℕ → ℕ}
    (hf : (∀ m, m + 1 < w → f (m + 1) = f m + 1) ∨ ∀ m, m + 1 < w → f m = f (m + 1) + 1)
    (hg : (∀ m, m + 1 < w → g (m + 1) = g m + 1) ∨ ∀ m, m + 1 < w → g m = g (m + 1) + 1) :
    ∃ π : IntervalPairing, ∀ p q, π.Sends p q ↔ ∃ m < w, f m = p ∧ g m = q := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rcases eq_add_or_add_eq hf with hf | hf <;> rcases eq_add_or_add_eq hg with hg | hg
  · refine ⟨⟨f 0, f 0 + v, g 0, g 0 + v, by omega, Or.inl (by omega)⟩, fun p q => ?_⟩
    simp only [IntervalPairing.Sends, le_add_iff_nonneg_right, zero_le, if_true]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨p - f 0, by omega, by rw [hf _ (by omega)]; omega, by rw [hg _ (by omega)]; omega⟩
    · rintro ⟨m, hm, rfl, rfl⟩
      rw [hf m hm, hg m hm]
      omega
  · have h0 := hg v (by omega)
    refine ⟨⟨f 0, f 0 + v, g 0, g v, by omega, Or.inr (by omega)⟩, fun p q => ?_⟩
    simp only [IntervalPairing.Sends]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := hg (p - f 0) (by omega)
      refine ⟨p - f 0, by omega, by rw [hf _ (by omega)]; omega, ?_⟩
      split_ifs at h3 <;> omega
    · rintro ⟨m, hm, rfl, rfl⟩
      have := hg m hm
      rw [hf m hm]
      split_ifs <;> omega
  · have h0 := hf v (by omega)
    refine ⟨⟨f v, f 0, g v, g 0, by omega, Or.inr (by rw [hg v (by omega)]; omega)⟩, fun p q => ?_⟩
    simp only [IntervalPairing.Sends, hg v (by omega)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨f 0 - p, by omega, ?_, ?_⟩
      · have := hf (f 0 - p) (by omega)
        omega
      · rw [hg _ (by omega)]
        split_ifs at h3 <;> omega
    · rintro ⟨m, hm, rfl, rfl⟩
      have := hf m hm
      rw [hg m hm]
      split_ifs <;> omega
  · have h0 := hf v (by omega)
    have h0' := hg v (by omega)
    refine ⟨⟨f v, f 0, g v, g 0, by omega, Or.inl (by omega)⟩, fun p q => ?_⟩
    simp only [IntervalPairing.Sends]
    rw [if_pos (by omega)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := hf (f 0 - p) (by omega)
      have h5 := hg (f 0 - p) (by omega)
      exact ⟨f 0 - p, by omega, by omega, by omega⟩
    · rintro ⟨m, hm, rfl, rfl⟩
      have h4 := hf m hm
      have h5 := hg m hm
      omega

/-- The arcs that cut off one corner in a face give a pairing, which sends the points on the one
side at this corner, from the corner on, to those on the other side. -/
theorem exists_mem_pairings {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ} (ν : PointNumbering G x)
    (t : Fin n) {a b c d : Fin 4} (h : [a, b, c, d].Nodup) (hw : 0 < arcsAt x t a b) :
    ∃ g ∈ ν.pairings, ∀ p q, g.Sends p q ↔
      ∃ m < arcsAt x t a b, ν.num t b c m = p ∧ ν.num t b d m = q := by
  have h1 : edgePoints x t b c = arcsAt x t a b + arcsAt x t a c := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h
    exact edgePoints_eq_arcsAt_add x t (by tauto) (by tauto) (by tauto)
  have h2 : edgePoints x t b d = arcsAt x t a b + arcsAt x t a d := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h
    exact edgePoints_eq_arcsAt_add x t (by tauto) (by tauto) (by tauto)
  obtain ⟨g, hg⟩ := exists_intervalPairing hw (f := ν.num t b c) (g := ν.num t b d)
    ((ν.num_succ t b c).imp (fun h m hm => h m (by omega)) fun h m hm => h m (by omega))
    ((ν.num_succ t b d).imp (fun h m hm => h m (by omega)) fun h m hm => h m (by omega))
  exact ⟨g, ⟨t, a, b, c, d, h, hw, hg⟩, hg⟩

/-- From one numbering to another. -/
theorem exists_renumbering {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (ν ν' : PointNumbering G x) :
    ∃ f : ℕ → ℕ, (∀ t i j m, f (ν.num t i j m) = ν'.num t i j m) ∧
      ∀ p q, SameOrbit ν.pairings p q → SameOrbit ν'.pairings (f p) (f q) := by
  classical
  have key : ∀ t i j m u k l m', ν.num t i j m = ν.num u k l m' →
      ν'.num t i j m = ν'.num u k l m' := by
    intro t i j m u k l m' h
    by_cases h0 : ν.num t i j m = 0
    · rw [(ν'.num_eq_zero_iff t i j m).2 ((ν.num_eq_zero_iff t i j m).1 h0),
        (ν'.num_eq_zero_iff u k l m').2 ((ν.num_eq_zero_iff u k l m').1 (h ▸ h0))]
    · have h0' : ν'.num t i j m ≠ 0 := fun h' =>
        h0 ((ν.num_eq_zero_iff t i j m).2 ((ν'.num_eq_zero_iff t i j m).1 h'))
      exact (ν'.num_eq_num_iff _ _ _ _ _ _ _ _ h0').2 ((ν.num_eq_num_iff _ _ _ _ _ _ _ _ h0).1 h)
  let f : ℕ → ℕ := fun p =>
    if h : ∃ q : Fin n × Fin 4 × Fin 4 × ℕ, ν.num q.1 q.2.1 q.2.2.1 q.2.2.2 = p then
      ν'.num h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2 else 0
  have hf : ∀ t i j m, f (ν.num t i j m) = ν'.num t i j m := by
    intro t i j m
    have h : ∃ q : Fin n × Fin 4 × Fin 4 × ℕ,
        ν.num q.1 q.2.1 q.2.2.1 q.2.2.2 = ν.num t i j m := ⟨(t, i, j, m), rfl⟩
    simp only [f]
    rw [dif_pos h]
    exact key _ _ _ _ _ _ _ _ h.choose_spec
  refine ⟨f, hf, fun p q h => ?_⟩
  induction h with
  | refl p => exact .refl _
  | symm p q _ ih => exact .symm _ _ ih
  | trans p q r _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel p q h =>
    obtain ⟨g, ⟨t, a, b, c, d, hn, hw, hg⟩, hs⟩ := h
    obtain ⟨m, hm, rfl, rfl⟩ := (hg p q).1 hs
    obtain ⟨g', hg', hs'⟩ := exists_mem_pairings ν' t hn hw
    exact .rel _ _ ⟨g', hg', (hs' _ _).2 ⟨m, hm, (hf _ _ _ _).symm, (hf _ _ _ _).symm⟩⟩

/-- **The choice of the numbering does not matter**: two numberings of the points have equally many
numbers and corresponding orbits. -/
theorem exists_equiv_numberings {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (ν ν' : PointNumbering G x) :
    ν.N = ν'.N ∧ ∃ e : Set.Icc 1 ν.N ≃ Set.Icc 1 ν'.N, ∀ p q : Set.Icc 1 ν.N,
      SameOrbit ν.pairings p q ↔ SameOrbit ν'.pairings (e p) (e q) := by
  have hmap : ∀ ν ν' : PointNumbering G x, ∀ f : ℕ → ℕ,
      (∀ t i j m, f (ν.num t i j m) = ν'.num t i j m) → ∀ p ∈ Set.Icc 1 ν.N,
        f p ∈ Set.Icc 1 ν'.N ∧ ∀ f' : ℕ → ℕ, (∀ t i j m, f' (ν'.num t i j m) = ν.num t i j m) →
          f' (f p) = p := by
    intro ν ν' f hf p hp
    have hp0 : p ≠ 0 := Nat.one_le_iff_ne_zero.1 hp.1
    obtain ⟨t, i, j, m, rfl⟩ := (ν.exists_num_eq_iff p hp0).2 hp.2
    have h0 : ν'.num t i j m ≠ 0 := fun h' =>
      hp0 ((ν.num_eq_zero_iff t i j m).2 ((ν'.num_eq_zero_iff t i j m).1 h'))
    rw [hf]
    exact ⟨⟨Nat.one_le_iff_ne_zero.2 h0, (ν'.exists_num_eq_iff _ h0).1 ⟨t, i, j, m, rfl⟩⟩,
      fun f' hf' => hf' t i j m⟩
  obtain ⟨f, hf, hfo⟩ := exists_renumbering ν ν'
  obtain ⟨f', hf', hfo'⟩ := exists_renumbering ν' ν
  let e : Set.Icc 1 ν.N ≃ Set.Icc 1 ν'.N :=
    { toFun := fun p => ⟨f p, (hmap ν ν' f hf p p.2).1⟩
      invFun := fun p => ⟨f' p, (hmap ν' ν f' hf' p p.2).1⟩
      left_inv := fun p => Subtype.ext ((hmap ν ν' f hf p p.2).2 f' hf')
      right_inv := fun p => Subtype.ext ((hmap ν' ν f' hf' p p.2).2 f hf) }
  refine ⟨?_, e, fun p q => ⟨hfo p q, fun h => ?_⟩⟩
  · have := Nat.card_congr e
    simpa using this
  · have := hfo' _ _ h
    rwa [show f' (e p) = p from (hmap ν ν' f hf p p.2).2 f' hf',
      show f' (e q) = q from (hmap ν ν' f hf q q.2).2 f' hf'] at this

end Published5
