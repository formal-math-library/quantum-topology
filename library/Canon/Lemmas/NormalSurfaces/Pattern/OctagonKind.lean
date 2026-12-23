/-
A curve that meets each edge at most twice is a triangle, a square or an octagon.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.CornerArcs
import Mathlib.Data.Set.Card

/-!
# Curves that meet each edge at most twice

The arcs of one class, counted from their corners among themselves, form a system of normal arcs
in its own right, and a colouring of that system which agrees at common ends is constant when the
classes are no larger than the curves.  Of the finitely many systems with at most two ends on an
edge, all but the triangles, squares and octagons have such a colouring with two colours.

* `NormalSurfaces.exists_kind_of_crossesAtMostTwice`: the arcs of such a class are those of one
  of the ten kinds.
* `NormalSurfaces.exists_coordinates_of_crossing_le_two`: when at most one class meets an edge
  twice, the numbers of the kinds are coordinates with at most one octagon.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface

namespace NormalSurfaces

open CornerArc

variable {A : Fin 4 → Fin 4 → ℕ}

section Table

/-- The two corners other than two given ones. -/
def otherCorners (a b : Fin 4) : Fin 4 × Fin 4 :=
  if a ≠ 0 ∧ b ≠ 0 then
    (0, if a ≠ 1 ∧ b ≠ 1 then 1 else if a ≠ 2 ∧ b ≠ 2 then 2 else 3)
  else if a ≠ 1 ∧ b ≠ 1 then (1, if a ≠ 2 ∧ b ≠ 2 then 2 else 3) else (2, 3)

/-- The corners other than `a` and `b` are two different ones. -/
theorem otherCorners_spec : ∀ a b : Fin 4, a ≠ b →
    a ≠ (otherCorners a b).1 ∧ a ≠ (otherCorners a b).2 ∧ b ≠ (otherCorners a b).1 ∧
      b ≠ (otherCorners a b).2 ∧ (otherCorners a b).1 ≠ (otherCorners a b).2 := by
  decide +kernel

/-- Numbers on the six edges as a symmetric table. -/
def weightTable (u₁ u₂ u₃ v₁ v₂ w : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0, u₁, u₂, u₃], ![u₁, 0, v₁, v₂], ![u₂, v₁, 0, w], ![u₃, v₂, w, 0]]

/-- The numbers of arcs at the corners that numbers on the edges leave. -/
def cornerNumber (W : Fin 4 → Fin 4 → ℕ) (a b : Fin 4) : ℕ :=
  if a = b then 0
  else (W b (otherCorners a b).1 + W b (otherCorners a b).2 -
    W (otherCorners a b).1 (otherCorners a b).2) / 2

/-- The numbers at the corners add up to those on the edges. -/
def IsWeightTable (n W : Fin 4 → Fin 4 → ℕ) : Prop :=
  ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → n a b + n a c = W b c

instance (n W : Fin 4 → Fin 4 → ℕ) : Decidable (IsWeightTable n W) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The colour of the arc in the face `a` at the position `j` on the edge from `p` to `q`. -/
def colourAt (n : Fin 4 → Fin 4 → ℕ) (C : Fin 4 → Fin 4 → ℕ → Bool) (a p q : Fin 4) (j : ℕ) :
    Bool :=
  if j < n a p then C a p j else C a q (n a p + n a q - 1 - j)

/-- A colouring of numbered arcs that is the same in both faces at every end. -/
def AgreesAtEnds (n : Fin 4 → Fin 4 → ℕ) (C : Fin 4 → Fin 4 → ℕ → Bool) : Prop :=
  ∀ p q a d : Fin 4, p ≠ q → a ≠ p → a ≠ q → d ≠ p → d ≠ q → a < d →
    ∀ j : Fin 2, j.val < n a p + n a q → colourAt n C a p q j = colourAt n C d p q j

instance (n : Fin 4 → Fin 4 → ℕ) (C : Fin 4 → Fin 4 → ℕ → Bool) : Decidable (AgreesAtEnds n C) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- Seven colourings: the innermost triangle at a corner, or the first of parallel squares. -/
def arcColour (i : Fin 7) (_a b : Fin 4) (j : ℕ) : Bool :=
  if i.val < 4 then decide (b.val = i.val ∧ j = 0)
  else decide (j = if b.val = 0 ∨ b.val = i.val - 3 then 0 else 1)

/-- The colouring takes both values on the arcs. -/
def TakesBoth (n : Fin 4 → Fin 4 → ℕ) (C : Fin 4 → Fin 4 → ℕ → Bool) : Prop :=
  ∀ v : Bool, ∃ a b : Fin 4, ∃ j : Fin 2, j.val < n a b ∧ C a b j = v

instance (n : Fin 4 → Fin 4 → ℕ) (C : Fin 4 → Fin 4 → ℕ → Bool) : Decidable (TakesBoth n C) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- With at most two ends on an edge, the systems of arcs that no colouring divides are those of
the ten kinds. -/
theorem exists_kind_or_colour : ∀ u₁ u₂ u₃ v₁ v₂ w : Fin 3,
    IsWeightTable (cornerNumber (weightTable u₁ u₂ u₃ v₁ v₂ w))
        (weightTable u₁ u₂ u₃ v₁ v₂ w) →
      (∃ a b, cornerNumber (weightTable u₁ u₂ u₃ v₁ v₂ w) a b ≠ 0) →
        (∃ k : Fin 10, ∀ a b,
          cornerNumber (weightTable u₁ u₂ u₃ v₁ v₂ w) a b = arcNumber k a b) ∨
        ∃ i : Fin 7, AgreesAtEnds (cornerNumber (weightTable u₁ u₂ u₃ v₁ v₂ w)) (arcColour i) ∧
          TakesBoth (cornerNumber (weightTable u₁ u₂ u₃ v₁ v₂ w)) (arcColour i) := by
  decide +kernel

/-- A triangle or a square has at most one end on each edge. -/
theorem arcNumber_add_le_one : ∀ (k : Fin 10) (a b c : Fin 4), k.val < 7 → a ≠ b → a ≠ c →
    b ≠ c → arcNumber k a b + arcNumber k a c ≤ 1 := by
  decide +kernel

/-- An octagon crosses some edge twice. -/
theorem exists_arcNumber_add_eq_two : ∀ k : Fin 10, 7 ≤ k.val →
    ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ arcNumber k a b = 1 ∧ arcNumber k a c = 1 := by
  decide +kernel

/-- The kind is given by the corners at which it has arcs. -/
theorem kind_ext : ∀ k l : Fin 10, (∀ a b, arcNumber k a b = arcNumber l a b) → k = l := by
  decide +kernel

end Table

section Class

variable (r : Setoid (CornerArc A)) (α : CornerArc A)

/-- The arcs of the class of `α` in the face `a` at the corner `b`. -/
def classArcs (a b : Fin 4) : Set (CornerArc A) :=
  {β | r α β ∧ β.face = a ∧ β.corner = b}

/-- The arcs of the class of `α` in the face `a` with an end on the edge from `p` to `q` before
the position `i`. -/
def classBelow (a p q : Fin 4) (i : ℕ) : Set (CornerArc A) :=
  {β | r α β ∧ β.face = a ∧ β.EndsOn p q ∧ β.indexFrom p q < i}

/-- The number of an arc among those of its class at its corner. -/
noncomputable def classRank (β : CornerArc A) : ℕ :=
  {γ ∈ classArcs r α β.face β.corner | γ.index < β.index}.ncard

/-- The class meets every edge at most twice. -/
def CrossesAtMostTwice : Prop :=
  ∀ (p q : Fin 4) (β γ δ : CornerArc A), r α β → r α γ → r α δ → β.EndsOn p q → γ.EndsOn p q →
    δ.EndsOn p q → β.indexFrom p q = γ.indexFrom p q ∨ β.indexFrom p q = δ.indexFrom p q ∨
      γ.indexFrom p q = δ.indexFrom p q

variable {r α}

/-- An arc lies in a face off its corner. -/
theorem CornerArc.face_ne_corner (hA : IsArcBalanced A) (β : CornerArc A) :
    β.face ≠ β.corner := fun h => by
  have := β.index_lt
  rw [← h, hA.1] at this
  exact absurd this (Nat.not_lt_zero _)

/-- The arcs of a class before a position are as many in either face at an edge. -/
theorem ncard_classBelow_eq (hA : IsArcBalanced A) (hr : JoinsEnds r) {a d p q : Fin 4}
    (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) (hdp : d ≠ p) (hdq : d ≠ q) (i : ℕ) :
    (classBelow r α a p q i).ncard = (classBelow r α d p q i).ncard := by
  have next' : ∀ {a d : Fin 4}, a ≠ p → a ≠ q → d ≠ p → d ≠ q → ∀ β ∈ classBelow r α a p q i,
      ∃ γ ∈ classBelow r α d p q i, γ.indexFrom p q = β.indexFrom p q := by
    rintro a d hap haq hdp hdq β ⟨hβ, rfl, hβe, hβi⟩
    obtain ⟨γ, hγf, hγe, hγi⟩ := exists_indexFrom_eq A hpq hdp hdq (i := β.indexFrom p q)
      ((hA.2 p q β.face d hpq hap haq hdp hdq) ▸ indexFrom_lt hβe)
    exact ⟨γ, ⟨Setoid.trans' r hβ (hr β γ p q hβe hγe hγi.symm), hγf, hγe, hγi.symm ▸ hβi⟩,
      hγi⟩
  choose f hf using next' hap haq hdp hdq
  refine Set.ncard_congr f (fun β hβ => (hf β hβ).1) (fun β γ hβ hγ h => ?_) fun γ hγ => ?_
  · exact eq_of_indexFrom hβ.2.2.1 hγ.2.2.1 (hβ.2.1.trans hγ.2.1.symm)
      ((hf β hβ).2.symm.trans ((congrArg (CornerArc.indexFrom · p q) h).trans (hf γ hγ).2))
  · obtain ⟨β, hβ, hi⟩ := next' hdp hdq hap haq γ hγ
    exact ⟨β, hβ, eq_of_indexFrom (hf β hβ).1.2.2.1 hγ.2.2.1
      ((hf β hβ).1.2.1.trans hγ.2.1.symm) ((hf β hβ).2.trans hi)⟩

/-- The ends of a class on an edge are those of its arcs at either corner. -/
theorem ncard_classBelow_top {a p q : Fin 4} (hpq : p ≠ q) (hap : a ≠ p) (haq : a ≠ q) {i : ℕ}
    (hi : A a p + A a q ≤ i) :
    (classBelow r α a p q i).ncard =
      (classArcs r α a p).ncard + (classArcs r α a q).ncard := by
  rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun β h h' => hpq (h.2.2.symm.trans h'.2.2))]
  congr 1
  ext β
  constructor
  · rintro ⟨hβ, hf, he, -⟩
    exact he.2.2.2.imp (fun h => ⟨hβ, hf, h⟩) fun h => ⟨hβ, hf, h⟩
  · rintro (⟨hβ, rfl, hc⟩ | ⟨hβ, rfl, hc⟩)
    · exact ⟨hβ, rfl, ⟨hpq, hap, haq, .inl hc⟩,
        (indexFrom_lt ⟨hpq, hap, haq, .inl hc⟩).trans_le hi⟩
    · exact ⟨hβ, rfl, ⟨hpq, hap, haq, .inr hc⟩,
        (indexFrom_lt ⟨hpq, hap, haq, .inr hc⟩).trans_le hi⟩

/-- The number of an arc is less than the number of arcs of its class at its corner. -/
theorem classRank_lt {β : CornerArc A} (hβ : r α β) :
    classRank r α β < (classArcs r α β.face β.corner).ncard :=
  Set.ncard_lt_ncard ⟨fun _ h => h.1, fun h => lt_irrefl _ (h (show β ∈ _ from ⟨hβ, rfl, rfl⟩)).2⟩

/-- The arcs of a class at one corner have different numbers. -/
theorem eq_of_classRank {β γ : CornerArc A} (hβ : r α β) (hγ : r α γ) (hf : β.face = γ.face)
    (hc : β.corner = γ.corner) (h : classRank r α β = classRank r α γ) : β = γ := by
  have key : ∀ {β γ : CornerArc A}, r α β → β.face = γ.face → β.corner = γ.corner →
      β.index < γ.index → classRank r α β < classRank r α γ := by
    intro β γ hβ hf hc hlt
    refine Set.ncard_lt_ncard ⟨fun δ hδ => ⟨hf ▸ hc ▸ hδ.1, hδ.2.trans hlt⟩, fun hsub => ?_⟩
    exact lt_irrefl _ (hsub (show β ∈ _ from ⟨⟨hβ, hf, hc⟩, hlt⟩)).2
  rcases lt_trichotomy β.index γ.index with hlt | he | hlt
  · exact absurd h (key hβ hf hc hlt).ne
  · exact CornerArc.ext hf hc he
  · exact absurd h.symm (key hγ hf.symm hc.symm hlt).ne

/-- Every number below the number of arcs at a corner is the number of one of them. -/
theorem exists_classRank_eq {a b : Fin 4} {i : ℕ} (hi : i < (classArcs r α a b).ncard) :
    ∃ β ∈ classArcs r α a b, classRank r α β = i := by
  have hsub : classRank r α '' classArcs r α a b = Set.Iio (classArcs r α a b).ncard := by
    refine Set.eq_of_subset_of_ncard_le ?_ (le_of_eq ?_) (Set.finite_Iio _)
    · rintro _ ⟨β, ⟨hβ, rfl, rfl⟩, rfl⟩
      exact classRank_lt hβ
    · rw [Set.InjOn.ncard_image fun β hβ γ hγ h => eq_of_classRank hβ.1 hγ.1
        (hβ.2.1.trans hγ.2.1.symm) (hβ.2.2.trans hγ.2.2.symm) h, ← Finset.coe_Iio,
        Set.ncard_coe_finset, Nat.card_Iio]
  exact hsub.ge hi

/-- The position of an end among the ends of its class is given by the number of its arc. -/
theorem ncard_classBelow_indexFrom {β : CornerArc A} {p q : Fin 4} (hβ : r α β)
    (he : β.EndsOn p q) :
    (β.corner = p → (classBelow r α β.face p q (β.indexFrom p q)).ncard = classRank r α β) ∧
      (β.corner = q → (classBelow r α β.face p q (β.indexFrom p q)).ncard + classRank r α β + 1 =
        (classArcs r α β.face p).ncard + (classArcs r α β.face q).ncard) := by
  obtain ⟨hpq, hap, haq, -⟩ := he
  constructor
  · intro hc
    refine congrArg Set.ncard (Set.ext fun γ => ⟨?_, ?_⟩)
    · rintro ⟨hγ, hf, hγe, hlt⟩
      have hlt' : β.indexFrom p q < A γ.face p := by
        rw [hf, indexFrom, if_pos hc]
        simpa [hc] using β.index_lt
      have hγc := (indexFrom_lt_iff hγe).1 (hlt.trans hlt')
      refine ⟨⟨hγ, hf, hγc.trans hc.symm⟩, ?_⟩
      simpa [indexFrom, hc, hγc] using hlt
    · rintro ⟨⟨hγ, hf, hγc⟩, hlt⟩
      rw [hc] at hγc
      refine ⟨hγ, hf, ⟨hpq, hf ▸ hap, hf ▸ haq, .inl hγc⟩, ?_⟩
      simpa [indexFrom, hc, hγc] using hlt
  · intro hc
    set R := {γ ∈ classArcs r α β.face q | γ.index < β.index} with hR
    have hrank : classRank r α β = R.ncard := by rw [classRank, hR, hc]
    have hβR : β ∉ classBelow r α β.face p q (β.indexFrom p q) ∪ R := by
      rintro (h | h)
      · exact lt_irrefl _ h.2.2.2
      · exact lt_irrefl _ h.2
    have hdisj : Disjoint (classBelow r α β.face p q (β.indexFrom p q)) R := by
      refine Set.disjoint_left.2 fun γ h h' => ?_
      have hγc := h'.1.2.2
      have := h.2.2.2
      have h1 := h'.2
      have h2 := β.index_lt
      simp only [indexFrom, hc, hγc, hpq.symm, if_false, h.2.1] at this h2
      omega
    rw [hrank, ← Set.ncard_union_eq hdisj, ← Set.ncard_insert_of_notMem hβR,
      ← ncard_classBelow_top (r := r) (α := α) hpq hap haq le_rfl]
    congr 1
    ext γ
    constructor
    · rintro (rfl | ⟨hγ, hf, hγe, hlt⟩ | ⟨⟨hγ, hf, hγc⟩, -⟩)
      · exact ⟨hβ, rfl, ⟨hpq, hap, haq, .inr hc⟩, indexFrom_lt ⟨hpq, hap, haq, .inr hc⟩⟩
      · exact ⟨hγ, hf, hγe, hlt.trans (indexFrom_lt ⟨hpq, hap, haq, .inr hc⟩)⟩
      · have hγe : γ.EndsOn p q := ⟨hpq, hf ▸ hap, hf ▸ haq, .inr hγc⟩
        exact ⟨hγ, hf, hγe, hf ▸ indexFrom_lt hγe⟩
    · rintro ⟨hγ, hf, hγe, -⟩
      rcases lt_trichotomy (γ.indexFrom p q) (β.indexFrom p q) with h | h | h
      · exact Or.inr (Or.inl ⟨hγ, hf, hγe, h⟩)
      · exact Or.inl (eq_of_indexFrom hγe ⟨hpq, hap, haq, .inr hc⟩ hf h)
      · rcases hγe.2.2.2 with hγc | hγc
        · exfalso
          have h1 := γ.index_lt
          have h2 := β.index_lt
          simp only [indexFrom, hc, hγc, hpq.symm, if_true, if_false, hf] at h h1 h2
          omega
        · refine Or.inr (Or.inr ⟨⟨hγ, hf, hγc⟩, ?_⟩)
          have h1 := γ.index_lt
          simp only [indexFrom, hc, hγc, hpq.symm, if_false, hf] at h h1
          omega

/-- A colouring that agrees at common ends is constant on a class no larger than a curve. -/
theorem colour_eq_of_agrees (hA : IsArcBalanced A) (hr : JoinsEnds r)
    (hmin : ∀ s, JoinsEnds s → r ≤ s) {C : Fin 4 → Fin 4 → ℕ → Bool}
    (hC : ∀ p q a d : Fin 4, p ≠ q → a ≠ p → a ≠ q → d ≠ p → d ≠ q → ∀ j,
      j < (classArcs r α a p).ncard + (classArcs r α a q).ncard →
        colourAt (fun a b => (classArcs r α a b).ncard) C a p q j =
          colourAt (fun a b => (classArcs r α a b).ncard) C d p q j)
    {β γ : CornerArc A} (hβ : r α β) (hγ : r α γ) :
    C β.face β.corner (classRank r α β) = C γ.face γ.corner (classRank r α γ) := by
  classical
  set n : Fin 4 → Fin 4 → ℕ := fun a b => (classArcs r α a b).ncard with hn
  have key : ∀ {β : CornerArc A} {p q : Fin 4}, r α β → β.EndsOn p q →
      (classBelow r α β.face p q (β.indexFrom p q)).ncard < n β.face p + n β.face q ∧
      colourAt n C β.face p q (classBelow r α β.face p q (β.indexFrom p q)).ncard =
        C β.face β.corner (classRank r α β) := by
    intro β p q hβ he
    obtain ⟨h1, h2⟩ := ncard_classBelow_indexFrom hβ he
    have hlt : classRank r α β < n β.face β.corner := classRank_lt hβ
    rcases he.2.2.2 with hc | hc
    · rw [hc] at hlt
      rw [h1 hc, hc]
      exact ⟨by omega, if_pos hlt⟩
    · rw [hc] at hlt ⊢
      have h2' := h2 hc
      simp only [hn] at hlt ⊢
      refine ⟨by omega, ?_⟩
      rw [colourAt, if_neg (by omega)]
      congr 1
      omega
  let f : CornerArc A → Option Bool := fun δ =>
    if r α δ then some (C δ.face δ.corner (classRank r α δ)) else none
  have hs : JoinsEnds (Setoid.ker f) := by
    intro δ ε p q hδ hε hi
    change f δ = f ε
    have hδε : r δ ε := hr δ ε p q hδ hε hi
    by_cases h : r α δ
    · have h' : r α ε := Setoid.trans' r h hδε
      obtain ⟨k1, k2⟩ := key h hδ
      obtain ⟨-, k3⟩ := key h' hε
      simp only [f, if_pos h, if_pos h', ← k2, ← k3, Option.some.injEq]
      rw [ncard_classBelow_eq hA hr hδ.1 hδ.2.1 hδ.2.2.1 hε.2.1 hε.2.2.1, hi] at k1 ⊢
      exact hC p q δ.face ε.face hδ.1 hδ.2.1 hδ.2.2.1 hε.2.1 hε.2.2.1 _ k1
    · have h' : ¬ r α ε := fun e => h (Setoid.trans' r e (Setoid.symm' r hδε))
      simp only [f, if_neg h, if_neg h']
  have h1 : f α = f β := hmin _ hs hβ
  have h2 : f α = f γ := hmin _ hs hγ
  have := h1.symm.trans h2
  simpa only [f, if_pos hβ, if_pos hγ, Option.some.injEq] using this

/-- **A curve that meets each edge at most twice has the arcs of one of the ten kinds.** -/
theorem exists_kind_of_crossesAtMostTwice (hA : IsArcBalanced A) (hr : JoinsEnds r)
    (hmin : ∀ s, JoinsEnds s → r ≤ s) (h2 : CrossesAtMostTwice r α) :
    ∃ k : Fin 10, ∀ a b, (classArcs r α a b).ncard = arcNumber k a b := by
  classical
  set n : Fin 4 → Fin 4 → ℕ := fun a b => (classArcs r α a b).ncard with hn
  let W : Fin 4 → Fin 4 → ℕ := fun b c =>
    if b = c then 0 else n (otherCorners b c).1 b + n (otherCorners b c).1 c
  have hbal : IsWeightTable n W := by
    intro a b c hab hac hbc
    obtain ⟨ho1, -, ho3, -, -⟩ := otherCorners_spec b c hbc
    simp only [W, if_neg hbc, hn]
    rw [← ncard_classBelow_top hbc hab hac
        (le_max_left _ (A (otherCorners b c).1 b + A (otherCorners b c).1 c)),
      ← ncard_classBelow_top hbc ho1.symm ho3.symm (le_max_right (A a b + A a c) _)]
    exact ncard_classBelow_eq hA hr hbc hab hac ho1.symm ho3.symm _
  have hle : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → n a b + n a c ≤ 2 := by
    intro a b c hab hac hbc
    simp only [hn]
    rw [← ncard_classBelow_top hbc hab hac le_rfl]
    by_contra h
    obtain ⟨β, hβ, γ, hγ, δ, hδ, h₁, h₂, h₃⟩ := (Set.two_lt_ncard).1 (not_le.1 h)
    rcases h2 b c β γ δ hβ.1 hγ.1 hδ.1 hβ.2.2.1 hγ.2.2.1 hδ.2.2.1 with e | e | e
    · exact h₁ (eq_of_indexFrom hβ.2.2.1 hγ.2.2.1 (hβ.2.1.trans hγ.2.1.symm) e)
    · exact h₂ (eq_of_indexFrom hβ.2.2.1 hδ.2.2.1 (hβ.2.1.trans hδ.2.1.symm) e)
    · exact h₃ (eq_of_indexFrom hγ.2.2.1 hδ.2.2.1 (hγ.2.1.trans hδ.2.1.symm) e)
  have hsymm : ∀ b c, W b c = W c b := by
    intro b c
    by_cases hbc : b = c
    · rw [hbc]
    · obtain ⟨a, d, hba, -, hca, -, -⟩ := exists_otherCorners b c hbc
      rw [← hbal a b c hba.symm hca.symm hbc, ← hbal a c b hca.symm hba.symm (Ne.symm hbc),
        add_comm]
  have hW3 : ∀ b c, W b c < 3 := by
    intro b c
    by_cases hbc : b = c
    · simp [W, hbc]
    · obtain ⟨a, d, hba, -, hca, -, -⟩ := exists_otherCorners b c hbc
      rw [← hbal a b c hba.symm hca.symm hbc]
      exact Nat.lt_succ_of_le (hle a b c hba.symm hca.symm hbc)
  have hWform : weightTable (W 0 1) (W 0 2) (W 0 3) (W 1 2) (W 1 3) (W 2 3) = W := by
    funext b c
    fin_cases b <;> fin_cases c <;>
      first
        | exact (show W _ _ = 0 from if_pos rfl).symm
        | rfl
        | exact hsymm 0 1
        | exact hsymm 0 2
        | exact hsymm 0 3
        | exact hsymm 1 2
        | exact hsymm 1 3
        | exact hsymm 2 3
  have hnW : cornerNumber W = n := by
    funext a b
    by_cases hab : a = b
    · subst hab
      have : classArcs r α a a = ∅ := Set.eq_empty_iff_forall_notMem.2 fun β hβ =>
        β.face_ne_corner hA (hβ.2.1.trans hβ.2.2.symm)
      simp [cornerNumber, hn, this]
    · obtain ⟨hac, had, hbc, hbd, hcd⟩ := otherCorners_spec a b hab
      have h1 := hbal a b _ hab hac hbc
      have h2 := hbal a b _ hab had hbd
      have h3 := hbal a _ _ hac had hcd
      rw [cornerNumber, if_neg hab]
      omega
  have key := exists_kind_or_colour ⟨W 0 1, hW3 0 1⟩ ⟨W 0 2, hW3 0 2⟩ ⟨W 0 3, hW3 0 3⟩
    ⟨W 1 2, hW3 1 2⟩ ⟨W 1 3, hW3 1 3⟩ ⟨W 2 3, hW3 2 3⟩
  simp only [hWform, hnW] at key
  have hpos : 0 < n α.face α.corner := (Set.ncard_pos (Set.toFinite _)).2
    ⟨α, (⟨Setoid.refl' r α, rfl, rfl⟩ : α ∈ classArcs r α α.face α.corner)⟩
  rcases key hbal ⟨α.face, α.corner, hpos.ne'⟩ with hk | ⟨i, hi, hboth⟩
  · exact hk
  exfalso
  obtain ⟨a, b, j, hj, hja⟩ := hboth true
  obtain ⟨a', b', j', hj', hja'⟩ := hboth false
  obtain ⟨β, ⟨hβ, rfl, rfl⟩, hjβ⟩ := exists_classRank_eq (r := r) (α := α) hj
  obtain ⟨γ, ⟨hγ, rfl, rfl⟩, hjγ⟩ := exists_classRank_eq (r := r) (α := α) hj'
  have := colour_eq_of_agrees hA hr hmin (C := arcColour i) (fun p q a d hpq hap haq hdp hdq k hk =>
    by
      have hk2 : k < 2 := hk.trans_le (hle a p q hap haq hpq)
      rcases lt_trichotomy a d with had | rfl | had
      · exact hi p q a d hpq hap haq hdp hdq had ⟨k, hk2⟩ hk
      · rfl
      · refine (hi p q d a hpq hdp hdq hap haq had ⟨k, hk2⟩ ?_).symm
        have e1 := hbal a p q hap haq hpq
        have e2 := hbal d p q hdp hdq hpq
        simp only [hn] at e1 e2 hk ⊢
        omega) hβ hγ
  rw [hjβ, hjγ, hja, hja'] at this
  exact Bool.noConfusion this

end Class

/-- **When one curve at most meets an edge twice, and none more often, the numbers of the kinds
are coordinates with at most one octagon**; there is one exactly when some curve meets an edge
twice. -/
theorem exists_coordinates_of_crossing_le_two (hA : IsArcBalanced A)
    {r : Setoid (CornerArc A)} (hr : JoinsEnds r) (hmin : ∀ s, JoinsEnds s → r ≤ s)
    (h2 : ∀ α, CrossesAtMostTwice r α)
    (ho : ∀ (α β γ δ : CornerArc A) (p q p' q' : Fin 4), r α β → α.EndsOn p q → β.EndsOn p q →
      α.indexFrom p q ≠ β.indexFrom p q → r γ δ → γ.EndsOn p' q' → δ.EndsOn p' q' →
        γ.indexFrom p' q' ≠ δ.indexFrom p' q' → r α γ) :
    ∃ x : Fin 10 → ℕ, (∀ a b, ∑ k, arcNumber k a b * x k = A a b) ∧
      (∀ k, 7 ≤ k.val → x k ≤ 1) ∧
      (∀ k l, IsMiddleType k → IsMiddleType l → k ≠ l → x k = 0 ∨ x l = 0) ∧
      Nat.card (Quotient r) = ∑ k, x k ∧
      ((∀ k, 7 ≤ k.val → x k = 0) ↔ CrossesAtMostOnce r) := by
  classical
  choose K hK using fun α => exists_kind_of_crossesAtMostTwice hA hr hmin (h2 α)
  have hone : ∀ α a b, arcNumber (K α) a b = 1 ↔ ∃ β, r α β ∧ β.face = a ∧ β.corner = b := by
    intro α a b
    rw [← hK]
    constructor
    · intro h
      obtain ⟨β, hβ⟩ := Set.nonempty_of_ncard_ne_zero (h.symm ▸ one_ne_zero)
      exact ⟨β, hβ⟩
    · rintro ⟨β, hβ⟩
      have h1 : 0 < (classArcs r α a b).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨β, hβ⟩
      have h3 := arcNumber_le_one (K α) a b
      rw [← hK] at h3
      omega
  have huniq : ∀ α β, r α β → α.face = β.face → α.corner = β.corner → α = β := by
    intro α β h hf hc
    have h3 : (classArcs r α α.face α.corner).ncard ≤ 1 :=
      hK α α.face α.corner ▸ arcNumber_le_one _ _ _
    exact (Set.ncard_le_one_iff (Set.toFinite _)).1 h3 ⟨Setoid.refl' r α, rfl, rfl⟩
      ⟨h, hf.symm, hc.symm⟩
  have hkinds : HaveKinds r K := by
    refine ⟨fun α β h => kind_ext _ _ fun a b => ?_, hone, huniq⟩
    rw [← hK, ← hK]
    congr 1
    ext γ
    exact and_congr_left fun _ => ⟨fun h' => Setoid.trans' r (Setoid.symm' r h) h',
      fun h' => Setoid.trans' r h h'⟩
  -- an octagon has two ends on an edge
  have htwice : ∀ α, 7 ≤ (K α).val → ∃ β γ p q, r α β ∧ r α γ ∧ β.EndsOn p q ∧ γ.EndsOn p q ∧
      β.indexFrom p q ≠ γ.indexFrom p q := by
    intro α h
    obtain ⟨a, b, c, hab, hac, hbc, hb, hc⟩ := exists_arcNumber_add_eq_two _ h
    obtain ⟨β, hβ, hβf, hβc⟩ := (hone α a b).1 hb
    obtain ⟨γ, hγ, hγf, hγc⟩ := (hone α a c).1 hc
    have hβe : β.EndsOn b c := ⟨hbc, hβf ▸ hab, hβf ▸ hac, .inl hβc⟩
    have hγe : γ.EndsOn b c := ⟨hbc, hγf ▸ hab, hγf ▸ hac, .inr hγc⟩
    refine ⟨β, γ, b, c, hβ, hγ, hβe, hγe, fun e => ?_⟩
    exact hbc (hβc.symm.trans
      ((congrArg CornerArc.corner (eq_of_indexFrom hβe hγe (hβf.trans hγf.symm) e)).trans hγc))
  obtain ⟨x, hx, hx1, hxc, hxm, hcard⟩ := exists_coordinates_of_kinds hkinds hA hr fun α β hα hβ =>
      by
    obtain ⟨α₁, α₂, p, q, h₁, h₂, h₃, h₄, h₅⟩ := htwice α hα
    obtain ⟨β₁, β₂, p', q', h₁', h₂', h₃', h₄', h₅'⟩ := htwice β hβ
    have := ho α₁ α₂ β₁ β₂ p q p' q' (Setoid.trans' r (Setoid.symm' r h₁) h₂) h₃ h₄ h₅
      (Setoid.trans' r (Setoid.symm' r h₁') h₂') h₃' h₄' h₅'
    exact Setoid.trans' r h₁ (Setoid.trans' r this (Setoid.symm' r h₁'))
  refine ⟨x, hx, hx1, hxc, hcard, fun h0 => ?_, fun h1 k hk => ?_⟩
  · intro α β p q hαβ hα hβ
    by_contra hne
    obtain ⟨γ, hγf, hγe, hγi⟩ := exists_indexFrom_eq A hα.1 hα.2.1 hα.2.2.1
      (i := β.indexFrom p q)
      ((hA.2 p q β.face α.face hα.1 hβ.2.1 hβ.2.2.1 hα.2.1 hα.2.2.1) ▸ indexFrom_lt hβ)
    have hαγ : r α γ := Setoid.trans' r hαβ (hr β γ p q hβ hγe hγi.symm)
    have hne' : γ ≠ α := fun e => hne (e ▸ hγi)
    have hcor : γ.corner ≠ α.corner := fun e => hne' (huniq α γ hαγ hγf.symm e.symm).symm
    have hpq : arcNumber (K α) α.face p = 1 ∧ arcNumber (K α) α.face q = 1 := by
      rcases hα.2.2.2 with hc | hc <;> rcases hγe.2.2.2 with hc' | hc'
      · exact absurd (hc'.trans hc.symm) hcor
      · exact ⟨(hone α _ _).2 ⟨α, Setoid.refl' r α, rfl, hc⟩,
          (hone α _ _).2 ⟨γ, hαγ, hγf, hc'⟩⟩
      · exact ⟨(hone α _ _).2 ⟨γ, hαγ, hγf, hc'⟩,
          (hone α _ _).2 ⟨α, Setoid.refl' r α, rfl, hc⟩⟩
      · exact absurd (hc'.trans hc.symm) hcor
    have h7 : 7 ≤ (K α).val := by
      by_contra hlt
      have := arcNumber_add_le_one (K α) α.face p q (not_le.1 hlt) hα.2.1 hα.2.2.1 hα.1
      omega
    -- the octagon is among the coordinates
    have : x (K α) ≠ 0 := (hxm _).2 ⟨α, rfl⟩
    exact this (h0 _ h7)
  · by_contra h
    obtain ⟨α, rfl⟩ := (hxm k).1 h
    obtain ⟨β, γ, p, q, hβ, hγ, hβe, hγe, hne⟩ := htwice α hk
    exact hne (h1 β γ p q (Setoid.trans' r (Setoid.symm' r hβ) hγ) hβe hγe)

end NormalSurfaces
