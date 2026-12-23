/-
The sequence of the corners around a cusp of a tree of ideal triangles, and its period.
-/
import Canon.Lemmas.Surface.IdealRealization.FanChart
import Canon.Lemmas.Surface.IdealRealization.CuspConnected
import Canon.Lemmas.Surface.IdealRealization.TreeCover
import Mathlib.GroupTheory.Archimedean
import Mathlib.GroupTheory.Perm.Basic

/-!
# The sequence of corners around a cusp

Let `side : F → Fin 3 → E` label the sides of a family of ideal triangles.  The corner `q`
*follows* the corner `p` (`Surface.IdealRealization.CornerNext`) when the side of `p` that
leaves the common vertex is glued to the side of `q` that arrives at it.  When no label is used
three times, a corner is followed by at most one corner and follows at most one.

This file arranges the corners at a cusp in a sequence indexed by the integers, when every
corner at the cusp is followed by a corner and follows one, and shows that in a tree of
triangles such a sequence is a fan in the sense of `Surface.IdealRealization.IsFan`.  When the
triangles are the translates `(g, f)` of finitely many triangles `f` by the elements of a
group, and the translations respect the labels, the sequence is periodic up to translation:
there are a period `m > 0` and an element `γ` of the group with `s (n + m) = γ • s n`.

## Main definitions

* `Surface.IdealRealization.CornerNext side p q`: the corner `q` follows the corner `p`.
* `Surface.IdealRealization.translateCorner g p`: the corner `p` of a translate of a triangle,
  moved by the element `g` of the group.

## Main statements

* `Surface.IdealRealization.CornerNext.eq_right`, `CornerNext.eq_left`: the next corner and the
  previous corner are unique.
* `Surface.IsTreeLabelling.ne_of_cornerNext`: corners that follow each other in a tree belong to
  pairwise different triangles.
* `Surface.IsTreeLabelling.isFan`: a sequence of corners that follow each other in a tree is a
  fan.
* `Surface.IdealRealization.exists_cornerNext_sequence`: the corners at a cusp all of whose
  corners have a next and a previous corner form one sequence indexed by the integers.
* `Surface.IdealRealization.exists_period`: a sequence of corners of the translates of finitely
  many triangles is periodic up to translation, with a least period.

This file contains lemmas only; its definitions are auxiliary notions for them.
-/

open Set

namespace Surface

namespace IdealRealization

variable {F E C : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}

/-- The corner `q` of a family of ideal triangles *follows* the corner `p`: the side `p.2` of the
triangle `p.1`, which leaves the vertex `p.2`, and the side `q.2 + 2` of the triangle `q.1`,
which arrives at the vertex `q.2`, are different sides with the same label. -/
def CornerNext (side : F → Fin 3 → E) (p q : F × Fin 3) : Prop :=
  side p.1 p.2 = side q.1 (q.2 + 2) ∧ (p.1, p.2) ≠ (q.1, q.2 + 2)

namespace CornerNext

/-- A corner is followed by at most one corner, when no label is used three times. -/
theorem eq_right (hs : SideLeTwo side) {p q q' : F × Fin 3} (h : CornerNext side p q)
    (h' : CornerNext side p q') : q = q' := by
  rcases hs (q.1, q.2 + 2) (p.1, p.2) (q'.1, q'.2 + 2) h.1.symm h'.1 with e | e | e
  · exact absurd e.symm h.2
  · exact absurd e h'.2
  · simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (add_right_cancel e.2)

/-- A corner follows at most one corner, when no label is used three times. -/
theorem eq_left (hs : SideLeTwo side) {p p' q : F × Fin 3} (h : CornerNext side p q)
    (h' : CornerNext side p' q) : p = p' := by
  rcases hs (p.1, p.2) (q.1, q.2 + 2) (p'.1, p'.2) h.1 h'.1.symm with e | e | e
  · exact absurd e h.2
  · exact absurd e.symm h'.2
  · exact e

/-- A corner and the corner that follows it are at the same cusp. -/
theorem vert_eq (hV : IsVertexLabelling side vert) {p q : F × Fin 3}
    (h : CornerNext side p q) : vert p.1 p.2 = vert q.1 q.2 :=
  hV.vert_eq_of_fanAdj (Or.inr h)

end CornerNext

/-- Two corners are adjacent exactly when one of them follows the other. -/
theorem fanAdj_iff {p q : F × Fin 3} :
    FanAdj side p q ↔ CornerNext side q p ∨ CornerNext side p q := by
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h1.symm, fun e => h2 e.symm⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h1.symm, fun e => h2 e.symm⟩
    · exact Or.inr h

end IdealRealization

open IdealRealization

namespace IsTreeLabelling

variable {F E : Type*} {side : F → Fin 3 → E}

/-- **Corners that follow each other in a tree lie in different triangles.**  If the corners
`s n`, for `i ≤ n ≤ j`, follow each other, then the triangles of `s i` and `s j` are different
for `i < j`: going around a vertex never comes back to a triangle. -/
theorem ne_of_cornerNext (h : IsTreeLabelling side) {s : ℤ → F × Fin 3} {i j : ℤ} (hij : i < j)
    (hnext : ∀ n, i ≤ n → n < j → CornerNext side (s n) (s (n + 1))) : (s i).1 ≠ (s j).1 := by
  obtain ⟨d, hd0, hd, hu, -, -⟩ := h.exists_rank (s i).1
  -- the rank of the triangle of `s (i + n)` is `n`
  have key : ∀ n : ℕ, i + n ≤ j → d (s (i + n)).1 = n ∧
      (i + n + 1 ≤ j → d (s (i + n + 1)).1 = n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by simpa using hd0, fun h1 => ?_⟩
      have hn := hnext i le_rfl (by omega)
      have hi0 : i + ((0 : ℕ) : ℤ) = i := by simp
      rw [hi0]
      rcases hd _ _ _ _ hn.2 hn.1 with h' | h'
      · rw [hd0] at h'
        omega
      · rw [h', hd0]
    | succ n ih =>
      intro hle
      have hle' : i + (n : ℤ) ≤ j := by
        push_cast at hle
        omega
      obtain ⟨ih1, ih2⟩ := ih hle'
      have e1 : i + ((n + 1 : ℕ) : ℤ) = i + n + 1 := by
        push_cast
        ring
      rw [e1]
      have ih3 := ih2 (by rw [e1] at hle; exact hle)
      refine ⟨by rw [ih3], fun h1 => ?_⟩
      have hn := hnext (i + n + 1) (by omega) (by omega)
      have hp := hnext (i + n) (by omega) (by omega)
      rcases hd _ _ _ _ hn.2 hn.1 with h' | h'
      · -- two sides towards triangles of smaller rank
        have hk := hu (s (i + n + 1)).1 (s (i + n + 1 + 1)).1 (s (i + n)).1 (s (i + n + 1)).2
          ((s (i + n + 1)).2 + 2) ((s (i + n + 1 + 1)).2 + 2) (s (i + n)).2 hn.1 hp.1.symm h'
          (by rw [ih3, ih1])
        exact absurd hk (fin3_ne_add_two _)
      · rw [h', ih3]
  intro e
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
  have h1 := (key n (by omega)).1
  rw [← hn, ← e, hd0] at h1
  omega

/-- **A sequence of corners that follow each other in a tree is a fan**, over an interval `I` of
integers: it is enough that no other side has the label of the far side of the last corner, or
of the near side of the first corner. -/
theorem isFan (h : IsTreeLabelling side) {s : ℤ → F × Fin 3} {I : Set ℤ} (hI : I.OrdConnected)
    (hnext : ∀ i, i ∈ I → i + 1 ∈ I → CornerNext side (s i) (s (i + 1)))
    (hlast : ∀ i, i ∈ I → i + 1 ∉ I → ∀ g l, side g l = side (s i).1 (s i).2 → (g, l) = s i)
    (hfirst : ∀ i, i ∈ I → i - 1 ∉ I → ∀ g l, side g l = side (s i).1 ((s i).2 + 2) →
      (g, l) = ((s i).1, (s i).2 + 2)) :
    IsFan side (fun i => (s i).1) (fun i => (s i).2) I where
  side_eq i hi hi1 := (hnext i hi hi1).1
  injective := by
    have key : ∀ i j, i ∈ I → j ∈ I → i < j → (s i).1 ≠ (s j).1 := by
      intro i j hi hj hij
      refine h.ne_of_cornerNext hij fun n h1 h2 => hnext n ?_ ?_
      · exact hI.out hi hj ⟨h1, h2.le⟩
      · exact hI.out hi hj ⟨by omega, by omega⟩
    intro i j hi hj e
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd e (key i j hi hj hlt)
    · exact heq
    · exact absurd e.symm (key j i hj hi hgt)
  last := hlast
  first := hfirst

end IsTreeLabelling

namespace IdealRealization

variable {F E C : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}

/-- **The corners at a cusp form one sequence.**  Suppose that every corner at the cusp `v` is
followed by a corner and follows a corner, and that any two corners at `v` are joined by a
chain of adjacent corners.  Then the corners at `v` are the terms of a sequence indexed by the
integers in which every term is followed by the next one; the sequence can be started at any
corner `p₀` at `v`. -/
theorem exists_cornerNext_sequence (hs : SideLeTwo side) (hV : IsVertexLabelling side vert)
    {v : C} (hnext : ∀ p : F × Fin 3, vert p.1 p.2 = v → ∃ q, CornerNext side p q)
    (hprev : ∀ p : F × Fin 3, vert p.1 p.2 = v → ∃ q, CornerNext side q p)
    (hfan : ∀ p q : F × Fin 3, vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side) p q)
    {p₀ : F × Fin 3} (hp₀ : vert p₀.1 p₀.2 = v) :
    ∃ s : ℤ → F × Fin 3, s 0 = p₀ ∧ (∀ i, CornerNext side (s i) (s (i + 1))) ∧
      (∀ i, vert (s i).1 (s i).2 = v) ∧ ∀ q : F × Fin 3, vert q.1 q.2 = v → ∃ i, s i = q := by
  -- the next corner, as a permutation of the corners at `v`
  let Q := {p : F × Fin 3 // vert p.1 p.2 = v}
  let nx : Q → Q := fun p =>
    ⟨(hnext p.1 p.2).choose, ((hnext p.1 p.2).choose_spec.vert_eq hV).symm.trans p.2⟩
  have hnx : ∀ p : Q, CornerNext side p.1 (nx p).1 := fun p => (hnext p.1 p.2).choose_spec
  have hbij : Function.Bijective nx := by
    constructor
    · intro p p' e
      have h1 := hnx p
      have h2 := hnx p'
      rw [e] at h1
      exact Subtype.ext (h1.eq_left hs h2)
    · intro q
      obtain ⟨p, hp⟩ := hprev q.1 q.2
      refine ⟨⟨p, (hp.vert_eq hV).trans q.2⟩, Subtype.ext ?_⟩
      exact (hnx ⟨p, (hp.vert_eq hV).trans q.2⟩).eq_right hs hp
  let e : Equiv.Perm Q := Equiv.ofBijective nx hbij
  let s : ℤ → F × Fin 3 := fun i => ((e ^ i) ⟨p₀, hp₀⟩ : Q).1
  have hstep : ∀ i, CornerNext side (s i) (s (i + 1)) := by
    intro i
    have : (e ^ (i + 1)) ⟨p₀, hp₀⟩ = nx ((e ^ i) ⟨p₀, hp₀⟩) := by
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
      rfl
    change CornerNext side ((e ^ i) ⟨p₀, hp₀⟩ : Q).1 ((e ^ (i + 1)) ⟨p₀, hp₀⟩ : Q).1
    rw [this]
    exact hnx _
  refine ⟨s, ?_, hstep, fun i => ((e ^ i) ⟨p₀, hp₀⟩ : Q).2, fun q hq => ?_⟩
  · change ((e ^ (0 : ℤ)) ⟨p₀, hp₀⟩ : Q).1 = p₀
    rw [zpow_zero]
    rfl
  · have key : ∀ q, Relation.ReflTransGen (FanAdj side) p₀ q → ∃ i, s i = q := by
      intro q hq
      induction hq with
      | refl => exact ⟨0, by change ((e ^ (0 : ℤ)) ⟨p₀, hp₀⟩ : Q).1 = p₀; rw [zpow_zero]; rfl⟩
      | tail _ hbc ih =>
        obtain ⟨i, rfl⟩ := ih
        rcases fanAdj_iff.1 hbc with h' | h'
        · refine ⟨i - 1, ?_⟩
          have h2 := hstep (i - 1)
          rw [sub_add_cancel] at h2
          exact h2.eq_left hs h'
        · exact ⟨i + 1, (hstep i).eq_right hs h'⟩
    exact key q (hfan p₀ q hp₀ hq)

/-! ### Translates of finitely many triangles -/

variable {G F₀ : Type*} [Group G] {side' : G × F₀ → Fin 3 → E}

/-- The corner `p` of a translate of a triangle, moved by the element `g` of the group: the
corner of the translate `(h, f)` at a vertex goes to the corner of the translate `(g * h, f)`
at the same vertex. -/
def translateCorner (g : G) (p : (G × F₀) × Fin 3) : (G × F₀) × Fin 3 :=
  ((g * p.1.1, p.1.2), p.2)

/-- Moving a corner by the identity does not change it. -/
@[simp] theorem translateCorner_one (p : (G × F₀) × Fin 3) : translateCorner (1 : G) p = p := by
  simp [translateCorner]

/-- Moving a corner by a product is moving it twice. -/
theorem translateCorner_mul (g h : G) (p : (G × F₀) × Fin 3) :
    translateCorner (g * h) p = translateCorner g (translateCorner h p) := by
  simp [translateCorner, mul_assoc]

/-- Translations that respect the labels of the sides respect the succession of the corners. -/
theorem CornerNext.translate
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    (g : G) {p q : (G × F₀) × Fin 3} (h : CornerNext side' p q) :
    CornerNext side' (translateCorner g p) (translateCorner g q) := by
  refine ⟨hmul g p.1 q.1 p.2 (q.2 + 2) h.1, fun e => h.2 ?_⟩
  simp only [translateCorner, Prod.mk.injEq] at e ⊢
  exact ⟨Prod.ext (mul_left_cancel e.1.1) e.1.2, e.2⟩

/-- **The sequence of corners around a cusp is periodic up to translation.**  Let the triangles
be the translates `(g, f)` of finitely many triangles `f` by the elements of a group, the
translations respecting the labels of the sides, and let `s` be a sequence of corners indexed by
the integers in which every term is followed by the next one.  Then there are a period `m > 0`
and an element `γ` of the group such that `s (n + m)` is `s n` moved by `γ`, for all `n`; and
`m` divides `j - i` whenever the corners `s i` and `s j` are the same corner of translates of
the same triangle. -/
theorem exists_period [Finite F₀] (hs : SideLeTwo side')
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    {s : ℤ → (G × F₀) × Fin 3} (hnext : ∀ i, CornerNext side' (s i) (s (i + 1))) :
    ∃ (m : ℕ) (γ : G), 0 < m ∧ (∀ n, s (n + m) = translateCorner γ (s n)) ∧
      ∀ i j, (s i).1.2 = (s j).1.2 → (s i).2 = (s j).2 → (m : ℤ) ∣ j - i := by
  -- two corners over the same corner differ by a translation, and so do the sequences
  have key : ∀ i j, (s i).1.2 = (s j).1.2 → (s i).2 = (s j).2 →
      ∀ n, s (j + n) = translateCorner ((s j).1.1 * ((s i).1.1)⁻¹) (s (i + n)) := by
    intro i j e1 e2 n
    induction n using Int.induction_on with
    | zero =>
      rw [add_zero, add_zero]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp [translateCorner]
      · exact e1.symm
      · exact e2.symm
    | succ n ih =>
      have h1 := (hnext (i + n)).translate hmul ((s j).1.1 * ((s i).1.1)⁻¹)
      rw [← ih] at h1
      have h2 := hnext (j + n)
      rw [← add_assoc, ← add_assoc]
      exact h2.eq_right hs h1
    | pred n ih =>
      have h1 := (hnext (i + (-(n : ℤ) - 1))).translate hmul ((s j).1.1 * ((s i).1.1)⁻¹)
      have h2 := hnext (j + (-(n : ℤ) - 1))
      have e3 : i + (-(n : ℤ) - 1) + 1 = i + -(n : ℤ) := by ring
      have e4 : j + (-(n : ℤ) - 1) + 1 = j + -(n : ℤ) := by ring
      rw [e3, ← ih] at h1
      rw [e4] at h2
      exact h2.eq_left hs h1
  -- the periods form a subgroup of the integers
  let P : AddSubgroup ℤ :=
    { carrier := {d | ∃ γ : G, ∀ n, s (n + d) = translateCorner γ (s n)}
      zero_mem' := ⟨1, fun n => by simp⟩
      add_mem' := by
        rintro d d' ⟨γ, hγ⟩ ⟨γ', hγ'⟩
        refine ⟨γ' * γ, fun n => ?_⟩
        rw [← add_assoc, hγ', hγ, translateCorner_mul]
      neg_mem' := by
        rintro d ⟨γ, hγ⟩
        refine ⟨γ⁻¹, fun n => ?_⟩
        have h1 := hγ (n + -d)
        rw [neg_add_cancel_right] at h1
        rw [h1, ← translateCorner_mul, inv_mul_cancel, translateCorner_one] }
  have hP : ∀ i j, (s i).1.2 = (s j).1.2 → (s i).2 = (s j).2 → j - i ∈ P := by
    intro i j e1 e2
    refine ⟨(s j).1.1 * ((s i).1.1)⁻¹, fun n => ?_⟩
    have h1 := key i j e1 e2 (n - i)
    rw [add_sub_cancel] at h1
    rw [← h1]
    congr 1
    ring
  -- two different indices over the same corner
  obtain ⟨i, j, hij, e⟩ : ∃ i j : ℤ, i ≠ j ∧
      ((s i).1.2, (s i).2) = ((s j).1.2, (s j).2) := by
    have := not_injective_infinite_finite fun i : ℤ => ((s i).1.2, (s i).2)
    simp only [Function.Injective, not_forall] at this
    obtain ⟨i, j, e, hij⟩ := this
    exact ⟨i, j, hij, e⟩
  simp only [Prod.mk.injEq] at e
  have hd : j - i ∈ P := hP i j e.1 e.2
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic P
  rw [← AddSubgroup.zmultiples_eq_closure] at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [ha, Int.mem_zmultiples_iff] at hd
    have : j - i = 0 := zero_dvd_iff.1 hd
    omega
  have hm : (a.natAbs : ℤ) ∈ P := by
    rw [ha, Int.mem_zmultiples_iff]
    exact Int.dvd_natAbs_self
  obtain ⟨γ, hγ⟩ := hm
  refine ⟨a.natAbs, γ, Int.natAbs_pos.2 ha0, hγ, fun i j e1 e2 => ?_⟩
  have := hP i j e1 e2
  rw [ha, Int.mem_zmultiples_iff] at this
  exact Int.natAbs_dvd.2 this

end IdealRealization

end Surface
