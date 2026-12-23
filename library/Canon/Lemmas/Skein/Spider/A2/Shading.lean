/-
Shadings of the regions of layered A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.Bridge
import Canon.Lemmas.Skein.Spider.Drawing.Faces

/-!
# Shadings of the regions of a web

A list of layers cuts the plane into regions. A shading of the regions is given by the colours of
the gaps between neighbouring strands, at every level between two layers. Its size is the number of
shaded corners at vertices. Isotopies keep the shadings of a web with their sizes.

A web has a loop, a bigon or a square exactly when some regions that do not reach the ends have
fewer than six corners.

## Main definitions

* `Skein.A2Layers.Shading`: the shadings of a list of layers.
* `Skein.A2Layers.HasSixCorners`: regions that do not reach the ends have at least six corners.

## Main results

* `Skein.A2Layers.Iso.shading_iff`: isotopies keep shadings.
* `Skein.A2Layers.isNonElliptic_iff_hasSixCorners`: non-elliptic webs and their regions.
-/

namespace Skein.A2Layers

open WebDrawing

/-- The number of shaded corners at a piece with `i` strands on its left and the colours `g` of the
gaps above it. -/
def Kind.corners (i : ℕ) (g : ℕ → Bool) : Kind → ℕ
  | vert _ => (g i).toNat + (g (i + 1)).toNat + (g (i + 2)).toNat
  | _ => 0

/-- `Shading l g h n p`: the regions of the layers `l` have a shading with the colours `g` of the
gaps below and `h` of those above, with `n` shaded corners, and `p` says that a region is shaded. -/
inductive Shading : List Layer → (ℕ → Bool) → (ℕ → Bool) → ℕ → Prop → Prop
  | nil (g : ℕ → Bool) : Shading [] g g 0 (∃ j, g j = true)
  | cons {i : ℕ} {k : Kind} {l : List Layer} {g g' h : ℕ → Bool} {n : ℕ} {p : Prop} :
      Continues i k.dom.length k.cod.length g g' → Shading l g' h n p →
        Shading ((i, k) :: l) g h (k.corners i g' + n) ((∃ j, g j = true) ∨ p)

/-- The shadings without layers. -/
theorem shading_nil_iff {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading [] g h n p ↔ h = g ∧ n = 0 ∧ (p ↔ ∃ j, g j = true) := by
  constructor
  · rintro ⟨⟩
    exact ⟨rfl, rfl, Iff.rfl⟩
  · rintro ⟨rfl, rfl, h⟩
    rw [propext h]
    exact .nil _

/-- The shadings of a layer with others on top. -/
theorem shading_cons_iff {i : ℕ} {k : Kind} {l : List Layer} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading ((i, k) :: l) g h n p ↔ ∃ g' n' p', Continues i k.dom.length k.cod.length g g' ∧
      Shading l g' h n' p' ∧ n = k.corners i g' + n' ∧ (p ↔ (∃ j, g j = true) ∨ p') := by
  constructor
  · rintro ⟨⟩
    exact ⟨_, _, _, ‹_›, ‹_›, rfl, Iff.rfl⟩
  · rintro ⟨g', n', p', h₁, h₂, rfl, h₃⟩
    rw [propext h₃]
    exact .cons h₁ h₂

/-- A shaded region is seen at the top or before. -/
theorem Shading.of_exists {l : List Layer} {g h : ℕ → Bool} {n : ℕ} {p : Prop}
    (hs : Shading l g h n p) : (∃ j, g j = true) → p := by
  cases hs with
  | nil => exact id
  | cons => exact .inl

/-- The shadings of layers on top of others. -/
theorem shading_append_iff {a b : List Layer} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading (a ++ b) g h n p ↔ ∃ m n₁ n₂ p₁ p₂, Shading a g m n₁ p₁ ∧ Shading b m h n₂ p₂ ∧
      n = n₁ + n₂ ∧ (p ↔ p₁ ∨ p₂) := by
  induction a generalizing g n p with
  | nil =>
    simp only [List.nil_append, shading_nil_iff]
    constructor
    · exact fun hs => ⟨g, 0, n, _, p, ⟨rfl, rfl, Iff.rfl⟩, hs, by simp,
        ⟨.inr, fun h => h.elim hs.of_exists id⟩⟩
    · rintro ⟨_, _, _, p₁, p₂, ⟨rfl, rfl, h₁⟩, hs, rfl, h₂⟩
      rw [Nat.zero_add, propext (h₂.trans ⟨fun h => h.elim (hs.of_exists ∘ h₁.1) id, .inr⟩)]
      exact hs
  | cons s a ih =>
    obtain ⟨i, k⟩ := s
    simp only [List.cons_append, shading_cons_iff, ih]
    constructor
    · rintro ⟨g', _, _, hc, ⟨m, n₁, n₂, p₁, p₂, h₁, h₂, rfl, h₃⟩, rfl, h₄⟩
      exact ⟨m, _, n₂, _, p₂, ⟨g', n₁, p₁, hc, h₁, rfl, Iff.rfl⟩, h₂, (Nat.add_assoc ..).symm,
        by rw [h₄, h₃, or_assoc]⟩
    · rintro ⟨m, _, n₂, _, p₂, ⟨g', n₁, p₁, hc, h₁, rfl, h₃⟩, h₂, rfl, h₄⟩
      exact ⟨g', _, _, hc, ⟨m, n₁, n₂, p₁, p₂, h₁, h₂, rfl, Iff.rfl⟩, Nat.add_assoc ..,
        by rw [h₄, h₃, or_assoc]⟩

/-! ### Isotopies -/

/-- The corners of a piece are seen in the gaps next to it. -/
theorem Kind.corners_congr {k : Kind} {i i' : ℕ} {g g' : ℕ → Bool}
    (h : ∀ s < k.cod.length, g (i + s) = g' (i' + s)) : k.corners i g = k.corners i' g' := by
  cases k with
  | vert x =>
    have h₀ := h 0 (by simp [Kind.cod])
    have h₁ := h 1 (by simp [Kind.cod])
    have h₂ := h 2 (by simp [Kind.cod])
    simp only [Nat.add_zero] at h₀
    simp only [Kind.corners, h₀, h₁, h₂]
  | cup => rfl
  | cap => rfl

/-- The shadings of two pieces side by side. -/
theorem Shading.exchange {u m : ℕ} {j k : Kind} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading [(u, j), (u + j.cod.length + m, k)] g h n p ↔
      Shading [(u + j.dom.length + m, k), (u, j)] g h n p := by
  have key : ∀ {g₁ g₂}, Continues u j.dom.length j.cod.length g g₁ →
      Continues (u + j.cod.length + m) k.dom.length k.cod.length g₁ h →
      Continues (u + j.dom.length + m) k.dom.length k.cod.length g g₂ →
      Continues u j.dom.length j.cod.length g₂ h →
      j.corners u g₁ + k.corners (u + j.cod.length + m) h =
        k.corners (u + j.dom.length + m) g₂ + j.corners u h ∧
      (((∃ j, g j = true) ∨ (∃ j, g₁ j = true) ∨ ∃ j, h j = true) ↔
        (∃ j, g j = true) ∨ (∃ j, g₂ j = true) ∨ ∃ j, h j = true) := by
    intro g₁ g₂ h₁ h₂ h₃ h₄
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm (k.corners _ _)]
      congr 1
      · exact Kind.corners_congr fun s hs => (h₂.1 _ (by omega)).symm
      · refine Kind.corners_congr fun s _ => ?_
        rw [show u + j.cod.length + m + s = u + m + s + j.cod.length by omega,
          h₄.2 _ (by omega)]
        congr 1
        omega
    · have e₁ : (∃ j, g₁ j = true) → (∃ j, g j = true) ∨ ∃ j, h j = true := fun ⟨r, hr⟩ => by
        rcases le_total r (u + j.cod.length + m) with hle | hle
        · exact .inr ⟨r, (h₂.1 r hle).trans hr⟩
        · have e := h₁.2 (r - j.cod.length) (by omega)
          rw [Nat.sub_add_cancel (by omega), hr] at e
          exact .inl ⟨_, e.symm⟩
      have e₂ : (∃ j, g₂ j = true) → (∃ j, g j = true) ∨ ∃ j, h j = true := fun ⟨r, hr⟩ => by
        rcases le_total r (u + j.dom.length + m) with hle | hle
        · exact .inl ⟨r, (h₃.1 r hle).symm.trans hr⟩
        · have e := h₄.2 (r - j.dom.length) (by omega)
          rw [Nat.sub_add_cancel (by omega : j.dom.length ≤ r), hr] at e
          exact .inr ⟨_, e⟩
      tauto
  simp only [shading_cons_iff, shading_nil_iff]
  constructor
  · rintro ⟨g₁, _, _, h₁, ⟨_, _, _, h₂, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩, rfl, e₃⟩
    obtain ⟨g₂, h₃, h₄⟩ := h₁.exchange h₂
    obtain ⟨hn, hp⟩ := key h₁ h₂ h₃ h₄
    exact ⟨g₂, _, _, h₃, ⟨h, _, _, h₄, ⟨rfl, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, hn,
      by rw [e₃, e₂, e₁, hp]⟩
  · rintro ⟨g₂, _, _, h₃, ⟨_, _, _, h₄, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩, rfl, e₃⟩
    obtain ⟨g₁, h₂, h₁⟩ := h₄.symm.exchange h₃.symm
    obtain ⟨hn, hp⟩ := key h₁.symm h₂.symm h₃ h₄
    exact ⟨g₁, _, _, h₁.symm, ⟨h, _, _, h₂.symm, ⟨rfl, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, hn.symm,
      by rw [e₃, e₂, e₁, hp]⟩

/-- A straightened strand, the first arc on its right. -/
theorem Shading.zigLeft {i : ℕ} {x y : Bool} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading [(i + 1, .cup x), (i, .cap y)] g h n p ↔ Shading [] g h n p := by
  simp only [shading_cons_iff, shading_nil_iff, Kind.corners, Kind.dom, Kind.cod, List.length_nil,
    List.length_cons]
  constructor
  · rintro ⟨g₁, _, _, h₁, ⟨_, _, _, h₂, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩, rfl, e₃⟩
    have e : h = g := funext fun j => by
      rcases le_or_gt j i with hj | hj
      · exact (h₂.1 j hj).trans (h₁.1 j (by omega))
      · exact (h₂.2 j hj.le).trans (h₁.2 j hj)
    subst e
    refine ⟨rfl, rfl, ?_⟩
    rw [e₃, e₂, e₁]
    refine ⟨?_, .inl⟩
    rintro (h | ⟨r, hr⟩ | h)
    · exact h
    · rcases le_or_gt r (i + 1) with hj | hj
      · exact ⟨r, (h₁.1 r hj).symm.trans hr⟩
      · exact ⟨r - 2, (h₂.2 (r - 2) (by omega)).trans (by rwa [Nat.sub_add_cancel (by omega)])⟩
    · exact h
  · rintro ⟨rfl, rfl, e⟩
    refine ⟨fun j => if j ≤ i + 1 then h j else h (j - 2), _, _, ⟨fun j hj => if_pos hj,
      fun j hj => by simp [show ¬j + 2 ≤ i + 1 by omega]⟩, ⟨h, _, _,
      ⟨fun j hj => (if_pos (by omega)).symm, fun j hj => by simp [show ¬j + 2 ≤ i + 1 by omega]⟩,
      ⟨rfl, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, rfl, ?_⟩
    rw [e]
    refine ⟨.inl, ?_⟩
    rintro (h | ⟨r, hr⟩ | h)
    · exact h
    · beta_reduce at hr
      split_ifs at hr <;> exact ⟨_, hr⟩
    · exact h

/-- A straightened strand, the first arc on its left. -/
theorem Shading.zigRight {i : ℕ} {x y : Bool} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading [(i, .cup x), (i + 1, .cap y)] g h n p ↔ Shading [] g h n p := by
  simp only [shading_cons_iff, shading_nil_iff, Kind.corners, Kind.dom, Kind.cod, List.length_nil,
    List.length_cons]
  constructor
  · rintro ⟨g₁, _, _, h₁, ⟨_, _, _, h₂, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩, rfl, e₃⟩
    have e : h = g := funext fun j => by
      rcases le_or_gt j i with hj | hj
      · exact (h₂.1 j (by omega)).trans (h₁.1 j hj)
      · exact (h₂.2 j hj).trans (h₁.2 j hj.le)
    subst e
    refine ⟨rfl, rfl, ?_⟩
    rw [e₃, e₂, e₁]
    refine ⟨?_, .inl⟩
    rintro (h | ⟨r, hr⟩ | h)
    · exact h
    · rcases le_or_gt r (i + 1) with hj | hj
      · exact ⟨r, (h₂.1 r hj).trans hr⟩
      · exact ⟨r - 2, (h₁.2 (r - 2) (by omega)).symm.trans
          (by rwa [Nat.sub_add_cancel (by omega)])⟩
    · exact h
  · rintro ⟨rfl, rfl, e⟩
    refine ⟨fun j => if j ≤ i + 1 then h j else h (j - 2), _, _, ⟨fun j hj => if_pos (by omega),
      fun j hj => by simp [show ¬j + 2 ≤ i + 1 by omega]⟩, ⟨h, _, _,
      ⟨fun j hj => (if_pos (by omega)).symm, fun j hj => by simp [show ¬j + 2 ≤ i + 1 by omega]⟩,
      ⟨rfl, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, rfl, ?_⟩
    rw [e]
    refine ⟨.inl, ?_⟩
    rintro (h | ⟨r, hr⟩ | h)
    · exact h
    · beta_reduce at hr
      split_ifs at hr <;> exact ⟨_, hr⟩
    · exact h

/-- A vertex whose first leg is bent over to the last place. -/
theorem Shading.turn {i : ℕ} {x y z w : Bool} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading [(i, .cup x), (i + 1, .vert y), (i, .cap z)] g h n p ↔
      Shading [(i, .vert w)] g h n p := by
  simp only [shading_cons_iff, shading_nil_iff, Kind.corners, Kind.dom, Kind.cod, List.length_nil,
    List.length_cons]
  constructor
  · rintro ⟨g₁, _, _, h₁, ⟨g₂, _, _, h₂, ⟨_, _, _, h₃, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩, rfl, e₃⟩, rfl, e₄⟩
    have e₀ : ∀ j, i ≤ j → h j = g₂ (j + 2) := h₃.2
    have e₅ : g₂ (i + 1) = h (i + 2) := by
      rw [e₀ _ (by omega)]
      exact (h₂.1 _ le_rfl).trans (h₂.2 (i + 1) le_rfl).symm
    refine ⟨h, _, _, ⟨fun j hj => ?_, fun j hj => ?_⟩, ⟨rfl, rfl, Iff.rfl⟩, ?_, ?_⟩
    · rw [h₃.1 j hj, h₂.1 j (by omega), h₁.1 j hj]
    · rw [e₀ _ (by omega)]
      exact (h₂.2 (j + 2) (by omega)).trans (h₁.2 j hj)
    · rw [e₅, e₀ i le_rfl, e₀ (i + 1) (by omega), show i + 1 + 1 = i + 2 by omega]
      omega
    · have e₆ : (∃ j, g₂ j = true) → ∃ j, h j = true := fun ⟨r, hr⟩ => by
        rcases lt_trichotomy r (i + 1) with hj | rfl | hj
        · exact ⟨r, (h₃.1 r (by omega)).trans hr⟩
        · exact ⟨_, e₅.symm.trans hr⟩
        · exact ⟨r - 2, (e₀ _ (by omega)).trans (by rwa [Nat.sub_add_cancel (by omega)])⟩
      have e₇ : (∃ j, g₁ j = true) → (∃ j, g j = true) ∨ ∃ j, h j = true := fun ⟨r, hr⟩ => by
        rcases le_or_gt r (i + 1) with hj | hj
        · exact .inr (e₆ ⟨r, (h₂.1 r hj).trans hr⟩)
        · exact .inl ⟨r - 2, (h₁.2 (r - 2) (by omega)).symm.trans
            (by rwa [Nat.sub_add_cancel (by omega)])⟩
      rw [e₄, e₃, e₂, e₁]
      refine ⟨?_, Or.imp_right fun a => .inr (.inr a)⟩
      rintro (a | a | a | a)
      exacts [.inl a, e₇ a, .inr (e₆ a), .inr a]
  · rintro ⟨_, _, _, h₁, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩
    refine ⟨fun j => if j ≤ i then g j else if j = i + 1 then h (i + 2) else g (j - 2), _, _,
      ⟨fun j hj => if_pos hj, fun j hj => ?_⟩,
      ⟨fun j => if j ≤ i then g j else if j = i + 1 then h (i + 2) else h (j - 2), _, _,
        ⟨fun j hj => ?_, fun j hj => ?_⟩, ⟨h, _, _, ⟨fun j hj => ?_, fun j hj => ?_⟩,
          ⟨rfl, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, ?_, ?_⟩
    · simp [show ¬j + 2 ≤ i by omega, show ¬j + 2 = i + 1 by omega]
    · by_cases hi : j ≤ i
      · simp [hi]
      · simp [show j = i + 1 by omega]
    · by_cases hi : j = i + 1
      · subst hi
        simp [show ¬i + 1 + (0 + 1 + 1 + 1) ≤ i by omega]
      · have e := h₁.2 (j - 2) (by omega)
        rw [show j - 2 + (0 + 1 + 1 + 1) = j + 1 by omega] at e
        simp [show ¬j + 3 ≤ i by omega, show ¬j + 3 = i + 1 by omega, show ¬j ≤ i by omega, hi, e]
    · simp [hj, h₁.1 j hj]
    · simp [show ¬j + 2 ≤ i by omega, show ¬j + 2 = i + 1 by omega]
    · simp [show ¬i + 1 + 2 ≤ i by omega]
      omega
    · rw [e₂, e₁]
      refine ⟨Or.imp_right fun a => .inr (.inr a), ?_⟩
      rintro (a | ⟨r, hr⟩ | ⟨r, hr⟩ | a)
      · exact .inl a
      · beta_reduce at hr
        split_ifs at hr
        exacts [.inl ⟨_, hr⟩, .inr ⟨_, hr⟩, .inl ⟨_, hr⟩]
      · beta_reduce at hr
        split_ifs at hr
        exacts [.inl ⟨_, hr⟩, .inr ⟨_, hr⟩, .inr ⟨_, hr⟩]
      · exact .inr a

/-- An elementary isotopy keeps shadings. -/
theorem Move.shading_iff {w : List Bool} {a b : List Layer} (hm : Move w a b) {g h : ℕ → Bool}
    {n : ℕ} {p : Prop} : Shading a g h n p ↔ Shading b g h n p := by
  cases hm with
  | exchange => exact Shading.exchange
  | zigLeft => exact Shading.zigLeft
  | zigRight => exact Shading.zigRight
  | turn => exact Shading.turn

/-- Isotopies keep the shadings of a web, with their corners. -/
theorem Iso.shading_iff {w : List Bool} {a b : List Layer} (hi : Iso w a b) {g h : ℕ → Bool}
    {n : ℕ} {p : Prop} : Shading a g h n p ↔ Shading b g h n p := by
  induction hi generalizing g h n p with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move => simp only [shading_append_iff, Move.shading_iff ‹_›]

/-! ### Forks, joins and H-shaped pieces -/

/-- The shadings of a fork. -/
theorem shading_fork {i : ℕ} {x : Bool} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading (fork i x) g h n p ↔ Continues i 1 2 g h ∧
      n = (h i).toNat + (h (i + 1)).toNat + (h (i + 2)).toNat ∧
        (p ↔ (∃ j, g j = true) ∨ ∃ j, h j = true) := by
  simp only [fork, shading_cons_iff, shading_nil_iff, Kind.corners, Kind.dom, Kind.cod,
    List.length_nil, List.length_cons]
  constructor
  · rintro ⟨g₁, _, _, h₁, ⟨_, _, _, h₂, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩, rfl, e₃⟩
    refine ⟨⟨fun j hj => (h₂.1 j (by omega)).trans (h₁.1 j hj), fun j hj => ?_⟩, ?_, ?_⟩
    · exact (h₂.2 (j + 2) (by omega)).trans (h₁.2 (j + 1) (by omega))
    · rw [h₂.1 i (by omega), h₂.1 (i + 1) (by omega), h₂.1 (i + 2) (by omega)]
      rfl
    · rw [e₃, e₂, e₁]
      refine ⟨?_, Or.imp_right .inr⟩
      rintro (a | ⟨r, hr⟩ | a)
      · exact .inl a
      · rcases le_or_gt r (i + 2) with hj | hj
        · exact .inr ⟨r, (h₂.1 r hj).trans hr⟩
        · exact .inl ⟨r - 3, (h₁.2 (r - 3) (by omega)).symm.trans
            (by rwa [Nat.sub_add_cancel (by omega)])⟩
      · exact .inr a
  · rintro ⟨h₁, rfl, e⟩
    refine ⟨fun j => if j ≤ i + 2 then h j else g (j - 3), _, _, ⟨fun j hj => ?_, fun j hj => ?_⟩,
      ⟨h, _, _, ⟨fun j hj => (if_pos hj).symm, fun j hj => ?_⟩, ⟨rfl, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩,
      ?_, ?_⟩
    · exact (if_pos (by omega)).trans (h₁.1 j hj)
    · simp [show ¬j + 3 ≤ i + 2 by omega]
    · have e := h₁.2 (j - 2) (by omega)
      rw [Nat.sub_add_cancel (by omega), show j - 2 + 1 = j - 1 by omega] at e
      simp [show ¬j + 2 ≤ i + 2 by omega, e]
    · simp
    · rw [e]
      refine ⟨Or.imp_right .inr, ?_⟩
      rintro (a | ⟨r, hr⟩ | a)
      · exact .inl a
      · beta_reduce at hr
        split_ifs at hr
        exacts [.inr ⟨_, hr⟩, .inl ⟨_, hr⟩]
      · exact .inr a

/-- The shadings of a join. -/
theorem shading_join {i : ℕ} {x : Bool} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading (join i x) g h n p ↔ Continues i 2 1 g h ∧
      n = (g i).toNat + (g (i + 1)).toNat + (g (i + 2)).toNat ∧
        (p ↔ (∃ j, g j = true) ∨ ∃ j, h j = true) := by
  simp only [join, shading_cons_iff, shading_nil_iff, Kind.corners, Kind.dom, Kind.cod,
    List.length_nil, List.length_cons]
  constructor
  · rintro ⟨g₁, _, _, h₁, ⟨g₂, _, _, h₂, ⟨_, _, _, h₃, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩, rfl, e₃⟩, rfl, e₄⟩
    have e₅ : g₁ (i + 2) = g i := by
      rw [← h₁.1 i (by omega), ← h₂.1 i (by omega), ← h₂.1 (i + 2) (by omega), ← h₃.1 i le_rfl]
      exact (h₃.2 i le_rfl).symm
    have e₆ : g₁ (i + 3) = g (i + 2) := by
      rw [← h₂.1 (i + 3) (by omega)]
      exact (h₂.2 (i + 3) le_rfl).trans (h₁.2 (i + 2) (by omega))
    refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, ?_, ?_⟩
    · rw [h₃.1 j hj, h₂.1 j (by omega), h₁.1 j (by omega)]
    · exact (h₃.2 (j + 1) (by omega)).trans ((h₂.2 (j + 3) (by omega)).trans
        (h₁.2 (j + 2) (by omega)))
    · rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i + 3 by omega, e₅, e₆,
        h₁.1 (i + 1) le_rfl]
      omega
    · have e₇ : (∃ j, g₁ j = true) → ∃ j, g j = true := fun ⟨r, hr⟩ => by
        rcases le_or_gt r (i + 1) with hj | hj
        · exact ⟨r, (h₁.1 r hj).symm.trans hr⟩
        · rcases le_or_gt r (i + 3) with hj' | hj'
          · obtain rfl | rfl : r = i + 2 ∨ r = i + 3 := by omega
            exacts [⟨_, e₅.symm.trans hr⟩, ⟨_, e₆.symm.trans hr⟩]
          · exact ⟨r - 3, (h₁.2 (r - 3) (by omega)).symm.trans
              (by rwa [Nat.sub_add_cancel (by omega)])⟩
      have e₈ : (∃ j, g₂ j = true) → ∃ j, g j = true := fun ⟨r, hr⟩ => by
        rcases le_or_gt r (i + 3) with hj | hj
        · exact e₇ ⟨r, (h₂.1 r hj).symm.trans hr⟩
        · exact e₇ ⟨r + 2, (h₂.2 r hj.le).symm.trans hr⟩
      rw [e₄, e₃, e₂, e₁]
      refine ⟨?_, Or.imp_right fun a => .inr (.inr a)⟩
      rintro (a | a | a | a)
      exacts [.inl a, .inl (e₇ a), .inl (e₈ a), .inr a]
  · rintro ⟨h₁, rfl, e⟩
    refine ⟨fun j => if j ≤ i + 1 then g j else if j = i + 2 then g i else if j = i + 3 then
      g (i + 2) else g (j - 3), _, _, ⟨fun j hj => if_pos hj, fun j hj => ?_⟩,
      ⟨fun j => if j ≤ i + 1 then g j else if j = i + 2 then g i else g (j - 1), _, _,
        ⟨fun j hj => ?_, fun j hj => ?_⟩, ⟨h, _, _, ⟨fun j hj => ?_, fun j hj => ?_⟩,
          ⟨rfl, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, ?_, ?_⟩
    · simp [show ¬j + 3 ≤ i + 1 by omega, show ¬j + 3 = i + 2 by omega, show ¬j = i by omega]
    · rcases le_or_gt j (i + 1) with hi | hi
      · simp [hi]
      · obtain rfl | rfl : j = i + 2 ∨ j = i + 3 := by omega
        · simp
        · simp
    · simp [show ¬j ≤ i + 1 by omega, show ¬j = i + 2 by omega, show ¬j + 2 ≤ i + 1 by omega,
        show ¬j = i by omega, show ¬j = i + 1 by omega]
    · simp [show j ≤ i + 1 by omega, h₁.1 j hj]
    · rcases Nat.eq_or_lt_of_le hj with rfl | hi
      · simp [h₁.1 i le_rfl]
      · have e := h₁.2 (j - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega), show j - 1 + (0 + 1 + 1) = j + 1 by omega] at e
        simp [show ¬j + 2 ≤ i + 1 by omega, show ¬j = i by omega, e]
    · simp
      omega
    · rw [e]
      refine ⟨Or.imp_right fun a => .inr (.inr a), ?_⟩
      rintro (a | ⟨r, hr⟩ | ⟨r, hr⟩ | a)
      · exact .inl a
      · beta_reduce at hr
        split_ifs at hr <;> exact .inl ⟨_, hr⟩
      · beta_reduce at hr
        split_ifs at hr <;> exact .inl ⟨_, hr⟩
      · exact .inr a

/-- The shadings of an H-shaped piece. -/
theorem shading_hPiece {i : ℕ} {x : Bool} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading (hPiece i x) g h n p ↔ Continues i 2 2 g h ∧ n = (h i).toNat + (h (i + 2)).toNat +
      2 * (g (i + 1)).toNat + 2 * (h (i + 1)).toNat ∧
        (p ↔ (∃ j, g j = true) ∨ ∃ j, h j = true) := by
  simp only [hPiece, shading_append_iff, shading_fork, shading_join]
  constructor
  · rintro ⟨m, _, _, _, _, ⟨h₁, rfl, e₁⟩, ⟨h₂, rfl, e₂⟩, rfl, e₃⟩
    have e₄ : ∀ j, i + 1 ≤ j → m (j + 1) = g j := fun j hj => by
      have e := h₁.2 (j - 1) (by omega)
      rwa [show j - 1 + 2 = j + 1 by omega, Nat.sub_add_cancel (by omega)] at e
    have e₅ : ∀ j, i + 2 ≤ j → h j = g j := fun j hj => by
      have e := h₂.2 (j - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega), show j - 1 + 2 = j + 1 by omega, e₄ j (by omega)] at e
    refine ⟨⟨fun j hj => (h₂.1 j (by omega)).trans (h₁.1 j hj), fun j hj => e₅ _ (by omega)⟩,
      ?_, ?_⟩
    · rw [h₂.1 i (by omega), h₂.1 (i + 1) le_rfl, e₅ (i + 2) le_rfl, ← e₄ (i + 1) le_rfl,
        ← e₄ (i + 2) (by omega)]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega
    · rw [e₃, e₂, e₁]
      refine ⟨?_, fun a => a.elim (fun a => .inl (.inl a)) fun a => .inr (.inr a)⟩
      have e₆ : (∃ j, m j = true) → (∃ j, g j = true) ∨ ∃ j, h j = true := fun ⟨r, hr⟩ => by
        rcases le_or_gt r (i + 1) with hj | hj
        · exact .inr ⟨r, (h₂.1 r hj).trans hr⟩
        · exact .inl ⟨r - 1, (e₄ (r - 1) (by omega)).symm.trans
            (by rwa [Nat.sub_add_cancel (by omega)])⟩
      rintro ((a | a) | (a | a))
      exacts [.inl a, e₆ a, e₆ a, .inr a]
  · rintro ⟨h₁, rfl, e⟩
    have e₅ : ∀ j, i + 2 ≤ j → h j = g j := fun j hj => by
      have e := h₁.2 (j - 2) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at e
    refine ⟨fun j => if j ≤ i + 1 then h j else g (j - 1), _, _, _, _,
      ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, rfl, Iff.rfl⟩, ⟨⟨fun j hj => (if_pos hj).symm,
        fun j hj => ?_⟩, rfl, Iff.rfl⟩, ?_, ?_⟩
    · exact (if_pos (by omega)).trans (h₁.1 j hj)
    · rcases Nat.eq_or_lt_of_le hj with rfl | hi
      · simp
      · simp [show ¬j + 2 ≤ i + 1 by omega]
    · simp [show ¬j + 2 ≤ i + 1 by omega, e₅ (j + 1) (by omega)]
    · simp [e₅ (i + 2) le_rfl]
      omega
    · rw [e]
      refine ⟨fun a => a.elim (fun a => .inl (.inl a)) fun a => .inr (.inr a), ?_⟩
      have e₆ : (∃ j, (if j ≤ i + 1 then h j else g (j - 1)) = true) →
          (∃ j, g j = true) ∨ ∃ j, h j = true := fun ⟨r, hr⟩ => by
        split_ifs at hr
        exacts [.inr ⟨_, hr⟩, .inl ⟨_, hr⟩]
      rintro ((a | a) | (a | a))
      exacts [.inl a, e₆ a, e₆ a, .inr a]

/-! ### Grown webs -/

/-- A lower bound for the number of shaded corners below the path `π`, less four, when the gaps
between its ends have the colours `h`: the drop of the states at each shaded gap, less two. -/
def drop : List End → (ℕ → Bool) → ℤ
  | [], _ => 0
  | e :: π, h => e.2 * ((h 1).toNat - (h 0).toNat : ℤ) - 2 * (h 0).toNat + drop π fun j => h (j + 1)

/-- The parity of the number of shaded corners below the path `π`. -/
def parity : List End → (ℕ → Bool) → Bool
  | [], _ => false
  | e :: π, h => (h 0 ^^ (e.1 && (h 1 ^^ h 0))) ^^ parity π fun j => h (j + 1)

/-- The bound for two paths side by side. -/
theorem drop_append (a b : List End) (h : ℕ → Bool) :
    drop (a ++ b) h = drop a h + drop b fun j => h (a.length + j) := by
  induction a generalizing h with
  | nil => simp [drop]
  | cons e a ih =>
    rw [List.cons_append, drop, drop, ih, add_assoc]
    simp [Nat.add_right_comm]

/-- The parity for two paths side by side. -/
theorem parity_append (a b : List End) (h : ℕ → Bool) :
    parity (a ++ b) h = (parity a h ^^ parity b fun j => h (a.length + j)) := by
  induction a generalizing h with
  | nil => simp [parity]
  | cons e a ih => simp [parity, ih, Nat.add_right_comm]

/-- The bound sees only the gaps between the ends. -/
theorem drop_congr {a : List End} {h h' : ℕ → Bool} (H : ∀ j ≤ a.length, h j = h' j) :
    drop a h = drop a h' := by
  induction a generalizing h h' with
  | nil => rfl
  | cons e a ih =>
    rw [drop, drop, ih fun j hj => H (j + 1) (by simpa using hj), H 0 (by simp), H 1 (by simp)]

/-- The parity sees only the gaps between the ends. -/
theorem parity_congr {a : List End} {h h' : ℕ → Bool} (H : ∀ j ≤ a.length, h j = h' j) :
    parity a h = parity a h' := by
  induction a generalizing h h' with
  | nil => rfl
  | cons e a ih =>
    rw [parity, parity, ih fun j hj => H (j + 1) (by simpa using hj), H 0 (by simp), H 1 (by simp)]

/-- The bound without shaded gaps. -/
theorem drop_false (a : List End) : drop a (fun _ => false) = 0 := by
  induction a with
  | nil => rfl
  | cons e a ih => simp [drop, ih]

/-- The parity without shaded gaps. -/
theorem parity_false (a : List End) : parity a (fun _ => false) = false := by
  induction a with
  | nil => rfl
  | cons e a ih => simp [parity, ih]

/-- The shadings of a reduction of a path, read upwards. -/
theorem Rule.shading {pre out : List End} {p : List Layer} (hr : Rule pre out p) {i : ℕ}
    {g h : ℕ → Bool} {n : ℕ} {q : Prop} (hs : Shading (shift i p) g h n q) :
    Continues i pre.length out.length g h ∧
      (q ↔ (∃ j, g j = true) ∨ ∃ j, h j = true) ∧
      drop out (fun j => h (i + j)) ≤ drop pre (fun j => g (i + j)) + n ∧
      parity out (fun j => h (i + j)) = (parity pre (fun j => g (i + j)) ^^ n.bodd) := by
  cases hr with
  | fork x a b c hab hc =>
    rw [shift_fork, Nat.add_zero, shading_fork] at hs
    obtain ⟨h₁, rfl, e⟩ := hs
    have e₀ := h₁.1 i le_rfl
    have e₁ := h₁.2 i le_rfl
    refine ⟨h₁, e, ?_, ?_⟩
    · simp only [drop, Nat.add_zero, ← e₀, ← e₁, Nat.reduceAdd]
      cases h i <;> cases h (i + 1) <;> cases h (i + 2) <;> simp <;> omega
    · simp only [parity, Nat.add_zero, ← e₀, ← e₁, Nat.reduceAdd]
      cases x <;> cases h i <;> cases h (i + 1) <;> cases h (i + 2) <;> rfl
  | cup x =>
    simp only [shift, List.map_cons, List.map_nil, shading_cons_iff, shading_nil_iff] at hs
    obtain ⟨_, _, _, h₁, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩ := hs
    have e₀ := h₁.1 i le_rfl
    have e₃ : h (i + 2) = h i := (h₁.2 i le_rfl).trans e₀.symm
    refine ⟨h₁, e₂.trans (or_congr_right e₁), ?_, ?_⟩
    · simp only [drop, Nat.add_zero, e₃, Nat.reduceAdd, Kind.corners]
      cases h i <;> cases h (i + 1) <;> simp
    · simp only [parity, Nat.add_zero, e₃, Nat.reduceAdd, Kind.corners]
      cases x <;> cases h i <;> cases h (i + 1) <;> rfl
  | hPiece x a b a' b' hab ha hb =>
    rw [shift_hPiece, Nat.add_zero, shading_hPiece] at hs
    obtain ⟨h₁, rfl, e⟩ := hs
    have e₀ := h₁.1 i le_rfl
    have e₁ := h₁.2 i le_rfl
    refine ⟨h₁, e, ?_, ?_⟩
    · have hab' : (b : ℕ) ≤ a + 1 ∧ a ≤ b := by
        fin_cases a <;> fin_cases b <;> simp_all
      simp only [drop, Nat.add_zero, ← e₀, ← e₁, Nat.reduceAdd]
      cases h i <;> cases h (i + 1) <;> cases h (i + 2) <;> cases g (i + 1) <;> simp <;> omega
    · simp only [parity, Nat.add_zero, ← e₀, ← e₁, Nat.reduceAdd]
      cases x <;> cases h i <;> cases h (i + 1) <;> cases h (i + 2) <;> cases g (i + 1) <;> rfl

/-- A region that starts at a reduction. -/
theorem Rule.shading_new {pre out : List End} {p : List Layer} (hr : Rule pre out p) {i : ℕ}
    {h : ℕ → Bool} {n : ℕ} {q : Prop} (hs : Shading (shift i p) (fun _ => false) h n q)
    (hh : ∃ j, h j = true) : 4 + drop out (fun j => h (i + j)) ≤ n := by
  obtain ⟨c, -, -, -⟩ := hr.shading hs
  have hout : out.length = 2 := by
    obtain ⟨e, f, rfl⟩ := hr.out_eq
    rfl
  rw [hout] at c
  have e₀ : h i = false := c.1 i le_rfl
  have e₂ : h (i + 2) = false := c.2 i le_rfl
  have e₁ : h (i + 1) = true := by
    obtain ⟨j, hj⟩ := hh
    rcases lt_trichotomy j (i + 1) with hi | rfl | hi
    · exact absurd (hj.symm.trans (c.1 j (by omega))) (by simp)
    · exact hj
    · have e := c.2 (j - 2) (by omega)
      rw [Nat.sub_add_cancel (by omega), hj] at e
      exact absurd e (by simp)
  cases hr with
  | fork x a b c hab hc =>
    rw [shift_fork, Nat.add_zero, shading_fork] at hs
    obtain ⟨-, rfl, -⟩ := hs
    simp [drop, e₀, e₁, e₂]
    omega
  | cup x => simp [drop, e₀, e₁, e₂]
  | hPiece x a b a' b' hab ha hb =>
    rw [shift_hPiece, Nat.add_zero, shading_hPiece] at hs
    obtain ⟨-, rfl, -⟩ := hs
    fin_cases a <;> fin_cases b <;> simp_all [drop]

/-- A region that ends at a reduction. -/
theorem Rule.shading_old {pre out : List End} {p : List Layer} (hr : Rule pre out p) {i : ℕ}
    {g : ℕ → Bool} {n : ℕ} {q : Prop} (hs : Shading (shift i p) g (fun _ => false) n q)
    (hg : ∃ j, g j = true) : n = 2 ∧ -1 ≤ drop pre fun j => g (i + j) := by
  obtain ⟨c, -, -, -⟩ := hr.shading hs
  obtain ⟨r, hr'⟩ := hg
  have hri : i < r := not_le.1 fun hj => absurd (hr'.symm.trans (c.1 r hj).symm) (by simp)
  cases hr with
  | fork =>
    have e := c.2 (r - 1) (by omega)
    simp [Nat.sub_add_cancel (by omega : 1 ≤ r), hr'] at e
  | cup =>
    have e := c.2 r hri.le
    simp [hr'] at e
  | hPiece x a b a' b' hab ha hb =>
    have e₂ : ∀ j, i + 2 ≤ j → g j = false := fun j hj => by
      have e := c.2 (j - 2) (by omega)
      simpa [Nat.sub_add_cancel (by omega : 2 ≤ j)] using e.symm
    have e₀ : g i = false := (c.1 i le_rfl).symm
    obtain rfl : r = i + 1 := by
      by_contra hne
      exact absurd (hr'.symm.trans (e₂ r (by omega))) (by simp)
    rw [shift_hPiece, Nat.add_zero, shading_hPiece] at hs
    obtain ⟨-, rfl, -⟩ := hs
    have hab' : (b : ℕ) ≤ a + 1 := by fin_cases a <;> fin_cases b <;> simp_all
    refine ⟨by simp [hr'], ?_⟩
    simp [drop, e₀, hr', e₂]
    omega

/-- The shadings of a grown web: those which reach the ends have many corners, and all others have
at least six. -/
theorem Grow.shading {π : List End} {l : List Layer} (hg : Grow π l) {h : ℕ → Bool} {n : ℕ}
    {p : Prop} (hs : Shading l (fun _ => false) h n p) :
    h 0 = false ∧ (∀ j, π.length ≤ j → h j = false) ∧ n.bodd = parity π h ∧
      ((∃ j, h j = true) → 4 + drop π h ≤ n) ∧ ((∀ j, h j = false) → p → 6 ≤ n) := by
  induction hg generalizing h n p with
  | nil =>
    obtain ⟨rfl, rfl, e⟩ := shading_nil_iff.1 hs
    simp [e, parity]
  | @step ρ σ l q hg hst hf ih =>
    obtain ⟨m, n₁, n₂, p₁, p₂, hs₁, hs₂, rfl, hp⟩ := shading_append_iff.1 hs
    obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := ih hs₁
    cases hst with
    | @mk u v pre out r hr =>
    obtain ⟨c, e, hd, hb⟩ := hr.shading hs₂
    simp only [List.length_append] at i₂ ⊢
    have hlen : ∀ j, u.length + out.length + v.length ≤ j → h j = false := fun j hj => by
      have e := c.2 (j - out.length) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      exact e.trans (i₂ _ (by omega))
    have hu : ∀ j ≤ u.length, h j = m j := c.1
    have hv : (fun j => h ((u ++ out).length + j)) = fun j => m ((u ++ pre).length + j) :=
      funext fun j => by
        have e := c.2 (u.length + j) (by omega)
        simpa only [List.length_append, Nat.add_right_comm] using e
    have hdrop : drop (u ++ out ++ v) h = drop (u ++ pre ++ v) m +
        (drop out (fun j => h (u.length + j)) - drop pre fun j => m (u.length + j)) := by
      rw [drop_append, drop_append, drop_append, drop_append, hv, drop_congr hu]
      ring
    have hpar : parity (u ++ out ++ v) h = (parity (u ++ pre ++ v) m ^^ n₂.bodd) := by
      rw [parity_append, parity_append, parity_append, parity_append, hv, parity_congr hu, hb]
      cases parity u m <;> cases parity pre (fun j => m (u.length + j)) <;> cases n₂.bodd <;> simp
    refine ⟨(c.1 0 (by omega)).trans i₁, hlen, ?_, fun hh => ?_, fun hh hp' => ?_⟩
    · rw [Nat.bodd_add, i₃, hpar]
    · by_cases hm : ∃ j, m j = true
      · have := i₄ hm
        push_cast
        omega
      · obtain rfl : m = fun _ => false := funext fun j => by simpa using fun h => hm ⟨j, h⟩
        have := hr.shading_new hs₂ hh
        simp only [drop_false] at hdrop
        push_cast
        omega
    · obtain rfl : h = fun _ => false := funext hh
      by_cases hm : ∃ j, m j = true
      · obtain ⟨rfl, h₁⟩ := hr.shading_old hs₂ hm
        have h₃ := i₄ hm
        have h₄ : n₁.bodd = false := by
          rw [parity_false] at hpar
          rw [i₃]
          simpa using hpar.symm
        simp only [drop_false] at hdrop
        have h₅ : n₁ ≠ 3 := fun h => by simp [h] at h₄
        omega
      · have := i₅ (fun j => by simpa using fun h => hm ⟨j, h⟩) (by simpa [e, hm] using hp.1 hp')
        omega

/-! ### Loops, bigons and squares -/

/-- No region is shaded. -/
theorem exists_shading_false (l : List Layer) :
    ∃ p, Shading l (fun _ => false) (fun _ => false) 0 p := by
  induction l with
  | nil => exact ⟨_, .nil _⟩
  | cons s l ih =>
    obtain ⟨i, k⟩ := s
    obtain ⟨p, h⟩ := ih
    have h' := h.cons (i := i) (k := k) (g := fun _ => false) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have e : k.corners i (fun _ => false) = 0 := by cases k <;> rfl
    rw [e] at h'
    exact ⟨_, h'⟩

/-- All regions of a web which do not reach its ends have, taken together in any way, at least six
corners. -/
def HasSixCorners (l : List Layer) : Prop :=
  ∀ n p, Shading l (fun _ => false) (fun _ => false) n p → p → 6 ≤ n

/-- A web with few corners in a part of it has few corners. -/
theorem not_hasSixCorners {w : List Bool} {l p B q : List Layer} {n : ℕ}
    (hi : Iso w l (p ++ B ++ q)) (hn : n < 6)
    (hB : Shading B (fun _ => false) (fun _ => false) n True) : ¬ HasSixCorners l := fun h => by
  obtain ⟨p₁, h₁⟩ := exists_shading_false p
  obtain ⟨p₂, h₂⟩ := exists_shading_false q
  have h₃ := hi.shading_iff.2 (shading_append_iff.2 ⟨_, _, _, _, _,
    shading_append_iff.2 ⟨_, _, _, _, _, h₁, hB, rfl, Iff.rfl⟩, h₂, rfl, Iff.rfl⟩)
  exact absurd (h _ _ h₃ (by simp)) (by omega)

/-- The colours of the gaps when only the gap number `i + 1` is shaded. -/
theorem continues_single (i a : ℕ) :
    Continues i a 2 (fun _ => false) fun j => decide (j = i + 1) :=
  ⟨fun j _ => decide_eq_false (by omega), fun j _ => decide_eq_false (by omega)⟩

/-- The inside of a loop has no corner. -/
theorem shading_loopWeb (i : ℕ) (x : Bool) :
    Shading (shift i (loopWeb x)) (fun _ => false) (fun _ => false) 0 True := by
  have h := continues_single i 0
  simp only [loopWeb, shift, List.map_cons, List.map_nil, shading_cons_iff, shading_nil_iff]
  exact ⟨_, _, _, h, ⟨_, _, _, h.symm, ⟨rfl, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, rfl, by simp⟩

/-- The inside of a bigon has two corners, that of a square has four. -/
theorem Bad.exists_shading {d : List Bool} {B : List Layer} (hB : Bad d B) (i : ℕ) :
    ∃ n < 6, Shading (shift i B) (fun _ => false) (fun _ => false) n True := by
  cases hB with
  | bigon x =>
    have h := continues_single i 1
    rw [shift_append, shift_fork, shift_join]
    exact ⟨_, by simp, shading_append_iff.2 ⟨_, _, _, _, _, shading_fork.2 ⟨h, rfl, Iff.rfl⟩,
      shading_join.2 ⟨h.symm, rfl, Iff.rfl⟩, rfl, by simp⟩⟩
  | square x =>
    have h := continues_single i 2
    rw [shift_append, shift_hPiece, shift_hPiece]
    exact ⟨_, by simp, shading_append_iff.2 ⟨_, _, _, _, _, shading_hPiece.2 ⟨h, rfl, Iff.rfl⟩,
      shading_hPiece.2 ⟨h.symm, rfl, Iff.rfl⟩, rfl, by simp⟩⟩

/-- **Non-elliptic webs and their faces.** A web from the empty word is non-elliptic exactly when
all regions which do not reach its ends have at least six corners. -/
theorem isNonElliptic_iff_hasSixCorners {s : List A2.signature.Colour} (d : A2.signature.Web [] s) :
    A2.IsNonElliptic (Quot.mk _ d) ↔ HasSixCorners (strip d.1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨π, g, hg, hi⟩ := (isNonElliptic_iff d).1 h
    exact fun n p hs => (hg.shading (hi.shading_iff.1 hs)).2.2.2.2 fun _ => rfl
  · obtain ⟨l, he, hc⟩ := good_of_exec (exec_strip d.2)
    have key : ∀ {a b : List Layer}, Erase [] a b → Iso [] (strip d.1) a → Iso [] a b := by
      intro a b hab
      induction hab with
      | iso h' => exact fun _ => h'
      | trans _ _ ih₁ ih₂ => exact fun ha => (ih₁ ha).trans (ih₂ (ha.trans (ih₁ ha)))
      | erase p x q hp =>
        exact fun ha => absurd h (not_hasSixCorners ha (by omega) (shading_loopWeb _ x))
    have hl := key he (.refl _ _)
    rcases hc with ⟨u, v, w, B, p, q, hB, -, hi⟩ | ⟨π, hπ⟩
    · obtain ⟨n, hn, hs⟩ := hB.exists_shading u.length
      exact absurd h (not_hasSixCorners (hl.trans hi) hn hs)
    · exact (isNonElliptic_iff d).2 ⟨π, l, hπ, hl⟩

end Skein.A2Layers
