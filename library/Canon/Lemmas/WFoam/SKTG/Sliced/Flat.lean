import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Rotate
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar families of words

A graph that is drawn on a surface is given by the words of the half-edges around its vertices. It
can be drawn in the plane when every flow on it is the difference of heights of the faces on the two
sides of the edges. Such a graph can be built up from nothing: edges and vertices are added one
after the other in the outer face.

## Main definitions

* `WFoamB.SKTG.Sliced.Flat`: planar families of words.

## Main results

* `WFoamB.SKTG.Sliced.Flat.induction`: planar families are built up from the empty one.
-/

namespace WFoamB.SKTG.Sliced

variable {D : Type*} {σ : D → D} {z g : D → ℚ}

/-- The height `g x` of the face before the half-edge `x` begins with `h` at the start of a word and
falls by `z x` at the half-edge `x`. After the word it is `h'`. -/
def Falls (z g : D → ℚ) : ℚ → List D → ℚ → Prop
  | h, [], h' => h = h'
  | h, x :: w, h' => g x = h ∧ Falls z g (h - z x) w h'

/-- A family of words, whose letters are the half-edges around the vertices of a graph, is planar:
for every flow `z` the faces have heights `g`, and the edges separate faces whose heights differ by
the flow. The other half of the edge of `x` is `σ x`. -/
def Flat (σ : D → D) (C : List (List D)) : Prop :=
  ∀ z : D → ℚ, (∀ w ∈ C, ∀ x ∈ w, z (σ x) = -z x) → (∀ w ∈ C, (w.map z).sum = 0) →
    ∃ g : D → ℚ, (∀ w ∈ C, ∀ x ∈ w, g (σ x) = g x - z x) ∧ ∀ w ∈ C, ∃ h, Falls z g h w h

/-- The heights along a joined word. -/
theorem falls_append {u v : List D} {h h' : ℚ} :
    Falls z g h (u ++ v) h' ↔ ∃ k, Falls z g h u k ∧ Falls z g k v h' := by
  induction u generalizing h with
  | nil => simp [Falls]
  | cons x u ih => simp [Falls, ih, and_assoc]

/-- The height falls by the sum of the flow. -/
theorem Falls.eq_sub {w : List D} {h h' : ℚ} (hw : Falls z g h w h') : h' = h - (w.map z).sum := by
  induction w generalizing h with
  | nil => simpa [Falls] using hw.symm
  | cons x w ih => rw [ih hw.2, List.map_cons, List.sum_cons, sub_sub]

/-- Flows that agree along a word give the same heights. -/
theorem Falls.congr {z' : D → ℚ} {w : List D} {h h' : ℚ} (hz : ∀ x ∈ w, z' x = z x)
    (hw : Falls z' g h w h') : Falls z g h w h' := by
  induction w generalizing h with
  | nil => exact hw
  | cons x w ih =>
    refine ⟨hw.1, ih (fun y hy => hz y (List.mem_cons_of_mem _ hy)) ?_⟩
    rw [← hz x List.mem_cons_self]
    exact hw.2

/-- Where nothing flows, the height stays. -/
theorem Falls.eq_of_mem {w : List D} {h h' : ℚ} (hz : ∀ x ∈ w, z x = 0) (hw : Falls z g h w h')
    {x : D} (hx : x ∈ w) : g x = h := by
  induction w generalizing h with
  | nil => exact absurd hx List.not_mem_nil
  | cons y w ih =>
    obtain rfl | hx := List.mem_cons.1 hx
    · exact hw.1
    · have h₁ := hw.2
      rw [hz y List.mem_cons_self, sub_zero] at h₁
      exact ih (fun y hy => hz y (List.mem_cons_of_mem _ hy)) h₁ hx

/-- Only the set of the words matters. -/
theorem Flat.mono {C C' : List (List D)} (h : Flat σ C) (hC : ∀ w ∈ C, w = [] ∨ w ∈ C')
    (hC' : ∀ w ∈ C', w = [] ∨ w ∈ C) : Flat σ C' := by
  intro z h₁ h₂
  have h₃ : ∀ w ∈ C, ∀ x ∈ w, z (σ x) = -z x := fun w hw x hx =>
    (hC w hw).elim (fun h => by simp [h] at hx) fun h => h₁ w h x hx
  obtain ⟨g, h₄, h₅⟩ := h z h₃ fun w hw => (hC w hw).elim (fun h => by simp [h]) (h₂ w)
  refine ⟨g, fun w hw => ?_, fun w hw => ?_⟩ <;> rcases hC' w hw with rfl | hw
  exacts [fun _ hx => absurd hx List.not_mem_nil, h₄ w hw, ⟨0, rfl⟩, h₅ w hw]

/-- The first half-edge at a vertex does not matter. -/
theorem Flat.rotate {C : List (List D)} {u v : List D} (h : Flat σ ((u ++ v) :: C)) :
    Flat σ ((v ++ u) :: C) := by
  intro z h₁ h₂
  simp only [List.forall_mem_cons, List.mem_append, List.map_append, List.sum_append] at h₁ h₂
  obtain ⟨g, h₃, h₄⟩ := h z (by simpa [or_comm] using h₁)
    (by simpa [add_comm] using h₂)
  simp only [List.forall_mem_cons, List.mem_append, falls_append] at h₃ h₄
  obtain ⟨⟨k, l, h₅, h₆⟩, h₇⟩ := h₄
  refine ⟨g, by simpa [or_comm] using h₃, ?_⟩
  simp only [List.forall_mem_cons, falls_append]
  exact ⟨⟨l, k, h₆, h₅⟩, h₇⟩

/-- A flow may be changed on one edge. -/
theorem exists_flow {x : D} (hσ : σ (σ x) = x) (hx : σ x ≠ x) (z : D → ℚ) (s : ℚ) :
    ∃ z' : D → ℚ, z' x = s ∧ z' (σ x) = -s ∧
      ∀ y, σ (σ y) = y ∧ y ≠ x ∧ y ≠ σ x → z' y = z y ∧ z' (σ y) = z (σ y) := by
  classical
  refine ⟨fun y => if y = x then s else if y = σ x then -s else z y, if_pos rfl,
    (if_neg hx).trans (if_pos rfl), fun y ⟨h, hy⟩ => ⟨(if_neg hy.1).trans (if_neg hy.2), ?_⟩⟩
  have h₁ : σ y ≠ x := fun e => hy.2 (by rw [← e, h])
  have h₂ : σ y ≠ σ x := fun e => hy.1 (by rw [← h, e, hσ])
  exact (if_neg h₁).trans (if_neg h₂)

/-- An edge between two vertices is contracted: the half-edges of the second vertex take the place
of the edge. -/
theorem Flat.contract {C : List (List D)} {p q w : List D} {x : D} (hσ : σ (σ x) = x)
    (hx : σ x ≠ x) (hp : ∀ v ∈ (p ++ w ++ q) :: C, ∀ y ∈ v, σ (σ y) = y ∧ y ≠ x ∧ y ≠ σ x)
    (h : Flat σ ((p ++ x :: q) :: (σ x :: w) :: C)) : Flat σ ((p ++ w ++ q) :: C) := by
  intro z h₁ h₂
  obtain ⟨z', hzx, hzσ, hz⟩ := exists_flow hσ hx z (w.map z).sum
  simp only [List.forall_mem_cons, List.mem_append, or_assoc] at hp
  obtain ⟨hm, hC⟩ := hp
  have hs : ∀ v : List D, (∀ y ∈ v, σ (σ y) = y ∧ y ≠ x ∧ y ≠ σ x) → v.map z' = v.map z :=
    fun v hv => List.map_congr_left fun y hy => (hz y (hv y hy)).1
  simp only [List.forall_mem_cons, List.mem_append, List.map_append, List.sum_append, or_assoc]
    at h₁ h₂
  have h₃ : ∀ v ∈ (p ++ x :: q) :: (σ x :: w) :: C, ∀ y ∈ v, z' (σ y) = -z' y := by
    rw [List.forall_mem_cons, List.forall_mem_cons]
    simp only [List.mem_append, List.mem_cons]
    have h₃ : ∀ y, y ∈ p ∨ y ∈ w ∨ y ∈ q → z' (σ y) = -z' y := fun y hy => by
      rw [(hz y (hm y hy)).1, (hz y (hm y hy)).2, h₁.1 y hy]
    refine ⟨?_, ?_, fun v hv y hy => ?_⟩
    · rintro y (hy | rfl | hy)
      exacts [h₃ y (Or.inl hy), by rw [hzσ, hzx], h₃ y (Or.inr (Or.inr hy))]
    · rintro y (rfl | hy)
      exacts [by rw [hσ, hzx, hzσ, neg_neg], h₃ y (Or.inr (Or.inl hy))]
    · rw [(hz y (hC v hv y hy)).1, (hz y (hC v hv y hy)).2, h₁.2 v hv y hy]
  have h₄ : ∀ v ∈ (p ++ x :: q) :: (σ x :: w) :: C, (v.map z').sum = 0 := by
    rw [List.forall_mem_cons, List.forall_mem_cons]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hzx, hzσ]
    rw [hs p fun y hy => hm y (Or.inl hy), hs w fun y hy => hm y (Or.inr (Or.inl hy)),
      hs q fun y hy => hm y (Or.inr (Or.inr hy))]
    refine ⟨by linarith [h₂.1], by ring, fun v hv => ?_⟩
    rw [hs v (hC v hv), h₂.2 v hv]
  obtain ⟨g, h₅, h₆⟩ := h z' h₃ h₄
  rw [List.forall_mem_cons, List.forall_mem_cons] at h₅ h₆
  simp only [List.mem_append, List.mem_cons, falls_append, Falls] at h₅ h₆
  obtain ⟨⟨k, l, h₇, h₈, h₉⟩, ⟨m, h₁₀, h₁₁⟩, h₁₂⟩ := h₆
  have e₁ : m = l - (w.map z).sum := by rw [← h₁₀, h₅.1 x (Or.inr (Or.inl rfl)), h₈, hzx]
  have e₂ : m - z' (σ x) = l := by rw [hzσ, e₁]; ring
  rw [e₂, e₁] at h₁₁
  rw [hzx] at h₉
  refine ⟨g, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.mem_append, or_assoc]
    refine ⟨fun y hy => ?_, fun v hv y hy => ?_⟩
    · rw [← (hz y (hm y hy)).1]
      rcases hy with hy | hy | hy
      exacts [h₅.1 y (Or.inl hy), h₅.2.1 y (Or.inr hy), h₅.1 y (Or.inr (Or.inr hy))]
    · rw [← (hz y (hC v hv y hy)).1, h₅.2.2 v hv y hy]
  · simp only [List.forall_mem_cons, falls_append]
    exact ⟨⟨k, l - (w.map z).sum, ⟨l, h₇.congr fun y hy => (hz y (hm y (Or.inl hy))).1,
      h₁₁.congr fun y hy => (hz y (hm y (Or.inr (Or.inl hy)))).1⟩,
      h₉.congr fun y hy => (hz y (hm y (Or.inr (Or.inr hy)))).1⟩,
      fun v hv => (h₁₂ v hv).imp fun k h => h.congr fun y hy => (hz y (hC v hv y hy)).1⟩

/-- A loop whose two half-edges are neighbours is erased. -/
theorem Flat.erase {C : List (List D)} {p q : List D} {x : D} (hσ : σ (σ x) = x) (hx : σ x ≠ x)
    (hp : ∀ v ∈ (p ++ q) :: C, ∀ y ∈ v, σ (σ y) = y ∧ y ≠ x ∧ y ≠ σ x)
    (h : Flat σ ((p ++ x :: σ x :: q) :: C)) : Flat σ ((p ++ q) :: C) := by
  intro z h₁ h₂
  obtain ⟨z', hzx, hzσ, hz⟩ := exists_flow hσ hx z 0
  rw [neg_zero] at hzσ
  have h₃ : ∀ v ∈ (p ++ q) :: C, ∀ y ∈ v, z' (σ y) = -z' y := fun v hv y hy => by
    rw [(hz y (hp v hv y hy)).1, (hz y (hp v hv y hy)).2, h₁ v hv y hy]
  have h₄ : ∀ v ∈ (p ++ q) :: C, (v.map z').sum = 0 := fun v hv => by
    rw [List.map_congr_left fun y hy => (hz y (hp v hv y hy)).1, h₂ v hv]
  rw [List.forall_mem_cons] at h₃ h₄
  have h₅ : ∀ y ∈ p ++ x :: σ x :: q, z' (σ y) = -z' y := by
    simp only [List.mem_append, List.mem_cons]
    rintro y (hy | rfl | rfl | hy)
    exacts [h₃.1 y (List.mem_append_left _ hy), by simp [hzx, hzσ], by simp [hσ, hzx, hzσ],
      h₃.1 y (List.mem_append_right _ hy)]
  obtain ⟨g, h₆, h₇⟩ := h z' (List.forall_mem_cons.2 ⟨h₅, h₃.2⟩)
    (List.forall_mem_cons.2 ⟨by simpa [hzx, hzσ] using h₄.1, h₄.2⟩)
  simp only [List.forall_mem_cons, falls_append, Falls, hzx, hzσ, sub_zero] at h₆ h₇
  obtain ⟨⟨k, l, h₈, -, -, h₉⟩, h₁₀⟩ := h₇
  have h₁₁ := fun v hv y hy => (hz y (hp v hv y hy)).1
  refine ⟨g, fun v hv y hy => ?_, List.forall_mem_cons.2 ⟨⟨k, ?_⟩, fun v hv => ?_⟩⟩
  · rw [← h₁₁ v hv y hy]
    obtain rfl | hv := List.mem_cons.1 hv
    · exact h₆.1 y (by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto)
    · exact h₆.2 v hv y hy
  · exact (falls_append.2 ⟨l, h₈, h₉⟩).congr (h₁₁ _ List.mem_cons_self)
  · exact (h₁₀ v hv).imp fun k h => h.congr (h₁₁ v (List.mem_cons_of_mem _ hv))

/-- The loops at a vertex do not cross each other. -/
theorem Flat.mem_of_between {C : List (List D)} {a m b : List D} {x : D}
    (hσ : ∀ v ∈ (a ++ x :: (m ++ σ x :: b)) :: C, ∀ y ∈ v, σ (σ y) = y) (hx : σ x ≠ x)
    (hd : (a ++ x :: (m ++ σ x :: b)).Nodup) (hC : ∀ v ∈ C, ∀ y ∈ v, y ≠ x ∧ y ≠ σ x)
    (h : Flat σ ((a ++ x :: (m ++ σ x :: b)) :: C)) {y : D} (hy : y ∈ m)
    (hc : σ y ∈ a ++ x :: (m ++ σ x :: b)) : σ y ∈ m := by
  rw [List.forall_mem_cons] at hσ
  have hσx := hσ.1 x (by simp)
  obtain ⟨z, hzx, hzσ, hz⟩ := exists_flow hσx hx (fun _ => 0) 1
  have hp : (a ++ x :: (m ++ σ x :: b)).Perm (x :: σ x :: (a ++ (m ++ b))) :=
    List.perm_middle.trans (.cons x (((List.perm_middle.append_left a).trans List.perm_middle)))
  have hd' : ∀ y ∈ a ++ (m ++ b), σ (σ y) = y ∧ y ≠ x ∧ y ≠ σ x := by
    have h₁ := hp.nodup_iff.1 hd
    simp only [List.nodup_cons, List.mem_cons, not_or] at h₁
    exact fun y hy => ⟨hσ.1 y (hp.symm.subset (.tail _ (.tail _ hy))),
      fun e => h₁.1.2 (e ▸ hy), fun e => h₁.2.1 (e ▸ hy)⟩
  have h₀ : ∀ y ∈ a ++ (m ++ b), z y = 0 := fun y hy => (hz y (hd' y hy)).1
  have hz' := fun v hv y hy => hz y ⟨hσ.2 v hv y hy, hC v hv y hy⟩
  have h₁ : ∀ v ∈ (a ++ x :: (m ++ σ x :: b)) :: C, ∀ y ∈ v, z (σ y) = -z y := by
    refine List.forall_mem_cons.2 ⟨fun y hy => ?_, fun v hv y hy => by simp [hz' v hv y hy]⟩
    have hy := hp.subset hy
    rw [List.mem_cons, List.mem_cons] at hy
    obtain rfl | rfl | hy := hy
    exacts [by rw [hzσ, hzx], by rw [hσx, hzσ, hzx, neg_neg], by simp [hz y (hd' y hy)]]
  have h₂ : ∀ v ∈ (a ++ x :: (m ++ σ x :: b)) :: C, (v.map z).sum = 0 := by
    refine List.forall_mem_cons.2 ⟨?_, fun v hv => List.sum_eq_zero ?_⟩
    · rw [(hp.map z).sum_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hzx, hzσ,
        List.map_congr_left h₀]
      simp
    · simpa using fun y hy => (hz' v hv y hy).1
  obtain ⟨g, h₃, h₄⟩ := h z h₁ h₂
  rw [List.forall_mem_cons] at h₃ h₄
  simp only [falls_append, Falls, hzx, hzσ] at h₄
  obtain ⟨⟨k, l, h₅, -, n, h₆, -, h₇⟩, -⟩ := h₄
  have hs : ∀ v : List D, v ⊆ a ++ (m ++ b) → (v.map z).sum = 0 := fun v hv =>
    List.sum_eq_zero (by simpa using fun y hy => h₀ y (hv hy))
  have hm : m ⊆ a ++ (m ++ b) := fun y hy => by simp [hy]
  have e₁ : l = k := by rw [h₅.eq_sub, hs a (List.subset_append_left _ _), sub_zero]
  have e₂ : n = l - 1 := by rw [h₆.eq_sub, hs m hm, sub_zero]
  have e₃ : g (σ y) = l - 1 := by
    rw [h₃.1 y (by simp [hy]), h₀ y (hm hy), sub_zero, h₆.eq_of_mem (fun y hy => h₀ y (hm hy)) hy]
  have e₄ := (hd' y (hm hy)).1
  have hc := hp.subset hc
  rw [List.mem_cons, List.mem_cons, List.mem_append, List.mem_append] at hc
  obtain hc | hc | hc | hc | hc := hc
  · exact absurd (by rw [← e₄, hc]) (hd' y (hm hy)).2.2
  · exact absurd (by rw [← e₄, hc, hσx]) (hd' y (hm hy)).2.1
  · rw [h₅.eq_of_mem (fun y hy => h₀ y (by simp [hy])) hc] at e₃
    linarith
  · exact hc
  · rw [h₇.eq_of_mem (fun y hy => h₀ y (by simp [hy])) hc] at e₃
    linarith

/-- If all edges at a vertex are loops, then there is one whose half-edges are neighbours. -/
theorem Flat.exists_neighbours {C : List (List D)} {r : List D}
    (hσ : ∀ v ∈ r :: C, ∀ y ∈ v, σ (σ y) = y) (hx : ∀ x ∈ r, σ x ≠ x) (hd : r.Nodup)
    (hC : ∀ v ∈ C, ∀ y ∈ v, y ∉ r) (h : Flat σ (r :: C)) (hr : r ≠ []) (hc : ∀ y ∈ r, σ y ∈ r) :
    ∃ p x q, r = p ++ x :: σ x :: q := by
  suffices H : ∀ n (a m b : List D), m.length = n → r = a ++ (m ++ b) → m ≠ [] →
      (∀ y ∈ m, σ y ∈ m) → ∃ p x q, r = p ++ x :: σ x :: q from
    H _ [] r [] rfl (by simp) hr hc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro a (_ | ⟨x, m⟩) b rfl rfl h₀ h₁
  · exact absurd rfl h₀
  · have hx' := hx x (by simp)
    have h₂ := (List.mem_cons.1 (h₁ x List.mem_cons_self)).resolve_left hx'
    obtain ⟨m, m', rfl⟩ := List.append_of_mem h₂
    obtain rfl | hm := eq_or_ne m []
    · exact ⟨a, x, m' ++ b, by simp⟩
    · have e : a ++ (x :: (m ++ σ x :: m') ++ b) = a ++ x :: (m ++ σ x :: (m' ++ b)) := by simp
      rw [e] at hσ hx hd hC h hc ih ⊢
      exact ih m.length (by simp; omega) (a ++ [x]) m (σ x :: (m' ++ b)) rfl (by simp) hm
        fun y hy => h.mem_of_between hσ hx' hd (fun v hv z hz => ⟨fun e => hC v hv z hz
          (by simp [e]), fun e => hC v hv z hz (by simp [e])⟩) hy (hc y (by simp [hy]))

/-- **A planar graph is built up in the plane.** The words `C` are those of the vertices and `r` is
the row of the half-edges that are still open, from the left to the right. An edge is added between
two open half-edges that are neighbours, and a vertex closes off some neighbouring ones, beginning
with any of its half-edges. -/
theorem Flat.induction {P : List (List D) → List D → Prop} (nil : P [] [])
    (edge : ∀ C p q x, P C (p ++ q) → P C (p ++ x :: σ x :: q))
    (vertex : ∀ C p u v q, P C (p ++ (v ++ (u ++ q))) → P ((u ++ v) :: C) (p ++ q))
    (perm : ∀ C C' r, C.Perm C' → P C r → P C' r) {C : List (List D)} {r : List D}
    (hσ : ∀ x ∈ r ++ C.flatten, σ x ∈ r ++ C.flatten ∧ σ (σ x) = x ∧ σ x ≠ x)
    (hd : (r ++ C.flatten).Nodup) (h : Flat σ (r :: C)) : P C r := by
  induction hn : 2 * C.flatten.length + C.length + r.length using Nat.strong_induction_on
    generalizing C r with
  | _ n ih =>
  subst hn
  have hC : ∀ v ∈ C, ∀ y ∈ v, y ∉ r := fun v hv y hy hr =>
    (List.disjoint_of_nodup_append hd) hr (List.mem_flatten_of_mem hv hy)
  have hm : ∀ v ∈ r :: C, ∀ y ∈ v, y ∈ r ++ C.flatten := fun v hv y hy => by
    obtain rfl | hv := List.mem_cons.1 hv
    exacts [List.mem_append_left _ hy, List.mem_append_right _ (List.mem_flatten_of_mem hv hy)]
  by_cases hr : ∀ x ∈ r, σ x ∈ r
  · obtain rfl | hr' := eq_or_ne r []
    · obtain _ | ⟨w, C⟩ := C
      · exact nil
      · refine vertex C [] [] w [] (ih _ ?_ ?_ ?_ ?_ rfl)
        · simp; omega
        · simpa using hσ
        · simpa using hd
        · simpa using h.mono (by simp) (by simp +contextual)
    · obtain ⟨p, x, q, rfl⟩ := h.exists_neighbours (fun v hv y hy => (hσ y (hm v hv y hy)).2.1)
        (fun y hy => (hσ y (List.mem_append_left _ hy)).2.2) hd.of_append_left hC hr' hr
      have hp : (p ++ x :: σ x :: q ++ C.flatten).Perm (x :: σ x :: (p ++ q ++ C.flatten)) := by
        simp only [List.append_assoc, List.cons_append]
        exact List.perm_middle.trans (.cons x List.perm_middle)
      have hd₁ := hp.nodup_iff.1 hd
      simp only [List.nodup_cons, List.mem_cons, not_or] at hd₁
      obtain ⟨-, hx₁, hx₂⟩ := hσ x (by simp)
      have hd₂ : ∀ y ∈ p ++ q ++ C.flatten, σ (σ y) = y ∧ y ≠ x ∧ y ≠ σ x := fun y hy =>
        ⟨(hσ y (hp.symm.subset (.tail _ (.tail _ hy)))).2.1, fun e => hd₁.1.2 (e ▸ hy),
          fun e => hd₁.2.1 (e ▸ hy)⟩
      refine edge C p q x (ih _ ?_ (fun y hy => ?_) hd₁.2.2 ?_ rfl)
      · simp; omega
      · obtain ⟨h₁, h₂⟩ := hσ y (hp.symm.subset (.tail _ (.tail _ hy)))
        refine ⟨?_, h₂⟩
        have h₁ := hp.subset h₁
        rw [List.mem_cons, List.mem_cons] at h₁
        obtain h₁ | h₁ | h₁ := h₁
        exacts [absurd (by rw [← h₂.1, h₁]) (hd₂ y hy).2.2,
          absurd (by rw [← h₂.1, h₁, hx₁]) (hd₂ y hy).2.1, h₁]
      · exact h.erase hx₁ hx₂ fun v hv y hy => hd₂ y (by
          obtain rfl | hv := List.mem_cons.1 hv
          exacts [List.mem_append_left _ hy,
            List.mem_append_right _ (List.mem_flatten_of_mem hv hy)])
  · push Not at hr
    obtain ⟨x, hxr, hxσ⟩ := hr
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hxr
    obtain ⟨hx₀, hx₁, hx₂⟩ := hσ x (List.mem_append_left _ hxr)
    obtain ⟨w, hw, hxw⟩ := List.mem_flatten.1 ((List.mem_append.1 hx₀).resolve_left hxσ)
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hxw
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hw
    have hp : (p ++ x :: q ++ (A ++ (u ++ σ x :: v) :: B).flatten).Perm
        (x :: σ x :: (p ++ (v ++ (u ++ q)) ++ (A ++ B).flatten)) := by
      classical
      refine List.perm_iff_count.2 fun y => ?_
      simp only [List.count_append, List.count_cons, List.flatten_append, List.flatten_cons]
      omega
    have hd₁ := hp.nodup_iff.1 hd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd₁
    have hd₂ : ∀ y ∈ p ++ (v ++ (u ++ q)) ++ (A ++ B).flatten, σ (σ y) = y ∧ y ≠ x ∧ y ≠ σ x :=
      fun y hy => ⟨(hσ y (hp.symm.subset (.tail _ (.tail _ hy)))).2.1, fun e => hd₁.1.2 (e ▸ hy),
        fun e => hd₁.2.1 (e ▸ hy)⟩
    have h₁ : Flat σ ((σ x :: v ++ u) :: (p ++ x :: q) :: (A ++ B)) :=
      Flat.rotate (h.mono (fun w hw => Or.inr (by simp at hw ⊢; tauto)) fun w hw => by
        simp at hw ⊢; tauto)
    have h₂ := (h₁.mono (C' := (p ++ x :: q) :: (σ x :: (v ++ u)) :: (A ++ B))
      (fun w hw => Or.inr (by simp at hw ⊢; tauto)) fun w hw => by simp at hw ⊢; tauto).contract hx₁
        hx₂ fun w hw y hy => hd₂ y (by
          obtain rfl | hw := List.mem_cons.1 hw
          exacts [List.mem_append_left _ (by simpa using hy),
            List.mem_append_right _ (List.mem_flatten_of_mem hw hy)])
    refine perm _ _ _ List.perm_middle.symm ?_
    have h₃ := vertex (A ++ B) (p ++ [x]) u (σ x :: v) q
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₃
    refine h₃ (edge _ _ _ x (ih _ ?_ (fun y hy => ?_) hd₁.2.2 (by simpa using h₂) rfl))
    · simp; omega
    · obtain ⟨h₁, h₂⟩ := hσ y (hp.symm.subset (.tail _ (.tail _ hy)))
      refine ⟨?_, h₂⟩
      have h₁ := hp.subset h₁
      rw [List.mem_cons, List.mem_cons] at h₁
      obtain h₁ | h₁ | h₁ := h₁
      exacts [absurd (by rw [← h₂.1, h₁]) (hd₂ y hy).2.2,
        absurd (by rw [← h₂.1, h₁, hx₁]) (hd₂ y hy).2.1, h₁]

end WFoamB.SKTG.Sliced
