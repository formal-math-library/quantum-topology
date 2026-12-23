/-
Shadings of the regions of planar webs.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Contains
import Canon.Lemmas.Skein.Spider.Drawing.Layers

/-!
# Shadings of the regions of a planar web

The slices of a web cut the plane into regions. A shading of the regions is given by the colours of
the gaps between neighbouring strands, at every level between two slices. Its weight is that of the
vertices at shaded regions, for instance their number. Isotopies keep the shadings of a web with
their weights.

The shadings which do not reach the ends of a web tell how many vertices its internal faces have.

## Main definitions

* `Skein.PlanarWebSignature.IsWeight`: weights of the vertices at shaded regions.
* `Skein.PlanarWebSignature.Piece.touch`: the weight that counts vertices.
* `Skein.PlanarWebSignature.Shaded`: the shadings of a list of slices, with their weights.

## Main results

* `Skein.PlanarWebSignature.SliceIso.shaded_iff`: isotopies keep shadings.
* `Skein.PlanarWebSignature.exists_shaded_of_shadedGaps`: shadings of given pictures.
* `Skein.PlanarWebSignature.forall_shaded_iff`: shadings and the faces of the drawing.
-/

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature}

/-- Weights of pieces beside shaded gaps. The weight of a piece with `i` strands on its left depends
on the colours `g` of the gaps next to its upper ends, and grows with the shaded gaps. Arcs have no
weight, nor has a piece beside which nothing is shaded, and turning a vertex keeps its weight. -/
class IsWeight (τ : ℕ → (ℕ → Bool) → S.Piece → ℕ) : Prop where
  /-- The weight depends on the gaps next to the piece. -/
  congr {k : S.Piece} {i i' : ℕ} {g g' : ℕ → Bool} :
    (∀ s ≤ k.cod.length, g (i + s) = g' (i' + s)) → τ i g k = τ i' g' k
  /-- A lower arc has no weight. -/
  cup (i : ℕ) (g : ℕ → Bool) (c : S.Colour) : τ i g (.cup c) = 0
  /-- An upper arc has no weight. -/
  cap (i : ℕ) (g : ℕ → Bool) (c : S.Colour) : τ i g (.cap c) = 0
  /-- Nothing is shaded. -/
  false (i : ℕ) (k : S.Piece) : τ i (fun _ => false) k = 0
  /-- More is shaded. -/
  mono {i : ℕ} {k : S.Piece} {g g' : ℕ → Bool} :
    (∀ j, g j = true → g' j = true) → τ i g k ≤ τ i g' k
  /-- A turned vertex. -/
  turn {i : ℕ} {g : ℕ → Bool} {v : S.Vertex} : 0 < (S.legs v).length →
    g (i + (S.legs v).length) = g i → g (i + (S.legs v).length + 1) = g (i + 1) →
      τ (i + 1) g (.vertex (S.turn v)) = τ i g (.vertex v)

/-- Whether a piece with `i` strands on its left is a vertex at a shaded gap, as a number, where the
gaps above the piece have the colours `g`. -/
def Piece.touch (i : ℕ) (g : ℕ → Bool) : S.Piece → ℕ
  | .vertex v => (decide (∃ r ≤ (S.legs v).length, g (i + r) = true)).toNat
  | _ => 0

/-- `Shaded τ l g h n p`: the regions of the slices `l` have a shading with the colours `g` of the
gaps below and `h` of those above, with the weight `n` of the pieces at shaded regions, and `p` says
that there is a shaded region. -/
inductive Shaded (τ : ℕ → (ℕ → Bool) → S.Piece → ℕ) :
    List S.Slice → (ℕ → Bool) → (ℕ → Bool) → ℕ → Prop → Prop
  | nil (g : ℕ → Bool) : Shaded τ [] g g 0 (∃ j, g j = true)
  | cons {i : ℕ} {k : S.Piece} {l : List S.Slice} {g g' h : ℕ → Bool} {n : ℕ} {p : Prop} :
      Continues i k.dom.length k.cod.length g g' → Shaded τ l g' h n p →
        Shaded τ ((i, k) :: l) g h (τ i g' k + n) ((∃ j, g j = true) ∨ p)

variable {τ : ℕ → (ℕ → Bool) → S.Piece → ℕ}

/-- The shadings without slices. -/
theorem shaded_nil_iff {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shaded τ [] g h n p ↔ h = g ∧ n = 0 ∧ (p ↔ ∃ j, g j = true) := by
  constructor
  · rintro ⟨⟩
    exact ⟨rfl, rfl, Iff.rfl⟩
  · rintro ⟨rfl, rfl, h⟩
    rw [propext h]
    exact .nil _

/-- The shadings of a slice with others on top. -/
theorem shaded_cons_iff {i : ℕ} {k : S.Piece} {l : List S.Slice} {g h : ℕ → Bool} {n : ℕ}
    {p : Prop} : Shaded τ ((i, k) :: l) g h n p ↔ ∃ g' n' p',
      Continues i k.dom.length k.cod.length g g' ∧ Shaded τ l g' h n' p' ∧ n = τ i g' k + n' ∧
        (p ↔ (∃ j, g j = true) ∨ p') := by
  constructor
  · rintro ⟨⟩
    exact ⟨_, _, _, ‹_›, ‹_›, rfl, Iff.rfl⟩
  · rintro ⟨g', n', p', h₁, h₂, rfl, h₃⟩
    rw [propext h₃]
    exact .cons h₁ h₂

/-- A shaded gap at the bottom belongs to a shaded region. -/
theorem Shaded.of_exists {l : List S.Slice} {g h : ℕ → Bool} {n : ℕ} {p : Prop}
    (hs : Shaded τ l g h n p) : (∃ j, g j = true) → p := by
  cases hs with
  | nil => exact id
  | cons => exact .inl

/-- The shadings of slices on top of others. -/
theorem shaded_append_iff {a b : List S.Slice} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shaded τ (a ++ b) g h n p ↔ ∃ m n₁ n₂ p₁ p₂, Shaded τ a g m n₁ p₁ ∧
      Shaded τ b m h n₂ p₂ ∧ n = n₁ + n₂ ∧ (p ↔ p₁ ∨ p₂) := by
  induction a generalizing g n p with
  | nil =>
    simp only [List.nil_append, shaded_nil_iff]
    constructor
    · exact fun hs => ⟨g, 0, n, _, p, ⟨rfl, rfl, Iff.rfl⟩, hs, by simp,
        ⟨.inr, fun h => h.elim hs.of_exists id⟩⟩
    · rintro ⟨_, _, _, p₁, p₂, ⟨rfl, rfl, h₁⟩, hs, rfl, h₂⟩
      rw [Nat.zero_add, propext (h₂.trans ⟨fun h => h.elim (hs.of_exists ∘ h₁.1) id, .inr⟩)]
      exact hs
  | cons s a ih =>
    obtain ⟨i, k⟩ := s
    simp only [List.cons_append, shaded_cons_iff, ih]
    constructor
    · rintro ⟨g', _, _, hc, ⟨m, n₁, n₂, p₁, p₂, h₁, h₂, rfl, h₃⟩, rfl, h₄⟩
      exact ⟨m, _, n₂, _, p₂, ⟨g', n₁, p₁, hc, h₁, rfl, Iff.rfl⟩, h₂, (Nat.add_assoc ..).symm,
        by rw [h₄, h₃, or_assoc]⟩
    · rintro ⟨m, _, n₂, _, p₂, ⟨g', n₁, p₁, hc, h₁, rfl, h₃⟩, h₂, rfl, h₄⟩
      exact ⟨g', _, _, hc, ⟨m, n₁, n₂, p₁, p₂, h₁, h₂, rfl, Iff.rfl⟩, Nat.add_assoc ..,
        by rw [h₄, h₃, or_assoc]⟩

/-! ### Isotopies -/

/-- The number of vertices at shaded gaps is a weight. -/
instance : IsWeight (S := S) Piece.touch where
  congr {k i i' g g'} h := by
    cases k with
    | vertex v =>
      simp only [Piece.touch]
      congr 2
      refine propext (exists_congr fun r => and_congr_right fun hr => ?_)
      rw [h r hr]
    | cup => rfl
    | cap => rfl
  cup _ _ _ := rfl
  cap _ _ _ := rfl
  false i k := by cases k <;> simp [Piece.touch]
  mono {i k g g'} h := by
    cases k with
    | vertex v =>
      exact Bool.toNat_le_toNat (Bool.le_iff_imp.2 fun e => by
        obtain ⟨r, hr, e⟩ := of_decide_eq_true e
        exact decide_eq_true ⟨r, hr, h _ e⟩)
    | cup => exact le_rfl
    | cap => exact le_rfl
  turn {i g v} hv h₀ h₁ := by
    obtain ⟨m, hm⟩ : ∃ m, (S.legs v).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hv).symm⟩
    have hw : (S.legs (S.turn v)).length = m + 1 := by
      rw [S.legs_turn, List.length_rotate, hm]
    simp only [Piece.touch, hm, hw] at h₀ h₁ ⊢
    congr 2
    refine propext ⟨fun ⟨r, hr, e⟩ => ?_, fun ⟨r, hr, e⟩ => ?_⟩
    · rcases hr.lt_or_eq with hr | rfl
      · exact ⟨r + 1, by omega, (congrArg g (by omega)).trans e⟩
      · exact ⟨1, by omega, h₁.symm.trans ((congrArg g (by omega)).trans e)⟩
    · obtain - | r := r
      · exact ⟨m, by omega, (congrArg g (by omega)).trans (h₀.trans e)⟩
      · exact ⟨r, by omega, (congrArg g (by omega)).trans e⟩

variable [IsWeight τ]

/-- The shadings of two pieces side by side. -/
theorem Shaded.exchange {u m : ℕ} {j k : S.Piece} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shaded τ [(u, j), (u + j.cod.length + m, k)] g h n p ↔
      Shaded τ [(u + j.dom.length + m, k), (u, j)] g h n p := by
  have key : ∀ {g₁ g₂}, Continues u j.dom.length j.cod.length g g₁ →
      Continues (u + j.cod.length + m) k.dom.length k.cod.length g₁ h →
      Continues (u + j.dom.length + m) k.dom.length k.cod.length g g₂ →
      Continues u j.dom.length j.cod.length g₂ h →
      τ u g₁ j + τ (u + j.cod.length + m) h k = τ (u + j.dom.length + m) g₂ k + τ u h j ∧
      (((∃ j, g j = true) ∨ (∃ j, g₁ j = true) ∨ ∃ j, h j = true) ↔
        (∃ j, g j = true) ∨ (∃ j, g₂ j = true) ∨ ∃ j, h j = true) := by
    intro g₁ g₂ h₁ h₂ h₃ h₄
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm (τ _ _ k)]
      congr 1
      · exact IsWeight.congr fun s hs => (h₂.1 _ (by omega)).symm
      · refine IsWeight.congr fun s _ => ?_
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
      exact ⟨fun a => a.elim .inl fun a => a.elim (fun a => (e₁ a).imp_right .inr) (.inr ∘ .inr),
        fun a => a.elim .inl fun a => a.elim (fun a => (e₂ a).imp_right .inr) (.inr ∘ .inr)⟩
  simp only [shaded_cons_iff, shaded_nil_iff]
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
theorem Shaded.zigLeft {i : ℕ} {x y : S.Colour} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shaded τ [(i + 1, .cup x), (i, .cap y)] g h n p ↔ Shaded τ [] g h n p := by
  simp only [shaded_cons_iff, shaded_nil_iff, IsWeight.cup, IsWeight.cap, Piece.dom, Piece.cod,
    List.length_nil, List.length_cons]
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
theorem Shaded.zigRight {i : ℕ} {x y : S.Colour} {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shaded τ [(i, .cup x), (i + 1, .cap y)] g h n p ↔ Shaded τ [] g h n p := by
  simp only [shaded_cons_iff, shaded_nil_iff, IsWeight.cup, IsWeight.cap, Piece.dom, Piece.cod,
    List.length_nil, List.length_cons]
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
      ⟨fun j hj => (if_pos hj).symm, fun j hj => ?_⟩,
      ⟨rfl, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, rfl, ?_⟩
    · simp [show ¬j + 2 ≤ i + 1 by omega]
    rw [e]
    refine ⟨.inl, ?_⟩
    rintro (h | ⟨r, hr⟩ | h)
    · exact h
    · beta_reduce at hr
      split_ifs at hr <;> exact ⟨_, hr⟩
    · exact h

/-- A vertex whose first leg is bent over to the last place. -/
theorem Shaded.turn {i : ℕ} {x y : S.Colour} {v : S.Vertex} (hv : 0 < (S.legs v).length)
    {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shaded τ [(i, .cup x), (i + 1, .vertex v), (i, .cap y)] g h n p ↔
      Shaded τ [(i, .vertex (S.turn v))] g h n p := by
  obtain ⟨m, hm⟩ : ∃ m, (S.legs v).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hv).symm⟩
  have hw : (S.legs (S.turn v)).length = m + 1 := by rw [S.legs_turn, List.length_rotate, hm]
  simp only [shaded_cons_iff, shaded_nil_iff, IsWeight.cup, IsWeight.cap, Piece.dom, Piece.cod,
    List.length_nil, List.length_cons, hw, hm, Nat.zero_add]
  have key {g₂ : ℕ → Bool} (h₁ : g₂ (i + 1) = h (i + m)) (h₂ : ∀ j, i ≤ j → h j = g₂ (j + 2))
      (h₃ : h (i + (m + 1)) = h i) :
      τ (i + 1) g₂ (.vertex v) = τ i h (.vertex (S.turn v)) := by
    refine (IsWeight.turn hv ?_ ?_).symm.trans (IsWeight.congr fun s _ => ?_)
    · rw [hm, h₁, h₂ _ (by omega)]
      exact congrArg g₂ (by omega)
    · rw [hm, ← h₂ i le_rfl, ← h₃, h₂ _ (by omega)]
      exact congrArg g₂ (by omega)
    · rw [h₂ _ (by omega)]
      exact congrArg g₂ (by omega)
  constructor
  · rintro ⟨g₁, _, _, h₁, ⟨g₂, _, _, h₂, ⟨_, _, _, h₃, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩, rfl, e₃⟩, rfl, e₄⟩
    have e₀ : ∀ j, i ≤ j → h j = g₂ (j + 2) := h₃.2
    have e₅ : g₂ (i + 1) = h (i + m) := by
      rw [e₀ _ (by omega)]
      exact (h₂.1 _ le_rfl).trans ((h₂.2 (i + 1) le_rfl).symm.trans (congrArg g₂ (by omega)))
    have hc : Continues i 0 (m + 1) g h := by
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rw [h₃.1 j hj, h₂.1 j (by omega), h₁.1 j hj]
      · rw [e₀ _ (by omega)]
        exact (congrArg g₂ (by omega)).trans ((h₂.2 (j + 2) (by omega)).trans (h₁.2 j hj))
    have e₆ : (∃ j, g₂ j = true) → ∃ j, h j = true := fun ⟨r, hr⟩ => by
      rcases lt_trichotomy r (i + 1) with hj | rfl | hj
      · exact ⟨r, (h₃.1 r (by omega)).trans hr⟩
      · exact ⟨_, e₅.symm.trans hr⟩
      · exact ⟨r - 2, (e₀ _ (by omega)).trans (by rwa [Nat.sub_add_cancel (by omega)])⟩
    have e₇ : (∃ j, g₁ j = true) → (∃ j, g j = true) ∨ ∃ j, h j = true := fun ⟨r, hr⟩ => by
      rcases le_or_gt r (i + 1) with hj | hj
      · exact .inr (e₆ ⟨r, (h₂.1 r hj).trans hr⟩)
      · exact .inl ⟨r - 2, (h₁.2 (r - 2) (by omega)).symm.trans
          (by rwa [Nat.sub_add_cancel (by omega)])⟩
    refine ⟨h, _, _, hc, ⟨rfl, rfl, Iff.rfl⟩, ?_, ?_⟩
    · rw [key e₅ e₀ ((hc.2 i le_rfl).trans (hc.1 i le_rfl).symm)]
    · rw [e₄, e₃, e₂, e₁]
      refine ⟨?_, Or.imp_right fun a => .inr (.inr a)⟩
      rintro (a | a | a | a)
      exacts [.inl a, e₇ a, .inr (e₆ a), .inr a]
  · rintro ⟨_, _, _, h₁, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩
    have hi : h (i + (m + 1)) = h i := (h₁.2 i le_rfl).trans (h₁.1 i le_rfl).symm
    refine ⟨fun j => if j ≤ i then g j else if j = i + 1 then h (i + m) else g (j - 2), _, _,
      ⟨fun j hj => if_pos hj, fun j hj => ?_⟩,
      ⟨fun j => if j ≤ i then g j else if j = i + 1 then h (i + m) else h (j - 2), _, _,
        ⟨fun j hj => ?_, fun j hj => ?_⟩, ⟨h, _, _, ⟨fun j hj => ?_, fun j hj => ?_⟩,
          ⟨rfl, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, rfl, Iff.rfl⟩, ?_, ?_⟩
    · simp [show ¬j + 2 ≤ i by omega, show ¬j + 2 = i + 1 by omega]
    · by_cases hi : j ≤ i
      · simp [hi]
      · simp [show j = i + 1 by omega]
    · by_cases hj' : j = i + 1
      · subst hj'
        simp [show ¬i + 1 + (m + 1) ≤ i by omega, show i + 1 + (m + 1) - 2 = i + m by omega]
      · have e := h₁.2 (j - 2) (by omega)
        rw [show j - 2 + (m + 1) = j + (m + 1) - 2 by omega] at e
        simp [show ¬j + (m + 1) ≤ i by omega, show ¬j + (m + 1) = i + 1 by omega,
          show ¬j ≤ i by omega, hj', e]
    · simp [hj, h₁.1 j hj]
    · simp [show ¬j + 2 ≤ i by omega, show ¬j + 2 = i + 1 by omega]
    · have e := key
        (g₂ := fun j => if j ≤ i then g j else if j = i + 1 then h (i + m) else h (j - 2)) (by simp)
        (fun j hj => by simp [show ¬j + 2 ≤ i by omega, show ¬j + 2 = i + 1 by omega]) hi
      rw [e]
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
theorem SliceMove.shaded_iff {w : List S.Colour} {a b : List S.Slice} (hm : SliceMove w a b)
    {g h : ℕ → Bool} {n : ℕ} {p : Prop} : Shaded τ a g h n p ↔ Shaded τ b g h n p := by
  obtain ⟨l, r, hm⟩ := hm
  cases hm with
  | exchange a p b p' c =>
    simpa [slicesOf, PlanarWebSignature.shift, Nat.add_assoc] using
      Shaded.exchange (u := l.length + a.length) (m := b.length) (j := p) (k := p')
  | zigzagLeft c => exact Shaded.zigRight
  | zigzagRight c => exact Shaded.zigLeft
  | turn v c t h =>
    exact Shaded.turn (by simp [h])

/-- Isotopies keep the shadings of a web, with their weights. -/
theorem SliceIso.shaded_iff [DecidableEq S.Colour] {w : List S.Colour} {a b : List S.Slice}
    (hi : SliceIso w a b) {g h : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shaded τ a g h n p ↔ Shaded τ b g h n p := by
  induction hi generalizing g h n p with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move _ _ _ hm => simp only [shaded_append_iff, hm.shaded_iff]

/-! ### Pictures in a web -/

/-- The colours of the gaps beside `i` further strands on the left. -/
def padded (i : ℕ) (g : ℕ → Bool) (j : ℕ) : Bool :=
  decide (i ≤ j) && g (j - i)

/-- Some gap is shaded beside further strands. -/
theorem exists_padded_iff {i : ℕ} {g : ℕ → Bool} :
    (∃ j, padded i g j = true) ↔ ∃ j, g j = true := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, (Bool.and_eq_true_iff.1 hj).2⟩
  · rintro ⟨j, hj⟩
    exact ⟨i + j, by simp [padded, hj]⟩

/-- A shading beside further strands. -/
theorem Shaded.shift {l : List S.Slice} {g h : ℕ → Bool} {n : ℕ} {p : Prop}
    (hs : Shaded τ l g h n p) (i : ℕ) :
    Shaded τ (PlanarWebSignature.shift i l) (padded i g) (padded i h) n p := by
  induction hs with
  | nil g =>
    rw [← exists_padded_iff (i := i)]
    exact .nil _
  | @cons j k l g g' h n p hc hs ih =>
    rw [← exists_padded_iff (i := i), show τ j g' k = τ (i + j) (padded i g') k from
      IsWeight.congr fun s _ => by simp [padded, Nat.add_assoc]]
    refine .cons ⟨fun r hr => ?_, fun r hr => ?_⟩ ih
    · rcases Nat.lt_or_ge r i with hi | hi
      · simp [padded, Nat.not_le.2 hi]
      · simp [padded, hi, hc.1 (r - i) (by omega)]
    · have e := hc.2 (r - i) (by omega)
      rw [show r - i + k.cod.length = r + k.cod.length - i by omega,
        show r - i + k.dom.length = r + k.dom.length - i by omega] at e
      simp [padded, e, show i ≤ r + k.cod.length by omega, show i ≤ r + k.dom.length by omega]

/-- Nothing needs to be shaded. -/
theorem exists_shaded_false (l : List S.Slice) :
    ∃ p, Shaded τ l (fun _ => false) (fun _ => false) 0 p := by
  induction l with
  | nil => exact ⟨_, .nil _⟩
  | cons s l ih =>
    obtain ⟨i, k⟩ := s
    obtain ⟨p, h⟩ := ih
    have h' := h.cons (i := i) (k := k) (g := fun _ => false) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    rw [IsWeight.false (τ := τ)] at h'
    exact ⟨_, h'⟩

/-- A shaded region of a picture in a web is one of the web. -/
theorem Shaded.of_contains [DecidableEq S.Colour] {s t s' t' : List S.Colour} {d : S.Web s t}
    {w : S.Web s' t'} (hd : Contains d w) {n : ℕ}
    (hs : Shaded τ (slicesOf w.1) (fun _ => false) (fun _ => false) n True) :
    Shaded τ (slicesOf d.1) (fun _ => false) (fun _ => false) n True := by
  obtain ⟨l, r, below, above, d', -, -, e, hi⟩ := hd
  rw [(FurtherTheory.G2Spider.sliceIso_of_isotopic hi).shaded_iff, e]
  obtain ⟨p₁, h₁⟩ := exists_shaded_false (τ := τ) (slicesOf below)
  obtain ⟨p₂, h₂⟩ := exists_shaded_false (τ := τ) (slicesOf above)
  have h := hs.shift l.length
  have e₀ : padded l.length (fun _ => false) = fun _ => false := funext fun j => Bool.and_false _
  rw [e₀] at h
  simp only [FurtherTheory.G2Spider.slicesOf_append, FurtherTheory.G2Spider.slicesOf_whiskLayers]
  exact shaded_append_iff.2 ⟨_, _, _, _, _,
    shaded_append_iff.2 ⟨_, _, _, _, _, h₁, h, rfl, Iff.rfl⟩, h₂, by simp, by simp⟩

/-! ### Colours at all levels -/

omit [IsWeight τ] in
/-- A shading is given by colours of the gaps at all levels. -/
theorem shaded_iff_exists {l : List S.Slice} {g₀ g₁ : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shaded τ l g₀ g₁ n p ↔ ∃ g : ℕ → ℕ → Bool, g 0 = g₀ ∧ g l.length = g₁ ∧
      (∀ j : Fin l.length,
        Continues l[j].1 l[j].2.dom.length l[j].2.cod.length (g j) (g (j + 1))) ∧
      n = ∑ j : Fin l.length, τ l[j].1 (g (j + 1)) l[j].2 ∧
      (p ↔ ∃ L ≤ l.length, ∃ i, g L i = true) := by
  have key {q : ℕ → Prop} {n : ℕ} : (∃ L ≤ n + 1, q L) ↔ q 0 ∨ ∃ L ≤ n, q (L + 1) := by
    constructor
    · rintro ⟨- | L, hL, h⟩
      exacts [.inl h, .inr ⟨L, by omega, h⟩]
    · rintro (h | ⟨L, hL, h⟩)
      exacts [⟨0, by omega, h⟩, ⟨L + 1, by omega, h⟩]
  induction l generalizing g₀ n p with
  | nil =>
    rw [shaded_nil_iff]
    constructor
    · rintro ⟨rfl, rfl, h⟩
      exact ⟨fun _ => g₁, rfl, rfl, fun j => j.elim0, by simp, by simp [h]⟩
    · rintro ⟨g, rfl, rfl, -, rfl, h⟩
      exact ⟨rfl, by simp, by simpa using h⟩
  | cons s l ih =>
    obtain ⟨i, k⟩ := s
    rw [shaded_cons_iff]
    simp only [ih]
    constructor
    · rintro ⟨_, _, q, hc, ⟨g, rfl, rfl, hg, rfl, hq⟩, rfl, hp⟩
      refine ⟨fun L => L.casesOn g₀ g, rfl, rfl, Fin.cases hc hg, ?_, ?_⟩
      · exact (Fin.sum_univ_succ (n := l.length) fun j : Fin ((i, k) :: l).length =>
          τ ((i, k) :: l)[j].1 (g j) ((i, k) :: l)[j].2).symm
      · rw [List.length_cons, key, hp, hq]
        exact Iff.rfl
    · rintro ⟨g, rfl, rfl, hg, rfl, hp⟩
      refine ⟨g 1, _, _, hg 0, ⟨fun L => g (L + 1), rfl, rfl, fun j => hg j.succ, rfl, Iff.rfl⟩,
        ?_, ?_⟩
      · exact Fin.sum_univ_succ (n := l.length) _
      · rw [hp, List.length_cons, key]

/-- The colours of the gaps when those with the numbers in `s` are shaded. -/
def shadedGaps (s : List ℕ) (j : ℕ) : Bool := decide (j ∈ s)

/-- Whether shaded gaps go on past a piece is seen in their numbers. -/
theorem continues_shadedGaps_iff {i a b : ℕ} {s s' : List ℕ} :
    Continues i a b (shadedGaps s) (shadedGaps s') ↔
      (∀ x ∈ s, (x ≤ i → x ∈ s') ∧ (i + a ≤ x → x - a + b ∈ s')) ∧
        ∀ x ∈ s', (x ≤ i → x ∈ s) ∧ (i + b ≤ x → x - b + a ∈ s) := by
  simp only [Continues, shadedGaps, decide_eq_decide]
  constructor
  · refine fun ⟨h₁, h₂⟩ => ⟨fun x hx => ⟨fun h => (h₁ x h).2 hx, fun h => (h₂ _ (by omega)).2 ?_⟩,
      fun x hx => ⟨fun h => (h₁ x h).1 hx, fun h => (h₂ _ (by omega)).1 ?_⟩⟩ <;>
    rwa [Nat.sub_add_cancel (by omega)]
  · refine fun ⟨h₁, h₂⟩ => ⟨fun j hj => ⟨fun h => (h₂ j h).1 hj, fun h => (h₁ j h).1 hj⟩,
      fun j hj => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simpa using (h₂ _ h).2 (by omega)
    · simpa using (h₁ _ h).2 (by omega)

instance {i a b : ℕ} {s s' : List ℕ} :
    Decidable (Continues i a b (shadedGaps s) (shadedGaps s')) :=
  decidable_of_iff' _ continues_shadedGaps_iff

omit [IsWeight τ] in
/-- A shading is given by the numbers of the shaded gaps at all levels but the ends. -/
theorem exists_shaded_of_shadedGaps {l : List S.Slice} {m : ℕ} (r : List (List ℕ))
    (h : r.getD 0 [] = [] ∧ r.getD l.length [] = [] ∧ (∃ L : Fin l.length, r.getD L [] ≠ []) ∧
      (∀ j : Fin l.length, Continues l[j].1 l[j].2.dom.length l[j].2.cod.length
        (shadedGaps (r.getD j [])) (shadedGaps (r.getD (j + 1) []))) ∧
      ∑ j : Fin l.length, τ l[j].1 (shadedGaps (r.getD (j + 1) [])) l[j].2 < m) :
    ∃ n < m, Shaded τ l (fun _ => false) (fun _ => false) n True := by
  obtain ⟨h₀, h₁, ⟨L, hL⟩, hc, hn⟩ := h
  have e : shadedGaps [] = fun _ => false := funext fun j => by simp [shadedGaps]
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hL
  exact ⟨_, hn, shaded_iff_exists.2 ⟨fun L => shadedGaps (r.getD L []),
    (congrArg shadedGaps h₀).trans e, (congrArg shadedGaps h₁).trans e, hc, rfl,
    iff_of_true trivial ⟨L, L.2.le, i, decide_eq_true hi⟩⟩⟩

/-! ### Faces -/

/-- The slices of a web. -/
theorem getElem_slicesOf {d : List S.Layer} (j : Fin (slicesOf d).length) :
    ∃ x, d[(j : ℕ)]? = some x ∧ (slicesOf d)[j] = (x.1.length, x.2.1) := by
  have hj : (j : ℕ) < d.length := lt_of_lt_of_eq j.2 (List.length_map ..)
  exact ⟨d[(j : ℕ)], List.getElem?_eq_getElem hj, List.getElem_map ..⟩

variable {s : List S.Colour} (d : S.Web [] s)

/-- Colours of the gaps of a web that go on. -/
theorem isColouring_iff {g : ℕ → ℕ → Bool} : (numbers d).IsColouring g ↔
    ∀ j : Fin (slicesOf d.1).length, Continues (slicesOf d.1)[j].1 (slicesOf d.1)[j].2.dom.length
      (slicesOf d.1)[j].2.cod.length (g j) (g (j + 1)) := by
  have key (j : Fin (slicesOf d.1).length) : Continues (slicesOf d.1)[j].1
      (slicesOf d.1)[j].2.dom.length (slicesOf d.1)[j].2.cod.length (g j) (g (j + 1)) ↔
        Continues ((numbers d).left j) ((numbers d).lower j) ((numbers d).upper j) (g j)
          (g (j + 1)) := by
    obtain ⟨x, hx, e⟩ := getElem_slicesOf j
    simp [e, numbers, hx]
  simp only [key]
  have e : (slicesOf d.1).length = (numbers d).length := List.length_map ..
  exact ⟨fun h j => h j (e ▸ j.2), fun h j hj => h ⟨j, e.symm ▸ hj⟩⟩

/-- The vertices in the closure of a set, by their slices. -/
theorem exists_nodes_eq (F : Set ℂ) : ∃ J : Finset (Fin (slicesOf d.1).length),
    (∀ j, j ∈ J ↔ (∃ v, (slicesOf d.1)[j].2 = .vertex v) ∧ (numbers d).point j ∈ closure F) ∧
      (nodes d.1 ∩ closure F).encard = J.card := by
  classical
  refine ⟨Finset.univ.filter fun j => (∃ v, (slicesOf d.1)[j].2 = .vertex v) ∧
    (numbers d).point j ∈ closure F, fun j => by simp, ?_⟩
  have hi : Function.Injective fun j : Fin (slicesOf d.1).length => (numbers d).point j := by
    intro i j h
    have h := congrArg Complex.im h
    simp only [WebDrawing.Numbers.point, add_left_inj] at h
    exact Fin.ext (le_antisymm (WebDrawing.Numbers.height_le_height.1 h.le)
      (WebDrawing.Numbers.height_le_height.1 h.ge))
  rw [← Set.encard_coe_eq_coe_finsetCard, ← hi.encard_image]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, mem_nodes_iff, Set.mem_image, Finset.coe_filter, Finset.mem_univ,
    true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨j, x, v, hx, hv, rfl⟩, hz⟩
    have hj : j < (slicesOf d.1).length :=
      lt_of_lt_of_eq (List.getElem?_eq_some_iff.1 hx).1 (List.length_map ..).symm
    obtain ⟨y, hy, e⟩ := getElem_slicesOf ⟨j, hj⟩
    obtain rfl : x = y := Option.some_injective _ (hx.symm.trans hy)
    exact ⟨⟨j, hj⟩, ⟨⟨v, by rw [e, hv]⟩, hz⟩, rfl⟩
  · rintro ⟨j, ⟨⟨v, hv⟩, hz⟩, rfl⟩
    obtain ⟨x, hx, e⟩ := getElem_slicesOf j
    rw [e] at hv
    exact ⟨⟨j, x, v, hx, hv, rfl⟩, hz⟩

/-- Whether a piece is a vertex at a shaded gap. -/
theorem Piece.touch_eq_one_iff {k : S.Piece} {i : ℕ} {g : ℕ → Bool} : k.touch i g = 1 ↔
    (∃ v, k = .vertex v) ∧ ∃ r, i ≤ r ∧ r ≤ i + k.cod.length ∧ g r = true := by
  cases k with
  | vertex v =>
    simp only [touch, Bool.toNat_eq_one, decide_eq_true_eq, vertex.injEq, exists_eq', true_and, cod]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨i + r, by omega, by omega, h⟩,
      fun ⟨r, hr, hr', h⟩ => ⟨r - i, by omega, by rwa [Nat.add_sub_cancel' hr]⟩⟩
  | cup => simp [touch]
  | cap => simp [touch]

/-- A piece counts at most once. -/
theorem Piece.touch_le_one (k : S.Piece) (i : ℕ) (g : ℕ → Bool) : k.touch i g ≤ 1 := by
  cases k with
  | vertex v => exact Bool.toNat_le _
  | cup => exact Nat.zero_le _
  | cap => exact Nat.zero_le _

/-- A face has the colour of each of its gaps when the outer gaps are not coloured. -/
theorem apply_eq_true_of_colour {W : WebDrawing.Numbers} {g : ℕ → ℕ → Bool} (hg : W.IsColouring g)
    (h₀ : ∀ i, g 0 i = false) {L i L' i' : ℕ} (hL : L ≤ W.length) (hL' : L' ≤ W.length)
    (h : g L i = true) (h' : W.colour (W.face (W.gap L i)) L' i' = true) : g L' i' = true := by
  have hle {L i : ℕ} (hL : L ≤ W.length) (h : g L i = true) : i ≤ W.width L := by
    by_contra hi
    have := hg.apply_width_add hL (i - W.width L)
    rw [Nat.add_sub_cancel' (by omega), h, h₀] at this
    exact absurd this (by simp)
  obtain ⟨hF, hF'⟩ := hg.subset_regions isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn (WebDrawing.Numbers.gap_mem hL i))
    (WebDrawing.Numbers.mem_regions_iff.2 ⟨L, hL, i, hle hL h, h,
      WebDrawing.Numbers.gap_mem_region L i⟩)
  have key : g L' (min i' (W.width L')) = true := by
    by_contra hne
    exact Set.disjoint_left.1 hF' (WebDrawing.Numbers.colour_eq_true_iff.1 h')
      (WebDrawing.Numbers.mem_regions_iff.2 ⟨L', hL', _, min_le_right _ _, hne,
        WebDrawing.Numbers.gap_mem_region L' _⟩)
  rcases le_or_gt i' (W.width L') with hi | hi
  · rwa [min_eq_left hi] at key
  · rw [min_eq_right hi.le] at key
    have := hg.apply_width_add hL' 0
    rw [Nat.add_zero, key, h₀] at this
    exact absurd this (by simp)

/-- **Shadings and faces.** The shadings of a web which do not reach its ends have at least the
weight `m` exactly when each internal face of the drawing has. -/
theorem forall_shaded_iff_sum (m : ℕ) :
    (∀ n p, Shaded τ (slicesOf d.1) (fun _ => false) (fun _ => false) n p → p → m ≤ n) ↔
      ∀ p ∈ {z : ℂ | z.im ≤ 0} \ drawing d.1,
        Disjoint (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) {z | z.im = 0} →
          m ≤ ∑ j : Fin (slicesOf d.1).length, τ (slicesOf d.1)[j].1 ((numbers d).colour
            (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) (j + 1))
              (slicesOf d.1)[j].2 := by
  have hlen : (slicesOf d.1).length = (numbers d).length := List.length_map ..
  rw [drawing_eq]
  constructor
  · intro h p hp hF
    obtain ⟨h₀, h₁, ⟨L, hL, i, hi⟩, -⟩ := WebDrawing.Numbers.colour_face hp hF
    have hg := (isColouring_iff d).1 (WebDrawing.Numbers.isColouring_face (W := numbers d) (p := p))
    exact h _ _ (shaded_iff_exists.2 ⟨(numbers d).colour ((numbers d).face p),
      funext h₀, funext fun i => hlen ▸ h₁ i, hg, rfl, Iff.rfl⟩) ⟨L, hlen ▸ hL, i, hi⟩
  · intro h n p hs hp
    obtain ⟨g, h₀, h₁, hg, rfl, hp'⟩ := shaded_iff_exists.1 hs
    obtain ⟨L, hL, i, hi⟩ := hp'.1 hp
    have hg := (isColouring_iff d).2 hg
    obtain ⟨hout, hF, -⟩ := hg.face (fun i => congrFun h₀ i) (fun i => congrFun (hlen ▸ h₁) i)
      (hlen ▸ hL) hi
    exact (h _ hout hF).trans (Finset.sum_le_sum fun j _ => IsWeight.mono fun i' =>
      apply_eq_true_of_colour hg (fun i => congrFun h₀ i) (hlen ▸ hL) (hlen ▸ j.2) hi)

/-- The number of vertices on the boundary of an internal face. -/
theorem encard_nodes_eq {p : ℂ} (hp : p ∈ (numbers d).outside)
    (hF : Disjoint ((numbers d).face p) {z | z.im = 0}) :
    (nodes d.1 ∩ closure ((numbers d).face p)).encard =
      (∑ j : Fin (slicesOf d.1).length, (slicesOf d.1)[j].2.touch (slicesOf d.1)[j].1
        ((numbers d).colour ((numbers d).face p) (j + 1)) : ℕ) := by
  have hlen : (slicesOf d.1).length = (numbers d).length := List.length_map ..
  obtain ⟨h₀, h₁, ⟨L, hL, i, hi⟩, hcl⟩ := WebDrawing.Numbers.colour_face hp hF
  have hg := WebDrawing.Numbers.isColouring_face (W := numbers d) (p := p)
  obtain ⟨J, hJ, e⟩ := exists_nodes_eq d ((numbers d).face p)
  have key (j : Fin (slicesOf d.1).length) : (slicesOf d.1)[j].2.touch (slicesOf d.1)[j].1
      ((numbers d).colour ((numbers d).face p) (j + 1)) = if j ∈ J then 1 else 0 := by
    obtain ⟨x, hx, e⟩ := getElem_slicesOf j
    split_ifs with hj
    · obtain ⟨⟨v, hv⟩, hj⟩ := (hJ j).1 hj
      refine Piece.touch_eq_one_iff.2 ⟨⟨v, hv⟩, ?_⟩
      have hface := WebDrawing.Numbers.face_eq (WebDrawing.Numbers.colour_eq_true_iff.1 hi)
      rw [hface] at hj
      have hc := ((isColouring_iff d).1 hg j).1
      rcases (hg.face h₀ h₁ hL (i := min i ((numbers d).width L)) (by
        rw [← hi]
        simp [WebDrawing.Numbers.colour])).2.2 j (hlen ▸ j.2) hj with
        ⟨r, hr, hr', hgr⟩ | ⟨r, hr, hr', hgr⟩
      · have hv' : x.2.1 = .vertex v := by rw [← hv, e]
        simp only [numbers, hx, Option.elim_some, hv', Piece.dom, List.length_nil,
          Nat.add_zero] at hr hr'
        simp only [e] at hc ⊢
        obtain rfl := le_antisymm hr' hr
        exact ⟨_, le_rfl, Nat.le_add_right .., (hc _ le_rfl).trans hgr⟩
      · simp only [numbers, hx, Option.elim_some] at hr hr'
        simp only [e]
        exact ⟨r, hr, hr', hgr⟩
    · by_contra hne
      obtain ⟨hv, r, hr, hr', hg⟩ := Piece.touch_eq_one_iff.1
        (le_antisymm (Piece.touch_le_one ..) (Nat.one_le_iff_ne_zero.2 hne))
      simp only [e] at hr hr'
      exact hj ((hJ j).2 ⟨hv, hcl j (hlen ▸ j.2) r (by simpa [numbers, hx] using hr)
        (by simpa [numbers, hx] using hr') hg⟩)
  rw [e, Finset.sum_congr rfl fun j _ => key j]
  simp

/-- **Shadings and faces.** The shadings of a web which do not reach its ends have at least `m`
vertices exactly when each internal face of the drawing has at least `m` vertices on its
boundary. -/
theorem forall_shaded_iff (m : ℕ) :
    (∀ n p, Shaded Piece.touch (slicesOf d.1) (fun _ => false) (fun _ => false) n p → p → m ≤ n) ↔
      ∀ p ∈ {z : ℂ | z.im ≤ 0} \ drawing d.1,
        Disjoint (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) {z | z.im = 0} →
          m ≤ (nodes d.1 ∩
            closure (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p)).encard := by
  rw [forall_shaded_iff_sum, drawing_eq]
  exact forall₂_congr fun p hp => forall_congr' fun hF =>
    Nat.cast_le.symm.trans (iff_of_eq (congrArg _ (encard_nodes_eq d hp hF).symm))

end Skein.PlanarWebSignature
