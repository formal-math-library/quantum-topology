import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.FaceFlows
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Passes
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Erasing a bigon

A bigon is given by two opposite ends `X`, `Y`: the edge at the end after `X` leads to `Y` and the
one at the end after `Y` leads to `X`. Erasing it keeps flat labels when the faces at its two free
corners differ, and it keeps pairings that fit. It never raises the complexity and lowers it when
the faces at the two free corners agree.
-/

noncomputable section

open Function

namespace Canon.PairedPoints

variable {P : Type*} (G : PairedPoints P) (τ : Equiv.Perm P)

lemma turn_opposite {s : P × Bool} (h : G.mate s.1 ≠ s.1) :
    G.turn (s.1, !s.2) = ((G.turn s).1, !(G.turn s).2) := by
  rw [← G.turn_turn_of_ne h, G.turn_turn_of_ne (s := G.turn s)]
  rwa [turn_fst, mate_ne_iff]

lemma edgeEnd_snd (s : P × Bool) : (edgeEnd τ s).2 = !s.2 := by
  obtain ⟨q, _ | _⟩ := s <;> simp

lemma endLabel_edgeEnd {Γ : Type*} [Group Γ] (ℓ : P → Γ) (s : P × Bool) :
    endLabel τ ℓ (edgeEnd τ s) = (endLabel τ ℓ s)⁻¹ := by
  obtain ⟨q, _ | _⟩ := s <;> simp [endLabel]

lemma edgeEnd_coverNext {Γ Ω : Type*} [Group Γ] [MulAction Γ Ω] (ℓ : P → Γ) (s : P × Bool)
    (ω : Ω) : edgeEnd (coverNext τ ℓ Ω) ((s.1, ω), s.2) =
      (((edgeEnd τ s).1, endLabel τ ℓ s • ω), (edgeEnd τ s).2) := by
  obtain ⟨q, _ | _⟩ := s <;> simp [endLabel]

/-- The ends `X` and `Y` are opposite corners of a bigon. -/
structure IsBigonFace (X Y : P × Bool) : Prop where
  mate_left : G.mate X.1 ≠ X.1
  mate_right : G.mate Y.1 ≠ Y.1
  ne_left : Y.1 ≠ X.1
  ne_right : Y.1 ≠ G.mate X.1
  edge_left : edgeEnd τ (G.turn X) = Y
  edge_right : edgeEnd τ (G.turn Y) = X

/-- The four visits of the crossings of a bigon. -/
def IsBigonPoint (X Y : P × Bool) (q : P) : Prop :=
  q = X.1 ∨ q = G.mate X.1 ∨ q = Y.1 ∨ q = G.mate Y.1

lemma eraseBigon_point (X Y : P × Bool) (q : P) :
    ¬ G.IsBigonPoint X Y (G.mate q) ↔ ¬ G.IsBigonPoint X Y q :=
  not_congr <| by
    have hm : ∀ a, G.mate q = G.mate a ↔ q = a := fun a =>
      ⟨fun e => by simpa [G.mate_mate] using congrArg G.mate e, congrArg _⟩
    have hm' : ∀ a, G.mate q = a ↔ q = G.mate a := fun a => by
      rw [← hm, G.mate_mate]
    simp only [IsBigonPoint, hm, hm']
    tauto

open Classical in
/-- The diagram with the two crossings of a bigon erased. -/
def eraseBigon (X Y : P × Bool) : PairedPoints P :=
  G.keep (fun q => ¬ G.IsBigonPoint X Y q) (G.eraseBigon_point X Y)

lemma eraseBigon_comm (X Y : P × Bool) : G.eraseBigon X Y = G.eraseBigon Y X := by
  ext q : 2
  · have : G.IsBigonPoint X Y q ↔ G.IsBigonPoint Y X q := by simp only [IsBigonPoint]; tauto
    by_cases e : G.IsBigonPoint X Y q <;> simp [eraseBigon, e, ← this]
  · rfl
  · rfl

/-- The sum of the deficits of the two visits that follow the corners of a bigon. -/
def bigonDefect (X Y : P × Bool) : (P →₀ ℚ) →ₗ[ℚ] ℚ :=
  deficit τ (G.mate X.1) + deficit τ Y.1

namespace IsBigonFace

variable {G τ} {X Y : P × Bool} (h : G.IsBigonFace τ X Y)

include h

lemma symm : G.IsBigonFace τ Y X :=
  { mate_left := h.mate_right
    mate_right := h.mate_left
    ne_left := h.ne_left.symm
    ne_right := fun e => h.ne_right (by rw [e, G.mate_mate])
    edge_left := h.edge_right
    edge_right := h.edge_left }

lemma points : X.1 ≠ G.mate X.1 ∧ X.1 ≠ Y.1 ∧ X.1 ≠ G.mate Y.1 ∧ G.mate X.1 ≠ Y.1 ∧
    G.mate X.1 ≠ G.mate Y.1 ∧ Y.1 ≠ G.mate Y.1 :=
  ⟨Ne.symm h.mate_left, h.ne_left.symm, h.symm.ne_right, h.ne_right.symm,
    fun e => h.ne_left (by simpa [G.mate_mate] using (congrArg G.mate e).symm),
    Ne.symm h.mate_right⟩

lemma edge_left' : edgeEnd τ Y = G.turn X := by
  conv_lhs => rw [← h.edge_left]
  rw [edgeEnd_edgeEnd]

lemma face_left : G.face τ (G.turn X) = G.turn Y := by rw [face_apply, h.edge_left]

lemma face_opposite : G.face τ Y = (X.1, !X.2) := by
  rw [face_apply, h.edge_left', G.turn_turn_of_ne h.mate_left]

lemma flips_eq : G.flips Y.1 = G.flips X.1 := by
  have h₁ := congrArg Prod.snd h.edge_left
  have h₂ := congrArg Prod.snd h.edge_right
  simp only [edgeEnd_snd, turn, h.mate_left, h.mate_right, if_false] at h₁ h₂
  revert h₁ h₂
  cases X.2 <;> cases Y.2 <;> cases G.flips X.1 <;> cases G.flips Y.1 <;> simp

/-- The ends at the four visits. -/
lemma slot_cases {r : P × Bool} (hr : G.IsBigonPoint X Y r.1) :
    (r = X ∨ r = G.turn X ∨ r = (X.1, !X.2) ∨ r = G.turn (X.1, !X.2)) ∨
      r = Y ∨ r = G.turn Y ∨ r = (Y.1, !Y.2) ∨ r = G.turn (Y.1, !Y.2) := by
  have key : ∀ Z : P × Bool, G.mate Z.1 ≠ Z.1 → (r.1 = Z.1 ∨ r.1 = G.mate Z.1) →
      r = Z ∨ r = G.turn Z ∨ r = (Z.1, !Z.2) ∨ r = G.turn (Z.1, !Z.2) := by
    rintro ⟨z, o⟩ hz e
    obtain ⟨x, o'⟩ := r
    simp only at hz e
    simp only [turn, hz, if_false, Prod.mk.injEq]
    cases o <;> cases o' <;> cases G.flips z <;> rcases e with rfl | rfl <;> simp
  rcases hr with e | e | e | e
  · exact Or.inl (key X h.mate_left (Or.inl e))
  · exact Or.inl (key X h.mate_left (Or.inr e))
  · exact Or.inr (key Y h.mate_right (Or.inl e))
  · exact Or.inr (key Y h.mate_right (Or.inr e))

lemma mate_ne_of_point {q : P} (hq : G.IsBigonPoint X Y q) : G.mate q ≠ q := by
  rcases hq with rfl | rfl | rfl | rfl
  exacts [h.mate_left, (G.mate_ne_iff).2 h.mate_left, h.mate_right,
    (G.mate_ne_iff).2 h.mate_right]

lemma erase_face (s : P × Bool) :
    (¬ G.IsBigonPoint X Y (edgeEnd τ s).1 → (G.eraseBigon X Y).face τ s = G.face τ s) ∧
      (G.IsBigonPoint X Y (edgeEnd τ s).1 →
        (G.eraseBigon X Y).face τ s = G.turn (G.face τ s)) := by
  classical
  have := G.keep_face τ (p := fun q => ¬ G.IsBigonPoint X Y q)
    (hp := fun q => (G.eraseBigon_point X Y q))
    (fun q hq => h.mate_ne_of_point (not_not.1 hq)) s
  constructor <;> intro hs
  · exact this.trans (if_pos hs)
  · exact this.trans (if_neg (not_not.2 hs))

/-- Steps along the faces into the corners of a bigon and of the erased bigon. -/
lemma erase_face_corners :
    (G.eraseBigon X Y).face τ (G.turn Y) = (X.1, !X.2) ∧
    (G.eraseBigon X Y).face τ Y = G.turn (X.1, !X.2) ∧
    (G.eraseBigon X Y).face τ (edgeEnd τ (X.1, !X.2)) = X ∧
    (G.eraseBigon X Y).face τ (edgeEnd τ (G.turn (X.1, !X.2))) = G.turn X := by
  have hX := h.mate_left
  have h4 := G.turn_four hX
  rw [G.turn_turn_of_ne hX] at h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(h.erase_face _).2 (by rw [h.edge_right]; exact Or.inl rfl), face_apply, h.edge_right,
      G.turn_turn_of_ne hX]
  · rw [(h.erase_face _).2 (by rw [h.edge_left']; exact Or.inr (Or.inl (G.turn_fst X))),
      h.face_opposite]
  · rw [(h.erase_face _).2 (by rw [edgeEnd_edgeEnd]; exact Or.inl rfl), face_apply,
      edgeEnd_edgeEnd]
    exact h4
  · rw [(h.erase_face _).2 (by rw [edgeEnd_edgeEnd, turn_fst]; exact Or.inr (Or.inl rfl)),
      face_apply, edgeEnd_edgeEnd, h4]

/-- An end whose edge does not lead to the bigon, and the end after it, are not corners. -/
lemma not_corner {s : P × Bool} (hs : ¬ G.IsBigonPoint X Y (edgeEnd τ s).1) :
    (s ≠ X ∧ s ≠ Y ∧ s ≠ G.turn X ∧ s ≠ G.turn Y) ∧
      ¬ G.IsBigonPoint X Y (G.face τ s).1 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun e => hs ?_⟩
  · rintro rfl
    exact hs (by rw [h.symm.edge_left', turn_fst]; exact Or.inr (Or.inr (Or.inr rfl)))
  · rintro rfl
    exact hs (by rw [h.edge_left', turn_fst]; exact Or.inr (Or.inl rfl))
  · rintro rfl
    exact hs (by rw [h.edge_left]; exact Or.inr (Or.inr (Or.inl rfl)))
  · rintro rfl
    exact hs (by rw [h.edge_right]; exact Or.inl rfl)
  · rw [face_apply, turn_fst] at e
    have := (G.eraseBigon_point X Y (edgeEnd τ s).1).2
    tauto

omit h in
lemma ne_of_point {Z r : P × Bool} (hZ : G.IsBigonPoint X Y Z.1)
    (hr : ¬ G.IsBigonPoint X Y r.1) : r ≠ Z := fun e => hr (e ▸ hZ)

/-- The ends beyond the corners lead away from the bigon's own edges. -/
lemma outer_ne :
    (∀ r ∈ [(X.1, !X.2), G.turn (X.1, !X.2)],
      r ≠ X ∧ r ≠ Y ∧ r ≠ G.turn X ∧ r ≠ G.turn Y) ∧
    ∀ r ∈ [(X.1, !X.2), G.turn (X.1, !X.2)],
      edgeEnd τ r ≠ X ∧ edgeEnd τ r ≠ Y ∧ edgeEnd τ r ≠ G.turn X ∧ edgeEnd τ r ≠ G.turn Y := by
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := h.points
  have h₁ : ∀ r ∈ [(X.1, !X.2), G.turn (X.1, !X.2)],
      r ≠ X ∧ r ≠ Y ∧ r ≠ G.turn X ∧ r ≠ G.turn Y := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp [Prod.ext_iff, turn_fst, x₁, x₂, x₃]
    · rw [G.turn_opposite h.mate_left]
      simp [Prod.ext_iff, turn_fst, x₁.symm, x₄, x₅]
  refine ⟨h₁, fun r hr => ?_⟩
  obtain ⟨a, b, c, d⟩ := h₁ r hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h.edge_right]; exact fun e => d ((edgeEnd τ).injective e)
  · rw [← h.edge_left]; exact fun e => c ((edgeEnd τ).injective e)
  · rw [← h.edge_left']; exact fun e => b ((edgeEnd τ).injective e)
  · rw [← h.symm.edge_left']; exact fun e => a ((edgeEnd τ).injective e)

section Labels

variable {Γ : Type*} [Group Γ] {ℓ : P → Γ}

lemma endLabel_corner (hY : endLabel τ ℓ (G.turn Y) = 1) : endLabel τ ℓ X = 1 := by
  rw [← h.edge_right, endLabel_edgeEnd, hY, inv_one]

/-- With flat labels the two sides of the bigon get label one in some gauge. -/
theorem exists_gauge (hflat : G.IsFlat τ ℓ) : ∃ g : P → Γ, (∀ p, g (G.mate p) = g p) ∧
    endLabel τ (gaugeLabel τ ℓ g) (G.turn X) = 1 ∧
    endLabel τ (gaugeLabel τ ℓ g) (G.turn Y) = 1 := by
  classical
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := h.points
  obtain ⟨k, hk⟩ := hflat
  set L := endLabel τ ℓ (G.turn X)
  have hL : L * endLabel τ ℓ (G.turn Y) = 1 := by
    have h₁ := hk (G.turn X)
    have h₂ := hk (G.turn Y)
    rw [h.face_left] at h₁
    rw [h.symm.face_left] at h₂
    rw [h₁, ← mul_assoc] at h₂
    exact mul_eq_one_comm.1 (right_eq_mul.1 h₂)
  refine ⟨fun q => if q = X.1 ∨ q = G.mate X.1 then L else 1, fun q => ?_, ?_, ?_⟩
  · refine if_congr ?_ rfl rfl
    constructor <;> rintro (e | e)
    · exact Or.inr (by rw [← e, G.mate_mate])
    · exact Or.inl (by simpa [G.mate_mate] using congrArg G.mate e)
    · exact Or.inr (by rw [e])
    · exact Or.inl (by rw [e, G.mate_mate])
  · rw [endLabel_gaugeLabel, h.edge_left, turn_fst]
    simp [x₂.symm, x₄.symm, L]
  · rw [endLabel_gaugeLabel, h.edge_right, turn_fst]
    simpa [x₃.symm, x₅.symm] using hL

/-- The two sides of an erased bigon get label one in some gauge. -/
theorem exists_gauge_erase : ∃ g : P → Γ, (∀ p, g ((G.eraseBigon X Y).mate p) = g p) ∧
    endLabel τ (gaugeLabel τ ℓ g) (G.turn X) = 1 ∧
    endLabel τ (gaugeLabel τ ℓ g) (G.turn Y) = 1 := by
  classical
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := h.points
  refine ⟨fun q => if q = G.mate X.1 then endLabel τ ℓ (G.turn X)
    else if q = X.1 then (endLabel τ ℓ (G.turn Y))⁻¹ else 1, fun q => ?_, ?_, ?_⟩
  · by_cases hq : G.IsBigonPoint X Y q
    · simp [eraseBigon, hq]
    · have hm : ¬ G.IsBigonPoint X Y (G.mate q) := (G.eraseBigon_point X Y q).2 hq
      simp only [eraseBigon, keep_mate, hq, not_false_eq_true, if_true]
      simp only [IsBigonPoint, not_or] at hq hm
      simp [hq, hm]
  · rw [endLabel_gaugeLabel, h.edge_left, turn_fst]
    simp [x₂.symm, x₄.symm]
  · rw [endLabel_gaugeLabel, h.edge_right, turn_fst]
    simp [x₁, x₃.symm, x₅.symm]

/-- Erasing keeps flat labels when the faces at the two free corners differ. -/
theorem isFlat_erase (hX : endLabel τ ℓ (G.turn X) = 1) (hY : endLabel τ ℓ (G.turn Y) = 1)
    (hne : ¬ (G.face τ).SameCycle (G.turn (X.1, !X.2)) (G.turn (Y.1, !Y.2)))
    (hflat : G.IsFlat τ ℓ) : (G.eraseBigon X Y).IsFlat τ ℓ := by
  classical
  obtain ⟨k, hk⟩ := hflat
  set X₃ := G.turn (X.1, !X.2)
  set Y₃ := G.turn (Y.1, !Y.2)
  let k₁ : P × Bool → Γ := fun s =>
    if (G.face τ).SameCycle Y₃ s then k s * ((k Y₃)⁻¹ * k X₃) else k s
  have hk₁ : ∀ s, k₁ (G.face τ s) = endLabel τ ℓ s * k₁ s := fun s => by
    simp only [k₁, Equiv.Perm.sameCycle_apply_right, hk]
    split <;> simp [mul_assoc]
  have hρ : k₁ Y₃ = k₁ X₃ := by
    simp only [k₁, if_pos (Equiv.Perm.SameCycle.refl _ Y₃), if_neg fun e : (G.face τ).SameCycle Y₃ X₃ => hne e.symm,
      mul_inv_cancel_left]
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := h.points
  let k' : P × Bool → Γ := fun s => if s = X ∨ s = Y then k₁ X₃
    else if s = G.turn X then k₁ X else if s = G.turn Y then k₁ Y else k₁ s
  have hsame : ∀ r, r ≠ X ∧ r ≠ Y ∧ r ≠ G.turn X ∧ r ≠ G.turn Y → k' r = k₁ r :=
    fun r ⟨a, b, c, d⟩ => by simp [k', a, b, c, d]
  have v₁ : k' X = k₁ X₃ ∧ k' Y = k₁ X₃ := by simp [k']
  have v₂ : k' (G.turn X) = k₁ X ∧ k' (G.turn Y) = k₁ Y := by
    constructor <;>
      simp [k', Prod.ext_iff, turn_fst, x₁.symm, x₃.symm, x₄, x₅.symm, x₆.symm]
  have half : ∀ A B : P × Bool, G.IsBigonFace τ A B → endLabel τ ℓ (G.turn B) = 1 →
      endLabel τ ℓ B = 1 →
      (∀ r, r ≠ A ∧ r ≠ B ∧ r ≠ G.turn A ∧ r ≠ G.turn B → k' r = k₁ r) →
      k' A = k₁ (G.turn (A.1, !A.2)) → k' B = k₁ (G.turn (A.1, !A.2)) →
      k' (G.turn A) = k₁ A → k' (G.turn B) = k₁ B →
      ∀ s, (edgeEnd τ s = A ∨ edgeEnd τ s = G.turn A ∨ edgeEnd τ s = (A.1, !A.2) ∨
        edgeEnd τ s = G.turn (A.1, !A.2)) →
        k' ((G.eraseBigon A B).face τ s) = endLabel τ ℓ s * k' s := by
    intro A B hAB l₁ l₂ hs eA eB eA' eB' s hcase
    obtain ⟨c₁, c₂, c₃, c₄⟩ := hAB.erase_face_corners
    obtain ⟨o₁, o₂⟩ := hAB.outer_ne
    rcases hcase with e | e | e | e
    · obtain rfl : s = G.turn B := (edgeEnd τ).injective (e.trans hAB.edge_right.symm)
      rw [c₁, hs _ (o₁ _ (by simp)), ← hAB.face_opposite, hk₁, l₁, l₂, eB', one_mul]
    · obtain rfl : s = B := (edgeEnd τ).injective (e.trans hAB.edge_left'.symm)
      rw [c₂, hs _ (o₁ _ (by simp)), l₂, eB, one_mul]
    · obtain rfl : s = edgeEnd τ (A.1, !A.2) := by rw [← e, edgeEnd_edgeEnd]
      rw [c₃, hs _ (o₂ _ (by simp)), eA, ← hk₁, face_apply, edgeEnd_edgeEnd]
    · obtain rfl : s = edgeEnd τ (G.turn (A.1, !A.2)) := by rw [← e, edgeEnd_edgeEnd]
      rw [c₄, hs _ (o₂ _ (by simp)), eA', ← hk₁, face_apply, edgeEnd_edgeEnd]
      have := G.turn_four hAB.mate_left
      rw [G.turn_turn_of_ne hAB.mate_left] at this
      rw [this]
  have hsymm : G.eraseBigon Y X = G.eraseBigon X Y := G.eraseBigon_comm Y X
  refine ⟨k', fun s => ?_⟩
  by_cases hs : G.IsBigonPoint X Y (edgeEnd τ s).1
  · rcases h.slot_cases hs with hc | hc
    · exact half X Y h hY (h.symm.endLabel_corner hX) hsame v₁.1 v₁.2 v₂.1 v₂.2 s hc
    · rw [← hsymm]
      exact half Y X h.symm hX (h.endLabel_corner hY)
        (fun r ⟨a, b, c, d⟩ => hsame r ⟨b, a, d, c⟩) (v₁.2.trans hρ.symm) (v₁.1.trans hρ.symm)
        v₂.2 v₂.1 s hc
  · obtain ⟨h₁, h₂⟩ := h.not_corner hs
    rw [(h.erase_face s).1 hs, hsame _ h₁, ← hk₁]
    refine hsame _ ⟨?_, ?_, ?_, ?_⟩ <;> refine ne_of_point ?_ h₂
    exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl (G.turn_fst X)),
      Or.inr (Or.inr (Or.inr (G.turn_fst Y)))]

/-- In some gauge of the erased diagram, flat labels are flat for the diagram with the bigon. -/
theorem exists_isFlat_of_erase (hX : endLabel τ ℓ (G.turn X) = 1)
    (hY : endLabel τ ℓ (G.turn Y) = 1) (hflat : (G.eraseBigon X Y).IsFlat τ ℓ) :
    ∃ g : P → Γ, (∀ p, g ((G.eraseBigon X Y).mate p) = g p) ∧
      endLabel τ (gaugeLabel τ ℓ g) (G.turn X) = 1 ∧
      endLabel τ (gaugeLabel τ ℓ g) (G.turn Y) = 1 ∧ G.IsFlat τ (gaugeLabel τ ℓ g) := by
  classical
  obtain ⟨k, hk⟩ := hflat
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := h.points
  set c := k Y * (k X)⁻¹
  set g : P → Γ := fun q => if q = X.1 ∨ q = G.mate Y.1 then c else 1
  set ℓ' := gaugeLabel τ ℓ g
  have hg : ∀ p, g ((G.eraseBigon X Y).mate p) = g p := fun q => by
    by_cases hq : G.IsBigonPoint X Y q
    · simp [eraseBigon, hq]
    · have hm : ¬ G.IsBigonPoint X Y (G.mate q) := (G.eraseBigon_point X Y q).2 hq
      simp only [eraseBigon, keep_mate, hq, not_false_eq_true, if_true]
      simp only [IsBigonPoint, not_or] at hq hm
      simp [g, hq, hm]
  have hX' : endLabel τ ℓ' (G.turn X) = 1 := by
    rw [endLabel_gaugeLabel, h.edge_left, turn_fst, hX]
    simp [g, x₁.symm, x₂.symm, x₅, x₆]
  have hY' : endLabel τ ℓ' (G.turn Y) = 1 := by
    rw [endLabel_gaugeLabel, h.edge_right, turn_fst, hY]
    simp [g]
  let k'' : P × Bool → Γ := fun s => g s.1 * k s
  have hk'' : ∀ s, k'' ((G.eraseBigon X Y).face τ s) = endLabel τ ℓ' s * k'' s := fun s => by
    have : g ((G.eraseBigon X Y).face τ s).1 = g (edgeEnd τ s).1 := by
      rw [face_apply, turn_fst, hg]
    simp only [k'', this, hk, ℓ', endLabel_gaugeLabel, mul_assoc, inv_mul_cancel_left]
  have heq : k'' X = k'' Y := by simp [k'', g, c, x₂.symm, x₆]
  let k' : P × Bool → Γ := fun s => if s = G.turn X ∨ s = G.turn Y then 1
    else if s = X then k'' (G.turn X) else if s = Y then k'' (G.turn Y) else k'' s
  have hsame : ∀ r, r ≠ X ∧ r ≠ Y ∧ r ≠ G.turn X ∧ r ≠ G.turn Y → k' r = k'' r :=
    fun r ⟨a, b, c, d⟩ => by simp [k', a, b, c, d]
  have v₁ : k' (G.turn X) = 1 ∧ k' (G.turn Y) = 1 := by simp [k']
  have v₂ : k' X = k'' (G.turn X) ∧ k' Y = k'' (G.turn Y) := by
    constructor <;>
      simp [k', Prod.ext_iff, turn_fst, x₁, x₂.symm, x₃, x₄.symm, x₆]
  have half : ∀ A B : P × Bool, G.IsBigonFace τ A B → G.eraseBigon A B = G.eraseBigon X Y →
      endLabel τ ℓ' (G.turn B) = 1 → endLabel τ ℓ' B = 1 →
      (∀ r, r ≠ A ∧ r ≠ B ∧ r ≠ G.turn A ∧ r ≠ G.turn B → k' r = k'' r) →
      k' (G.turn A) = 1 → k' (G.turn B) = 1 → k' A = k'' (G.turn A) → k' B = k'' (G.turn B) →
      k'' A = k'' B →
      ∀ s, (edgeEnd τ s = A ∨ edgeEnd τ s = G.turn A ∨ edgeEnd τ s = (A.1, !A.2) ∨
        edgeEnd τ s = G.turn (A.1, !A.2)) → k' (G.face τ s) = endLabel τ ℓ' s * k' s := by
    intro A B hAB hE l₁ l₂ hs eA' eB' eA eB hAB' s hcase
    obtain ⟨c₁, c₂, c₃, c₄⟩ := hAB.erase_face_corners
    rw [hE] at c₁ c₂ c₃ c₄
    obtain ⟨o₁, o₂⟩ := hAB.outer_ne
    rcases hcase with e | e | e | e
    · obtain rfl : s = G.turn B := (edgeEnd τ).injective (e.trans hAB.edge_right.symm)
      rw [hAB.symm.face_left, eA', l₁, eB', one_mul]
    · obtain rfl : s = B := (edgeEnd τ).injective (e.trans hAB.edge_left'.symm)
      rw [hAB.face_opposite, hs _ (o₁ _ (by simp)), eB, ← c₁, hk'', l₁, l₂]
    · obtain rfl : s = edgeEnd τ (A.1, !A.2) := by rw [← e, edgeEnd_edgeEnd]
      have := hk'' (edgeEnd τ (A.1, !A.2))
      rw [face_apply, edgeEnd_edgeEnd, hs _ (o₁ _ (by simp)), hs _ (o₂ _ (by simp)), ← c₂, hk'',
        l₂, one_mul, ← hAB', ← this, c₃]
    · obtain rfl : s = edgeEnd τ (G.turn (A.1, !A.2)) := by rw [← e, edgeEnd_edgeEnd]
      have := hk'' (edgeEnd τ (G.turn (A.1, !A.2)))
      rw [c₄] at this
      have h4 := G.turn_four hAB.mate_left
      rw [G.turn_turn_of_ne hAB.mate_left] at h4
      rw [face_apply, edgeEnd_edgeEnd, h4, eA, hs _ (o₂ _ (by simp)), ← this]
  refine ⟨g, hg, hX', hY', k', fun s => ?_⟩
  by_cases hs : G.IsBigonPoint X Y (edgeEnd τ s).1
  · rcases h.slot_cases hs with hc | hc
    · exact half X Y h rfl hY' (h.symm.endLabel_corner hX') hsame v₁.1 v₁.2 v₂.1 v₂.2 heq s hc
    · exact half Y X h.symm (G.eraseBigon_comm Y X) hX' (h.endLabel_corner hY')
        (fun r ⟨a, b, c, d⟩ => hsame r ⟨b, a, d, c⟩) v₁.2 v₁.1 v₂.2 v₂.1 heq.symm s hc
  · obtain ⟨h₁, h₂⟩ := h.not_corner hs
    rw [hsame _ h₁, ← hk'', (h.erase_face s).1 hs]
    refine hsame _ ⟨?_, ?_, ?_, ?_⟩ <;> refine ne_of_point ?_ h₂
    exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl (G.turn_fst X)),
      Or.inr (Or.inr (Or.inr (G.turn_fst Y)))]

end Labels

end IsBigonFace

end Canon.PairedPoints
