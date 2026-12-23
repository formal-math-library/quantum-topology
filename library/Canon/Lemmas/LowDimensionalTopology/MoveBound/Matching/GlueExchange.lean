/-
A surface in which one piece is exchanged for a copy of another.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Glue
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags

/-!
# Exchanging pieces

A second surface is built from a copy of one piece of a surface and what another piece leaves.
Then its Euler characteristic is that of the surface with the second piece's taken away and the
first one's added, and it is connected when the first piece is and the surface is.

## Main definitions

* `LowDimensionalTopology.Matching.IsPieceExchange`: the second surface.

## Main results

* `LowDimensionalTopology.Matching.IsPiece.interior_of_circle`: a piece keeps away from boundary points.
* `LowDimensionalTopology.Matching.IsPieceExchange.eulerChar_add`, `IsPieceExchange.isConnected`.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces NormalSurfaces.Knottedness
open NormalSurfaces.FlagMove

variable {Φ Ψ : Type*} {r₀ r₁ r₂ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ}

/-- **A piece has no point in the boundary.** -/
theorem IsPiece.interior_of_circle {h₂ : ∀ φ, r₂ (r₂ φ) = φ} {K : Set Φ}
    (h : IsPiece r₀ r₁ r₂ h₂ K) {φ : Φ} (hφ : φ ∈ K) {ψ : Φ} (hψ : circleSetoid r₁ r₂ φ ψ) :
    r₂ ψ ≠ ψ := by
  by_cases hf : ∃ u, circleSetoid r₁ r₂ φ u ∧ u ∈ K ∧ r₂ u ∉ K
  · obtain ⟨u, hu, huK, hu'⟩ := hf
    exact h.frontier_interior u huK hu' ψ (Setoid.trans' _ (Setoid.symm' _ hu) hψ)
  push Not at hf
  have hle : circleSetoid r₁ r₂ ≤ Setoid.ker fun u => circleSetoid r₁ r₂ φ u ∧ u ∈ K := by
    refine circleSetoid_le (fun u => propext ⟨fun e => ⟨?_, (h.mem₁ u).2 e.2⟩,
      fun e => ⟨?_, (h.mem₁ u).1 e.2⟩⟩) fun u => propext ⟨fun e => ⟨?_, hf u e.1 e.2⟩,
      fun e => ⟨?_, ?_⟩⟩
    · exact Setoid.trans' _ e.1 (circleSetoid_left r₁ r₂ u)
    · exact Setoid.trans' _ e.1 (Setoid.symm' _ (circleSetoid_left r₁ r₂ u))
    · exact Setoid.trans' _ e.1 (circleSetoid_right r₁ r₂ u)
    · exact Setoid.trans' _ e.1 (Setoid.symm' _ (circleSetoid_right r₁ r₂ u))
    · simpa only [h₂] using hf _ e.1 e.2
  have e : (circleSetoid r₁ r₂ φ φ ∧ φ ∈ K) = (circleSetoid r₁ r₂ φ ψ ∧ ψ ∈ K) := hle hψ
  exact h.interior ψ (e ▸ ⟨Setoid.refl' _ _, hφ⟩ : circleSetoid r₁ r₂ φ ψ ∧ ψ ∈ K).2

/-- The second surface: a copy of `A` and what `B` leaves, meeting along their frontiers. -/
structure IsPieceExchange (r₀ r₁ r₂ : Perm Φ) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) (A B : Set Φ)
    (s₀ s₁ s₂ : Perm Ψ) (E : A ⊕ (Bᶜ : Set Φ) ≃ Ψ) : Prop where
  /-- The copied piece. -/
  pieceA : IsPiece r₀ r₁ r₂ h₂ A
  /-- The piece that is left out. -/
  pieceB : IsPiece r₀ r₁ r₂ h₂ B
  /-- The copy keeps ends. -/
  copy₀ : ∀ x y : A, y.1 = r₀ x.1 → s₀ (E (.inl x)) = E (.inl y)
  /-- The copy keeps sides. -/
  copy₁ : ∀ x y : A, y.1 = r₁ x.1 → s₁ (E (.inl x)) = E (.inl y)
  /-- The copy keeps polygons inside. -/
  copy₂ : ∀ x y : A, y.1 = r₂ x.1 → s₂ (E (.inl x)) = E (.inl y)
  /-- The rest keeps ends. -/
  rest₀ : ∀ x y : (Bᶜ : Set Φ), y.1 = r₀ x.1 → s₀ (E (.inr x)) = E (.inr y)
  /-- The rest keeps sides. -/
  rest₁ : ∀ x y : (Bᶜ : Set Φ), y.1 = r₁ x.1 → s₁ (E (.inr x)) = E (.inr y)
  /-- The rest keeps polygons inside. -/
  rest₂ : ∀ x y : (Bᶜ : Set Φ), y.1 = r₂ x.1 → s₂ (E (.inr x)) = E (.inr y)
  /-- Across the frontier of the copy is the rest. -/
  across_copy : ∀ x : A, r₂ x.1 ∉ A → ∃ y, s₂ (E (.inl x)) = E (.inr y)
  /-- Across the frontier of the rest is the copy. -/
  across_rest : ∀ x : (Bᶜ : Set Φ), r₂ x.1 ∈ B → ∃ y, s₂ (E (.inr x)) = E (.inl y)
  /-- The copy keeps away from the boundary. -/
  copy_interior : ∀ (x : A) ψ, circleSetoid s₁ s₂ (E (.inl x)) ψ → s₂ ψ ≠ ψ
  /-- Frontier flags of the copy at one point come from one point. -/
  copy_simple : ∀ x y : A, r₂ x.1 ∉ A → r₂ y.1 ∉ A →
    circleSetoid s₁ s₂ (E (.inl x)) (E (.inl y)) → circleSetoid r₁ r₂ x.1 y.1

namespace IsPieceExchange

variable {h₂ : ∀ φ, r₂ (r₂ φ) = φ} {A B : Set Φ} {E : A ⊕ (Bᶜ : Set Φ) ≃ Ψ}
  (h : IsPieceExchange r₀ r₁ r₂ h₂ A B s₀ s₁ s₂ E) (hs : IsBorderedSurface s₀ s₁ s₂)
include h

/-- The copy as a set of flags. -/
def copySet (_ : IsPieceExchange r₀ r₁ r₂ h₂ A B s₀ s₁ s₂ E) : Set Ψ :=
  Set.range fun x : A => E (.inl x)

/-- The copy, told apart. -/
theorem inl_mem (x : A) : E (.inl x) ∈ h.copySet := ⟨x, rfl⟩

/-- The rest, told apart. -/
theorem inr_notMem (y : (Bᶜ : Set Φ)) : E (.inr y) ∉ h.copySet := fun ⟨_, e⟩ =>
  Sum.inl_ne_inr (E.injective e)

omit h in
/-- Every flag is in the copy or in the rest. -/
theorem inl_or_inr (E : A ⊕ (Bᶜ : Set Φ) ≃ Ψ) (ψ : Ψ) :
    (∃ x, ψ = E (.inl x)) ∨ ∃ y, ψ = E (.inr y) := by
  obtain ⟨x | y, rfl⟩ := E.surjective ψ
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨y, rfl⟩

/-- The cut change of the polygon on the copy. -/
theorem cut_inl (x : A) :
    cutPerm s₂ hs.invol₂ h.copySet (E (.inl x)) =
      E (.inl ⟨cutPerm r₂ h₂ A x.1, (cutPerm_mem_iff h₂ x.1).2 x.2⟩) := by
  by_cases hx : r₂ x.1 ∈ A
  · have e := h.copy₂ x ⟨r₂ x.1, hx⟩ rfl
    rw [cutPerm_of_same hs.invol₂ (iff_of_true (h.inl_mem x) (e ▸ h.inl_mem _)), e]
    simp [cutPerm_of_same h₂ (iff_of_true x.2 hx)]
  · obtain ⟨y, e⟩ := h.across_copy x hx
    rw [cutPerm_of_not_same hs.invol₂ fun i => h.inr_notMem y (e ▸ i.1 (h.inl_mem x))]
    simp [cutPerm_of_not_same h₂ fun i => hx (i.1 x.2)]

/-- The cut change of the polygon on the rest. -/
theorem cut_inr (x : (Bᶜ : Set Φ)) :
    cutPerm s₂ hs.invol₂ h.copySet (E (.inr x)) =
      E (.inr ⟨cutPerm r₂ h₂ B x.1, fun e => x.2 ((cutPerm_mem_iff h₂ x.1).1 e)⟩) := by
  by_cases hx : r₂ x.1 ∈ B
  · obtain ⟨y, e⟩ := h.across_rest x hx
    rw [cutPerm_of_not_same hs.invol₂ fun i => h.inr_notMem x (i.2 (e ▸ h.inl_mem y))]
    simp [cutPerm_of_not_same h₂ fun i => x.2 (i.2 hx)]
  · have e := h.rest₂ x ⟨r₂ x.1, hx⟩ rfl
    rw [cutPerm_of_same hs.invol₂ (iff_of_false (h.inr_notMem x) (e ▸ h.inr_notMem _)), e]
    simp [cutPerm_of_same h₂ (iff_of_false x.2 hx)]

/-- **The copy is a piece.** -/
theorem isPiece : IsPiece s₀ s₁ s₂ hs.invol₂ h.copySet where
  mem₀ ψ := by
    rcases inl_or_inr E ψ with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [h.copy₀ x ⟨r₀ x.1, (h.pieceA.mem₀ _).2 x.2⟩ rfl]
      exact iff_of_true (h.inl_mem _) (h.inl_mem _)
    · rw [h.rest₀ y ⟨r₀ y.1, fun e => y.2 ((h.pieceB.mem₀ _).1 e)⟩ rfl]
      exact iff_of_false (h.inr_notMem _) (h.inr_notMem _)
  mem₁ ψ := by
    rcases inl_or_inr E ψ with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [h.copy₁ x ⟨r₁ x.1, (h.pieceA.mem₁ _).2 x.2⟩ rfl]
      exact iff_of_true (h.inl_mem _) (h.inl_mem _)
    · rw [h.rest₁ y ⟨r₁ y.1, fun e => y.2 ((h.pieceB.mem₁ _).1 e)⟩ rfl]
      exact iff_of_false (h.inr_notMem _) (h.inr_notMem _)
  interior := by
    rintro _ ⟨x, rfl⟩
    exact h.copy_interior x _ (Setoid.refl' _ _)
  frontier_interior := by
    rintro _ ⟨x, rfl⟩ -
    exact h.copy_interior x
  simple := by
    rintro _ ⟨x, rfl⟩ hx _ ⟨y, rfl⟩ hy e
    have hx' : r₂ x.1 ∉ A := fun i => hx (h.copy₂ x ⟨_, i⟩ rfl ▸ h.inl_mem _)
    have hy' : r₂ y.1 ∉ A := fun i => hy (h.copy₂ y ⟨_, i⟩ rfl ▸ h.inl_mem _)
    have hc := h.pieceA.simple x.1 x.2 hx' y.1 y.2 hy' (h.copy_simple x y hx' hy' e)
    have hsub : circleSetoid (r₁.subtypePerm h.pieceA.mem₁)
        ((cutPerm r₂ h₂ A).subtypePerm (cutPerm_mem_iff h₂)) x y := by
      rw [circleSetoid_subtypePerm]; exact hc
    exact circleSetoid_map (fun z : A => E (.inl z)) (fun z => (h.copy₁ z _ rfl).symm)
      (fun z => (h.cut_inl hs z).symm) hsub

/-- The copy is a copy. -/
noncomputable def copyEquiv : A ≃ h.copySet :=
  Equiv.ofInjective (fun x : A => E (.inl x)) fun _ _ e => Sum.inl_injective (E.injective e)

/-- The rest is the rest. -/
noncomputable def restEquiv : (Bᶜ : Set Φ) ≃ (h.copySetᶜ : Set Ψ) :=
  Equiv.ofBijective (fun y => ⟨E (.inr y), h.inr_notMem y⟩)
    ⟨fun _ _ e => Sum.inr_injective (E.injective (congrArg Subtype.val e)), fun ⟨ψ, hψ⟩ => by
      rcases inl_or_inr E ψ with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact absurd (h.inl_mem x) hψ
      · exact ⟨y, rfl⟩⟩

/-- **The Euler characteristic after the exchange.** -/
theorem eulerChar_add [Finite Φ] [Finite Ψ] (hr : IsBorderedSurface r₀ r₁ r₂)
    (hs : IsBorderedSurface s₀ s₁ s₂) :
    eulerChar s₀ s₁ s₂ +
        eulerChar (r₀.subtypePerm h.pieceB.mem₀) (r₁.subtypePerm h.pieceB.mem₁)
          ((cutPerm r₂ h₂ B).subtypePerm (cutPerm_mem_iff h₂)) =
      eulerChar r₀ r₁ r₂ +
        eulerChar (r₀.subtypePerm h.pieceA.mem₀) (r₁.subtypePerm h.pieceA.mem₁)
          ((cutPerm r₂ h₂ A).subtypePerm (cutPerm_mem_iff h₂)) := by
  rw [(h.isPiece hs).eulerChar_eq_add hs, h.pieceB.eulerChar_eq_add hr]
  have hm₀ : ∀ x : A, s₀ (E (.inl x)) = E (.inl ⟨r₀ x.1, (h.pieceA.mem₀ _).2 x.2⟩) := fun x =>
    h.copy₀ x _ rfl
  have hm₁ : ∀ x : A, s₁ (E (.inl x)) = E (.inl ⟨r₁ x.1, (h.pieceA.mem₁ _).2 x.2⟩) := fun x =>
    h.copy₁ x _ rfl
  have hn₀ : ∀ x : (Bᶜ : Set Φ),
      s₀ (E (.inr x)) = E (.inr ⟨r₀ x.1, fun e => x.2 ((h.pieceB.mem₀ _).1 e)⟩) := fun x =>
    h.rest₀ x _ rfl
  have hn₁ : ∀ x : (Bᶜ : Set Φ),
      s₁ (E (.inr x)) = E (.inr ⟨r₁ x.1, fun e => x.2 ((h.pieceB.mem₁ _).1 e)⟩) := fun x =>
    h.rest₁ x _ rfl
  let c₀ := s₀.subtypePerm (h.isPiece hs).mem₀
  let c₁ := s₁.subtypePerm (h.isPiece hs).mem₁
  let c₂ := (cutPerm s₂ hs.invol₂ h.copySet).subtypePerm
    (cutPerm_mem_iff (K := h.copySet) hs.invol₂)
  let d₀ := s₀.subtypePerm (apply_mem_compl_iff (h.isPiece hs).mem₀)
  let d₁ := s₁.subtypePerm (apply_mem_compl_iff (h.isPiece hs).mem₁)
  let d₂ := (cutPerm s₂ hs.invol₂ h.copySet).subtypePerm
    (apply_mem_compl_iff (cutPerm_mem_iff (K := h.copySet) hs.invol₂))
  let a₀ := r₀.subtypePerm h.pieceA.mem₀
  let a₁ := r₁.subtypePerm h.pieceA.mem₁
  let a₂ := (cutPerm r₂ h₂ A).subtypePerm (cutPerm_mem_iff (K := A) h₂)
  let b₀ := r₀.subtypePerm (apply_mem_compl_iff h.pieceB.mem₀)
  let b₁ := r₁.subtypePerm (apply_mem_compl_iff h.pieceB.mem₁)
  let b₂ := (cutPerm r₂ h₂ B).subtypePerm (apply_mem_compl_iff (cutPerm_mem_iff (K := B) h₂))
  have p₀ : ∀ x, h.copyEquiv (a₀ x) = c₀ (h.copyEquiv x) := fun x => Subtype.ext (hm₀ x).symm
  have p₁ : ∀ x, h.copyEquiv (a₁ x) = c₁ (h.copyEquiv x) := fun x => Subtype.ext (hm₁ x).symm
  have p₂ : ∀ x, h.copyEquiv (a₂ x) = c₂ (h.copyEquiv x) := fun x =>
    Subtype.ext (h.cut_inl hs x).symm
  have q₀ : ∀ x, h.restEquiv (b₀ x) = d₀ (h.restEquiv x) := fun x => Subtype.ext (hn₀ x).symm
  have q₁ : ∀ x, h.restEquiv (b₁ x) = d₁ (h.restEquiv x) := fun x => Subtype.ext (hn₁ x).symm
  have q₂ : ∀ x, h.restEquiv (b₂ x) = d₂ (h.restEquiv x) := fun x =>
    Subtype.ext (h.cut_inr hs x).symm
  simp only [eulerChar]
  rw [show numCircles c₁ c₂ = numCircles a₁ a₂ from (numCircles_congr h.copyEquiv p₁ p₂).symm,
    show numCircles c₀ c₂ = numCircles a₀ a₂ from (numCircles_congr h.copyEquiv p₀ p₂).symm,
    show numCircles c₀ c₁ = numCircles a₀ a₁ from (numCircles_congr h.copyEquiv p₀ p₁).symm,
    show numCircles d₁ d₂ = numCircles b₁ b₂ from (numCircles_congr h.restEquiv q₁ q₂).symm,
    show numCircles d₀ d₂ = numCircles b₀ b₂ from (numCircles_congr h.restEquiv q₀ q₂).symm,
    show numCircles d₀ d₁ = numCircles b₀ b₁ from (numCircles_congr h.restEquiv q₀ q₁).symm]
  ring

/-- **The surface after the exchange is connected.** -/
theorem isConnected (hc : IsConnected r₀ r₁ r₂)
    (hA : IsConnected (r₀.subtypePerm h.pieceA.mem₀) (r₁.subtypePerm h.pieceA.mem₁)
      ((cutPerm r₂ h₂ A).subtypePerm (cutPerm_mem_iff h₂)))
    (hmeet : ∃ φ ∈ A, r₂ φ ∉ A) :
    IsConnected s₀ s₁ s₂ := by
  classical
  set T := flagSetoid s₀ s₁ s₂
  obtain ⟨φ₀, hφ₀, hφ₀'⟩ := hmeet
  set a : A := ⟨φ₀, hφ₀⟩
  -- the copy is one class
  have hcopy : ∀ x : A, T (E (.inl a)) (E (.inl x)) := fun x => by
    refine (flagSetoid_le (r := T.comap fun z : A => E (.inl z)) (fun z => ?_) (fun z => ?_)
      fun z => ?_) (hA a x) <;> rw [Setoid.comap_rel]
    · have := flagSetoid_apply₀ s₀ s₁ s₂ (E (.inl z))
      rwa [h.copy₀ z ⟨r₀ z.1, (h.pieceA.mem₀ _).2 z.2⟩ rfl] at this
    · have := flagSetoid_apply₁ s₀ s₁ s₂ (E (.inl z))
      rwa [h.copy₁ z ⟨r₁ z.1, (h.pieceA.mem₁ _).2 z.2⟩ rfl] at this
    · by_cases hz : r₂ z.1 ∈ A
      · have := flagSetoid_apply₂ s₀ s₁ s₂ (E (.inl z))
        rw [h.copy₂ z ⟨r₂ z.1, hz⟩ rfl] at this
        simpa [cutPerm_of_same h₂ (iff_of_true z.2 hz)] using this
      · have e : ((cutPerm r₂ h₂ A).subtypePerm (cutPerm_mem_iff h₂)) z = z :=
          Subtype.ext (cutPerm_of_not_same h₂ fun i => hz (i.1 z.2))
        rw [e]
  -- every flag of the first surface has a class in the second
  let f : Φ → Quotient T := fun φ =>
    if hφ : φ ∈ B then Quotient.mk T (E (.inl a)) else Quotient.mk T (E (.inr ⟨φ, hφ⟩))
  have hf : flagSetoid r₀ r₁ r₂ ≤ Setoid.ker f := by
    refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) fun φ => ?_ <;> show f φ = f _
    · by_cases hφ : φ ∈ B
      · simp [f, hφ, (h.pieceB.mem₀ φ).2 hφ]
      · have hφ' : r₀ φ ∉ B := fun e => hφ ((h.pieceB.mem₀ φ).1 e)
        simp only [f, dif_neg hφ, dif_neg hφ']
        refine Quotient.sound ?_
        rw [← h.rest₀ ⟨φ, hφ⟩ ⟨r₀ φ, hφ'⟩ rfl]
        exact flagSetoid_apply₀ _ _ _ _
    · by_cases hφ : φ ∈ B
      · simp [f, hφ, (h.pieceB.mem₁ φ).2 hφ]
      · have hφ' : r₁ φ ∉ B := fun e => hφ ((h.pieceB.mem₁ φ).1 e)
        simp only [f, dif_neg hφ, dif_neg hφ']
        refine Quotient.sound ?_
        rw [← h.rest₁ ⟨φ, hφ⟩ ⟨r₁ φ, hφ'⟩ rfl]
        exact flagSetoid_apply₁ _ _ _ _
    · have cross : ∀ (ψ : Φ) (hψ : ψ ∉ B), r₂ ψ ∈ B → T (E (.inr ⟨ψ, hψ⟩)) (E (.inl a)) :=
        fun ψ hψ hψ' => by
        obtain ⟨y, e⟩ := h.across_rest ⟨ψ, hψ⟩ hψ'
        have := flagSetoid_apply₂ s₀ s₁ s₂ (E (.inr ⟨ψ, hψ⟩))
        rw [e] at this
        exact Setoid.trans' _ this (Setoid.symm' _ (hcopy y))
      by_cases hφ : φ ∈ B <;> by_cases hφ' : r₂ φ ∈ B
      · simp [f, hφ, hφ']
      · simp only [f, dif_pos hφ, dif_neg hφ']
        exact Quotient.sound (Setoid.symm' _ (cross _ hφ' (by rwa [h₂])))
      · simp only [f, dif_pos hφ', dif_neg hφ]
        exact Quotient.sound (cross _ hφ hφ')
      · simp only [f, dif_neg hφ, dif_neg hφ']
        refine Quotient.sound ?_
        rw [← h.rest₂ ⟨φ, hφ⟩ ⟨r₂ φ, hφ'⟩ rfl]
        exact flagSetoid_apply₂ _ _ _ _
  obtain ⟨b, hb⟩ := h.across_copy a hφ₀'
  have hab : T (E (.inl a)) (E (.inr b)) := hb ▸ flagSetoid_apply₂ s₀ s₁ s₂ _
  have all : ∀ ψ, T (E (.inr b)) ψ := by
    intro ψ
    rcases inl_or_inr E ψ with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Setoid.trans' _ (Setoid.symm' _ hab) (hcopy x)
    · have : f b.1 = f y.1 := hf (hc b.1 y.1)
      simp only [f, dif_neg b.2, dif_neg y.2] at this
      exact Quotient.exact this
  exact fun u v => Setoid.trans' _ (Setoid.symm' _ (all u)) (all v)

end IsPieceExchange

end LowDimensionalTopology.Matching
