import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.InnerPart
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity

/-!
# Moves of the inner part of a marked code

The inner part of a planar marked code is a planar tangle code, and it is determined up to
isomorphism by the directions at its boundary points. A move at inner crossings of a code with
inner part induces a move of tangle codes.
-/

noncomputable section

namespace Canon

open Finset Sum

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b}

/-- A code on which every cycle of edges modulo two is the boundary of a set of faces is planar. -/
theorem isPlanar_of_forall_exists_faceFunction
    (h : ∀ g : D.Place → ZMod 2, (∀ x, g (D.edge x) = g x) → (∀ c, ∑ s, g (inl (c, s)) = 0) →
      ∑ i, g (inr i) = 0 →
      ∃ F : D.Place → ZMod 2,
        (∀ x, F (D.turn x) = F x + g x) ∧ ∀ x, F (D.edge x) = F x + g x) : D.IsPlanar := by
  classical
  have hV : 2 * Fintype.card D.SurfaceVertex =
      2 * D.numCrossings + if b = 0 then 0 else 2 := by
    rcases Nat.eq_zero_or_pos b with h | h
    · have : IsEmpty (PLift (0 < b)) := ⟨fun p => by have := p.down; omega⟩
      simp [h]
    · have : Unique (PLift (0 < b)) := { default := ⟨h⟩, uniq := fun ⟨_⟩ => rfl }
      simp [h.ne', Fintype.card_sum]
      omega
  have hfib : ∀ x y, D.vertexOf x = D.vertexOf y → generatedSetoid D.edge D.turn x y := by
    have step : ∀ x, generatedSetoid D.edge D.turn x (D.turn x) := fun x =>
      .rel _ _ (Or.inr rfl)
    rintro (⟨c, s⟩ | i) (⟨c', s'⟩ | j) hxy <;> simp [vertexOf] at hxy
    · obtain rfl := hxy
      have key : ∀ k : Fin 4, generatedSetoid D.edge D.turn (inl (c, s)) (inl (c, s + k)) := by
        have e : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 1 + 1 ∨ k = 1 + 1 + 1 := by decide
        intro k
        rcases e k with rfl | rfl | rfl | rfl
        · rw [add_zero]
        · exact step _
        · rw [← add_assoc]
          exact .trans _ _ _ (step _) (step _)
        · rw [← add_assoc, ← add_assoc]
          exact .trans _ _ _ (.trans _ _ _ (step _) (step _)) (step _)
      have := key (s' - s)
      rwa [add_sub_cancel] at this
    · have key : ∀ k (hk : k < b),
          generatedSetoid D.edge D.turn (inr ⟨k, hk⟩) (inr ⟨0, by omega⟩) := by
        intro k hk
        induction k with
        | zero => exact .refl _
        | succ k ih =>
          refine .trans _ _ _ (.rel _ _ (Or.inr ?_)) (ih (by omega))
          simp only [turn, Sum.inr.injEq, Fin.ext_iff]
          rw [show k + 1 + (b - 1) = k + b by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact .trans _ _ _ (key i i.isLt) (.symm _ _ (key j j.isLt))
  have hEuler := SurfaceMap.euler_of_forall_exists_potential D.edge_edge D.edge_ne D.turn_injective
    D.vertexOf_surjective D.vertexOf_turn hfib fun g hg hsum => by
      refine h g hg (fun c => ?_) ?_
      · rw [← hsum (inl c), Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp [vertexOf]
      · rcases Nat.eq_zero_or_pos b with hb | hb
        · subst hb
          simp
        · rw [← hsum (inr ⟨hb⟩), Finset.sum_filter, Fintype.sum_sum_type]
          simp [vertexOf]
  have hφ : Function.Injective fun x => D.turn (D.edge x) :=
    D.turn_injective.comp D.edge.injective
  rw [IsPlanar, numFaces, numClassesUnder_eq_card_quotient hφ Function.injective_id,
    numClassesUnder_eq_card_quotient D.edge.injective D.turn_injective]
  rw [hV, card_place] at hEuler
  have : generatedSetoid (D.turn ∘ D.edge) id = generatedSetoid (fun x => D.turn (D.edge x)) id :=
    rfl
  rw [this] at hEuler
  omega

end UnorientedVirtualTangleDiagram

namespace MarkedCode

variable {b : ℕ} {X Y : MarkedCode (TangleMark b)}

/-- The data by which a tangle code is the inner part of a marked code. -/
structure IsPlacement (X : MarkedCode (TangleMark b)) (D : VirtualTangleDiagram b)
    (ι : Fin D.numCrossings → Fin X.diagram.numCrossings)
    (σ : Fin b → Fin X.diagram.numCrossings) : Prop where
  injective : Function.Injective ι
  inner : ∀ c, X.mark c = .inner ↔ c ∈ Set.range ι
  seam : ∀ c i, X.mark c = .seam i ↔ c = σ i
  isPositive : ∀ c, X.diagram.isPositive (ι c) = D.isPositive c
  edge : ∀ x, X.diagram.edge (X.innerPlace D ι σ x) = X.innerPlace D ι σ (D.edge x)
  rim : ∀ i j : Fin b, D.turn (inr i) = inr j →
    X.diagram.edge (σ i, seamSlot (D.isInward i) + 1) = (σ j, seamSlot (D.isInward j) + 3)
  numFreeCircles : D.numFreeCircles + (if b = 0 then 1 else 0) = X.diagram.numFreeCircles

theorem isInnerPart_iff {D : VirtualTangleDiagram b} :
    X.IsInnerPart D ↔ ∃ ι σ, X.IsPlacement D ι σ :=
  ⟨fun ⟨ι, σ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ⟨ι, σ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨ι, σ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ⟨ι, σ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

namespace IsPlacement

variable {D : VirtualTangleDiagram b} {ι : Fin D.numCrossings → Fin X.diagram.numCrossings}
  {σ : Fin b → Fin X.diagram.numCrossings}

theorem mark_seam (h : X.IsPlacement D ι σ) (i : Fin b) : X.mark (σ i) = .seam i :=
  (h.seam _ _).2 rfl

theorem mark_inner (h : X.IsPlacement D ι σ) (c : Fin D.numCrossings) :
    X.mark (ι c) = .inner :=
  (h.inner _).2 ⟨c, rfl⟩

theorem place_injective (h : X.IsPlacement D ι σ) :
    Function.Injective (X.innerPlace D ι σ) := by
  rintro (⟨c, s⟩ | i) (⟨c', s'⟩ | j) e <;>
    simp only [innerPlace, Sum.elim_inl, Sum.elim_inr, Prod.map, id, Prod.mk.injEq] at e
  · obtain ⟨e, rfl⟩ := e
    rw [h.injective e]
  · simpa [h.mark_inner, h.mark_seam] using congrArg X.mark e.1
  · simpa [h.mark_inner, h.mark_seam] using congrArg X.mark e.1
  · simpa [h.mark_seam] using congrArg X.mark e.1

theorem mem_range_iff (h : X.IsPlacement D ι σ) (x : Fin X.diagram.numCrossings × Fin 4) :
    x ∈ Set.range (X.innerPlace D ι σ) ↔
      X.mark x.1 = .inner ∨ ∃ i, x = (σ i, seamSlot (D.isInward i)) := by
  constructor
  · rintro ⟨⟨c, s⟩ | i, rfl⟩
    exacts [Or.inl (h.mark_inner c), Or.inr ⟨i, rfl⟩]
  · rintro (hx | ⟨i, rfl⟩)
    · obtain ⟨c, hc⟩ := (h.inner _).1 hx
      exact ⟨inl (c, x.2), Prod.ext hc rfl⟩
    · exact ⟨inr i, rfl⟩

theorem edge_mem_range (h : X.IsPlacement D ι σ) {x : Fin X.diagram.numCrossings × Fin 4}
    (hx : x ∈ Set.range (X.innerPlace D ι σ)) :
    X.diagram.edge x ∈ Set.range (X.innerPlace D ι σ) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨D.edge y, (h.edge y).symm⟩

/-- The slots outside the inner part: those of outer crossings, the outer sides of the seams and
the slots along the rim. -/
theorem cases_slot (h : X.IsPlacement D ι σ) (x : Fin X.diagram.numCrossings × Fin 4) :
    x ∈ Set.range (X.innerPlace D ι σ) ∨ X.mark x.1 = .outer ∨
      ∃ i k, x = (σ i, seamSlot (D.isInward i) + k) ∧ k ≠ 0 := by
  cases hm : X.mark x.1 with
  | inner => exact Or.inl ((h.mem_range_iff x).2 (Or.inl hm))
  | outer => exact Or.inr (Or.inl rfl)
  | seam i =>
    have hi := (h.seam _ _).1 hm
    by_cases hk : x.2 - seamSlot (D.isInward i) = 0
    · exact Or.inl ((h.mem_range_iff x).2 (Or.inr ⟨i, Prod.ext hi (sub_eq_zero.1 hk)⟩))
    · exact Or.inr (Or.inr ⟨i, _, Prod.ext hi (by simp), hk⟩)

theorem exists_turn_eq (D : UnorientedVirtualTangleDiagram b) (i : Fin b) :
    (∃ j, D.turn (inr i) = inr j) ∧ ∃ j, D.turn (inr j) = inr i := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  let f : Fin b → Fin b := fun k => ⟨(k + (b - 1)) % b, Nat.mod_lt _ k.pos⟩
  have hf : Function.Injective f := fun k l e =>
    Sum.inr_injective (D.turn_injective (show D.turn (inr k) = D.turn (inr l) from congrArg inr e))
  obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.1 hf i
  exact ⟨j, congrArg inr hj⟩

/-- The inner part of a planar code is planar. -/
theorem isPlanar (h : X.IsPlacement D ι σ) (hX : X.diagram.IsPlanar) : D.IsPlanar := by
  classical
  refine UnorientedVirtualTangleDiagram.isPlanar_of_forall_exists_faceFunction fun g hg hcross hrim => ?_
  set φ := X.innerPlace D ι σ with hφ
  let S : ℕ → ZMod 2 := fun k => ∑ i ∈ univ.filter (fun i : Fin b => k ≤ i), g (inr i)
  have hS : ∀ i : Fin b, S i = g (inr i) + S (i + 1) := by
    intro i
    show ∑ k ∈ univ.filter (fun k : Fin b => (i : ℕ) ≤ k), g (inr k) = _
    rw [← Finset.add_sum_erase _ _ (show i ∈ univ.filter fun k : Fin b => (i : ℕ) ≤ k by simp)]
    congr 1
    refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
    simp [Fin.ext_iff]
    omega
  have hS₀ : S 0 = 0 := by simpa [S] using hrim
  have hSb : S b = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have := k.isLt
    simp only [Finset.mem_filter] at hk
    omega
  let G : Fin X.diagram.numCrossings × Fin 4 → ZMod 2 := fun x =>
    match X.mark x.1 with
    | .inner => Function.extend φ g 0 x
    | .outer => 0
    | .seam i => ![g (inr i), S i, 0, S (i + 1)] (x.2 - seamSlot (D.isInward i))
  have Gseam : ∀ i k, G (σ i, seamSlot (D.isInward i) + k) =
      ![g (inr i), S i, 0, S (i + 1)] k := fun i k => by
    simp only [G, h.mark_seam, add_sub_cancel_left]
  have Gplace : ∀ y, G (φ y) = g y := by
    rintro (⟨c, s⟩ | i)
    · show (match X.mark (ι c) with
        | .inner => Function.extend φ g 0 (φ (inl (c, s))) | .outer => 0
        | .seam i => ![g (inr i), S i, 0, S (i + 1)] (s - seamSlot (D.isInward i))) = _
      rw [h.mark_inner]
      exact h.place_injective.extend_apply g 0 _
    · simpa [φ, innerPlace] using Gseam i 0
  have Grim : ∀ i j, D.turn (inr i) = inr j →
      G (σ i, seamSlot (D.isInward i) + 1) = G (σ j, seamSlot (D.isInward j) + 3) := by
    intro i j hij
    rw [Gseam, Gseam]
    show S i = S (j + 1)
    simp only [UnorientedVirtualTangleDiagram.turn, Sum.inr.injEq, Fin.ext_iff] at hij
    have := i.isLt
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [hi, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hij
      rw [hi, show (j : ℕ) + 1 = b by omega, hS₀, hSb]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hij
      rw [show (j : ℕ) + 1 = i by omega]
  have Gzero : ∀ x, x ∉ Set.range φ → (∀ i, x ≠ (σ i, seamSlot (D.isInward i) + 1)) →
      (∀ i, x ≠ (σ i, seamSlot (D.isInward i) + 3)) → G x = 0 := by
    intro x h₀ h₁ h₃
    rcases h.cases_slot x with hx | hx | ⟨i, k, rfl, hk⟩
    · exact absurd hx h₀
    · simp [G, hx]
    · have e : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
      rcases e k with rfl | rfl | rfl | rfl
      exacts [absurd rfl hk, absurd rfl (h₁ i), Gseam i 2, absurd rfl (h₃ i)]
  have hG : ∀ x, G (X.diagram.edge x) = G x := by
    have e₁ : ∀ i, ∃ j, X.diagram.edge (σ i, seamSlot (D.isInward i) + 1) =
        (σ j, seamSlot (D.isInward j) + 3) ∧ G (σ i, seamSlot (D.isInward i) + 1) =
        G (σ j, seamSlot (D.isInward j) + 3) := fun i =>
      let ⟨j, hj⟩ := (exists_turn_eq D.toUnorientedVirtualTangleDiagram i).1
      ⟨j, h.rim i j hj, Grim i j hj⟩
    have e₃ : ∀ i, ∃ j, X.diagram.edge (σ i, seamSlot (D.isInward i) + 3) =
        (σ j, seamSlot (D.isInward j) + 1) ∧ G (σ i, seamSlot (D.isInward i) + 3) =
        G (σ j, seamSlot (D.isInward j) + 1) := fun i =>
      let ⟨j, hj⟩ := (exists_turn_eq D.toUnorientedVirtualTangleDiagram i).2
      ⟨j, by rw [← h.rim j i hj, X.diagram.edge_edge], (Grim j i hj).symm⟩
    intro x
    by_cases h₀ : x ∈ Set.range φ
    · obtain ⟨y, rfl⟩ := h₀
      rw [h.edge, Gplace, Gplace, hg]
    by_cases h₁ : ∃ i, x = (σ i, seamSlot (D.isInward i) + 1)
    · obtain ⟨i, rfl⟩ := h₁
      obtain ⟨j, hj, hG⟩ := e₁ i
      rw [hj, hG]
    by_cases h₃ : ∃ i, x = (σ i, seamSlot (D.isInward i) + 3)
    · obtain ⟨i, rfl⟩ := h₃
      obtain ⟨j, hj, hG⟩ := e₃ i
      rw [hj, hG]
    simp only [not_exists] at h₁ h₃
    rw [Gzero x h₀ h₁ h₃]
    refine Gzero _ (fun hx => h₀ ?_) (fun i hi => ?_) fun i hi => ?_
    · simpa [X.diagram.edge_edge] using h.edge_mem_range hx
    · obtain ⟨j, hj, -⟩ := e₁ i
      exact h₃ j (by rw [← hj, ← hi, X.diagram.edge_edge])
    · obtain ⟨j, hj, -⟩ := e₃ i
      exact h₁ j (by rw [← hj, ← hi, X.diagram.edge_edge])
  have hGcross : ∀ c, ∑ s, G (c, s) = 0 := by
    intro c
    cases hm : X.mark c with
    | inner =>
      obtain ⟨d, rfl⟩ := (h.inner c).1 hm
      exact (Finset.sum_congr rfl fun s _ => Gplace (inl (d, s))).trans (hcross d)
    | outer => simp [G, hm]
    | seam i =>
      obtain rfl := (h.seam c i).1 hm
      rw [← Equiv.sum_comp (Equiv.addLeft (seamSlot (D.isInward i))) fun s => G (σ i, s)]
      simp only [Equiv.coe_addLeft, Gseam, Fin.sum_univ_four]
      show g (inr i) + S i + 0 + S (i + 1) = 0
      rw [hS i]
      have key : ∀ p q : ZMod 2, p + (p + q) + 0 + q = 0 := by decide
      exact key _ _
  obtain ⟨F, hturn, hedge⟩ := hX.exists_faceFunction hG hGcross
  refine ⟨F ∘ φ, fun y => ?_, fun y => ?_⟩
  · rcases y with ⟨c, s⟩ | i
    · show F (φ (inl (c, s + 1))) = _
      rw [show φ (inl (c, s + 1)) = X.diagram.turn (φ (inl (c, s))) from rfl, hturn, Gplace]
      rfl
    · obtain ⟨j, hj⟩ := (exists_turn_eq D.toUnorientedVirtualTangleDiagram i).1
      rw [hj]
      have hslot : ∀ a : Fin 4, a + 3 + 1 = a := by decide
      show F (σ j, seamSlot (D.isInward j)) = F (σ i, seamSlot (D.isInward i)) + g (inr i)
      have t₁ := hturn (σ j, seamSlot (D.isInward j) + 3)
      have t₂ := hedge (σ i, seamSlot (D.isInward i) + 1)
      have t₃ := hturn (σ i, seamSlot (D.isInward i))
      simp only [UnorientedDiagram.turn, hslot] at t₁ t₃
      rw [h.rim i j hj] at t₂
      rw [t₁, t₂, t₃, ← Grim i j hj, ← Gplace (inr i)]
      show _ + G (σ i, seamSlot (D.isInward i)) + _ + _ = _
      have key : ∀ p q r : ZMod 2, p + q + r + r = p + q := by decide
      exact key _ _ _
  · show F (φ (D.edge y)) = _
    rw [show φ (D.edge y) = X.diagram.edge (φ y) from (h.edge y).symm, hedge, Gplace]
    rfl

end IsPlacement

theorem IsInnerPart.isPlanar {D : VirtualTangleDiagram b} (h : X.IsInnerPart D)
    (hX : X.diagram.IsPlanar) : D.IsPlanar :=
  let ⟨_, _, h⟩ := isInnerPart_iff.1 h
  h.isPlanar hX

/-- Two inner parts with the same directions at the boundary are isomorphic. -/
theorem IsInnerPart.unique {D D' : VirtualTangleDiagram b} (h : X.IsInnerPart D)
    (h' : X.IsInnerPart D')
    (hin : D.isInward = D'.isInward) : D.IsIso D' := by
  obtain ⟨ι, σ, hp⟩ := isInnerPart_iff.1 h
  obtain ⟨ι', σ', hp'⟩ := isInnerPart_iff.1 h'
  obtain rfl : σ = σ' := funext fun i => (hp'.seam _ _).1 (hp.mark_seam i)
  choose e he using fun c => (hp'.inner _).1 (hp.mark_inner c)
  have he' : Function.Bijective e := by
    refine ⟨fun c d hcd => hp.injective (by rw [← he c, ← he d, hcd]), fun c' => ?_⟩
    obtain ⟨c, hc⟩ := (hp.inner _).1 (hp'.mark_inner c')
    exact ⟨c, hp'.injective ((he c).trans hc)⟩
  refine ⟨?_, hin, Equiv.ofBijective e he', fun c => ?_, fun x => ?_⟩
  · have := hp.numFreeCircles.trans hp'.numFreeCircles.symm
    omega
  · rw [← hp'.isPositive, ← hp.isPositive]
    exact congrArg X.diagram.isPositive (he c)
  · have hmap : ∀ y, X.innerPlace D' ι' σ (Sum.map (Prod.map e id) id y) =
        X.innerPlace D ι σ y := by
      rintro (⟨c, s⟩ | i) <;> simp [innerPlace, he, hin]
    refine hp'.place_injective ?_
    rw [← hp'.edge]
    exact (hmap _).trans ((hp.edge x).symm.trans (congrArg _ (hmap x)).symm)

/-- A marked code whose edges keep the inner crossings and one side of each seam to themselves,
with the seams following each other round the rim, has an inner part. -/
theorem exists_isPlacement (σ : Fin b → Fin Y.diagram.numCrossings) (inward : Fin b → Bool)
    (hseam : ∀ c i, Y.mark c = .seam i ↔ c = σ i)
    (hclosed : ∀ x, (Y.mark x.1 = .inner ∨ ∃ i, x = (σ i, seamSlot (inward i))) →
      Y.mark (Y.diagram.edge x).1 = .inner ∨
        ∃ i, Y.diagram.edge x = (σ i, seamSlot (inward i)))
    (hrim : ∀ i j : Fin b, ((i : ℕ) + (b - 1)) % b = j →
      Y.diagram.edge (σ i, seamSlot (inward i) + 1) = (σ j, seamSlot (inward j) + 3))
    (hfree : (if b = 0 then 1 else 0) ≤ Y.diagram.numFreeCircles) :
    ∃ (D : VirtualTangleDiagram b) (ι : Fin D.numCrossings → Fin Y.diagram.numCrossings),
      D.isInward = inward ∧ Y.IsPlacement D ι σ := by
  classical
  let C := {c : Fin Y.diagram.numCrossings // Y.mark c = .inner}
  let ι : Fin (Fintype.card C) → Fin Y.diagram.numCrossings :=
    fun k => ((Fintype.equivFin C).symm k).1
  have hinner : ∀ c, Y.mark c = .inner ↔ c ∈ Set.range ι := fun c =>
    ⟨fun hc => ⟨Fintype.equivFin C ⟨c, hc⟩, by simp [ι]⟩,
      fun ⟨k, hk⟩ => hk ▸ ((Fintype.equivFin C).symm k).2⟩
  let place : (Fin (Fintype.card C) × Fin 4) ⊕ Fin b → Fin Y.diagram.numCrossings × Fin 4 :=
    Sum.elim (Prod.map ι id) fun i => (σ i, seamSlot (inward i))
  let P : Fin Y.diagram.numCrossings × Fin 4 → Prop :=
    fun x => Y.mark x.1 = .inner ∨ ∃ i, x = (σ i, seamSlot (inward i))
  have hP : ∀ y, P (place y) := by
    rintro (⟨c, s⟩ | i)
    exacts [Or.inl ((hinner _).2 ⟨c, rfl⟩), Or.inr ⟨i, rfl⟩]
  have hbij : Function.Bijective fun y => (⟨place y, hP y⟩ : {x // P x}) := by
    refine ⟨fun y y' e => ?_, fun ⟨x, hx⟩ => ?_⟩
    · rcases y with ⟨c, s⟩ | i <;> rcases y' with ⟨c', s'⟩ | j <;>
        have e' := congrArg Subtype.val e <;>
        simp only [place, Sum.elim_inl, Sum.elim_inr, Prod.map, id, Prod.mk.injEq] at e'
      · obtain ⟨e', rfl⟩ := e'
        rw [(Fintype.equivFin C).symm.injective (Subtype.ext e')]
      · have := (hinner _).2 ⟨c, e'.1⟩
        simp [(hseam (σ j) j).2 rfl] at this
      · have := (hinner _).2 ⟨c', e'.1.symm⟩
        simp [(hseam (σ i) i).2 rfl] at this
      · simpa [(hseam (σ i) i).2 rfl, (hseam (σ j) j).2 rfl] using congrArg Y.mark e'.1
    · rcases hx with hx | ⟨i, rfl⟩
      · obtain ⟨k, hk⟩ := (hinner _).1 hx
        exact ⟨inl (k, x.2), Subtype.ext (Prod.ext hk rfl)⟩
      · exact ⟨inr i, rfl⟩
  let J := Equiv.ofBijective _ hbij
  let edge : Equiv.Perm ((Fin (Fintype.card C) × Fin 4) ⊕ Fin b) := J.symm.permCongr
    (Y.diagram.edge.subtypePerm fun x =>
      ⟨fun h => by simpa [Y.diagram.edge_edge] using hclosed _ h, hclosed x⟩)
  have hedge : ∀ y, Y.diagram.edge (place y) = place (edge y) := fun y => by
    have : J (edge y) = ⟨Y.diagram.edge (place y), hclosed _ (hP y)⟩ := by
      simp [edge, Equiv.permCongr_apply, J]
    exact (congrArg Subtype.val this).symm
  have hplace : Function.Injective place := fun y y' e => hbij.1 (Subtype.ext e)
  let D : VirtualTangleDiagram b :=
    { numCrossings := Fintype.card C
      numFreeCircles := Y.diagram.numFreeCircles - if b = 0 then 1 else 0
      edge := edge
      edge_edge := fun y => hplace (by rw [← hedge, ← hedge, Y.diagram.edge_edge])
      edge_ne := fun y e => Y.diagram.edge_ne (place y) (by rw [hedge, e])
      isPositive := fun k => Y.diagram.isPositive (ι k)
      isInward := inward
      edge_outgoing := fun y => by
        have key : ∀ z, Sum.elim (fun x => ![false, Y.diagram.isPositive (ι x.1), true,
            !Y.diagram.isPositive (ι x.1)] x.2) inward z = Y.diagram.isOutgoing (place z) := by
          rintro (⟨c, s⟩ | i)
          · rfl
          · show inward i = Y.diagram.isOutgoing (σ i, seamSlot (inward i))
            cases inward i <;> rfl
        rw [key, key, ← hedge]
        exact Y.diagram.edge_outgoing _ }
  refine ⟨D, ι, rfl, fun k l e => (Fintype.equivFin C).symm.injective (Subtype.ext e), hinner,
    hseam, fun _ => rfl, hedge, fun i j hij => hrim i j ?_, ?_⟩
  · simpa [UnorientedVirtualTangleDiagram.turn, Fin.ext_iff] using hij
  · show Y.diagram.numFreeCircles - _ + _ = _
    omega

namespace IsPlacement

variable {D : VirtualTangleDiagram b} {ι : Fin D.numCrossings → Fin X.diagram.numCrossings}
  {σ : Fin b → Fin X.diagram.numCrossings}

/-- Inner crossings are erased in a marked code only together with their erasure in its inner
part. -/
theorem exists_erasure (hp : X.IsPlacement D ι σ) {S : Finset (Fin X.diagram.numCrossings)}
    (hS : ∀ c ∈ S, X.mark c = .inner) {e : Fin Y.diagram.numCrossings → Fin X.diagram.numCrossings}
    (he : X.diagram.IsErasure S Y.diagram.toUnorientedDiagram e)
    (hsign : ∀ x, Y.diagram.isPositive x = X.diagram.isPositive (e x))
    (hmark : ∀ x, Y.mark x = X.mark (e x)) :
    ∃ (D' : VirtualTangleDiagram b) (eD : Fin D'.numCrossings → Fin D.numCrossings),
      Y.IsInnerPart D' ∧ D'.isInward = D.isInward ∧
        D.IsErasure (univ.filter fun c => ι c ∈ S) D'.toUnorientedVirtualTangleDiagram eD ∧
        ∀ x, D'.isPositive x = D.isPositive (eD x) := by
  classical
  set φ := X.innerPlace D ι σ
  have hσ : ∀ i, σ i ∉ S := fun i h => by simpa [hp.mark_seam] using hS _ h
  choose σ' hσ' using fun i => (he.mem_range (σ i)).2 (hσ i)
  have hψ := he.map_injective
  have hseam : ∀ c i, Y.mark c = .seam i ↔ c = σ' i := fun c i => by
    rw [hmark, hp.seam, ← hσ']
    exact he.injective.eq_iff
  have hside : ∀ x, Prod.map e id x ∈ Set.range φ ↔
      Y.mark x.1 = .inner ∨ ∃ i, x = (σ' i, seamSlot (D.isInward i)) := fun x => by
    rw [hp.mem_range_iff, hmark]
    refine or_congr Iff.rfl (exists_congr fun i => ?_)
    rw [← hσ' i, show ((e (σ' i), seamSlot (D.isInward i)) : Fin X.diagram.numCrossings × Fin 4) =
      Prod.map e id (σ' i, seamSlot (D.isInward i)) from rfl, hψ.eq_iff]
  have hedgeIff : ∀ x, X.diagram.edge x ∈ Set.range φ ↔ x ∈ Set.range φ := fun x =>
    ⟨fun h => by simpa [X.diagram.edge_edge] using hp.edge_mem_range h, hp.edge_mem_range⟩
  have hclosed : ∀ {x y}, X.diagram.throughSetoid S x y →
      (x ∈ Set.range φ ↔ y ∈ Set.range φ) := by
    intro x y hxy
    induction hxy with
    | rel x y r =>
      rcases r with rfl | rfl
      · exact (hedgeIff x).symm
      · unfold UnorientedDiagram.passThrough
        split_ifs with hx
        · simp [hp.mem_range_iff, UnorientedDiagram.opposite, hS _ hx, φ]
        · rfl
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  obtain ⟨D', ι', hin, hp'⟩ := exists_isPlacement (Y := Y) σ' D.isInward hseam
    (fun x hx => (hside _).1 ((hclosed (he.rel x)).1 ((hside x).2 hx)))
    (fun i j hij => he.edge_eq_of_edge (by
      have := hp.rim i j (by simp [UnorientedVirtualTangleDiagram.turn, hij])
      simpa [hσ'] using this))
    (by
      have h₁ := he.numFreeCircles_eq
      have h₂ := hp.numFreeCircles
      omega)
  have hmem : ∀ k, ∃ d, ι d = e (ι' k) := fun k =>
    (hp.inner _).1 ((hmark _).symm.trans (hp'.mark_inner k))
  choose eD heD using hmem
  set φ' := Y.innerPlace D' ι' σ'
  let κ : D'.Place → D.Place := Sum.map (Prod.map eD id) id
  have hκ : ∀ u, φ (κ u) = Prod.map e id (φ' u) := by
    rintro (⟨k, s⟩ | i) <;> simp [φ, φ', κ, innerPlace, heD, hσ', hin]
  have hκi : Function.Injective κ := fun u v e' =>
    hp'.place_injective (hψ (by rw [← hκ, ← hκ, e']))
  have heDi : Function.Injective eD := fun k l h =>
    hp'.injective (he.injective (by rw [← heD, ← heD, h]))
  have hrange : ∀ c, c ∈ Set.range eD ↔ c ∉ univ.filter fun c => ι c ∈ S := by
    intro c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      rw [heD]
      exact he.apply_not_mem _
    · intro hc
      obtain ⟨y, hy⟩ := (he.mem_range _).2 hc
      obtain ⟨k, rfl⟩ := (hp'.inner y).1 (by rw [hmark, hy, hp.mark_inner])
      exact ⟨k, hp.injective ((heD k).trans hy)⟩
  have hkept : ∀ u : D.Place, u ∉ Set.range κ → ∃ c s, u = inl (c, s) ∧ ι c ∈ S := by
    rintro (⟨c, s⟩ | i) hu
    · refine ⟨c, s, rfl, by_contra fun hc => hu ?_⟩
      obtain ⟨k, rfl⟩ := (hrange c).2 (by simpa using hc)
      exact ⟨inl (k, s), rfl⟩
    · exact absurd ⟨inr i, rfl⟩ hu
  set SD := univ.filter fun c => ι c ∈ S
  have hpass : ∀ u, φ (D.passThrough SD u) = X.diagram.passThrough S (φ u) := by
    rintro (⟨c, s⟩ | i)
    · by_cases hc : ι c ∈ S <;> simp [SD, φ, innerPlace, UnorientedVirtualTangleDiagram.passThrough,
        UnorientedVirtualTangleDiagram.opposite, UnorientedDiagram.passThrough,
        UnorientedDiagram.opposite, hc]
    · simp [φ, innerPlace, UnorientedVirtualTangleDiagram.passThrough,
        UnorientedDiagram.passThrough, hσ]
  have push : ∀ {u v}, generatedSetoid D.edge (D.passThrough SD) u v →
      X.diagram.throughSetoid S (φ u) (φ v) := fun {u v} h =>
    generatedSetoid_map φ (fun u => .rel _ _ (Or.inl (hp.edge u)))
      (fun u => .rel _ _ (Or.inr (hpass u).symm)) h
  have pull : ∀ {x y}, X.diagram.throughSetoid S x y → ∀ u v, φ u = x → φ v = y →
      generatedSetoid D.edge (D.passThrough SD) u v := by
    intro x y hxy
    induction hxy with
    | rel x y r =>
      rintro u v rfl rfl
      refine .rel _ _ (r.imp (fun r => ?_) fun r => ?_)
      · exact hp.place_injective ((hp.edge u).symm.trans r)
      · exact hp.place_injective ((hpass u).trans r)
    | refl x => exact fun u v hu hv => hp.place_injective (hu.trans hv.symm) ▸ .refl _
    | symm x y _ ih => exact fun u v hu hv => .symm _ _ (ih v u hv hu)
    | trans x y z hxy _ ih ih' =>
      intro u v hu hv
      obtain ⟨w, hw⟩ := (hclosed hxy).1 ⟨u, hu⟩
      exact .trans _ _ _ (ih u w hu hw) (ih' w v hw hv)
  have hrel : ∀ u, generatedSetoid D.edge (D.passThrough SD) (κ u) (κ (D'.edge u)) := fun u => by
    refine pull ?_ _ _ rfl rfl
    rw [hκ, hκ, show φ' (D'.edge u) = Y.diagram.edge (φ' u) from (hp'.edge u).symm]
    exact he.rel _
  have hi : Function.Involutive (D.passThrough SD) := fun u =>
    hp.place_injective (show φ (D.passThrough SD (D.passThrough SD u)) = φ u by
      rw [hpass, hpass, X.diagram.passThrough_involutive])
  have H : IsStopAt D.opposite (D.passThrough SD) κ :=
    { kept := by
        rintro (⟨k, s⟩ | i)
        · have := (hrange (eD k)).1 ⟨k, rfl⟩
          simp [κ, UnorientedVirtualTangleDiagram.passThrough, this]
        · rfl
      other := fun u hu => by
        obtain ⟨c, s, rfl, hc⟩ := hkept u hu
        simp [SD, UnorientedVirtualTangleDiagram.passThrough, hc]
      map_kept := by
        rintro (⟨k, s⟩ | i)
        exacts [⟨inl (k, s + 2), rfl⟩, ⟨inr i, rfl⟩] }
  have two : ∀ u v, generatedSetoid D.edge (D.passThrough SD) (κ u) (κ v) →
      v = u ∨ v = D'.edge u := by
    intro u v huv
    refine or_iff_not_imp_left.2 fun hne => hp'.place_injective ?_
    rw [← hp'.edge]
    refine (he.edge_eq (fun e' => hne (hp'.place_injective e')) ?_).symm
    rw [← hκ, ← hκ]
    exact push huv
  have hlost : H.numLost D.edge = he.isStopAt.numLost X.diagram.edge := by
    have hmk : ∀ u, (∀ w, (Quotient.mk'' u : Quotient (generatedSetoid D.edge
        (D.passThrough SD))) ≠ Quotient.mk'' (κ w)) → ∀ y, (Quotient.mk'' (φ u) : Quotient
        (X.diagram.throughSetoid S)) ≠ Quotient.mk'' (Prod.map e id y) := by
      intro u hu y hy
      have hrel := Quotient.exact hy
      obtain ⟨w, hw⟩ := (hclosed hrel).1 ⟨u, rfl⟩
      obtain ⟨w', rfl⟩ : w ∈ Set.range κ := by
        by_contra hw'
        obtain ⟨c, s, rfl, hc⟩ := hkept w hw'
        refine he.apply_not_mem y.1 ?_
        rwa [show e y.1 = ι c from congrArg Prod.fst hw.symm]
      exact hu w' (Quotient.sound' (pull hrel _ _ rfl hw))
    refine Nat.card_eq_of_bijective
      (fun q => ⟨Quotient.map' φ (fun u v h => push h) q.1, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨q, hq⟩ := q
      induction q using Quotient.inductionOn' with | _ u => ?_
      exact hmk u hq
    · rintro ⟨q, hq⟩ ⟨r, hr⟩ e'
      induction q using Quotient.inductionOn' with | _ u => ?_
      induction r using Quotient.inductionOn' with | _ v => ?_
      exact Subtype.ext (Quotient.sound' (pull (Quotient.exact (congrArg Subtype.val e')) _ _
        rfl rfl))
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn' with | _ x => ?_
      have hx : x.1 ∈ S := by
        by_contra hx
        obtain ⟨y, hy⟩ := (he.mem_range x.1).2 hx
        exact hq (y, x.2) (congrArg _ (Prod.ext hy.symm rfl))
      obtain ⟨u, rfl⟩ := (hp.mem_range_iff x).2 (Or.inl (hS _ hx))
      refine ⟨⟨Quotient.mk'' u, fun w hw => ?_⟩, rfl⟩
      refine hq (φ' w) (Quotient.sound' ?_)
      rw [← hκ]
      exact push (Quotient.exact hw)
  refine ⟨D', eD, isInnerPart_iff.2 ⟨ι', σ', hp'⟩, hin, ⟨heDi, hrange, fun u => ?_, ?_⟩,
    fun k => ?_⟩
  · exact (mem_closureUnder_iff D.edge.injective hi.injective).2 (hrel u)
  · have hopp : ∀ {E : UnorientedVirtualTangleDiagram b}, Function.Injective E.opposite := by
      intro E
      rintro (⟨c, s⟩ | i) (⟨c', s'⟩ | j) <;> simp [UnorientedVirtualTangleDiagram.opposite]
    rw [UnorientedVirtualTangleDiagram.numComponents, UnorientedVirtualTangleDiagram.numComponents,
      numClassesUnder_eq_card_quotient D.edge.injective hopp,
      numClassesUnder_eq_card_quotient D'.edge.injective hopp,
      H.card_quotient_eq_of_exit hκi (f' := D'.edge) (g' := D'.opposite) hrel two
        (by rintro (⟨k, s⟩ | i) <;> rfl), hlost]
    have h₁ := he.numFreeCircles_eq
    have h₂ := hp.numFreeCircles
    have h₃ := hp'.numFreeCircles
    omega
  · rw [← hp'.isPositive, hsign, ← heD, hp.isPositive]

end IsPlacement

/-- A move at inner crossings takes an inner part to an inner part that differs from it by a
move. -/
theorem IsMove.exists_isInnerPart {D : VirtualTangleDiagram b} (hm : X.IsMove Y .inner)
    (hX : X.diagram.IsPlanar) (hY : Y.diagram.IsPlanar) (hD : X.IsInnerPart D) :
    ∃ D', Y.IsInnerPart D' ∧ D.MoveEquiv D' ∧ D'.isInward = D.isInward := by
  classical
  obtain ⟨ι, σ, hp⟩ := isInnerPart_iff.1 hD
  have mk : ∀ D', Y.IsInnerPart D' → D'.isInward = D.isInward →
      D.IsReidemeisterOne D' ∨ D.IsReidemeisterTwo D' ∨ D.IsReidemeisterThree D' →
      ∃ D', Y.IsInnerPart D' ∧ D.MoveEquiv D' ∧ D'.isInward = D.isInward := fun D' hD' hin hr =>
    ⟨D', hD', .rel _ _ (Or.inr ⟨D, D', D.isIso_refl, D'.isIso_refl, hD.isPlanar hX,
      hD'.isPlanar hY, hr.elim Or.inl fun hr => hr.elim (fun hr => Or.inr (Or.inl hr))
        fun hr => Or.inr (Or.inr (Or.inl hr))⟩), hin⟩
  have hplace := hp.place_injective
  rcases hm with ⟨c, s, e, hk, he, hs, hmark, hc⟩ |
    ⟨c, d, s, t, e, hb, he, hs, hmark, hc, hd⟩ |
    ⟨hfree, a, d, c, s, t, u, e, hT, hs, hmark, hin, he⟩
  · obtain ⟨c, rfl⟩ := (hp.inner c).1 hc
    obtain ⟨D', eD, hD', hin, heD, hsD⟩ := hp.exists_erasure (by simpa using hc) he hs hmark
    have hset : (univ.filter fun k => ι k ∈ ({ι c} : Finset _)) = {c} := by
      ext k; simp [hp.injective.eq_iff]
    rw [hset] at heD
    exact mk D' hD' hin (Or.inl ⟨hin, c, s, eD,
      hplace ((hp.edge (inl (c, s))).symm.trans hk), heD, hsD⟩)
  · obtain ⟨c, rfl⟩ := (hp.inner c).1 hc
    obtain ⟨d, rfl⟩ := (hp.inner d).1 hd
    obtain ⟨hne, h₁, h₂, hpar⟩ := hb
    obtain ⟨D', eD, hD', hin, heD, hsD⟩ := hp.exists_erasure (by simp [hc, hd]) he hs hmark
    have hset : (univ.filter fun k => ι k ∈ ({ι c, ι d} : Finset _)) = {c, d} := by
      ext k; simp [hp.injective.eq_iff]
    rw [hset] at heD
    exact mk D' hD' hin (Or.inr (Or.inl ⟨hin, c, d, s, t, eD,
      ⟨fun e' => hne (congrArg ι e'), hplace ((hp.edge (inl (c, s))).symm.trans h₁),
        hplace ((hp.edge (inl (c, s + 3))).symm.trans h₂), hpar⟩, heD, hsD⟩))
  · obtain ⟨ha, hd, hc⟩ := hin
    obtain ⟨a, rfl⟩ := (hp.inner a).1 ha
    obtain ⟨d, rfl⟩ := (hp.inner d).1 hd
    obtain ⟨c, rfl⟩ := (hp.inner c).1 hc
    obtain ⟨had, hdc, hca, h₁, h₂, h₃, hs', ht'⟩ := hT
    set sl := X.diagram.triangleSlide (ι a) (ι d) (ι c) s t u
    set slD := D.triangleSlide a d c s t u
    have hsl : ∀ y, X.innerPlace D ι σ (slD y) = sl (X.innerPlace D ι σ y) := by
      have hne : ∀ i k, σ i ≠ ι k := fun i k e' => by
        simpa [hp.mark_seam, hp.mark_inner] using congrArg X.mark e'
      rintro (⟨k, r⟩ | i)
      · have hinj : Function.Injective (Prod.map ι (id : Fin 4 → Fin 4)) :=
          hp.injective.prodMap Function.injective_id
        simp only [sl, slD, UnorientedVirtualTangleDiagram.triangleSlide,
          UnorientedDiagram.triangleSlide, innerPlace, Equiv.sumCongr_apply, Sum.map_inl,
          Sum.elim_inl, Equiv.Perm.mul_apply, hinj.map_swap]
        rfl
      · simp [sl, slD, UnorientedVirtualTangleDiagram.triangleSlide,
          UnorientedDiagram.triangleSlide,
          innerPlace, Equiv.swap_apply_def, hne]
    have hY' : ∀ x, Y.diagram.edge (Prod.map e id x) =
        Prod.map e id (sl (X.diagram.edge (sl.symm x))) := fun x => by
      rw [he, Equiv.apply_symm_apply]
    have hside : ∀ x, Prod.map e id x ∈
        {z | Y.mark z.1 = .inner ∨ ∃ i, z = (e (σ i), seamSlot (D.isInward i))} ↔
        x ∈ Set.range (X.innerPlace D ι σ) := fun x => by
      rw [hp.mem_range_iff, Set.mem_ofPred_eq]
      refine or_congr (by rw [← hmark]; rfl) (exists_congr fun i => ?_)
      simp [Prod.ext_iff]
    have hseam : ∀ k i, Y.mark k = .seam i ↔ k = e (σ i) := fun k i => by
      obtain ⟨k, rfl⟩ := e.surjective k
      rw [hmark, hp.seam, e.injective.eq_iff]
    have hfix : ∀ i r, sl (σ i, r) = (σ i, r) := by
      intro i r
      have hne : ∀ k, σ i ≠ ι k := fun k e' => by
        simpa [hp.mark_seam, hp.mark_inner] using congrArg X.mark e'
      simp [sl, UnorientedDiagram.triangleSlide, Equiv.swap_apply_def, hne]
    have hstep : ∀ y, Y.diagram.edge (Prod.map e id (X.innerPlace D ι σ y)) =
        Prod.map e id (X.innerPlace D ι σ (slD (D.edge (slD.symm y)))) := fun y => by
      have : sl.symm (X.innerPlace D ι σ y) = X.innerPlace D ι σ (slD.symm y) := by
        rw [Equiv.symm_apply_eq, ← hsl, Equiv.apply_symm_apply]
      rw [hY', this, hp.edge, ← hsl]
    obtain ⟨D', ι', hin', hp'⟩ := exists_isPlacement (Y := Y) (fun i => e (σ i)) D.isInward hseam
      (fun z hz => by
        obtain ⟨x, rfl⟩ : ∃ x, Prod.map e id x = z := ⟨(e.symm z.1, z.2), by simp⟩
        obtain ⟨y, rfl⟩ := (hside x).1 hz
        rw [hstep y]
        exact (hside _).2 ⟨_, rfl⟩)
      (fun i j hij => by
        have h := hp.rim i j (by simp [UnorientedVirtualTangleDiagram.turn, hij])
        have := hY' (σ i, seamSlot (D.isInward i) + 1)
        rw [(Equiv.symm_apply_eq sl).2 (hfix i (seamSlot (D.isInward i) + 1)).symm, h, hfix] at this
        exact this)
      (by
        have := hp.numFreeCircles
        omega)
    choose eD heD using fun k => (hp'.inner (e (ι k))).1 (by rw [hmark, hp.mark_inner])
    have hbij : Function.Bijective eD := by
      refine ⟨fun k l e' => hp.injective (e.injective (by rw [← heD, ← heD, e'])), fun k => ?_⟩
      obtain ⟨x, hx⟩ := e.surjective (ι' k)
      obtain ⟨l, rfl⟩ := (hp.inner x).1 (by rw [← hmark, hx, hp'.mark_inner])
      exact ⟨l, hp'.injective ((heD l).trans hx)⟩
    refine mk D' (isInnerPart_iff.2 ⟨ι', _, hp'⟩) hin' (Or.inr (Or.inr ⟨?_, hin', a, d, c, s, t, u,
      Equiv.ofBijective eD hbij, ⟨fun e' => had (congrArg ι e'), fun e' => hdc (congrArg ι e'),
        fun e' => hca (congrArg ι e'), hplace ((hp.edge (inl (a, s))).symm.trans h₁),
        hplace ((hp.edge (inl (d, t + 1))).symm.trans h₂),
        hplace ((hp.edge (inl (c, u + 1))).symm.trans h₃), hs', ht'⟩, fun k => ?_, fun y => ?_⟩))
    · have h₂ := hp.numFreeCircles
      have h₃ := hp'.numFreeCircles
      omega
    · rw [← hp'.isPositive, ← hp.isPositive, ← hs]
      exact congrArg Y.diagram.isPositive (heD k)
    · have hmap : ∀ y, Y.innerPlace D' ι' (fun i => e (σ i)) (Sum.map (Prod.map eD id) id y) =
          Prod.map e id (X.innerPlace D ι σ y) := by
        rintro (⟨k, r⟩ | i) <;> simp [innerPlace, heD, hin']
      refine hp'.place_injective ?_
      rw [← hp'.edge]
      refine (hmap _).trans (Eq.trans ?_ (congrArg _ (hmap _)).symm)
      rw [hsl, ← hp.edge, hsl, hY', Equiv.symm_apply_apply]

/-- The two codes of a move at inner crossings, with inner parts that have the same directions at
the boundary, have inner parts equivalent by moves. -/
theorem IsMove.moveEquiv {D D' : VirtualTangleDiagram b} (h : X.IsMove Y .inner)
    (hX : X.diagram.IsPlanar) (hY : Y.diagram.IsPlanar) (hD : X.IsInnerPart D)
    (hD' : Y.IsInnerPart D') (hin : D.isInward = D'.isInward) : D.MoveEquiv D' := by
  obtain ⟨D₁, hD₁, hm, hin₁⟩ := h.exists_isInnerPart hX hY hD
  exact .trans _ _ _ hm (.rel _ _ (Or.inl (hD₁.unique hD' (hin₁.trans hin))))

/-- Isomorphic marked codes have the same inner parts. -/
theorem IsIso.isInnerPart {D : VirtualTangleDiagram b} (h : X.IsIso Y) (hD : X.IsInnerPart D) :
    Y.IsInnerPart D := by
  obtain ⟨ι, σ, hp⟩ := isInnerPart_iff.1 hD
  obtain ⟨hfree, e, hs, hm, he⟩ := h
  have hplace : ∀ x, Y.innerPlace D (e ∘ ι) (e ∘ σ) x = Prod.map e id (X.innerPlace D ι σ x) := by
    rintro (⟨c, r⟩ | i) <;> rfl
  refine isInnerPart_iff.2 ⟨e ∘ ι, e ∘ σ, e.injective.comp hp.injective, fun c => ?_,
    fun c i => ?_, fun c => (hs _).trans (hp.isPositive c), fun x => ?_, fun i j hij => ?_,
    hp.numFreeCircles.trans hfree⟩
  · obtain ⟨c, rfl⟩ := e.surjective c
    rw [hm, hp.inner]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, congrArg e hk⟩, fun ⟨k, hk⟩ => ⟨k, e.injective hk⟩⟩
  · obtain ⟨c, rfl⟩ := e.surjective c
    rw [hm, hp.seam]
    exact e.injective.eq_iff.symm
  · rw [hplace, ← he, hp.edge, hplace]
  · have := (he (σ i, seamSlot (D.isInward i) + 1)).symm
    rw [hp.rim i j hij] at this
    exact this

/-- Codes that are equivalent by isomorphisms and moves at inner crossings, within a class of
planar codes that have inner parts with given directions at the boundary, have inner parts with
these directions that are equivalent by moves. -/
theorem MoveEquiv.innerPart {R : MarkedCode (TangleMark b) → Prop} {dir : Fin b → Bool}
    (hR : ∀ X, R X → X.diagram.IsPlanar ∧ ∃ D, X.IsInnerPart D ∧ D.isInward = dir)
    (h : MoveEquiv R .inner X Y) {D D' : VirtualTangleDiagram b} (hD : X.IsInnerPart D)
    (hD' : Y.IsInnerPart D') (hdir : D.isInward = dir) (hdir' : D'.isInward = dir) :
    D.MoveEquiv D' := by
  suffices ∀ D, D.isInward = dir → (X.IsInnerPart D →
      ∃ D', Y.IsInnerPart D' ∧ D'.isInward = dir ∧ D.MoveEquiv D') ∧
      (Y.IsInnerPart D → ∃ D', X.IsInnerPart D' ∧ D'.isInward = dir ∧ D.MoveEquiv D') from
    let ⟨D₁, hD₁, hdir₁, hm⟩ := (this D hdir).1 hD
    .trans _ _ _ hm (.rel _ _ (Or.inl (hD₁.unique hD' (hdir₁.trans hdir'.symm))))
  clear hD hD' hdir hdir' D D'
  induction h with
  | rel X Y h =>
    obtain ⟨hX, hY, h⟩ := h
    obtain ⟨hXp, D₁, hD₁, hdir₁⟩ := hR X hX
    obtain ⟨hYp, D₂, hD₂, hdir₂⟩ := hR Y hY
    have key : D₁.MoveEquiv D₂ := h.elim
      (fun h => .rel _ _ (Or.inl ((h.isInnerPart hD₁).unique hD₂ (hdir₁.trans hdir₂.symm))))
      fun h => h.moveEquiv hXp hYp hD₁ hD₂ (hdir₁.trans hdir₂.symm)
    exact fun D hdir => ⟨fun hD => ⟨D₂, hD₂, hdir₂,
        .trans _ _ _ (.rel _ _ (Or.inl (hD.unique hD₁ (hdir.trans hdir₁.symm)))) key⟩,
      fun hD => ⟨D₁, hD₁, hdir₁,
        .trans _ _ _ (.rel _ _ (Or.inl (hD.unique hD₂ (hdir.trans hdir₂.symm)))) (.symm _ _ key)⟩⟩
  | refl X => exact fun D hdir => ⟨fun hD => ⟨D, hD, hdir, .refl _⟩,
      fun hD => ⟨D, hD, hdir, .refl _⟩⟩
  | symm X Y _ ih => exact fun D hdir => ⟨(ih D hdir).2, (ih D hdir).1⟩
  | trans X Y Z _ _ ih ih' =>
    intro D hdir
    constructor <;> intro hD
    · obtain ⟨D₁, h₁, hdir₁, m₁⟩ := (ih D hdir).1 hD
      obtain ⟨D₂, h₂, hdir₂, m₂⟩ := (ih' D₁ hdir₁).1 h₁
      exact ⟨D₂, h₂, hdir₂, .trans _ _ _ m₁ m₂⟩
    · obtain ⟨D₁, h₁, hdir₁, m₁⟩ := (ih' D hdir).2 hD
      obtain ⟨D₂, h₂, hdir₂, m₂⟩ := (ih D₁ hdir₁).2 h₁
      exact ⟨D₂, h₂, hdir₂, .trans _ _ _ m₁ m₂⟩

end MarkedCode

end Canon
