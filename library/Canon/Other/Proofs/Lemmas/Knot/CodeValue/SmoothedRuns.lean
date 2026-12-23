import Canon.Other.Proofs.Lemmas.Knot.CodeValue.BypassCode
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.RunColours

/-!
# The directions of the runs in a smoothing

Let a code be smoothed at a crossing of two strands of colour `k₀`. Each run between two visits
of that crossing is kept or turned round by the smoothing, with the new code and along both arcs
alike.

## Main result

* `Canon.LinkDiagram.IsBypassCode.exists_runsReversed`
-/

noncomputable section

namespace Canon.LinkDiagram

open SlicedTangle CodeValue

variable {κ : Type} {D E : LinkDiagram} [D.Colouring κ] [E.Colouring κ] {k₀ : κ}
  {c : Fin D.numCrossings} {b : Bool} {e : {d // d ≠ c} ≃ Fin E.numCrossings}
  {r : Fin D.numCrossings × Bool → Bool}

/-- A slot of the smoothing is outgoing as in the code, unless its visit is run backwards. -/
theorem IsBypassCode.isOutgoing_movedSlot (h : IsBypassCode D E k₀ c b e r)
    (x : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) :
    E.isOutgoing (movedSlot e r x) = (r (x.1.1, isUpper x.1) ^^ D.isOutgoing x.1) := by
  obtain ⟨⟨d, k⟩, hd⟩ := x
  have hs := h.sign ⟨d, hd⟩
  unfold isOutgoing movedSlot isUpper
  cases hl : r (d, false) <;> cases hu : r (d, true) <;> cases hp : D.isPositive d <;>
    fin_cases k <;> simp_all

/-- Every run is kept or turned round by the smoothing: only runs of colour `k₀` are turned, the
ends away from the crossing are those of the new code, and those at it face each other on the
arcs. -/
theorem IsBypassCode.exists_runsReversed (h : IsBypassCode D E k₀ c b e r)
    (hc : ∀ k, D.colour (c, k) = k₀) :
    ∃ s : D.RunColour κ c → Bool, (∀ q, s q = true → D.runColour c q = k₀) ∧
      (∀ k, s (Sum.inr k) = false) ∧
      (∀ x, redirectEnd (D.runColour c) s (D.runEnd κ c x.1) = E.slotEnd (movedSlot e r x)) ∧
      ∀ k, redirectEnd (D.runColour c) s (D.runEnd κ c (D.arcPartner b (c, k))) =
        (redirectEnd (D.runColour c) s (D.runEnd κ c (c, k))).flip := by
  classical
  let g := D.arcPartner b
  have hgg : ∀ x, g (g x) = x := D.arcPartner_arcPartner b
  -- the direction at `c` seen from the far end of an edge
  let w : Fin D.numCrossings × Fin 4 → Bool := fun a =>
    if ha : a.1 ≠ c then !E.isOutgoing (movedSlot e r ⟨a, ha⟩) else false
  have hbypass : ∀ a, a.1 ≠ c → w (D.bypass c b a) = !w a := fun a ha => by
    have he := h.edge ⟨a, ha⟩
    have ho := E.edge_outgoing (movedSlot e r ⟨a, ha⟩)
    change E.isOutgoing (E.edge _) = !E.isOutgoing _ at ho
    rw [he] at ho
    simp only [w, dif_pos (UnorientedDiagram.bypass_spec c b ha).1, dif_pos ha]
    exact congrArg _ ho
  let def₀ : Fin D.numCrossings × Fin 4 → Bool := fun x =>
    if D.edge x = g x then (x.2 : ℕ) % 2 == 0 else decide (x = (c, 0) ∨ x = g (D.edge (c, 0)))
  let O : Fin D.numCrossings × Fin 4 → Bool := fun x =>
    if (D.edge x).1 ≠ c then w (D.edge x)
    else if (D.edge (g (D.edge x))).1 ≠ c then w (D.edge (g (D.edge x))) else def₀ x
  have hgc : ∀ x, (g x).1 = x.1 := fun x => rfl
  -- the far end of a strand that leaves `c` at once
  have far : ∀ x, x.1 = c → (D.edge x).1 ≠ c → O (g x) = !w (D.edge x) := fun x hx h₁ => by
    rw [← hbypass _ h₁]
    have hspec := (UnorientedDiagram.bypass_spec c b h₁).1
    unfold UnorientedDiagram.bypass at hspec ⊢
    simp only [D.edge_edge, hx, ne_eq, not_true_eq_false, if_false] at hspec ⊢
    by_cases h₂ : (D.edge (g x)).1 = c
    · have h₂' : (D.edge (D.arcPartner b x)).1 = c := h₂
      simp only [h₂', not_true_eq_false, if_false] at hspec ⊢
      simp only [O, h₂, ne_eq, not_true_eq_false, if_false]
      exact if_pos hspec
    · rw [if_pos h₂]
      exact if_pos h₂
  -- the far end of a strand that meets `c` twice
  have twice : ∀ x, x.1 = c → (D.edge x).1 = c → (D.edge (g (D.edge x))).1 ≠ c →
      O (D.edge x) = !O x ∧ O (g x) = !O x := by
    intro x hx h₁ h₂
    have hOx : O x = w (D.edge (g (D.edge x))) := by
      simp only [O, h₁, ne_eq, not_true_eq_false, if_false]
      exact if_pos h₂
    refine ⟨by rw [hOx, ← far _ ((hgc _).trans h₁) h₂, hgg], ?_⟩
    have hspec := (UnorientedDiagram.bypass_spec c b h₂).1
    rw [hOx, ← hbypass _ h₂]
    unfold UnorientedDiagram.bypass at hspec ⊢
    have hg₁ : D.arcPartner b (g (D.edge x)) = D.edge x := hgg _
    simp only [D.edge_edge, hgc, h₁, hx, ne_eq, not_true_eq_false, if_false, hg₁] at hspec ⊢
    exact if_pos hspec
  -- strands that stay at `c`
  have closed : ∀ x, x.1 = c → (D.edge x).1 = c → (D.edge (g (D.edge x))).1 = c →
      O (D.edge x) = !O x ∧ O (g x) = !O x := by
    intro x hx h₁ h₂
    have h₃ : (D.edge (g x)).1 = c := by
      by_contra h₃
      have hspec := (UnorientedDiagram.bypass_spec c b h₃).1
      unfold UnorientedDiagram.bypass at hspec
      have hg₁ : D.arcPartner b (g x) = x := hgg _
      simp only [D.edge_edge, hgc, hx, h₁, ne_eq, not_true_eq_false, if_false, hg₁] at hspec
      exact hspec h₂
    have h₄ : (D.edge (g (D.edge (g x)))).1 = c := by
      by_contra h₄
      have hspec := (UnorientedDiagram.bypass_spec c b h₄).1
      unfold UnorientedDiagram.bypass at hspec
      have hg₁ : D.arcPartner b (g (D.edge (g x))) = D.edge (g x) := hgg _
      have hg₂ : D.arcPartner b (g x) = x := hgg _
      simp only [D.edge_edge, hgc, hx, h₁, h₃, ne_eq, not_true_eq_false, if_false, hg₁, hg₂]
        at hspec
    have e₁ : O x = def₀ x := by simp [O, h₁, h₂]
    have e₂ : O (D.edge x) = def₀ (D.edge x) := by simp [O, D.edge_edge, hx, h₃]
    have e₃ : O (g x) = def₀ (g x) := by simp [O, h₃, h₄]
    rw [e₁, e₂, e₃]
    by_cases hl : D.edge x = g x
    · have hl' : D.edge (g x) = g (g x) := by rw [hgg, ← hl, D.edge_edge]
      simp only [def₀, hl, hl', if_true]
      obtain ⟨d, k⟩ := x
      cases b <;> fin_cases k <;> simp [g, UnorientedDiagram.arcPartner,
        UnorientedDiagram.smoothPartner]
    · have hne : x ≠ g x := (D.arcPartner_ne b x).symm
      have hl₂ : D.edge (g x) ≠ g (g x) := fun e => hl (by rw [← D.edge_edge (g x), e, hgg])
      have hl₃ : D.edge (D.edge x) ≠ g (D.edge x) := fun e => hl (by
        rw [D.edge_edge] at e
        exact ((congrArg g e).trans (hgg _)).symm)
      have hv : D.edge x ≠ g x := hl
      have cases4 : ∀ y, y.1 = c → y = x ∨ y = g x ∨ y = D.edge x ∨ y = g (D.edge x) := fun y hy =>
        D.eq_of_fst_eq b (h₁.trans hx.symm) (hy.trans hx.symm) (D.edge_ne x) hv
      have hq : D.edge (g x) = g (D.edge x) := by
        rcases cases4 _ h₃ with e' | e' | e' | e'
        · exact absurd (e'.trans (hgg x).symm) hl₂
        · exact absurd e' (D.edge_ne _)
        · exact absurd (D.edge.injective e') (Ne.symm hne)
        · exact e'
      have hn₁ : x ≠ D.edge x := (D.edge_ne x).symm
      have hn₂ : x ≠ g (D.edge x) := fun e' => hl₃ ((D.edge_edge x).trans e')
      have hn₃ : g x ≠ D.edge x := Ne.symm hl
      have hn₄ : g x ≠ g (D.edge x) := fun e' =>
        hn₁ (((hgg x).symm.trans (congrArg g e')).trans (hgg _))
      have hn₅ : D.edge x ≠ g (D.edge x) := (D.arcPartner_ne b _).symm
      have hq' : D.edge (g (D.edge x)) = g x := by rw [← hq, D.edge_edge]
      simp only [def₀, hl, hl₂, hl₃, if_false]
      rcases cases4 (c, 0) rfl with e' | e' | e' | e' <;> rw [e'] <;>
        simp [hq, hq', hgg, D.edge_edge, hn₁, hn₁.symm, hn₂, hn₃, hn₃.symm, hn₄, hn₅, hne,
          hne.symm]
  have hO : ∀ x, x.1 = c → O (g x) = !O x ∧ ((D.edge x).1 = c → O (D.edge x) = !O x) := by
    intro x hx
    by_cases h₁ : (D.edge x).1 = c
    · by_cases h₂ : (D.edge (g (D.edge x))).1 = c
      · exact ⟨(closed x hx h₁ h₂).2, fun _ => (closed x hx h₁ h₂).1⟩
      · exact ⟨(twice x hx h₁ h₂).2, fun _ => (twice x hx h₁ h₂).1⟩
    · refine ⟨?_, fun h' => absurd h' h₁⟩
      rw [far x hx h₁]
      simp [O, h₁]
  -- the bit of a slot is that of its run
  let s₀ : Fin D.numCrossings × Fin 4 → Bool := fun x =>
    if x.1 = c then O x ^^ D.isOutgoing x else r (x.1, isUpper x)
  have hout : ∀ x, D.isOutgoing (D.edge x) = !D.isOutgoing x := D.edge_outgoing
  have hedge : ∀ x, s₀ (D.edge x) = s₀ x := by
    have mixed : ∀ x, x.1 = c → (D.edge x).1 ≠ c → s₀ (D.edge x) = s₀ x := fun x hx h₁ => by
      simp only [s₀, O, w, hx, if_true, if_neg h₁, ne_eq, h₁, not_false_eq_true, dif_pos,
        h.isOutgoing_movedSlot, hout]
      cases r ((D.edge x).1, isUpper (D.edge x)) <;> cases D.isOutgoing x <;> rfl
    intro x
    by_cases hx : x.1 = c <;> by_cases h₁ : (D.edge x).1 = c
    · simp only [s₀, hx, h₁, if_true, (hO x hx).2 h₁, hout]
      cases O x <;> cases D.isOutgoing x <;> rfl
    · exact mixed x hx h₁
    · have := mixed (D.edge x) h₁ (by rwa [D.edge_edge])
      rwa [D.edge_edge, eq_comm] at this
    · have he := h.edge ⟨x, hx⟩
      have ho := E.edge_outgoing (movedSlot e r ⟨x, hx⟩)
      change E.isOutgoing (E.edge _) = !E.isOutgoing _ at ho
      rw [he, h.isOutgoing_movedSlot, h.isOutgoing_movedSlot] at ho
      have hb : (D.bypassPerm c b ⟨x, hx⟩).1 = D.edge x := if_pos h₁
      rw [hb, hout] at ho
      simp only [s₀, hx, h₁, if_false]
      revert ho
      cases r ((D.edge x).1, isUpper (D.edge x)) <;> cases r (x.1, isUpper x) <;>
        cases D.isOutgoing x <;> simp
  have hs₀ : ∀ x y, D.throughSetoid ({c}ᶜ : Finset _) x y → s₀ x = s₀ y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact (hedge x).symm
      · unfold UnorientedDiagram.passThrough
        split_ifs with hx
        · have hx' : x.1 ≠ c := by simpa using hx
          simp only [s₀, UnorientedDiagram.opposite, hx', if_false]
          obtain ⟨d, k⟩ := x
          fin_cases k <;> rfl
        · rfl
    | refl => rfl
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  refine ⟨Sum.elim (Quotient.lift s₀ hs₀) fun _ => false, ?_, fun _ => rfl, fun x => ?_,
    fun k => ?_⟩
  · rintro (q | k) hq
    · induction q using Quotient.inductionOn with | _ x => ?_
      change D.colour x = k₀
      by_cases hx : x.1 = c
      · exact (congrArg D.colour (Prod.ext hx rfl : x = (c, x.2))).trans (hc _)
      · refine h.reversed x hx ?_
        simpa [s₀, hx] using hq
    · exact absurd hq Bool.false_ne_true
  · refine Prod.ext (h.colour x).symm ?_
    change (s₀ x.1 ^^ D.isOutgoing x.1) = E.isOutgoing _
    rw [h.isOutgoing_movedSlot, show s₀ x.1 = r (x.1.1, isUpper x.1) from if_neg x.2]
  · refine Prod.ext ?_ ?_
    · change D.colour (D.arcPartner b (c, k)) = D.colour (c, k)
      rw [hc, show D.arcPartner b (c, k) = (c, (D.arcPartner b (c, k)).2) from rfl, hc]
    · change (s₀ (g (c, k)) ^^ D.isOutgoing (g (c, k))) = !(s₀ (c, k) ^^ D.isOutgoing (c, k))
      simp only [s₀, hgc, if_true, (hO (c, k) rfl).1]
      cases O (c, k) <;> cases D.isOutgoing (c, k) <;> cases D.isOutgoing (g (c, k)) <;> rfl

end Canon.LinkDiagram
