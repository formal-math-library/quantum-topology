import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Perm.FirstReturnMul
import Canon.Lemmas.StateCircles.CheckerboardBands
import Canon.Virtual.RibbonGraph

/-!
# States of a virtual link diagram and spanning subgraphs of its black ribbon graph

* `Virtual.LinkDiagram.exists_ribbonGraph_edgeEquiv`: the edges are the classical crossings.
* `Virtual.LinkDiagram.numCircles_eq`, `Virtual.LinkDiagram.numCircles_eq_natCard`: the curves of a
  state as classes of darts.
* `Virtual.LinkDiagram.numBoundary_ribbonGraph`: boundary circles of a spanning subgraph are the
  curves of the state that joins the black corners exactly at its edges.
-/

namespace Virtual.LinkDiagram

open Diagram StateCircles

variable {D : LinkDiagram} {χ : D.code.Dart → Bool}

/-- The pairing of a state never fixes an end. -/
theorem smooth_ne (D : LinkDiagram) (s : D.State) (d : D.code.Dart) : D.smooth s d ≠ d := by
  unfold smooth
  split
  · exact D.code.smooth_ne _ d
  · exact D.code.opp_ne d

/-- The curves of a state are the classes of ends under arcs and pairing, with the components
that meet no crossing. -/
theorem numCircles_eq (D : LinkDiagram) (s : D.State) :
    D.numCircles s = StateCircles.numCircles D.code.edge (D.smooth s) + D.code.loops := by
  have h := numCycles_mul_eq (α := D.code.edgePerm) (τ := D.smoothPerm s) D.code.edge_edge
    D.code.edge_ne (D.smooth_involutive s) (D.smooth_ne s)
  unfold numCircles
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rfl

/-- **The curves of a state** are the classes of the ends of strands at the crossings, joined along
the arcs of the diagram and along the pairing of the state, and the components that meet no
crossing. -/
theorem numCircles_eq_natCard (D : LinkDiagram) (s : D.State) :
    D.numCircles s = Nat.card (Quot fun x y => y = D.code.edge x ∨ y = D.smooth s x) +
      D.code.loops := by
  refine (D.numCircles_eq s).trans (congrArg (· + D.code.loops) (Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (s := circleSetoid D.code.edge (D.smooth s)) (Quot.mk _) fun _ _ h =>
      Quot.eqvGen_sound h) ⟨?_, ?_⟩)))
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound (Quot.eqvGen_exact h)
  · rintro ⟨x⟩
    exact ⟨Quotient.mk _ x, rfl⟩

/-- The walk rule in coordinates. -/
theorem nextCorner_eq (D : LinkDiagram) (d : D.code.Dart) :
    D.nextCorner d = ((D.code.edge d).1,
      (D.code.edge d).2 + if D.isVirtual (D.code.edge d).1 then 2 else 1) := by
  show (if D.isVirtual (D.code.edge d).1 then D.code.opp (D.code.edge d)
    else D.code.rot (D.code.edge d)) = _
  cases D.isVirtual (D.code.edge d).1 <;> rfl

/-- The two conditions of a checkerboard colouring in coordinates. -/
theorem IsCheckerboardColouring.walk (hχ : D.IsCheckerboardColouring χ) (d : D.code.Dart) :
    χ ((D.code.edge d).1, (D.code.edge d).2 + if D.isVirtual (D.code.edge d).1 then 2 else 1) =
      χ d := by
  rw [← nextCorner_eq]
  exact hχ.1 d

/-- Every classical crossing has a black corner. -/
theorem IsCheckerboardColouring.exists_black (hχ : D.IsCheckerboardColouring χ)
    {c : D.code.Crossing} (hc : D.isVirtual c = false) : ∃ i, χ (c, i) = true := by
  cases h : χ (c, 0)
  · exact ⟨0 + 1, by rw [hχ.apply_add_one hc, h]; rfl⟩
  · exact ⟨0, h⟩

/-- The edges of the black ribbon graph are the classical crossings. -/
theorem exists_ribbonGraph_edgeEquiv (hχ : D.IsCheckerboardColouring χ) :
    ∃ e : (D.ribbonGraph χ hχ).Edge ≃ D.ClassicalCrossing,
      ∀ h, e ((D.ribbonGraph χ hχ).edgeOf h) = ⟨h.1.1, h.2.1⟩ := by
  let f : (D.ribbonGraph χ hχ).Edge → D.ClassicalCrossing :=
    Quotient.lift (fun h => ⟨h.1.1, h.2.1⟩) fun a b hab => by
      rcases (hab : b = a ∨ b = _) with rfl | rfl <;> rfl
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun h => rfl⟩
  · intro p q
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    intro h
    obtain ⟨⟨c, i⟩, hv, ha⟩ := a
    obtain ⟨⟨c', j⟩, hv', hb⟩ := b
    obtain rfl : c = c' := congrArg Subtype.val h
    have key : ∀ x : ZMod 4 → Bool, (∀ k, x (k + 1) = !x k) → x i = true → x j = true →
        j = i ∨ j = i + 2 := by
      intro x hx hi hj
      have h4 : ∀ j i : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 1 + 1 := by decide
      rcases h4 j i with h | rfl | h | rfl
      · exact Or.inl h
      · rw [hx, hi] at hj; exact absurd hj (by decide)
      · exact Or.inr h
      · rw [hx, hx, hx, hi] at hj; exact absurd hj (by decide)
    apply Quotient.sound
    rcases key (fun k => χ (c, k)) (hχ.apply_add_one hv) ha hb with h | h
    · exact Or.inl (Subtype.ext (Prod.ext rfl h))
    · exact Or.inr (Subtype.ext (Prod.ext rfl h))
  · rintro ⟨c, hc⟩
    obtain ⟨i, hi⟩ := hχ.exists_black hc
    exact ⟨(D.ribbonGraph χ hχ).edgeOf ⟨(c, i), hc, hi⟩, rfl⟩

/-- The label of a black corner depends only on its crossing. -/
theorem IsCheckerboardColouring.isOver_black (hχ : D.IsCheckerboardColouring χ)
    (h : D.BlackCorner χ) :
    (D.code.isOver (h.1.1, 0) == χ (h.1.1, 0)) = D.code.isOver h.1 := by
  have key := blackState_of_mem (virt := D.isVirtual) D.code.edge_edge hχ.walk hχ.2
    D.code.isOver_rot (fun _ => True) h.2.1 h.1.2 h.2.2 trivial
  simpa [blackState] using key

/-- The `A`-smoothing arc at a dart runs clockwise, to the dart before it, exactly at over ends. -/
theorem smooth_false_eq_iff (D : Diagram.PD) (d : D.Dart) :
    D.smooth (fun _ => false) d = (d.1, d.2 - 1) ↔ D.isOver d = true := by
  have hne : ∀ i : ZMod 4, i + 1 ≠ i - 1 := by decide
  cases h : D.isOver d
  · simp [Diagram.PD.smooth, h, hne d.2]
  · simp [Diagram.PD.smooth, h]

/-- An edge is negative exactly when the black corners at its crossing are named by over ends. -/
theorem mem_negativeEdges_iff (hχ : D.IsCheckerboardColouring χ) (h : D.BlackCorner χ) :
    (D.ribbonGraph χ hχ).edgeOf h ∈ D.negativeEdges χ hχ ↔ D.code.isOver h.1 = true := by
  refine ⟨?_, fun hh => ⟨h, (smooth_false_eq_iff D.code h.1).2 hh, rfl⟩⟩
  rintro ⟨a, ha, hah⟩
  have hc : a.1.1 = h.1.1 := by
    rcases (Quotient.exact hah : h = a ∨ h = _) with rfl | rfl <;> rfl
  rw [← hχ.isOver_black h, ← hc, hχ.isOver_black a]
  exact (smooth_false_eq_iff D.code a.1).1 ha

/-- **Boundary circles are state curves.**  If at every crossing the state is the label of the
black end when the edge is in the subgraph and the other value when it is not, then the spanning
subgraph has as many boundary circles as the state has curves. -/
theorem numBoundary_ribbonGraph (hχ : D.IsCheckerboardColouring χ)
    (F : Set (D.ribbonGraph χ hχ).Edge) (s : D.State)
    (hs : ∀ h : D.BlackCorner χ,
      (D.ribbonGraph χ hχ).edgeOf h ∈ F ↔ s ⟨h.1.1, h.2.1⟩ = D.code.isOver h.1) :
    (D.ribbonGraph χ hχ).numBoundary F = D.numCircles s := by
  classical
  let G := D.ribbonGraph χ hχ
  let P : D.code.Crossing → Prop := fun c =>
    ∃ hc : D.isVirtual c = false, s ⟨c, hc⟩ = (D.code.isOver (c, 0) == χ (c, 0))
  have hP : ∀ h : D.BlackCorner χ, G.edgeOf h ∈ F ↔ P h.1.1 := fun h => by
    rw [hs h, ← hχ.isOver_black h]
    exact ⟨fun e => ⟨h.2.1, e⟩, fun ⟨_, e⟩ => e⟩
  let g : Equiv.Perm (D.BlackDart χ) := Function.Involutive.toPerm
    (fun d => if hd : P d.1.1 then ⟨D.code.opp d.1, (hχ.apply_opp hd.fst).trans d.2⟩ else d)
    fun d => by
      by_cases hd : P d.1.1
      · have hd' : P (D.code.opp d.1).1 := hd
        simp only [dif_pos hd, dif_pos hd']
        exact Subtype.ext (D.code.opp_opp d.1)
      · simp only [dif_neg hd]
  have hgapp : ∀ d, g d =
      if hd : P d.1.1 then ⟨D.code.opp d.1, (hχ.apply_opp hd.fst).trans d.2⟩ else d := fun d => rfl
  let ι : D.BlackCorner χ → D.BlackDart χ := fun h => ⟨h.1, h.2.2⟩
  have hι : Function.Injective ι := fun a b h => Subtype.ext (congrArg (·.1) h)
  have hmain := Equiv.Perm.card_cycles_mul_of_first_return (blackWalk hχ) g G.next (G.flipOn F) ι hι
    (fun d hd => by
      rw [hgapp, dif_neg fun h => hd ⟨⟨d.1, h.fst, d.2⟩, rfl⟩])
    (fun h => by
      rw [hgapp]
      apply Subtype.ext
      by_cases hh : P h.1.1
      · rw [dif_pos hh]
        show D.code.opp h.1 = (if G.edgeOf h ∈ F then G.flip h else h).1
        rw [if_pos ((hP h).2 hh)]
        rfl
      · rw [dif_neg hh]
        show h.1 = (if G.edgeOf h ∈ F then G.flip h else h).1
        rw [if_neg (mt (hP h).1 hh)])
    (fun h => by
      obtain ⟨i, hi, e, hmin⟩ := nextBlackCorner_spec hχ h
      have hpow : ∀ l : ℕ, ((blackWalk hχ ^ l) (ι h)).1 = (D.nextCorner ^ l) h.1 := fun l => by
        rw [blackWalk, Equiv.Perm.subtypePerm_pow]
        rfl
      refine ⟨i, hi, Subtype.ext ((hpow i).trans e.symm), fun l hl hli ⟨y, hy⟩ => ?_⟩
      have hy' : y.1 = (D.nextCorner ^ l) h.1 := (congrArg (·.1) hy).trans (hpow l)
      exact hmin l hl hli (hy' ▸ y.2))
  have hbands := card_sameCycle_blackBands_state (virt := D.isVirtual) D.code.edge_edge hχ.walk hχ.2
    D.code.isOver_rot P (fun c hc => hc.fst) (D.smooth s) (D.smooth_involutive s)
    (fun d => by
      cases hv : D.isVirtual d.1
      · have hbs : blackState D.code.isOver χ P d.1 = s ⟨d.1, hv⟩ := by
          have hiff : P d.1 ↔ s ⟨d.1, hv⟩ = (D.code.isOver (d.1, 0) == χ (d.1, 0)) :=
            ⟨fun ⟨_, e⟩ => e, fun e => ⟨hv, e⟩⟩
          simp only [blackState, hiff]
          cases s ⟨d.1, hv⟩ <;> cases (D.code.isOver (d.1, 0) == χ (d.1, 0)) <;> rfl
        rw [hbs]
        exact dif_pos hv
      · exact dif_neg (by simp [hv]))
    (blackWalk hχ) g
    (fun d => D.nextCorner_eq d.1)
    (fun d => by
      rw [hgapp]
      split <;> rfl)
  have hvert : (Set.range G.vert)ᶜ.ncard =
      Nat.card {q : Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ)) //
        ∀ y, q ≠ Quotient.mk _ (ι y)} + D.code.loops := by
    have hsum : Nat.card ({q : Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ)) //
        ∀ y, q ≠ Quotient.mk _ (ι y)} ⊕ Fin D.code.loops) =
      Nat.card {q : Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ)) //
        ∀ y, q ≠ Quotient.mk _ (ι y)} + D.code.loops := by
      rw [Nat.card_sum, Nat.card_fin]
    rw [← hsum, ← Nat.card_coe_set_eq]
    let f : {q : Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ)) //
        ∀ y, q ≠ Quotient.mk _ (ι y)} ⊕ Fin D.code.loops →
          ((Set.range G.vert)ᶜ : Set (BlackRegion hχ)) := fun x =>
      ⟨Sum.map Subtype.val id x, by
        rcases x with ⟨q, hq⟩ | l
        · rintro ⟨h, hh⟩
          exact hq h (Sum.inl.inj hh).symm
        · rintro ⟨h, hh⟩
          exact Sum.inl_ne_inr hh⟩
    refine (Nat.card_eq_of_bijective f ⟨?_, ?_⟩).symm
    · intro x y hxy
      exact Sum.map_injective.2 ⟨Subtype.val_injective, fun _ _ => id⟩ (congrArg Subtype.val hxy)
    · rintro ⟨q | l, hq⟩
      · exact ⟨Sum.inl ⟨q, fun y hy => hq ⟨y, congrArg Sum.inl hy.symm⟩⟩, rfl⟩
      · exact ⟨Sum.inr l, rfl⟩
  rw [numCircles_eq, ← hbands, hmain]
  show Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (G.next * G.flipOn F))) +
    (Set.range G.vert)ᶜ.ncard = _
  rw [hvert, add_assoc]

end Virtual.LinkDiagram
