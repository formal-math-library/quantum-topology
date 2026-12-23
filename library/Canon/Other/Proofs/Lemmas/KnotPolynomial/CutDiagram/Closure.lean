import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.BlockCorner
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Cable

/-!
# The closure of a cut diagram

Joining the two ends of a cut knot diagram gives back a knot diagram. With the identity in its
box, the state sum of the cable of the cut diagram is the bracket of a grid cable of the closure.
-/

noncomputable section

namespace Canon.CutDiagram

open Finset CategoryTheory UnorientedDiagram

variable (K : CutDiagram)

/-- The edges after the two ends are joined. -/
def closeEdge (x : Fin K.numCrossings × Fin 4) : Fin K.numCrossings × Fin 4 :=
  Sum.elim id (fun e => Sum.elim id (fun _ => x) (K.edge (.inr e.rev))) (K.edge (.inl x))

theorem edge_end_eq_inl (h : K.numCrossings ≠ 0) (e : Fin 2) :
    ∃ y, K.edge (.inr e) = .inl y := by
  rcases he : K.edge (.inr e) with y | e'
  · exact ⟨y, rfl⟩
  exfalso
  have hne : e' ≠ e := fun h => K.edge_ne (.inr e) (by rw [he, h])
  have hmem : ∀ u : Fin 2, u = e ∨ u = e' := fun u => by clear * - hne; revert u e e'; decide
  have he' : K.edge (.inr e') = .inr e := by rw [← he, K.edge_edge]
  have hle : ∀ a b, generatedSetoid K.edge
      (Sum.map (fun y : Fin K.numCrossings × Fin 4 => (y.1, y.2 + 2)) id) a b →
      (a.isRight ↔ b.isRight) := by
    intro a b hab
    induction hab with
    | rel a b r =>
      rcases r with rfl | rfl
      · rcases a with x | u
        · rcases hx : K.edge (.inl x) with y | u
          · simp
          · have h2 := congrArg K.edge hx
            rw [K.edge_edge] at h2
            rcases hmem u with rfl | rfl <;> simp [he, he'] at h2
        · rcases hmem u with rfl | rfl <;> simp [he, he']
      · rcases a with x | u <;> simp
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  rcases K.connected (.inl (⟨0, Nat.pos_of_ne_zero h⟩, 0)) with h1 | h1 <;>
    simpa using (hle _ _ h1).1 (by simp)

variable {X E : UnorientedDiagram} {N : ℕ} [NeZero N]

theorem gridPort_eq_gridPos {n : ℕ} (x : Fin n × Fin 4) (p : Fin N) :
    gridPort x p = ((x.1, gridPos x.2 (p, ⟨0, p.pos⟩)), x.2) := by
  obtain ⟨c, r⟩ := x
  fin_cases r <;> simp [gridPort, gridPos_eq]

omit [NeZero N] in
/-- Inside a grid, an edge joins two points next to each other on a line. -/
theorem edge_gridPos {n : ℕ} {φ : Fin E.numCrossings ≃ Fin n × Fin N × Fin N}
    (h : GridEdges φ) (c : Fin n) (s : Fin 4) (p j j' : Fin N) (hj : (j : ℕ) + 1 = j') :
    E.edge (φ.symm (c, gridPos s (p, j')), s) = (φ.symm (c, gridPos s (p, j)), s + 2) := by
  have hr : (j'.rev : ℕ) + 1 = (j.rev : ℕ) := by simp only [Fin.val_rev]; omega
  fin_cases s <;> simp only [gridPos_eq]
  exacts [h.edge_zero hj, h.edge_one hr, h.edge_two hr, h.edge_three hj]

variable {R : Type*} [CommRing R] {a b d : R}

/-- With the identity in the box the cable of a cut diagram is a grid cable of its closure. -/
theorem eval_id (ψ : Fin K.numCrossings ≃ Fin X.numCrossings)
    (hψ : ∀ x, X.edge (Prod.map ψ id x) = Prod.map ψ id (K.closeEdge x))
    (hfree : X.numFreeCircles = if K.numCrossings = 0 then 1 else 0) (hE : X.IsGridCable E N) :
    K.eval a b d N (𝟙 (TLCat.of d N)) = ∑ B : Finset (Fin E.numCrossings),
      a ^ (E.numCrossings - B.card) * b ^ B.card * d ^ E.stateCircles B := by
  obtain ⟨hfE, φ, hport, hgrid⟩ := hE
  change PortEdges X φ at hport
  change GridEdges φ at hgrid
  let Φ : Fin K.numCrossings × Fin N × Fin N ≃ Fin E.numCrossings :=
    (Equiv.prodCongr ψ (Equiv.refl _)).trans φ.symm
  have hcirc : ∀ B : Finset (Fin E.numCrossings), BoxSum.circles (K.cableEdge N)
      (BoxSum.stateMark ∅ (B.map Φ.symm.toEmbedding)) id (PlanarMatching.id N).partner =
      E.stateCircles B := by
    intro B
    set σ := BoxSum.stateMark ∅ (B.map Φ.symm.toEmbedding)
    set π := (PlanarMatching.id N).partner
    let ι : Fin E.numCrossings × Fin 4 → K.CablePoint N := fun y => .inl (.inl (Φ.symm y.1, y.2))
    have hι : Function.Injective ι := fun y z h => by
      simpa [ι, Prod.ext_iff] using h
    have hp : ∀ (j : Fin 3) q,
        UnorientedDiagram.pairing j (UnorientedDiagram.pairing j q) = q := by decide
    set g := BoxSum.pairs σ (id : Empty → Empty) π
    have hg : Function.Involutive g := by
      rintro ((⟨x, q⟩ | e) | x) <;> simp [g, BoxSum.slotPairing, hp, π]
    have hg₀ : ∀ x, g x ≠ x := by
      rintro ((⟨x, q⟩ | e) | x)
      · simp [g, BoxSum.slotPairing, UnorientedDiagram.pairing_ne]
      · exact e.elim
      · simpa [g, π] using (PlanarMatching.id N).partner_ne x
    set h : K.CablePoint N → K.CablePoint N := Sum.map id π
    set g' := E.resolve fun c => if c ∈ B then 1 else 0
    have hg' : ∀ y, ι (g' y) = g (ι y) := fun ⟨c, q⟩ => by
      have : σ (Φ.symm c) = if c ∈ B then 1 else 0 := by
        simp [σ, BoxSum.stateMark, -Equiv.coe_trans]
      simp [ι, g, g', UnorientedDiagram.resolve, BoxSum.slotPairing, this]
    have H : IsStopAt g h ι :=
      { kept := fun y => rfl
        other := by
          rintro ((⟨x, q⟩ | e) | v) hx
          · exact absurd ⟨(Φ x, q), by simp [ι]⟩ hx
          · exact e.elim
          · rfl
        map_kept := fun y => ⟨g' y, hg' y⟩ }
    set T := generatedSetoid (K.cableEdge N) h
    have hstep : ∀ z, T z (K.cableStep N z) := fun z => .rel _ _ (.inl rfl)
    have hbox : ∀ v, T (.inr v) (.inr (π v)) := fun v => .rel _ _ (.inr rfl)
    -- the runs through the box
    have hE' : ∀ y, T (ι y) (ι (E.edge y)) := by
      rintro ⟨u, s⟩
      obtain ⟨⟨c, ab⟩, rfl⟩ := Φ.surjective u
      have hι' : ∀ (c : Fin K.numCrossings) ab s,
          ι (Φ (c, ab), s) = .inl (.inl ((c, ab), s)) := fun c ab s => by simp [ι]
      rcases K.cases_cablePoint (N := N) (.inl (.inl ((c, ab), s))) with
        ⟨x, p, hx⟩ | ⟨c', s', p, j, j', hj, hx⟩
      · rcases x with ⟨c', s'⟩ | e
        swap
        · simp [port] at hx
        simp only [port, Sum.inl.injEq, Prod.mk.injEq] at hx
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hx
        have hedge : ∀ y, X.edge (ψ c, s) = (ψ y.1, y.2) →
            ι (E.edge (Φ (c, gridPos s (p, ⟨0, p.pos⟩)), s)) = K.port (.inl y) p.rev := by
          rintro ⟨c₁, s₁⟩ hy
          have h1 := hport (ψ c, s) p (Φ (c, gridPos s (p, ⟨0, p.pos⟩)), s) (by
            simp [Φ, gridPort_eq_gridPos])
          rw [hy] at h1
          have h2 : E.edge (Φ (c, gridPos s (p, ⟨0, p.pos⟩)), s) =
              (Φ (c₁, gridPos s₁ (p.rev, ⟨0, p.pos⟩)), s₁) :=
            (φ.prodCongr (Equiv.refl (Fin 4))).injective
              (h1.trans (by simp [Φ, gridPort_eq_gridPos]))
          rw [h2, hι']
          rfl
        have hX := hψ (c, s)
        have hs := hstep (K.port (.inl (c, s)) p)
        rw [cableStep_port] at hs
        rw [hι']
        rcases he : K.edge (.inl (c, s)) with y | e
        · simp only [closeEdge, he, Sum.elim_inl, id_eq] at hX
          rw [hedge y hX]
          rw [he] at hs
          exact hs
        · obtain ⟨y, hy⟩ := K.edge_end_eq_inl (fun h0 => (h0 ▸ c).elim0) e.rev
          simp only [closeEdge, he, hy, Sum.elim_inr, Sum.elim_inl, id_eq] at hX
          rw [hedge y hX]
          rw [he] at hs
          refine .trans _ _ _ hs (.trans _ _ _ (?_ : T _ (K.port (.inr e.rev) p)) ?_)
          · match e with
            | 0 => simpa [port, π] using hbox (.inl p.rev)
            | 1 => simpa [port, π] using hbox (.inr p.rev.rev)
          · have := hstep (K.port (.inr e.rev) p)
            rwa [cableStep_port, hy] at this
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hx
        have h1 : E.edge (Φ (c, gridPos s (p, j')), s) = (Φ (c, gridPos s (p, j)), s + 2) :=
          edge_gridPos hgrid (ψ c) s p j j' hj
        rw [h1, hι', hι', ← K.cableStep_inner c s p j j' hj]
        exact hstep _
    have hlost : H.numLost (K.cableEdge N) = N * X.numFreeCircles := by
      unfold IsStopAt.numLost
      by_cases h0 : K.numCrossings = 0
      · have : IsEmpty (Fin K.numCrossings) := by rw [h0]; infer_instance
        have : IsEmpty (Fin E.numCrossings) := Function.isEmpty Φ.symm
        rw [hfree, if_pos h0, mul_one,
          Nat.card_congr (Equiv.subtypeUnivEquiv fun q y => isEmptyElim y.1)]
        have he : ∀ e, K.edge (.inr e) = .inr (Fin.rev e) := fun e => by
          rcases h : K.edge (.inr e) with x | e'
          · exact isEmptyElim x.1
          · have := K.edge_ne (.inr e)
            rw [h] at this
            revert this; clear * -; revert e e'; simp
        have hc : ∀ v, K.cableStep N (.inr v) = .inr v.swap := by
          rintro (p | p)
          · simp [cableStep, he, port]
          · simp [cableStep, he, port]
        have hT : T ≤ Setoid.ker (Sum.elim (fun z : ((Fin K.numCrossings × Fin N × Fin N) × Fin 4) ⊕
            Empty => isEmptyElim z) (Sum.elim id id)) := by
          refine Setoid.eqvGen_le ?_
          rintro (z | v) w (rfl | rfl)
          · exact isEmptyElim z
          · exact isEmptyElim z
          · show _ = _
            rcases v with p | p <;> simp [hc]
          · show _ = _
            rcases v with p | p <;> simp [h, π]
        refine (Nat.card_congr ?_).trans (Nat.card_fin N)
        exact
          { toFun := Quotient.lift _ fun _ _ hab => hT hab
            invFun := fun p => Quotient.mk _ (.inr (.inl p))
            left_inv := fun q => Quotient.inductionOn q fun z => by
              rcases z with z | (p | p)
              · exact isEmptyElim z
              · rfl
              · exact Quotient.sound (hbox (.inl p))
            right_inv := fun p => rfl }
      · rw [hfree, if_neg h0, mul_zero]
        have : IsEmpty {q : Quotient T // ∀ y, q ≠ Quotient.mk _ (ι y)} := ⟨fun q => by
          obtain ⟨q, hq⟩ := q
          induction q using Quotient.inductionOn with | _ x => ?_
          rcases x with (⟨⟨c, ab⟩, s⟩ | e) | v
          · exact hq (Φ (c, ab), s) (by simp [ι])
          · exact e.elim
          · obtain ⟨y, p, hy⟩ : ∃ y p, K.cableStep N (.inr v) = K.port (.inl y) p := by
              rcases v with p | p
              · obtain ⟨y, hy⟩ := K.edge_end_eq_inl h0 0
                exact ⟨y, p.rev, by simp only [cableStep, hy]⟩
              · obtain ⟨y, hy⟩ := K.edge_end_eq_inl h0 1
                exact ⟨y, p, by simp only [cableStep, hy]⟩
            refine hq (Φ (y.1, gridPos y.2 (p, ⟨0, p.pos⟩)), y.2) (Quotient.sound ?_)
            have := hstep (.inr v)
            rw [hy] at this
            simpa [ι, port] using this⟩
        exact Nat.card_of_isEmpty
    have hf : Function.Involutive (K.cableEdge N) := K.cableStep_involutive
    rw [BoxSum.circles, H.card_quotient_eq hι hf K.cableStep_ne hg hg₀ hE' E.edge_ne hg', hlost,
      stateCircles_eq_resolveCircles, resolveCircles, hfE]
  rw [← TL.diagram_id, eval, BoxSum.boxEval_diagram, BoxSum.boxSum, compl_empty, powerset_univ,
    ← Equiv.sum_comp (Equiv.finsetCongr Φ.symm)]
  refine sum_congr rfl fun B _ => ?_
  rw [Equiv.finsetCongr_apply, hcirc, card_map]
  have hn : (univ : Finset (Fin K.numCrossings × Fin N × Fin N)).card = E.numCrossings := by
    rw [card_univ, Fintype.card_congr Φ, Fintype.card_fin]
  rw [hn]

end Canon.CutDiagram
