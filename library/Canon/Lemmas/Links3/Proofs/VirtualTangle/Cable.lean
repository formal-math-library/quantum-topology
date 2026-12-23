/-
The cable of a knot diagram cut at one place is the parallel of a tangle diagram.
-/
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Lemmas.Links3.VirtualTangle.Cable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Planar

/-!
# Cables of cut knot diagrams

A knot diagram cut open at one place, `Canon.CutDiagram`, is a virtual tangle diagram with two ends.
Its cable, with a square grid for each crossing and `N` ends for each end, is the `N`-parallel
`Published3.VirtualTangleDiagram.cable` of this diagram.

## Main results

* `Published3.Links.CutCable.pair_pointEquiv`: the edges of the two cables.
* `Published3.Links.CutCable.isIso_tangle`: the code of the cable is a code of the parallel.
-/

namespace Published3.Links.CutCable

open BarNatan VirtualTangleDiagram

variable {N : ℕ}

/-- The slots and the two ends of a cut diagram, as ends of the arcs of a tangle diagram.  The ends
are numbered as round the disc outside the cut, so that the end `0` has the number `1`. -/
def endEquiv (n : ℕ) : (Fin n × Fin 4) ⊕ Fin 2 ≃ ArcEnd (Fin n) (fun _ => 4) 2 :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm (Equiv.sigmaEquivProd _ _).symm)

/-- A cut diagram as a tangle diagram with two ends. -/
def diagram (K : Canon.CutDiagram) : VirtualTangleDiagram 2 where
  numCrossings := K.numCrossings
  arcs :=
    { pair := fun x => endEquiv _ (K.edge ((endEquiv _).symm x))
      pair_pair := fun x => by simp [K.edge_edge]
      pair_ne := fun x hx => K.edge_ne _ ((Equiv.eq_symm_apply _).2 hx)
      loops := 0 }
  oddOver _ := true

/-- The crossings of the cable of a cut diagram, as crossings of the parallel. -/
def crossingEquiv (n N : ℕ) : Fin n × Fin N × Fin N ≃ Fin (∑ _ : Fin n, N * N) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    ((Equiv.sigmaEquivProd _ _).symm.trans finSigmaFinEquiv)

/-- The points of the cable of a cut diagram, as ends of the arcs of the parallel. -/
def pointEquiv (K : Canon.CutDiagram) (N : ℕ) :
    K.CablePoint N ≃ ArcEnd (Fin (∑ _ : Fin K.numCrossings, N * N)) (fun _ => 4) (2 * N) :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr
    ((Canon.CutDiagram.rimIndex N).trans (finCongr (Nat.two_mul N).symm))
    ((Equiv.sumEmpty _ _).trans ((Equiv.prodCongr (crossingEquiv _ N) (Equiv.refl _)).trans
      (Equiv.sigmaEquivProd _ _).symm)))

variable (K : Canon.CutDiagram)

/-- The copies of an end of an arc. -/
theorem pointEquiv_port (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) (p : Fin N) :
    pointEquiv K N (K.port x p) = (diagram K).bandEnd (endEquiv _ x) p := by
  rcases x with ⟨c, s⟩ | e
  · have h : Canon.CutDiagram.gridPos s (p, ⟨0, p.pos⟩) = sideCrossing s p :=
      Canon.CutDiagram.gridPos_eq s p _
    exact congrArg (fun x => (diagram K).gridDart c x.1 x.2 s) h
  · refine congrArg Sum.inl (Fin.ext ?_)
    fin_cases e
    · refine (Canon.CutDiagram.rimIndex_inl p).trans ?_
      simp [finProdFinEquiv, Fin.val_rev]
      omega
    · refine (Canon.CutDiagram.rimIndex_inr p.rev).trans ?_
      simp [finProdFinEquiv, Fin.val_rev]

/-- The arcs inside a grid. -/
private theorem gridPairHole_gridPos (s : Fin 4) (p : Fin N) {j j' : Fin N} (h : (j : ℕ) + 1 = j') :
    gridPairHole (Canon.CutDiagram.gridPos s (p, j')).1 (Canon.CutDiagram.gridPos s (p, j')).2 s =
      gridHole (Canon.CutDiagram.gridPos s (p, j)).1 (Canon.CutDiagram.gridPos s (p, j)).2
        (s + 2) := by
  have hj := j'.isLt
  rw [Canon.CutDiagram.gridPos_eq, Canon.CutDiagram.gridPos_eq]
  fin_cases s
  · refine (dif_pos (show 0 < (j' : ℕ) by omega)).trans ?_
    exact congrArg (fun b => gridHole p b 2) (Fin.ext (show (j' : ℕ) - 1 = j by omega))
  · refine (dif_pos (show N - (j' + 1) + 1 < N by omega)).trans ?_
    exact congrArg (fun a => gridHole a p 3)
      (Fin.ext (show N - (j' + 1) + 1 = N - ((j : ℕ) + 1) by omega))
  · refine (dif_pos (show N - (j' + 1) + 1 < N by omega)).trans ?_
    exact congrArg (fun b => gridHole p.rev b 0)
      (Fin.ext (show N - (j' + 1) + 1 = N - ((j : ℕ) + 1) by omega))
  · refine (dif_pos (show 0 < (j' : ℕ) by omega)).trans ?_
    exact congrArg (fun a => gridHole a p.rev 1) (Fin.ext (show (j' : ℕ) - 1 = j by omega))

/-- **The edges of the cable** of a cut diagram are the arcs of the parallel. -/
theorem pair_pointEquiv (z : K.CablePoint N) :
    ((diagram K).cable N).arcs.pair (pointEquiv K N z) = pointEquiv K N (K.cableStep N z) := by
  rcases K.cases_cablePoint z with ⟨x, p, rfl⟩ | ⟨c, s, p, j, j', h, rfl⟩
  · rw [K.cableStep_port, pointEquiv_port, pointEquiv_port]
    refine ((diagram K).cable_pair_bandEnd _ p).trans ?_
    exact congrArg (fun y => (diagram K).bandEnd (endEquiv _ (K.edge y)) p.rev)
      ((endEquiv _).symm_apply_apply x)
  · rw [K.cableStep_inner c s p j j' h]
    exact (diagram K).cable_pair_gridDart c (gridPairHole_gridPos s p h)

/-- Two diagrams with equally many ends that differ by a renumbering of the crossings. -/
private theorem isIso_cast {k k' : ℕ} (h : k = k') (X : VirtualTangleDiagram k')
    (Y : VirtualTangleDiagram k) (hl : X.arcs.loops = Y.arcs.loops)
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (he : ∀ x, Y.arcs.pair (Sum.map (Fin.cast h.symm) (Sigma.map e fun _ => id) x) =
      Sum.map (Fin.cast h.symm) (Sigma.map e fun _ => id) (X.arcs.pair x))
    (ho : ∀ c, Y.oddOver (e c) = X.oddOver c) : X.IsIso (h ▸ Y) := by
  subst h
  refine ⟨hl, e, fun _ => 0, fun x => ?_, fun c => (ho c).trans (Bool.bne_false _).symm⟩
  have hr (x) : TangleDiagram.relabel (k := k) e (fun _ => 0) x =
      Sum.map (Fin.cast rfl) (Sigma.map e fun _ => id) x := by
    rcases x with q | ⟨c, s⟩
    · rfl
    · exact congrArg (fun s => (Sum.inr ⟨e c, s⟩ : ArcEnd _ (fun _ => 4) k)) (add_zero s)
  rw [hr, hr]
  exact he x

/-- **The code of the cable** of a cut diagram is a code of the parallel of this diagram. -/
theorem isIso_tangle (N : ℕ) : (VirtualTangleCode.ofCode (K.tangle N)).IsIso
    (Nat.two_mul N ▸ (diagram K).cable N) := by
  let e : Fin (K.numCrossings * (N * N)) ≃ Fin (∑ _ : Fin K.numCrossings, N * N) :=
    (K.gridIndex N).symm.trans (crossingEquiv K.numCrossings N)
  have key (z : K.CablePoint N) : Sum.map (Fin.cast (Nat.two_mul N).symm)
      (Sigma.map e fun _ => id) (VirtualTangleCode.slotEquiv _ _ (K.placeEquiv N z)) =
        pointEquiv K N z := by
    rcases z with (⟨x, s⟩ | v) | v
    · exact congrArg (fun x => (Sum.inr ⟨crossingEquiv K.numCrossings N x, s⟩ :
        ArcEnd _ (fun _ => 4) (2 * N))) ((K.gridIndex N).symm_apply_apply x)
    · exact v.elim
    · rfl
  refine isIso_cast _ _ _ ((diagram K).cable_loops N).symm e (fun x => ?_) fun _ => rfl
  obtain ⟨y, rfl⟩ := (VirtualTangleCode.slotEquiv (K.tangle N).numCrossings _).surjective x
  obtain ⟨z, rfl⟩ := (K.placeEquiv N).surjective y
  have h := VirtualTangleCode.pair_slotEquiv (K.tangle N) (K.placeEquiv N z)
  rw [K.tangle_edge] at h
  exact (congrArg ((diagram K).cable N).arcs.pair (key z)).trans ((pair_pointEquiv K z).trans
    ((key _).symm.trans (congrArg (Sum.map (Fin.cast (Nat.two_mul N).symm)
      (Sigma.map e fun _ => id)) h.symm)))

end Published3.Links.CutCable
