/-
The arcs of the parallels of a virtual tangle diagram.
-/
import Canon.Lemmas.BarNatan.TangleAct
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Published3.VirtualTangle.Cable

/-!
# The arcs of a parallel

The arcs of the `N`-parallel of a virtual tangle diagram are the short arcs inside the grids that
replace the crossings, and the `N` parallel copies of every arc of the diagram.

## Main results

* `Published3.VirtualTangleDiagram.cable_pair_bandEnd`: the copies of the arcs of the diagram.
* `Published3.VirtualTangleDiagram.cable_pair_right`,
  `Published3.VirtualTangleDiagram.cable_pair_up`: the arcs inside the grids.
-/

namespace Published3

namespace VirtualTangleDiagram

open BarNatan BarNatan.ArcDiagram

variable {k : ℕ} (D : VirtualTangleDiagram k) {N : ℕ}

/-- The dart `d` of the crossing in the column `a` and the row `b` of the grid that replaces the
crossing `c`. -/
def gridDart (c : Fin D.numCrossings) (a b : Fin N) (d : Fin 4) :
    ArcEnd (Fin (∑ _ : Fin D.numCrossings, N * N)) (fun _ => 4) (k * N) :=
  Sum.inr ⟨finSigmaFinEquiv (n := fun _ => N * N) ⟨c, finProdFinEquiv (a, b)⟩, d⟩

/-- The outermost crossing of a grid, as its column and row, at the place `p` of the side `s`,
counted counterclockwise. -/
def sideCrossing (s : Fin 4) (p : Fin N) : Fin N × Fin N :=
  ![(p, ⟨0, p.pos⟩), (Fin.rev ⟨0, p.pos⟩, p), (p.rev, Fin.rev ⟨0, p.pos⟩), (⟨0, p.pos⟩, p.rev)] s

/-- The place number `p` in the band of `N` parallel arcs at an end of an arc.  At a crossing the
places are counted counterclockwise, and at an end of the diagram clockwise. -/
def bandEnd : ArcEnd (Fin D.numCrossings) (fun _ => 4) k → Fin N →
    ArcEnd (Fin (∑ _ : Fin D.numCrossings, N * N)) (fun _ => 4) (k * N)
  | Sum.inl q, p => Sum.inl (finProdFinEquiv (q, p.rev))
  | Sum.inr ⟨c, s⟩, p =>
    D.gridDart c (sideCrossing s p).1 (sideCrossing s p).2 s

/-- The marked points of the cable, among those of the bands and of the grids. -/
abbrev CablePoint (D : VirtualTangleDiagram k) (N : ℕ) :=
  SubstEnd (Fin D.numCrossings) (fun _ => 4 * N) (k * N) (fun _ => Fin (N * N)) (fun _ _ => 4)

/-- The arcs of the bands and of the grids. -/
def cableStep (D : VirtualTangleDiagram k) (N : ℕ) : CablePoint D N → CablePoint D N :=
  substArc (D.arcs.cable N fun _ => rfl) fun c => (crossingGrid N (D.oddOver c)).arcs

/-- The side of a grid is joined to the outermost crossings of the grid. -/
theorem crossingGrid_pair_side (o : Bool) (s : Fin 4) (p : Fin N) :
    (crossingGrid N o).arcs.pair (Sum.inl (finProdFinEquiv (s, p))) =
      Sum.inr ⟨finProdFinEquiv (sideCrossing s p), s⟩ := by
  refine (congrArg (reindexEnd (toLex.symm.trans finProdFinEquiv)) (gridPair_gridSide s p)).trans ?_
  fin_cases s <;> rfl

/-- A marked point of the parallel, among those of the bands and of the grids. -/
def cablePoint (y : ArcEnd (Fin (∑ _ : Fin D.numCrossings, N * N)) (fun _ => 4) (k * N)) :
    CablePoint D N :=
  substIncl (reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv y)

/-- Different marked points of the parallel are different points of the bands and grids. -/
theorem cablePoint_injective : Function.Injective (D.cablePoint (N := N)) := by
  intro y y' h
  have h1 := congrArg (substProj (reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv y)) h
  rw [cablePoint, cablePoint, substProj_substIncl, substProj_substIncl] at h1
  have h2 := congrArg (reindexEnd (ks := fun _ => 4) finSigmaFinEquiv) h1
  rwa [reindexEnd_reindexEndSymm, reindexEnd_reindexEndSymm] at h2

/-- The arcs of the parallel are the curves made of bands and of arcs in the grids. -/
theorem cablePoint_pair (y : ArcEnd (Fin (∑ _ : Fin D.numCrossings, N * N)) (fun _ => 4) (k * N)) :
    D.cablePoint ((D.cable N).arcs.pair y) = through (D.cableStep N) substSeam (D.cablePoint y) :=
  (congrArg substIncl (reindexEndSymm_reindexEnd finSigmaFinEquiv _)).trans
    (substIncl_subst_pair _ _ _)

/-- The arc of a grid that continues a band. -/
theorem cableStep_substSeam (c : Fin D.numCrossings) (s : Fin 4) (p : Fin N) :
    D.cableStep N (substSeam (Sum.inl (cableEnd N (fun _ => rfl) (Sum.inr ⟨c, s⟩, p)))) =
      D.cablePoint (D.bandEnd (Sum.inr ⟨c, s⟩) p) := by
  let y : Σ _ : Fin D.numCrossings, Fin (N * N) := ⟨c, finProdFinEquiv (sideCrossing s p)⟩
  exact (congrArg (fun z => (Sum.inr ⟨c, z⟩ : CablePoint D N))
    (crossingGrid_pair_side (D.oddOver c) s p)).trans
      (congrArg (fun y : Σ _ : Fin D.numCrossings, Fin (N * N) =>
        (substIncl (Sum.inr ⟨y, s⟩) : CablePoint D N)) (finSigmaFinEquiv.symm_apply_apply y).symm)

/-- **The bands of a parallel**: the arc of a diagram at the end `x` becomes `N` parallel arcs, and
the arc at the place `p` of the band ends at the place `N - 1 - p` of the other end of the band. -/
theorem cable_pair_bandEnd (x : ArcEnd (Fin D.numCrossings) (fun _ => 4) k) (p : Fin N) :
    (D.cable N).arcs.pair (D.bandEnd x p) = D.bandEnd (D.arcs.pair x) p.rev := by
  have ha : Function.Involutive (D.cableStep N) := substArc_involutive _ _
  have hb : Function.Involutive (substSeam : CablePoint D N → _) := substSeam_involutive
  let w (x : ArcEnd (Fin D.numCrossings) (fun _ => 4) k) (p : Fin N) : CablePoint D N :=
    Sum.inl (cableEnd N (fun _ => rfl) (x, p))
  have hw : D.cableStep N (w x p) = w (D.arcs.pair x) p.rev :=
    congrArg Sum.inl (cable_pair_cableEnd N (fun _ => rfl) D.arcs x p)
  have hm (x : ArcEnd (Fin D.numCrossings) (fun _ => 4) k) (p : Fin N) :
      ∃ m, (throughStep (D.cableStep N) substSeam)^[m] (w x p) = D.cablePoint (D.bandEnd x p) := by
    rcases x with q | ⟨c, s⟩
    exacts [⟨0, rfl⟩, ⟨1, D.cableStep_substSeam c s p⟩]
  obtain ⟨m, hm⟩ := hm (D.arcs.pair x) p.rev
  refine D.cablePoint_injective ((D.cablePoint_pair _).trans ?_)
  rcases x with q | ⟨c, s⟩
  · exact through_eq_of_iterate ha hb rfl m
      ((congrArg (throughStep (D.cableStep N) substSeam)^[m] hw).trans hm) (substSeam_substIncl _)
  · refine through_eq_of_iterate ha hb (substSeam_substIncl _) (m + 1) ?_ (substSeam_substIncl _)
    rw [← D.cableStep_substSeam, ha]
    exact (congrArg (throughStep (D.cableStep N) substSeam)^[m] hw).trans hm

/-- A crossing of a grid, among the marked points of the bands and grids. -/
theorem cablePoint_gridDart (c : Fin D.numCrossings) (a b : Fin N) (d : Fin 4) :
    D.cablePoint (D.gridDart c a b d) = Sum.inr ⟨c, Sum.inr ⟨finProdFinEquiv (a, b), d⟩⟩ := by
  let y : Σ _ : Fin D.numCrossings, Fin (N * N) := ⟨c, finProdFinEquiv (a, b)⟩
  exact congrArg (fun y : Σ _ : Fin D.numCrossings, Fin (N * N) =>
    (substIncl (Sum.inr ⟨y, d⟩) : CablePoint D N)) (finSigmaFinEquiv.symm_apply_apply y)

/-- The arcs between neighbouring crossings of a grid belong to the parallel. -/
theorem cable_pair_gridDart (c : Fin D.numCrossings) {a b a' b' : Fin N} {d d' : Fin 4}
    (h : gridPairHole a b d = gridHole a' b' d') :
    (D.cable N).arcs.pair (D.gridDart c a b d) = D.gridDart c a' b' d' := by
  have h1 : (crossingGrid N (D.oddOver c)).arcs.pair (Sum.inr ⟨finProdFinEquiv (a, b), d⟩) =
      Sum.inr ⟨finProdFinEquiv (a', b'), d'⟩ := by
    have h2 : reindexEndSymm (k := 4 * N) (ks := fun _ => 4) (toLex.symm.trans finProdFinEquiv)
        (Sum.inr ⟨finProdFinEquiv (a, b), d⟩) = gridHole a b d :=
      congrArg (fun c => (Sum.inr ⟨toLex c, d⟩ : ArcEnd (Fin N ×ₗ Fin N) (fun _ => 4) (4 * N)))
        (finProdFinEquiv.symm_apply_apply (a, b))
    exact congrArg (reindexEnd (toLex.symm.trans finProdFinEquiv))
      ((congrArg gridPair h2).trans h)
  refine D.cablePoint_injective ((D.cablePoint_pair _).trans ?_)
  refine through_eq_of_iterate (substArc_involutive _ _) substSeam_involutive
    (substSeam_substIncl _) 0 ?_ (substSeam_substIncl _)
  exact ((congrArg (D.cableStep N) (D.cablePoint_gridDart c a b d)).trans
    (congrArg (fun z => (Sum.inr ⟨c, z⟩ : CablePoint D N)) h1)).trans
      (D.cablePoint_gridDart c a' b' d').symm

/-- **A row of a grid**: neighbouring crossings are joined. -/
theorem cable_pair_right (c : Fin D.numCrossings) {a a' : Fin N} (b : Fin N)
    (h : (a' : ℕ) = a + 1) :
    (D.cable N).arcs.pair (D.gridDart c a b 1) = D.gridDart c a' b 3 := by
  have h' : (a : ℕ) + 1 < N := h ▸ a'.isLt
  obtain rfl : a' = ⟨a + 1, h'⟩ := Fin.ext h
  exact D.cable_pair_gridDart c (dif_pos h')

/-- **A column of a grid**: neighbouring crossings are joined. -/
theorem cable_pair_up (c : Fin D.numCrossings) (a : Fin N) {b b' : Fin N}
    (h : (b' : ℕ) = b + 1) :
    (D.cable N).arcs.pair (D.gridDart c a b 2) = D.gridDart c a b' 0 := by
  have h' : (b : ℕ) + 1 < N := h ▸ b'.isLt
  obtain rfl : b' = ⟨b + 1, h'⟩ := Fin.ext h
  exact D.cable_pair_gridDart c (dif_pos h')

/-- **The circles of a parallel**: a closed curve without crossings becomes `N` such curves, and
there are no others. -/
theorem cable_loops (N : ℕ) : (D.cable N).arcs.loops = N * D.arcs.loops := by
  have ha : Function.Involutive (D.cableStep N) := substArc_involutive _ _
  have hb : Function.Involutive (substSeam : CablePoint D N → _) := substSeam_involutive
  have hw (x : ArcEnd (Fin D.numCrossings) (fun _ => 4) k × Fin N) :
      ∃ n : ℕ, substSeam ((fun y => D.cableStep N (substSeam y))^[n]
        (Sum.inl (cableEnd N (fun _ => rfl) x))) =
          (fun y => D.cableStep N (substSeam y))^[n] (Sum.inl (cableEnd N (fun _ => rfl) x)) := by
    obtain ⟨q | ⟨c, s⟩, p⟩ := x
    · exact ⟨0, rfl⟩
    · refine ⟨1, ?_⟩
      rw [Function.iterate_one, D.cableStep_substSeam]
      exact substSeam_substIncl _
  have h : IsEmpty (ClosedCurve ha hb) := by
    refine (isEmpty_closedCurve_iff ha hb).2 ?_
    rintro (x | ⟨c, x | y⟩)
    · obtain ⟨x, rfl⟩ := (cableEnd N (fun _ => rfl)).surjective x
      exact hw x
    · obtain ⟨n, hn⟩ := hw ((cableEnd N (fun _ => rfl)).symm
        ((D.arcs.cable N fun _ => rfl).pair (Sum.inr ⟨c, x⟩)))
      rw [Equiv.apply_symm_apply] at hn
      exact ⟨n + 1, hn⟩
    · exact ⟨0, rfl⟩
  have h0 : (D.cable N).arcs.loops = N * D.arcs.loops + ∑ _ : Fin D.numCrossings, 0 +
      Fintype.card (ClosedCurve ha hb) := rfl
  rw [h0, Fintype.card_eq_zero, Finset.sum_const_zero]
  rfl

end VirtualTangleDiagram

end Published3
