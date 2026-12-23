import Canon.Skein.Cluster.Ensemble.Surface

noncomputable section

namespace FockGoncharovTorus

open CombinatorialTriangulation

/-- The once-punctured torus: two faces with sides `(a, b, c) = (0, 1, 2)`.
See more: fock-goncharov-cluster-ensembles, §1.5, unnumbered (pdf p. 14).
-/
abbrev torus : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ k := k
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The FG point of the edge `e` of the torus for `m = 2` (every edge is interior).
See more: fock-goncharov-cluster-ensembles, §1.5, unnumbered (pdf p. 14).
-/
def torusPoint (e : Fin 3) : torus.FockGoncharovIndex 2 :=
  .inl (⟨e, by revert e; decide⟩, ⟨0, by decide⟩)

/-- For `m = 2` the label of a side point of the torus does not depend on the chosen `baseSide`.
See more: fock-goncharov-cluster-ensembles, §1.5, unnumbered (pdf p. 14).
-/
theorem sidePoint_two (f : torus.Face) (k : Fin 3) (t : ℕ) : torus.sidePoint 2 f k t =
    if h : torus.IsInteriorEdge (torus.side f k) ∧ t = 1 then
      some (.inl (⟨torus.side f k, h.1⟩, ⟨0, by decide⟩)) else none := by
  unfold CombinatorialTriangulation.sidePoint
  dsimp only
  by_cases hi : torus.IsInteriorEdge (torus.side f k) <;> by_cases ht : t = 1
  · subst ht
    rw [dif_pos (⟨hi, rfl⟩ : torus.IsInteriorEdge (torus.side f k) ∧ 1 = 1)]
    split_ifs with hb h1 h1
    all_goals first | rfl | exact absurd ⟨hi, by omega, by omega⟩ h1
  · rw [dif_neg (fun h => ht h.2 : ¬(torus.IsInteriorEdge (torus.side f k) ∧ t = 1))]
    split_ifs with hb h1 h1
    all_goals first | rfl | (exfalso; have := h1.2.1; have := h1.2.2; omega)
  · rw [dif_neg (fun h => hi h.1 : ¬(torus.IsInteriorEdge (torus.side f k) ∧ t = 1))]
    split_ifs with hb h1 h1
    all_goals first | rfl | exact absurd h1.1 hi
  · rw [dif_neg (fun h => hi h.1 : ¬(torus.IsInteriorEdge (torus.side f k) ∧ t = 1))]
    split_ifs with hb h1 h1
    all_goals first | rfl | exact absurd h1.1 hi

/-- The Markov quiver: `ε_ab = −2` on the torus for `SL_2`.
See more: fock-goncharov-cluster-ensembles, §1.5, unnumbered (pdf p. 14).
-/
theorem feed_ab : (torus.fockGoncharovFeed 2).ε (torusPoint 0) (torusPoint 1) = -2 := by
  simp only [fockGoncharovFeed, Matrix.of_apply, fgArrowCount, pointLabel, sidePoint_two,
    torusPoint]
  decide +kernel

/-- The Markov quiver: `ε_ba = 2` on the torus for `SL_2`.
See more: fock-goncharov-cluster-ensembles, §1.5, unnumbered (pdf p. 14).
-/
theorem feed_ba : (torus.fockGoncharovFeed 2).ε (torusPoint 1) (torusPoint 0) = 2 := by
  simp only [fockGoncharovFeed, Matrix.of_apply, fgArrowCount, pointLabel, sidePoint_two,
    torusPoint]
  decide +kernel

/-- The rotation `a ↦ b ↦ c ↦ a` of the FG points of the torus (edges `0 ↦ 1 ↦ 2 ↦ 0`).
See more: fock-goncharov-cluster-ensembles, §1.5, unnumbered (pdf p. 14).
-/
def rotation : Equiv.Perm (torus.FockGoncharovIndex 2) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.subtypeEquiv (finRotate 3)
    (fun e => by revert e; decide)) (Equiv.refl _)) (Equiv.refl _)

/-- The rotation preserves the feed of the torus: `ε_{ρa ρb} = ε_ab`.
See more: fock-goncharov-cluster-ensembles, §1.5, unnumbered (pdf p. 14).
-/
theorem feed_rotation (a b : torus.FockGoncharovIndex 2) :
    (torus.fockGoncharovFeed 2).ε (rotation a) (rotation b) =
      (torus.fockGoncharovFeed 2).ε a b := by
  revert a b
  simp only [fockGoncharovFeed, Matrix.of_apply, fgArrowCount, pointLabel, sidePoint_two]
  decide +kernel

/-- The whole Markov quiver of the torus: `ε_xy = −2` if `y` follows `x` in the rotation, `2` if
`x` follows `y`, `0` on the diagonal.
See more: fock-goncharov-cluster-ensembles, §1.5, unnumbered (pdf p. 14).
-/
theorem feed_eq (a b : torus.FockGoncharovIndex 2) :
    (torus.fockGoncharovFeed 2).ε a b = if a = b then 0 else if rotation a = b then -2 else 2 := by
  revert a b
  simp only [fockGoncharovFeed, Matrix.of_apply, fgArrowCount, pointLabel, sidePoint_two]
  decide +kernel

/-- The torus has exactly the three FG points `a, b, c` for `m = 2`.
See more: fock-goncharov-cluster-ensembles, §1.5, unnumbered (pdf p. 14).
-/
theorem point_cases (a : torus.FockGoncharovIndex 2) :
    a = torusPoint 0 ∨ a = torusPoint 1 ∨ a = torusPoint 2 := by
  rcases a with ⟨⟨e, he⟩, t⟩ | ⟨f, p, hp⟩
  · obtain rfl : t = ⟨0, by decide⟩ := Fin.ext (by have := t.2; omega)
    fin_cases e <;> simp [torusPoint]
  · exfalso
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have := p.2
    simp only [SubdivisionPoint.coord, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, ne_eq,
      Fin.val_eq_zero_iff, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    omega

end FockGoncharovTorus
