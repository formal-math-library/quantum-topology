import Canon.Bridge.Proofs.Knot.Pretzel
import Canon.Lemmas.Diagram.ClosedRowCycle
import Canon.Lemmas.Diagram.Presents

/-!
# Pretzel knots in space and in the sphere: the two definitions agree

A knot in space with period one is the pretzel knot of a list of bands when it has, without
directions, the pretzel diagram of the list (`Canon.Knot.IsPretzel`); a knot in the 3-sphere is one
when it is isotopic to a knot in space that has the diagram with some direction (`Knot.IsPretzel`).
The two diagrams are codes of two kinds, and their bands are added from the left and from the right.
For a knot in space the two definitions say the same, for all bands, empty ones as well:
`SharedLemmasB.PretzelKnots.isPretzel_iff`.

The sum of two tangles is their disjoint union, from which two pairs of ends are cut out. So it is
preserved by the translation of codes (`SharedLemmasB.PretzelKnots.isIso_sum`), and with it the closed
row of any rational tangles (`SharedLemmasB.PretzelKnots.isIso_closedRow`).
-/

open Canon Canon.UnorientedVirtualTangleDiagram Diagram Function Sum
open scoped Manifold

namespace SharedLemmasB.PretzelKnots

/-- When the last two ends of a code are joined, a pair of points is cut out of its pairing. -/
theorem joinLastEnds_eq_detach {b : ℕ} {J : UnorientedVirtualTangleDiagram (b + 2)} {X : Type*}
    [DecidableEq X] {e : X → X} {φ : J.Place → X} (hφ : Injective φ)
    (h : ∀ x, e (φ x) = φ (J.edge x)) :
    (∀ x, detach e (φ (inr ⟨b, by omega⟩)) (φ (inr ⟨b + 1, by omega⟩)) (φ (keepEnds _ x)) =
        φ (keepEnds _ (J.joinLastEnds.edge x))) ∧
      J.joinLastEnds.numFreeCircles = J.numFreeCircles +
        if e (φ (inr ⟨b, by omega⟩)) = φ (inr ⟨b + 1, by omega⟩) then 1 else 0 :=
  ⟨fun x => (detach_semiconj hφ h _ _ _).trans
    (congrArg φ (keepEnds_edge_joinLastEnds_eq_detach J x)).symm,
    congrArg (J.numFreeCircles + ·) (if_congr (by rw [h, hφ.eq_iff]) rfl rfl)⟩

/-- A slot of a sum is a slot of one of the summands. -/
theorem sumIncl_placeMap (S T : TangleB.PD 2 2) (s : Fin 4) :
    (∀ c, sumIncl _ _ ((tangleSum S T).placeMap (inl (Fin.castAdd _ c, s))) =
      inl (S.placeMap (inl (c, s)))) ∧
    ∀ c, sumIncl _ _ ((tangleSum S T).placeMap (inl (Fin.natAdd _ c, s))) =
      inr (T.placeMap (inl (c, s))) := by
  constructor <;> intro c
  · have h : (tangleSum S T).slotShift (Fin.castAdd _ c) = S.slotShift c :=
      congrArg (fun t : Bool => if t then (0 : ZMod 4) else 1) (dif_pos c.isLt)
    exact (dif_pos c.isLt).trans (congrArg (fun i => inl (inl (c, s + i))) h)
  · have hc : ¬ S.numCrossings + c.val < S.numCrossings := by omega
    have hc' : ∀ h, (⟨S.numCrossings + c.val - S.numCrossings, h⟩ : Fin T.numCrossings) = c :=
      fun _ => Fin.ext (Nat.add_sub_cancel_left _ _)
    have h : (tangleSum S T).slotShift (Fin.natAdd _ c) = T.slotShift c :=
      congrArg (fun t : Bool => if t then (0 : ZMod 4) else 1)
        ((dif_neg hc).trans (congrArg T.oddOver (hc' _)))
    exact (dif_neg hc).trans (congrArg₂ (fun c i => inr (inl (c, s + i))) (hc' _) h)

/-- The sum of two tangles is preserved by the translation of codes. -/
theorem isIso_sum {S T : TangleB.PD 2 2} {U V : UnorientedVirtualTangleDiagram 4}
    (hU : U.IsIso S.toUnoriented) (hV : V.IsIso T.toUnoriented) :
    (U.sum V).IsIso (tangleSum S T).toUnoriented := by
  obtain ⟨fU, σ, r, hU⟩ := isIso_iff.1 hU
  obtain ⟨fV, σ', r', hV⟩ := isIso_iff.1 hV
  let g : U.Place ⊕ V.Place → S.Dart ⊕ T.Dart :=
    Sum.map (fun x => S.placeMap (placeEquiv (D' := S.toUnoriented) σ r x))
      fun x => T.placeMap (placeEquiv (D' := T.toUnoriented) σ' r' x)
  have hg : ∀ x, Sum.map S.edge T.edge (g x) = g (Sum.map U.edge V.edge x) := by
    rintro (x | x)
    · exact congrArg inl ((congrArg _ (hU x)).trans (S.placeMap_edge_toUnoriented _)).symm
    · exact congrArg inr ((congrArg _ (hV x)).trans (T.placeMap_edge_toUnoriented _)).symm
  -- the disjoint union of the two tangles, before the ends are joined
  let J : UnorientedVirtualTangleDiagram 8 := (U.juxtapose V).renumberEnds sumOrder
  let f : J.Place ≃ U.Place ⊕ V.Place :=
    ((juxtaposeEquiv _ _ 4 4).trans (Equiv.sumCongr (Equiv.refl _) sumOrder)).symm
  have hf : ∀ x, Sum.map U.edge V.edge (f x) = f (J.edge x) := fun x =>
    (f.apply_symm_apply _).symm
  have hφ : Injective fun x => g (f x) := (Sum.map_injective.2 ⟨S.placeMap.injective.comp
    (Equiv.injective _), T.placeMap.injective.comp (Equiv.injective _)⟩).comp f.injective
  obtain ⟨h1, h2⟩ :=
    joinLastEnds_eq_detach (b := 6) hφ fun x => (hg _).trans (congrArg g (hf x))
  obtain ⟨h3, h4⟩ := joinLastEnds_eq_detach (b := 4) (J := J.joinLastEnds (b := 6))
    (hφ.comp fun x y h => (dropEnds_keepEnds x x).symm.trans
      ((congrArg (dropEnds x) h).trans (dropEnds_keepEnds x y))) h1
  obtain ⟨h5, h6⟩ := tangleSum_eq_cutPairs S T
  -- the crossings of the left tangle come first
  let σ₀ : Fin (U.sum V).numCrossings ≃ Fin (tangleSum S T).numCrossings :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ σ').trans finSumFinEquiv)
  let r₀ : Fin (U.sum V).numCrossings → Bool := fun c => Sum.elim r r' (finSumFinEquiv.symm c)
  have key : ∀ x, sumIncl _ _ ((tangleSum S T).placeMap
      (placeEquiv (D' := (tangleSum S T).toUnoriented) σ₀ r₀ x)) =
        g (f (keepEnds (b := 6) _ (keepEnds (b := 4) _ x))) := by
    rintro (⟨c, s⟩ | i)
    · obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
      have h : placeEquiv (D' := (tangleSum S T).toUnoriented) σ₀ r₀ (inl (finSumFinEquiv c, s)) =
          inl (finSumFinEquiv (Sum.map σ σ' c), s + if Sum.elim r r' c then 2 else 0) :=
        congrArg (fun x => inl (finSumFinEquiv (Sum.map σ σ' x),
          s + if Sum.elim r r' x then (2 : Fin 4) else 0)) (finSumFinEquiv.symm_apply_apply c)
      refine (congrArg (fun x => sumIncl _ _ ((tangleSum S T).placeMap x)) h).trans ?_
      rcases c with c | c
      · have h : f (inl (finSumFinEquiv (inl c), s)) = inl (inl (c, s)) := f.eq_symm_apply.1 rfl
        exact ((sumIncl_placeMap S T _).1 (σ c)).trans (congrArg g h).symm
      · have h : f (inl (finSumFinEquiv (inr c), s)) = inr (inl (c, s)) := f.eq_symm_apply.1 rfl
        exact ((sumIncl_placeMap S T _).2 (σ' c)).trans (congrArg g h).symm
    · fin_cases i <;> rfl
  refine isIso_iff.2 ⟨?_, σ₀, r₀, fun x =>
    (tangleSum S T).placeMap.injective (sumIncl_injective _ _ ?_)⟩
  · exact h4.trans ((congrArg (· + _) (h2.trans (congrArg (· + _) (congrArg₂ (· + ·) fU fV)))).trans
      ((add_assoc _ _ _).trans h6.symm))
  · rw [key]
    exact (h3 x).symm.trans ((congrArg _ (key x).symm).trans ((h5 _).trans
      (congrArg _ ((tangleSum S T).placeMap_edge_toUnoriented _).symm)))

/-- The closed row of rational tangles is preserved by the translation of codes. -/
theorem isIso_closedRow (a : List (List ℤ)) :
    (montesinosDiagram a).IsIso (closedRow a).toUnoriented := by
  have h : ∀ {S : TangleB.PD 2 2} {U : UnorientedVirtualTangleDiagram 4}, U.IsIso S.toUnoriented →
      ((a.map UnorientedVirtualTangleDiagram.rationalTangle).foldl
        UnorientedVirtualTangleDiagram.sum U).IsIso
          ((a.map Diagram.rationalTangle).foldl tangleSum S).toUnoriented := by
    induction a with
    | nil => exact id
    | cons l a ih => exact fun h => ih (isIso_sum h (isIso_rationalTangle_toUnoriented l))
  have : Std.Associative tangleSum := ⟨tangleSum_assoc⟩
  have : Std.LawfulIdentity tangleSum Diagram.zeroTangle :=
    { left_id := tangleSum_zeroTangle_left, right_id := tangleSum_rightUnit }
  rw [closedRow, List.foldr_eq_foldl]
  exact isIso_numeratorClosure_toUnoriented (h (isIso_rationalTangleAux_toUnoriented false []))

/-- A knot in space is the pretzel knot of a list of bands in period one exactly when its image in
the 3-sphere is the pretzel knot of the list. -/
theorem isPretzel_iff (q : List ℤ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toPeriodOneKnot.IsPretzel q ↔ Knot.IsPretzel q K.toSphere := by
  have h := isIso_closedRow (q.map fun x => [0, x])
  exact Iff.symm <| (exists_congr fun _ => PD.isDiagramOfSphere_toSphere_iff).trans <|
    PD.exists_isDiagramOf_iff_represents.trans
      ⟨fun h' => h'.of_isIso h.symm, fun h' => h'.of_isIso h⟩

end SharedLemmasB.PretzelKnots
