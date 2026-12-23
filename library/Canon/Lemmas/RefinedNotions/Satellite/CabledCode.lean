/-
The code of the cable of a framed link diagram is the cable of its code.
-/
import Canon.Lemmas.RefinedNotions.Satellite.CabledBands
import Canon.Lemmas.RefinedNotions.Satellite.CableCode
import Canon.Lemmas.RefinedNotions.Satellite.CableLabels

/-!
# The cable of a diagram and the cable of its code

When the components of a closed diagram become parallels, as many as one likes for each, its word
becomes a planar word whose link diagram is the cable of the link diagram of the given word.

## Main results

* `RefinedNotions.iso_cable_cabledWord`: **the code of the cable**, up to components without crossings.
* `RefinedNotions.map_ofLayer_cabledDiagram`: the word of the cable.
-/

open BarNatan FoamCat Diagram Diagram.Layered

namespace RefinedNotions

variable {S : Type*} {r : ℕ} (m : Option (Fin r) → ℕ)

/-! ### The crossings of the cable -/

/-- Whether the strand through the darts `1` and `3` is above, in a list. -/
def overs (w : List PlanarPiece) : List Bool :=
  w.flatMap fun p => List.replicate p.crossings (pieceOver p)

/-- The entries of the list. -/
theorem getElem?_overs : ∀ (w : List PlanarPiece) (c : Fin (wordCrossings w)),
    (overs w)[(c : ℕ)]? = some (wordOver w c)
  | [], c => c.elim0
  | p :: w, c => by
    refine Fin.addCases (m := p.crossings) (n := wordCrossings w) (fun c => ?_) (fun c => ?_) c
    · refine Eq.trans ?_ (congrArg some (Fin.addCases_left (n := wordCrossings w)
        (motive := fun _ => Bool) (left := fun _ => pieceOver p) (right := wordOver w) c).symm)
      show (List.replicate p.crossings (pieceOver p) ++ overs w)[(c : ℕ)]? = _
      rw [List.getElem?_append_left (by simp), List.getElem?_replicate, if_pos c.isLt]
    · refine Eq.trans ?_ (congrArg some (Fin.addCases_right (m := p.crossings)
        (motive := fun _ => Bool) (left := fun _ => pieceOver p) (right := wordOver w) c).symm)
      show (List.replicate p.crossings (pieceOver p) ++ overs w)[p.crossings + (c : ℕ)]? = _
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left]
      exact getElem?_overs w c

/-- A word with crossings of one kind. -/
theorem overs_of_forall {b : Bool} : ∀ {w : List PlanarPiece},
    (∀ p ∈ w, p.crossings = 0 ∨ pieceOver p = b) → overs w = List.replicate (wordCrossings w) b
  | [], _ => rfl
  | p :: w, h => by
    have ih := overs_of_forall fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [overs, List.flatMap_cons, ← overs, ih, wordCrossings_cons, List.replicate_add]
    rcases h p List.mem_cons_self with h | h
    · rw [h]
      rfl
    · rw [h]

/-- A grid consists of crossings of one kind. -/
theorem exists_cross_of_mem_grid (o : Bool) (B : ℕ) :
    ∀ A, ∀ p ∈ grid o A B, ∃ i, p = .cross i o := by
  have hm : ∀ {p : PlanarPiece}, (∃ i, p = .cross i o) → ∃ i, p.move 1 = .cross i o := by
    rintro _ ⟨i, rfl⟩
    exact ⟨1 + i, rfl⟩
  have hr : ∀ B, ∀ p ∈ crossingRow o B, ∃ i, p = .cross i o := by
    intro B
    induction B with
    | zero => exact fun p hp => absurd hp List.not_mem_nil
    | succ B ih =>
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨0, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact hm (ih q hq)
  intro A
  induction A with
  | zero => exact fun p hp => absurd hp List.not_mem_nil
  | succ A ih =>
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hm (ih q hq)
    · exact hr B p hp

/-- The strands above at the crossings of a cabled word. -/
theorem overs_cabledWord : ∀ ls : List (TangleLayer r), overs (cabledWord m ls) =
    ((gridSizes m ls).zip (overs (ls.map PlanarPiece.ofLayer))).flatMap fun s =>
      List.replicate (s.1.1 * s.1.2) s.2
  | [] => rfl
  | l :: ls => by
    have hm : ∀ (c : ℕ) (w : List PlanarPiece), overs (w.map (PlanarPiece.move c)) = overs w := by
      intro c w
      rw [overs, List.flatMap_map]
      refine List.flatMap_congr fun p _ => ?_
      rcases p with i | i | ⟨i, o⟩ <;> rfl
    have h1 : overs (cabledPiece m l.2.1) = ((gridSizes m [l]).zip (List.replicate
        (PlanarPiece.ofLayer l).crossings (pieceOver (PlanarPiece.ofLayer l)))).flatMap fun s =>
          List.replicate (s.1.1 * s.1.2) s.2 := by
      obtain ⟨u, p, v⟩ := l
      rcases p with e | x | x | ⟨x, y, o⟩
      · exact e.elim
      · refine (overs_of_forall (b := false) fun p hp => ?_).trans ?_
        · rw [cabledPiece, nestedCaps_eq] at hp
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
          exact Or.inl rfl
        · rw [(gridSizes_singleton m _).2]
          rfl
      · refine (overs_of_forall (b := false) fun p hp => ?_).trans ?_
        · rw [cabledPiece, nestedCups_eq] at hp
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
          exact Or.inl rfl
        · rw [(gridSizes_singleton m _).2]
          rfl
      · refine (overs_of_forall (b := !o) fun p hp => ?_).trans ?_
        · obtain ⟨i, rfl⟩ := exists_cross_of_mem_grid o _ _ p hp
          exact Or.inr rfl
        · rw [cabledPiece, wordCrossings_grid]
          exact (List.append_nil _).symm
    have h2 : overs ((l :: ls).map PlanarPiece.ofLayer) = List.replicate
        (PlanarPiece.ofLayer l).crossings (pieceOver (PlanarPiece.ofLayer l)) ++
          overs (ls.map PlanarPiece.ofLayer) := rfl
    rw [cabledWord, overs, List.flatMap_append, ← overs, ← overs, hm, h1, overs_cabledWord ls, h2,
      gridSizes_cons (m := m) l ls,
      List.zip_append (by rw [(gridSizes_singleton m l).1, List.length_replicate]),
      List.flatMap_append]

/-- The entries of a list with one value on each grid. -/
theorem getElem?_grids : ∀ (L : List (ℕ × ℕ)) (O : List Bool) {c k : ℕ} {s : ℕ × ℕ} {o : Bool},
    L[c]? = some s → O[c]? = some o → k < s.1 * s.2 →
      ((L.zip O).flatMap fun s => List.replicate (s.1.1 * s.1.2) s.2)[gridOffset L c + k]? = some o
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _ => by simp at h
  | s' :: L, o' :: O, 0, k, s, o, h, h', hk => by
    obtain rfl : s' = s := by simpa using h
    obtain rfl : o' = o := by simpa using h'
    rw [List.zip_cons_cons, List.flatMap_cons, gridOffset, List.take_zero, List.map_nil,
      List.sum_nil, Nat.zero_add, List.getElem?_append_left (by simpa), List.getElem?_replicate,
      if_pos hk]
  | s' :: L, o' :: O, c + 1, k, s, o, h, h', hk => by
    have e : gridOffset (s' :: L) (c + 1) + k = s'.1 * s'.2 + (gridOffset L c + k) := by
      simp [gridOffset, Nat.add_assoc]
    rw [e, List.zip_cons_cons, List.flatMap_cons, List.getElem?_append_right (by simp),
      List.length_replicate, Nat.add_sub_cancel_left]
    exact getElem?_grids L O (by simpa using h) (by simpa using h') hk

/-- The number of crossings of a cabled word. -/
theorem wordCrossings_cabledWord : ∀ ls : List (TangleLayer r),
    wordCrossings (cabledWord m ls) = ((gridSizes m ls).map fun s => s.1 * s.2).sum
  | [] => rfl
  | l :: ls => by
    rw [cabledWord, wordCrossings_append, wordCrossings_move, (gridSizes_singleton m l).2,
      wordCrossings_cabledWord ls, gridSizes_cons (m := m) l ls, List.map_append, List.sum_append]

/-- The number of crossings in one more grid. -/
theorem gridOffset_succ {L : List (ℕ × ℕ)} {c : ℕ} {s : ℕ × ℕ} (h : L[c]? = some s) :
    gridOffset L (c + 1) = gridOffset L c + s.1 * s.2 := by
  rw [gridOffset, List.take_add_one, h]
  simp [gridOffset]

/-- More grids have more crossings. -/
theorem gridOffset_mono (L : List (ℕ × ℕ)) {c c' : ℕ} (h : c ≤ c') :
    gridOffset L c ≤ gridOffset L c' := by
  have e := List.take_append_drop c (L.take c')
  rw [List.take_take, min_eq_left h] at e
  rw [gridOffset, gridOffset, ← e, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- No more crossings than all. -/
theorem gridOffset_le (L : List (ℕ × ℕ)) (c : ℕ) :
    gridOffset L c ≤ (L.map fun s => s.1 * s.2).sum := by
  have e := List.take_append_drop c L
  conv_rhs => rw [← e, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-! ### The code of the cable -/

/-- A grid for each crossing. -/
theorem length_gridSizes : ∀ ls : List (TangleLayer r),
    (gridSizes m ls).length = wordCrossings (ls.map PlanarPiece.ofLayer)
  | [] => rfl
  | l :: ls => by
    rw [gridSizes_cons (m := m) l ls, List.length_append, (gridSizes_singleton m l).1,
      length_gridSizes ls]
    exact (wordCrossings_cons _ _).symm

/-- **The code of the cable of a diagram** is the cable of its code, up to closed curves without
crossings. -/
theorem iso_cable_cabledWord {ls : List (TangleLayer r)}
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls [])
    (hf : Fits 0 (ls.map PlanarPiece.ofLayer)) (hw : wordAfter 0 (ls.map PlanarPiece.ofLayer) = 0)
    (hf' : Fits 0 (cabledWord m ls)) (hw' : wordAfter 0 (cabledWord m ls) = 0)
    {μ : (wordCode _ hf hw).Component → ℕ}
    (hμ : ∀ c : (wordCode _ hf hw).Crossing, (gridSizes m ls)[(c : ℕ)]? =
      some ((wordCode _ hf hw).strandMult μ (c, 0), (wordCode _ hf hw).strandMult μ (c, 1))) :
    ((wordCode _ hf hw).cable μ).Iso
      { wordCode _ hf' hw' with loops := ((wordCode _ hf hw).cable μ).loops } := by
  let P := wordCode _ hf hw
  let Q := wordCode _ hf' hw'
  let A : P.Crossing → ℕ := fun c => P.strandMult μ (c, 0)
  let B : P.Crossing → ℕ := fun c => P.strandMult μ (c, 1)
  let off : P.Crossing → ℕ := fun c => gridOffset (gridSizes m ls) c
  have hoff : ∀ c : P.Crossing,
      gridOffset (gridSizes m ls) ((c : ℕ) + 1) = off c + A c * B c := fun c =>
    gridOffset_succ (hμ c)
  have hsum : (P.cable μ).numCrossings = wordCrossings (cabledWord m ls) := by
    have h1 : gridSizes m ls = List.ofFn fun c : Fin (wordCrossings (ls.map PlanarPiece.ofLayer)) =>
        (A c, B c) := by
      refine List.ext_getElem? fun i => ?_
      by_cases hi : i < wordCrossings (ls.map PlanarPiece.ofLayer)
      · rw [List.getElem?_ofFn, dif_pos hi]
        exact hμ ⟨i, hi⟩
      · rw [List.getElem?_ofFn, dif_neg hi, List.getElem?_eq_none]
        rw [length_gridSizes]
        omega
    rw [wordCrossings_cabledWord, h1, List.map_ofFn, List.sum_ofFn]
    show ∑ c, B c * A c = ∑ c, A c * B c
    exact Finset.sum_congr rfl fun c _ => Nat.mul_comm _ _
  let φ : Fin (wordCrossings (cabledWord m ls)) → Fin 4 → Option (Sym2 Q.Dart) :=
    fun c d => some s((c, d), Q.edge (c, d))
  have hφ : IsConstant (planarArcs 0 _ hf') (fun _ => none) (fun _ => none) φ :=
    (isConstant_planarArcs_iff hf' hw').2 fun c d =>
      congrArg some ((congrArg (fun z => s(Q.edge (c, d), z)) (Q.edge_edge _)).trans Sym2.eq_swap)
  obtain ⟨F, -, -, hF, -⟩ := exists_isWordLabelling 0 _ hf' _ _ φ hφ ∅ (Nat.zero_le _)
  obtain ⟨F₁, f, ψ, hd, hW, hψ, -, -⟩ := exists_isWordLabelling_bandsAt m ls (N := 0) rfl hp hf
    (wordRel_of_isWordLabelling hF)
  have hψ' : ∀ c : P.Crossing, GridLabels (A c) (B c) (fun k => crossFun φ (off c + k)) (ψ c) := by
    intro c
    obtain ⟨s, hs, hs'⟩ := hψ c
    obtain rfl := Option.some_injective _ ((hμ c).symm.trans hs)
    exact hs'
  choose H V hκ hHV using hψ'
  have hB : IsBandLabel μ H V fun x : P.Dart => ψ x.1 x.2 := by
    refine ⟨fun x => ?_, fun c => congrFun (hHV c) 0, fun c => congrFun (hHV c) 1,
      fun c => congrFun (hHV c) 2, fun c => congrFun (hHV c) 3⟩
    have h1 := (isConstant_planarArcs_iff hf hw).1 hW.isConstant.1 x.1 x.2
    have h3 : bandList (!f (Sum.inr ⟨(P.edge x).1, (P.edge x).2⟩)) (ψ (P.edge x).1 (P.edge x).2) =
        bandList (!f (Sum.inr ⟨x.1, x.2⟩)) (ψ x.1 x.2) := h1
    have h4 : f (Sum.inr ⟨(P.edge x).1, (P.edge x).2⟩) = !f (Sum.inr ⟨x.1, x.2⟩) :=
      (congrArg f (pair_planarArcs_inr hf hw x.1 x.2)).symm.trans (hd.flip (Sum.inr ⟨x.1, x.2⟩))
    rw [h4] at h3
    cases hx : f (Sum.inr ⟨x.1, x.2⟩)
    · rw [hx] at h3
      exact List.reverse_eq_iff.1 h3
    · rw [hx] at h3
      exact h3
  obtain ⟨e, he⟩ := exists_gridNumbering P μ off
    (fun c c' hc => (hoff c).symm.trans_le (gridOffset_mono _ hc))
    (fun c => ((hoff c).symm.trans_le (gridOffset_le _ _)).trans_eq
      (wordCrossings_cabledWord m ls).symm) hsum
  have hlt : ∀ x : (P.cable μ).Crossing,
      (A (P.cableTriple μ x).1 - 1 - (P.cableTriple μ x).2.2) * B (P.cableTriple μ x).1 +
        (P.cableTriple μ x).2.1 < A (P.cableTriple μ x).1 * B (P.cableTriple μ x).1 := by
    intro x
    obtain ⟨h1, h2⟩ := P.cableTriple_valid μ x
    have h1' : (P.cableTriple μ x).2.1 < B (P.cableTriple μ x).1 := h1
    have h2' : (P.cableTriple μ x).2.2 < A (P.cableTriple μ x).1 := h2
    calc _ < (A (P.cableTriple μ x).1 - 1 - (P.cableTriple μ x).2.2) * B (P.cableTriple μ x).1 +
          B (P.cableTriple μ x).1 := Nat.add_lt_add_left h1' _
      _ = (A (P.cableTriple μ x).1 - 1 - (P.cableTriple μ x).2.2 + 1) *
          B (P.cableTriple μ x).1 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  refine iso_of_isBandLabel (Q := { Q with loops := (P.cable μ).loops }) e
    (φ := fun x => φ x.1 x.2) ?_ hB ?_ ?_ rfl
  · intro x x' hx
    rcases Sym2.eq_iff.1 (Option.some_injective _ hx) with ⟨h4, -⟩ | ⟨h4, -⟩
    · exact Or.inl h4
    · exact Or.inr h4
  · intro x i
    obtain ⟨h1, h2⟩ := P.cableTriple_valid μ x
    have h3 := hκ (P.cableTriple μ x).1 _ h2 _ h1
    dsimp only at h3
    rw [← he x, crossFun, dif_pos (e x).isLt] at h3
    exact congrFun h3 i
  · intro x i
    have h1 : some (wordOver (cabledWord m ls) (e x)) =
        some (wordOver (ls.map PlanarPiece.ofLayer) (P.cableTriple μ x).1) := by
      rw [← getElem?_overs, overs_cabledWord, he]
      exact getElem?_grids _ _ (hμ _) (getElem?_overs _ _) (hlt x)
    exact congrArg (decide (i = 1 ∨ i = 3) == ·) (Option.some_injective _ h1)

/-- The word of the cable of a diagram. -/
theorem map_ofLayer_cabledDiagram (m : Fin r → ℕ) (ls : List (TangleLayer r)) :
    (cabledDiagram ls m).map PlanarPiece.ofLayer = cabledWord (cableBase m) ls := by
  have key : ∀ (ls : List (TangleLayer r)) (μ : ℕ × ℕ → ℕ),
      (∀ j l, ls[j]? = some l → ∀ s σ, (layerSegments l 0)[s]? = some σ →
        μ (j, s) = cableBase m σ.strand.1) →
      (cabledLayers ls μ).flatten.map PlanarPiece.ofLayer = cabledWord (cableBase m) ls := by
    intro ls
    induction ls with
    | nil => exact fun _ _ => rfl
    | cons l ls ih =>
      intro μ hμ
      have e : cabledLayers (l :: ls) μ =
          cabledLayer l (fun s => μ (0, s)) :: cabledLayers ls fun s => μ (s.1 + 1, s.2) := by
        rw [cabledLayers, List.length_cons, List.range_succ_eq_map, List.map_cons,
          List.zipWith_cons_cons, List.map_map]
        rfl
      rw [e, List.flatten_cons, List.map_append, ih _ fun j l' hj => hμ (j + 1) l' hj, cabledWord]
      congr 1
      refine map_ofLayer_cableLayer (cableBase m) _ l 0 fun s σ hσ => ?_
      rw [hσ, Option.elim_some]
      refine Eq.trans ?_ (hμ 0 l rfl s σ hσ)
      simp only [parallelStrands]
      split_ifs <;> simp
  refine key ls _ fun j l hl s σ hs => ?_
  have e : ((layerSegments l j)[s]?).map Segment.strand =
      ((layerSegments l 0)[s]?).map Segment.strand := by
    rw [← List.getElem?_map, ← List.getElem?_map, map_strand_layerSegments,
      map_strand_layerSegments]
  rw [hs] at e
  obtain ⟨τ, hτ, hστ⟩ := Option.map_eq_some_iff.1 e
  simp only [segmentBase, segmentAt, hl, Option.bind_some, hτ, Option.elim_some, hστ]

/-- The code of a framed link diagram. -/
def diagramCode (T : FramedTangle r [] []) : PD :=
  wordCode (T.layers.map PlanarPiece.ofLayer) (fits_of_isPath T.isPath).1
    (fits_of_isPath T.isPath).2

end RefinedNotions
