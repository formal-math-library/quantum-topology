/-
Labels of the bands of parallels in the cable of a tangle diagram.
-/
import Canon.Lemmas.RefinedNotions.Satellite.CabledLines

/-!
# The bands of the cable of a diagram

When every strand of a tangle diagram becomes a band of parallels, labels that are constant along
the arcs of the cable give labels of the bands, which are constant along the arcs of the diagram.

## Main results

* `RefinedNotions.exists_isWordLabelling_bandsAt`: **the bands along a cabled diagram**.
-/

open BarNatan FoamCat Diagram Diagram.Layered

namespace RefinedNotions

variable {S : Type*}

/-! ### Bands of parallels -/

variable {r : ℕ} (m : Option (Fin r) → ℕ)

/-- The labels of a band of parallels, from the left as seen along the strand if it runs up. -/
def bandList (b : Bool) (v : List S) : List S := if b then v else v.reverse

/-- A band read in the other direction. -/
theorem bandList_reverse (b : Bool) (v : List S) : bandList b v.reverse = bandList (!b) v := by
  cases b <;> simp [bandList]

/-- The labels of the parallels of the strand number `a` on a line, from left to right. -/
def parallelLabels (u : List (TangleStrand r)) (x : ℕ → S) (a : ℕ) : List S :=
  (List.range ((u[a]?).elim 0 fun z => m z.1)).map fun q => x (cabledWidth m (u.take a) + q)

/-- The parallels of a strand among the first ones. -/
theorem parallelLabels_left (u v : List (TangleStrand r)) (x : ℕ → S) {a : ℕ} (ha : a < u.length) :
    parallelLabels m (u ++ v) x a = parallelLabels m u x a := by
  rw [parallelLabels, parallelLabels, List.getElem?_append_left ha,
    List.take_append_of_le_length ha.le]

/-- The parallels of a strand among the last ones. -/
theorem parallelLabels_right (u v : List (TangleStrand r)) (x : ℕ → S) (b : ℕ) :
    parallelLabels m (u ++ v) x (u.length + b) =
      parallelLabels m v (fun q => x (cabledWidth m u + q)) b := by
  rw [parallelLabels, parallelLabels, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.take_length_add_append, cabledWidth_append]
  simp only [Nat.add_assoc]

/-- The parallels of the first strand. -/
theorem parallelLabels_zero (z : TangleStrand r) (v : List (TangleStrand r)) (x : ℕ → S) :
    parallelLabels m (z :: v) x 0 = (List.range (m z.1)).map x := by
  simp [parallelLabels]

/-- The parallels of a later strand. -/
theorem parallelLabels_succ (z : TangleStrand r) (v : List (TangleStrand r)) (x : ℕ → S) (b : ℕ) :
    parallelLabels m (z :: v) x (b + 1) = parallelLabels m v (fun q => x (m z.1 + q)) b := by
  rw [parallelLabels, parallelLabels, List.getElem?_cons_succ, List.take_succ_cons,
    cabledWidth_cons]
  simp only [Nat.add_assoc]

/-- The parallels depend on the labels of the line alone. -/
theorem parallelLabels_congr {u : List (TangleStrand r)} {x y : ℕ → S}
    (h : ∀ q < cabledWidth m u, x q = y q) (a : ℕ) :
    parallelLabels m u x a = parallelLabels m u y a := by
  refine List.map_congr_left fun q hq => h _ ?_
  rcases ha : u[a]? with _ | z
  · rw [ha] at hq
    exact absurd hq List.not_mem_nil
  · rw [ha] at hq
    obtain ⟨ha', hz⟩ := List.getElem?_eq_some_iff.1 ha
    have e : u = u.take a ++ (z :: u.drop (a + 1)) := by
      rw [← hz, List.getElem_cons_drop, List.take_append_drop]
    conv_rhs => rw [e, cabledWidth_append, cabledWidth_cons]
    have := List.mem_range.1 hq
    simp only [Option.elim_some] at this
    omega

/-- The labels of the bands on a line. -/
def bandsAt (u : List (TangleStrand r)) (x : ℕ → S) (a : ℕ) : List S :=
  bandList (up u a) (parallelLabels m u x a)

/-- The labels `ψ` at the four sides of a grid of crossings with the labels `κ`, each read
counterclockwise. -/
def GridLabels (A B : ℕ) (κ : ℕ → Fin 4 → S) (ψ : Fin 4 → List S) : Prop :=
  ∃ H V : ℕ → ℕ → S,
    (∀ a < A, ∀ b < B, κ ((A - 1 - a) * B + b) = ![H a b, V (a + 1) b, H a (b + 1), V a b]) ∧
    ψ = ![(List.range A).map (H · 0), (List.range B).map (V A),
      ((List.range A).map (H · B)).reverse, ((List.range B).map (V 0)).reverse]

/-- The numbers of parallels of the two strands of each crossing. -/
def gridSizes (ls : List (TangleLayer r)) : List (ℕ × ℕ) :=
  ls.flatMap fun l => match l.2.1 with
    | .inr (.inr (.inr (x, y, _))) => [(m x.1, m y.1)]
    | _ => []

/-- Labels in the opposite order. -/
theorem map_range_eq_reverse {f g : ℕ → S} {N : ℕ} (h : ∀ q < N, f q = g (N - 1 - q)) :
    (List.range N).map f = ((List.range N).map g).reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp [h i h1]

/-- The bands along a cabled layer. -/
theorem exists_isConstant_bandsAt (l : TangleLayer r) {N : ℕ}
    (hN : (l.dom TangleStrand.reverse PEmpty.elim).length = N)
    (h : (PlanarPiece.ofLayer l).place + (PlanarPiece.ofLayer l).ins ≤ N)
    {G : ℕ → ℕ → S} {κ : ℕ → Fin 4 → S} (hG : WordRel
      ((cabledPiece m l.2.1).map (PlanarPiece.move (cabledWidth m l.1))) G κ) :
    ∃ (f : ArcEnd (Fin (PlanarPiece.ofLayer l).crossings) (fun _ => 4)
        (N + (PlanarPiece.ofLayer l).after N) → Bool)
      (ψ : Fin (PlanarPiece.ofLayer l).crossings → Fin 4 → List S),
      IsDirection (pieceArcs (PlanarPiece.ofLayer l) h)
        (up (l.dom TangleStrand.reverse PEmpty.elim))
        (up (l.cod TangleStrand.reverse PEmpty.elim)) f ∧
      IsConstant (pieceArcs (PlanarPiece.ofLayer l) h)
        (bandsAt m (l.dom TangleStrand.reverse PEmpty.elim) (G 0))
        (bandsAt m (l.cod TangleStrand.reverse PEmpty.elim) (G (cabledPiece m l.2.1).length))
        (fun c d => bandList (!f (Sum.inr ⟨c, d⟩)) (ψ c d)) ∧
      ∀ c, ∃ s, gridSizes m [l] = [s] ∧ GridLabels s.1 s.2 κ (ψ c) := by
  obtain ⟨f, hf, -⟩ := exists_isDirection_pieceArcs l hN h
  obtain ⟨u, p, v⟩ := l
  rcases p with e | x | x | ⟨x, y, o⟩
  · exact e.elim
  · obtain ⟨h1, h2, h3⟩ := wordRel_nestedCaps (m x.1) (cabledWidth m u) hG
    have hL : (cabledPiece m (.inr (.inl x) : Piece (TangleStrand r) PEmpty)).length =
        m x.1 := by simp [cabledPiece, nestedCaps_eq]
    rw [hL]
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by
      have h' : u.length + 2 ≤ N := h
      omega⟩
    have hu : u.length ≤ k := by
      have h' : u.length + 2 ≤ k + 2 := h
      omega
    have hd : Layer.dom TangleStrand.reverse PEmpty.elim
        ((u, .inr (.inl x), v) : TangleLayer r) = u ++ [x.reverse, x] ++ v := rfl
    have hc : Layer.cod TangleStrand.reverse PEmpty.elim
        ((u, .inr (.inl x), v) : TangleLayer r) = u ++ v := by simp [Layer.cod, Piece.cod]
    rw [hd, hc]
    refine ⟨f, fun c => c.elim0, by rwa [hd, hc] at hf, ?_, fun c => c.elim0⟩
    refine ((isConstant_flatArcs_iff _ _ _ _).trans (constant_capAt_iff hu _ _)).2
      ⟨fun a ha => ?_, fun b hb => ?_, ?_⟩
    · rw [bandsAt, bandsAt, up_pair_of_lt _ _ _ _ ha, up_left _ ha, List.append_assoc,
        parallelLabels_left _ _ _ _ ha, parallelLabels_left _ _ _ _ ha,
        parallelLabels_congr m h1]
    · rw [bandsAt, bandsAt, up_pair_add, up_right, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 2, parallelLabels_right, parallelLabels_right]
      show bandList _ (parallelLabels m (x.reverse :: x :: v) _ (b + 1 + 1)) = _
      rw [parallelLabels_succ, parallelLabels_succ]
      refine congrArg (bandList _) (congrArg (parallelLabels m v · b) (funext fun q => ?_))
      have := h2 q
      rwa [show cabledWidth m u + 2 * m x.1 + q = cabledWidth m u + (m x.1 + (m x.1 + q)) by
        ring] at this
    · rw [bandsAt, bandsAt, up_pair_left, up_pair_right, List.append_assoc]
      have e0 := parallelLabels_right m u ([x.reverse, x] ++ v) (G 0) 0
      have e1 := parallelLabels_right m u ([x.reverse, x] ++ v) (G 0) 1
      rw [Nat.add_zero] at e0
      rw [e0, e1]
      show bandList _ (parallelLabels m (x.reverse :: x :: v) _ 0) =
        bandList _ (parallelLabels m (x.reverse :: x :: v) _ (0 + 1))
      rw [parallelLabels_zero, parallelLabels_succ, parallelLabels_zero]
      have e : (List.range (m x.1)).map (fun q => G 0 (cabledWidth m u + q)) =
          ((List.range (m x.1)).map fun q => G 0 (cabledWidth m u + (m x.1 + q))).reverse :=
        map_range_eq_reverse fun q hq => (h3 q hq).trans (congrArg (G 0) (by omega))
      exact (congrArg (bandList _) e).trans ((bandList_reverse _ _).trans
        (congrArg (bandList · _) (Bool.not_not _)))
  · obtain ⟨h1, h2, h3⟩ := wordRel_nestedCups (m x.1) (cabledWidth m u) hG
    have hL : (cabledPiece m (.inr (.inr (.inl x)) : Piece (TangleStrand r) PEmpty)).length =
        m x.1 := by simp [cabledPiece, nestedCups_eq]
    rw [hL]
    have hu : u.length ≤ N := h
    have hd : Layer.dom TangleStrand.reverse PEmpty.elim
        ((u, .inr (.inr (.inl x)), v) : TangleLayer r) = u ++ v := by simp [Layer.dom, Piece.dom]
    have hc : Layer.cod TangleStrand.reverse PEmpty.elim
        ((u, .inr (.inr (.inl x)), v) : TangleLayer r) = u ++ [x, x.reverse] ++ v := rfl
    rw [hd, hc]
    refine ⟨f, fun c => c.elim0, by rwa [hd, hc] at hf, ?_, fun c => c.elim0⟩
    refine ((isConstant_flatArcs_iff _ _ _ _).trans ((constant_flip_iff _ _ _).trans
      (constant_capAt_iff hu _ _))).2 ⟨fun a ha => ?_, fun b hb => ?_, ?_⟩
    · rw [bandsAt, bandsAt, up_pair_of_lt _ _ _ _ ha, up_left _ ha, List.append_assoc,
        parallelLabels_left _ _ _ _ ha, parallelLabels_left _ _ _ _ ha,
        parallelLabels_congr m h1]
    · rw [bandsAt, bandsAt, up_pair_add, up_right, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 2, parallelLabels_right, parallelLabels_right]
      show bandList _ (parallelLabels m (x :: x.reverse :: v) _ (b + 1 + 1)) = _
      rw [parallelLabels_succ, parallelLabels_succ]
      refine congrArg (bandList _) (congrArg (parallelLabels m v · b) (funext fun q => ?_))
      have := h2 q
      rwa [show cabledWidth m u + 2 * m x.1 + q = cabledWidth m u + (m x.1 + (m x.1 + q)) by
        ring] at this
    · rw [bandsAt, bandsAt, up_pair_left, up_pair_right, List.append_assoc]
      have e0 := parallelLabels_right m u ([x, x.reverse] ++ v) (G (m x.1)) 0
      have e1 := parallelLabels_right m u ([x, x.reverse] ++ v) (G (m x.1)) 1
      rw [Nat.add_zero] at e0
      rw [e0, e1]
      show bandList _ (parallelLabels m (x :: x.reverse :: v) _ 0) =
        bandList _ (parallelLabels m (x :: x.reverse :: v) _ (0 + 1))
      rw [parallelLabels_zero, parallelLabels_succ, parallelLabels_zero]
      have e : (List.range (m x.1)).map (fun q => G (m x.1) (cabledWidth m u + q)) =
          ((List.range (m x.1)).map fun q =>
            G (m x.1) (cabledWidth m u + (m x.1 + q))).reverse :=
        map_range_eq_reverse fun q hq => (h3 q hq).trans (congrArg (G (m x.1)) (by omega))
      exact (congrArg (bandList _) e).trans (bandList_reverse _ _)
  · obtain ⟨h1, h2, H, V, hH, hV, h3⟩ := wordRel_grid o (m y.1) (m x.1) (cabledWidth m u) hG
    have hL : (cabledPiece m
        (.inr (.inr (.inr (x, y, o))) : Piece (TangleStrand r) PEmpty)).length = m x.1 * m y.1 :=
      length_grid o _ _
    rw [hL]
    have hd : Layer.dom TangleStrand.reverse PEmpty.elim
        ((u, .inr (.inr (.inr (x, y, o))), v) : TangleLayer r) = u ++ [x, y] ++ v := rfl
    have hc : Layer.cod TangleStrand.reverse PEmpty.elim
        ((u, .inr (.inr (.inr (x, y, o))), v) : TangleLayer r) = u ++ [y, x] ++ v := rfl
    rw [hd] at hN
    rw [hd, hc]
    refine ⟨_, fun _ => ![(List.range (m x.1)).map (H · 0), (List.range (m y.1)).map (V (m x.1)),
      ((List.range (m x.1)).map (H · (m y.1))).reverse, ((List.range (m y.1)).map (V 0)).reverse],
      isDirection_crossingArcs u v x y h hN, ?_, fun _ => ⟨(m x.1, m y.1), rfl, H, V, h3, rfl⟩⟩
    have hp : ∀ (z t : TangleStrand r) (F : ℕ → S),
        (parallelLabels m (u ++ [z, t] ++ v) F u.length =
          (List.range (m z.1)).map fun q => F (cabledWidth m u + q)) ∧
        parallelLabels m (u ++ [z, t] ++ v) F (u.length + 1) =
          (List.range (m t.1)).map fun q => F (cabledWidth m u + (m z.1 + q)) := by
      intro z t F
      have e0 := parallelLabels_right m u ([z, t] ++ v) F 0
      have e1 := parallelLabels_right m u ([z, t] ++ v) F 1
      rw [Nat.add_zero] at e0
      rw [List.append_assoc]
      refine ⟨e0.trans (parallelLabels_zero m z (t :: v) _), e1.trans ?_⟩
      show parallelLabels m (z :: t :: v) _ (0 + 1) = _
      rw [parallelLabels_succ, parallelLabels_zero]
    have b0 : bandsAt m (u ++ [x, y] ++ v) (G 0) u.length =
        bandList x.2 ((List.range (m x.1)).map (H · 0)) := by
      rw [bandsAt, up_pair_left, (hp x y _).1]
      exact congrArg _ (List.map_congr_left fun q hq => (hH q (List.mem_range.1 hq)).1.symm)
    have b1 : bandsAt m (u ++ [x, y] ++ v) (G 0) (u.length + 1) =
        bandList y.2 ((List.range (m y.1)).map (V (m x.1))) := by
      rw [bandsAt, up_pair_right, (hp x y _).2]
      exact congrArg _ (List.map_congr_left fun q hq => ((hV q (List.mem_range.1 hq)).1.trans
        (congrArg (G 0) (Nat.add_assoc _ _ _))).symm)
    have b2 : bandsAt m (u ++ [y, x] ++ v) (G (m x.1 * m y.1)) (u.length + 1) =
        bandList x.2 ((List.range (m x.1)).map (H · (m y.1))) := by
      rw [bandsAt, up_pair_right, (hp y x _).2]
      exact congrArg _ (List.map_congr_left fun q hq => ((hH q (List.mem_range.1 hq)).2.trans
        (congrArg (G (m x.1 * m y.1)) (Nat.add_assoc _ _ _))).symm)
    have b3 : bandsAt m (u ++ [y, x] ++ v) (G (m x.1 * m y.1)) u.length =
        bandList y.2 ((List.range (m y.1)).map (V 0)) := by
      rw [bandsAt, up_pair_left, (hp y x _).1]
      exact congrArg _ (List.map_congr_left fun q hq => (hV q (List.mem_range.1 hq)).2.symm)
    refine (isConstant_crossingArcs_iff (n := N) (i := u.length) h _ _ _).2
      ⟨fun a ha => ?_, fun b hb => ?_, ?_⟩
    · rw [bandsAt, bandsAt, up_pair_of_lt _ _ _ _ ha, up_pair_of_lt _ _ _ _ ha, List.append_assoc,
        List.append_assoc, parallelLabels_left _ _ _ _ ha, parallelLabels_left _ _ _ _ ha,
        parallelLabels_congr m h1]
    · rw [bandsAt, bandsAt, up_pair_add, up_pair_add, List.append_assoc, List.append_assoc,
        Nat.add_assoc, Nat.add_comm 2, parallelLabels_right, parallelLabels_right]
      show bandList _ (parallelLabels m (x :: y :: v) _ (b + 1 + 1)) =
        bandList _ (parallelLabels m (y :: x :: v) _ (b + 1 + 1))
      rw [parallelLabels_succ, parallelLabels_succ, parallelLabels_succ, parallelLabels_succ]
      refine congrArg (bandList _) (congrArg (parallelLabels m v · b) (funext fun q => ?_))
      have := h2 q
      rw [show cabledWidth m u + m x.1 + m y.1 + q = cabledWidth m u + (m x.1 + (m y.1 + q)) by
        ring] at this
      exact this.trans (congrArg (G (m x.1 * m y.1)) (by ring))
    · rw [b0, b1, b2, b3]
      intro d
      fin_cases d
      · exact congrArg (bandList · _) (Bool.not_not _)
      · exact congrArg (bandList · _) (Bool.not_not _)
      · exact (bandList_reverse _ _).trans (congrArg (bandList · _) (Bool.not_not _))
      · exact (bandList_reverse _ _).trans (congrArg (bandList · _) (Bool.not_not _))

/-- The number of crossings in the first grids. -/
def gridOffset (L : List (ℕ × ℕ)) (c : ℕ) : ℕ := ((L.take c).map fun s => s.1 * s.2).sum

/-- The grids of the first layer and of the others. -/
theorem gridSizes_cons (l : TangleLayer r) (ls : List (TangleLayer r)) :
    gridSizes m (l :: ls) = gridSizes m [l] ++ gridSizes m ls := by
  simp [gridSizes]

/-- The crossings of a cabled layer. -/
theorem gridSizes_singleton (l : TangleLayer r) :
    (gridSizes m [l]).length = (PlanarPiece.ofLayer l).crossings ∧
      wordCrossings (cabledPiece m l.2.1) = ((gridSizes m [l]).map fun s => s.1 * s.2).sum := by
  obtain ⟨u, p, v⟩ := l
  rcases p with e | x | x | ⟨x, y, o⟩
  · exact e.elim
  · refine ⟨rfl, ?_⟩
    simp [cabledPiece, nestedCaps_eq, wordCrossings, List.map_map, Function.comp_def,
      PlanarPiece.crossings, gridSizes]
  · refine ⟨rfl, ?_⟩
    simp [cabledPiece, nestedCups_eq, wordCrossings, List.map_map, Function.comp_def,
      PlanarPiece.crossings, gridSizes]
  · exact ⟨rfl, (wordCrossings_grid o _ _).trans (Nat.add_zero _).symm⟩

/-- **The bands along a cabled diagram.** -/
theorem exists_isWordLabelling_bandsAt : ∀ (ls : List (TangleLayer r)) {N : ℕ}
    {u v : List (TangleStrand r)} (_ : u.length = N)
    (_ : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v)
    (hf : Fits N (ls.map PlanarPiece.ofLayer)) {G : ℕ → ℕ → S} {κ : ℕ → Fin 4 → S}
    (_ : WordRel (cabledWord m ls) G κ),
    ∃ (F : ℕ → ℕ → List S) (f : ArcEnd (Fin (wordCrossings (ls.map PlanarPiece.ofLayer)))
        (fun _ => 4) (N + wordAfter N (ls.map PlanarPiece.ofLayer)) → Bool)
      (ψ : Fin (wordCrossings (ls.map PlanarPiece.ofLayer)) → Fin 4 → List S),
      IsDirection (planarArcs N (ls.map PlanarPiece.ofLayer) hf) (up u) (up v) f ∧
      IsWordLabelling F N (ls.map PlanarPiece.ofLayer) hf
        (fun c d => bandList (!f (Sum.inr ⟨c, d⟩)) (ψ c d)) ∧
      (∀ c : Fin _, ∃ s, (gridSizes m ls)[(c : ℕ)]? = some s ∧
        GridLabels s.1 s.2 (fun k => κ (gridOffset (gridSizes m ls) c + k)) (ψ c)) ∧
      F ls.length = bandsAt m u (G 0) ∧
      ∀ s ≤ ls.length, ∃ w : List (TangleStrand r),
        IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u (ls.take s) w ∧
        F (ls.length - s) = bandsAt m w (G (cabledWord m (ls.take s)).length)
  | [], N, u, v, hN, h, _, G, κ, _ => by
    cases h
    refine ⟨fun _ => bandsAt m u (G 0), _, fun c => c.elim0,
      isDirection_flatArcs (TemperleyLiebB.Diagram.id N) _ _ ?_, trivial, fun c => c.elim0, rfl,
      fun s hs => ⟨u, by rw [List.take_nil]; rfl, ?_⟩⟩
    · rintro (i | i)
      · rfl
      · exact (Bool.not_not _).symm
    · rw [List.take_nil]
      rfl
  | l :: ls, N, _, v, hN, ⟨hu, h⟩, hf, G, κ, hG => by
    subst hu
    obtain ⟨hk, hk'⟩ := gridSizes_singleton m l
    rw [cabledWord, wordRel_append, wordCrossings_move, hk', List.length_map] at hG
    obtain ⟨g', ψ', hP, hP', hψ'⟩ := exists_isConstant_bandsAt m l hN hf.1 hG.1
    obtain ⟨F, g, ψ, hW, hW', hψ, hF, hl⟩ := exists_isWordLabelling_bandsAt ls
      ((length_cod l).trans (congrArg _ hN)) h hf.2 hG.2
    obtain ⟨f, hf', hup, hlow⟩ := exists_isDirection_stack hW hP
    simp only [Nat.zero_add] at hF
    let p := PlanarPiece.ofLayer l
    let w := ls.map PlanarPiece.ofLayer
    have hw : w.length = ls.length := List.length_map _
    let F' : ℕ → ℕ → List S := fun j =>
      if j = ls.length + 1 then bandsAt m (l.dom TangleStrand.reverse PEmpty.elim) (G 0) else F j
    have hF' : ∀ j ≤ ls.length, F j = F' j := fun j hj => (if_neg (by omega)).symm
    have hF0 : F' (ls.length + 1) = bandsAt m (l.dom TangleStrand.reverse PEmpty.elim) (G 0) :=
      if_pos rfl
    refine ⟨F', f, Fin.addCases ψ' ψ, hf', ⟨?_, ?_⟩, ?_, hF0, ?_⟩
    · rw [hw, hF0, ← hF' _ le_rfl, hF]
      convert hP' using 1
      funext c d
      exact congrArg₂ (fun (b : Bool) (z : Fin 4 → List S) => bandList (!b) (z d)) (hlow c d)
        (Fin.addCases_left c)
    · convert hW'.congr (F' := F') fun j hj => hF' j (hw ▸ hj) using 1
      funext c d
      exact congrArg₂ (fun (b : Bool) (z : Fin 4 → List S) => bandList (!b) (z d)) (hup c d)
        (Fin.addCases_right c)
    · have key : ∀ {A B : ℕ} {κ₁ κ₂ : ℕ → Fin 4 → S} {ψ₁ ψ₂ : Fin 4 → List S}, κ₁ = κ₂ →
          ψ₁ = ψ₂ → GridLabels A B κ₂ ψ₂ → GridLabels A B κ₁ ψ₁ := by
        rintro _ _ _ _ _ _ rfl rfl h
        exact h
      intro c
      rw [gridSizes_cons]
      refine Fin.addCases (m := p.crossings) (n := wordCrossings w) (fun c => ?_) (fun c => ?_) c
      · have hc : (c : ℕ) = 0 := by
          have h1 := c.isLt
          have h2 : p.crossings ≤ 1 := crossings_le_one p
          omega
        obtain ⟨s, hs, hs'⟩ := hψ' c
        refine ⟨s, ?_, key (funext fun k => congrArg κ ?_) (Fin.addCases_left c) hs'⟩
        · show (gridSizes m [l] ++ gridSizes m ls)[(c : ℕ)]? = some s
          rw [hs, hc]
          rfl
        · show gridOffset _ (c : ℕ) + k = k
          rw [hc]
          exact Nat.zero_add k
      · obtain ⟨s, hs, hs'⟩ := hψ c
        refine ⟨s, ?_, key (funext fun k => congrArg κ ?_) (Fin.addCases_right c) hs'⟩
        · show (gridSizes m [l] ++ gridSizes m ls)[p.crossings + (c : ℕ)]? = some s
          rw [List.getElem?_append_right (by rw [hk]; exact Nat.le_add_right _ _), hk,
            Nat.add_sub_cancel_left, hs]
        · show gridOffset _ (p.crossings + (c : ℕ)) + k = gridOffset (gridSizes m ls) c + k + _
          rw [gridOffset, gridOffset, ← hk, List.take_length_add_append, List.map_append,
            List.sum_append]
          ring
    · rintro (_ | s) hs
      · exact ⟨_, rfl, hF0⟩
      · have hs' : s ≤ ls.length := Nat.le_of_succ_le_succ hs
        obtain ⟨y, hy, hy'⟩ := hl s hs'
        have e : (l :: ls).length - (s + 1) = ls.length - s := by simp
        refine ⟨y, ⟨rfl, hy⟩, ?_⟩
        rw [e, ← hF' _ (Nat.sub_le _ _), hy', List.take_succ_cons, cabledWord, List.length_append,
          List.length_map, Nat.add_comm]

end RefinedNotions
