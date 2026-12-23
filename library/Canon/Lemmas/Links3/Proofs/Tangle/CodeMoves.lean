/-
Reidemeister moves on the codes of tangle diagrams, in two forms.
-/
import Canon.Lemmas.Links3.Tangle.ErasedCrossings

/-!
# Reidemeister moves on codes of tangle diagrams

The code `TangleB.PD` of a tangle diagram has a raw code `TangleB.PD.toRaw`, in which planarity is
forgotten.  The moves between raw codes, `TangleB.RawPD.IsCodeMove`, are the moves of
`Canon.Published3.Tangle.CodeMoves` between the codes.  The raw moves take no account of the
directions of the components without crossings.  This file compares the two for planar codes, and
`Canon.Lemmas.Links3.Proofs.Tangle.VirtualMoves` does so for all raw codes.

## Main results

* `Published3.Links.TangleMoves.trianglePerm_of_move`, `exists_isTriplePointMoveAt_iff`: moving a
  strand across a triangle.
* `Published3.Links.TangleMoves.exists_secondMove_iff`: the second move.
* `Published3.Links.TangleMoves.exists_thirdMove_iff`, `flipsOrientedTriangle_raw_iff`: the third
  move is `TangleB.RawPD.FlipsOrientedTriangle`, and back.
* `Published3.Links.TangleMoves.isStep_iff`: one step in a chain of moves.
-/

open TangleB Published3.TangleCode

namespace Published3.Links.TangleMoves

variable {a b : ℕ}

/-- The raw code of an oriented tangle diagram. -/
def raw (X : OrientedCode a b) : Σ D : RawPD a b, D.Orientation :=
  ⟨X.1.toRaw, X.2.toRaw⟩

/-- The relabelling of the darts of raw codes. -/
theorem dartMap_raw {R R' : RawPD a b} (f : R.Crossing → R'.Crossing) (r : R.Crossing → ZMod 4)
    (d : R.Dart) : RawPD.dartMap f r d = carry f r d := by
  rcases d with _ | _ <;> rfl

/-- The relabelling of the darts is the same in both kinds of codes. -/
theorem dartMap_eq {D D' : PD a b} (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4)
    (d : D.Dart) : RawPD.dartMap (D := D.toRaw) (D' := D'.toRaw) f r d = carry f r d :=
  dartMap_raw (R := D.toRaw) (R' := D'.toRaw) f r d

/-! ### Erased crossings -/

/-- Pulling strands straight in a code and in its raw code. -/
theorem straighten_eq (D : PD a b) {cs : List D.Crossing} (hcs : cs.Nodup) :
    (straighten D cs.reverse).2 = D.loops + D.toRaw.closedStrands cs ∧
      ∀ d : D.Dart, (∀ x ∈ cs, ∀ i, d ≠ .inl (x, i)) →
        (straighten D cs.reverse).1 d = D.toRaw.straightened cs d := by
  have hl : (cs.reverse.flatMap fun c : D.Crossing =>
      [((.inl (c, 0), .inl (c, 2)) : D.Dart × D.Dart), (.inl (c, 1), .inl (c, 3))]) =
        (strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl) := by
    rw [strandPairs, List.map_flatMap]
    rfl
  have hp : Diagram.pairPoints ((strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl)) =
      (Diagram.pairPoints (strandPairs cs.reverse)).map
        (Sum.inl : D.Crossing × ZMod 4 → D.Dart) := by
    rw [Diagram.pairPoints, List.flatMap_map, Diagram.pairPoints, List.map_flatMap]
    rfl
  have key := joinStep_foldl ((strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl))
    D.edge D.edge D.loops ∅ D.edge_edge D.edge_ne (fun _ _ => rfl) (fun _ _ h => h)
    (by rw [hp]; exact (nodup_strandPairs (List.nodup_reverse.2 hcs)).map Sum.inl_injective)
    (fun _ _ h => h)
  have hs := straightened_eq D.toRaw cs
  rw [straighten, hl]
  refine ⟨key.1.trans (congrArg _ hs.2.symm), fun d hd => (key.2 d (fun h => h) ?_).trans ?_⟩
  · rw [hp, List.mem_map]
    rintro ⟨x, hx, rfl⟩
    rw [mem_strandPairs, List.mem_reverse] at hx
    exact hd x.1 hx x.2 rfl
  · rw [hs.1]
    rfl

/-- Erasing crossings in oriented codes and in their raw codes. -/
theorem erases_iff {X Y : OrientedCode a b} {cs : List Y.1.Crossing} (hcs : cs.Nodup) :
    Erases Y cs.reverse X ↔
      Y.1.toRaw.ErasesCarrying cs X.1.toRaw Y.2.out X.2.out := by
  obtain ⟨h1, h2⟩ := straighten_eq Y.1 hcs
  have key (f : X.1.Crossing → Y.1.Crossing) (r : X.1.Crossing → ZMod 4)
      (hf : ∀ c, c ∈ cs ↔ ∀ k, f k ≠ c) (d : X.1.Dart) :
      (straighten Y.1 cs.reverse).1 (carry f r d) = Y.1.toRaw.straightened cs (carry f r d) := by
    refine h2 _ fun x hx i h => ?_
    rcases d with u | p
    · exact (hf x).1 hx u.1 (congrArg Prod.fst (Sum.inl_injective h))
    · exact Sum.inr_ne_inl h
  constructor
  · rintro ⟨hl, f, r, hf, hc, he, ho, hd⟩
    have hc' : ∀ c, c ∈ cs ↔ ∀ k, f k ≠ c := fun c => List.mem_reverse.symm.trans (hc c)
    exact ⟨f, r, ⟨hl.trans h1, hf, hc', fun d => (congrArg _ (dartMap_eq f r d)).trans
      ((key f r hc' d).symm.trans ((he d).trans (dartMap_eq f r _).symm)), ho⟩,
      fun d => (congrArg _ (dartMap_eq f r d)).trans (hd d)⟩
  · rintro ⟨f, r, ⟨hl, hf, hc, he, ho⟩, hd⟩
    exact ⟨hl.trans h1.symm, f, r, hf, fun c => List.mem_reverse.trans (hc c),
      fun d => (key f r hc d).trans ((congrArg _ (dartMap_eq f r d).symm).trans
        ((he d).trans (dartMap_eq f r _))), ho,
      fun d => (congrArg _ (dartMap_eq f r d).symm).trans (hd d)⟩

/-- A relabelling of an oriented code is one that erases no crossing. -/
theorem isoCarrying_iff {X Y : OrientedCode a b} :
    RawPD.IsoCarrying X.1.toRaw Y.1.toRaw X.2.out Y.2.out ↔ Erases Y [] X := by
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨e, r, he, ho, hd⟩
    exact ⟨e, r, e.injective, fun c => ⟨fun h => absurd h List.not_mem_nil,
      fun h => absurd (e.apply_symm_apply c) (h _)⟩,
      fun d => (congrArg _ (dartMap_eq e r d).symm).trans ((he d).trans (dartMap_eq e r _)), ho,
      fun d => (congrArg _ (dartMap_eq e r d).symm).trans (hd d)⟩
  · rintro ⟨f, r, hf, hc, he, ho, hd⟩
    have hs : Function.Surjective f := fun c => by
      by_contra h
      exact List.not_mem_nil ((hc c).2 fun k hk => h ⟨k, hk⟩)
    exact ⟨Equiv.ofBijective f ⟨hf, hs⟩, r,
      fun d => (congrArg _ (dartMap_eq f r d)).trans ((he d).trans (dartMap_eq f r _).symm), ho,
      fun d => (congrArg _ (dartMap_eq f r d)).trans (hd d)⟩

/-- If two diagrams have equally many closed components without crossings, and those of one are
among those of the other, then they are the same. -/
theorem loopsAmong_symm {X Y : OrientedCode a b} (hl : Y.1.loops = X.1.loops)
    (h : LoopsAmong Y X) : LoopsAmong X Y := by
  have hsum (Z : OrientedCode a b) : (Finset.univ.filter fun i => Z.2.loopDir i = true).card +
      (Finset.univ.filter fun i => Z.2.loopDir i = false).card = Z.1.loops := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => Z.2.loopDir i = true)
    simpa using this
  have h1 := h true
  have h2 := h false
  have h3 := hsum X
  have h4 := hsum Y
  intro s
  cases s <;> omega

/-! ### Triangles -/

/-- The exchange of the passages at a triangle is the same in both kinds of codes. -/
theorem trianglePerm_eq (D : PD a b) (x y z : D.Crossing × ZMod 4) :
    D.toRaw.trianglePerm x y z = Equiv.Perm.sumCongr (exchange D x y z) 1 := by
  have h (σ τ : Equiv.Perm (D.Crossing × ZMod 4)) :
      Equiv.Perm.sumCongr (σ * τ) (1 : Equiv.Perm (Fin a ⊕ Fin b)) =
        Equiv.Perm.sumCongr σ 1 * Equiv.Perm.sumCongr τ 1 :=
    (Equiv.Perm.sumCongr_mul σ 1 τ 1).symm
  simp only [exchange, h, Equiv.Perm.sumCongr_swap_one]
  rfl

/-- **The exchange of the passages at a triangle** tells where a third move takes the ends of the
arcs. -/
theorem trianglePerm_of_move {D D' : PD a b} {x y z : D.Crossing × ZMod 4}
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart}
    (h : IsTriplePointMoveAt D D' x y z e r Ψ) (d : D.Dart) :
    Ψ d = carry e r (D.toRaw.trianglePerm x y z d) := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := h
  rw [h, trianglePerm_eq]
  rfl

/-- The ends `x`, `y`, `z` are the corners of a triangle of the diagram whose strands lie in three
layers. -/
def IsTriangle (D : PD a b) (x y z : D.Crossing × ZMod 4) : Prop :=
  x.1 ≠ y.1 ∧ y.1 ≠ z.1 ∧ x.1 ≠ z.1 ∧ D.edge (.inl (next x)) = .inl y ∧
    D.edge (.inl (next y)) = .inl z ∧ D.edge (.inl (next z)) = .inl x ∧
    ¬ (D.isOver x = D.isOver y ∧ D.isOver y = D.isOver z)

/-- The bijection `e` of the crossings and the turns `r` of their ends take the raw code `R` to the
raw code `R'`. -/
def Relabels {R R' : RawPD a b} (e : R.Crossing ≃ R'.Crossing) (r : R.Crossing → ZMod 4) : Prop :=
  R.loops = R'.loops ∧ (∀ d, R'.edge (RawPD.dartMap e r d) = RawPD.dartMap e r (R.edge d)) ∧
    ∀ u : R.Crossing × ZMod 4, R'.isOver (e u.1, u.2 + r u.1) = R.isOver u

/-- **A third move** leads from a diagram to the diagram with a triangle flipped. -/
theorem exists_isTriplePointMoveAt_iff {D D' : PD a b} {x y z : D.Crossing × ZMod 4}
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} :
    (∃ Ψ, IsTriplePointMoveAt D D' x y z e r Ψ) ↔
      IsTriangle D x y z ∧ Relabels (R := D.toRaw.flipTriangle x y z) (R' := D'.toRaw) e r := by
  let τ : Equiv.Perm D.Dart := D.toRaw.trianglePerm x y z
  have hτ (u : D.Dart) : τ u = Sum.map (exchange D x y z) id u := by
    change D.toRaw.trianglePerm x y z u = _
    rw [trianglePerm_eq]
    rfl
  have hm (d : D.Dart) : RawPD.dartMap (D := D.toRaw.flipTriangle x y z) (D' := D'.toRaw) e r d =
      carry e r d := dartMap_raw _ _ _
  constructor
  · rintro ⟨Ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h11.symm, fun d => ?_, h8⟩
    have h (u : D.Dart) : Ψ u = carry e r (τ u) := by rw [h9, hτ]
    have h12 (d : D.Dart) : D'.edge (carry e r d) = carry e r (τ (D.edge (τ.symm d))) := by
      rw [← h, ← h10, h, τ.apply_symm_apply]
    exact (congrArg D'.edge (hm d)).trans ((h12 d).trans (hm _).symm)
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9, h10⟩
    refine ⟨fun u => carry e r (Sum.map (exchange D x y z) id u), h1, h2, h3, h4, h5, h6, h7, h10,
      fun u => rfl, fun u => ?_, h8.symm⟩
    have h : D'.edge (carry e r (τ u)) = carry e r (τ (D.edge (τ.symm (τ u)))) :=
      (congrArg D'.edge (hm _).symm).trans ((h9 (τ u)).trans (hm _))
    rwa [τ.symm_apply_apply, hτ, hτ] at h

/-! ### The moves -/

/-- The strands of a triangle lie in three layers if one of them passes over both others and another
one under both others. -/
theorem not_layers {D : PD a b} {x y z : D.Crossing × ZMod 4} (hx : D.isOver x = true)
    (hz : D.isOver z = false) : ¬ (D.isOver x = D.isOver y ∧ D.isOver y = D.isOver z) := by
  rintro ⟨h1, h2⟩
  rw [h1, h2, hz] at hx
  exact Bool.false_ne_true hx

/-- Adding a curl: some oriented form of the first move. -/
theorem addsOrientedCurl_iff {X Y : OrientedCode a b} :
    RawPD.AddsOrientedCurl (raw X) (raw Y) ↔ ∃ t, IsOrientedMove (.inl t) X Y := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨(Y.2.out (.inl x), _), x, hx, rfl, rfl, (erases_iff (List.nodup_singleton x.1)).2 h⟩
  · rintro ⟨⟨_, _⟩, x, hx, -, -, h⟩
    exact ⟨x, hx, (erases_iff (List.nodup_singleton x.1)).1 h⟩

/-- Adding two crossings: some oriented form of the second move. -/
theorem addsOrientedBigon_iff {X Y : OrientedCode a b} :
    RawPD.AddsOrientedBigon (raw X) (raw Y) ↔ ∃ t, IsOrientedMove (.inr (.inl t)) X Y := by
  have hn {x y : Y.1.Crossing × ZMod 4} (h : x.1 ≠ y.1) : [x.1, y.1].Nodup :=
    List.nodup_cons.2 ⟨fun h' => h (List.mem_singleton.1 h'), List.nodup_singleton _⟩
  constructor
  · rintro ⟨x, y, hxy, h1, h2, h3, h4, h⟩
    exact ⟨(_, _), x, y, hxy, h1, h2, h3, h4, rfl, rfl, (erases_iff (hn hxy)).2 h⟩
  · rintro ⟨⟨_, _⟩, x, y, hxy, h1, h2, h3, h4, -, -, h⟩
    exact ⟨x, y, hxy, h1, h2, h3, h4, (erases_iff (hn hxy)).1 h⟩

/-- Moving a strand across a triangle: some oriented form of the third move. -/
theorem flipsOrientedTriangle_iff {X Y : OrientedCode a b} :
    RawPD.FlipsOrientedTriangle (raw X) (raw Y) ↔ ∃ t, IsOrientedMove (.inr (.inr t)) X Y := by
  have hm {x y z : X.1.Crossing × ZMod 4} (e : X.1.Crossing ≃ Y.1.Crossing)
      (r : X.1.Crossing → ZMod 4) (d : X.1.Dart) :
      RawPD.dartMap (D := X.1.toRaw.flipTriangle x y z) (D' := Y.1.toRaw) e r d = carry e r d :=
    dartMap_raw _ _ _
  constructor
  · rintro ⟨x, y, z, h1, h2, h3, h4, h5, h6, h7, h8, hl, e, r, he, ho, hd⟩
    obtain ⟨Ψ, h⟩ := exists_isTriplePointMoveAt_iff.2
      ⟨⟨h1, h2, h3, h4, h5, h6, not_layers h7 h8⟩, hl, he, ho⟩
    exact ⟨(_, _, _), x, y, z, e, r, Ψ, h,
      fun d => (congrArg Y.2.out (hm e r d).symm).trans (hd d), h7, h8, rfl, rfl, rfl⟩
  · rintro ⟨⟨_, _, _⟩, x, y, z, e, r, Ψ, h, hd, h7, h8, -⟩
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, -⟩, hl, he, ho⟩ := exists_isTriplePointMoveAt_iff.1 ⟨Ψ, h⟩
    exact ⟨x, y, z, h1, h2, h3, h4, h5, h6, h7, h8, hl, e, r, he, ho,
      fun d => (congrArg Y.2.out (hm e r d)).trans (hd d)⟩

/-- **The second Reidemeister move.** -/
theorem exists_secondMove_iff {X Y : OrientedCode a b} :
    (∃ t, IsOrientedReidemeisterMove (.inr (.inl t)) X Y) ↔
      (RawPD.AddsOrientedBigon (raw X) (raw Y) ∧ LoopsAmong Y X) ∨
        (RawPD.AddsOrientedBigon (raw Y) (raw X) ∧ LoopsAmong X Y) := by
  rw [addsOrientedBigon_iff, addsOrientedBigon_iff, ← exists_and_right, ← exists_and_right,
    ← exists_or]
  rfl

/-- **The third Reidemeister move.**  Two diagrams differ by it exactly when a strand of the first
one has been moved across a triangle and the two have the same closed components without crossings,
with their directions. -/
theorem exists_thirdMove_iff {X Y : OrientedCode a b} :
    (∃ t, IsOrientedReidemeisterMove (.inr (.inr t)) X Y) ↔
      RawPD.FlipsOrientedTriangle (raw X) (raw Y) ∧ LoopsAmong Y X := by
  have h : (∃ t, IsOrientedReidemeisterMove (.inr (.inr t)) X Y) ↔
      (RawPD.FlipsOrientedTriangle (raw X) (raw Y) ∧ LoopsAmong Y X) ∨
        (RawPD.FlipsOrientedTriangle (raw Y) (raw X) ∧ LoopsAmong X Y) := by
    rw [flipsOrientedTriangle_iff, flipsOrientedTriangle_iff, ← exists_and_right,
      ← exists_and_right, ← exists_or]
    rfl
  refine h.trans ⟨fun h => h.elim id fun ⟨h₁, h₂⟩ => ⟨flipsOrientedTriangle_symm h₁, ?_⟩, Or.inl⟩
  obtain ⟨p, q, s, -, -, -, -, -, -, -, -, hl, -⟩ := h₁
  exact loopsAmong_symm hl.symm h₂

/-- **Moving a strand across a triangle** is the third Reidemeister move, for some choice of the
directions of the closed components without crossings. -/
theorem flipsOrientedTriangle_raw_iff {X Y : OrientedCode a b} :
    RawPD.FlipsOrientedTriangle (raw X) (raw Y) ↔ ∃ (l : Fin Y.1.loops → Bool) (t : _),
      IsOrientedReidemeisterMove (.inr (.inr t)) X ⟨Y.1, { Y.2 with loopDir := l }⟩ := by
  constructor
  · intro h
    have hl : X.1.loops = Y.1.loops := by
      obtain ⟨p, q, s, -, -, -, -, -, -, -, -, hl, -⟩ := h
      exact hl
    refine ⟨fun i => X.2.loopDir (Fin.cast hl.symm i), exists_thirdMove_iff.2 ⟨h, fun s => ?_⟩⟩
    exact (Finset.card_equiv (finCongr hl.symm) (by simp)).le
  · rintro ⟨l, h⟩
    exact (exists_thirdMove_iff.1 h).1

/-- **One step in a chain of moves.** -/
theorem isStep_iff {X Y : OrientedCode a b} :
    IsStep X Y ↔ (RawPD.IsCodeMove (raw X) (raw Y) ∧ LoopsAmong Y X) ∨
      (RawPD.IsCodeMove (raw Y) (raw X) ∧ LoopsAmong X Y) := by
  have hmove {X Y : OrientedCode a b} : RawPD.IsCodeMove (raw X) (raw Y) ↔
      Erases Y [] X ∨ ∃ τ, IsOrientedMove τ X Y := by
    rw [Sum.exists, Sum.exists, ← addsOrientedCurl_iff, ← addsOrientedBigon_iff,
      ← flipsOrientedTriangle_iff]
    exact or_congr_left isoCarrying_iff
  rw [hmove, hmove]
  constructor
  · rintro (h | ⟨τ, h | h⟩)
    · exact Or.inr ⟨Or.inl h.1, h.2⟩
    · exact Or.inl ⟨Or.inr ⟨τ, h.1⟩, h.2⟩
    · exact Or.inr ⟨Or.inr ⟨τ, h.1⟩, h.2⟩
  · rintro (⟨h | ⟨τ, h⟩, h'⟩ | ⟨h | ⟨τ, h⟩, h'⟩)
    · exact Or.inl ⟨isoCarrying_iff.1 (isoCarrying_symm (isoCarrying_iff.2 h)),
        loopsAmong_symm h.1.symm h'⟩
    · exact Or.inr ⟨τ, Or.inl ⟨h, h'⟩⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨τ, Or.inr ⟨h, h'⟩⟩

end Published3.Links.TangleMoves
