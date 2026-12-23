/-
The Whitney trick for sliced tangle diagrams: two curls on opposite sides of a strand cancel.
-/
import Canon.Diagram.StripTangle

/-!
# The Whitney trick for sliced tangle diagrams

Up to regular isotopy, a strand with a curl on its right and, below it, a curl with the opposite
crossing on its left is a vertical strand: the writhe of the two curls is zero, and so is the
rotation of the strand.  The first Reidemeister move is not needed for this.  The isotopy is written
out as a chain of moves of sliced diagrams.

## Main results

* `Published3.WhitneyTrick.mk_curl_crossPos`, `Published3.WhitneyTrick.mk_curl_crossNeg`: the trick,
  for both signs.
-/

namespace Published3

namespace WhitneyTrick

open Diagram Diagram.Sliced StripTangle

/-- A move between the rows `u` and `v`, with `l` vertical strands on the left and `r` on the
right, does not change the tangle. -/
theorem move {n : ℕ} {L R : List (List Elementary)} (h : IsLocalRegularMove L R)
    (u v : List (List Elementary)) (l r : ℕ)
    (hw : IsSliced (u ++ L.map (pad l r) ++ v) n n := by decide)
    (hw' : IsSliced (u ++ R.map (pad l r) ++ v) n n := by decide) :
    mk (u ++ L.map (pad l r) ++ v) hw = mk (u ++ R.map (pad l r) ++ v) hw' :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨u, v, L, R, l, r, h, rfl, rfl⟩)

/-- A move that leads to a row of `k` vertical strands: the row may be left out. -/
theorem remove {n k : ℕ} {L : List (List Elementary)}
    (h : IsLocalRegularMove L [List.replicate k Elementary.id]) (u v : List (List Elementary))
    (l r : ℕ) (hw : IsSliced (u ++ L.map (pad l r) ++ v) n n := by decide)
    (hw' : IsSliced (u ++ [List.replicate k Elementary.id].map (pad l r) ++ v) n n := by decide)
    (hw'' : IsSliced (u ++ v) n n := by decide) :
    mk (u ++ L.map (pad l r) ++ v) hw = mk (u ++ v) hw'' := by
  refine (move h u v l r hw hw').trans ?_
  refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨u, v, [[]], [], l + k, r, Or.inl (by decide), ?_,
    by simp⟩)
  change u ++ [pad l r (List.replicate k Elementary.id)] ++ v = u ++ [pad (l + k) r []] ++ v
  simp only [pad, List.replicate_add, List.append_nil]

/-- Two rows on different strands may exchange their heights. -/
theorem exchange {n : ℕ} (u : List (List Elementary)) (s₁ s₂ : List Elementary)
    (v : List (List Elementary))
    (hw : IsSliced (u ++ [s₁ ++ List.replicate (simpleEnds s₂ true) Elementary.id,
      List.replicate (simpleEnds s₁ false) Elementary.id ++ s₂] ++ v) n n := by decide)
    (hw' : IsSliced (u ++ [List.replicate (simpleEnds s₁ true) Elementary.id ++ s₂,
      s₁ ++ List.replicate (simpleEnds s₂ false) Elementary.id] ++ v) n n := by decide)
    (hw'' : IsSliced (u ++ [s₁ ++ s₂] ++ v) n n := by decide) :
    mk _ hw = mk _ hw' := by
  have e : ∀ w : List (List Elementary), w.map (pad 0 0) = w := fun w => by
    simp [show pad 0 0 = id from funext fun s => by simp [pad]]
  have h₁ : IsRegularMove (u ++ [s₁ ++ s₂] ++ v)
      (u ++ [s₁ ++ List.replicate (simpleEnds s₂ true) Elementary.id,
        List.replicate (simpleEnds s₁ false) Elementary.id ++ s₂] ++ v) :=
    ⟨u, v, [s₁ ++ s₂], _, 0, 0, Or.inr ⟨s₁, s₂, rfl, Or.inl rfl⟩, by rw [e], by rw [e]⟩
  have h₂ : IsRegularMove (u ++ [s₁ ++ s₂] ++ v)
      (u ++ [List.replicate (simpleEnds s₁ true) Elementary.id ++ s₂,
        s₁ ++ List.replicate (simpleEnds s₂ false) Elementary.id] ++ v) :=
    ⟨u, v, [s₁ ++ s₂], _, 0, 0, Or.inr ⟨s₁, s₂, rfl, Or.inr rfl⟩, by rw [e], by rw [e]⟩
  exact Quotient.sound (Relation.EqvGen.trans _ ⟨_, hw''⟩ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h₁)) (Relation.EqvGen.rel _ _ h₂))

/-- The second Reidemeister move. -/
theorem second : IsLocalRegularMove [[.crossPos], [.crossNeg]] [List.replicate 2 .id] :=
  Or.inl (by decide)

/-- The second Reidemeister move, with the other crossing above. -/
theorem second' : IsLocalRegularMove [[.crossNeg], [.crossPos]] [List.replicate 2 .id] :=
  Or.inl (by decide)

/-- The third Reidemeister move. -/
theorem third : IsLocalRegularMove [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]]
    [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] :=
  Or.inl (by decide)

/-- A maximum followed by a minimum on its right. -/
theorem zigzag : IsLocalRegularMove [[.max, .id], [.id, .min]] [List.replicate 1 .id] :=
  Or.inl (by decide)

/-- A maximum followed by a minimum on its left. -/
theorem zigzag' : IsLocalRegularMove [[.id, .max], [.min, .id]] [List.replicate 1 .id] :=
  Or.inl (by decide)

/-- The crossing `crossPos` pushed over a maximum. -/
theorem turn : IsLocalRegularMove [[.id, .max], [.crossPos, .id]] [[.max, .id], [.id, .crossNeg]] :=
  Or.inl (by decide)

/-- The crossing `crossNeg` pushed over a maximum. -/
theorem turn' :
    IsLocalRegularMove [[.id, .max], [.crossNeg, .id]] [[.max, .id], [.id, .crossPos]] :=
  Or.inl (by decide)

/-- **The Whitney trick**: a curl with the crossing `crossPos` on the right of a strand and, below
it, a curl with the crossing `crossNeg` on the left cancel up to regular isotopy. -/
theorem mk_curl_crossPos :
    mk [[.id, .max], [.crossPos, .id], [.id, .min], [.max, .id], [.id, .crossNeg], [.min, .id]]
      (by decide) = (1 : StripTangle 1) :=
  (exchange [[.id, .max], [.crossPos, .id]] [.max, .id] [.min] [[.id, .crossNeg],
    [.min, .id]]).symm.trans <|
  (exchange [[.id, .max]] [.max] [.crossPos, .id] [[.id, .id, .id, .min], [.id, .crossNeg],
    [.min, .id]]).symm.trans <|
  (exchange [] [.max, .id] [.max] [[.id, .id, .crossPos, .id], [.id, .id, .id, .min],
    [.id, .crossNeg], [.min, .id]]).symm.trans <|
  (exchange [[.max, .id], [.id, .id, .id, .max], [.id, .id, .crossPos, .id]] [.id, .crossNeg]
    [.min] [[.min, .id]]).symm.trans <|
  (exchange [[.max, .id], [.id, .id, .id, .max], [.id, .id, .crossPos, .id],
    [.id, .crossNeg, .id, .id]] [.min, .id] [.min] []).symm.trans <|
  (remove second' [[.max, .id]] [[.id, .id, .id, .max], [.id, .id, .crossPos, .id],
    [.id, .crossNeg, .id, .id], [.min, .id, .id, .id], [.id, .min]] 1 0).symm.trans <|
  (move turn [[.max, .id], [.id, .crossNeg], [.id, .crossPos]] [[.id, .crossNeg, .id, .id],
    [.min, .id, .id, .id], [.id, .min]] 2 0).trans <|
  (exchange [[.max, .id], [.id, .crossNeg], [.id, .crossPos], [.id, .id, .max, .id]]
    [.id, .crossNeg] [.crossNeg] [[.min, .id, .id, .id], [.id, .min]]).symm.trans <|
  (exchange [[.max, .id], [.id, .crossNeg], [.id, .crossPos], [.id, .id, .max, .id],
    [.id, .crossNeg, .id, .id]] [.min, .id] [.crossNeg] [[.id, .min]]).symm.trans <|
  (move turn [] [[.id, .crossPos], [.id, .id, .max, .id], [.id, .crossNeg, .id, .id],
    [.min, .id, .id, .id], [.id, .crossNeg], [.id, .min]] 0 0).symm.trans <|
  (move turn' [[.id, .max], [.crossPos, .id], [.id, .crossPos]] [[.min, .id, .id, .id],
    [.id, .crossNeg], [.id, .min]] 1 1).trans <|
  (exchange [[.id, .max], [.crossPos, .id], [.id, .crossPos], [.id, .max, .id, .id]] [.min]
    [.crossPos, .id] [[.id, .crossNeg], [.id, .min]]).symm.trans <|
  (remove zigzag' [[.id, .max], [.crossPos, .id], [.id, .crossPos]] [[.crossPos, .id],
    [.id, .crossNeg], [.id, .min]] 0 2).trans <|
  (move third [[.id, .max]] [[.id, .crossNeg], [.id, .min]] 0 0).trans <|
  (remove second [[.id, .max], [.id, .crossPos], [.crossPos, .id]] [[.id, .min]] 1 0).trans <|
  (remove zigzag' [[.id, .max], [.id, .crossPos]] [[.crossPos, .id], [.id, .min]] 0 2).symm.trans
    <|
  (exchange [[.id, .max], [.id, .crossPos], [.id, .max, .id, .id]] [.min] [.crossPos, .id]
    [[.id, .min]]).trans <|
  (exchange [[.id, .max], [.id, .crossPos], [.id, .max, .id, .id], [.id, .id, .crossPos, .id]]
    [.min, .id] [.min] []).trans <|
  (move turn' [[.id, .max], [.id, .crossPos]] [[.id, .id, .id, .min], [.min, .id]] 1 1).symm.trans
    <|
  (exchange [[.id, .max], [.id, .crossPos], [.id, .id, .max, .id]] [.id, .crossNeg] [.min]
    [[.min, .id]]).trans <|
  (remove zigzag [[.id, .max], [.id, .crossPos]] [[.id, .crossNeg], [.min, .id]] 2 0).trans <|
  (remove second [[.id, .max]] [[.min, .id]] 1 0).trans <|
  (remove zigzag' [] [] 0 0)

/-- **The Whitney trick**: a curl with the crossing `crossNeg` on the right of a strand and, below
it, a curl with the crossing `crossPos` on the left cancel up to regular isotopy. -/
theorem mk_curl_crossNeg :
    mk [[.id, .max], [.crossNeg, .id], [.id, .min], [.max, .id], [.id, .crossPos], [.min, .id]]
      (by decide) = (1 : StripTangle 1) :=
  (exchange [[.id, .max], [.crossNeg, .id]] [.max, .id] [.min] [[.id, .crossPos],
    [.min, .id]]).symm.trans <|
  (exchange [[.id, .max]] [.max] [.crossNeg, .id] [[.id, .id, .id, .min], [.id, .crossPos],
    [.min, .id]]).symm.trans <|
  (exchange [] [.max, .id] [.max] [[.id, .id, .crossNeg, .id], [.id, .id, .id, .min],
    [.id, .crossPos], [.min, .id]]).symm.trans <|
  (exchange [[.max, .id], [.id, .id, .id, .max], [.id, .id, .crossNeg, .id]] [.id, .crossPos]
    [.min] [[.min, .id]]).symm.trans <|
  (exchange [[.max, .id], [.id, .id, .id, .max], [.id, .id, .crossNeg, .id],
    [.id, .crossPos, .id, .id]] [.min, .id] [.min] []).symm.trans <|
  (remove second [[.max, .id], [.id, .id, .id, .max], [.id, .id, .crossNeg, .id],
    [.id, .crossPos, .id, .id], [.min, .id, .id, .id]] [[.id, .min]] 0 1).symm.trans <|
  (move turn' [[.max, .id]] [[.id, .crossPos, .id, .id], [.min, .id, .id, .id], [.crossPos, .id],
    [.crossNeg, .id], [.id, .min]] 2 0).trans <|
  (exchange [[.max, .id], [.id, .id, .max, .id]] [.id, .crossPos] [.crossPos]
    [[.min, .id, .id, .id], [.crossPos, .id], [.crossNeg, .id], [.id, .min]]).symm.trans <|
  (exchange [[.max, .id], [.id, .id, .max, .id], [.id, .crossPos, .id, .id]] [.min, .id]
    [.crossPos] [[.crossPos, .id], [.crossNeg, .id], [.id, .min]]).symm.trans <|
  (move turn [[.max, .id]] [[.min, .id, .id, .id], [.id, .crossPos], [.crossPos, .id],
    [.crossNeg, .id], [.id, .min]] 1 1).trans <|
  (exchange [[.max, .id], [.id, .max, .id, .id]] [.min] [.crossNeg, .id] [[.id, .crossPos],
    [.crossPos, .id], [.crossNeg, .id], [.id, .min]]).symm.trans <|
  (remove zigzag' [[.max, .id]] [[.crossNeg, .id], [.id, .crossPos], [.crossPos, .id],
    [.crossNeg, .id], [.id, .min]] 0 2).trans <|
  (remove zigzag' [[.max, .id], [.crossNeg, .id], [.id, .crossPos], [.crossPos, .id]]
    [[.crossNeg, .id], [.id, .min]] 0 2).symm.trans <|
  (exchange [[.max, .id], [.crossNeg, .id], [.id, .crossPos], [.crossPos, .id],
    [.id, .max, .id, .id]] [.min] [.crossNeg, .id] [[.id, .min]]).trans <|
  (exchange [[.max, .id], [.crossNeg, .id], [.id, .crossPos], [.crossPos, .id],
    [.id, .max, .id, .id], [.id, .id, .crossNeg, .id]] [.min, .id] [.min] []).trans <|
  (move turn [[.max, .id], [.crossNeg, .id], [.id, .crossPos], [.crossPos, .id]]
    [[.id, .id, .id, .min], [.min, .id]] 1 1).symm.trans <|
  (exchange [[.max, .id], [.crossNeg, .id], [.id, .crossPos], [.crossPos, .id],
    [.id, .id, .max, .id]] [.id, .crossPos] [.min] [[.min, .id]]).trans <|
  (remove zigzag [[.max, .id], [.crossNeg, .id], [.id, .crossPos], [.crossPos, .id]]
    [[.id, .crossPos], [.min, .id]] 2 0).trans <|
  (move third [[.max, .id], [.crossNeg, .id]] [[.min, .id]] 0 0).symm.trans <|
  (remove second' [[.max, .id]] [[.id, .crossPos], [.crossPos, .id], [.min, .id]] 0 1).trans <|
  (move turn' [] [[.crossPos, .id], [.min, .id]] 0 0).symm.trans <|
  (remove second' [[.id, .max]] [[.min, .id]] 0 1).trans <|
  (remove zigzag' [] [] 0 0)

end WhitneyTrick

end Published3
