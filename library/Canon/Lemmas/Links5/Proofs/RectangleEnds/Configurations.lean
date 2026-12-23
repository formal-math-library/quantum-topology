/-
Broken rectangles, their classes and their neighbourhoods.
-/
import Canon.Lemmas.Links5.Proofs.RectangleClass
import Canon.Lemmas.Links5.Proofs.RectangleEnds.Classes
import Canon.Lemmas.Links5.Proofs.RectangleEnds.Neighbourhoods
import Canon.Lemmas.Published5.BrokenRectangles

/-!
# The classes of broken rectangles

A disc at a vertex of a rectangle, or two triangles, that are spliced to a class of rectangles are
the limit of Whitney rectangles, and only of rectangles that are finally in this class.

## Main definitions

* `Links5.IsConfiguration`: the sequences and the neighbourhoods of a broken rectangle of a class.

## Main results

* `Links5.isConfiguration_first`, `…second`, `…third`, `…last`: a disc at one of the vertices.
* `Links5.isConfiguration_tall`, `Links5.isConfiguration_flat`: two triangles.
-/

open Set Filter Metric Topology FloerAnalysis HeegaardFloer
open FloerAnalysis.CloseMaps (JoinsCloseMaps)
open FloerAnalysis.StripPath (topPoint bottomPoint)
open scoped Real

noncomputable section

namespace Links5

variable {X : Type*} [MetricSpace X] {Ta Tb Tc Td : Set X} {x y z v w : X}

/-- The published quarter turn takes at `i z` the value at `z`. -/
theorem isTurned_quarterTurn (u : C(closedBall (0 : ℂ) 1, X)) :
    Published5.IsTurned u (Published5.quarterTurn u) := fun z z' h => congrArg u <| by
  refine Subtype.ext ?_
  change -Complex.I * (z' : ℂ) = z
  rw [h, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- The sequences `L` are those that converge to a broken rectangle of the class `k`, and the sets
`N ε` are its neighbourhoods. -/
structure IsConfiguration (L : Set (ℕ → ℝ × C(closedBall (0 : ℂ) 1, X)))
    (N : ℝ → Set (ℝ × C(closedBall (0 : ℂ) 1, X))) (k : RectangleClass Ta Tb Tc Td x y z v) : Prop
    extends IsNhdFamily L N where
  /-- Whitney rectangles converge to it. -/
  exists_seq : ∃ p : ℕ → Published5.WhitneyRectangle Ta Tb Tc Td x y z v, (fun n => (p n).1) ∈ L
  /-- The rectangles near it are in the class. -/
  class_eq : ∃ ε > 0, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (u : C(closedBall (0 : ℂ) 1, X))
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td x y z v) u),
    (ℓ, u) ∈ N ε → rectangleClassAt (tanh_heights hℓ) u hu = k

section Sequences

variable {L : Set (ℕ → ℝ × C(closedBall (0 : ℂ) 1, X))}
  {N : ℝ → Set (ℝ × C(closedBall (0 : ℂ) 1, X))} {k : RectangleClass Ta Tb Tc Td x y z v}
  {φ : Published5.RectangleClass Ta Tb Tc Td x y z v}

/-- A limit of rectangles of a class is a broken rectangle of this class. -/
theorem IsConfiguration.class_eq_of_mem (h : IsConfiguration L N k)
    {p : ℕ → Published5.WhitneyRectangle Ta Tb Tc Td x y z v} (hp : (fun n => (p n).1) ∈ L)
    (hφ : ∀ n, Quotient.mk _ (p n) = φ) : rectangleClassEquiv _ _ _ _ _ _ _ _ φ = k := by
  obtain ⟨ε, hε, hc⟩ := h.class_eq
  obtain ⟨n, hn⟩ := ((h.mem_iff _ fun n => (p n).2.1).1 hp ε hε).exists
  rw [← hφ n]
  exact hc _ (p n).2.1 _ (isWhitneyRectangle_iff.1 (p n).2).2 hn

/-- A broken rectangle of a class is a limit of rectangles of this class. -/
theorem IsConfiguration.exists_seq_of_class
    (h : IsConfiguration L N (rectangleClassEquiv _ _ _ _ _ _ _ _ φ)) :
    ∃ p : ℕ → Published5.WhitneyRectangle Ta Tb Tc Td x y z v,
      (∀ n, Quotient.mk _ (p n) = φ) ∧ (fun n => (p n).1) ∈ L := by
  obtain ⟨p, hp⟩ := h.exists_seq
  obtain ⟨ε, hε, hc⟩ := h.class_eq
  have hp' := (h.mem_iff _ fun n => (p n).2.1).1 hp
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hp' ε hε)
  refine ⟨fun n => p (n + M), fun n => (rectangleClassEquiv _ _ _ _ _ _ _ _).injective
    (hc _ (p (n + M)).2.1 _ (isWhitneyRectangle_iff.1 (p (n + M)).2).2 (hM _ (by omega))),
    (h.mem_iff _ fun n => (p (n + M)).2.1).2 fun ε hε =>
      (tendsto_add_atTop_nat M).eventually (hp' ε hε)⟩

end Sequences

variable [CompactSpace X] (ha : IsClosed Ta) (hb : IsClosed Tb) (hc : IsClosed Tc)
  (hd : IsClosed Td) {N : Set (X × X)} (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N)
  (hdiag : ∀ p, (p, p) ∈ N)
include ha hb hc hd hN hopen hdiag

section Disc

variable {q : ℝ × C(closedBall (0 : ℂ) 1, X)} {u : C(closedBall (0 : ℂ) 1, X)} (hq : 0 < q.1)
  (hu : ∃ z z', u z ≠ u z')
include hu

/-- **A disc at the first vertex.** -/
theorem isConfiguration_first (hD : IsWhitneyDisk Ta Tb x w u)
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * q.1)) Ta Tb Tc Td w y z v) q.2) :
    IsConfiguration {p | Published5.BreaksAtVertex u q p 0 1}
      (vertexEndSet Prod.snd Prod.fst 0 q.1 q.2 (Duality.halfTurn u))
      (spliceRectangleFirst (Quot.mk _ ⟨u, hD⟩) (rectangleClassAt (tanh_heights hq) q.2 hU)) where
  __ := isNhdFamily_vertex hq 0 hu ((hD.2.1 topPoint rfl).trans (apply_rectangleVertex hU 0).symm)
  exists_seq := by
    simpa only [mem_ofPred_eq, Published5.BreaksAtVertex, breaksInto_iff_isBroken] using
      (Published5.exists_breaks_first_iff ha hb hc hd hq).2
        ⟨w, hD, isWhitneyRectangle_iff.2 ⟨hq, hU⟩⟩
  class_eq := exists_class_eq_spliceFirst hN hopen hdiag hq hU hD

/-- **A disc at the second vertex.** -/
theorem isConfiguration_second (hD : IsWhitneyDisk Tb Tc y w u)
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * q.1)) Ta Tb Tc Td x w z v) q.2) :
    IsConfiguration {p | Published5.BreaksAtVertex u q p 1 2}
      (vertexEndSet Prod.snd Prod.fst 1 q.1 q.2 (Duality.halfTurn u))
      (spliceRectangleSecond (Quot.mk _ ⟨u, hD⟩) (rectangleClassAt (tanh_heights hq) q.2 hU)) where
  __ := isNhdFamily_vertex hq 1 hu ((hD.2.1 topPoint rfl).trans (apply_rectangleVertex hU 1).symm)
  exists_seq := by
    simpa only [mem_ofPred_eq, Published5.BreaksAtVertex, breaksInto_iff_isBroken] using
      (Published5.exists_breaks_second_iff ha hb hc hd isTurned_quarterTurn hq).2
        ⟨w, hD, isWhitneyRectangle_iff.2 ⟨hq, hU⟩⟩
  class_eq := exists_class_eq_spliceSecond hN hopen hdiag hq hU hD

/-- **A disc at the third vertex.** -/
theorem isConfiguration_third (hD : IsWhitneyDisk Tc Td z w u)
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * q.1)) Ta Tb Tc Td x y w v) q.2) :
    IsConfiguration {p | Published5.BreaksAtVertex u q p 2 3}
      (vertexEndSet Prod.snd Prod.fst 2 q.1 q.2 (Duality.halfTurn u))
      (spliceRectangleThird (Quot.mk _ ⟨u, hD⟩) (rectangleClassAt (tanh_heights hq) q.2 hU)) where
  __ := isNhdFamily_vertex hq 2 hu ((hD.2.1 topPoint rfl).trans (apply_rectangleVertex hU 2).symm)
  exists_seq := by
    simpa only [mem_ofPred_eq, Published5.BreaksAtVertex, breaksInto_iff_isBroken] using
      (Published5.exists_breaks_third_iff ha hb hc hd isTurned_quarterTurn hq).2
        ⟨w, hD, isWhitneyRectangle_iff.2 ⟨hq, hU⟩⟩
  class_eq := exists_class_eq_spliceThird hN hopen hdiag hq hU hD

/-- **A disc at the last vertex.** -/
theorem isConfiguration_last (hD : IsWhitneyDisk Ta Td w v u)
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * q.1)) Ta Tb Tc Td x y z w) q.2) :
    IsConfiguration {p | Published5.BreaksAtVertex u q p 0 3}
      (vertexEndSet Prod.snd Prod.fst 3 q.1 q.2 u)
      (spliceRectangleLast (rectangleClassAt (tanh_heights hq) q.2 hU) (Quot.mk _ ⟨u, hD⟩)) where
  __ := isNhdFamily_last hu (((hU topPoint (by simp [topPoint])).2.2.2.1 rfl).trans
    (hD.1 bottomPoint rfl).symm)
  exists_seq := by
    simpa only [mem_ofPred_eq, Published5.BreaksAtVertex, breaksInto_iff_isBroken] using
      (Published5.exists_breaks_fourth_iff ha hb hc hd hq).2
        ⟨w, hD, isWhitneyRectangle_iff.2 ⟨hq, hU⟩⟩
  class_eq := exists_class_eq_spliceLast hN hopen hdiag hq hU hD

end Disc

variable {f g : C(closedBall (0 : ℂ) 1, X)}

/-- **Two triangles in tall rectangles.** -/
theorem isConfiguration_tall (hf : IsWhitneyTriangle Ta Tb Tc x y w f)
    (hg : IsWhitneyTriangle Ta Tc Td w z v g) :
    IsConfiguration {p | Published5.BreaksTall f g p} (neckEndSet Prod.snd Prod.fst f g)
      (spliceFirstPair (Quot.mk _ ⟨f, hf⟩) (Quot.mk _ ⟨g, hg⟩)) where
  __ := isNhdFamily_tall ((hf.2.2.1 topPoint rfl).trans (hg.1 bottomPoint rfl).symm)
  exists_seq := by
    simpa only [mem_ofPred_eq, Published5.BreaksTall, breaksInto_iff_isBroken] using
      (Published5.exists_breaks_tall_iff ha hb hc hd).2 ⟨w, hf, hg⟩
  class_eq := exists_class_eq_spliceFirstPair hN hopen hdiag hf hg

/-- **Two triangles in flat rectangles.** -/
theorem isConfiguration_flat (hf : IsWhitneyTriangle Tb Tc Td y z w f)
    (hg : IsWhitneyTriangle Ta Tb Td x w v g) :
    IsConfiguration {p | Published5.BreaksFlat f g p}
      (lowerNeckEndSet Prod.snd Prod.fst f (turnedUpperTriangle g))
      (spliceSecondPair (Quot.mk _ ⟨f, hf⟩) (Quot.mk _ ⟨g, hg⟩)) where
  __ := isNhdFamily_flat ((hf.2.2.1 topPoint rfl).trans (hg.2.1 _ coe_heightPoint_zero).symm)
  exists_seq := by
    have h : Published5.dualHeight = fun h => -Published5.turnHeight h :=
      funext fun h => neg_div _ _
    simpa only [mem_ofPred_eq, Published5.BreaksFlat, breaksInto_iff_isBroken, h] using
      (Published5.exists_breaks_flat_iff ha hb hc hd isTurned_quarterTurn).2 ⟨w, hf, hg⟩
  class_eq := exists_class_eq_spliceSecondPair hN hopen hdiag hf hg

end Links5

end
