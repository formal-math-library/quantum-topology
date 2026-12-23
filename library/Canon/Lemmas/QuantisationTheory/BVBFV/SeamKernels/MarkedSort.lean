/-
Lists of marked variables brought to residual variables followed by fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.GraphTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.LeafPairs

/-!
# Sorting marked variables

Up to a Koszul sign a list of marked variables is one of residual variables followed by fields,
whatever stands before it.  Marks move along with graphs transported between lists with the same
vertices.

## Main results

* `QuantisationTheory.BVBFV.seamMarked_move_block`: a block moves past another.
* `QuantisationTheory.BVBFV.exists_seamMarked_sort`: the sorted list.
* `QuantisationTheory.BVBFV.respectsMarks_graphTransport`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- Koszul signs multiply to a Koszul sign. -/
theorem koszulSign_mul_koszulSign {R : Type*} [CommRing R] (a b c d : ℤ) :
    koszulSign R a b * koszulSign R c d = koszulSign R (a * b + c * d) 1 := by
  simp [koszulSign, Int.negOnePow_add]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- The variable is a boundary field. -/
def isFieldVariable (x : (G.variables ι).Point) : Bool :=
  (CompositeIndex.block? x.1).isSome

variable (hdeg : ∀ r, G.deg r ≤ n + 1)
include hdeg

/-- **A block moves past another.** -/
theorem seamMarked_move_block (p A S B : List ((G.variables ι).Point × PairMark)) :
    seamMarked oM oN V (p ++ A ++ S ++ B) =
      koszulSign StateRing ((G.variables ι).listDegree (A.map Prod.fst))
          ((G.variables ι).listDegree (S.map Prod.fst)) *
        seamMarked oM oN V (p ++ S ++ A ++ B) := by
  induction S generalizing p with
  | nil => simp [GradedSpace.listDegree]
  | cons s S ih =>
    have h := seamMarked_move_front (V := V) (oM := oM) (oN := oN) hdeg p A (S ++ B) s
    rw [show p ++ A ++ s :: S ++ B = p ++ A ++ s :: (S ++ B) by simp, h,
      show p ++ s :: (A ++ (S ++ B)) = (p ++ [s]) ++ A ++ S ++ B by simp, ih, ← mul_assoc,
      ← koszulSign_add_right, show (p ++ [s]) ++ S ++ A ++ B = p ++ (s :: S) ++ A ++ B by simp]
    simp [GradedSpace.listDegree]

/-- **The sorted list**: residual variables, then all the fields. -/
theorem exists_seamMarked_sort (B : List ((G.variables ι).Point × PairMark)) :
    ∃ (R F : List ((G.variables ι).Point × PairMark)) (a : ℤ),
      (∀ u ∈ R, CompositeIndex.block? u.1.1 = none) ∧
      (∀ u ∈ F, (CompositeIndex.block? u.1.1).isSome) ∧
      F.length = (B.map Prod.fst).countP isFieldVariable ∧
      ∀ p, seamMarked oM oN V (p ++ B) =
        koszulSign StateRing a 1 * seamMarked oM oN V (p ++ (R ++ F)) := by
  induction B with
  | nil => exact ⟨[], [], 0, by simp, by simp, rfl, fun p => by simp [koszulSign]⟩
  | cons b B ih =>
    obtain ⟨R, F, a, hR, hF, hlen, h⟩ := ih
    rcases hb : CompositeIndex.block? b.1.1 with _ | w
    · refine ⟨b :: R, F, a, fun u hu => ?_, hF, by simp [isFieldVariable, hb, hlen],
        fun p => ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact hb
        · exact hR u hu
      · rw [show p ++ b :: B = (p ++ [b]) ++ B by simp, h,
          show (p ++ [b]) ++ (R ++ F) = p ++ (b :: R ++ F) by simp]
    · refine ⟨R, b :: F, a + (G.variables ι).listDegree ([b].map Prod.fst) *
          (G.variables ι).listDegree (R.map Prod.fst), hR, fun u hu => ?_,
        by simp [isFieldVariable, hb, hlen], fun p => ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · simp [hb]
        · exact hF u hu
      · rw [show p ++ b :: B = (p ++ [b]) ++ B by simp, h,
          show (p ++ [b]) ++ (R ++ F) = p ++ [b] ++ R ++ F by simp,
          seamMarked_move_block hdeg p [b] R F, ← mul_assoc, koszulSign_mul_koszulSign, mul_one,
          show p ++ R ++ [b] ++ F = p ++ (R ++ b :: F) by simp]

omit hdeg

variable {l l' : List (G.variables ι).Point} {e : Fin l.length ≃ Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map e)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (e a)).1 = CompositeIndex.block? (l.get a).1)
  {K : ℕ} {τ : Fin K → V.Monomial}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- Leaves of corresponding graphs correspond. -/
theorem isLeafAt_graphTransport (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (c a : Fin l.length) :
    IsLeafAt (graphTransport V hf hblock τ P) (e c) (e a) ↔ IsLeafAt P c a := by
  have hlen : ∀ b, (blockAt G l' (Fin.cast (boundaryCount_relabel hf).symm b)).2.length =
      (blockAt G l b).2.length := fun b =>
    congrArg (fun z => z.2.length) (blockAt_relabel hf hblock b)
  constructor
  · rintro ⟨b', p', hone, hP, hpos⟩
    obtain ⟨b, rfl⟩ := (finCongr (boundaryCount_relabel hf).symm).surjective b'
    refine ⟨b, Fin.cast (hlen b) p', (hlen b).symm.trans hone, ?_,
      e.injective ((boundaryPositions_get_relabel hf b).symm.trans hpos)⟩
    rw [show (Sum.inr ⟨finCongr (boundaryCount_relabel hf).symm b, p'⟩ : HalfEdge V G τ l') =
      relabel V hf hblock τ (Sum.inr ⟨b, Fin.cast (hlen b) p'⟩) from rfl,
      graphTransport_apply] at hP
    rcases hu : P (Sum.inr ⟨b, Fin.cast (hlen b) p'⟩) with u | u <;> rw [hu] at hP
    · cases hP
    · exact congrArg Sum.inr (e.injective (Sum.inr_injective hP))
  · rintro ⟨b, p, hone, hP, hpos⟩
    refine ⟨Fin.cast (boundaryCount_relabel hf).symm b, Fin.cast (hlen b).symm p,
      (hlen b).trans hone, ?_, (boundaryPositions_get_relabel hf b).trans (congrArg e hpos)⟩
    rw [show (Sum.inr ⟨Fin.cast (boundaryCount_relabel hf).symm b, Fin.cast (hlen b).symm p⟩ :
      HalfEdge V G τ l') = relabel V hf hblock τ (Sum.inr ⟨b, p⟩) from rfl,
      graphTransport_apply, hP]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- Marks move with corresponding graphs. -/
theorem respectsMarks_graphTransport {μ : Fin l.length → PairMark}
    {μ' : Fin l'.length → PairMark} (hμ : ∀ a, μ' (e a) = μ a)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    RespectsMarks μ' (graphTransport V hf hblock τ P) ↔ RespectsMarks μ P := by
  unfold RespectsMarks
  refine e.forall_congr_right.symm.trans (forall_congr' fun a => ?_)
  simp only [IsLeafPair, hμ, ← e.forall_congr_right, ← e.exists_congr_right,
    isLeafAt_graphTransport]

end QuantisationTheory.BVBFV

end
