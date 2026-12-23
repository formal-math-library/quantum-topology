import Canon.Lemmas.Bordism.Higher.Bend
import Canon.Lemmas.Bordism.Higher.StabilisationMap
import Canon.Lemmas.Supplements.FramedPoints.Components

/-!
# The bend in every dimension

The product of the bend with cubes is a framed bordism from the empty set to two points of opposite
signs, in every dimension.

## Main results

* `Supplements.FramedPoints.exists_bend`: this bordism.
-/

open Bundle Matrix HigherCat

noncomputable section

namespace Supplements.FramedPoints

open HigherBord

variable {n : ℕ}

/-- The matrix of a sign multiplies the first coordinate by the sign. -/
theorem firstSignMatrix_mulVec [NeZero n] (ε : ℤˣ) (w : Fin n → ℝ) :
    (firstSignMatrix n ε : Matrix (Fin n) (Fin n) ℝ) *ᵥ w =
      fun i => (if i = 0 then ((ε : ℤ) : ℝ) else 1) * w i :=
  funext fun i => Matrix.mulVec_diagonal _ _ i

/-- The graph of the point is a positively framed unit box. -/
theorem point_graph (n : ℕ) [NeZero n] :
    (PBordFrGamma.point n).1.2 0 = strand 0 (firstSignMatrix n 1) := by
  ext z
  rw [PBordFrGamma.mem_point_graph]
  simp [strand, firstSignMatrix_mulVec, boxFamily, IntSimplex.unitFamily]

/-- The positive point is the point. -/
theorem signedPoint_one (n : ℕ) [NeZero n] :
    PBordFrGamma.signedPoint n 1 = PBordFrGamma.point n := by
  refine (unitBox_zero 0 1).symm.trans (Subtype.ext (Prod.ext rfl (funext fun j => ?_)))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h0 : extendZero 0 0 = 0 := funext fun i => by simp [extendZero]
  rw [point_graph, ← h0]
  rfl

/-- The second end of the bend is a negatively framed unit box. -/
theorem strand_graphInf :
    StrSimplex.strand.graphInf = strand (extendZero 1 1) (firstSignMatrix 1 (-1)) := by
  ext z
  have h : (firstSignMatrix 1 (-1) : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ z.1.2.2 =
      fun _ => -z.1.2.2 0 := by
    rw [firstSignMatrix_mulVec]
    exact funext fun i => by simp [Subsingleton.elim i 0]
  rw [StrSimplex.mem_graphInf_strand, ← h]
  exact and_congr_right' (and_congr_left'
    (Fin.forall_fin_one (p := fun i => 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1)).symm)

/-- The product of a framed unit box with the interval is a framed unit box. -/
theorem prodInterval_strand (v : ℕ → ℝ) (ε : ℤˣ) :
    GraphInf.prodInterval (strand v (firstSignMatrix (n + 1) ε)) =
      strand v (firstSignMatrix (n + 1 + 1) ε) := by
  ext ⟨⟨⟨u, t, s⟩, a, w⟩, ⟨⟩, e⟩
  have he : ∀ f : Fin (n + 1 + 1) → ℝ, e = WithLp.toLp 2 f ↔
      (WithLp.toLp 2 fun i => e.ofLp i.castSucc : EuclideanSpace ℝ (Fin (n + 1))) =
        WithLp.toLp 2 (fun i => f i.castSucc) ∧ e.ofLp (Fin.last _) = f (Fin.last _) := fun f => by
    rw [(WithLp.toLp_injective 2).eq_iff, (WithLp.toLp_injective 2).eq_iff, funext_iff, funext_iff,
      Fin.forall_fin_succ']
  rw [GraphInf.mem_prodInterval_iff]
  simp only [strand, firstSignMatrix_mulVec, GraphInf.dropLast, boxFamily, Set.mem_ofPred_eq,
    TotalSpace.mk_inj, Fin.forall_fin_succ', he, IntSimplex.unitFamily, Fin.castSucc_eq_zero_iff,
    Fin.last_eq_zero_iff, Nat.add_one_ne_zero, if_false, one_mul]
  tauto

/-- **The bend in every dimension.** -/
theorem exists_bend (n : ℕ) :
    ∃ (k : Fin (n + 1) → ℕ) (w : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) 1 k 0),
      (w.reindex (k' := fun _ => 0) fun _ => OrderHom.const _ 0).1.2 = (fun _ => ∅) ∧
      (w.reindex (k' := fun _ => 0) fun i => OrderHom.const _ (Fin.last (k i))).1 =
        (fun _ => IntSimplex.unitFamily 0 0, fun _ => strand 0 (firstSignMatrix (n + 1) 1) ∪
          strand (extendZero 1 1) (firstSignMatrix (n + 1) (-1))) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, PBordFrGamma.bend, ?_, ?_⟩
    · exact congrArg (fun q => q.1.2) PBordFrGamma.bend_reindex_zero
    · refine Eq.trans (congrArg Subtype.val PBordFrGamma.bend_reindex_one) ?_
      refine Prod.ext rfl (funext fun j => Set.ext fun z => ?_)
      obtain rfl : j = 0 := Subsingleton.elim _ _
      show z ∈ ⋃ β : Fin 2, ⋃ (_ : _), (![(PBordFrGamma.point 1).1.2 0,
        PBordFrGamma.oppositeStrand.1.2 0] β) ↔ _
      simp only [Set.mem_iUnion, exists_prop, Fin.exists_fin_two]
      exact or_congr ((and_iff_right rfl).trans (by rw [← point_graph]; exact Iff.rfl))
        ((and_iff_right rfl).trans (by rw [← strand_graphInf]; exact Iff.rfl))
  | succ n ih =>
    obtain ⟨k, w, h0, h1⟩ := ih
    obtain ⟨k', rfl⟩ : ∃ k' : Fin (n + 1 + 1) → ℕ, (fun i => k' i.castSucc) = k :=
      ⟨Fin.snoc k 0, funext fun i => by simp⟩
    refine ⟨k', w.prodInterval (k := k'), ?_, ?_⟩
    · rw [← StableStrTuple.prodInterval_reindex]
      refine funext fun j => ?_
      show GraphInf.prodInterval ((w.reindex _).1.2 j) = _
      rw [h0]
      exact Set.eq_empty_of_forall_notMem fun z hz => ((GraphInf.mem_prodInterval_iff _ z).1 hz).1
    · rw [← StableStrTuple.prodInterval_reindex]
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · show prodIntervals (k := fun _ => 0) (w.reindex _).1.1 i = _
        rw [h1]
        induction i using Fin.lastCases with
        | last => exact prodIntervals_last _
        | cast i => exact prodIntervals_castSucc _ i
      · show GraphInf.prodInterval ((w.reindex _).1.2 j) = _
        rw [h1, ← prodInterval_strand, ← prodInterval_strand]
        ext z
        simp only [GraphInf.mem_prodInterval_iff, Set.mem_union, or_and_right]

end Supplements.FramedPoints
