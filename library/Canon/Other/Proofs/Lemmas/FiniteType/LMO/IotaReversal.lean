import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.ChordSpace
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ForestReversal
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaDegree

/-!
# `ι_n` does not see the orientation of the circles

Reading some circles of a chord diagram backwards, with a sign for each of their points, does not
change the value of `ι_n` (Le, Murakami and Ohtsuki, Proposition 3.5): each forest takes the same
sign.

## Main results

* `Canon.FiniteType.LMO.iotaSeries_reverse`.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram LeggedGraph ChordWord

namespace LeggedGraph

variable {R : Type} [CommRing R]

/-- Factors of the members multiply. -/
theorem familyCls_smul : ∀ {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)] (c : Fin k → R)
    (f : ∀ i, LeggedSpace R (A i)),
    familyCls R A (fun i => c i • f i) = (∏ i, c i) • familyCls R A f
  | 0, _, _, _, _ => by simp [familyCls]
  | k + 1, A, _, c, f => by
    rw [familyCls_succ, familyCls_succ,
      familyCls_smul (fun i => A i.succ) (fun i => c i.succ) fun i => f i.succ,
      Fin.prod_univ_succ]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [mul_comm]

end LeggedGraph

namespace ChordWord

variable {X : Skeleton} {α : Type} [DecidableEq α]

/-- The places of a word, sent to those of the word read backwards on marked components. -/
def reversePlaces (r : X.Component → Bool) (w : ChordWord X α) (c : X.Component) :
    Fin (w.word c).length ≃ Fin ((w.reverseAt r).word c).length :=
  (if r c then Fin.revPerm else Equiv.refl _).trans
    (finCongr (by
    show _ = List.length (if r c then (w.word c).reverse else w.word c)
    split_ifs <;> simp))

/-- A place keeps the name of its chord. -/
theorem pointName_reversePlaces (r : X.Component → Bool) (w : ChordWord X α)
    (q : Σ c, Fin (w.word c).length) :
    (w.reverseAt r).pointName (Equiv.sigmaCongrRight (reversePlaces r w) q) = w.pointName q := by
  obtain ⟨c, p⟩ := q
  show ((w.reverseAt r).word c)[((reversePlaces r w c p : Fin _) : ℕ)]'(reversePlaces r w c p).2 =
    (w.word c)[(p : ℕ)]
  have hv : (reversePlaces r w c p : ℕ) =
      if r c then (w.word c).length - (p + 1) else (p : ℕ) := by
    unfold reversePlaces
    by_cases h : r c
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl
  by_cases h : r c
  · rw [if_pos h] at hv
    simp only [hv,
        List.getElem_of_eq (show (w.reverseAt r).word c = (w.word c).reverse from if_pos h),
      List.getElem_reverse]
    congr 1
    omega
  · rw [if_neg h] at hv
    simp only [hv, List.getElem_of_eq (show (w.reverseAt r).word c = w.word c from if_neg h)]

/-- Chords keep their ends. -/
theorem otherPoint_reversePlaces (r : X.Component → Bool) (w : ChordWord X α)
    (q : Σ c, Fin (w.word c).length) :
    (w.reverseAt r).otherPoint (Equiv.sigmaCongrRight (reversePlaces r w) q) =
      Equiv.sigmaCongrRight (reversePlaces r w) (w.otherPoint q) :=
  ((w.reverseAt r).existsUnique_pointName_eq _).unique ((w.reverseAt r).otherPoint_spec _)
    ⟨fun h => (w.otherPoint_spec q).1 ((Equiv.injective _) h),
      by rw [pointName_reversePlaces, pointName_reversePlaces, (w.otherPoint_spec q).2]⟩

end ChordWord

namespace LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {n k d : ℕ}
  (r : (Skeleton.circles k).Component → Bool)

/-- Reading circles backwards changes the value by the sign of their points. -/
theorem iotaDiagram_reverse (w : ChordWord (Skeleton.circles k) (Fin d)) :
    iotaDiagram R n (w.reverseAt r).toJacobiDiagram =
      endsSign R r w.word • iotaDiagram R n w.toJacobiDiagram := by
  set π : (Σ i : Fin k, Fin (w.word (.inl i)).length) ≃
      Σ i : Fin k, Fin ((w.reverseAt r).word (.inl i)).length :=
    Equiv.sigmaCongrRight fun i => reversePlaces r w (.inl i)
  have hG : (w.reverseAt r).toJacobiDiagram.skeletonGraph =
      w.toJacobiDiagram.skeletonGraph.mapLegs π := by
    refine eq_of_mate fun p => ?_
    obtain ⟨q, rfl⟩ := ((Equiv.refl (Fin 0 × Fin 3)).sumCongr π).surjective p
    obtain ⟨a, rfl⟩ := w.toJacobiDiagram.skeletonPorts.surjective q
    induction a using w.toJacobiDiagram.ends_cases with
    | vertex q => exact Fin.elim0 q.1
    | point i p =>
      refine ((w.reverseAt r).toJacobiDiagram.skeletonGraph_mate
        (.inr (.inl (Equiv.sigmaCongrRight (reversePlaces r w) ⟨.inl i, p⟩)))).trans ?_
      refine Eq.trans ?_ (map_mate _ w.toJacobiDiagram.skeletonGraph _).symm
      rw [skeletonGraph_mate]
      show (w.reverseAt r).toJacobiDiagram.skeletonPorts
          (.inr (.inl ((w.reverseAt r).otherPoint (Equiv.sigmaCongrRight (reversePlaces r w)
            (⟨.inl i, p⟩ : Σ c, Fin (w.word c).length))))) =
        (Equiv.refl (Fin 0 × Fin 3)).sumCongr π (w.toJacobiDiagram.skeletonPorts
          (.inr (.inl (w.otherPoint ⟨.inl i, p⟩))))
      rw [otherPoint_reversePlaces]
      rcases w.otherPoint ⟨.inl i, p⟩ with ⟨j | j, q⟩
      · rfl
      · exact j.elim0
  have hF : mapLegsCls R π (circleForests R n fun i => (w.word (.inl i)).length) =
      endsSign R r w.word •
        circleForests R n fun i => ((w.reverseAt r).word (.inl i)).length := by
    rw [circleForests, circleForests, ← familyCls_mapLegsCls, endsSign, Fintype.prod_sum_type]
    rw [show (∏ j : Fin (Skeleton.circles k).numIntervals,
      if r (.inr j) then (-1 : R) ^ (w.word (.inr j)).length else 1) = 1 from
      Finset.prod_eq_one fun j _ => j.elim0, mul_one]
    refine Eq.trans ?_ (familyCls_smul _ _ _)
    refine congrArg _ (funext fun i => ?_)
    unfold reversePlaces
    rw [← mapLegsCls_trans]
    by_cases h : r (.inl i)
    · rw [if_pos h, if_pos h, rev_forest, map_smul, ← forest_cast]
    · rw [if_neg h, if_neg h, mapLegsCls_refl, one_smul, ← forest_cast]
  show TrivalentSpace.ofLegged (pairCls _ (cls R (w.reverseAt r).toJacobiDiagram.skeletonGraph)
      (circleForests R n fun i => ((w.reverseAt r).word (.inl i)).length)) = _
  rw [show cls R (w.reverseAt r).toJacobiDiagram.skeletonGraph =
      mapLegsCls R π (cls R w.toJacobiDiagram.skeletonGraph) from
        (congrArg (cls R) hG).trans (mapLegsCls_cls π _).symm,
    show (circleForests R n fun i => ((w.reverseAt r).word (.inl i)).length) =
      endsSign R r w.word •
        mapLegsCls R π (circleForests R n fun i => (w.word (.inl i)).length) by
      rw [hF, smul_smul, endsSign_mul_self, one_smul]]
  have gen : ∀ (c : R) (u v : LeggedSpace R (Σ i : Fin k, Fin (w.word (.inl i)).length)),
      pairCls c (mapLegsCls R π u) (endsSign R r w.word • mapLegsCls R π v) =
        endsSign R r w.word • pairCls c u v := fun c u v => by
    rw [map_smul, pairCls_mapLegsCls]
  exact (congrArg TrivalentSpace.ofLegged (gen _ _ _)).trans (map_smul _ _ _)

/-- `ι_n` takes the same value on a chord diagram with circles read backwards. -/
theorem iotaChord_reverse (x : FramedChordSpace R (Skeleton.circles k) d) :
    iotaChord R n k d (FramedChordSpace.reverse r x) = iotaChord R n k d x := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.reverse_ofDiagram, map_smul, iotaChord_ofDiagram, iotaChord_ofDiagram,
      iotaDiagram_reverse, smul_smul, endsSign_mul_self, one_smul]
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | smul c x hx => simp [map_smul, hx]

/-- The class of a series does not depend on the orientations of the circles. -/
theorem iotaSeries_reverse (J : ∀ d, FramedChordSpace R (Skeleton.circles k) d) :
    iotaSeries n (fun d => FramedChordSpace.reverse r (J d)) = iotaSeries n J := by
  simp only [iotaSeries, iotaChord_reverse]

end LMO

end Canon.FiniteType
