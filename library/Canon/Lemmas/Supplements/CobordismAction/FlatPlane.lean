import Canon.Lemmas.Supplements.CobordismAction.FlatIntervals

/-!
# Framed bordisms of the points of space

Times on `ℝ³` make its points over a box a framed bordism.  Its faces and its restrictions to other
parameters are given by the same times.

## Main definitions

* `Supplements.flatPlane h`: the framed bordism.

## Main results

* `Supplements.flatPlane_reindex`, `Supplements.flatPlane_spatial`: the structure maps.
-/

open HigherBord HigherFusion Set

noncomputable section

namespace Supplements

variable {l l' : ℕ} {k k' : Fin 3 → ℕ} {I I' : ∀ i : Fin 3, IntSimplex (k i) l}
  {τ τ' : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ}

/-- The points of `ℝ³` with times, and a picture without strands. -/
def planeTuple (h : IsTimeMap I τ univ) : FlatTuple (Cell.standard 0) 1 k l 3 where
  op := ⟨fun _ => 0, monotone_const⟩
  I := I
  time := τ
  place := Prod.fst
  read := Prod.fst
  coord _ _ := 0
  tube := ∅
  part _ := univ
  isOpen_part _ := isOpen_univ
  disjoint := Subsingleton.pairwise
  isTimeMap := by rwa [iUnion_const]
  isPositionMap := by
    rw [iUnion_const]
    exact h.isPositionMap
  isStraightPicture := isStraightPicture_empty _ _ _ _

/-- The framed bordism of the points of `ℝ³` with times in a box. -/
def flatPlane (h : IsTimeMap I τ univ) : FramedTuple 1 k l :=
  (planeTuple h).framed

/-- The intervals of the bordism. -/
theorem intervals_flatPlane (h : IsTimeMap I τ univ) : (flatPlane h).1.1 = I := rfl

/-- The graph of the framing of the bordism. -/
theorem graph_flatPlane (h : IsTimeMap I τ univ) (β : Fin 1) :
    (flatPlane h).1.2 β = {z | ∃ q ∈ timeDomain I τ univ, ∃ v, z = flatPoint τ Prod.fst q v} :=
  StrSimplex.graphInf_flat ((planeTuple h).isTimeMap_part β) ((planeTuple h).isPositionMap_part β)

/-- The bordism depends only on the intervals and the times of the points. -/
theorem flatPlane_congr (h : IsTimeMap I τ univ) (h' : IsTimeMap I' τ' univ) (hI : I = I')
    (hτ : ∀ u (s : ExtSimplex l), τ (u, s.1) = τ' (u, s.1)) : flatPlane h = flatPlane h' := by
  subst hI
  have hT : flatTime τ = flatTime τ' := funext fun q => Prod.ext (hτ q.1 q.2) rfl
  have hd (q : SpacePoint l) (v : Fin 3 → ℝ) :
      fderiv ℝ τ (q.1, q.2.1) (v, 0) = fderiv ℝ τ' (q.1, q.2.1) (v, 0) := by
    have h₁ := IsPositionMap.hasFDerivAt_inl h.smooth q.1 q.2.1
    have h₂ := IsPositionMap.hasFDerivAt_inl h'.smooth q.1 q.2.1
    rw [show (fun u => τ (u, q.2.1)) = fun u => τ' (u, q.2.1) from funext fun u => hτ u q.2] at h₁
    exact DFunLike.congr_fun (h₁.unique h₂) v
  have hP : flatPoint τ Prod.fst = flatPoint (r := 3) τ' Prod.fst := by
    funext q v
    rw [flatPoint, flatPoint, hT, hd]
  refine Subtype.ext (Prod.ext ((intervals_flatPlane h).trans (intervals_flatPlane h').symm)
    (funext fun β => ?_))
  rw [graph_flatPlane, graph_flatPlane, hP, timeDomain, timeDomain, hT]

/-- The faces select intervals. -/
theorem flatPlane_reindex (h : IsTimeMap I τ univ) (e : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (h' : IsTimeMap (fun i => (I i).reindex (e i)) τ univ) :
    (flatPlane h).reindex e = flatPlane h' :=
  (congrArg (fun q : PictureTuple (Cell.standard 0) 1 k' l => q.1.2.1)
    (FlatTuple.toTuple_reindex (planeTuple h) e)).symm

/-- Restriction of the parameters. -/
theorem flatPlane_spatial (h : IsTimeMap I τ univ) (f : Fin (l' + 1) →o Fin (l + 1))
    (h' : IsTimeMap (fun i => (I i).spatial f) (pullParam f τ) univ) :
    (flatPlane h).spatial f = flatPlane h' :=
  (congrArg (fun q : PictureTuple (Cell.standard 0) 1 k l' => q.1.2.1)
    (FlatTuple.toTuple_spatial (planeTuple h) f)).symm

end Supplements
