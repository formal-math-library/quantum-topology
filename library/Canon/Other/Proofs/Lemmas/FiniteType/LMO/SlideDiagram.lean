import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaRename
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideVanishing

/-!
# The chord diagrams of a handle slide have the value of `ι_n`

In a slide of one circle over another each point on the second either stays or moves to the first.
Summed over all these choices the values of `ι_n` give that of the diagram itself above no degree
up to `n`: Le, Murakami and Ohtsuki's Proposition 3.3 on one chord diagram.

## Main definitions

* `Canon.FiniteType.ChordWord.share`: the word in which the points of the first circle that are
  outside a given set have moved to the second.

## Main results

* `Canon.FiniteType.LMO.sum_iotaDiagram_share_sub_mem`.
-/

noncomputable section

namespace Canon.FiniteType

namespace LeggedGraph

variable {k : ℕ}

/-- The first two members and the others, as all members of a family. -/
def sigmaFinTwo (A : Fin (k + 2) → Type) :
    (A 0 ⊕ A 1) ⊕ (Σ i : Fin k, A i.succ.succ) ≃ Σ i, A i :=
  (Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl _).sumCongr (sigmaFinSucc fun i => A i.succ)).trans (sigmaFinSucc A))

variable {R : Type} [CommRing R]

/-- The union of a family, by its first two members and the others. -/
theorem familyCls_two (A : Fin (k + 2) → Type) [∀ i, Fintype (A i)]
    (f : ∀ i, LeggedSpace R (A i)) : familyCls R A f = mapLegsCls R (sigmaFinTwo A)
      (unionCls R (unionCls R (f 0) (f 1))
        (familyCls R (fun i => A i.succ.succ) fun i => f i.succ.succ)) := by
  rw [familyCls_succ, familyCls_succ (fun i => A i.succ), ← mapLegsCls_refl (R := R) (f 0),
    unionCls_mapLegsCls, mapLegsCls_refl, unionCls_assoc (f 0), mapLegsCls_trans,
    mapLegsCls_trans]
  rfl

variable {n : ℕ} {J L : Type} [Fintype J] [Fintype L]

/-- Null classes beside any others, renamed, pair into `D_{>n}`. -/
theorem ofLegged_pairCls_union_mem {M : Type} [Fintype M] (π : L ⊕ J ≃ M) {v : LeggedSpace R L}
    (hv : v ∈ pairingNull R n L) (x : LeggedSpace R J) (u : LeggedSpace R M) :
    TrivalentSpace.ofLegged (pairCls (-(2 * n : R)) u (mapLegsCls R π (unionCls R v x))) ∈
      degreeGTIdeal R n := by
  rw [unionCls_comm x v, mapLegsCls_trans, ← Equiv.symm_symm ((Equiv.sumComm J L).trans π),
    ← pairCls_mapLegsCls_left, pairCls_unionCls]
  exact mem_pairingNull.1 hv _

end LeggedGraph

namespace LMO

open LeggedGraph JacobiDiagram

variable {R : Type} [CommRing R] [Algebra ℚ R] {n k k' d : ℕ}

/-- The value of `ι_n` on a word with the names of another at renamed places, read on the dashed
graph of the other. -/
theorem iotaDiagram_of_places (w : ChordWord (Skeleton.circles k) (Fin d))
    (w' : ChordWord (Skeleton.circles k') (Fin d)) (m : Fin k' → ℕ)
    (hm : ∀ i, (w'.word (.inl i)).length = m i)
    (π : (Σ i, Fin (m i)) ≃ Σ i, Fin (w.word (.inl i)).length)
    (hπ : ∀ q : Σ i, Fin (m i),
      (w.word (.inl (π q).1))[((π q).2 : ℕ)]? = (w'.word (.inl q.1))[(q.2 : ℕ)]?) :
    iotaDiagram R n w'.toJacobiDiagram = TrivalentSpace.ofLegged (pairCls (-(2 * n : R))
      (cls R w.toJacobiDiagram.skeletonGraph) (mapLegsCls R π (circleForests R n m))) := by
  obtain rfl : m = fun i => (w'.word (.inl i)).length := funext fun i => (hm i).symm
  set D := w.toJacobiDiagram
  set D' := w'.toJacobiDiagram
  let g : D'.Ends → D.Ends := Sum.map id (Sum.map
    ((Skeleton.circlePointsEquiv D'.numPoints).trans
      (π.trans (Skeleton.circlePointsEquiv D.numPoints).symm)) id)
  have hg : Function.Injective g := Function.Injective.sumMap Function.injective_id
    (Function.Injective.sumMap (Equiv.injective _) Function.injective_id)
  have hlab : ∀ b, ChordWord.wordLabel w.word (g b) = ChordWord.wordLabel w'.word b := by
    intro b
    induction b using D'.ends_cases with
    | vertex q => rfl
    | point i p => exact hπ ⟨i, p⟩
  have hmate : ∀ a, D.mate (g a) = g (D'.mate a) := fun a =>
    w.isEdgeLabelling_toJacobiDiagram.2 _ _ (hg.ne (D'.mate_ne a))
      ((hlab _).trans ((w'.isEdgeLabelling_toJacobiDiagram.1 a).trans (hlab a).symm))
  have hports : ∀ b, (Equiv.refl (Fin 0 × Fin 3)).sumCongr π (D'.skeletonPorts b) =
      D.skeletonPorts (g b) := by
    intro b
    induction b using D'.ends_cases with
    | vertex q => rfl
    | point i p => rfl
  have key : D.skeletonGraph = D'.skeletonGraph.mapLegs π := by
    refine eq_of_mate fun x => ?_
    obtain ⟨y, rfl⟩ := ((Equiv.refl (Fin 0 × Fin 3)).sumCongr π).surjective x
    obtain ⟨a, rfl⟩ := D'.skeletonPorts.surjective y
    refine Eq.trans ?_ (map_mate _ D'.skeletonGraph _).symm
    refine (congrArg _ (hports a)).trans ((D.skeletonGraph_mate (g a)).trans ?_)
    rw [skeletonGraph_mate, hmate]
    exact (hports _).symm
  rw [iotaDiagram, key]
  exact congrArg _ ((pairCls_mapLegsCls _ π _ _).symm.trans
    (congrArg (fun u => pairCls _ u _) (mapLegsCls_cls π _)))

end LMO

namespace ChordWord

variable {k d : ℕ} (w : ChordWord (Skeleton.circles (k + 2)) (Fin d))
  (S : Finset (Fin ((w.word (.inl 0)).length + (w.word (.inl 1)).length)))

/-- The numbers of points on the circles once those outside `S` have moved. -/
def shareLength : Fin (k + 2) → ℕ :=
  Fin.cases S.card (Fin.cases Sᶜ.card fun i => (w.word (.inl i.succ.succ)).length)

/-- The places in the shared word as places in the word. -/
def sharePlaces : (Σ i, Fin (w.shareLength S i)) ≃ Σ i, Fin (w.word (.inl i)).length :=
  (LeggedGraph.sigmaFinTwo fun i => Fin (w.shareLength S i)).symm.trans
    ((((finSumEquivOfFinset rfl rfl).trans finSumFinEquiv.symm).sumCongr (Equiv.refl _)).trans
      (LeggedGraph.sigmaFinTwo fun i => Fin (w.word (.inl i)).length))

/-- The chord at a place of the shared word. -/
def shareName (q : Σ i, Fin (w.shareLength S i)) : Fin d :=
  (w.word (.inl (w.sharePlaces S q).1)).get (w.sharePlaces S q).2

/-- The words of a shared diagram. -/
def shareWord : (Skeleton.circles (k + 2)).Component → List (Fin d) :=
  Sum.elim (fun i => List.ofFn fun j : Fin (w.shareLength S i) => w.shareName S ⟨i, j⟩)
    fun e => e.elim0

/-- The word in which the points of the first two circles that lie in `S` make the first circle
and the others, in their order, the second. -/
def share : ChordWord (Skeleton.circles (k + 2)) (Fin d) where
  word := w.shareWord S
  count_eq_two a := by
    refine (card_filter_get_eq _ a).symm.trans (Eq.trans ?_ (w.card_filter_pointName a))
    refine Finset.card_equiv ((Skeleton.circlePointsEquiv _).trans
      ((Equiv.sigmaCongrRight fun i => finCongr (List.length_ofFn ..)).trans
        ((w.sharePlaces S).trans
          (Skeleton.circlePointsEquiv fun c => (w.word c).length).symm))) fun q => ?_
    rcases q with ⟨i | i, j⟩
    · rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact Eq.congr_left (List.get_ofFn _ j)
    · exact i.elim0

/-- The length of a circle of the shared word. -/
theorem length_share (i : Fin (k + 2)) :
    ((w.share S).word (.inl i)).length = w.shareLength S i :=
  List.length_ofFn ..

end ChordWord

namespace LMO

open LeggedGraph

variable {R : Type} [CommRing R] [Algebra ℚ R] {n k d : ℕ}

/-- The values of `ι_n` on all sharings of the points of the first circle add up to the value on
the diagram, above no degree up to `n`. -/
theorem sum_iotaDiagram_share_sub_mem (w : ChordWord (Skeleton.circles (k + 2)) (Fin d)) :
    (∑ S : Finset (Fin ((w.word (.inl 0)).length + (w.word (.inl 1)).length))
        with ∀ x ∈ S, x.val < (w.word (.inl 0)).length,
        iotaDiagram R n (w.share S).toJacobiDiagram) - iotaDiagram R n w.toJacobiDiagram ∈
      degreeGTIdeal R n := by
  let A : Fin (k + 2) → Type := fun i => Fin (w.word (.inl i)).length
  let rest : LeggedSpace R (Σ i : Fin k, A i.succ.succ) :=
    familyCls R _ fun i => forest R n (w.word (.inl i.succ.succ)).length
  let Λ : LeggedSpace R (Fin ((w.word (.inl 0)).length + (w.word (.inl 1)).length)) →ₗ[R]
      TrivalentSpace R :=
    TrivalentSpace.ofLegged ∘ₗ pairCls (-(2 * n : R)) (cls R w.toJacobiDiagram.skeletonGraph) ∘ₗ
      mapLegsCls R (sigmaFinTwo A) ∘ₗ (unionCls R).flip rest ∘ₗ mapLegsCls R finSumFinEquiv.symm
  have hw : iotaDiagram R n w.toJacobiDiagram =
      Λ (mapLegsCls R finSumFinEquiv (unionCls R (forest R n _) (forest R n _))) := by
    simp only [Λ, LinearMap.comp_apply, LinearMap.flip_apply, mapLegsCls_trans,
      Equiv.self_trans_symm, mapLegsCls_refl]
    exact congrArg _ (congrArg _ (familyCls_two A fun i => forest R n _))
  have hS : ∀ S, iotaDiagram R n (w.share S).toJacobiDiagram =
      Λ (blockTerm (forest R n) (forest R n) S) := fun S => by
    rw [iotaDiagram_of_places w (w.share S) _ (w.length_share S) (w.sharePlaces S) fun q => ?_]
    · simp only [Λ, LinearMap.comp_apply, LinearMap.flip_apply, blockTerm, mapLegsCls_trans]
      refine congrArg _ (congrArg _ ?_)
      rw [circleForests, familyCls_two, mapLegsCls_trans, unionCls_mapLegsCls_left]
      refine Eq.trans ?_ (mapLegsCls_trans _ _ _).symm
      refine congrArg (fun e => mapLegsCls R e _) (Equiv.ext fun x => ?_)
      exact congrArg ((((finSumEquivOfFinset rfl rfl).trans finSumFinEquiv.symm).sumCongr
        (Equiv.refl _)).trans (sigmaFinTwo A))
        ((sigmaFinTwo fun i => Fin (w.shareLength S i)).symm_apply_apply x)
    · rw [List.getElem?_eq_getElem (w.sharePlaces S q).2.isLt]
      simp [ChordWord.share, ChordWord.shareWord, ChordWord.shareName]
  rw [hw, Finset.sum_congr rfl fun S _ => hS S, ← map_sum, ← map_sub]
  simp only [Λ, LinearMap.comp_apply, LinearMap.flip_apply]
  refine ofLegged_pairCls_union_mem _ ?_ _ _
  rw [mem_pairingNull]
  intro u
  rw [← pairCls_mapLegsCls_left]
  exact mem_pairingNull.1 (sum_blockTerm_sub_mem_pairingNull _ _) _

end LMO

end Canon.FiniteType
