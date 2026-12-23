import Canon.Other.Proofs.FiniteType.LMO.Iota
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaDegree
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.RenameFramed
import Mathlib.GroupTheory.Perm.Fin

/-!
# The maps `ι_n` do not depend on the numbering of the circles

The disjoint union of a family of legged graphs does not depend on the order of the family, so
renaming the solid circles of a chord diagram does not change its value under `ι_n`.

## Main results

* `Canon.FiniteType.LeggedGraph.familyCls_equiv`: the union of a renumbered family.
* `Canon.FiniteType.LMO.iotaSeries_mapCircles`: `ι_n` of a series with the circles renamed.
-/

noncomputable section

namespace Canon.FiniteType

namespace LeggedGraph

variable {R : Type} [CommRing R] {k : ℕ}

/-- A permutation of the numbers after the first, as one of all numbers. -/
private def consPerm (e : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 fun i => (e i).succ
  invFun := Fin.cases 0 fun i => (e.symm i).succ
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv i := by induction i using Fin.cases <;> simp

/-- The exchange of the first two numbers. -/
private def headSwap (k : ℕ) : Equiv.Perm (Fin (k + 2)) where
  toFun := Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ)
  invFun := Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ)
  left_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => induction i using Fin.cases <;> rfl
  right_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => induction i using Fin.cases <;> rfl

/-- Invariance of unions of families under one permutation of their numbers. -/
private def IsFamilyInvariant (R : Type) [CommRing R] (e : Equiv.Perm (Fin k)) : Prop :=
  ∀ (A : Fin k → Type) [∀ i, Fintype (A i)] (f : ∀ i, LeggedSpace R (A i)),
    familyCls R A f = mapLegsCls R (Equiv.sigmaCongrLeft e)
      (familyCls R (fun i => A (e i)) fun i => f (e i))

/-- The trivial renumbering. -/
private theorem isFamilyInvariant_one : IsFamilyInvariant R (1 : Equiv.Perm (Fin k)) := by
  intro A _ f
  rw [show Equiv.sigmaCongrLeft (β := A) (1 : Equiv.Perm (Fin k)) = Equiv.refl _ from
    Equiv.ext fun _ => rfl]
  exact (mapLegsCls_refl _).symm

/-- Renumberings compose. -/
private theorem IsFamilyInvariant.mul {a b : Equiv.Perm (Fin k)} (ha : IsFamilyInvariant R a)
    (hb : IsFamilyInvariant R b) : IsFamilyInvariant R (a * b) := by
  intro A _ f
  rw [ha A f, hb (fun i => A (a i)) fun i => f (a i), mapLegsCls_trans]
  refine congrArg (fun π => mapLegsCls R π _) (Equiv.ext fun _ => rfl)

/-- Renaming legs of the second of two disjoint graphs. -/
private theorem unionCls_mapLegsCls_right {A B B' : Type} [Fintype A] [Fintype B] [Fintype B']
    (π : B ≃ B') (x : LeggedSpace R A) (y : LeggedSpace R B) :
    unionCls R x (mapLegsCls R π y) =
      mapLegsCls R ((Equiv.refl A).sumCongr π) (unionCls R x y) := by
  rw [← unionCls_mapLegsCls, mapLegsCls_refl]

/-- A renumbering of the members after the first. -/
private theorem IsFamilyInvariant.consPerm {e : Equiv.Perm (Fin k)} (he : IsFamilyInvariant R e) :
    IsFamilyInvariant R (LeggedGraph.consPerm e) := by
  intro A _ f
  rw [familyCls_succ, he (fun i => A i.succ) fun i => f i.succ, unionCls_mapLegsCls_right,
    mapLegsCls_trans]
  refine Eq.trans ?_ (mapLegsCls_trans _ _ _).symm
  refine congrArg (fun π => mapLegsCls R π _) (Equiv.ext ?_)
  rintro (a | ⟨i, a⟩) <;> rfl

/-- Two members of a union in the other order, each after some renaming. -/
private theorem unionCls_swap_members {A B C D E G : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype G] (a : LeggedSpace R A) (b : LeggedSpace R B)
    (F : LeggedSpace R C) (P : A ⊕ D ≃ G) (Q : B ⊕ C ≃ D) (Q' : A ⊕ C ≃ E) (S : B ⊕ E ≃ G)
    (h : ∀ x, P ((Equiv.refl A).sumCongr Q (Equiv.sumAssoc A B C
      ((Equiv.sumComm B A).sumCongr (Equiv.refl C) ((Equiv.sumAssoc B A C).symm x)))) =
        S ((Equiv.refl B).sumCongr Q' x)) :
    mapLegsCls R P (unionCls R a (mapLegsCls R Q (unionCls R b F))) =
      mapLegsCls R S (unionCls R b (mapLegsCls R Q' (unionCls R a F))) := by
  rw [unionCls_mapLegsCls_right, unionCls_mapLegsCls_right, unionCls_assoc a b F,
    unionCls_assoc b a F, unionCls_comm b a, unionCls_mapLegsCls_left (Equiv.sumComm B A),
    mapLegsCls_trans, mapLegsCls_trans, mapLegsCls_trans, mapLegsCls_trans, mapLegsCls_trans]
  refine congrArg (fun π => mapLegsCls R π _) (Equiv.ext fun x => ?_)
  simpa using h (Equiv.sumAssoc B A C x)

/-- The exchange of the first two members. -/
private theorem isFamilyInvariant_headSwap : IsFamilyInvariant R (LeggedGraph.headSwap k) := by
  intro A _ f
  refine Eq.trans ?_ (mapLegsCls_trans _ _ _).symm
  exact unionCls_swap_members (f 0) (f (0 : Fin (k + 1)).succ)
    (familyCls R (fun i : Fin k => A i.succ.succ) fun i => f i.succ.succ) _ _ _ _
    (by rintro (b | a | ⟨i, c⟩) <;> rfl)

/-- The union of a family does not depend on its order. -/
private theorem isFamilyInvariant : ∀ {k : ℕ} (e : Equiv.Perm (Fin k)), IsFamilyInvariant R e
  | 0, e => by
    rw [Subsingleton.elim e 1]
    exact isFamilyInvariant_one
  | k + 1, e => by
    obtain ⟨⟨p, e'⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective e
    rw [show Equiv.Perm.decomposeFin.symm (p, e') = Equiv.swap 0 p * LeggedGraph.consPerm e' from
      Equiv.ext fun i => by
        induction i using Fin.cases <;>
          simp [LeggedGraph.consPerm, Equiv.Perm.decomposeFin_symm_apply_zero,
            Equiv.Perm.decomposeFin_symm_apply_succ]]
    refine IsFamilyInvariant.mul ?_ (isFamilyInvariant e').consPerm
    induction p using Fin.cases with
    | zero =>
      rw [Equiv.swap_self]
      exact isFamilyInvariant_one
    | succ q =>
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := q.isLt; omega⟩
      set σ := LeggedGraph.consPerm (Equiv.swap 0 q)
      have hσ : σ * σ = 1 := Equiv.ext fun i => by
        induction i using Fin.cases <;> simp [σ, LeggedGraph.consPerm]
      have hh : LeggedGraph.headSwap j = Equiv.swap 0 1 := Equiv.ext fun i => by
        induction i using Fin.cases with
        | zero => simp [LeggedGraph.headSwap]
        | succ i =>
          induction i using Fin.cases with
          | zero => rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right]; rfl
          | succ i =>
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
              fun h => Fin.succ_ne_zero i (Fin.succ_injective _
                  (h.trans Fin.succ_zero_eq_one.symm))]
            simp [LeggedGraph.headSwap]
      have hs : σ * Equiv.swap 0 1 * σ = Equiv.swap 0 q.succ := by
        rw [Equiv.mul_swap_eq_swap_mul, mul_assoc, hσ, mul_one]
        congr 1
      rw [← hs, ← hh]
      exact ((isFamilyInvariant _).consPerm.mul isFamilyInvariant_headSwap).mul
        (isFamilyInvariant _).consPerm

/-- Renumbering the members of a family renames the legs of its union. -/
theorem familyCls_equiv {k' : ℕ} (e : Fin k' ≃ Fin k) (A : Fin k → Type) [∀ i, Fintype (A i)]
    (f : ∀ i, LeggedSpace R (A i)) :
    familyCls R A f = mapLegsCls R (Equiv.sigmaCongrLeft e)
      (familyCls R (fun i => A (e i)) fun i => f (e i)) := by
  obtain rfl : k' = k := Fin.equiv_iff_eq.1 ⟨e⟩
  exact isFamilyInvariant e A f

end LeggedGraph

namespace LMO

open LeggedGraph JacobiDiagram

variable {R : Type} [CommRing R] [Algebra ℚ R] {n k k' : ℕ}

/-- Renaming the circles of a chord diagram does not change the value of `ι_n`. -/
theorem iotaDiagram_mapCircles (e : Fin k ≃ Fin k') {d : ℕ}
    (w : ChordWord (Skeleton.circles k) (Fin d)) :
    iotaDiagram R n (w.mapCircles e).toJacobiDiagram = iotaDiagram R n w.toJacobiDiagram := by
  set D := w.toJacobiDiagram
  set D' := (w.mapCircles e).toJacobiDiagram
  let g : D'.Ends → D.Ends := Sum.map id (Sum.map
    (fun q => ⟨(circlesCongr e).symm q.1, q.2⟩) id)
  have hg : Function.Injective g := Function.Injective.sumMap Function.injective_id
    (Function.Injective.sumMap (fun q q' h => (Equiv.sigmaCongrLeft (circlesCongr e).symm
      (β := fun c => Fin (D.numPoints c))).injective h) Function.injective_id)
  have hlab : ∀ b, ChordWord.wordLabel w.word (g b) =
      ChordWord.wordLabel (w.mapCircles e).word b := by
    rintro (q | q | j) <;> rfl
  have hmate : ∀ a, D.mate (g a) = g (D'.mate a) := fun a =>
    w.isEdgeLabelling_toJacobiDiagram.2 _ _ (hg.ne (D'.mate_ne a))
      ((hlab _).trans (((w.mapCircles e).isEdgeLabelling_toJacobiDiagram.1 a).trans (hlab a).symm))
  let π : (Σ j : Fin k', Fin (D'.numPoints (.inl j))) ≃ Σ i : Fin k, Fin (D.numPoints (.inl i)) :=
    Equiv.sigmaCongrLeft (β := fun i => Fin (D.numPoints (.inl i))) e.symm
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
  have hF : circleForests R n (fun i => D.numPoints (.inl i)) =
      mapLegsCls R π (circleForests R n fun j => D'.numPoints (.inl j)) :=
    familyCls_equiv e.symm _ _
  rw [iotaDiagram, iotaDiagram, key, hF]
  exact congrArg _ ((pairCls_mapLegsCls _ π _ _).symm.trans
    (congrArg (fun u => pairCls _ u _) (mapLegsCls_cls π _)))

/-- Renaming the circles does not change the value of `ι_n` on chord diagrams. -/
theorem iotaChord_mapCircles (e : Fin k ≃ Fin k') {d : ℕ}
    (x : FramedChordSpace R (Skeleton.circles k) d) :
    iotaChord R n k' d (FramedChordSpace.mapCircles e x) = iotaChord R n k d x := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.mapCircles_ofDiagram, ChordDiagram.mapCircles_mk, iotaChord_ofDiagram,
      iotaChord_ofDiagram, iotaDiagram_mapCircles]
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- The class of `ι_n` of a series does not depend on the numbering of the circles. -/
theorem iotaSeries_mapCircles (e : Fin k ≃ Fin k')
    (J : ∀ d, FramedChordSpace R (Skeleton.circles k) d) :
    iotaSeries n (fun d => FramedChordSpace.mapCircles e (J d)) = iotaSeries n J := by
  have hk : k = k' := Fin.equiv_iff_eq.1 ⟨e⟩
  simp only [iotaSeries, iotaChord_mapCircles]
  subst hk
  rfl

end LMO

end Canon.FiniteType
