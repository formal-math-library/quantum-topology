import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedPoints

/-!
# The graphs of the marks of tuples

Over operations whose outputs see graphs and have one cluster, the graphs of the marks of a tuple
count, and so do those of its set of entries.

## Main definitions and results

* `SatakeTheory.SeesCluster`: the condition on operations.
* `SatakeTheory.SeesCluster.seesGraph`, `SatakeTheory.SeesCluster.seesSubset`: the graphs count.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits CartesianMonoidalCategory DerivedGeometry
  LanglandsStatement
open LanglandsTheory.SpectralFibration (SeesGraphs)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {C : Type (u + 1)} [Category.{0} C] {T : C ⥤ HeckeOperation.{u}} {ι : Type u}
  {K : SSet.{u + 1}}

/-- The outputs of operations see graphs, and their labels form one cluster. -/
structure SeesCluster (T : C ⥤ HeckeOperation.{u}) : Prop where
  seesGraphs (c : C) : SeesGraphs (outputSlot (T.obj c))
  sameCluster (c : C) (i j) : (outputSlot (T.obj c)).SameCluster i j

namespace SeesCluster

variable (hs : SeesCluster T) {P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
  {c : K ⟶ nerve C} (h : c ≫ nerveMap T = (P ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _)

include hs h

/-- Over a vertex the tuples are tuples of points of the curve, whose graphs count. -/
theorem exists_tuple (v : Δ[0] ⟶ K) : ∃ (c₀ : C)
    (τ : Δ[0] ⟶ (tuplesDeRham X (ULift.{u} (Fin (outputSlot (T.obj c₀)).labels))).points),
      v ≫ c = SSet.const (nerveEquiv.symm c₀) ∧
        v ≫ P ≫ dgPointTuples X W =
          τ ≫ labelledTuples X (hs.sameCluster c₀) Equiv.ulift.symm ∧ SeesGraph (v ≫ P) τ := by
  obtain ⟨c₀, hc⟩ : ∃ c₀, v ≫ c = SSet.const (nerveEquiv.symm c₀) :=
    ⟨nerveEquiv (SSet.yonedaEquiv (v ≫ c)), (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
      ((SSet.yonedaEquiv_symm_zero _).trans
        (congrArg SSet.const (nerveEquiv.symm_apply_apply _).symm))⟩
  have hq : (v ≫ P ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm (T.obj c₀)) := by
    refine (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) h.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap T) hc).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))))
  obtain ⟨τ, hτ⟩ := exists_eq_labelledTuples X (hs.sameCluster c₀) Equiv.ulift.symm _ hq
  refine ⟨c₀, τ, hc, hτ.symm, seesPoints_of_labels ?_ fun w => Or.inr ⟨T.obj c₀, hs.sameCluster c₀,
    Equiv.ulift.symm, hs.seesGraphs c₀, Equiv.ulift.symm.surjective, ?_⟩⟩
  · rw [Category.assoc v P, ← hτ, Category.assoc, labelledTuples_toAlgebras]
  · rw [Category.assoc v P, ← hτ]
    rfl

/-- **The graphs of the marks of tuples count.** -/
theorem seesGraph (m : OutputMarks T ι) : SeesGraph P (markedTuple h m) := by
  refine SeesPoints.of_vertices (markedTuple_proj h m) fun v => ?_
  obtain ⟨c₀, τ, hc, hτ, hv⟩ := hs.exists_tuple h v
  have h' : (v ≫ c) ≫ nerveMap T = (v ≫ P ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
    rw [Category.assoc, h, ← Category.assoc]
  have e := (comp_markedTuple h m v h').trans
    (markedTuple_labelledTuples h' m (hs.sameCluster c₀) Equiv.ulift.symm hc hτ)
  have hv' := hv.diagonal (Equiv.ulift.symm ∘ m.mark c₀)
  rw [SeesGraph, Category.assoc, ← e] at hv'
  exact hv'

/-- **The graphs of their sets of entries count.** -/
theorem seesSubset (m : OutputMarks T ι) (hT : KeepsAllLabels T) :
    SeesSubset P (markedSubset h m hT) := by
  refine SeesPoints.of_vertices ?_ fun v => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (markedSubset h m hT ≫ ·)
      (Prestack.Hom.points_proj (markedRan.subset X ι))).trans (markedSubset_proj h m hT))
  obtain ⟨c₀, τ, hc, hτ, hv⟩ := hs.exists_tuple h v
  have h' : (v ≫ c) ≫ nerveMap T = (v ≫ P ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
    rw [Category.assoc, h, ← Category.assoc]
  have : Nonempty (ULift.{u} (Fin (outputSlot (T.obj c₀)).labels)) := (hT.nonempty c₀).map ULift.up
  have e := (comp_markedSubset h m hT v h').trans (markedSubset_labelledTuples h' m hT
    (hs.sameCluster c₀) Equiv.ulift.symm Equiv.ulift.symm.surjective hc hτ)
  have hv' := hv.tupleMarked (Equiv.ulift.symm ∘ m.mark c₀)
  rw [SeesSubset, Category.assoc, ← e, Category.assoc v] at hv'
  exact hv'

end SeesCluster

end SatakeTheory

end
