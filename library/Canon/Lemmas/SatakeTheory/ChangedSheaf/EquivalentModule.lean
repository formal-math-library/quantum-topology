import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges

/-!
# A different equivalent module

Semifree modules come with a ranked basis, so every one of them is quasi-isomorphic to a different
one: the ranks of the generators can be raised, and where there are none the module is the cone of
an identity.  So every vertex of the family of modules over one position has an equivalence to
another vertex.

## Main results

* `DerivedGeometry.SemifreeModule.exists_quasiIsomorphism_ne`
* `DerivedGeometry.exists_isCoCartesianEdge_ne`
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreeModule

variable {A : DGAlgCat.{u} k}

/-- The module with the ranks of its generators raised by one. -/
def raiseRank (M : SemifreeModule A) : SemifreeModule A where
  basis := M.basis
  degree := M.degree
  rank i := M.rank i + 1
  differential := M.differential
  differential_mem := M.differential_mem
  rank_lt i j h := Nat.succ_lt_succ (M.rank_lt i j h)
  differential_sq := M.differential_sq

/-- It is a different one if there are generators. -/
theorem raiseRank_ne (M : SemifreeModule A) (i : M.basis) : M.raiseRank ≠ M := fun h =>
  Nat.succ_ne_self (M.rank i) (congrFun (eq_of_heq (Sigma.mk.inj_iff.1
    (congrArg (fun N : SemifreeModule A => (⟨N.basis, N.rank⟩ : Σ ι : Type u, ι → ℕ)) h)).2) i)

/-- **Every semifree module is quasi-isomorphic to a different one.** -/
theorem exists_quasiIsomorphism_ne (M : SemifreeModule A) :
    ∃ (N : SemifreeModule A) (g : M.toDGModule ⟶ N.toDGModule),
      DGModule.quasiIsomorphisms A g ∧ N ≠ M := by
  have hid : ∀ P : DGModule A, DGModule.quasiIsomorphisms A (𝟙 P) := fun _ =>
    DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun _ y hy => ⟨y, hy, rfl⟩
  by_cases hM : Nonempty M.basis
  · obtain ⟨i⟩ := hM
    exact ⟨M.raiseRank, 𝟙 M.toDGModule, hid _, M.raiseRank_ne i⟩
  · have := not_nonempty_iff.1 hM
    let f := 𝟙 (SemifreeModule.unit A).toDGModule
    have hx (x : M.toDGModule.carrier) : x = 0 := Subsingleton.elim (α := M.basis →₀ _) x 0
    refine ⟨cone f, M.lift (fun i => isEmptyElim i) (fun i => isEmptyElim i) fun i => isEmptyElim i,
      fun n => ⟨fun y hy => ⟨0, zero_mem _, ?_⟩, fun x _ _ => ?_⟩, fun h => ?_⟩
    · rw [map_zero, zero_sub]
      exact neg_mem (mem_boundaries_cone f (hid _) hy)
    · rw [hx x]
      exact zero_mem _
    · exact hM (h ▸ ⟨Sum.inl PUnit.unit⟩)

end SemifreeModule

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- An edge of modules over one algebra is constant on algebras and positions. -/
theorem moduleFamilyProj_incl {x y : (moduleCategory R) _⦋0⦌} (e : Edge x y) :
    (moduleFamilyProj k).app _ ((moduleCategoryIncl R).app _ e.edge) =
      (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0
        ((moduleFamilyProj k).app _ ((moduleCategoryIncl R).app _ x)) :=
  Prod.ext (((mem_ofSimplex_vertex_iff _ _).1 e.edge.1.2).trans
      (congrArg ((DGAlgebra k).σ 0) ((mem_ofSimplex_vertex_iff _ _).1 x.1.2)).symm)
    (((mem_ofSimplex_vertex_iff _ _).1 e.edge.2).trans
      (congrArg ((NFin.{u + 1}).σ 0) ((mem_ofSimplex_vertex_iff _ _).1 x.2)).symm)

variable [Algebra ℚ k]

/-- An equivalence of modules over one algebra is a coCartesian edge of the family. -/
theorem isCoCartesianEdge_incl {x y : (moduleCategory R) _⦋0⦌} (e : Edge x y)
    (he : (moduleCategory R).IsInvertibleEdge e.edge) :
    IsCoCartesianEdge (moduleFamilyProj k) ((moduleCategoryIncl R).app _ e.edge) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k) (SSet.Edge.mk' _)
    (LocalizationExistence.isInvertibleEdge_app _ he)

/-- **Every vertex of the family of modules over one position is equivalent to a different one**
over the same algebra. -/
theorem exists_isCoCartesianEdge_ne (x : (moduleFamily k) _⦋0⦌)
    (hx : (moduleFamilyToNFin k).app _ x = NFin.pt.{u + 1} 1) :
    ∃ e : (moduleFamily k) _⦋1⦌, IsCoCartesianEdge (moduleFamilyProj k) e ∧
      (moduleFamilyProj k).app _ e = (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0
        ((moduleFamilyProj k).app _ x) ∧
      (moduleFamily k).δ 1 e = x ∧ (moduleFamily k).δ 0 e ≠ x := by
  obtain ⟨R, M, rfl⟩ : ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (M : SemifreeModule R.1.obj), (moduleCategoryIncl R).app _ (moduleObject R M) = x := by
    have hc : (FinPtd.of (tupleOf x).index.card : FinPtd.{u + 1}) = FinPtd.of 1 :=
      congrArg (fun F : ComposableArrows FinPtd.{u + 1} 0 => F.obj 0) hx
    rw [← tupleVertex_tupleOf x]
    generalize tupleOf x = T at hc
    obtain ⟨R, ⟨p⟩, M⟩ := T
    obtain rfl : p = 1 := congrArg (fun j : FinPtd.{u + 1} => j.card) hc
    refine ⟨R, M 0, ?_⟩
    have : M = fun _ => M 0 := funext fun i => congrArg M (Fin.fin_one_eq_zero i)
    rw [this]
    rfl
  have := quasicategory_moduleCategory R
  obtain ⟨N, g, hg, hne⟩ := M.exists_quasiIsomorphism_ne
  let e := chainMapEdge (R := R) (DGModule.homCycleOfHom g)
  refine ⟨(moduleCategoryIncl R).app _ e.edge, isCoCartesianEdge_incl e ?_, moduleFamilyProj_incl e,
    congrArg (fun z => z.1.1) e.src_eq, fun h => hne ?_⟩
  · exact (SSet.isInvertibleEdge_iff_isIso_homMk _).2
      (SemifreePair.isIso_homMk_chainMapEdge_ofHom hg)
  · have h' : (⟨R, FinPtd.of 1, fun _ => N⟩ : SemifreeTuple k) = ⟨R, FinPtd.of 1, fun _ => M⟩ :=
      congrArg tupleOf ((congrArg (fun z => z.1.1) e.tgt_eq).symm.trans h)
    exact congrFun (eq_of_heq (SemifreeTuple.mk.inj h').2.2) 0

end DerivedGeometry

end
