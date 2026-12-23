/-
The twisted chain complex with trivial coefficients computes the singular homology of a
triangulated space.
-/
import Canon.Triangulation.Torsion
import Canon.Lemmas.Triangulation.TwistedCellular
import Canon.Lemmas.Triangulation.TwistedFace
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Torsion.MatrixComplex

/-!
# Simplicial and singular homology of a triangulated space

* `TriangulationB.cellularDifferential_ballMap`: in the CW structure of a triangulation the
  cellular differential of a simplex, with coefficients in any commutative ring, is the
  alternating sum of its faces.
* `TriangulationB.nonempty_homology_twistedChainComplex_one_iso`: for the trivial character the
  twisted chain complex has the singular homology of the space with coefficients in the field.
-/

open CategoryTheory AlgebraicTopology

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] [T2Space X] (T : TriangulationB X)

/-- In the CW structure of a triangulation the cellular differential of an `(n + 1)`-simplex,
with coefficients in a commutative ring, is the alternating sum of its faces. -/
theorem cellularDifferential_ballMap (R : Type) [CommRing R] {n : ℕ} (q : T.Simplex (n + 1)) :
    letI := T.cwComplex
    ((Topology.RelCWComplex.cellularChainComplexB R (id : X → X) (Set.univ : Set X)).d
          (n + 1) n).hom
        (Topology.RelCWComplex.cellClass R (id : X → X) (Set.univ : Set X) (n + 1) q.ballMap) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        Topology.RelCWComplex.cellClass R (id : X → X) (Set.univ : Set X) n
          (q.face i).ballMap := by
  let _ := T.cwComplex
  have h1 : ∀ x, q.toSingular x ∈
      Topology.RelCWComplex.liftedSkeletonLT (id : X → X) (Set.univ : Set X) (n + 2) :=
    fun x => Simplex.toSingular_mem_skeletonLT T q x
  have h2 : ∀ (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))),
      q.toSingular (stdFace i x) ∈
        Topology.RelCWComplex.liftedSkeletonLT (id : X → X) (Set.univ : Set X) (n + 1) :=
    fun i x => by
      rw [q.toSingular_stdFace i x]
      exact Simplex.toSingular_mem_skeletonLT T (q.face i) x
  have h3 : ∀ i : Fin (n + 2), IsCycle R
      (relativeChainComplex R
        (Topology.RelCWComplex.liftedSkeletonLT (id : X → X) (Set.univ : Set X) (n + 1))
        (Topology.RelCWComplex.liftedSkeletonLT (id : X → X) (Set.univ : Set X) n)
        (Topology.RelCWComplex.liftedSkeletonLT_subset_succ (id : X → X) (Set.univ : Set X) n)) n
      (((toRelativeChainComplex R
        (Topology.RelCWComplex.liftedSkeletonLT (id : X → X) (Set.univ : Set X) (n + 1))
        (Topology.RelCWComplex.liftedSkeletonLT (id : X → X) (Set.univ : Set X) n)
        (Topology.RelCWComplex.liftedSkeletonLT_subset_succ (id : X → X)
          (Set.univ : Set X) n)).f n).hom
          (singularChainComplexB.ofSimplex R n
            (corestrict (q.toSingular.comp (stdFace i))
              (Topology.RelCWComplex.liftedSkeletonLT (id : X → X) (Set.univ : Set X) (n + 1))
              (h2 i)))) := by
    intro i
    cases n with
    | zero => exact isCycle_zero R _
    | succ m =>
      refine isCycle_toRelativeChainComplex_ofSimplex R _ _ _ m
        (q.toSingular.comp (stdFace i)) (h2 i) fun j y => ?_
      change q.toSingular (stdFace i (stdFace j y)) ∈ _
      rw [q.toSingular_stdFace i, (q.face i).toSingular_stdFace j y]
      exact Simplex.toSingular_mem_skeletonLT T ((q.face i).face j) y
  have key := Topology.RelCWComplex.cellularChainComplex_d_ofSimplex R (id : X → X)
    (Set.univ : Set X) n q.toSingular h1 h2 h3
  unfold Topology.RelCWComplex.cellClass
  have hface : ∀ i : Fin (n + 2),
      (q.face i).ballMap.comp (stdSimplex.toClosedBall n) = q.toSingular.comp (stdFace i) :=
    fun i => ContinuousMap.ext fun x => by
      rw [ContinuousMap.comp_apply, Simplex.ballMap_toClosedBall]
      exact (q.toSingular_stdFace i x).symm
  have htop : q.ballMap.comp (stdSimplex.toClosedBall (n + 1)) = q.toSingular :=
    ContinuousMap.ext fun x => q.ballMap_toClosedBall x
  simp only [hface, htop]
  exact key

/-- For the trivial character the twisted chain complex computes the singular homology of the
triangulated space with coefficients in the field, in every degree. -/
theorem nonempty_homology_twistedChainComplex_one_iso {F : Type} [Field F] {x₀ : X}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    Nonempty ((T.twistedChainComplex
        (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F) γ).homology n ≃ₗ[F]
      (singularChainComplexB F X).homology n) := by
  let _ := T.cwComplex
  have _ := T.finite_cwComplex
  choose b hb using fun m =>
    Topology.RelCWComplex.exists_basis_cellularChainComplex_id F (Set.univ : Set X) m
  let D := Topology.RelCWComplex.cellularChainComplexB F (id : X → X) (Set.univ : Set X)
  let C := T.twistedChainComplex
    (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F) γ
  let f : ∀ m, C.X m ≃ₗ[F] D.X m := fun m =>
    (Pi.basisFun F (T.Simplex m × Fin 1)).equiv (b m)
      ((Equiv.prodUnique (T.Simplex m) (Fin 1)).trans Equiv.ulift.symm)
  have hfs : ∀ m (s : T.Simplex m), f m (Pi.single (s, 0) 1 : T.Simplex m × Fin 1 → F) =
      Topology.RelCWComplex.cellClass F (id : X → X) (Set.univ : Set X) m s.ballMap := by
    intro m s
    change (Pi.basisFun F (T.Simplex m × Fin 1)).equiv (b m) _ _ = _
    rw [← Pi.basisFun_apply F (T.Simplex m × Fin 1) (s, 0), Module.Basis.equiv_apply]
    exact hb m (ULift.up s) s.ballMap fun x => (s.cellFun_coe x).symm
  have hcomm : ∀ m, ((f (m + 1)).toModuleIso.hom ≫ D.d (m + 1) m) =
      C.d (m + 1) m ≫ (f m).toModuleIso.hom := by
    intro m
    refine ModuleCat.hom_ext ((Pi.basisFun F (T.Simplex (m + 1) × Fin 1)).ext fun p => ?_)
    obtain ⟨q, i⟩ := p
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (D.d (m + 1) m).hom (f (m + 1) _) = f m ((C.d (m + 1) m).hom _)
    rw [Pi.basisFun_apply]
    refine (congrArg (D.d (m + 1) m).hom (hfs (m + 1) q)).trans ?_
    refine (T.cellularDifferential_ballMap F q).trans ?_
    have hC : (C.d (m + 1) m).hom (Pi.single (q, 0) 1 : T.Simplex (m + 1) × Fin 1 → F) =
        ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
          (Pi.single (q.face j, 0) 1 : T.Simplex m × Fin 1 → F) := by
      refine (Torsion.matrixComplex_d_apply (fun l => T.twistedBoundary 1 γ l)
        (T.twistedBoundary_mul_twistedBoundary 1 γ) m _).trans ?_
      funext p
      rw [Matrix.mulVec_single_one, Matrix.col_apply, T.twistedBoundary_one,
        if_pos (Subsingleton.elim _ _), Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨p, i⟩ := p
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Pi.smul_apply, Pi.single_apply]
      by_cases h : q.1.erase (q.vertex j) = p.1
      · have hp : ((p, (0 : Fin 1)) = (q.face j, 0)) := Prod.ext (Subtype.ext h.symm) rfl
        rw [if_pos h, if_pos hp, zsmul_one]
        push_cast
        rfl
      · have hp : ((p, (0 : Fin 1)) ≠ (q.face j, 0)) := fun h' =>
          h ((congrArg (fun r : T.Simplex m × Fin 1 => r.1.1) h').symm)
        rw [if_neg h, if_neg hp, smul_zero]
    refine Eq.trans ?_ (congrArg (f m) hC).symm
    refine Eq.trans ?_ (map_sum (f m) _ _).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    exact ((map_zsmul (f m) _ _).trans (congrArg _ (hfs m _))).symm
  let iso : C ≅ D := HomologicalComplex.Hom.isoOfComponents (fun m => (f m).toModuleIso)
    fun i j hij => by
      obtain rfl : j + 1 = i := hij
      exact hcomm j
  obtain ⟨e, -⟩ := Topology.RelCWComplex.exists_linearEquiv_isCellularRepresentative_id F
    (X := X) n
  exact ⟨((HomologicalComplex.homologyFunctor (ModuleCat F) (ComplexShape.down ℕ) n).mapIso
    iso).toLinearEquiv.trans e⟩

end TriangulationB
