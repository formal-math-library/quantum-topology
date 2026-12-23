/-
The cellular differential of a lifted simplex, over any ring of coefficients.
-/
import Canon.Lemmas.Triangulation.TwistedCellular

/-!
# The cellular differential of a lifted simplex over any ring of coefficients

Let `T` be a triangulation of a space `X`, with the CW structure whose cells are the simplices,
and let `p : E → X` be a map.  For every commutative ring `R` and every singular simplex `σ` of
`E` over a simplex of `T`, the differential of the cellular chain complex of `E` with
coefficients in `R` sends the class of `σ` to the alternating sum of the classes of the faces of
`σ` (`TriangulationB.cellularChainComplexB_d_cellClass_ballLift`).  The same formula holds in
the complex over the group algebra `R[G]` of a group `G` acting on `E` along the fibres of `p`
(`TriangulationB.equivariantCellularComplex_d_equivariantCellClass_ballLift`).

The case `R = ℤ` is `TriangulationB.cellularChainComplex_d_cellClass_ballLift`.
-/

open Set Topology AlgebraicTopology Topology.RelCWComplex

universe v w

namespace TriangulationB

variable (R : Type v) [CommRing R] {X E : Type} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace E]

/-- The cellular differential of a lifted simplex, with coefficients in any commutative ring
`R`: for a singular simplex `σ` of a space `E` over a triangulated space that lies over the
simplex `q`, the cellular differential sends the class of `σ` to the alternating sum of the
classes of the faces of `σ`. -/
theorem cellularChainComplexB_d_cellClass_ballLift (T : TriangulationB X) (p : E → X) {n : ℕ}
    (q : T.Simplex (n + 1)) (σ : C(stdSimplex ℝ (Fin (n + 2)), E))
    (hσ : ∀ x, p (σ x) = q.toSingular x) :
    letI := T.cwComplex
    ((cellularChainComplexB R p (univ : Set X)).d (n + 1) n).hom
        (cellClass R p (univ : Set X) (n + 1) (ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        cellClass R p (univ : Set X) n (ballLift (σ.comp (stdFace i))) := by
  let _ := T.cwComplex
  have h1 : ∀ x, σ x ∈ liftedSkeletonLT p (univ : Set X) (n + 2) := fun x => by
    have hx := Simplex.toSingular_mem_skeletonLT T q x
    rw [← hσ] at hx
    exact hx
  have h2 : ∀ (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))),
      σ (stdFace i x) ∈ liftedSkeletonLT p (univ : Set X) (n + 1) := fun i x => by
    have hx := Simplex.toSingular_mem_skeletonLT T (q.face i) x
    rw [← q.toSingular_stdFace i x, ← hσ] at hx
    exact hx
  have h3 : ∀ i : Fin (n + 2), IsCycle R
      (relativeChainComplex R (liftedSkeletonLT p (univ : Set X) (n + 1))
        (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p (univ : Set X) n))
      n
      (((toRelativeChainComplex R (liftedSkeletonLT p (univ : Set X) (n + 1))
        (liftedSkeletonLT p (univ : Set X) n)
        (liftedSkeletonLT_subset_succ p (univ : Set X) n)).f n).hom
          (singularChainComplexB.ofSimplex R n
            (corestrict (σ.comp (stdFace i)) (liftedSkeletonLT p (univ : Set X) (n + 1))
              (h2 i)))) := by
    intro i
    cases n with
    | zero => exact isCycle_zero R _
    | succ m =>
      refine isCycle_toRelativeChainComplex_ofSimplex R _ _ _ m (σ.comp (stdFace i)) (h2 i)
        fun j y => ?_
      have hy := Simplex.toSingular_mem_skeletonLT T ((q.face i).face j) y
      rw [← (q.face i).toSingular_stdFace j y, ← q.toSingular_stdFace i, ← hσ] at hy
      exact hy
  have key := cellularChainComplex_d_ofSimplex R p (univ : Set X) n σ h1 h2 h3
  unfold cellClass
  simp_rw [ballLift_comp_toClosedBall]
  exact key

variable {p : E → X} {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- The differential of a lifted simplex in the equivariant cellular chain complex over the
group algebra `R[G]`, for any commutative ring `R`: for a space `E` over a triangulated space,
with a group acting on `E` along the fibres, and a singular simplex `σ` of `E` over the simplex
`q`, the differential sends the class of `σ` to the alternating sum of the classes of the faces
of `σ`. -/
theorem equivariantCellularComplex_d_equivariantCellClass_ballLift (T : TriangulationB X)
    (hp : ∀ (g : G) (e : E), p (g • e) = p e) {n : ℕ} (q : T.Simplex (n + 1))
    (σ : C(stdSimplex ℝ (Fin (n + 2)), E)) (hσ : ∀ x, p (σ x) = q.toSingular x) :
    letI := T.cwComplex
    ((equivariantCellularComplex R (univ : Set X) G hp).d (n + 1) n).hom
        (equivariantCellClass R (univ : Set X) G hp (n + 1) (ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        equivariantCellClass R (univ : Set X) G hp n (ballLift (σ.comp (stdFace i))) := by
  let _ := T.cwComplex
  have key := T.cellularChainComplexB_d_cellClass_ballLift R p q σ hσ
  have key' : (cellularDifferential R p (univ : Set X) n).hom
      (cellClass R p (univ : Set X) (n + 1) (ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (cellClass R p (univ : Set X) n (ballLift (σ.comp (stdFace i))) :
          cellularChainGroup R p (univ : Set X) n) :=
    (congrArg (fun φ => φ.hom (cellClass R p (univ : Set X) (n + 1) (ballLift σ)))
      (cellularChainComplex_dB R p (univ : Set X) n)).symm.trans key
  refine ((equivariantCellularComplex_d_apply R (univ : Set X) G hp n _).trans
    (congrArg (deckRepresentation R (univ : Set X) G hp n).asModuleEquiv.symm key')).trans ?_
  refine (map_sum (deckRepresentation R (univ : Set X) G hp n).asModuleEquiv.symm _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact map_zsmul (deckRepresentation R (univ : Set X) G hp n).asModuleEquiv.symm _ _

end TriangulationB
