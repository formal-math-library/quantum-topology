/-
The cellular chain complex of an abelian covering of a triangulated space in the bases of lifted
simplices.
-/
import Canon.Lemmas.CWComplex.SimplexBoundary
import Canon.Lemmas.CWComplex.TorsionComp
import Canon.Lemmas.Torsion.ModelComplex
import Canon.Lemmas.Triangulation.CoverLift
import Canon.Lemmas.Triangulation.TwistedBoundary

/-!
# Lifted simplices as a basis of the cellular chains of an abelian covering

Let `T` be a triangulation of a space `X` with base point `x₀`, `γ` a family of classes of paths
from `x₀` to the points of `X`, and `β` a homomorphism from the fundamental group onto a
commutative group `G`.

* `TriangulationB.groupRingBoundary T β γ n`: the matrix over the group ring `ℤ[G]` of the
  boundary operator from the `(n + 1)`-simplices to the `n`-simplices, lifted to the covering
  of `X` with group `G`: it is `TriangulationB.twistedBoundary` with the class of a loop replaced
  by its image in `G`.
* `TriangulationB.exists_basis_basisMatrix_eq`: there is a regular covering of `X` with group
  `G` and path connected total space such that, for every ring homomorphism `ψ` from `ℤ[G]` to a
  commutative ring `Λ`, the complex `Λ ⊗_ψ C_*(E)` of cellular chains has bases in which the
  matrices of its differentials are the images under `ψ` of the matrices
  `TriangulationB.groupRingBoundary T β γ n`.
-/

open AlgebraicTopology

namespace Topology.RelCWComplex

universe u u' v w

variable (R : Type v) [CommRing R] {E : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace X] [T2Space X] {p : E → X} (C : Set X) {D : Set X} [RelCWComplex C D]
  (G : Type w) [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- The differential of the equivariant cellular chain complex is the cellular differential. -/
theorem equivariantCellularComplex_d_apply (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (n : ℕ) (y : cellularChainGroup R p C (n + 1)) :
    ((equivariantCellularComplex R C G hp).d (n + 1) n).hom
        ((deckRepresentation R C G hp (n + 1)).asModuleEquiv.symm y) =
      (deckRepresentation R C G hp n).asModuleEquiv.symm
        ((cellularDifferential R p C n).hom y) := by
  unfold equivariantCellularComplex
  change (ModuleCat.Hom.hom (ChainComplex.of.d (fun n => ModuleCat.of (MonoidAlgebra R G)
    (deckRepresentation R C G hp n).asModule) _ (n + 1) n)) _ = _
  rw [ChainComplex.of_d]
  rfl

end Topology.RelCWComplex

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
  {G : Type} [CommGroup G]

/-- The matrix over the group ring `ℤ[G]` of the boundary operator from the `(n + 1)`-simplices
to the `n`-simplices of a triangulated space, for the lifts of the simplices to the covering
with group `G` given by a homomorphism `β` from the fundamental group to `G` and classes of
paths `γ`: the entry at an `n`-simplex `p` and an `(n + 1)`-simplex `q` is the sum, over the
vertices `v` of `q` with `q ∖ {v} = p`, of the sign of the position of `v` in `q` times the
image in `G` of the class of the edge from the least vertex of `q` to the least vertex of
`p`. -/
noncomputable def groupRingBoundary (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    Matrix (T.Simplex n) (T.Simplex (n + 1)) (MonoidAlgebra ℤ G) :=
  fun p q => ∑ v ∈ q.1, if q.1.erase v = p.1 then
    (-1) ^ (q.1.filter (· < v)).card *
      MonoidAlgebra.of ℤ G (β (T.edgeLoop γ (q.vertex 0) (p.vertex 0)))
  else 0

/-- The entries of the boundary matrix over the group ring as a sum over the faces of the
column simplex, in the order of its vertices. -/
theorem groupRingBoundary_apply (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (p : T.Simplex n) (q : T.Simplex (n + 1)) :
    T.groupRingBoundary β γ n p q = ∑ i : Fin (n + 2), if q.face i = p then
      (-1) ^ (i : ℕ) *
        MonoidAlgebra.of ℤ G (β (T.edgeLoop γ (q.vertex 0) ((q.face i).vertex 0)))
    else 0 := by
  classical
  have h := Finset.sum_map Finset.univ q.vertex.toEmbedding (fun v => if q.1.erase v = p.1 then
    (-1 : MonoidAlgebra ℤ G) ^ (q.1.filter (· < v)).card *
      MonoidAlgebra.of ℤ G (β (T.edgeLoop γ (q.vertex 0) (p.vertex 0))) else 0)
  have hmap : Finset.univ.map q.vertex.toEmbedding = q.1 := Finset.map_orderEmbOfFin_univ q.1 q.2.2
  rw [hmap] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : q.face i = p
  · subst hi
    have h1 : q.1.erase (q.vertex.toEmbedding i) = (q.face i).1 := rfl
    have h2 : (q.1.filter (· < q.vertex.toEmbedding i)).card = i :=
      Simplex.card_filter_lt_vertex q i
    rw [if_pos rfl, if_pos h1, h2]
  · rw [if_neg hi, if_neg]
    exact fun h' => hi (Subtype.ext h')

/-- A point of a simplex of dimension `d` lies in the union of the cells of dimension at most
`d` of the CW structure of the triangulation. -/
theorem Simplex.toSingular_mem_skeletonLT [T2Space X] {d : ℕ} (s : T.Simplex d)
    (x : stdSimplex ℝ (Fin (d + 1))) :
    letI := T.cwComplex
    s.toSingular x ∈
      (Topology.RelCWComplex.skeletonLT (Set.univ : Set X) ((d + 1 : ℕ) : ℕ∞) : Set X) := by
  let _ := T.cwComplex
  have h := Topology.RelCWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) d
    (ULift.up s)
  rw [T.closedCell_cwComplex s] at h
  have hx : s.toSingular x ∈ T.simplex s.1 :=
    ⟨_, AbstractSimplicialComplex.map_mem_closedFace s.vertex
      (Finset.orderEmbOfFin_mem _ _) x, rfl⟩
  have h2 := h hx
  rwa [← Nat.cast_add_one] at h2

section Lift

variable {E : Type} [TopologicalSpace E]

/-- A singular simplex reparametrised radially by the closed unit ball. -/
noncomputable def ballLift {d : ℕ} (σ : C(stdSimplex ℝ (Fin (d + 1)), E)) :
    C(Metric.closedBall (0 : Fin d → ℝ) 1, E) :=
  σ.comp ⟨(stdSimplex.toClosedBallHomeomorph d).symm,
    (stdSimplex.toClosedBallHomeomorph d).symm.continuous⟩

/-- The reparametrisation by the ball, composed with the radial map from the simplex, is the
singular simplex. -/
theorem ballLift_comp_toClosedBall {d : ℕ} (σ : C(stdSimplex ℝ (Fin (d + 1)), E)) :
    (ballLift σ).comp (stdSimplex.toClosedBall d) = σ := by
  ext x
  exact congrArg σ ((stdSimplex.toClosedBallHomeomorph d).symm_apply_apply x)

/-- The cellular differential of a lifted simplex: for a singular simplex `σ` of a space `E`
over a triangulated space that lies over the simplex `q`, the cellular differential sends the
class of `σ` to the alternating sum of the classes of the faces of `σ`. -/
theorem cellularChainComplex_d_cellClass_ballLift [T2Space X] (p : E → X) {n : ℕ}
    (q : T.Simplex (n + 1)) (σ : C(stdSimplex ℝ (Fin (n + 2)), E))
    (hσ : ∀ x, p (σ x) = q.toSingular x) :
    letI := T.cwComplex
    ((Topology.RelCWComplex.cellularChainComplexB ℤ p (Set.univ : Set X)).d (n + 1) n).hom
        (Topology.RelCWComplex.cellClass ℤ p (Set.univ : Set X) (n + 1) (ballLift σ)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        Topology.RelCWComplex.cellClass ℤ p (Set.univ : Set X) n
          (ballLift (σ.comp (stdFace i))) := by
  let _ := T.cwComplex
  have h1 : ∀ x, σ x ∈ Topology.RelCWComplex.liftedSkeletonLT p (Set.univ : Set X) (n + 2) :=
    fun x => by
      have hx := Simplex.toSingular_mem_skeletonLT T q x
      rw [← hσ] at hx
      exact hx
  have h2 : ∀ (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))),
      σ (stdFace i x) ∈ Topology.RelCWComplex.liftedSkeletonLT p (Set.univ : Set X) (n + 1) :=
    fun i x => by
      have hx := Simplex.toSingular_mem_skeletonLT T (q.face i) x
      rw [← q.toSingular_stdFace i x, ← hσ] at hx
      exact hx
  have h3 : ∀ i : Fin (n + 2), IsCycle ℤ
      (relativeChainComplex ℤ (Topology.RelCWComplex.liftedSkeletonLT p (Set.univ : Set X) (n + 1))
        (Topology.RelCWComplex.liftedSkeletonLT p (Set.univ : Set X) n)
        (Topology.RelCWComplex.liftedSkeletonLT_subset_succ p (Set.univ : Set X) n)) n
      (((toRelativeChainComplex ℤ
        (Topology.RelCWComplex.liftedSkeletonLT p (Set.univ : Set X) (n + 1))
        (Topology.RelCWComplex.liftedSkeletonLT p (Set.univ : Set X) n)
        (Topology.RelCWComplex.liftedSkeletonLT_subset_succ p (Set.univ : Set X) n)).f n).hom
          (singularChainComplexB.ofSimplex ℤ n
            (corestrict (σ.comp (stdFace i))
              (Topology.RelCWComplex.liftedSkeletonLT p (Set.univ : Set X) (n + 1)) (h2 i)))) := by
    intro i
    cases n with
    | zero => exact isCycle_zero ℤ _
    | succ m =>
      refine isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ m (σ.comp (stdFace i)) (h2 i)
        fun j y => ?_
      have hy := Simplex.toSingular_mem_skeletonLT T ((q.face i).face j) y
      rw [← (q.face i).toSingular_stdFace j y, ← q.toSingular_stdFace i, ← hσ] at hy
      exact hy
  have key := Topology.RelCWComplex.cellularChainComplex_d_ofSimplex ℤ p (Set.univ : Set X) n σ
    h1 h2 h3
  unfold Topology.RelCWComplex.cellClass
  simp_rw [ballLift_comp_toClosedBall]
  exact key

end Lift

/-- **The cellular chains of an abelian covering in the bases of lifted simplices.**  Let `β`
be a homomorphism from the fundamental group of a triangulated space `X` onto a commutative
group `G`.  There is a regular covering `p : E → X` with group `G` and path connected total
space such that, for every ring homomorphism `ψ` from `ℤ[G]` to a commutative ring `Λ` and every
order `e` of the simplices, the modules of the complex `Λ ⊗_ψ C_*(E)` have bases `d` in which
the matrices of the differentials are the images under `ψ` of the matrices
`TriangulationB.groupRingBoundary T β γ n`. -/
theorem exists_basis_basisMatrix_eq [T2Space X] (β : FundamentalGroup X x₀ →* G)
    (hβ : Function.Surjective β) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    letI := T.cwComplex
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsQuotientCoveringMap p G),
      haveI := hp.toContinuousConstSMul
      ∀ {Λ : Type} [CommRing Λ] (ψ : MonoidAlgebra ℤ G →+* Λ) {N : ℕ → ℕ}
        (e : ∀ n, T.Simplex n ≃ Fin (N n)),
        ∃ d : ∀ n, Module.Basis (Fin (N n)) Λ ((ExtendScalars.complex ψ
            (Topology.RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G
              fun g _ => hp.map_smul g)).X n),
          ∀ n, Torsion.basisMatrix _ d n =
            ((T.groupRingBoundary β γ n).map ψ).submatrix (e n).symm (e (n + 1)).symm := by
  classical
  let _ := T.cwComplex
  let τ : PathTransport X G := PathTransport.ofPathClasses β γ
  have hp : IsQuotientCoveringMap (PathTransport.Cover.base : τ.Cover → X) G :=
    T.isQuotientCoveringMap_cover_base τ
  refine ⟨τ.Cover, inferInstance, inferInstance,
    PathTransport.Cover.pathConnectedSpace_ofPathClasses β hβ γ, PathTransport.Cover.base, hp, ?_⟩
  intro Λ _ ψ N e
  obtain ⟨L, hL1, hL2, hL3⟩ := T.exists_simplexLift τ
  -- the fundamental family of the lifted simplices
  let f : Topology.CWComplex.FundamentalFamily (PathTransport.Cover.base : τ.Cover → X) :=
    Topology.CWComplex.FundamentalFamily.mk hp.isCoveringMap (fun n i => ballLift (L n i.down))
      (fun n i v => (hL1 n i.down _).trans (i.down.cellFun_coe v).symm)
  obtain ⟨d, hd⟩ := Topology.RelCWComplex.exists_basis_extendScalars_of_commRing hp ψ f
    (fun _ _ => 1) (fun n => (e n).symm.trans Equiv.ulift.symm)
  refine ⟨d, fun n => ?_⟩
  have hmap : ∀ (g : G) (x : τ.Cover),
      PathTransport.Cover.base (g • x) = PathTransport.Cover.base x := fun g _ => hp.map_smul g
  -- the classes of the lifted simplices
  let c : ∀ n (s : T.Simplex n), (Topology.RelCWComplex.equivariantCellularComplex ℤ
      (Set.univ : Set X) G hmap).X n := fun n s =>
    Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G hmap n (ballLift (L n s))
  have hdc : ∀ n (s : T.Simplex n), d n (e n s) = ExtendScalars.mk ψ (c n s) := by
    intro n s
    rw [hd]
    have h1 : ((e n).symm.trans Equiv.ulift.symm) (e n s) = ULift.up s := by
      simp
    rw [h1, one_smul]
    rfl
  have hpair : ∀ {m : ℕ} (q : T.Simplex (m + 1)),
      {(q.vertex 0 : Fin T.numVertices), q.vertex 1} ∈ T.complex.faces := fun q =>
    T.pair_mem_faces q.2.1 (Simplex.vertex_mem q 0) (Simplex.vertex_mem q 1)
  -- the differential of the class of a lifted simplex
  have hCd : ∀ (q : T.Simplex (n + 1)),
      ((Topology.RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G
          hmap).d (n + 1) n).hom (c (n + 1) q) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (if i = 0 then MonoidAlgebra.of ℤ G (τ.toFun (T.edgePath (hpair q))) • c n (q.face 0)
            else c n (q.face i)) := by
    intro q
    have key := T.cellularChainComplex_d_cellClass_ballLift
      (PathTransport.Cover.base : τ.Cover → X) q (L (n + 1) q) (hL1 (n + 1) q)
    -- the differential of the equivariant complex is the cellular differential
    have key' : (Topology.RelCWComplex.cellularDifferential ℤ
          (PathTransport.Cover.base : τ.Cover → X) (Set.univ : Set X) n).hom
          (Topology.RelCWComplex.cellClass ℤ _ (Set.univ : Set X) (n + 1)
            (ballLift (L (n + 1) q))) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (Topology.RelCWComplex.cellClass ℤ _ (Set.univ : Set X) n
              (ballLift ((L (n + 1) q).comp (stdFace i))) :
            Topology.RelCWComplex.cellularChainGroup ℤ
              (PathTransport.Cover.base : τ.Cover → X) (Set.univ : Set X) n) :=
      (congrArg (fun φ => φ.hom (Topology.RelCWComplex.cellClass ℤ _ (Set.univ : Set X) (n + 1)
        (ballLift (L (n + 1) q)))) (Topology.RelCWComplex.cellularChainComplex_dB ℤ
        (PathTransport.Cover.base : τ.Cover → X) (Set.univ : Set X) n)).symm.trans key
    have h2 : ((Topology.RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G
          hmap).d (n + 1) n).hom (c (n + 1) q) =
        (Topology.RelCWComplex.deckRepresentation ℤ (Set.univ : Set X) G hmap
          n).asModuleEquiv.symm (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
            (Topology.RelCWComplex.cellClass ℤ _ (Set.univ : Set X) n
                (ballLift ((L (n + 1) q).comp (stdFace i))) :
              Topology.RelCWComplex.cellularChainGroup ℤ
                (PathTransport.Cover.base : τ.Cover → X) (Set.univ : Set X) n)) :=
      (Topology.RelCWComplex.equivariantCellularComplex_d_apply ℤ (Set.univ : Set X) G hmap
        n _).trans (congrArg (Topology.RelCWComplex.deckRepresentation ℤ (Set.univ : Set X) G hmap
          n).asModuleEquiv.symm key')
    refine (h2.trans (map_sum (Topology.RelCWComplex.deckRepresentation ℤ (Set.univ : Set X) G
      hmap n).asModuleEquiv.symm _ _)).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (map_zsmul (Topology.RelCWComplex.deckRepresentation ℤ (Set.univ : Set X) G
      hmap n).asModuleEquiv.symm _ _).trans ?_
    congr 1
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl]
      have hcomp : (L (n + 1) q).comp (stdFace 0) =
          (Topology.RelCWComplex.smulMap G (τ.toFun (T.edgePath (hpair q)))).comp
            (L n (q.face 0)) :=
        ContinuousMap.ext fun x => hL3 n q (hpair q) x
      rw [hcomp]
      exact (Topology.RelCWComplex.of_smul_equivariantCellClass ℤ (Set.univ : Set X) G hmap n _
        (ballLift (L n (q.face 0)))).symm
    · rw [if_neg hi]
      have hcomp : (L (n + 1) q).comp (stdFace i) = L n (q.face i) :=
        ContinuousMap.ext fun x => hL2 n q i hi x
      rw [hcomp]
      rfl
  -- the matrix of the differential, entry by entry
  ext i' j
  obtain ⟨q, rfl⟩ := (e (n + 1)).surjective j
  have hdmk : ((ExtendScalars.complex ψ (Topology.RelCWComplex.equivariantCellularComplex ℤ
      (Set.univ : Set X) G hmap)).d (n + 1) n).hom (ExtendScalars.mk ψ (c (n + 1) q)) =
      ExtendScalars.mk ψ (((Topology.RelCWComplex.equivariantCellularComplex ℤ
        (Set.univ : Set X) G hmap).d (n + 1) n).hom (c (n + 1) q)) :=
    ExtendScalars.map_mk ψ _ _
  -- the coefficients of the differential of a lifted simplex
  let a : Fin (n + 2) → Λ := fun i => ψ ((-1) ^ (i : ℕ) *
    MonoidAlgebra.of ℤ G (β (T.edgeLoop γ (q.vertex 0) ((q.face i).vertex 0))))
  have ha : ∀ (i : Fin (n + 2)) {M : Type} [AddCommGroup M] [Module Λ M] (y : M),
      a i • y = (-1 : ℤ) ^ (i : ℕ) •
        (ψ (MonoidAlgebra.of ℤ G (β (T.edgeLoop γ (q.vertex 0) ((q.face i).vertex 0)))) • y) := by
    intro i M _ _ y
    show ψ (_ * _) • y = _
    rw [map_mul, map_pow, map_neg, map_one, mul_smul, ← Int.cast_smul_eq_zsmul Λ, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
  have hterm : ∀ i : Fin (n + 2), ExtendScalars.mk ψ ((-1 : ℤ) ^ (i : ℕ) •
      (if i = 0 then MonoidAlgebra.of ℤ G (τ.toFun (T.edgePath (hpair q))) • c n (q.face 0)
        else c n (q.face i))) = a i • d n (e n (q.face i)) := by
    intro i
    rw [hdc]
    refine Eq.trans ?_ (ha i _).symm
    rw [map_zsmul]
    congr 1
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl, ExtendScalars.mk_smul]
      have hv : (q.face 0).vertex 0 = q.vertex 1 := by
        rw [Simplex.face_vertex]
        rfl
      have hg : τ.toFun (T.edgePath (hpair q)) =
          β (T.edgeLoop γ (q.vertex 0) ((q.face 0).vertex 0)) := by
        rw [hv, T.edgeLoop_of_mem γ (hpair q), Path.Homotopic.Quotient.trans_assoc]
        rfl
      rw [hg]
    · rw [if_neg hi]
      have hv : (q.face i).vertex 0 = q.vertex 0 := by
        rw [Simplex.face_vertex, Fin.succAbove_ne_zero_zero hi]
      rw [hv, T.edgeLoop_self, map_one, map_one, map_one, one_smul]
  have hcol : ((ExtendScalars.complex ψ (Topology.RelCWComplex.equivariantCellularComplex ℤ
      (Set.univ : Set X) G hmap)).d (n + 1) n).hom (d (n + 1) (e (n + 1) q)) =
      ∑ i : Fin (n + 2), a i • d n (e n (q.face i)) := by
    rw [hdc, hdmk, hCd q, map_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hentry : Torsion.basisMatrix _ d n i' (e (n + 1) q) =
      (d n).repr (∑ i : Fin (n + 2), a i • d n (e n (q.face i))) i' := by
    rw [← hcol]
    exact LinearMap.toMatrix_apply _ _ _ _ _
  rw [hentry, map_sum, Finsupp.finsetSum_apply, Matrix.submatrix_apply, Matrix.map_apply,
    Equiv.symm_apply_apply, T.groupRingBoundary_apply β γ n, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, apply_ite ψ, map_zero ψ]
  by_cases h : q.face i = (e n).symm i'
  · rw [if_pos h, if_pos ((Equiv.eq_symm_apply _).1 h)]
  · rw [if_neg h, if_neg fun h' => h ((Equiv.eq_symm_apply _).2 h')]

end TriangulationB
