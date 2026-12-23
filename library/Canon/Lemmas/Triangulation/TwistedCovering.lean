/-
The twisted boundary matrices of a triangulation, for a representation of rank one, are the
matrices of the differentials of the cellular chain complex of a covering in the bases of lifted
simplices.
-/
import Canon.Lemmas.Triangulation.TwistedCellular

/-!
# Twisted boundary matrices and the cellular chains of a covering

Let `T` be a triangulation of a space `X` with base point `x₀`, `γ` a family of classes of paths
from `x₀` to the points of `X`, and `β` a homomorphism from the fundamental group onto a
commutative group `G`.  Let `ψ : ℤ[G] → F` be a ring homomorphism to a field and `ρ` the
representation of rank one with `ρ g = ψ (β g)`.

* `TriangulationB.twistedBoundary_eq_map_groupRingBoundary`: the twisted boundary matrices of
  `ρ` are the images under `ψ` of the boundary matrices over the group ring `ℤ[G]`.
* `TriangulationB.exists_covering_lift_basisMatrix_eq`: there are a connected regular covering
  `p : E → X` with group `G`, in which the lift of a loop `ℓ` from a point `e₀` over `x₀` ends
  at `β ℓ • e₀`, and lifts `L n s` of the simplices to `E` such that, for every ring
  homomorphism `ψ` from `ℤ[G]` to a commutative ring `Λ`, the vectors `1 ⊗ [L n s]` form bases
  of the complex `Λ ⊗_ψ C_*(E)` in which the matrices of the differentials are the images under
  `ψ` of the boundary matrices over `ℤ[G]`.
* `TriangulationB.exists_covering_lift_basisMatrix_eq_twistedBoundary`: so the twisted boundary
  matrices of `ρ` are the matrices of the differentials of `F ⊗_ψ C_*(E)` in the bases
  `1 ⊗ [L n s]` of lifted simplices.
-/

open AlgebraicTopology

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
  {G : Type} [CommGroup G]

/-- **Twisted boundary matrices in rank one.**  For a homomorphism `β` from the fundamental
group to a commutative group `G`, a ring homomorphism `ψ` from the group ring `ℤ[G]` to a field
and the representation `ρ` of rank one with `ρ g = ψ (β g)`, the twisted boundary matrix of `ρ`
is the image under `ψ` of the boundary matrix over the group ring, the index `Fin 1` of the
coefficients being dropped. -/
theorem twistedBoundary_eq_map_groupRingBoundary {F : Type*} [Field F]
    (β : FundamentalGroup X x₀ →* G) (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    (ψ : MonoidAlgebra ℤ G →+* F)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) F) 0 0 = ψ (MonoidAlgebra.of ℤ G (β g))) (n : ℕ) :
    T.twistedBoundary ρ γ n = ((T.groupRingBoundary β γ n).map ψ).submatrix
      (Equiv.prodUnique (T.Simplex n) (Fin 1)) (Equiv.prodUnique (T.Simplex (n + 1)) (Fin 1)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change (∑ w ∈ b.1, if b.1.erase w = a.1 then
      (-1 : F) ^ (b.1.filter (· < w)).card *
        (ρ (T.edgeLoop γ (b.vertex 0) (a.vertex 0)) : Matrix (Fin 1) (Fin 1) F) 0 0
      else 0) =
    ψ (∑ w ∈ b.1, if b.1.erase w = a.1 then
      (-1) ^ (b.1.filter (· < w)).card *
        MonoidAlgebra.of ℤ G (β (T.edgeLoop γ (b.vertex 0) (a.vertex 0)))
      else 0)
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [map_mul, map_pow, map_neg, map_one, hρ]
  · rw [map_zero]

/-- **The cellular chains of an abelian covering in the bases of lifted simplices, with the
lifts.**  Let `β` be a homomorphism from the fundamental group of a triangulated space `X` onto
a commutative group `G`.  There are a regular covering `p : E → X` with group `G` and path
connected total space, a point `e₀` of `E` over the base point, and a lift `L n s` to `E` of
every simplex `s` of the triangulation, such that:

* the covering belongs to `β`: the lift of a loop `ℓ` that starts at `e₀` ends at `β ℓ • e₀`
  (in Mathlib's terms, `hp.fundamentalGroupToMulOpposite e₀ ℓ` is `β ℓ`);
* for every ring homomorphism `ψ` from `ℤ[G]` to a commutative ring `Λ` and every order `e` of
  the simplices, the vectors `1 ⊗ [L n s]`, the classes of the lifted simplices, form bases of
  the modules of the complex `Λ ⊗_ψ C_*(E)`, in which the matrices of the differentials are the
  images under `ψ` of the matrices `TriangulationB.groupRingBoundary T β γ n`.

This is `TriangulationB.exists_basis_basisMatrix_eq` together with the description of the
covering and of the bases. -/
theorem exists_covering_lift_basisMatrix_eq [T2Space X] (β : FundamentalGroup X x₀ →* G)
    (hβ : Function.Surjective β) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    letI := T.cwComplex
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀})
      (L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), E)),
      (∀ ℓ : FundamentalGroup X x₀,
        hp.fundamentalGroupToMulOpposite e₀ ℓ = MulOpposite.op (β ℓ)) ∧
      (∀ n (s : T.Simplex n) (x : stdSimplex ℝ (Fin (n + 1))), p (L n s x) = s.toSingular x) ∧
      haveI := hp.toContinuousConstSMul
      ∀ {Λ : Type} [CommRing Λ] (ψ : MonoidAlgebra ℤ G →+* Λ) {N : ℕ → ℕ}
        (e : ∀ n, T.Simplex n ≃ Fin (N n)),
        ∃ d : ∀ n, Module.Basis (Fin (N n)) Λ ((ExtendScalars.complex ψ
            (Topology.RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G
              fun g _ => hp.map_smul g)).X n),
          (∀ n (s : T.Simplex n), d n (e n s) = ExtendScalars.mk ψ
            (Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
              (fun g _ => hp.map_smul g) n (ballLift (L n s)))) ∧
          ∀ n, Torsion.basisMatrix _ d n =
            ((T.groupRingBoundary β γ n).map ψ).submatrix (e n).symm (e (n + 1)).symm := by
  classical
  let _ := T.cwComplex
  let τ : PathTransport X G := PathTransport.ofPathClasses β γ
  have hp : IsQuotientCoveringMap (PathTransport.Cover.base : τ.Cover → X) G :=
    T.isQuotientCoveringMap_cover_base τ
  obtain ⟨L, hL1, hL2, hL3⟩ := T.exists_simplexLift τ
  refine ⟨τ.Cover, inferInstance, inferInstance,
    PathTransport.Cover.pathConnectedSpace_ofPathClasses β hβ γ, PathTransport.Cover.base, hp,
    ⟨⟨x₀, 1⟩, rfl⟩, L, fun ℓ => ?_, hL1, ?_⟩
  · -- the lift of a loop from the point `(x₀, 1)` ends at `(x₀, β ℓ)`
    have := T.finite_cwComplex
    have := Topology.CWComplex.locallyPathConnectedSpace X
    obtain ⟨δ, rfl⟩ : ∃ δ : Path x₀ x₀,
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = ℓ :=
      Path.Homotopic.Quotient.mk_surjective ℓ
    rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
    have hm := PathTransport.Cover.monodromy_mk (τ := τ)
      Topology.CWComplex.semilocallySimplyConnected δ ⟨⟨x₀, 1⟩, rfl⟩
    refine Eq.trans ?_ hm.symm
    have hval : τ.toFun δ = β (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) := by
      have h' : ∀ a b : Path.Homotopic.Quotient x₀ x₀, FundamentalGroup.fromPath (a.trans b) =
          FundamentalGroup.fromPath b * FundamentalGroup.fromPath a := fun _ _ => rfl
      have hs : FundamentalGroup.fromPath (γ x₀).symm = (FundamentalGroup.fromPath (γ x₀))⁻¹ :=
        rfl
      change β (FundamentalGroup.fromPath
        ((γ x₀).trans ((Path.Homotopic.Quotient.mk δ).trans (γ x₀).symm))) = _
      rw [h', h', hs, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
    ext
    · rfl
    · change β (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) * 1 = 1 * τ.toFun δ
      rw [hval, mul_one, one_mul]
  intro Λ _ ψ N e
  -- the fundamental family of the lifted simplices
  let f : Topology.CWComplex.FundamentalFamily (PathTransport.Cover.base : τ.Cover → X) :=
    Topology.CWComplex.FundamentalFamily.mk hp.isCoveringMap (fun n i => ballLift (L n i.down))
      (fun n i v => (hL1 n i.down _).trans (i.down.cellFun_coe v).symm)
  obtain ⟨d, hd⟩ := Topology.RelCWComplex.exists_basis_extendScalars_of_commRing hp ψ f
    (fun _ _ => 1) (fun n => (e n).symm.trans Equiv.ulift.symm)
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
  refine ⟨d, hdc, fun n => ?_⟩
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

/-- **The twisted boundary matrices are the matrices of the cellular chains of a covering.**
Let `β` be a homomorphism from the fundamental group of a triangulated space `X` onto a
commutative group `G`, `ψ` a ring homomorphism from `ℤ[G]` to a field `F`, and `ρ` the
representation of rank one with `ρ g = ψ (β g)`.  There are a regular covering `p : E → X` with
group `G` and path connected total space, a point `e₀` of `E` over the base point such that
the lift from `e₀` of every loop `ℓ` ends at `β ℓ • e₀`, and a lift `L n s` to `E` of every
simplex `s`, such that the vectors `1 ⊗ [L n s]` form bases of the complex `F ⊗_ψ C_*(E)`, the
cellular chain complex of `E` over `ℤ[G]` with scalars extended along `ψ`, and in these bases
the matrices of the differentials are the twisted boundary matrices
`TriangulationB.twistedBoundary T ρ γ n`. -/
theorem exists_covering_lift_basisMatrix_eq_twistedBoundary [T2Space X] {F : Type} [Field F]
    (β : FundamentalGroup X x₀ →* G) (hβ : Function.Surjective β)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (ψ : MonoidAlgebra ℤ G →+* F)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) F) 0 0 = ψ (MonoidAlgebra.of ℤ G (β g))) :
    letI := T.cwComplex
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀})
      (L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), E)),
      (∀ ℓ : FundamentalGroup X x₀,
        hp.fundamentalGroupToMulOpposite e₀ ℓ = MulOpposite.op (β ℓ)) ∧
      (∀ n (s : T.Simplex n) (x : stdSimplex ℝ (Fin (n + 1))), p (L n s x) = s.toSingular x) ∧
      haveI := hp.toContinuousConstSMul
      ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n × Fin 1 ≃ Fin (N n)),
        ∃ d : ∀ n, Module.Basis (Fin (N n)) F ((ExtendScalars.complex ψ
            (Topology.CWComplex.coveringCellularChainComplex hp)).X n),
          (∀ n (s : T.Simplex n), d n (e n (s, 0)) = ExtendScalars.mk ψ
            (Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
              (fun g _ => hp.map_smul g) n (ballLift (L n s)))) ∧
          ∀ n, Torsion.basisMatrix _ d n =
            (T.twistedBoundary ρ γ n).submatrix (e n).symm (e (n + 1)).symm := by
  let _ := T.cwComplex
  obtain ⟨E, tE, aE, pcE, p, hp, e₀, L, he₀, hL, hbasis⟩ :=
    T.exists_covering_lift_basisMatrix_eq β hβ γ
  refine ⟨E, tE, aE, pcE, p, hp, e₀, L, he₀, hL, ?_⟩
  intro N e
  obtain ⟨d, hd1, hd2⟩ := hbasis ψ
    (fun n => (Equiv.prodUnique (T.Simplex n) (Fin 1)).symm.trans (e n))
  refine ⟨d, fun n s => hd1 n s, fun n => ?_⟩
  rw [hd2 n, T.twistedBoundary_eq_map_groupRingBoundary β γ ψ ρ hρ n]
  rfl

end TriangulationB
