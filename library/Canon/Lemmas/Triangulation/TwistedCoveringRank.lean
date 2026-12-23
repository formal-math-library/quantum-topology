/-
The twisted boundary matrices of a triangulation, in any rank, from the boundary matrices over
the group ring of a covering.
-/
import Canon.Lemmas.Triangulation.TwistedCovering
import Canon.Lemmas.Algebra.ExtendScalars

/-!
# Twisted boundary matrices in any rank, from the group ring of a covering

Let `T` be a triangulation of a space `X` with base point `x₀`, and `β` a homomorphism from the
fundamental group onto a commutative group `G`.  The cellular chain complex `C_*(E)` of the
covering `E` with group `G` is a complex of free modules over the group ring `ℤ[G]`, with the
lifted simplices as bases.  A representation `ρ` of `G` of rank `k` over a field `F` extends
to a ring homomorphism from `ℤ[G]` to the `k × k` matrices over `F`, and the twisted boundary
matrix of `ρ ∘ β` is obtained from the matrix over `ℤ[G]` of the differential of `C_*(E)` by
replacing every entry by its image, a block of size `k × k`.

* `ExtendScalars.idEquiv`: extension of scalars along the identity gives the module back.
* `TriangulationB.twistedBoundary_comp_apply`: the blocks of the twisted boundary matrix of
  `ρ ∘ β` are the images of the entries of the boundary matrix over `ℤ[G]`.
* `TriangulationB.exists_covering_lift_basis_basisMatrix_eq`: the matrices
  `TriangulationB.groupRingBoundary T β γ n` are the matrices of the differentials of `C_*(E)`
  in the bases of lifted simplices.
* `TriangulationB.exists_covering_lift_twistedBoundary_eq_lift_basisMatrix`: the two together.
-/

open AlgebraicTopology

namespace ExtendScalars

variable (S : Type*) [Ring S] (M : Type*) [AddCommGroup M] [Module S M]

/-- Extension of scalars along the identity of a ring gives the module back: the isomorphism
`S ⊗_S M ≅ M` with `1 ⊗ m ↦ m`. -/
noncomputable def idEquiv : ExtendScalars (RingHom.id S) M ≃ₗ[S] M :=
  LinearEquiv.ofLinearMap
    (lift (RingHom.id S) (AddMonoidHom.id M) fun _ _ => rfl)
    { toFun := mk (RingHom.id S)
      map_add' := (mk (RingHom.id S)).map_add
      map_smul' := fun s m => mk_smul (RingHom.id S) s m }
    (LinearMap.ext fun m => lift_mk (RingHom.id S) (AddMonoidHom.id M) (fun _ _ => rfl) m)
    (hom_ext (RingHom.id S) fun m =>
      congrArg (mk (RingHom.id S)) (lift_mk (RingHom.id S) (AddMonoidHom.id M) (fun _ _ => rfl) m))

@[simp] theorem idEquiv_mk (m : M) : idEquiv S M (mk (RingHom.id S) m) = m :=
  lift_mk (RingHom.id S) (AddMonoidHom.id M) (fun _ _ => rfl) m

variable {S M}

/-- The isomorphism `S ⊗_S M ≅ M` is natural in `M`. -/
theorem idEquiv_map {M' : Type*} [AddCommGroup M'] [Module S M'] (f : M →ₗ[S] M')
    (y : ExtendScalars (RingHom.id S) M) :
    idEquiv S M' (map (RingHom.id S) f y) = f (idEquiv S M y) := by
  have h : (idEquiv S M').toLinearMap.comp (map (RingHom.id S) f) =
      f.comp (idEquiv S M).toLinearMap :=
    hom_ext (RingHom.id S) fun m => by simp
  exact congrArg (fun g => g y) h

end ExtendScalars

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
  {G : Type} [CommGroup G]

/-- **Twisted boundary matrices in any rank.**  For a homomorphism `β` from the fundamental
group to a commutative group `G` and a representation `ρ` of `G` of rank `k` over a field `F`,
the block of the twisted boundary matrix of `ρ ∘ β` at the simplices `a` and `b` is the image
of the entry at `a` and `b` of the boundary matrix over the group ring `ℤ[G]` under the ring
homomorphism from `ℤ[G]` to the `k × k` matrices that extends `ρ`. -/
theorem twistedBoundary_comp_apply {F : Type*} [Field F] {k : ℕ}
    (β : FundamentalGroup X x₀ →* G) (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin k) F) (n : ℕ) (a : T.Simplex n)
    (b : T.Simplex (n + 1)) (i j : Fin k) :
    T.twistedBoundary (ρ.comp β) γ n (a, i) (b, j) =
      MonoidAlgebra.lift ℤ (Matrix (Fin k) (Fin k) F) G
        ((Units.coeHom (Matrix (Fin k) (Fin k) F)).comp ρ) (T.groupRingBoundary β γ n a b) i j := by
  change (∑ w ∈ b.1, if b.1.erase w = a.1 then
      (-1 : F) ^ (b.1.filter (· < w)).card *
        (ρ (β (T.edgeLoop γ (b.vertex 0) (a.vertex 0))) : Matrix (Fin k) (Fin k) F) i j
      else 0) =
    MonoidAlgebra.lift ℤ (Matrix (Fin k) (Fin k) F) G
      ((Units.coeHom (Matrix (Fin k) (Fin k) F)).comp ρ)
      (∑ w ∈ b.1, if b.1.erase w = a.1 then
        (-1) ^ (b.1.filter (· < w)).card *
          MonoidAlgebra.of ℤ G (β (T.edgeLoop γ (b.vertex 0) (a.vertex 0)))
        else 0) i j
  have hz : ∀ (R : Type _) [Ring R] (c : ℕ), (-1 : R) ^ c = (((-1 : ℤ) ^ c : ℤ) : R) :=
    fun R _ c => by push_cast; rfl
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [map_mul, map_pow, map_neg, map_one, MonoidAlgebra.lift_of, hz F,
      hz (Matrix (Fin k) (Fin k) F), ← zsmul_eq_mul, ← zsmul_eq_mul, Matrix.smul_apply]
    rfl
  · rw [map_zero, Matrix.zero_apply]

/-- **The boundary matrices over the group ring of a covering, in the bases of lifted
simplices.**  Let `β` be a homomorphism from the fundamental group of a triangulated space `X`
onto a commutative group `G`.  There are a regular covering `p : E → X` with group `G` and path
connected total space, a point `e₀` of `E` over the base point such that the lift from `e₀` of
every loop `ℓ` ends at `β ℓ • e₀`, and a lift `L n s` to `E` of every simplex `s`, such that
the classes `[L n s]` of the lifted simplices form bases of the cellular chain complex
`C_*(E)` of modules over `ℤ[G]`, in which the matrices of the differentials are the matrices
`TriangulationB.groupRingBoundary T β γ n`. -/
theorem exists_covering_lift_basis_basisMatrix_eq [T2Space X] (β : FundamentalGroup X x₀ →* G)
    (hβ : Function.Surjective β) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    letI := T.cwComplex
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀})
      (L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), E)),
      (∀ ℓ : FundamentalGroup X x₀,
        hp.fundamentalGroupToMulOpposite e₀ ℓ = MulOpposite.op (β ℓ)) ∧
      (∀ n (s : T.Simplex n) (x : stdSimplex ℝ (Fin (n + 1))), p (L n s x) = s.toSingular x) ∧
      haveI := hp.toContinuousConstSMul
      ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n ≃ Fin (N n)),
        ∃ d : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G)
            ((Topology.CWComplex.coveringCellularChainComplex hp).X n),
          (∀ n (s : T.Simplex n), d n (e n s) =
            Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
              (fun g _ => hp.map_smul g) n (ballLift (L n s))) ∧
          ∀ n, Torsion.basisMatrix _ d n =
            (T.groupRingBoundary β γ n).submatrix (e n).symm (e (n + 1)).symm := by
  let _ := T.cwComplex
  obtain ⟨E, tE, aE, pcE, p, hp, e₀, L, he₀, hL, hbasis⟩ :=
    T.exists_covering_lift_basisMatrix_eq β hβ γ
  refine ⟨E, tE, aE, pcE, p, hp, e₀, L, he₀, hL, ?_⟩
  intro N e
  have _ := hp.toContinuousConstSMul
  obtain ⟨d', hd1, hd2⟩ := hbasis (RingHom.id (MonoidAlgebra ℤ G)) e
  -- the bases of the complex itself
  let C := Topology.RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G
    fun g _ => hp.map_smul g
  let ε : ∀ n, ExtendScalars (RingHom.id (MonoidAlgebra ℤ G)) (C.X n) ≃ₗ[MonoidAlgebra ℤ G] C.X n :=
    fun n => ExtendScalars.idEquiv (MonoidAlgebra ℤ G) (C.X n)
  let d : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G) (C.X n) := fun n => (d' n).map (ε n)
  refine ⟨d, fun n s => ?_, fun n => ?_⟩
  · change ε n (d' n (e n s)) = _
    rw [hd1]
    exact ExtendScalars.idEquiv_mk _ _ _
  · have h2 := hd2 n
    rw [show ((T.groupRingBoundary β γ n).map (RingHom.id (MonoidAlgebra ℤ G))) =
      T.groupRingBoundary β γ n from Matrix.map_id _] at h2
    rw [← h2]
    refine Matrix.ext fun i j => ?_
    refine (LinearMap.toMatrix_apply (d (n + 1)) (d n) (C.d (n + 1) n).hom i j).trans
      (Eq.trans ?_ (LinearMap.toMatrix_apply (d' (n + 1)) (d' n)
        (ExtendScalars.map (RingHom.id (MonoidAlgebra ℤ G)) (C.d (n + 1) n).hom) i j).symm)
    have key : ∀ y, (ε n).symm ((C.d (n + 1) n).hom (ε (n + 1) y)) =
        ExtendScalars.map (RingHom.id (MonoidAlgebra ℤ G)) (C.d (n + 1) n).hom y := fun y =>
      (LinearEquiv.symm_apply_eq _).2 (ExtendScalars.idEquiv_map (C.d (n + 1) n).hom y).symm
    exact congrArg (fun x => (d' n).repr x i) (key (d' (n + 1) j))

/-- **Twisted boundary matrices in any rank are the images of the boundary matrices over the
group ring of a covering.**  Let `β` be a homomorphism from the fundamental group of a
triangulated space `X` onto a commutative group `G`.  There are a regular covering
`p : E → X` with group `G` and path connected total space, a point `e₀` of `E` over the base
point such that the lift from `e₀` of every loop `ℓ` ends at `β ℓ • e₀`, and a lift `L n s` to
`E` of every simplex `s`, such that the classes `[L n s]` form bases of the cellular chain
complex `C_*(E)` of modules over `ℤ[G]`, and for every representation `ρ` of `G` of rank `k`
over a field `F` the block at the simplices `a` and `b` of the twisted boundary matrix of
`ρ ∘ β` is the image, under the ring homomorphism from `ℤ[G]` to the `k × k` matrices that
extends `ρ`, of the entry at `a` and `b` of the matrix of the differential of `C_*(E)` in
these bases. -/
theorem exists_covering_lift_twistedBoundary_eq_lift_basisMatrix [T2Space X]
    (β : FundamentalGroup X x₀ →* G) (hβ : Function.Surjective β)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    letI := T.cwComplex
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀})
      (L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), E)),
      (∀ ℓ : FundamentalGroup X x₀,
        hp.fundamentalGroupToMulOpposite e₀ ℓ = MulOpposite.op (β ℓ)) ∧
      (∀ n (s : T.Simplex n) (x : stdSimplex ℝ (Fin (n + 1))), p (L n s x) = s.toSingular x) ∧
      haveI := hp.toContinuousConstSMul
      ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n ≃ Fin (N n)),
        ∃ d : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G)
            ((Topology.CWComplex.coveringCellularChainComplex hp).X n),
          (∀ n (s : T.Simplex n), d n (e n s) =
            Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
              (fun g _ => hp.map_smul g) n (ballLift (L n s))) ∧
          ∀ {F : Type} [Field F] {k : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin k) F) (n : ℕ)
            (a : T.Simplex n) (b : T.Simplex (n + 1)) (i j : Fin k),
            T.twistedBoundary (ρ.comp β) γ n (a, i) (b, j) =
              MonoidAlgebra.lift ℤ (Matrix (Fin k) (Fin k) F) G
                ((Units.coeHom (Matrix (Fin k) (Fin k) F)).comp ρ)
                (Torsion.basisMatrix _ d n (e n a) (e (n + 1) b)) i j := by
  let _ := T.cwComplex
  obtain ⟨E, tE, aE, pcE, p, hp, e₀, L, he₀, hL, hbasis⟩ :=
    T.exists_covering_lift_basis_basisMatrix_eq β hβ γ
  refine ⟨E, tE, aE, pcE, p, hp, e₀, L, he₀, hL, ?_⟩
  intro N e
  obtain ⟨d, hd1, hd2⟩ := hbasis e
  refine ⟨d, hd1, fun {F} _ {k} ρ n a b i j => ?_⟩
  rw [hd2 n, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact T.twistedBoundary_comp_apply β γ ρ n a b i j

end TriangulationB
