/-
Reidemeister torsions computed from triangulations and from CW structures.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.CWComplex.TorsionChoices
import Canon.Lemmas.CWComplex.TorsionQuotient
import Canon.Lemmas.Triangulation.TorsionMoves
import Canon.Lemmas.Triangulation.TwistedCovering

/-!
# Reidemeister torsions computed from triangulations and from CW structures

The library has two notions of Reidemeister torsion.  `TriangulationB.IsSimplicialTorsion`
computes it from a triangulation of the space and a representation of the fundamental group of
any rank, `Topology.CWComplex.IsReidemeisterTorsion` from a CW structure, a regular covering and a
ring homomorphism from its group ring to a field.  Both apply to a representation of rank one
that comes from a covering with a commutative group, and there they agree, for the CW structures
whose cells are the simplices of a triangulation.

## Main results

* `SharedLemmasB.TriangulationTorsion.exists_isTorsion_twistedTorsion`: the torsion of a
  triangulation is one of its CW structure.
* `SharedLemmasB.TriangulationTorsion.isSimplicialTorsion_iff_isReidemeisterTorsion`: the torsions
  computed from triangulations are the Reidemeister torsions of their CW structures.
-/

open Topology Topology.CWComplex

namespace SharedLemmasB.TriangulationTorsion

/-- Two based complexes of vector spaces whose differentials have the same matrices have the same
torsion. -/
theorem acyclicTorsion_eq_of_basisMatrix_eq {F : Type} [Field F]
    {C C' : ChainComplex (ModuleCat.{0} F) ℕ} {N : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (N i)) F (C.X i)) (c' : ∀ i, Module.Basis (Fin (N i)) F (C'.X i))
    (h : ∀ i, Torsion.basisMatrix C c i = Torsion.basisMatrix C' c' i) {m : ℕ}
    (hm : ∀ i, m < i → N i = 0) : Torsion.acyclicTorsion C c = Torsion.acyclicTorsion C' c' := by
  have hf : ∀ i x, (c' i).equivFun ((c i).equiv (c' i) (Equiv.refl _) x) = (c i).equivFun x := by
    intro i x
    ext j
    simp [Module.Basis.equiv]
  refine (Torsion.acyclicTorsion_eq_of_linearEquiv c (fun i => (c i).equiv (c' i) (Equiv.refl _))
    (fun i x => (c' i).equivFun.injective ?_) m hm).trans (congrArg _ (funext fun i =>
      ((c i).map_equiv (c' i) (Equiv.refl _)).trans (c' i).reindex_refl))
  rw [hf, ← Torsion.basisMatrix_mulVec_equivFun, ← Torsion.basisMatrix_mulVec_equivFun, hf, h]

variable {X : Type} [TopologicalSpace X] [T2Space X] {x₀ : X} {G : Type} [CommGroup G]
  {F : Type} [Field F] {E : Type} [TopologicalSpace E] [MulAction G E] [PathConnectedSpace E]
  {p : E → X} {hp : IsQuotientCoveringMap p G} {e₀ : p ⁻¹' {x₀}} {ψ : MonoidAlgebra ℤ G →+* F}
  {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F}

/-- The torsion computed from a triangulation is the torsion of a fundamental family of cells of
the covering, for the CW structure whose cells are the simplices. -/
theorem exists_isTorsion_twistedTorsion
    (hρ : ∀ ℓ, (ρ ℓ : Matrix (Fin 1) (Fin 1) F) 0 0 =
      ψ (MonoidAlgebra.of ℤ G (hp.fundamentalGroupToMulOpposite e₀ ℓ).unop))
    (T : TriangulationB X) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin 1 ≃ Fin (N n)) :
    letI := T.cwComplex
    ∃ f : FundamentalFamily p, f.IsTorsion hp ψ (fun _ _ => 1)
      (fun n => (e n).symm.trans ((Equiv.prodUnique _ _).trans Equiv.ulift.symm))
      (T.twistedTorsion ρ γ e) := by
  let _ := T.cwComplex
  have := T.finite_cwComplex
  have := Topology.CWComplex.locallyPathConnectedSpace X
  have : PathConnectedSpace X := hp.surjective.pathConnectedSpace hp.continuous
  obtain ⟨E', _, _, _, p', hp', e₀', L, he, hL, hd⟩ :=
    T.exists_covering_lift_basisMatrix_eq_twistedBoundary
      ((MulOpposite.opMulEquiv (M := G)).symm.toMonoidHom.comp
        (hp.fundamentalGroupToMulOpposite e₀))
      ((MulOpposite.opMulEquiv (M := G)).symm.surjective.comp
        (hp.fundamentalGroupToMulOpposite_surjective e₀)) γ ψ ρ hρ
  obtain ⟨d, hd1, hd2⟩ := hd e
  obtain ⟨φ, hφ, hφp, hφG, -⟩ := IsQuotientCoveringMap.exists_equivariant_map hp' hp e₀' e₀
    (MonoidHom.ext he)
  let f' : FundamentalFamily p' := FundamentalFamily.mk hp'.isCoveringMap
    (fun n i => TriangulationB.ballLift (L n i.down))
    (fun n i v => (hL n i.down _).trans (i.down.cellFun_coe v).symm)
  let f : FundamentalFamily p := FundamentalFamily.mk hp.isCoveringMap
    (fun n i => (⟨φ, hφ⟩ : C(E', E)).comp (f'.lift n i))
    (fun n i v => (hφp _).trans (f'.apply_lift n i v))
  refine ⟨f, (FundamentalFamily.isTorsion_iff_of_equivariant (hp := hp') (hp' := hp)
    (MonoidHom.id G) ψ ⟨φ, hφ⟩ hφp hφG (f := f') (fun _ _ _ => rfl) _ _ T.numVertices
    (T.eq_zero_of_numVertices_lt e) _).1 ?_⟩
  have hψ : ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ (MonoidHom.id G)) = ψ := by
    ext <;> simp
  rw [hψ]
  refine ⟨d, fun n j => ?_, ?_⟩
  · obtain ⟨⟨s, i⟩, rfl⟩ := (e n).surjective j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine (hd1 n s).trans (congrArg (ExtendScalars.mk ψ) ?_)
    simp [f']
    rfl
  · refine acyclicTorsion_eq_of_basisMatrix_eq _ d (fun n => ?_) (T.eq_zero_of_numVertices_lt e)
    refine Eq.trans (Matrix.ext fun i j => (LinearMap.toMatrix_apply _ _ _ _ _).trans ?_)
      (hd2 n).symm
    have hM := T.twistedBoundary_mul_twistedBoundary ρ γ
    refine (Torsion.matrixBasis_repr _ hM e n _ i).trans ?_
    rw [show T.twistedBasis ρ γ e (n + 1) j = _ from Torsion.matrixBasis_apply _ hM e (n + 1) j]
    refine (congrFun (Torsion.matrixComplex_d_apply _ hM n _) _).trans ?_
    rw [Matrix.mulVec_single_one]
    rfl

/-- **The torsions computed from triangulations are Reidemeister torsions of CW structures.**  Let
`p : E → X` be a path connected regular covering with commutative group `G`, `ψ` a ring
homomorphism from `ℤ[G]` to a field, and `ρ` the representation of rank one of the fundamental
group in which a loop acts as the image under `ψ` of its covering transformation.  The torsions
of `ρ` computed from triangulations are the Reidemeister torsions with respect to `ψ` of the CW
structures whose cells are the simplices of a triangulation. -/
theorem isSimplicialTorsion_iff_isReidemeisterTorsion
    (hρ : ∀ ℓ, (ρ ℓ : Matrix (Fin 1) (Fin 1) F) 0 0 =
      ψ (MonoidAlgebra.of ℤ G (hp.fundamentalGroupToMulOpposite e₀ ℓ).unop)) {τ : F} :
    TriangulationB.IsSimplicialTorsion x₀ ρ τ ↔ ∃ T : TriangulationB X,
      letI := T.cwComplex
      haveI := T.finite_cwComplex
      IsReidemeisterTorsion hp ψ τ := by
  constructor
  · rintro ⟨T, γ, N, e, rfl⟩
    obtain ⟨f, hf⟩ := exists_isTorsion_twistedTorsion hρ T γ e
    exact ⟨T, f, _, _, _, hf⟩
  · rintro ⟨T, f, o, k, ord, c, hc, rfl⟩
    let _ := T.cwComplex
    have : PathConnectedSpace X := hp.surjective.pathConnectedSpace hp.continuous
    have := hp.toContinuousConstSMul
    let γ : ∀ x, Path.Homotopic.Quotient x₀ x := fun x => .mk (PathConnectedSpace.somePath x₀ x)
    let e : ∀ n, T.Simplex n × Fin 1 ≃ Fin (k n) := fun n =>
      (Equiv.prodUnique _ _).trans (Equiv.ulift.symm.trans (ord n).symm)
    obtain ⟨f', c', hc', h⟩ := exists_isTorsion_twistedTorsion hρ T γ e
    obtain ⟨ε, g, hg⟩ : ∃ (ε : ℤˣ) (g : G), Torsion.acyclicTorsion _ c =
        ((ε : ℤ) : F) * ψ (MonoidAlgebra.of ℤ G g) * Torsion.acyclicTorsion _ c' :=
      RelCWComplex.exists_acyclicTorsion_extendScalars_eq_mul hp ψ f' f (fun _ _ => 1) o ord ord
        c' c hc' hc T.numVertices (T.eq_zero_of_numVertices_lt e)
    obtain ⟨ℓ, hℓ⟩ := hp.fundamentalGroupToMulOpposite_surjective e₀ (MulOpposite.op g)
    have : Nonempty X := ⟨x₀⟩
    have h1 := TriangulationB.IsSimplicialTorsion.det_mul ⟨T, γ, k, e, h⟩ ℓ
    rw [Matrix.det_fin_one, hρ, hℓ, MulOpposite.unop_op] at h1
    rw [hg]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using h1
    · simpa using h1.neg

end SharedLemmasB.TriangulationTorsion
