/-
The torsion of a triangulated space with coefficients in a representation of rank one is the
torsion of the cellular chain complex of a covering in the bases of lifted simplices.
-/
import Canon.Triangulation.Torsion
import Canon.Lemmas.Triangulation.TwistedCovering
import Canon.Lemmas.Torsion.MatrixComplex
import Canon.Lemmas.Torsion.TwoTerm
import Canon.AlgebraicTopology.ReidemeisterTorsion

/-!
# Twisted torsion and the cellular chains of a covering

Let `T` be a triangulation of a space `X` with base point `x₀`, `γ` lifts of its simplices, `β`
a homomorphism from the fundamental group onto a commutative group `G`, `ψ : ℤ[G] → F` a ring
homomorphism to a field and `ρ` the representation of rank one with `ρ g = ψ (β g)`.

* `TriangulationB.exists_covering_lift_acyclicTorsion_eq_twistedTorsion`: there are a connected
  regular covering `p : E → X` with group `G` and lifts `L n s` of the simplices to `E` such
  that the complex `F ⊗_ψ C_*(E)`, with the bases `1 ⊗ [L n s]`, is acyclic exactly when the
  twisted chain complex `TriangulationB.twistedChainComplex T ρ γ` is, and has the torsion
  `TriangulationB.twistedTorsion T ρ γ e`.
* `TriangulationB.exists_covering_isReidemeisterTorsion_twistedTorsion`: so the torsions computed
  from the triangulation are Reidemeister torsions of the CW complex `X` with respect to `ψ`, in
  the sense of `Topology.CWComplex.IsReidemeisterTorsion`.
-/

open AlgebraicTopology

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
  {G : Type} [CommGroup G]

/-- **The twisted torsion is the torsion of the cellular chains of a covering.**  Let `β` be a
homomorphism from the fundamental group of a triangulated space `X` onto a commutative group
`G`, `ψ` a ring homomorphism from `ℤ[G]` to a field `F`, and `ρ` the representation of rank one
with `ρ g = ψ (β g)`.  There are a regular covering `p : E → X` with group `G` and path
connected total space, a point `e₀` of `E` over the base point such that the lift from `e₀` of
every loop `ℓ` ends at `β ℓ • e₀`, and a lift `L n s` to `E` of every simplex `s`, such that for
every order `e` of the simplices the vectors `1 ⊗ [L n s]` form bases `d` of the complex
`F ⊗_ψ C_*(E)`; this complex is acyclic exactly when the twisted chain complex of `ρ` is, and
its torsion in the bases `d` is `TriangulationB.twistedTorsion T ρ γ e`. -/
theorem exists_covering_lift_acyclicTorsion_eq_twistedTorsion [T2Space X] {F : Type} [Field F]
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
          ((ExtendScalars.complex ψ
              (Topology.CWComplex.coveringCellularChainComplex hp)).Acyclic ↔
            (T.twistedChainComplex ρ γ).Acyclic) ∧
          Torsion.acyclicTorsion (ExtendScalars.complex ψ
              (Topology.CWComplex.coveringCellularChainComplex hp)) d =
            T.twistedTorsion ρ γ e := by
  let _ := T.cwComplex
  obtain ⟨E, tE, aE, pcE, p, hp, e₀, L, he₀, hL, hbasis⟩ :=
    T.exists_covering_lift_basisMatrix_eq_twistedBoundary β hβ γ ψ ρ hρ
  refine ⟨E, tE, aE, pcE, p, hp, e₀, L, he₀, hL, ?_⟩
  intro N e
  have _ := hp.toContinuousConstSMul
  obtain ⟨d, hd1, hd2⟩ := hbasis e
  have hm := T.eq_zero_of_numVertices_lt e
  -- the isomorphism with the twisted chain complex given by the coordinates in the bases `d`
  let D := ExtendScalars.complex ψ (Topology.CWComplex.coveringCellularChainComplex hp)
  let f : ∀ i, D.X i ≃ₗ[F] (T.twistedChainComplex ρ γ).X i := fun i =>
    (d i).equivFun.trans (LinearEquiv.funCongrLeft F F (e i))
  have hf : ∀ i (x : D.X (i + 1)), f i ((D.d (i + 1) i).hom x) =
      ((T.twistedChainComplex ρ γ).d (i + 1) i).hom (f (i + 1) x) := by
    intro i x
    have h1 := Torsion.basisMatrix_mulVec_equivFun D d i x
    rw [hd2 i, Matrix.submatrix_mulVec_equiv] at h1
    have h2 : ((T.twistedChainComplex ρ γ).d (i + 1) i).hom (f (i + 1) x) =
        (T.twistedBoundary ρ γ i).mulVec (f (i + 1) x) :=
      Torsion.matrixComplex_d_apply (fun n => T.twistedBoundary ρ γ n)
        (T.twistedBoundary_mul_twistedBoundary ρ γ) i _
    rw [h2]
    funext q
    have h3 := congrFun h1 (e i q)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm] at h3
    exact h3.symm
  have hbas : (fun i => (d i).map (f i)) = T.twistedBasis ρ γ e := by
    funext i
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    funext q
    change (d i).equivFun (d i j) (e i q) = (Pi.basisFun F _).reindex (e i) j q
    rw [Module.Basis.equivFun_self, Module.Basis.reindex_apply, Pi.basisFun_apply,
      Pi.single_apply]
    by_cases h : j = e i q
    · rw [if_pos h, if_pos ((Equiv.eq_symm_apply _).2 h.symm)]
    · rw [if_neg h, if_neg fun h' => h ((Equiv.eq_symm_apply _).1 h').symm]
  have htor : Torsion.acyclicTorsion D d = T.twistedTorsion ρ γ e := by
    rw [Torsion.acyclicTorsion_eq_of_linearEquiv d f hf T.numVertices hm, hbas]
    rfl
  refine ⟨d, hd1, ?_, htor⟩
  have h1 := Torsion.acyclicTorsion_eq_zero_iff d T.numVertices hm
  have h2 := Torsion.acyclicTorsion_eq_zero_iff (T.twistedBasis ρ γ e) T.numVertices hm
  rw [htor] at h1
  exact not_iff_not.1 (h1.symm.trans h2)

/-- **The torsions of a triangulation are Reidemeister torsions of the CW complex.**  Let `β` be
a homomorphism from the fundamental group of a triangulated space `X` onto a commutative group
`G`, `ψ` a ring homomorphism from `ℤ[G]` to a field `F`, and `ρ` the representation of rank one
with `ρ g = ψ (β g)`.  For the CW structure of `X` given by the triangulation there are a regular
covering `p : E → X` with group `G` and path connected total space, and a point `e₀` of `E`
over the base point such that the lift from `e₀` of every loop `ℓ` ends at `β ℓ • e₀`, such
that the complex `F ⊗_ψ C_*(E)` is acyclic exactly when the twisted chain complex of `ρ` is,
and every torsion `TriangulationB.twistedTorsion T ρ γ e` is a Reidemeister torsion of `X` with
respect to `ψ`: the torsion of `F ⊗_ψ C_*(E)` for a fundamental family of cells. -/
theorem exists_covering_isReidemeisterTorsion_twistedTorsion [T2Space X] {F : Type} [Field F]
    (β : FundamentalGroup X x₀ →* G) (hβ : Function.Surjective β)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (ψ : MonoidAlgebra ℤ G →+* F)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) F) 0 0 = ψ (MonoidAlgebra.of ℤ G (β g))) :
    letI := T.cwComplex
    haveI := T.finite_cwComplex
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀}),
      (∀ ℓ : FundamentalGroup X x₀,
        hp.fundamentalGroupToMulOpposite e₀ ℓ = MulOpposite.op (β ℓ)) ∧
      ((Topology.CWComplex.twistedCellularChainComplex hp ψ).Acyclic ↔
        (T.twistedChainComplex ρ γ).Acyclic) ∧
      ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n × Fin 1 ≃ Fin (N n)),
        Topology.CWComplex.IsReidemeisterTorsion hp ψ (T.twistedTorsion ρ γ e) := by
  let _ := T.cwComplex
  have _ := T.finite_cwComplex
  obtain ⟨E, tE, aE, pcE, p, hp, e₀, L, he₀, hL, hbasis⟩ :=
    T.exists_covering_lift_acyclicTorsion_eq_twistedTorsion β hβ γ ψ ρ hρ
  refine ⟨E, tE, aE, pcE, p, hp, e₀, he₀, ?_, ?_⟩
  · obtain ⟨-, -, h, -⟩ := hbasis fun n => Fintype.equivFin (T.Simplex n × Fin 1)
    exact h
  · intro N e
    obtain ⟨d, hd1, -, hd3⟩ := hbasis e
    -- the fundamental family of the lifted simplices
    let f : Topology.CWComplex.FundamentalFamily p :=
      Topology.CWComplex.FundamentalFamily.mk hp.isCoveringMap
        (fun n i => ballLift (L n i.down))
        (fun n i v => (hL n i.down _).trans (i.down.cellFun_coe v).symm)
    refine ⟨f, fun _ _ => 1, N,
      fun n => (e n).symm.trans ((Equiv.prodUnique (T.Simplex n) (Fin 1)).trans Equiv.ulift.symm),
      d, fun n j => ?_, hd3.symm⟩
    obtain ⟨⟨s, i⟩, rfl⟩ := (e n).surjective j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine (hd1 n s).trans ?_
    have _ := hp.toContinuousConstSMul
    change _ = ExtendScalars.mk ψ ((1 : ℤˣ) •
      Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
        (fun g _ => hp.map_smul g) n
        (ballLift (L n ((e n).symm (e n (s, 0))).1)))
    rw [one_smul, Equiv.symm_apply_apply]

end TriangulationB
