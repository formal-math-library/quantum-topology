/-
The twisted boundary matrices of a triangulated space through its universal covering.
-/
import Canon.Lemmas.Checks.TwistedUniversalCover
import Canon.Lemmas.Covering.UniversalCoverPaths

/-!
# The twisted boundary matrices through the universal covering

Let `X` be a path-connected triangulated space with universal covering `X̃`, the space of homotopy
classes of paths from the base point `x₀`, on which the loops at `x₀` act by deck transformations.
For every representation `ρ` of `π₁(X, x₀)` on `F ^ k`, abelian or not, the matrices
`TriangulationB.twistedBoundary` are the matrices of the complex `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k`,
in the bases of the lifted simplices tensored with the standard basis vectors.

## Main definitions and results

* `TriangulationB.universalChains`: the cellular chain complex `C_*(X̃)` over `ℤ[π₁(X, x₀)]`.
* `TriangulationB.existsUnique_simplexLift`, `TriangulationB.liftedSimplex`: the lift of a simplex
  through a chosen point over its least vertex, and its chain.
* `TriangulationB.universalTwisted`: the complex `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k`.
* `TriangulationB.liftedBasis`: the bases of this complex given by the lifted simplices.
* `TriangulationB.twistedBoundary_eq_toMatrix`: the matrices of this complex.
* `TriangulationB.exists_loop_twistedBoundary_eq_sum`: their entries, from the faces of the lifted
  simplices.
-/

open AlgebraicTopology Checks.TwistedUniversalCover

noncomputable section

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] (T : TriangulationB X)

attribute [local instance] UniversalCover.mulAction

section Cover

variable (x₀ : X)

include T in
/-- The loops at the base point act on the universal covering of a triangulated space by deck
transformations, with the end point map as quotient map. -/
theorem isQuotientCoveringMap_universalCover : IsQuotientCoveringMap
    (UniversalCover.proj : UniversalCover X x₀ → X) (FundamentalGroup.Concat X x₀) := by
  let _ := T.cwComplex
  have := T.finite_cwComplex
  have := Topology.CWComplex.locallyPathConnectedSpace X
  exact UniversalCover.isQuotientCoveringMap_proj Topology.CWComplex.semilocallySimplyConnected

/-- The cellular chain complex `C_*(X̃)` of the universal covering of a triangulated space `X`, over
the group ring of the loops at the base point; the cells are the lifts of the simplices. -/
def universalChains :
    ChainComplex (ModuleCat.{0} (MonoidAlgebra ℤ (FundamentalGroup.Concat X x₀))) ℕ :=
  letI := T.cwComplex
  Topology.CWComplex.coveringCellularChainComplex (T.isQuotientCoveringMap_universalCover x₀)

variable {x₀}

variable (x₀) in
/-- The base point of the universal covering, as a point of the fibre over `x₀`. -/
abbrev universalBase : (UniversalCover.proj : UniversalCover X x₀ → X) ⁻¹' {x₀} :=
  ⟨UniversalCover.basepoint x₀, rfl⟩

/-- A path class, as a point of the universal covering, is the end of its lift from the base
point. -/
theorem monodromy_universalCover {y : X} (c : Path.Homotopic.Quotient x₀ y) :
    ((T.isQuotientCoveringMap_universalCover x₀).isCoveringMap.monodromy c (universalBase x₀) :
      UniversalCover X x₀) = ⟨y, c⟩ := by
  let _ := T.cwComplex
  have := T.finite_cwComplex
  have := Topology.CWComplex.locallyPathConnectedSpace X
  exact (UniversalCover.monodromy_proj Topology.CWComplex.semilocallySimplyConnected
    (Path.Homotopic.Quotient.refl x₀) c).trans (by rw [Path.Homotopic.Quotient.refl_trans])

/-- The deck transformation that moves the base point to the end of the lift of a loop is the one
that puts this loop in front. -/
theorem fundamentalGroupToMulOpposite_universalCover (ℓ : FundamentalGroup X x₀) :
    (T.isQuotientCoveringMap_universalCover x₀).fundamentalGroupToMulOpposite (universalBase x₀) ℓ =
      MulOpposite.op (MulOpposite.op ℓ) := by
  rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
  refine Eq.trans ?_ (T.monodromy_universalCover ℓ).symm
  change (⟨x₀, (FundamentalGroup.toPath ℓ).trans (Path.Homotopic.Quotient.refl x₀)⟩ :
    UniversalCover X x₀) = ⟨x₀, ℓ⟩
  rw [Path.Homotopic.Quotient.trans_refl]

end Cover

variable {T} {x₀ : X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- A simplex has exactly one lift to the universal covering that starts, at its least vertex `v`,
at the point `γ v`. -/
theorem existsUnique_simplexLift {n : ℕ} (s : T.Simplex n) :
    ∃! σ : C(stdSimplex ℝ (Fin (n + 1)), UniversalCover X x₀),
      (∀ x, (σ x).proj = s.toSingular x) ∧
        σ (stdSimplex.vertex 0) = ⟨T.vertex (s.vertex 0), γ _⟩ := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨σ, ⟨h1, h2⟩, h3⟩ :=
    (T.isQuotientCoveringMap_universalCover x₀).isCoveringMap.existsUnique_continuousMap_lifts
      s.toSingular (stdSimplex.vertex 0)
      (⟨T.vertex (s.vertex 0), γ _⟩ : UniversalCover X x₀)
      (s.toSingular_stdSimplex_vertex 0).symm
  exact ⟨σ, ⟨fun x => congrFun h2 x, h1⟩, fun σ' h => h3 σ' ⟨h.2, funext h.1⟩⟩

variable {L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), UniversalCover X x₀)}

/-- Lifts of the simplices to the universal covering that take the least vertex `v` to `γ v`. -/
theorem isLift_universalCover (hL : ∀ n s x, (L n s x).proj = s.toSingular x)
    (hγ : ∀ n s, L n s (stdSimplex.vertex 0) = ⟨T.vertex (s.vertex 0), γ _⟩) :
    IsLift (T.isQuotientCoveringMap_universalCover x₀) (universalBase x₀) γ L where
  base := hL
  vertex_zero n s := (hγ n s).trans (T.monodromy_universalCover _).symm

/-- The cellular chain of the lift of the simplex `s` to the universal covering that starts at the
point `γ v` over the least vertex `v` of `s`. -/
def liftedSimplex {n : ℕ} (s : T.Simplex n) : (T.universalChains x₀).X n :=
  letI := T.cwComplex
  haveI := (T.isQuotientCoveringMap_universalCover x₀).toContinuousConstSMul
  Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) (FundamentalGroup.Concat X x₀)
    (fun g _ => (T.isQuotientCoveringMap_universalCover x₀).map_smul g) n
    (ballLift (existsUnique_simplexLift γ s).choose)

variable {F : Type} [Field F] {k : ℕ}
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)

/-- The representation of the loops, multiplied in the order in which they are run, that belongs to
a representation `ρ` of Mathlib's fundamental group, in which `p * q` runs `q` first: a loop `g`
goes to `ρ(g)⁻¹`. -/
def concatRep : FundamentalGroup.Concat X x₀ →* Matrix.GeneralLinearGroup (Fin k) F :=
  ρ.comp (MulEquiv.inv' (FundamentalGroup X x₀)).symm.toMonoidHom

variable (T)

/-- The complex `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k`, for the universal covering `X̃` of a triangulated
space `X` and a representation `ρ` of its fundamental group. -/
def universalTwisted : ChainComplex (ModuleCat.{0} F) ℕ :=
  Checks.TwistedUniversalCover.complex (concatRep ρ) (T.universalChains x₀)

/-- The lifted simplices, tensored with the standard basis vectors, are bases of the complex
`C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k`, in which the matrices of the differentials are the twisted
boundary matrices. -/
theorem exists_basis_universalTwisted :
    ∃ b : ∀ n, Module.Basis (T.Simplex n × Fin k) F ((T.universalTwisted ρ).X n),
      (∀ n s i, b n (s, i) = tmul (concatRep ρ) (liftedSimplex γ s) (Pi.single i 1)) ∧
      ∀ n, LinearMap.toMatrix (b (n + 1)) (b n) ((T.universalTwisted ρ).d (n + 1) n).hom =
        T.twistedBoundary ρ γ n := by
  have hL : IsLift (T.isQuotientCoveringMap_universalCover x₀) (universalBase x₀) γ
      fun n (s : T.Simplex n) => (existsUnique_simplexLift γ s).choose :=
    isLift_universalCover γ (fun n s => (existsUnique_simplexLift γ s).choose_spec.1.1)
      fun n s => (existsUnique_simplexLift γ s).choose_spec.1.2
  refine hL.exists_basis_toMatrix_eq_twistedBoundary (concatRep ρ) ρ fun ℓ => ?_
  rw [T.fundamentalGroupToMulOpposite_universalCover]
  simp [concatRep]

/-- The basis `σ ⊗ eᵢ` of `C_n(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k`, for the `n`-simplices `σ` lifted through
the points `γ v` over their least vertices `v`. -/
def liftedBasis (n : ℕ) : Module.Basis (T.Simplex n × Fin k) F ((T.universalTwisted ρ).X n) :=
  (T.exists_basis_universalTwisted γ ρ).choose n

/-- The vectors of the basis are the lifted simplices, tensored with the standard basis vectors. -/
theorem liftedBasis_apply {n : ℕ} (s : T.Simplex n) (i : Fin k) :
    T.liftedBasis γ ρ n (s, i) = tmul (concatRep ρ) (liftedSimplex γ s) (Pi.single i 1) :=
  (T.exists_basis_universalTwisted γ ρ).choose_spec.1 n s i

/-- **The twisted boundary matrices are those of `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k`**, for the
universal covering `X̃` and every representation `ρ` of the fundamental group, in the bases `σ ⊗ eᵢ`
of the simplices `σ` lifted through `γ` at their least vertices. -/
theorem twistedBoundary_eq_toMatrix (n : ℕ) : T.twistedBoundary ρ γ n = LinearMap.toMatrix
    (T.liftedBasis γ ρ (n + 1)) (T.liftedBasis γ ρ n) ((T.universalTwisted ρ).d (n + 1) n).hom :=
  ((T.exists_basis_universalTwisted γ ρ).choose_spec.2 n).symm

variable {T} {L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), UniversalCover X x₀)}

/-- **The boundary of the lifted simplices**, written out.  Let `L` lift the simplices to the
universal covering, the space of classes of paths from `x₀`, through the points `γ v` over their
least vertices `v`.  The `i`-th face of the lift of a simplex `q` is the lift of the `i`-th face of
`q`, moved by the deck transformation of a loop `g i`, and the block of the twisted boundary matrix
at `(p, q)` is the sum of `(-1) ^ i * ρ (g i)` over the `i` for which `p` is the `i`-th face of
`q`. -/
theorem exists_loop_twistedBoundary_eq_sum (hL : ∀ n s x, (L n s x).proj = s.toSingular x)
    (hγ : ∀ n s, L n s (stdSimplex.vertex 0) = ⟨T.vertex (s.vertex 0), γ _⟩) {n : ℕ}
    (q : T.Simplex (n + 1)) : ∃ g : Fin (n + 2) → FundamentalGroup.Concat X x₀,
      (∀ i x, L (n + 1) q (stdFace i x) = g i • L n (q.face i) x) ∧
      ∀ p a b, T.twistedBoundary ρ γ n (p, a) (q, b) =
        ∑ i, if q.face i = p then (-1) ^ (i : ℕ) * (ρ (g i).unop).1 a b else 0 := by
  have h := isLift_universalCover γ hL hγ
  refine ⟨fun i => .op (T.edgeLoop γ (q.vertex 0) ((q.face i).vertex 0)), fun i x => ?_,
    fun p a b => twistedBoundary_apply_eq_sum ρ γ n (p, a) (q, b)⟩
  beta_reduce
  by_cases hi : i = 0
  · rw [hi, h.face_zero q x, T.fundamentalGroupToMulOpposite_universalCover,
      q.vertex_zero_face_zero, MulOpposite.unop_op]
  · rw [TriangulationB.Simplex.face_vertex, Fin.succAbove_ne_zero_zero hi, T.edgeLoop_self,
      MulOpposite.op_one, one_smul]
    exact DFunLike.congr_fun (h.face q hi) x

end TriangulationB
