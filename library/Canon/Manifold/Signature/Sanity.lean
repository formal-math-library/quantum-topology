/-
Tests for the signature of a manifold of dimension divisible by four.
-/
import Canon.Manifold.Signature
import Canon.Manifold.FundamentalCycle.Sanity
import Canon.AlgebraicTopology.RelativeCohomology.Sanity
import Canon.Bordism.Lagrangian.Sanity
import Canon.Bordism.Cylinder
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.Manifold.SignaturePoint
import Canon.Lemmas.Manifold.TorusCubeCup
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Inertia.QuadraticForm
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Manifold3.Quadric.Bordism
import Canon.Lemmas.Manifold3.Quadric.Signature
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for `Manifold.IsSignature`

* A manifold with a signature of index `k` has dimension `4 * k` (`IsSignature.finrank_eq`); the
  real line has none (`not_isSignature_real`).
* Reversing the orientation changes the sign of the signature (`isSignature_neg_iff`).
* The intersection form is well defined: for a chain `z` whose boundary is carried by a subset
  `S`, the values `⟨φ ∪ φ, z⟩` on relative cocycles are those of a quadratic form on
  `H^m(X, S; ℝ)` (`exists_quadraticForm_of_boundary_mem`).  Hence a manifold has a signature as
  soon as it has a fundamental cycle (`exists_isSignature_iff`), and the signature depends only
  on the class of the fundamental cycle relative to the boundary
  (`IsSignature.unique_of_homologous`).
* Sylvester's law of inertia: the signature, defined through the eigenvalue counts `b⁺`, `b⁻` of
  the matrix of the intersection form in a basis, is the same in every basis
  (`IsSignature.exists_forall_basis`), and it is the largest dimension of a subspace on which the
  form is positive definite minus the largest dimension of a subspace on which it is negative
  definite (`isSignature_iff_sigPos_sub_sigNeg`).
* The sign convention: if the matrix of the intersection form in some basis is diagonal, the
  signature is the number of positive entries minus the number of negative entries
  (`IsSignature.exists_eq_card_sub_card_of_diagonal`); for an intersection form that is a sum of
  squares with weights `w`, it is the number of positive weights minus the number of negative
  weights (`IsSignature.exists_eq_ncard_sub_ncard`).
* **Values in dimension zero**: the point with its positive orientation has signature `1` and no
  other (`isSignature_zero_point_iff`), the point with its negative orientation has signature
  `-1` and no other (`isSignature_zero_point_neg_iff`).  Here the cup square of the class of the
  constant function `c` is `c ^ 2` times the sign of the point.
* If `H^{2k}(W, ∂W; ℝ)` is zero, the signature can only be zero
  (`IsSignature.eq_zero_of_subsingleton`); the same holds if the absolute group `H^{2k}(W; ℝ)`
  is zero, since the form factors through it
  (`IsSignature.eq_zero_of_subsingleton_singularCohomology`); the empty manifold of dimension
  `4 * k` has signature zero and no other (`isSignature_of_isEmpty_iff`).
* An example of dimension four with boundary: the closed corner simplex of `ℝ⁴`, the convex hull
  of the origin and the four unit points, is a compact 4-manifold with corners, a closed 4-ball.
  With its own inclusion as model with corners (`simplexModel`) it is a manifold with one chart,
  the cell `simplexCell` is a fundamental cycle (`isFundamentalCycle_simplexCell`), and for both
  orientations its signature is zero and nothing else (`isSignature_simplex_iff`, and
  `exists_model_forall_isSignature_simplex_iff` for a statement without auxiliary names).
* A closed example of dimension four with cup squares that do not vanish: the flat torus
  `ℝ⁴ / ℤ⁴`.  The unit cube cut into `24` simplices is a fundamental cycle, and for the classes
  `a`, `b` of `dx₀ ∧ dx₁`, `dx₂ ∧ dx₃` the intersection form takes the value `2 s` on `a + s b`:
  it is indefinite, with the values `2` and `-2` on `a + b` and `a - b`.  The exchange of two
  coordinates is an isometry from the form to its negative, so that the signature of the torus
  is zero (`exists_cupSquare_isSignature_flatTorus_four`, `isSignature_flatTorus_four`).
* Closed manifolds: the form on the cohomology relative to the empty boundary is the
  intersection form `BordismB.ClosedOrientedManifold.IsCupPairing` of the closed manifold
  on its cohomology, with real coefficients, and the signature is `b⁺ - b⁻` for that form
  (`equivalent_toQuadraticMap_of_empty`, `isSignature_closed_iff`).
* **The signature of a closed manifold is unique**: a compact manifold without boundary has at
  most one signature, since its fundamental cycles differ by boundaries
  (`IsSignature.unique_of_compactSpace`), and exactly one if it is oriented of dimension `4 * k`
  (`existsUnique_isSignature_of_compactSpace`); the flat 4-torus has signature zero and no other
  (`isSignature_flatTorus_four_iff`).
* **The signature of a manifold with boundary is unique**: an oriented bordism of dimension
  `4 * k`, a compact oriented manifold whose boundary has a collar, has exactly one signature,
  since its fundamental cycles differ by boundaries and chains carried by the boundary
  (`IsSignature.unique_of_bordism`, `existsUnique_isSignature_bordism`); so does the cylinder
  over a closed oriented 3-manifold `M`, a 4-manifold with boundary two copies of `M`
  (`existsUnique_isSignature_cylinder`).
* A nonzero value in dimension four: the disc bundle of the tangent bundle of the sphere, inside
  the affine quadric with the complex orientation, has signature `-1` and no other, and with the
  opposite orientation `1` (`exists_isSignature_quadricDiscBundle`).
-/

namespace Manifold

namespace SignatureTest

open scoped Manifold
open Module AlgebraicTopology CategoryTheory Simplicial Opposite

universe u

section Form

variable {X : Type u} [TopologicalSpace X]

/-- The map underlying the pull-back of a singular simplex along a morphism of the simplex
category. -/
theorem toMap_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (s : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) s =
      SingularSimplex.toMap σ (stdSimplex.map f.toOrderHom s) := by
  conv_lhs => rw [← SingularSimplex.ofMap_toMap σ]
  rfl

/-- A cochain that vanishes on the singular simplices with image in `S` vanishes on the chains
carried by `S`. -/
theorem linearCombination_eq_zero_of_mem_singularChainsIn {A : Type*} [AddCommGroup A]
    {S : Set X} {n : ℕ} {θ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A}
    (hθ : ∀ σ, (∀ s, SingularSimplex.toMap σ s ∈ S) → θ σ = 0) {c : singularChain X n}
    (hc : c ∈ singularChainsIn X S n) : Finsupp.linearCombination ℤ θ c = 0 := by
  obtain ⟨c', rfl⟩ := hc
  rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  have h0 : θ ∘ ((TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict S))).app
      (op ⦋n⦌)) = 0 := by
    funext τ
    exact hθ _ fun s => by
      rw [toMap_map_restrict]
      exact (SingularSimplex.toMap τ s).2
  rw [h0, Finsupp.linearCombination_zero, LinearMap.zero_apply]

/-- The value of a real cochain on the boundary of a chain is the value of its coboundary on
the chain. -/
theorem linearCombination_singularChainBoundary_real (n : ℕ) (θ : singularCochain X ℝ n)
    (w : singularChain X (n + 1)) :
    Finsupp.linearCombination ℤ θ (singularChainBoundary X (n + 1) w) =
      Finsupp.linearCombination ℤ (singularCoboundary ℝ X ℝ n θ) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s k =>
    simp only [singularChainBoundary, singularCoboundary_apply_eq_sum, LinearMap.sum_apply,
      LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum,
      map_zsmul, Finsupp.linearCombination_single, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The value of a real cochain on an integral chain, as a linear map of the cochain. -/
noncomputable def chainEval {n : ℕ} (z : singularChain X n) : singularCochain X ℝ n →ₗ[ℝ] ℝ where
  toFun θ := Finsupp.linearCombination ℤ θ z
  map_add' θ θ' := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' r θ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply, RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _

variable (S : Set X) {m : ℕ} (z : singularChain X (m + m))

/-- The pairing `(φ, ψ) ↦ ⟨φ ∪ ψ, z⟩` on relative `m`-cocycles of the pair `(X, S)`. -/
noncomputable def cupPairing :
    relativeCocycles ℝ X ℝ S m →ₗ[ℝ] relativeCocycles ℝ X ℝ S m →ₗ[ℝ] ℝ :=
  ((cochainCup (S := TopCat.toSSet.obj (TopCat.of X)) (LinearMap.mul ℝ ℝ) m m).compr₂
    (chainEval z)).domRestrict₁₂ _ _

theorem cupPairing_apply (φ ψ : relativeCocycles ℝ X ℝ S m) :
    cupPairing S z φ ψ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 ψ.1) z :=
  rfl

variable {S z}

/-- A relative cochain vanishes on the singular simplices with image in `S`. -/
theorem apply_eq_zero_of_mem_relativeCochains {n : ℕ} {χ : singularCochain X ℝ n}
    (hχ : χ ∈ relativeCochains ℝ X ℝ S n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hσ : ∀ s, SingularSimplex.toMap σ s ∈ S) : χ σ = 0 :=
  (singularCochainMap_restrict_eq_zero_iff ℝ).1 (LinearMap.mem_ker.1 hχ) σ hσ

/-- If the boundary of the chain `c` is carried by `S`, then `⟨δχ ∪ ψ, c⟩ = 0` for a cochain `χ`
and a cocycle `ψ` such that `χ ∪ ψ` vanishes on the singular simplices with image in `S`. -/
theorem linearCombination_cochainCupAux_coboundary_left {p q N : ℕ} (hN : N = p + q + 1)
    {c : singularChain X N}
    (hc : singularChainBoundary X N c ∈ singularChainsIn X S (N - 1))
    (χ : singularCochain X ℝ p) {ψ : singularCochain X ℝ q}
    (hψ : singularCoboundary ℝ X ℝ q ψ = 0)
    (h0 : ∀ σ, (∀ s, SingularSimplex.toMap σ s ∈ S) →
      cochainCupAux (LinearMap.mul ℝ ℝ) p q (p + q) χ ψ σ = 0) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) q N (singularCoboundary ℝ X ℝ p χ) ψ) c = 0 := by
  subst hN
  have hleib := singularCoboundary_cochainCupAux (R := ℝ) (X := X) (LinearMap.mul ℝ ℝ) p q χ ψ
  rw [hψ, map_zero, smul_zero, add_zero] at hleib
  rw [← hleib, ← linearCombination_singularChainBoundary_real]
  exact linearCombination_eq_zero_of_mem_singularChainsIn h0 hc

/-- If the boundary of the chain `c` is carried by `S`, then `⟨ψ ∪ δχ, c⟩ = 0` for a cocycle `ψ`
and a cochain `χ` such that `ψ ∪ χ` vanishes on the singular simplices with image in `S`. -/
theorem linearCombination_cochainCupAux_coboundary_right {p q N : ℕ} (hN : N = p + q + 1)
    {c : singularChain X N}
    (hc : singularChainBoundary X N c ∈ singularChainsIn X S (N - 1))
    (χ : singularCochain X ℝ q) {ψ : singularCochain X ℝ p}
    (hψ : singularCoboundary ℝ X ℝ p ψ = 0)
    (h0 : ∀ σ, (∀ s, SingularSimplex.toMap σ s ∈ S) →
      cochainCupAux (LinearMap.mul ℝ ℝ) p q (p + q) ψ χ σ = 0) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) p (q + 1) N ψ (singularCoboundary ℝ X ℝ q χ)) c = 0 := by
  subst hN
  have hleib := singularCoboundary_cochainCupAux (R := ℝ) (X := X) (LinearMap.mul ℝ ℝ) p q ψ χ
  rw [hψ, map_zero, LinearMap.zero_apply, zero_add] at hleib
  have h1 : Finsupp.linearCombination ℤ (singularCoboundary ℝ X ℝ (p + q)
      (cochainCupAux (LinearMap.mul ℝ ℝ) p q (p + q) ψ χ)) c = 0 := by
    rw [← linearCombination_singularChainBoundary_real]
    exact linearCombination_eq_zero_of_mem_singularChainsIn h0 hc
  rw [hleib] at h1
  have h2 : chainEval c ((-1 : ℤ) ^ p • cochainCupAux (LinearMap.mul ℝ ℝ) p (q + 1) (p + q + 1) ψ
      (singularCoboundary ℝ X ℝ q χ)) = 0 := h1
  rw [map_zsmul] at h2
  rcases neg_one_pow_eq_or ℤ p with hp | hp
  · rw [hp, one_zsmul] at h2
    exact h2
  · rw [hp, neg_one_zsmul, neg_eq_zero] at h2
    exact h2

/-- If the boundary of `z` is carried by `S`, the pairing vanishes when its first argument is
the coboundary of a relative cochain. -/
theorem cupPairing_eq_zero_left
    (hz : singularChainBoundary X (m + m) z ∈ singularChainsIn X S (m + m - 1))
    {φ : relativeCocycles ℝ X ℝ S m} (hφ : φ.1 ∈ relativeCoboundaries ℝ X ℝ S m)
    (ψ : relativeCocycles ℝ X ℝ S m) : cupPairing S z φ ψ = 0 := by
  cases m with
  | zero =>
    have h0 : φ.1 = 0 := (Submodule.mem_bot ℝ).1 hφ
    rw [cupPairing_apply, h0, map_zero, LinearMap.zero_apply, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  | succ p =>
    obtain ⟨χ, hχ, hχφ⟩ := hφ
    rw [cupPairing_apply, ← hχφ]
    refine linearCombination_cochainCupAux_coboundary_left (by omega) hz χ ψ.2.2 fun σ hσ => ?_
    rw [cochainCupAux_apply, apply_eq_zero_of_mem_relativeCochains hχ _ fun s => by
      rw [toMap_map]
      exact hσ _, map_zero, LinearMap.zero_apply]

/-- If the boundary of `z` is carried by `S`, the pairing vanishes when its second argument is
the coboundary of a relative cochain. -/
theorem cupPairing_eq_zero_right
    (hz : singularChainBoundary X (m + m) z ∈ singularChainsIn X S (m + m - 1))
    {φ : relativeCocycles ℝ X ℝ S m} (hφ : φ.1 ∈ relativeCoboundaries ℝ X ℝ S m)
    (ψ : relativeCocycles ℝ X ℝ S m) : cupPairing S z ψ φ = 0 := by
  cases m with
  | zero =>
    have h0 : φ.1 = 0 := (Submodule.mem_bot ℝ).1 hφ
    rw [cupPairing_apply, h0, map_zero, Finsupp.linearCombination_zero, LinearMap.zero_apply]
  | succ p =>
    obtain ⟨χ, hχ, hχφ⟩ := hφ
    rw [cupPairing_apply, ← hχφ]
    refine linearCombination_cochainCupAux_coboundary_right (by omega) hz χ ψ.2.2 fun σ hσ => ?_
    rw [cochainCupAux_apply, apply_eq_zero_of_mem_relativeCochains hχ _ fun s => by
      rw [toMap_map]
      exact hσ _, map_zero]

/-- **The intersection form exists**: if the boundary of the chain `z` is carried by `S`, the
values `⟨φ ∪ φ, z⟩` on relative cocycles are those of a quadratic form on the relative cohomology
`H^m(X, S; ℝ)`. -/
theorem exists_quadraticForm_of_boundary_mem
    (hz : singularChainBoundary X (m + m) z ∈ singularChainsIn X S (m + m - 1)) :
    ∃ Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S m),
      ∀ φ : relativeCocycles ℝ X ℝ S m, Q (Submodule.Quotient.mk φ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 φ.1) z := by
  have hN : (relativeCoboundaries ℝ X ℝ S m).submoduleOf (relativeCocycles ℝ X ℝ S m) ≤
      LinearMap.ker (cupPairing S z) := fun φ hφ =>
    LinearMap.mem_ker.2 (LinearMap.ext fun ψ => cupPairing_eq_zero_left hz hφ ψ)
  have hN' : (relativeCoboundaries ℝ X ℝ S m).submoduleOf (relativeCocycles ℝ X ℝ S m) ≤
      LinearMap.ker (cupPairing S z).flip := fun φ hφ =>
    LinearMap.mem_ker.2 (LinearMap.ext fun ψ => cupPairing_eq_zero_right hz hφ ψ)
  exact ⟨LinearMap.BilinMap.toQuadraticMap ((cupPairing S z).liftQ₂ _ _ hN hN'), fun φ => rfl⟩

/-- If the boundary of `z` is carried by `S`, the cup square of a relative cocycle that is the
coboundary of some cochain, relative or not, vanishes on `z`. -/
theorem linearCombination_cochainCup_self_eq_zero
    (hz : singularChainBoundary X (m + m) z ∈ singularChainsIn X S (m + m - 1))
    (φ : relativeCocycles ℝ X ℝ S m) (hcob : φ.1 ∈ singularCoboundariesB ℝ X ℝ m) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 φ.1) z = 0 := by
  cases m with
  | zero =>
    rw [mem_singularCoboundaries_zero.1 hcob, map_zero, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  | succ p =>
    obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.1 hcob
    have key := linearCombination_cochainCupAux_coboundary_left (N := p + 1 + (p + 1))
      (by omega) hz χ φ.2.2 fun σ hσ => by
        rw [cochainCupAux_apply, apply_eq_zero_of_mem_relativeCochains φ.2.1 _ fun s => by
          rw [toMap_map]
          exact hσ _, map_zero]
    rw [hχ] at key
    exact key

end Form


section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  {o : Orientation J W} {k : ℕ} {s : ℤ}

/-- **Sylvester's law of inertia for the intersection form.**  The signature, defined through the
numbers of positive and of negative eigenvalues of the matrix of the intersection form in a
basis, is the largest dimension of a subspace of `H^{2k}(W, ∂W; ℝ)` on which the form is positive
definite minus the largest dimension of a subspace on which it is negative definite (`sigPos`
and `sigNeg` in Mathlib). -/
theorem isSignature_iff_sigPos_sub_sigNeg :
    IsSignature k o s ↔ ∃ (z : singularChain W (2 * k + 2 * k))
      (Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))),
      IsFundamentalCycle o z ∧
        (∀ φ : relativeCocycles ℝ W ℝ (J.boundary W) (2 * k), Q (Submodule.Quotient.mk φ) =
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z) ∧
        s = (sigPos Q : ℤ) - (sigNeg Q : ℤ) := by
  unfold IsSignature
  simp only [QuadraticForm.exists_basis_inertia_iff]

/-- **The eigenvalue counts do not depend on the basis.**  If `s` is a signature of `W`, there
are a fundamental cycle and its intersection form `Q` such that in every finite basis of
`H^{2k}(W, ∂W; ℝ)` the integer `s` is the number of positive eigenvalues minus the number of
negative eigenvalues of the matrix of `Q`. -/
theorem IsSignature.exists_forall_basis (h : IsSignature k o s) :
    ∃ (z : singularChain W (2 * k + 2 * k))
      (Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))),
      IsFundamentalCycle o z ∧
        (∀ φ : relativeCocycles ℝ W ℝ (J.boundary W) (2 * k), Q (Submodule.Quotient.mk φ) =
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z) ∧
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
          (b : Basis ι ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))),
          s = ((Q.toMatrix b).posInertia : ℤ) - ((Q.toMatrix b).negInertia : ℤ) := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_sigPos_sub_sigNeg.1 h
  refine ⟨z, Q, hz, hQ, fun ι _ _ b => ?_⟩
  rw [QuadraticForm.posInertia_toMatrix, QuadraticForm.negInertia_toMatrix]

/-- The sign convention, on matrices: if in some basis the matrix of the intersection form of
`W` is diagonal with entries `d`, the signature is the number of positive entries minus the
number of negative entries. -/
theorem IsSignature.exists_eq_card_sub_card_of_diagonal (h : IsSignature k o s) :
    ∃ (z : singularChain W (2 * k + 2 * k))
      (Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))),
      IsFundamentalCycle o z ∧
        (∀ φ : relativeCocycles ℝ W ℝ (J.boundary W) (2 * k), Q (Submodule.Quotient.mk φ) =
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z) ∧
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
          (b : Basis ι ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))) (d : ι → ℝ),
          Q.toMatrix b = Matrix.diagonal d →
            s = (Fintype.card {i // 0 < d i} : ℤ) - (Fintype.card {i // d i < 0} : ℤ) := by
  obtain ⟨z, Q, hz, hQ, hb⟩ := IsSignature.exists_forall_basis h
  refine ⟨z, Q, hz, hQ, fun ι _ _ b d hd => ?_⟩
  rw [hb ι b, hd, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]

/-- A manifold that has a signature of index `k` has dimension `4 * k`. -/
theorem IsSignature.finrank_eq (h : IsSignature k o s) : finrank ℝ E = 4 * k := by
  obtain ⟨z, Q, hz, -, -⟩ := h
  have h1 := hz.1
  omega

/-- Reversing the orientation changes the sign of the signature. -/
theorem isSignature_neg_iff : IsSignature k (-o) s ↔ IsSignature k o (-s) := by
  have key : ∀ (o' : Orientation J W) (t : ℤ), IsSignature k (-o') t → IsSignature k o' (-t) := by
    intro o' t h
    obtain ⟨z, Q, hz, hQ, ht⟩ := isSignature_iff_sigPos_sub_sigNeg.1 h
    refine isSignature_iff_sigPos_sub_sigNeg.2
      ⟨-z, -Q, isFundamentalCycle_neg_iff.1 hz, fun φ => ?_, ?_⟩
    · rw [neg_apply, hQ φ, map_neg]
    · rw [sigPos_neg, sigNeg_neg, ht]
      ring
  constructor
  · exact key o s
  · intro h
    have h2 := key (-o) (-s) (by rwa [Orientation.neg_neg])
    rwa [neg_neg] at h2

/-- If the relative cohomology `H^{2k}(W, ∂W; ℝ)` is zero, the signature can only be zero. -/
theorem IsSignature.eq_zero_of_subsingleton
    [Subsingleton (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))] (h : IsSignature k o s) :
    s = 0 := by
  obtain ⟨z, Q, -, -, hs⟩ := isSignature_iff_sigPos_sub_sigNeg.1 h
  have hQ : Q = 0 := by
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  rw [hs, hQ, QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero]
  simp

/-- The default outside the compact case: if `H^{2k}(W, ∂W; ℝ)` has infinite dimension, so
that the intersection form has no matrix, the signature can only be zero. -/
theorem IsSignature.eq_zero_of_not_finite (h : IsSignature k o s)
    (hV : ¬ Module.Finite ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))) : s = 0 := by
  obtain ⟨z, Q, -, -, ⟨n, b, -⟩ | ⟨-, rfl⟩⟩ := h
  · exact absurd (Module.Finite.of_basis b) hV
  · rfl

/-- The intersection form factors through the absolute cohomology: if `H^{2k}(W; ℝ)` is zero,
as for a contractible manifold of positive dimension, the signature can only be zero. -/
theorem IsSignature.eq_zero_of_subsingleton_singularCohomology
    [Subsingleton (singularCohomologyB ℝ W ℝ (2 * k))] (h : IsSignature k o s) : s = 0 := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_sigPos_sub_sigNeg.1 h
  have hQ0 : Q = 0 := by
    ext x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hcob : φ.1 ∈ singularCoboundariesB ℝ W ℝ (2 * k) :=
      (singularCohomologyB.mk_eq_zero_iff (φ := ⟨φ.1, φ.2.2⟩)).1 (Subsingleton.elim _ _)
    rw [hQ, zero_apply]
    exact linearCombination_cochainCup_self_eq_zero hz.2.1 φ hcob
  rw [hQ0, QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero]
  simp

/-- The empty manifold of dimension `4 * k` has signature zero, and no other. -/
theorem isSignature_of_isEmpty_iff [IsEmpty W] (hE : finrank ℝ E = 4 * k) :
    IsSignature k o s ↔ s = 0 := by
  have hsub : Subsingleton (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k)) := by
    have h1 : Subsingleton (singularCochain W ℝ (2 * k)) := by
      refine ⟨fun φ ψ => funext fun σ => ?_⟩
      exact (IsEmpty.false (SingularSimplex.toMap σ (stdSimplex.vertex 0))).elim
    have h2 : Subsingleton (relativeCocycles ℝ W ℝ (J.boundary W) (2 * k)) :=
      ⟨fun φ ψ => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
  constructor
  · exact fun h => IsSignature.eq_zero_of_subsingleton h
  · rintro rfl
    refine isSignature_iff_sigPos_sub_sigNeg.2
      ⟨0, 0, ⟨by omega, ?_, fun x => isEmptyElim x⟩, fun φ => ?_, ?_⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rw [zero_apply, map_zero]
    · rw [QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero]
      simp

/-- **The signature exists as soon as a fundamental cycle does**: the intersection form is
well defined on `H^{2k}(W, ∂W; ℝ)` for every fundamental cycle. -/
theorem exists_isSignature_iff :
    (∃ s, IsSignature k o s) ↔ ∃ z : singularChain W (2 * k + 2 * k), IsFundamentalCycle o z := by
  constructor
  · rintro ⟨s, z, Q, hz, -, -⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨Q, hQ⟩ := exists_quadraticForm_of_boundary_mem hz.2.1
    exact ⟨_, isSignature_iff_sigPos_sub_sigNeg.2 ⟨z, Q, hz, hQ, rfl⟩⟩

/-- The signature does not depend on the fundamental cycle within its class relative to the
boundary: if any two fundamental cycles of `W` differ by a boundary and a chain carried by the
boundary of `W`, as they do for a compact manifold, then `W` has at most one signature. -/
theorem IsSignature.unique_of_homologous
    (hom : ∀ z z' : singularChain W (2 * k + 2 * k), IsFundamentalCycle o z →
      IsFundamentalCycle o z' →
      ∃ (w : singularChain W (2 * k + 2 * k + 1)) (c : singularChain W (2 * k + 2 * k)),
        c ∈ singularChainsIn W (J.boundary W) (2 * k + 2 * k) ∧
          singularChainBoundary W (2 * k + 2 * k + 1) w = z' - z - c)
    {s s' : ℤ} (h : IsSignature k o s) (h' : IsSignature k o s') : s = s' := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_sigPos_sub_sigNeg.1 h
  obtain ⟨z', Q', hz', hQ', rfl⟩ := isSignature_iff_sigPos_sub_sigNeg.1 h'
  obtain ⟨w, c, hc, hw⟩ := hom z z' hz hz'
  have hQQ : Q = Q' := by
    ext x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hcocycle : singularCoboundary ℝ W ℝ (2 * k + 2 * k)
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) = 0 :=
      mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2.2 φ.2.2)
    have h1 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1)
        (singularChainBoundary W (2 * k + 2 * k + 1) w) = 0 := by
      rw [linearCombination_singularChainBoundary_real, hcocycle, Finsupp.linearCombination_zero,
        LinearMap.zero_apply]
    have h2 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) c = 0 :=
      linearCombination_eq_zero_of_mem_singularChainsIn (fun σ hσ => by
        rw [cochainCup_apply, apply_eq_zero_of_mem_relativeCochains φ.2.1 _ fun s => by
          rw [toMap_map]
          exact hσ _, map_zero, LinearMap.zero_apply]) hc
    rw [hw, map_sub, map_sub, h2, sub_zero, sub_eq_zero] at h1
    rw [hQ, hQ', h1]
  rw [hQQ]

/-- The sign convention: if the intersection form of `W` is a sum of squares with weights `w`,
the signature is the number of positive weights minus the number of negative weights. -/
theorem IsSignature.exists_eq_ncard_sub_ncard (h : IsSignature k o s) :
    ∃ (z : singularChain W (2 * k + 2 * k))
      (Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))),
      IsFundamentalCycle o z ∧
        (∀ φ : relativeCocycles ℝ W ℝ (J.boundary W) (2 * k), Q (Submodule.Quotient.mk φ) =
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z) ∧
        ∀ (ι : Type) [Fintype ι] (w : ι → ℝ),
          QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ w) →
            s = ({i | 0 < w i}.ncard : ℤ) - ({i | w i < 0}.ncard : ℤ) := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_sigPos_sub_sigNeg.1 h
  refine ⟨z, Q, hz, hQ, fun ι _ w hw => ?_⟩
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hw,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares hw]

end General

section Dimension

/-- The real line has no signature, of any index: its dimension is not a multiple of four. -/
theorem not_isSignature_real (k : ℕ) (o : Orientation 𝓘(ℝ, ℝ) ℝ) (s : ℤ) :
    ¬ IsSignature k o s := by
  intro h
  have h1 := IsSignature.finrank_eq h
  rw [Module.finrank_self] at h1
  omega

end Dimension

section Point

/-- **The signature of a point.**  The point `ℝ⁰` with its positive orientation, that of the
empty basis, has signature `1` and no other: its fundamental cycle is the point, `H⁰` is the
line of constant functions, and the intersection form is `c ↦ c ^ 2`. -/
theorem isSignature_zero_point_iff
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (s : ℤ) : IsSignature 0 (Orientation.ofModel (𝓡 0) b.orientation) s ↔ s = 1 := by
  have hS : (𝓡 0).boundary (EuclideanSpace ℝ (Fin 0)) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  constructor
  · intro h
    obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_sigPos_sub_sigNeg.1 h
    have hz' := (isFundamentalCycle_euclidean_zero_iff b z).1 hz
    refine sigPos_sub_sigNeg_eq_one_of_subsingleton hS
      ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
        (ContinuousMap.const _ 0)) Q fun φ => ?_
    rw [hQ, hz', Finsupp.linearCombination_single, one_smul]
    exact cochainCup_zero_zero_apply φ.1 φ.1 _
  · rintro rfl
    have key : ∀ p : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) _⦋0⦌,
        IsSignature 0 (Orientation.ofModel (𝓡 0) b.orientation) 1 := fun p => by
      obtain ⟨Q, hQ⟩ := exists_quadraticForm_mk_eq_mul_self
        ((𝓡 0).boundary (EuclideanSpace ℝ (Fin 0))) p
      refine isSignature_iff_sigPos_sub_sigNeg.2
        ⟨Finsupp.single p 1, Q, isFundamentalCycle_single_of_subsingleton b p, fun φ => ?_,
          (sigPos_sub_sigNeg_eq_one_of_subsingleton hS p Q hQ).symm⟩
      rw [hQ, Finsupp.linearCombination_single, one_smul]
      exact (cochainCup_zero_zero_apply φ.1 φ.1 p).symm
    exact key ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
      (ContinuousMap.const _ 0))

/-- The point `ℝ⁰` with its negative orientation has signature `-1` and no other. -/
theorem isSignature_zero_point_neg_iff
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (s : ℤ) : IsSignature 0 (Orientation.ofModel (𝓡 0) (-b.orientation)) s ↔ s = -1 := by
  have h : IsSignature 0 (Orientation.ofModel (𝓡 0) (-b.orientation)) s ↔
      IsSignature 0 (-Orientation.ofModel (𝓡 0) b.orientation) s := Iff.rfl
  rw [h, isSignature_neg_iff, isSignature_zero_point_iff, neg_eq_iff_eq_neg]

/-- The point has no signature of index one: it is not a 4-manifold. -/
theorem not_isSignature_one_point
    (o : Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0))) (s : ℤ) : ¬ IsSignature 1 o s := by
  intro h
  have h1 := IsSignature.finrank_eq h
  rw [finrank_euclideanSpace, Fintype.card_fin] at h1
  omega

end Point

section Simplex

/-- The closed corner simplex of `ℝ⁴`: the points with non-negative coordinates of sum at most
one, the convex hull of the origin and the four unit points. -/
def cornerSimplex : Set (Fin 4 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- A retraction of `ℝ⁴` onto the corner simplex: negative coordinates are replaced by zero and
the result is divided by the sum of its coordinates if that sum exceeds one. -/
noncomputable def retract (x : Fin 4 → ℝ) : cornerSimplex :=
  ⟨fun i => max 0 (x i) / max 1 (∑ j, max 0 (x j)), fun i =>
    div_nonneg (le_max_left _ _) (zero_le_one.trans (le_max_left _ _)), by
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ (le_max_right _ _) (zero_le_one.trans (le_max_left _ _))⟩

theorem retract_of_mem {x : Fin 4 → ℝ} (hx : x ∈ cornerSimplex) : (retract x : Fin 4 → ℝ) = x := by
  funext i
  have h1 : ∀ j, max 0 (x j) = x j := fun j => max_eq_right (hx.1 j)
  have h2 : max 1 (∑ j, x j) = 1 := max_eq_left hx.2
  simp only [retract, h1, h2, div_one]

theorem continuous_retract : Continuous retract := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine (continuous_const.max (continuous_apply i)).div
    (continuous_const.max (continuous_finsetSum _ fun j _ =>
      continuous_const.max (continuous_apply j))) fun x => ?_
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem convex_cornerSimplex : Convex ℝ cornerSimplex := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ i, x i + b * ∑ i, y i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]

/-- The interior of the corner simplex: positive coordinates of sum less than one. -/
theorem interior_cornerSimplex :
    interior cornerSimplex = {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    refine ⟨fun i => ?_, ?_⟩
    · have hy : Function.update x i (x i - ε / 2) ∈ cornerSimplex := by
        apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, Real.dist_eq, abs_lt]
          constructor <;> linarith
        · rw [Function.update_of_ne hj, dist_self]
          exact hε
      have := hy.1 i
      rw [Function.update_self] at this
      linarith
    · have hy : Function.update x 0 (x 0 + ε / 2) ∈ cornerSimplex := by
        apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro j
        by_cases hj : j = 0
        · subst hj
          rw [Function.update_self, Real.dist_eq, abs_lt]
          constructor <;> linarith
        · rw [Function.update_of_ne hj, dist_self]
          exact hε
      have := hy.2
      rw [Fin.sum_univ_four] at this ⊢
      simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne] at this
      linarith
  · have hopen : IsOpen ({x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} : Set (Fin 4 → ℝ)) := by
      have h1 : IsOpen (⋂ i, {x | 0 < x i} : Set (Fin 4 → ℝ)) :=
        isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
      have h2 : IsOpen ({x | ∑ i, x i < 1} : Set (Fin 4 → ℝ)) :=
        isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      convert h1.inter h2 using 1
      ext x
      simp
    exact interior_maximal (fun x hx => ⟨fun i => (hx.1 i).le, hx.2.le⟩) hopen

/-- The corner simplex as a model with corners: its inclusion into `ℝ⁴`. -/
noncomputable def simplexModel : ModelWithCorners ℝ (Fin 4 → ℝ) cornerSimplex :=
  ModelWithCorners.ofConvexRange
    { toFun := Subtype.val
      invFun := retract
      source := Set.univ
      target := cornerSimplex
      map_source' := fun x _ => x.2
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun x _ => Subtype.ext (retract_of_mem x.2)
      right_inv' := fun _ hx => retract_of_mem hx }
    rfl convex_cornerSimplex continuous_subtype_val continuous_retract (by
      rw [interior_cornerSimplex]
      refine ⟨fun _ => 1 / 8, fun i => by norm_num, ?_⟩
      rw [Fin.sum_univ_four]
      norm_num)

theorem range_simplexModel : Set.range simplexModel = cornerSimplex :=
  Subtype.range_coe

theorem extChartAt_simplexModel (x y : cornerSimplex) :
    extChartAt simplexModel x y = (y : Fin 4 → ℝ) := by
  simp only [extChartAt, chartAt_self_eq, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
    OpenPartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.refl_apply, Function.comp_apply, id]
  rfl

theorem extChartAt_simplexModel_symm (x : cornerSimplex) (y : Fin 4 → ℝ) :
    (extChartAt simplexModel x).symm y = retract y := by
  simp only [extChartAt, chartAt_self_eq, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, Function.comp_apply, id]
  rfl

theorem extChartAt_simplexModel_target (x : cornerSimplex) :
    (extChartAt simplexModel x).target = cornerSimplex := by
  rw [extChartAt_target, chartAt_self_eq]
  simp only [Set.preimage_univ, Set.univ_inter, OpenPartialHomeomorph.refl_target]
  exact range_simplexModel

/-- A point of the corner simplex is an interior point of the manifold exactly when its
coordinates are positive and their sum is less than one. -/
theorem isInteriorPoint_iff (x : cornerSimplex) :
    simplexModel.IsInteriorPoint x ↔ (∀ i, 0 < x.1 i) ∧ ∑ i, x.1 i < 1 := by
  rw [ModelWithCorners.IsInteriorPoint, extChartAt_simplexModel, range_simplexModel,
    interior_cornerSimplex]
  rfl

/-- The boundary of the corner simplex as a manifold: the points with a vanishing coordinate or
with coordinates of sum one. -/
theorem mem_boundary_iff (x : cornerSimplex) :
    x ∈ simplexModel.boundary cornerSimplex ↔ (∃ i, x.1 i = 0) ∨ ∑ i, x.1 i = 1 := by
  change simplexModel.IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, isInteriorPoint_iff]
  constructor
  · intro h
    by_contra hcon
    rw [not_or, not_exists] at hcon
    exact h ⟨fun i => lt_of_le_of_ne (x.2.1 i) (Ne.symm (hcon.1 i)),
      lt_of_le_of_ne x.2.2 hcon.2⟩
  · rintro (⟨i, hi⟩ | h) hcon
    · exact (hcon.1 i).ne' hi
    · exact hcon.2.ne h

/-- The vertices of the corner simplex: the origin, then the four unit points. -/
def vertex (k : Fin (2 + 2 + 1)) : Fin 4 → ℝ := fun i => if k = i.succ then 1 else 0

theorem sum_smul_vertex (t : Fin (2 + 2 + 1) → ℝ) (i : Fin 4) :
    (∑ k, t k • vertex k) i = t i.succ := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vertex, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_smul_vertex_mem (t : stdSimplex ℝ (Fin (2 + 2 + 1))) :
    ∑ k, t.1 k • vertex k ∈ cornerSimplex := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [sum_smul_vertex]
    exact t.2.1 _
  · simp only [sum_smul_vertex]
    have h1 := t.2.2
    rw [Fin.sum_univ_succ] at h1
    have h0 := t.2.1 0
    linarith

/-- The corner simplex as a singular simplex of itself: barycentric coordinates go to the point
with these coordinates with respect to the vertices. -/
noncomputable def simplexCell : (TopCat.toSSet.obj (TopCat.of cornerSimplex)) _⦋2 + 2⦌ :=
  SingularSimplex.affineSimplex (⟨retract, continuous_retract⟩ : C(Fin 4 → ℝ, cornerSimplex)) vertex

theorem toMap_simplexCell (t : stdSimplex ℝ (Fin (2 + 2 + 1))) :
    (SingularSimplex.toMap simplexCell t : Fin 4 → ℝ) = ∑ k, t.1 k • vertex k := by
  rw [simplexCell, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  exact retract_of_mem (sum_smul_vertex_mem t)

section Chains

variable {X : Type} [TopologicalSpace X]

/-- A multiple of a singular simplex with image in `S` is a chain carried by `S`. -/
theorem single_mem_singularChainsIn {S : Set X} {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (h : ∀ s, SingularSimplex.toMap σ s ∈ S)
    (c : ℤ) : Finsupp.single σ c ∈ singularChainsIn X S n := by
  obtain ⟨τ, rfl⟩ := exists_map_restrict_eq σ h
  exact ⟨Finsupp.single τ c, by rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]⟩

/-- The boundary of a multiple of a singular simplex is the alternating sum of its faces. -/
theorem singularChainBoundary_single (m : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m + 1⦌) (c : ℤ) :
    singularChainBoundary X (m + 1) (Finsupp.single σ c) =
      ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) c := by
  simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- A barycentric coordinate outside the image of the vertex map vanishes. -/
theorem stdSimplex_map_eq_zero {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (s : stdSimplex ℝ (Fin (m + 1))) (k : Fin (n + 1)) (hk : ∀ j, f j ≠ k) :
    (stdSimplex.map f s).1 k = 0 := by
  change (stdSimplex.map f s : Fin (n + 1) → ℝ) k = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.1 hj).2 (hk j)

end Chains

/-- A point of the cell with a vanishing barycentric coordinate lies in the boundary. -/
theorem toMap_simplexCell_mem_boundary (t : stdSimplex ℝ (Fin (2 + 2 + 1)))
    (k : Fin (2 + 2 + 1)) (hk : t.1 k = 0) :
    SingularSimplex.toMap simplexCell t ∈ simplexModel.boundary cornerSimplex := by
  rw [mem_boundary_iff, toMap_simplexCell]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · right
    simp only [sum_smul_vertex]
    have h1 := t.2.2
    rw [Fin.sum_univ_succ, hk, zero_add] at h1
    exact h1
  · exact Or.inl ⟨i, by rw [sum_smul_vertex]; exact hk⟩

/-- A face of the cell obtained by leaving out a vertex lies in the boundary. -/
theorem map_simplexCell_mem_boundary {m : ℕ} (f : ⦋m⦌ ⟶ ⦋2 + 2⦌) (k : Fin (2 + 2 + 1))
    (hk : ∀ j, f.toOrderHom j ≠ k) (s : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of cornerSimplex)).map f.op simplexCell) s ∈
      simplexModel.boundary cornerSimplex := by
  rw [toMap_map]
  exact toMap_simplexCell_mem_boundary _ k (stdSimplex_map_eq_zero _ s k hk)

/-- The standard basis of `ℝ⁴`, indexed by the dimension. -/
noncomputable def simplexBasis : Basis (Fin (finrank ℝ (Fin 4 → ℝ))) ℝ (Fin 4 → ℝ) :=
  (Pi.basisFun ℝ (Fin 4)).reindex (finCongr (Module.finrank_fin_fun ℝ).symm)

/-- The vectors of the standard basis are the edges of the corner simplex at the origin. -/
theorem simplexBasis_apply (i : Fin (finrank ℝ (Fin 4 → ℝ))) (k : Fin (2 + 2 + 1))
    (hk : (k : ℕ) = i + 1) : simplexBasis i = vertex k - vertex 0 := by
  funext l
  have h0 : vertex 0 l = 0 := if_neg (Fin.succ_ne_zero l).symm
  have hiff : l = (finCongr (Module.finrank_fin_fun ℝ).symm).symm i ↔ k = l.succ := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_succ, hk]
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    omega
  rw [Pi.sub_apply, h0, sub_zero, simplexBasis, Basis.reindex_apply, Pi.basisFun_apply,
    Pi.single_apply, vertex]
  exact if_congr hiff rfl rfl

/-- The boundary of the cell is carried by the boundary of the corner simplex. -/
theorem singularChainBoundary_simplexCell_mem :
    singularChainBoundary cornerSimplex (2 + 2) (Finsupp.single simplexCell 1) ∈
      singularChainsIn cornerSimplex (simplexModel.boundary cornerSimplex) (2 + 2 - 1) := by
  change singularChainBoundary cornerSimplex (3 + 1) (Finsupp.single simplexCell 1) ∈
      singularChainsIn cornerSimplex (simplexModel.boundary cornerSimplex) 3
  rw [singularChainBoundary_single]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  refine single_mem_singularChainsIn _ (fun s => ?_) 1
  exact map_simplexCell_mem_boundary (SimplexCategory.δ i) i (fun j => Fin.succAbove_ne i j) s

/-- The corner simplex, with the orientation of the standard basis, has the cell as a
fundamental cycle. -/
theorem isFundamentalCycle_simplexCell :
    IsFundamentalCycle (Orientation.ofModel simplexModel simplexBasis.orientation)
      (Finsupp.single simplexCell 1) := by
  refine ⟨Module.finrank_fin_fun ℝ, singularChainBoundary_simplexCell_mem, fun x hx => ?_⟩
  rw [isInteriorPoint_iff] at hx
  refine ⟨vertex, simplexBasis, ⟨Fin.cons (1 - ∑ i, x.1 i) x.1, ?_, ?_⟩, simplexCell, 0, 0, 1,
    ?_, Or.inl ⟨rfl, rfl⟩, ?_, ?_, fun t => ⟨?_, ?_⟩, Submodule.zero_mem _, ?_⟩
  · intro k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · rw [Fin.cons_zero]
      linarith [hx.2]
    · rw [Fin.cons_succ]
      exact (hx.1 i).le
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    ring
  · exact fun i k hk => simplexBasis_apply i k hk
  · intro k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · change 0 < Fin.cons (α := fun _ => ℝ) (1 - ∑ i, x.1 i) x.1 0
      rw [Fin.cons_zero]
      linarith [hx.2]
    · change 0 < Fin.cons (α := fun _ => ℝ) (1 - ∑ i, x.1 i) x.1 i.succ
      rw [Fin.cons_succ]
      exact hx.1 i
  · rw [extChartAt_simplexModel]
    funext i
    rw [sum_smul_vertex]
    exact Fin.cons_succ (α := fun _ => ℝ) (1 - ∑ i, x.1 i) x.1 i
  · rw [extChartAt_simplexModel_target]
    exact sum_smul_vertex_mem t
  · rw [extChartAt_simplexModel_symm]
    rfl
  · simp

/-- The closed corner simplex of `ℝ⁴`, a compact 4-manifold with corners (a closed 4-ball), has
signature zero for the orientation of the standard basis: the cup square of a relative cocycle
vanishes on the cell, whose front face lies in the boundary. -/
theorem isSignature_simplexBasis :
    IsSignature 1 (Orientation.ofModel simplexModel simplexBasis.orientation) 0 := by
  refine isSignature_iff_sigPos_sub_sigNeg.2
    ⟨Finsupp.single simplexCell 1, 0, isFundamentalCycle_simplexCell, fun φ => ?_, ?_⟩
  · have hφ : φ.1 ∈ relativeCochains ℝ cornerSimplex ℝ (simplexModel.boundary cornerSimplex) 2 :=
      φ.2.1
    rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff] at hφ
    have hfront : φ.1 ((TopCat.toSSet.obj (TopCat.of cornerSimplex)).map
        (frontFace 2 (2 + 2)).op simplexCell) = 0 :=
      hφ _ (map_simplexCell_mem_boundary (frontFace 2 (2 + 2)) (Fin.last _) (fun j => by
        fin_cases j <;> decide))
    rw [zero_apply, Finsupp.linearCombination_single, one_smul]
    change 0 = cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1 simplexCell
    rw [cochainCup_apply, hfront]
    simp
  · rw [QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero]
    simp

/-- The closed corner simplex of `ℝ⁴` has signature zero for each of its two constant
orientations. -/
theorem isSignature_simplex (ω : _root_.Orientation ℝ (Fin 4 → ℝ) (Fin (finrank ℝ (Fin 4 → ℝ)))) :
    IsSignature 1 (Orientation.ofModel simplexModel ω) 0 := by
  rcases simplexBasis.orientation_eq_or_eq_neg ω with rfl | rfl
  · exact isSignature_simplexBasis
  · have h : IsSignature 1 (-Orientation.ofModel simplexModel simplexBasis.orientation) 0 :=
      isSignature_neg_iff.2 (by rw [neg_zero]; exact isSignature_simplexBasis)
    exact h

/-- The corner simplex is compact. -/
theorem isCompact_cornerSimplex : IsCompact cornerSimplex := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed (⋂ i, {x | 0 ≤ x i} : Set (Fin 4 → ℝ)) :=
      isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed ({x | ∑ i, x i ≤ 1} : Set (Fin 4 → ℝ)) :=
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have h3 : cornerSimplex = (⋂ i, {x | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
      ext x
      simp only [cornerSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [h3]
    exact h1.inter h2
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℝ)) (r := 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
    exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

/-- The corner simplex, a convex set, has signature zero and no other, for each of its two
constant orientations. -/
theorem isSignature_simplex_iff
    (ω : _root_.Orientation ℝ (Fin 4 → ℝ) (Fin (finrank ℝ (Fin 4 → ℝ)))) (s : ℤ) :
    IsSignature 1 (Orientation.ofModel simplexModel ω) s ↔ s = 0 := by
  constructor
  · intro h
    have : ContractibleSpace cornerSimplex :=
      convex_cornerSimplex.contractibleSpace ⟨0, fun _ => le_rfl, by simp⟩
    have : Subsingleton (singularCohomologyB ℝ cornerSimplex ℝ (2 * 1)) :=
      subsingleton_singularCohomology_of_contractibleSpace (R := ℝ) (X := cornerSimplex) (A := ℝ)
        (n := 2 * 1) (by norm_num)
    exact IsSignature.eq_zero_of_subsingleton_singularCohomology h
  · rintro rfl
    exact isSignature_simplex ω

/-- **A compact 4-manifold with boundary and its signature**, stated without auxiliary names:
the closed corner simplex `{x ∈ ℝ⁴ | x_i ≥ 0, x_0 + x_1 + x_2 + x_3 ≤ 1}` is compact, its
inclusion into `ℝ⁴` is a model with corners, and as a manifold over this model, with either of
its two constant orientations, it has signature zero and no other signature. -/
theorem exists_model_forall_isSignature_simplex_iff :
    CompactSpace {x : Fin 4 → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} ∧
      ∃ J : ModelWithCorners ℝ (Fin 4 → ℝ) {x : Fin 4 → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1},
        (∀ x, J x = x.1) ∧
          ∀ (ω : _root_.Orientation ℝ (Fin 4 → ℝ) (Fin (finrank ℝ (Fin 4 → ℝ)))) (s : ℤ),
            IsSignature 1 (Orientation.ofModel J ω) s ↔ s = 0 :=
  ⟨isCompact_iff_compactSpace.1 isCompact_cornerSimplex, simplexModel, fun _ => rfl,
    isSignature_simplex_iff⟩

end Simplex

section Torus

/-- **A closed 4-manifold and its intersection form.**  The flat torus `ℝ⁴ / ℤ⁴` with its
standard orientation has a signature, and it is that of a form which is not zero: the unit cube
cut into `24` simplices is a fundamental cycle `z`, and the intersection form `Q` for this cycle
takes every real value.  For the classes `a` and `b` of the cocycles `dx₀ ∧ dx₁` and
`dx₂ ∧ dx₃` the square of `a + s b` is `2 s`: the squares of `a` and of `b` are `0` and
`⟨a ∪ b, z⟩ = ⟨b ∪ a, z⟩ = 1`.  So the form is indefinite, with the value `2` on `a + b` and
`-2` on `a - b`; and it has as many positive as negative squares, the exchange of two
coordinates being an isometry from `Q` to `-Q`. -/
theorem exists_cupSquare_isSignature_flatTorus_four :
    ∃ (z : singularChain (FlatTorus 4) (2 * 1 + 2 * 1))
      (Q : QuadraticForm ℝ
        (relativeCohomology ℝ (FlatTorus 4) ℝ ((𝓡 4).boundary (FlatTorus 4)) (2 * 1))),
      IsFundamentalCycle (FlatTorus.orientation 4) z ∧
        (∀ φ : relativeCocycles ℝ (FlatTorus 4) ℝ ((𝓡 4).boundary (FlatTorus 4)) (2 * 1),
          Q (Submodule.Quotient.mk φ) =
            Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1) φ.1 φ.1) z) ∧
        (∀ s : ℝ, ∃ c, Q c = 2 * s) ∧ sigPos Q = sigNeg Q ∧
        IsSignature 1 (FlatTorus.orientation 4) ((sigPos Q : ℤ) - (sigNeg Q : ℤ)) := by
  obtain ⟨Q, hQ⟩ := exists_quadraticForm_of_boundary_mem (m := 2)
    (FlatTorus.isFundamentalCycle_cubeCycle 3).2.1
  refine ⟨FlatTorus.cubeCycle 4, Q, FlatTorus.isFundamentalCycle_cubeCycle 3, hQ, fun s => ?_,
    FlatTorus.sigPos_eq_sigNeg_of_cubeCycle Q hQ, isSignature_iff_sigPos_sub_sigNeg.2
      ⟨FlatTorus.cubeCycle 4, Q, FlatTorus.isFundamentalCycle_cubeCycle 3, hQ, rfl⟩⟩
  obtain ⟨φ, hφ⟩ := FlatTorus.exists_relativeCocycles_cochainCup_self_cubeCycle s
  exact ⟨Submodule.Quotient.mk φ, (hQ φ).trans hφ⟩

/-- **The signature of the 4-torus is zero**: the flat torus `ℝ⁴ / ℤ⁴` with its standard
orientation has signature `0`. -/
theorem isSignature_flatTorus_four : IsSignature 1 (FlatTorus.orientation 4) 0 := by
  obtain ⟨-, Q, -, -, -, hsig, h⟩ := exists_cupSquare_isSignature_flatTorus_four
  rwa [hsig, sub_self] at h

end Torus

section Closed

/-- Relative to the empty subset, the quadratic form with the values `⟨φ ∪ φ, z⟩` on the relative
cohomology `H^m(X, ∅; ℝ)` is isometric to the quadratic form of a bilinear form with the values
`⟨φ ∪ ψ, z⟩` on the cohomology `H^m(X; ℝ)`. -/
theorem equivalent_toQuadraticMap_of_empty {X : Type u} [TopologicalSpace X] {S : Set X}
    (hS : S = ∅) {m : ℕ} {z : singularChain X (m + m)}
    {Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S m)}
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ S m, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 φ.1) z)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X ℝ m)}
    (hβ : ∀ φ ψ : singularCocyclesB ℝ X ℝ m,
      β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 ψ.1) z) :
    QuadraticMap.Equivalent Q β.toQuadraticMap := by
  subst hS
  obtain ⟨e, he⟩ := RelativeCohomologyTest.relativeCohomology_empty_equiv ℝ X ℝ m
  refine ⟨{ e with map_app' := fun a => ?_ }⟩
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have hφ : φ.1 ∈ singularCocyclesB ℝ X ℝ m :=
    (inf_le_right : relativeCocycles ℝ X ℝ ∅ m ≤ singularCocyclesB ℝ X ℝ m) φ.2
  change β.toQuadraticMap (e (Submodule.Quotient.mk ⟨φ.1, φ.2⟩)) = Q (Submodule.Quotient.mk φ)
  rw [he φ.1 φ.2 hφ, hQ φ]
  exact (LinearMap.BilinMap.toQuadraticMap_apply β _).trans (hβ ⟨φ.1, hφ⟩ ⟨φ.1, hφ⟩)

/-- **The signature of a closed manifold is the signature of its intersection form.**  For a
closed oriented manifold `M` of dimension `4k`, the integer `s` is the signature of `M` if and
only if it is `b⁺ - b⁻` for an intersection form of `M` with real coefficients, in the sense of
`BordismB.ClosedOrientedManifold.IsCupPairing`: the largest dimension of a subspace of
`H^{2k}(M; ℝ)` on which the form is positive definite minus the largest dimension of a subspace
on which it is negative definite. -/
theorem isSignature_closed_iff {k : ℕ} (M : BordismB.ClosedOrientedManifold (2 * k + 2 * k))
    (s : ℤ) :
    IsSignature k M.orientation s ↔
      ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ (2 * k)),
        M.IsCupPairing ℝ β ∧
          s = (sigPos β.toQuadraticMap : ℤ) - (sigNeg β.toQuadraticMap : ℤ) := by
  have hS : (𝓡 (2 * k + 2 * k)).boundary M.carrier = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  rw [isSignature_iff_sigPos_sub_sigNeg]
  constructor
  · rintro ⟨z, Q, hz, hQ, rfl⟩
    obtain ⟨β, hβ⟩ := BordismB.ClosedOrientedManifold.exists_bilinForm_of_boundary_eq_zero
      (R := ℝ) hz.boundary_eq_zero
    have h := equivalent_toQuadraticMap_of_empty hS hQ hβ
    exact ⟨β, ⟨z, hz, hβ⟩, by rw [h.sigPos_eq, h.sigNeg_eq]⟩
  · rintro ⟨β, ⟨z, hz, hβ⟩, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_quadraticForm_of_boundary_mem hz.2.1
    have h := equivalent_toQuadraticMap_of_empty hS hQ hβ
    exact ⟨z, Q, hz, hQ, by rw [h.sigPos_eq, h.sigNeg_eq]⟩

end Closed

section Unique

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [T2Space W] [CompactSpace W] [BoundarylessManifold J W] {o : Orientation J W} {k : ℕ}

/-- **A closed manifold has at most one signature.**  On a compact manifold without boundary
any two fundamental cycles differ by a boundary, so that the intersection form, and with it the
signature, does not depend on the fundamental cycle. -/
theorem IsSignature.unique_of_compactSpace {s s' : ℤ} (h : IsSignature k o s)
    (h' : IsSignature k o s') : s = s' :=
  IsSignature.unique_of_homologous (fun z z' hz hz' => by
    obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
    exact ⟨w, 0, Submodule.zero_mem _, by rw [hw, sub_zero]⟩) h h'

/-- **A closed oriented manifold of dimension `4k` has exactly one signature.**  It has a
fundamental cycle, and any two fundamental cycles give the same intersection form. -/
theorem existsUnique_isSignature_of_compactSpace (hE : finrank ℝ E = 2 * k + 2 * k)
    (o : Orientation J W) : ∃! s : ℤ, IsSignature k o s := by
  obtain ⟨s, hs⟩ := exists_isSignature_iff.2 (exists_isFundamentalCycle_of_compactSpace o hE)
  exact ⟨s, hs, fun s' hs' => IsSignature.unique_of_compactSpace hs' hs⟩

/-- The flat torus `ℝ⁴ / ℤ⁴` with its standard orientation has signature `0` and no other. -/
theorem isSignature_flatTorus_four_iff (s : ℤ) :
    IsSignature 1 (FlatTorus.orientation 4) s ↔ s = 0 :=
  ⟨fun h => IsSignature.unique_of_compactSpace h isSignature_flatTorus_four,
    fun h => h ▸ isSignature_flatTorus_four⟩

end Unique

section Collared

variable {m : ℕ} {S S' : BordismB.ClosedOrientedManifold m} {k : ℕ}

/-- **A compact manifold with boundary has at most one signature**, when its boundary has a
collar.  An oriented bordism `W` of dimension `4k` is a compact oriented manifold whose boundary,
the union of its two ends, has a collar; any two fundamental cycles of `W` differ by a boundary
and a chain carried by the boundary, so that the intersection form on `H^{2k}(W, ∂W; ℝ)`, and
with it the signature, does not depend on the fundamental cycle. -/
theorem IsSignature.unique_of_bordism (W : BordismB S S') (hm : m + 1 = 2 * k + 2 * k) {s s' : ℤ}
    (h : IsSignature k W.orientation s) (h' : IsSignature k W.orientation s') : s = s' :=
  IsSignature.unique_of_homologous
    (fun _ _ hz hz' => W.exists_boundary_eq_sub_sub hm hz hz') h h'

/-- **An oriented bordism of dimension `4k` has exactly one signature.**  It has a fundamental
cycle, and any two fundamental cycles give the same intersection form relative to the
boundary. -/
theorem existsUnique_isSignature_bordism (W : BordismB S S') (hm : m + 1 = 2 * k + 2 * k) :
    ∃! s : ℤ, IsSignature k W.orientation s := by
  have hz : ∀ n, m + 1 = n →
      ∃ z : singularChain W.carrier n, IsFundamentalCycle W.orientation z := by
    rintro n rfl
    exact W.exists_isFundamentalCycle
  obtain ⟨s, hs⟩ := exists_isSignature_iff.2 (hz _ hm)
  exact ⟨s, hs, fun s' hs' => IsSignature.unique_of_bordism W hm hs' hs⟩

/-- The cylinder over a closed oriented 3-manifold `M`, a compact oriented 4-manifold whose
boundary is two copies of `M`, has exactly one signature. -/
theorem existsUnique_isSignature_cylinder (M : BordismB.ClosedOrientedManifold 3) :
    ∃! s : ℤ, IsSignature 1 (BordismB.cylinder M).orientation s :=
  existsUnique_isSignature_bordism (BordismB.cylinder M) rfl

end Collared

section Quadric

open Manifold3

/-- **A nonzero signature in dimension four.**  A compact 4-manifold `W` bounded by real
projective three-space embeds onto the disc bundle `|b| ≤ 1/8` of the affine quadric
`z₁² + z₂² + z₃² = 1`, the disc bundle of the tangent bundle of the sphere, and carries the
complex orientation.  The zero section has self-intersection `-2`, so with this orientation the
signature is `-1` and no other, and with the opposite one it is `1`. -/
theorem exists_isSignature_quadricDiscBundle :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup,
          orientation := -projectiveOrientation })
      (j : W.carrier → Quadric.Space),
      Function.Injective j ∧
        Set.range j = Set.ofPred (fun x : Quadric.Space =>
          x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64) ∧
        (∀ w : W.carrier, W.orientation.PreservesAt Quadric.Space.orientation j w) ∧
        (∀ t, IsSignature 1 W.orientation t ↔ t = -1) ∧
        ∀ t, IsSignature 1 (-W.orientation) t ↔ t = 1 := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  have hs := Quadric.isSignature W j hj hinj hr ho hint
  have key : ∀ t, IsSignature 1 W.orientation t ↔ t = -1 := fun t =>
    ⟨fun h => IsSignature.unique_of_bordism W (m := 3) (by norm_num) h hs, fun h => h ▸ hs⟩
  refine ⟨W, j, hinj, hr, ho, key, fun t => ?_⟩
  rw [isSignature_neg_iff, key, neg_eq_iff_eq_neg, neg_neg]

end Quadric

end SignatureTest

end Manifold
