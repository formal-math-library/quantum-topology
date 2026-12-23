import Canon.Manifold.LinkingForm
import Canon.Manifold.FundamentalCycle.Sanity
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Manifold3.ProjectiveLinking
import Canon.Lemmas.Manifold3.LensLinking
import Canon.Lemmas.AlgebraicTopology.BocksteinReduction
import Canon.Lemmas.SingularCohomology.Torsion

/-!
# Tests for the linking form

The relation `Manifold.IsLinkingValue` is tested as follows.

* Domain: it holds only on closed manifolds and between torsion classes, and only on manifolds
  of odd dimension `2k + 1`, for classes of degree `k`; so a surface has no linking values in
  any degree, and neither has the real line.
* The formula `λ(y, z) = ⟨δ⁻¹(a), z⟩` for `y = a ∩ [M]`: a linking value is a Kronecker pairing
  with `z` of a Bockstein preimage of `a`, and each such pairing is a linking value.
* The value does not depend on the choices: it is the pairing `⟨δ⁻¹(a), z⟩` for every
  fundamental cycle, every cochain representing a class `a` with `a ∩ [M] = y` and every
  Bockstein preimage.  So the relation is single-valued: `λ(y, z)` has at most one value.
* Existence: if the classes of the integral cochains `α` and `α'` are torsion, `n α = δ β` with
  `n > 0`, then `β / n` is a Bockstein preimage, and the form has a value on the cap products of
  `α` and `α'` with a fundamental cycle: the value of `(β / n) ⌣ α'` on it, modulo `ℤ`.
* Symmetry: `λ(z, y) = (-1) ^ (k + 1) λ(y, z)`; the form is symmetric on 3-manifolds.
* Bilinearity: `λ(y, z + z') = λ(y, z) + λ(y, z')` and `λ(y + y', z) = λ(y, z) + λ(y', z)`; a
  linking value is killed by every integer that kills `y` or `z`, and `λ(y, 0) = λ(0, z) = 0`;
  if `q` is a value `λ(y, z)`, then `ab q` is a value `λ(a y, b z)`.
* Orientation: reversing the orientation changes the sign of the linking values, and
  `λ(-y, -z) = λ(y, z)`.
* Naturality: an orientation-preserving diffeomorphism `ψ : M → M'` carries the linking form of
  `M` to that of `M'`, `λ(ψ_* y, ψ_* z) = λ(y, z)`; so the form is invariant under the
  orientation-preserving diffeomorphisms of `M`.
* Values: `λ(0, 0) = 0` on every closed manifold with a fundamental cycle; the linking form of
  the 3-sphere is zero; on real projective three-space, whose first homology group has two
  elements, the linking value of the non-zero class with itself is `1/2` and no other element
  of `ℚ/ℤ`, so the form is nonsingular there; on the lens space `L(4, 1)`, the quotient of the
  unit quaternions by the powers of `i` with the orientation coming from the sphere, the linking
  value of a class `g` of order four with itself is `1/4`, and not `3/4`: this fixes the sign of
  the form.  So `λ(a g, b g) = ab/4`, and the form of `L(4, 1)` is nonsingular.
-/

namespace Manifold.LinkingFormSanity

open scoped Manifold
open CategoryTheory AlgebraicTopology

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The linking form is defined on torsion classes only. -/
theorem mem_torsion_of_isLinkingValue (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) :
    y ∈ AddCommGroup.torsion _ ∧ z ∈ AddCommGroup.torsion _ :=
  ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- The linking form is defined on closed manifolds only: a manifold with a linking value is
compact and has no boundary. -/
theorem compactSpace_and_boundarylessManifold_of_isLinkingValue (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) :
    CompactSpace M ∧ BoundarylessManifold I M :=
  ⟨h.2.1, h.2.2.1⟩

/-- The real line, a manifold of dimension `2 * 0 + 1` that is not closed, has no linking
values, whatever the orientation. -/
theorem not_isLinkingValue_real (o : Orientation 𝓘(ℝ, ℝ) ℝ) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℝ))
    (q : AddCircle (1 : ℚ)) : ¬ IsLinkingValue o y z q :=
  fun h => not_compactSpace_iff.mpr inferInstance h.2.1

/-- Classes of degree `k` have linking values only on manifolds of dimension `2k + 1`. -/
theorem finrank_eq_of_isLinkingValue (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) :
    Module.finrank ℝ E = 2 * k + 1 := by
  obtain ⟨-, -, -, -, -, μ, α, α', γ, γ', c, c', hμ, -⟩ := h
  have h1 := hμ.1
  omega

/-- A manifold of even dimension has no linking values: on a surface, for instance, the relation
never holds. -/
theorem not_isLinkingValue_of_even (o : Orientation I M) (hE : Even (Module.finrank ℝ E)) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) : ¬ IsLinkingValue o y z q := by
  intro h
  have h1 := finrank_eq_of_isLinkingValue o y z q h
  rw [h1] at hE
  exact Nat.not_even_bit1 k hE

/-- The formula `λ(y, z) = ⟨δ⁻¹(a), z⟩`.  A linking value `λ(y, z)` is the Kronecker pairing with
`z` of the class of a cocycle `b` with values in `ℚ/ℤ`, where `b` is the reduction modulo `ℤ` of
a rational cochain `γ` whose coboundary is an integral cochain `α`, and the cap product of `α`
with a fundamental cycle `μ` is a cycle representing `y`. -/
theorem exists_kronecker_of_isLinkingValue (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) :
    ∃ (μ : singularChain M (k + (k + 1))) (α : singularCochain M ℤ (k + 1))
      (γ : singularCochain M ℚ k) (b : singularCocyclesB ℤ M (AddCircle (1 : ℚ)) k)
      (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).cycles k),
      IsFundamentalCycle o μ ∧
        (∀ σ, singularCoboundary ℤ M ℚ k γ σ = (α σ : ℚ)) ∧
        (∀ σ, (b : singularCochain M (AddCircle (1 : ℚ)) k) σ = ((γ σ : ℚ) : AddCircle (1 : ℚ))) ∧
        (∀ φ : singularCochain M ℤ k,
          singularChainEval ℤ k φ
              (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
                (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).iCycles k).hom c) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ) ∧
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c = y ∧
        q = singularCohomologyB.kronecker ℤ M (AddCircle (1 : ℚ)) k (Submodule.Quotient.mk b) z := by
  obtain ⟨-, -, -, -, -, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', rfl, rfl⟩ := h
  obtain ⟨b, hb⟩ := exists_singularCocycles_eq_coe α γ hγ
  refine ⟨μ, α, γ, b, c, hμ, hγ, fun σ => congrFun hb σ, hc, hcy, ?_⟩
  rw [singularCohomologyB.kronecker_mk_homologyπ,
    singularChainEval_eq_linearCombination_cochainCup α' μ _ hc' _, hb]

/-- The formula `λ(a ∩ [M], a' ∩ [M]) = ⟨δ⁻¹(a), a' ∩ [M]⟩`.  Let `μ` be a fundamental cycle of a
closed manifold of dimension `2k + 1`, let the integral cochains `α` and `α'` be the coboundaries
of the rational cochains `γ` and `γ'`, let the cocycle `b` be the reduction of `γ` modulo `ℤ`,
and let the cycles `c` and `c'` be the cap products `α ∩ μ` and `α' ∩ μ`.  If the classes of `c`
and `c'` are torsion, the Kronecker pairing of the class of `b` with the class of `c'` is a
linking value of the class of `c` with the class of `c'`. -/
theorem isLinkingValue_kronecker (o : Orientation I M) {k : ℕ} [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] (μ : singularChain M (k + (k + 1))) (hμ : IsFundamentalCycle o μ)
    (α α' : singularCochain M ℤ (k + 1)) (γ γ' : singularCochain M ℚ k)
    (b : singularCocyclesB ℤ M (AddCircle (1 : ℚ)) k)
    (c c' : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).cycles k)
    (hγ : ∀ σ, singularCoboundary ℤ M ℚ k γ σ = (α σ : ℚ))
    (hγ' : ∀ σ, singularCoboundary ℤ M ℚ k γ' σ = (α' σ : ℚ))
    (hb : ∀ σ, (b : singularCochain M (AddCircle (1 : ℚ)) k) σ = ((γ σ : ℚ) : AddCircle (1 : ℚ)))
    (hc : ∀ φ : singularCochain M ℤ k,
      singularChainEval ℤ k φ
          (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).iCycles k).hom c) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ)
    (hc' : ∀ φ : singularCochain M ℤ k,
      singularChainEval ℤ k φ
          (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).iCycles k).hom c') =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α') μ)
    (hy : IsOfFinAddOrder
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c))
    (hz : IsOfFinAddOrder
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c')) :
    IsLinkingValue o
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c)
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c')
      (singularCohomologyB.kronecker ℤ M (AddCircle (1 : ℚ)) k (Submodule.Quotient.mk b)
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c')) := by
  refine ⟨inferInstance, inferInstance, inferInstance, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ,
    hγ', hc, rfl, hc', rfl, ?_⟩
  have hb' : (b : singularCochain M (AddCircle (1 : ℚ)) k) =
      fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)) := funext hb
  rw [singularCohomologyB.kronecker_mk_homologyπ,
    singularChainEval_eq_linearCombination_cochainCup α' μ _ hc' _, hb']

/-- A linking value `λ(y, z)` is killed by every integer that kills `z`: if `n • z = 0`, then
`n • λ(y, z) = 0` in `ℚ/ℤ`, so that `λ(y, z)` is the class of a fraction with denominator `n`. -/
theorem nsmul_eq_zero_of_isLinkingValue (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) (n : ℕ) (hn : n • z = 0) :
    n • q = 0 := by
  obtain ⟨μ, α, γ, b, c, -, -, -, -, -, rfl⟩ := exists_kronecker_of_isLinkingValue o y z q h
  rw [← map_nsmul, hn, map_zero]

/-- The linking value of any class with the zero class is zero. -/
theorem eq_zero_of_isLinkingValue_zero (o : Orientation I M) {k : ℕ}
    (y : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y 0 q) : q = 0 := by
  have h1 := nsmul_eq_zero_of_isLinkingValue o y 0 q h 1 (by simp)
  simpa using h1

/-- The sign `(-1) ^ (k + 1)` squares to one. -/
theorem neg_one_pow_zsmul_zsmul (k : ℕ) (x : AddCircle (1 : ℚ)) :
    (-1 : ℤ) ^ (k + 1) • ((-1 : ℤ) ^ (k + 1) • x) = x := by
  rw [smul_smul, ← mul_pow]
  simp

/-- **Symmetry.**  The linking form is symmetric up to the sign `(-1) ^ (k + 1)`: if `q` is a
value `λ(y, z)`, then `(-1) ^ (k + 1) q` is a value `λ(z, y)`.  So the form is symmetric on
manifolds of dimension `4l - 1`, as on 3-manifolds, and skew-symmetric in dimension `4l + 1`. -/
theorem isLinkingValue_symm (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) :
    IsLinkingValue o z y ((-1 : ℤ) ^ (k + 1) • q) := by
  obtain ⟨h1, h2, h3, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', hcz, rfl⟩ := h
  have := h3
  obtain ⟨b, hb⟩ := exists_singularCocycles_eq_coe α γ hγ
  obtain ⟨b', hb'⟩ := exists_singularCocycles_eq_coe α' γ' hγ'
  refine ⟨h1, h2, h3, hz, hy, μ, α', α, γ', γ, c', c, hμ, hγ', hγ, hc', hcz, hc, hcy, ?_⟩
  rw [← hb, ← hb']
  exact (linearCombination_cochainCup_symm μ hμ.boundary_eq_zero α α' γ γ' b b' hγ hγ'
    (fun σ => congrFun hb σ) (fun σ => congrFun hb' σ)).symm

/-- Symmetry on 3-manifolds: for classes of degree `1` the linking form is symmetric. -/
theorem isLinkingValue_comm (o : Orientation I M)
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) : IsLinkingValue o y z q ↔ IsLinkingValue o z y q := by
  have key : ∀ (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (q : AddCircle (1 : ℚ)),
      IsLinkingValue o y z q → IsLinkingValue o z y q := fun y z q h => by
    simpa using isLinkingValue_symm o y z q h
  exact ⟨key y z q, key z y q⟩

/-- A linking value `λ(y, z)` is killed by every integer that kills `y`. -/
theorem nsmul_eq_zero_of_isLinkingValue_left (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) (n : ℕ) (hn : n • y = 0) :
    n • q = 0 := by
  have h1 := nsmul_eq_zero_of_isLinkingValue o z y _ (isLinkingValue_symm o y z q h) n hn
  rw [smul_comm] at h1
  have h2 := congrArg (fun x => (-1 : ℤ) ^ (k + 1) • x) h1
  simpa [neg_one_pow_zsmul_zsmul] using h2

/-- The linking value of the zero class with any class is zero. -/
theorem eq_zero_of_isLinkingValue_zero_left (o : Orientation I M) {k : ℕ}
    (z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o 0 z q) : q = 0 := by
  have h1 := nsmul_eq_zero_of_isLinkingValue_left o 0 z q h 1 (by simp)
  simpa using h1

/-- Example. On a closed manifold of dimension `2k + 1` with a fundamental cycle `μ`, the number
`0` is a value `λ(0, 0)` of the linking form of the zero class of degree `k` with itself. -/
theorem isLinkingValue_zero (o : Orientation I M) {k : ℕ} [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] (μ : singularChain M (k + (k + 1))) (hμ : IsFundamentalCycle o μ) :
    IsLinkingValue o
      (0 : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) 0 0 :=
  ⟨inferInstance, inferInstance, inferInstance, zero_mem _, zero_mem _, μ, 0, 0, 0, 0, 0, 0, hμ,
    fun σ => by simp, fun σ => by simp, fun φ => by simp, map_zero _, fun φ => by simp,
    map_zero _, by simp⟩

/-- Property. Reversing the orientation changes the sign of the linking form: if `q` is a value
`λ(y, z)` for the orientation `o`, then `-q` is a value `λ(y, z)` for the opposite orientation
`-o`. -/
theorem isLinkingValue_neg (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) : IsLinkingValue (-o) y z (-q) := by
  obtain ⟨h1, h2, h3, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', hcz, rfl⟩ := h
  have hcap : ∀ (α : singularCochain M ℤ (k + 1)) (φ : singularCochain M ℤ k),
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (-α)) (-μ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ := by
    intro α φ
    have h4 : cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (-α) =
        -cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α := map_neg _ _
    rw [h4, map_neg, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp [Finsupp.sum]
  refine ⟨h1, h2, h3, hy, hz, -μ, -α, -α', -γ, -γ', c, c',
    hμ.neg_of_toFun_eq_neg (o' := -o) (fun x => rfl), fun σ => ?_, fun σ => ?_, fun φ => ?_,
    hcy, fun φ => ?_, hcz, ?_⟩
  · rw [map_neg, Pi.neg_apply, hγ σ, Pi.neg_apply, Int.cast_neg]
  · rw [map_neg, Pi.neg_apply, hγ' σ, Pi.neg_apply, Int.cast_neg]
  · rw [hc φ, hcap]
  · rw [hc' φ, hcap]
  · have h5 : (fun σ => (((-γ) σ : ℚ) : AddCircle (1 : ℚ))) =
        -(fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) := by
      funext σ
      rw [Pi.neg_apply, Pi.neg_apply, AddCircle.coe_neg]
    have h6 : cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (-(fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)))) (-α') =
        cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) α' := by
      rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    rw [h5, h6, map_neg]

/-- Property. The linking form takes the same value on opposite classes: if `q` is a value
`λ(y, z)`, then `q` is a value `λ(-y, -z)`. -/
theorem isLinkingValue_neg_neg (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) : IsLinkingValue o (-y) (-z) q := by
  obtain ⟨h1, h2, h3, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', hcz, rfl⟩ := h
  have hcap : ∀ (α : singularCochain M ℤ (k + 1)) (φ : singularCochain M ℤ k),
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (-α)) μ =
        -Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ := by
    intro α φ
    have h4 : cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (-α) =
        -cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α := map_neg _ _
    rw [h4, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp [Finsupp.sum]
  refine ⟨h1, h2, h3, neg_mem hy, neg_mem hz, μ, -α, -α', -γ, -γ', -c, -c', hμ, fun σ => ?_,
    fun σ => ?_, fun φ => ?_, ?_, fun φ => ?_, ?_, ?_⟩
  · rw [map_neg, Pi.neg_apply, hγ σ, Pi.neg_apply, Int.cast_neg]
  · rw [map_neg, Pi.neg_apply, hγ' σ, Pi.neg_apply, Int.cast_neg]
  · rw [map_neg, map_neg, hc φ, hcap]
  · exact (map_neg _ _).trans (congrArg Neg.neg hcy)
  · rw [map_neg, map_neg, hc' φ, hcap]
  · exact (map_neg _ _).trans (congrArg Neg.neg hcz)
  · have h5 : (fun σ => (((-γ) σ : ℚ) : AddCircle (1 : ℚ))) =
        -(fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) := by
      funext σ
      rw [Pi.neg_apply, Pi.neg_apply, AddCircle.coe_neg]
    have h6 : cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (-(fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)))) (-α') =
        cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) α' := by
      rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    rw [h5, h6]

/-- Property. The linking form is bilinear on multiples: if `q` is a value `λ(y, z)`, then
`(a * b) • q` is a value `λ(a • y, b • z)`, for all natural numbers `a` and `b`. -/
theorem isLinkingValue_nsmul_nsmul (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (a b : ℕ) (h : IsLinkingValue o y z q) :
    IsLinkingValue o (a • y) (b • z) ((a * b) • q) := by
  obtain ⟨h1, h2, h3, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', hcz, rfl⟩ := h
  have hlc : ∀ {A : Type} [AddCommGroup A] (n : ℕ)
      (ξ : singularCochain M A (k + (k + 1))),
      Finsupp.linearCombination ℤ (n • ξ) μ = n • Finsupp.linearCombination ℤ ξ μ := by
    intro A _ n ξ
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Pi.smul_apply, smul_comm]
  have hcap : ∀ (n : ℕ) (α : singularCochain M ℤ (k + 1)) (φ : singularCochain M ℤ k),
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (n • α)) μ =
        n • Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ := by
    intro n α φ
    have h4 : cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (n • α) =
        n • cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α := map_nsmul _ _ _
    rw [h4, hlc]
  refine ⟨h1, h2, h3, nsmul_mem hy a, nsmul_mem hz b, μ, a • α, b • α', a • γ, b • γ', a • c,
    b • c', hμ, fun σ => ?_, fun σ => ?_, fun φ => ?_, ?_, fun φ => ?_, ?_, ?_⟩
  · rw [map_nsmul, Pi.smul_apply, hγ σ, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rfl
  · rw [map_nsmul, Pi.smul_apply, hγ' σ, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rfl
  · rw [map_nsmul, map_nsmul, hc φ, hcap]
  · exact (map_nsmul _ _ _).trans (congrArg (fun x => a • x) hcy)
  · rw [map_nsmul, map_nsmul, hc' φ, hcap]
  · exact (map_nsmul _ _ _).trans (congrArg (fun x => b • x) hcz)
  · have h5 : (fun σ => ((((a • γ) σ : ℚ)) : AddCircle (1 : ℚ))) =
        a • (fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) := by
      funext σ
      rw [Pi.smul_apply, Pi.smul_apply, AddCircle.coe_nsmul]
    have h6 : cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (a • (fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)))) (b • α') =
        (a * b) • cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) α' := by
      rw [map_nsmul, map_nsmul, LinearMap.smul_apply, smul_smul, mul_comm]
    rw [h5, h6, hlc]

/-- Existence. A torsion class has a Bockstein preimage, so the linking form has a value on the
cap products of torsion classes with a fundamental cycle.  Let `α` and `α'` be integral cochains
of degree `k + 1` such that `n • α` and `n' • α'` are the coboundaries of integral cochains `β`
and `β'`, for some `n, n' > 0`, and let `c` and `c'` be the cap products of `α` and `α'` with a
fundamental cycle `μ`.  Then the value on `μ` of the cup product of `β / n` modulo `ℤ` with `α'`
is a linking value of the classes of `c` and `c'`: the rational cochain `β / n` has coboundary
`α`. -/
theorem isLinkingValue_of_singularCoboundary_eq_nsmul (o : Orientation I M) {k : ℕ}
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    (μ : singularChain M (k + (k + 1))) (hμ : IsFundamentalCycle o μ)
    (α α' : singularCochain M ℤ (k + 1)) (β β' : singularCochain M ℤ k) (n n' : ℕ)
    (hn : 0 < n) (hn' : 0 < n')
    (hβ : singularCoboundary ℤ M ℤ k β = n • α) (hβ' : singularCoboundary ℤ M ℤ k β' = n' • α')
    (c c' : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).cycles k)
    (hc : ∀ φ : singularCochain M ℤ k,
      singularChainEval ℤ k φ
          (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).iCycles k).hom c) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ)
    (hc' : ∀ φ : singularCochain M ℤ k,
      singularChainEval ℤ k φ
          (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).iCycles k).hom c') =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α') μ) :
    IsLinkingValue o
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c)
      (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c')
      (Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (fun σ => (((β σ : ℚ) / n : ℚ) : AddCircle (1 : ℚ))) α') μ) := by
  have hγ : ∀ (β : singularCochain M ℤ k) (α : singularCochain M ℤ (k + 1)) (n : ℕ), 0 < n →
      singularCoboundary ℤ M ℤ k β = n • α →
      ∀ σ, singularCoboundary ℤ M ℚ k (fun τ => (β τ : ℚ) / n) σ = (α σ : ℚ) := by
    intro β α n hn hβ σ
    have h1 := congrFun (singularCoboundary_comp_addMonoidHom (X := M) ℤ
      ((AddMonoidHom.mulRight ((n : ℚ)⁻¹)).comp (Int.castAddHom ℚ)) k β) σ
    have h2 : (fun τ => ((AddMonoidHom.mulRight ((n : ℚ)⁻¹)).comp (Int.castAddHom ℚ)) (β τ)) =
        fun τ => (β τ : ℚ) / n := by
      funext τ
      simp [div_eq_mul_inv]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [h2, hβ] at h1
    rw [h1]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom,
      AddMonoidHom.mulRight_apply, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    field_simp
  have hμ0 : singularChainBoundary M (k + (k + 1)) μ = 0 := hμ.singularChainBoundary_eq_zero
  exact ⟨inferInstance, inferInstance, inferInstance,
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn,
      nsmul_homologyπ_eq_zero_of_singularCoboundary_eq_nsmul μ hμ0 α β n hβ c hc⟩,
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n', hn',
      nsmul_homologyπ_eq_zero_of_singularCoboundary_eq_nsmul μ hμ0 α' β' n' hβ' c' hc'⟩,
    μ, α, α', fun τ => (β τ : ℚ) / n, fun τ => (β' τ : ℚ) / n', c, c', hμ, hγ β α n hn hβ,
    hγ β' α' n' hn' hβ', hc, rfl, hc', rfl, rfl⟩

end General

section Unique

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **The value does not depend on the choices.**  Let `q` be a linking value `λ(y, z)`.  For
every fundamental cycle `μ`, every integral cochain `α` whose cap product with `μ` is a cycle `c`
representing `y`, every rational cochain `γ` with `δγ = α` and its reduction `b` modulo `ℤ`, the
value `q` is the Kronecker pairing of the class of `b` with `z`: `λ(y, z) = ⟨δ⁻¹(a), z⟩` for every
class `a` with `a ∩ [M] = y` and every choice of `δ⁻¹(a)`. -/
theorem eq_kronecker_of_isLinkingValue (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q)
    (μ : singularChain M (k + (k + 1))) (α : singularCochain M ℤ (k + 1))
    (γ : singularCochain M ℚ k) (b : singularCocyclesB ℤ M (AddCircle (1 : ℚ)) k)
    (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).cycles k)
    (hμ : IsFundamentalCycle o μ)
    (hγ : ∀ σ, singularCoboundary ℤ M ℚ k γ σ = (α σ : ℚ))
    (hb : ∀ σ, (b : singularCochain M (AddCircle (1 : ℚ)) k) σ = ((γ σ : ℚ) : AddCircle (1 : ℚ)))
    (hc : ∀ φ : singularCochain M ℤ k,
      singularChainEval ℤ k φ
          (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).iCycles k).hom c) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ)
    (hcy : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).homologyπ k).hom c = y) :
    q = singularCohomologyB.kronecker ℤ M (AddCircle (1 : ℚ)) k (Submodule.Quotient.mk b) z := by
  obtain ⟨h1, h2, h3, -, -, μ₁, α₁, α₁', γ₁, γ₁', c₁, c₁', hμ₁, hγ₁, hγ₁', hc₁, hcy₁, hc₁', rfl,
    rfl⟩ := h
  have := h1
  have := h2
  have := h3
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hμ.1]; omega)
  obtain ⟨b₁, hb₁⟩ := exists_singularCocycles_eq_coe α₁ γ₁ hγ₁
  obtain ⟨b₁', hb₁'⟩ := exists_singularCocycles_eq_coe α₁' γ₁' hγ₁'
  obtain ⟨w, hw⟩ := hμ.exists_singularChainBoundary_eq_sub hμ₁
  have hα₁' := mem_singularCocycles_of_singularCoboundary_eq α₁' γ₁' hγ₁'
  -- the pairing with `z` as a cup product on `μ₁`, then on `μ`
  have s1 := singularChainEval_eq_linearCombination_cochainCup α₁' μ₁ _ hc₁'
    (b : singularCochain M (AddCircle (1 : ℚ)) k)
  have s2 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (b : singularCochain M (AddCircle (1 : ℚ)) k) α₁') μ =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (b : singularCochain M (AddCircle (1 : ℚ)) k) α₁') μ₁ :=
    linearCombination_eq_of_singularChainBoundary_eq_sub
      (cochainCup_mem_singularCocycles _ b.2 hα₁') w hw
  -- symmetry on `μ` and on `μ₁`
  have s3 := linearCombination_cochainCup_symm μ hμ.boundary_eq_zero α α₁' γ γ₁' b b₁' hγ hγ₁' hb
    (fun σ => congrFun hb₁' σ)
  have s5 := linearCombination_cochainCup_symm μ₁ hμ₁.boundary_eq_zero α₁ α₁' γ₁ γ₁' b₁ b₁' hγ₁
    hγ₁' (fun σ => congrFun hb₁ σ) (fun σ => congrFun hb₁' σ)
  -- both cap products represent `y`
  have e1 := singularChainEval_eq_linearCombination_cochainCup α μ _ hc
    (b₁' : singularCochain M (AddCircle (1 : ℚ)) k)
  have e2 := singularChainEval_eq_linearCombination_cochainCup α₁ μ₁ _ hc₁
    (b₁' : singularCochain M (AddCircle (1 : ℚ)) k)
  have s4 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (b₁' : singularCochain M (AddCircle (1 : ℚ)) k) α) μ =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (b₁' : singularCochain M (AddCircle (1 : ℚ)) k) α₁) μ₁ := by
    rw [← e1, ← e2, ← singularCohomologyB.kronecker_mk_homologyπ,
      ← singularCohomologyB.kronecker_mk_homologyπ, hcy, hcy₁]
  rw [singularCohomologyB.kronecker_mk_homologyπ, s1, ← s2, ← hb₁]
  have h4 := congrArg (fun x => (-1 : ℤ) ^ (k + 1) • x) (s3.symm.trans (s4.trans s5))
  simp only [neg_one_pow_zsmul_zsmul] at h4
  exact h4.symm

/-- **Single-valuedness.**  The linking form has at most one value at each pair of classes: two
linking values `λ(y, z)` are equal. -/
theorem isLinkingValue_unique (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))
    (q q' : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) (h' : IsLinkingValue o y z q') :
    q = q' := by
  obtain ⟨μ, α, γ, b, c, hμ, hγ, hb, hc, hcy, rfl⟩ := exists_kronecker_of_isLinkingValue o y z q' h'
  exact eq_kronecker_of_isLinkingValue o y z q h μ α γ b c hμ hγ hb hc hcy

/-- **Additivity in the second variable**: `λ(y, z + z') = λ(y, z) + λ(y, z')`. -/
theorem isLinkingValue_add_right (o : Orientation I M) {k : ℕ}
    (y z z' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))
    (q q' q'' : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) (h' : IsLinkingValue o y z' q')
    (h'' : IsLinkingValue o y (z + z') q'') : q'' = q + q' := by
  obtain ⟨μ, α, γ, b, c, hμ, hγ, hb, hc, hcy, rfl⟩ := exists_kronecker_of_isLinkingValue o y z q h
  rw [eq_kronecker_of_isLinkingValue o y z' q' h' μ α γ b c hμ hγ hb hc hcy,
    eq_kronecker_of_isLinkingValue o y (z + z') q'' h'' μ α γ b c hμ hγ hb hc hcy, map_add]

/-- **Additivity in the first variable**: `λ(y + y', z) = λ(y, z) + λ(y', z)`. -/
theorem isLinkingValue_add_left (o : Orientation I M) {k : ℕ}
    (y y' z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))
    (q q' q'' : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) (h' : IsLinkingValue o y' z q')
    (h'' : IsLinkingValue o (y + y') z q'') : q'' = q + q' := by
  have h1 := isLinkingValue_add_right o z y y' _ _ _ (isLinkingValue_symm o y z q h)
    (isLinkingValue_symm o y' z q' h') (isLinkingValue_symm o (y + y') z q'' h'')
  have h2 := congrArg (fun x => (-1 : ℤ) ^ (k + 1) • x) h1
  simpa [smul_add, neg_one_pow_zsmul_zsmul] using h2

end Unique

section Maps

open scoped ContDiff
open Opposite Simplicial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I ∞ M] [IsManifold I ∞ M']

/-- Property. The linking form is natural under orientation-preserving diffeomorphisms: if `q`
is a value `λ(y, z)` on `M` and `ψ : M → M'` is a diffeomorphism that carries the orientation of
`M` to that of `M'`, then `q` is a value `λ(ψ_* y, ψ_* z)` on `M'`.  In particular the linking
form of `M` is invariant under the orientation-preserving diffeomorphisms of `M`. -/
theorem isLinkingValue_map_diffeomorph {o : Orientation I M} {o' : Orientation I M'} {k : ℕ}
    (ψ : M ≃ₘ^∞⟮I, I⟯ M') (hψ : o.Preserves o' ψ)
    (y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o y z q) :
    IsLinkingValue o'
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨ψ, ψ.continuous⟩)).hom y)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨ψ, ψ.continuous⟩)).hom z) q := by
  obtain ⟨h1, h2, h3, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', hcz, rfl⟩ := h
  set f : C(M, M') := ⟨ψ, ψ.continuous⟩ with hf
  set g : C(M', M) := ⟨ψ.symm, ψ.symm.continuous⟩ with hg
  have hgf : g.comp f = ContinuousMap.id M := by
    ext x
    exact ψ.symm_apply_apply x
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- pulling back along `ψ⁻¹` and then along `ψ` gives the cochain back
  have hback : ∀ (A : Type) [AddCommGroup A] [Module ℤ A] (n : ℕ) (θ : singularCochain M A n),
      singularCochainMap ℤ A n f (singularCochainMap ℤ A n g θ) = θ := by
    intro A _ _ n θ
    have h4 := congrArg (fun L => L θ) (singularCochainMap_comp ℤ A n g f)
    simp only [LinearMap.comp_apply] at h4
    rw [← h4, hgf, singularCochainMap_id]
    rfl
  -- the pairing of a pulled back cochain with a chain
  have hpush : ∀ (A : Type) [AddCommGroup A] [Module ℤ A] (n : ℕ) (θ : singularCochain M' A n)
      (w : singularChain M n),
      Finsupp.linearCombination ℤ θ (singularChainPush n f w) =
        Finsupp.linearCombination ℤ (singularCochainMap ℤ A n f θ) w := by
    intro A _ _ n θ w
    rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    rfl
  -- the cup product of pulled back cochains
  have hcup : ∀ (θ : singularCochain M' ℤ k) (β : singularCochain M' ℤ (k + 1)),
      singularCochainMap ℤ ℤ (k + (k + 1)) f (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) θ β) =
        cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) (singularCochainMap ℤ ℤ k f θ)
          (singularCochainMap ℤ ℤ (k + 1) f β) := by
    intro θ β
    funext s
    exact (cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom f)) (LinearMap.mul ℤ ℤ) k
      (k + 1) θ β s).symm
  have hcup' : ∀ (θ : singularCochain M' (AddCircle (1 : ℚ)) k)
      (β : singularCochain M' ℤ (k + 1)),
      singularCochainMap ℤ (AddCircle (1 : ℚ)) (k + (k + 1)) f
          (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1) θ β) =
        cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (singularCochainMap ℤ (AddCircle (1 : ℚ)) k f θ)
          (singularCochainMap ℤ ℤ (k + 1) f β) := by
    intro θ β
    funext s
    exact (cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom f))
      (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1) θ β s).symm
  have hcap : ∀ (α : singularCochain M ℤ (k + 1))
      (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).cycles k),
      (∀ φ : singularCochain M ℤ k,
        singularChainEval ℤ k φ
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).iCycles k).hom c) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ) →
      ∀ φ : singularCochain M' ℤ k,
        singularChainEval ℤ k φ
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M')).iCycles k).hom
                ((HomologicalComplex.cyclesMap
                  (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
                    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k).hom c)) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ
            (singularCochainMap ℤ ℤ (k + 1) g α)) (singularChainPush (k + (k + 1)) f μ) := by
    intro α c hc φ
    have h5 : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M')).iCycles k).hom
            ((HomologicalComplex.cyclesMap
              (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k).hom c) =
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).f k).hom
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).iCycles k).hom c) :=
      congrArg (fun F => F.hom c) (HomologicalComplex.cyclesMap_i
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k)
    rw [h5, ← singularChainEval_singularCochainMap, hc, hpush, hcup, hback]
  refine ⟨ψ.toHomeomorph.t2Space, ψ.toHomeomorph.compactSpace, ⟨fun x' => ?_⟩, ?_, ?_,
    singularChainPush (k + (k + 1)) f μ, singularCochainMap ℤ ℤ (k + 1) g α,
    singularCochainMap ℤ ℤ (k + 1) g α', singularCochainMap ℤ ℚ k g γ,
    singularCochainMap ℤ ℚ k g γ',
    (HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k).hom c,
    (HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k).hom c',
    hμ.push_diffeomorph ψ hψ, fun σ => ?_, fun σ => ?_, hcap α c hc, ?_, hcap α' c' hc', ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := ψ.surjective x'
    exact ((ψ.isLocalDiffeomorph x).isInteriorPoint_iff h0).1 (h3.isInteriorPoint' x)
  · exact AddMonoidHom.isOfFinAddOrder (LinearMap.toAddMonoidHom _) hy
  · exact AddMonoidHom.isOfFinAddOrder (LinearMap.toAddMonoidHom _) hz
  · rw [← singularCochainMap_singularCoboundary, singularCochainMap_apply, hγ,
      singularCochainMap_apply]
  · rw [← singularCochainMap_singularCoboundary, singularCochainMap_apply, hγ',
      singularCochainMap_apply]
  · rw [← hcy]
    exact (congrArg (fun F => F.hom c) (HomologicalComplex.homologyπ_naturality
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k)).symm
  · rw [← hcz]
    exact (congrArg (fun F => F.hom c') (HomologicalComplex.homologyπ_naturality
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) k)).symm
  · have h6 : singularCochainMap ℤ (AddCircle (1 : ℚ)) k f
        (fun σ => ((singularCochainMap ℤ ℚ k g γ σ : ℚ) : AddCircle (1 : ℚ))) =
        fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)) := by
      funext σ
      exact congrArg (fun r : ℚ => (r : AddCircle (1 : ℚ))) (congrFun (hback ℚ k γ) σ)
    rw [hpush, hcup', hback, h6]

/-- Property. An orientation-preserving diffeomorphism `ψ : M → M'` carries the linking form of
`M` to that of `M'`: the elements of `ℚ/ℤ` that are values `λ(ψ_* y, ψ_* z)` on `M'` are the
values `λ(y, z)` on `M`. -/
theorem isLinkingValue_map_diffeomorph_iff {o : Orientation I M} {o' : Orientation I M'} {k : ℕ}
    (ψ : M ≃ₘ^∞⟮I, I⟯ M') (hψ : o.Preserves o' ψ)
    (y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) :
    IsLinkingValue o'
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨ψ, ψ.continuous⟩)).hom y)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨ψ, ψ.continuous⟩)).hom z) q ↔
      IsLinkingValue o y z q := by
  refine ⟨fun h => ?_, isLinkingValue_map_diffeomorph ψ hψ y z q⟩
  have hback : ∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩)).hom
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨ψ, ψ.continuous⟩)).hom y) = y := by
    intro y
    have h1 : TopCat.ofHom (⟨ψ, ψ.continuous⟩ : C(M, M')) ≫
        TopCat.ofHom (⟨ψ.symm, ψ.symm.continuous⟩ : C(M', M)) = 𝟙 (TopCat.of M) := by
      ext x
      exact ψ.symm_apply_apply x
    have h2 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (⟨ψ, ψ.continuous⟩ : C(M, M'))) ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (⟨ψ.symm, ψ.symm.continuous⟩ : C(M', M))) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, h1, CategoryTheory.Functor.map_id]
    exact congrArg (fun F => F.hom y) h2
  have h' := isLinkingValue_map_diffeomorph ψ.symm hψ.diffeomorph_symm _ _ q h
  rwa [hback y, hback z] at h'

end Maps

/-- Value. The linking form of the 3-sphere with its standard orientation is zero: the first
homology group of the sphere is trivial, and an element `q` of `ℚ/ℤ` is a linking value of two
classes of degree `1` exactly when `q = 0`. -/
theorem isLinkingValue_sphere_iff
    (y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (q : AddCircle (1 : ℚ)) :
    IsLinkingValue (sphereOrientation 3) y z q ↔ q = 0 := by
  have hS : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    Manifold3.isIntegralHomologySphere_sphere.2.2.2.2.2
  have hy : y = 0 := Subsingleton.elim _ _
  have hz : z = 0 := Subsingleton.elim _ _
  subst hy hz
  constructor
  · exact eq_zero_of_isLinkingValue_zero _ _ _
  · rintro rfl
    exact isLinkingValue_zero (k := 1) _ _ (isFundamentalCycle_sphereTriangulation 3)

section Projective

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Value. Real projective three-space is the quotient of the unit quaternions by `±1`, with the
orientation coming from the sphere; its first homology group has two elements.  The linking
form of the non-zero class `g` with itself is `1/2`: an element `q` of `ℚ/ℤ` is a linking value
`λ(g, g)` exactly when `q` is the class of `1/2`. -/
theorem isLinkingValue_projective_iff
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))
    (hg : g ≠ 0) (q : AddCircle (1 : ℚ)) :
    IsLinkingValue projectiveOrientation g g q ↔ q = ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  have hfin := finite_homology_one_projective
  have huniq := (Nat.card_eq_two_iff' (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))).1 card_homology_one_projective
  constructor
  · intro h
    have := h.2.2.1
    obtain ⟨μ, α, γ, b, c, hμ, hγ, hb, hc, hcg, hq⟩ :=
      exists_kronecker_of_isLinkingValue _ _ _ _ h
    have h2g : 2 • g = 0 := by
      have h := card_nsmul_eq_zero' (x := g)
      rwa [card_homology_one_projective] at h
    refine AddCircle.eq_coe_inv_two_of_two_nsmul_eq_zero ?_ ?_
    · intro hq0
      apply hg
      rw [← hcg]
      refine homologyπ_eq_zero_of_kronecker_eq_zero μ hμ.boundary_eq_zero α γ b c hγ hb hc
        fun z => ?_
      by_cases hz : z = 0
      · rw [hz, map_zero]
      · rw [huniq.unique hz hg, ← hq, hq0]
    · rw [hq, ← map_nsmul, h2g, map_zero]
  · rintro rfl
    obtain ⟨c, hc, hq⟩ := exists_cycles_kronecker_halfSignCocycle
    have hc0 : (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.signSubgroup))).homologyπ 1).hom c :
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (SphereQuotient Quaternion.signSubgroup))) ≠ 0 := by
      intro h0
      apply AddCircle.coe_inv_two_ne_zero
      rw [← hq, h0]
      exact map_zero _
    have hcg := huniq.unique hc0 hg
    have : BoundarylessManifold (𝓡 3) (SphereQuotient Quaternion.signSubgroup) :=
      SphereQuotient.boundarylessManifold _
    have hfo : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.signSubgroup)), IsOfFinAddOrder x :=
      fun x => isOfFinAddOrder_of_finite x
    have key := isLinkingValue_kronecker projectiveOrientation (projectiveChain stdVec)
      isFundamentalCycle_projectiveChain signCup signCup halfSignCochain halfSignCochain
      halfSignCocycle c c singularCoboundary_halfSignCochain singularCoboundary_halfSignCochain
      (fun σ => rfl) hc hc (hfo _) (hfo _)
    rwa [hq, hcg] at key

/-- Example. Real projective three-space has a non-zero class `g` in its first homology group,
and `1/2` is a linking value `λ(g, g)`. -/
theorem exists_isLinkingValue_projective :
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.signSubgroup)),
      g ≠ 0 ∧ IsLinkingValue projectiveOrientation g g ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨g, hg, -⟩ := (Nat.card_eq_two_iff' (0 : ((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))).1 card_homology_one_projective
  exact ⟨g, hg, (isLinkingValue_projective_iff g hg _).2 rfl⟩

/-- Property. The linking form of real projective three-space is nonsingular: every non-zero
class `y` of its first homology group has a non-zero linking value `λ(y, z)` with some class
`z`. -/
theorem exists_isLinkingValue_ne_zero_projective
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))
    (hy : y ≠ 0) :
    ∃ (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))) (q : AddCircle (1 : ℚ)),
      IsLinkingValue projectiveOrientation y z q ∧ q ≠ 0 :=
  ⟨y, _, (isLinkingValue_projective_iff y hy _).2 rfl, AddCircle.coe_inv_two_ne_zero⟩

end Projective

section Lens

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Value. The lens space `L(4, 1)` is the quotient of the unit quaternions by the subgroup
`{1, i, -1, -i}`, with the orientation coming from the sphere; its first homology group is cyclic
of order four.  The linking form of a class `g` of order four, one with `2 g ≠ 0`, with itself is
`1/4`: an element `q` of `ℚ/ℤ` is a linking value `λ(g, g)` exactly when `q` is the class of
`1/4`.  In particular `3/4 = -1/4` is not a linking value: the sign of the linking form is
fixed by the orientation. -/
theorem isLinkingValue_lens_iff
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)))
    (hg : 2 • g ≠ 0) (q : AddCircle (1 : ℚ)) :
    IsLinkingValue (SphereQuotient.orientation Quaternion.quarterSubgroup) g g q ↔
      q = ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  have hfin := SphereQuotient.finite_homology_one Quaternion.quarterSubgroup
  have : BoundarylessManifold (𝓡 3) (SphereQuotient Quaternion.quarterSubgroup) :=
    SphereQuotient.boundarylessManifold _
  obtain ⟨c, hc, hord⟩ := exists_cycles_capChain_quarterCarry
  have hfo : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)), IsOfFinAddOrder x :=
    fun x => isOfFinAddOrder_of_finite x
  have key : IsLinkingValue (SphereQuotient.orientation Quaternion.quarterSubgroup)
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))).homologyπ 1).hom c)
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))).homologyπ 1).hom c)
      ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) :=
    ⟨inferInstance, inferInstance, inferInstance, hfo _, hfo _, lensChain stdVec, quarterCarry,
      quarterCarry, quarterCochain, quarterCochain, c, c, isFundamentalCycle_lensChain,
      singularCoboundary_quarterCochain, singularCoboundary_quarterCochain, hc, rfl, hc, rfl,
      linearCombination_cochainCup_quarterCochain_quarterCarry.symm⟩
  have keyg : IsLinkingValue (SphereQuotient.orientation Quaternion.quarterSubgroup) g g
      ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
    rcases eq_or_eq_neg_of_natCard_le_four card_homology_one_lens_le hord hg with rfl | rfl
    · exact key
    · exact isLinkingValue_neg_neg _ _ _ _ key
  exact ⟨fun h => isLinkingValue_unique _ _ _ _ _ h keyg, fun h => h ▸ keyg⟩

/-- Example. The lens space `L(4, 1)` has a class `g` of order four in its first homology group,
and `1/4` is a linking value `λ(g, g)`. -/
theorem exists_isLinkingValue_lens :
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)),
      2 • g ≠ 0 ∧ IsLinkingValue (SphereQuotient.orientation Quaternion.quarterSubgroup) g g
        ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨c, -, hord⟩ := exists_cycles_capChain_quarterCarry
  exact ⟨_, hord 2 (by norm_num) (by norm_num),
    (isLinkingValue_lens_iff _ (hord 2 (by norm_num) (by norm_num)) _).2 rfl⟩

/-- Value. The linking form of the lens space `L(4, 1)` on the multiples of a class `g` of order
four: `λ(a g, b g) = ab/4` for all natural numbers `a` and `b`, and no other element of `ℚ/ℤ`
is a linking value of `a g` and `b g`. -/
theorem isLinkingValue_lens_nsmul_iff
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)))
    (hg : 2 • g ≠ 0) (a b : ℕ) (q : AddCircle (1 : ℚ)) :
    IsLinkingValue (SphereQuotient.orientation Quaternion.quarterSubgroup) (a • g) (b • g) q ↔
      q = (a * b) • ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  have key := isLinkingValue_nsmul_nsmul _ g g _ a b ((isLinkingValue_lens_iff g hg _).2 rfl)
  exact ⟨fun h => isLinkingValue_unique _ _ _ _ _ h key, fun h => h ▸ key⟩

/-- Property. The linking form of the lens space `L(4, 1)` is nonsingular: every non-zero class
`y` of its first homology group has a non-zero linking value `λ(y, z)` with some class `z`. -/
theorem exists_isLinkingValue_ne_zero_lens
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)))
    (hy : y ≠ 0) :
    ∃ (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))) (q : AddCircle (1 : ℚ)),
      IsLinkingValue (SphereQuotient.orientation Quaternion.quarterSubgroup) y z q ∧ q ≠ 0 := by
  have hfin := SphereQuotient.finite_homology_one Quaternion.quarterSubgroup
  obtain ⟨c, -, hord⟩ := exists_cycles_capChain_quarterCarry
  obtain ⟨a, ha4, rfl⟩ := exists_nsmul_eq_of_natCard_le_four card_homology_one_lens_le hord y
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at hy
      exact absurd (zero_nsmul _) hy
    · exact h
  exact ⟨_, _, (isLinkingValue_lens_nsmul_iff _ (hord 2 (by norm_num) (by norm_num)) a 1 _).2 rfl,
    AddCircle.nsmul_coe_inv_four_ne_zero (by omega) (by omega)⟩

end Lens

end Manifold.LinkingFormSanity
