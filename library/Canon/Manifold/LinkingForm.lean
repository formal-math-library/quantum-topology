/-
The linking form of a closed oriented manifold of odd dimension.
-/
import Canon.Manifold.FundamentalCycle
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The linking form

Let `M` be a closed oriented manifold of dimension `2k + 1`.  The torsion subgroup of `H_k(M; ℤ)`
carries a bilinear form with values in `ℚ/ℤ`, the linking form `λ_M`; for a closed oriented
3-manifold it is a form on the torsion subgroup of `H_1(M; ℤ)`.

In cohomological terms the form is built from standard maps.  Poincaré duality identifies
`H^{k+1}(M; ℤ)` with `H_k(M; ℤ)` by the cap product `a ↦ a ∩ [M]` with the fundamental class.
The short exact sequence `0 → ℤ → ℚ → ℚ/ℤ → 0` of coefficients gives the Bockstein homomorphism
`δ : H^k(M; ℚ/ℤ) → H^{k+1}(M; ℤ)`, whose image is the torsion subgroup: the class of a cocycle
with values in `ℚ/ℤ` is sent to the class of the coboundary of a rational cochain that lifts it.
The multiplication `ℚ/ℤ × ℤ → ℚ/ℤ` gives a cup product of classes with values in `ℚ/ℤ` with
integral classes.  Then, for classes `a` and `a'` in the image of `δ`,

`λ_M(a ∩ [M], a' ∩ [M]) = ⟨δ⁻¹(a) ∪ a', [M]⟩`,

where `δ⁻¹(a)` is any class with `δ(δ⁻¹(a)) = a`.

That every torsion class of `H_k(M; ℤ)` is such a cap product is a theorem, so the form is stated
as a relation between two homology classes and an element of `ℚ/ℤ`.  Homology is Mathlib's
singular homology, and `ℚ/ℤ` is Mathlib's `AddCircle (1 : ℚ)`.

## Main definition

* `Manifold.IsLinkingValue o y z q`: the element `q` of `ℚ/ℤ` is the value `λ_M(y, z)` of the
  linking form of the manifold with orientation `o` on the torsion classes `y` and `z`.
-/

open scoped Manifold
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The element `q` of `ℚ/ℤ` is the value `λ_M(y, z)` of the **linking form** of the manifold `M`
of dimension `2k + 1` with orientation `o`, on the classes `y` and `z` in the torsion subgroup of
`H_k(M; ℤ)`.  In full, `M` is closed (Hausdorff, compact, without boundary), `y` and `z` are
torsion classes, and there are

* a fundamental cycle `μ` of `M`, a singular `(2k + 1)`-chain representing `[M]`;
* integral singular `(k + 1)`-cochains `α` and `α'`, the coboundaries of rational singular
  `k`-cochains `γ` and `γ'`: their classes `a` and `a'` are in the image of the Bockstein
  homomorphism, and `γ` modulo `ℤ` represents a `δ⁻¹(a)`;
* singular `k`-cycles `c` and `c'` representing `y` and `z` which are the cap products `α ∩ μ`
  and `α' ∩ μ`: every integral `k`-cochain `φ` takes on them the values of `φ ∪ α` and
  `φ ∪ α'` on `μ`;

such that `q` is the value on `μ` of the cup product of the reduction of `γ` modulo `ℤ` with
`α'`, formed with the multiplication `ℚ/ℤ × ℤ → ℚ/ℤ`.

So `y = a ∩ [M]`, `z = a' ∩ [M]` and `q = ⟨δ⁻¹(a) ∪ a', [M]⟩`.  For a 3-manifold, `k = 1`:
the linking form on the torsion of `H_1(M; ℤ)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.88.
See more: Ranicki, Algebraic and Geometric Surgery
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.89.
See more: Conway, Friedl, Herrmann, Linking forms revisited, arXiv:1708.03754, §2.2
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.84.
See more: Conway, Friedl, Herrmann, Linking forms revisited, arXiv:1708.03754, §2.2
Convention: the usual pairing `(a, b) ↦ ⟨δ⁻¹(a) ∪ b, μ⟩` on the torsion of `H^{k+1}(M; ℤ)`, `μ` the fundamental class, carried to `H_k(M; ℤ)` by Poincaré duality `a ↦ a ∩ μ`; a relation, as that every torsion class is such a cap product is a theorem; never true if `M` is not closed. -/
def IsLinkingValue (o : Orientation I M) {k : ℕ}
    (y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (q : AddCircle (1 : ℚ)) : Prop :=
  T2Space M ∧ CompactSpace M ∧ BoundarylessManifold I M ∧
    y ∈ AddCommGroup.torsion _ ∧ z ∈ AddCommGroup.torsion _ ∧
    ∃ (μ : singularChain M (k + (k + 1))) (α α' : singularCochain M ℤ (k + 1))
      (γ γ' : singularCochain M ℚ k)
      (c c' : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).cycles k),
      IsFundamentalCycle o μ ∧
        (∀ σ, singularCoboundary ℤ M ℚ k γ σ = (α σ : ℚ)) ∧
        (∀ σ, singularCoboundary ℤ M ℚ k γ' σ = (α' σ : ℚ)) ∧
        (∀ φ : singularCochain M ℤ k,
          singularChainEval ℤ k φ
              (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
                (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).iCycles k).hom c) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ) ∧
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c = y ∧
        (∀ φ : singularCochain M ℤ k,
          singularChainEval ℤ k φ
              (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
                (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).iCycles k).hom c') =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α') μ) ∧
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).homologyπ k).hom c' = z ∧
        q = Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
            (fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) α') μ

end Manifold
