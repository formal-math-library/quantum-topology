/-
The interface of the pieces of the infinite rank argument.
-/
import Canon.Knot.Solvable
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.TopologicalFour.InfiniteRank.Base.CircleSignature
import Canon.TopManifold.RhoInvariant
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Basic

/-!
# Chains and towers of solutions

An iterated infection by a base knot has a solution that contains, one inside the other, solutions
for the knots of the lower levels; a connected sum of such knots has a solution that contains one
such chain for each summand.  Only the embeddings, the curve infected at each level, the homology
of the zero surgeries with cyclic coefficients and the form of the innermost piece are kept.

## Main definitions

* `FarTopology.Rank.IsPiece e`: a solution sitting in a bigger one.
* `FarTopology.Rank.Generates μ`: a loop that generates the abelianised fundamental group.
* `FarTopology.Rank.HasCyclicRootModule M α`: the Alexander module is cyclic on `α` with
  annihilator `(t - 1 + t⁻¹)²`.
* `FarTopology.Rank.IsBase m i z`, `FarTopology.Rank.IsChain m n i z`: a chain of height `n`.
* `FarTopology.Rank.IsTower n w s i z`: chains side by side, with their signs.

This file contains helper definitions only.
-/

open CategoryTheory AlgebraicTopology Simplicial Opposite GroupRing TopologicalFour.InfiniteRank
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.Rank

/-- The polynomial `t - 1 + t⁻¹`, whose roots are the primitive sixth roots of unity. -/
def rootElement : MonoidAlgebra ℂ (Multiplicative ℤ) :=
  MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 - 1 +
    MonoidAlgebra.single (Multiplicative.ofAdd (-1)) 1

/-- The class of a loop in the fundamental group at its point over `1`. -/
def loopClass {M : Type} [TopologicalSpace M] (α : C(Circle, M)) : FundamentalGroup M (α 1) :=
  FundamentalGroup.circleClass α

/-- The loop `μ` generates the abelianised fundamental group of the path connected space `M`:
a homomorphism to an abelian group that kills it is trivial. -/
def Generates {M : Type} [TopologicalSpace M] (μ : C(Circle, M)) : Prop :=
  PathConnectedSpace M ∧ ∀ (A : Type) [CommGroup A] (χ : FundamentalGroup M (μ 1) →* A),
    χ (loopClass μ) = 1 → χ = 1

/-- The map `e` is trivial on first homology: every homomorphism of the fundamental group of the
target to an abelian group is trivial on the image. -/
def KillsAbelian {P W : Type} [TopologicalSpace P] [TopologicalSpace W] (e : C(P, W)) : Prop :=
  ∀ (p : P) (A : Type) [CommGroup A] (χ : FundamentalGroup W (e p) →* A),
    χ.comp (FundamentalGroup.map e p) = 1

/-- The Alexander module of `M` over `ℂ`, for a degree that is one on a generator, is cyclic on
the class of `α` with annihilator `(t - 1 + t⁻¹)²`, said through crossed homomorphisms: all are
determined on the kernel of the degree by their value at `α`, which `(t - 1 + t⁻¹)²` kills, and
one takes the value `1` in the quotient. -/
def HasCyclicRootModule (M : Type) [TopologicalSpace M] (α : C(Circle, M)) : Prop :=
  ∃ d : FundamentalGroup M (α 1) →* Multiplicative ℤ, Function.Surjective d ∧
    d (loopClass α) = 1 ∧
    (∀ (A : Type) [AddCommGroup A] [Module (MonoidAlgebra ℂ (Multiplicative ℤ)) A]
      (c : FundamentalGroup M (α 1) → A),
      (∀ g h, c (g * h) = c g + MonoidAlgebra.single (d g) (1 : ℂ) • c h) →
        (rootElement * rootElement) • c (loopClass α) = 0 ∧
          (c (loopClass α) = 0 → ∀ g, d g = 1 → c g = 0)) ∧
    ∃ c : FundamentalGroup M (α 1) →
        MonoidAlgebra ℂ (Multiplicative ℤ) ⧸ Ideal.span {rootElement * rootElement},
      (∀ g h, c (g * h) = c g + MonoidAlgebra.single (d g) (1 : ℂ) • c h) ∧
        c (loopClass α) = 1

/-- The map `e` puts the manifold `P` in `W` as a piece: a closed embedding that is open on the
interior and sends it into the interior. -/
def IsPiece {P W : Type} [TopologicalSpace P] [TopologicalSpace W] (e : C(P, W)) : Prop :=
  Topology.IsClosedEmbedding e ∧ Set.MapsTo e (boundary 4 P)ᶜ (boundary 4 W)ᶜ ∧
    Topology.IsOpenEmbedding ((boundary 4 P)ᶜ.domRestrict e)

/-- The chains `z'` of the piece and `z` of `W` agree with the sign `s` on the interior of the
piece: they differ by a boundary and a chain off it. -/
def Agrees {P W : Type} [TopologicalSpace P] [TopologicalSpace W] (e : C(P, W)) (s : ℤ)
    (z' : singularChain P 4) (z : singularChain W 4) : Prop :=
  ∃ (u : singularChain W 4) (w : singularChain W 5),
    u ∈ singularChainsIn W (e '' (boundary 4 P)ᶜ)ᶜ 4 ∧
      z = s • Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom e)).app (op ⦋4⦌)) z' + u +
        singularChainBoundary W 5 w

/-- The boundary map `i` exhibits `W` as a `(0)`-solution of second Betti number two whose
intersection form over the infinite cyclic group is that of the base knot with parameter `m`. -/
def IsBase (m : ℕ) {M W : Type} [TopologicalSpace M] [TopologicalSpace W] (i : C(M, W))
    (z : singularChain W 4) : Prop :=
  TopManifold.IsSolution 0 i ∧ IsRelativeFundamentalCycle z ∧
    Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 ∧
    ∃ (μ : C(Circle, M)) (ψ : FundamentalGroup W (i (μ 1)) →* Multiplicative ℤ)
      (a : singularCochain W (Multiplicative ℤ) 1),
      Generates μ ∧ ψ (FundamentalGroup.map i (μ 1) (loopClass μ)) = Multiplicative.ofAdd 1 ∧
      IsGroupCocycle a ∧ InducesHom a (i (μ 1)) ψ ∧
      ∃ φ : Fin 2 → singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2,
        (∀ k, φ k ∈ equivariantCocycles a (boundary 4 W)) ∧
          Matrix.of (fun k l => equivariantPairing a z (φ k) (φ l)) =
            baseForm m (Multiplicative.ofAdd (1 : ℤ))

/-- The boundary map `i` exhibits `W` as a chain of height `n` over a base piece with parameter
`m`: above the base each solution has the curve `α` on its boundary, which is freely homotopic to
a generator of the boundary of the piece inside it, and that piece is trivial on first homology.
The chains of the pieces agree with sign one, so the base fixes the orientation of the chain. -/
def IsChain (m n : ℕ) {M W : Type} [TopologicalSpace M] [TopologicalSpace W] (i : C(M, W))
    (z : singularChain W 4) : Prop :=
  match n with
  | 0 => IsBase m i z
  | n + 1 => TopManifold.IsSolution (2 * (n + 1)) i ∧
      IsRelativeFundamentalCycle z ∧
      Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 ∧
      ∃ α : C(Circle, M), HasCyclicRootModule M α ∧
        ∃ (M' P : Type) (_ : TopologicalSpace M') (_ : TopologicalSpace P) (i' : C(M', P))
          (z' : singularChain P 4) (e : C(P, W)) (μ : C(Circle, M')),
          IsChain m n i' z' ∧ IsPiece e ∧ KillsAbelian e ∧ Generates μ ∧
            Agrees e 1 z' z ∧ (i.comp α).Homotopic ((e.comp i').comp μ)

/-- The boundary map `i` exhibits `W` as a tower of height `n`: chains of height `n` with the
parameters `w x`, disjoint and in `W` with the signs `s x`, which carry its second homology and
each of which carries its first. -/
def IsTower (n : ℕ) {N : ℕ} (w : Fin N → ℕ) (s : Fin N → ℤ) {M W : Type} [TopologicalSpace M]
    [TopologicalSpace W] (i : C(M, W)) (z : singularChain W 4) : Prop :=
  TopManifold.IsSolution (2 * n) i ∧ IsRelativeFundamentalCycle z ∧
    Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * N ∧
    ∃ (M' P : Fin N → Type) (_ : ∀ x, TopologicalSpace (M' x))
      (_ : ∀ x, TopologicalSpace (P x)) (i' : ∀ x, C(M' x, P x))
      (z' : ∀ x, singularChain (P x) 4) (e : ∀ x, C(P x, W)) (μ : ∀ x, C(Circle, M' x)),
      (∀ x, IsChain (w x) n (i' x) (z' x) ∧ IsPiece (e x) ∧ Generates (μ x) ∧
        Agrees (e x) (s x) (z' x) z ∧ Generates (((e x).comp (i' x)).comp (μ x))) ∧
      ∀ x y, x ≠ y → Disjoint (Set.range (e x)) (e y '' (boundary 4 (P y))ᶜ)

end FarTopology.Rank

end
