/-
Decompositions into patterned pieces from a tower of cuts.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.BallEuler
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.Manifold3.Pattern.Decomposition
import Canon.Lemmas.Manifold3.Pattern.SpherePattern
import Canon.Bridge.Proofs.Manifold3.Pattern.Stage
import Canon.Manifold3.BoundaryTori
import Mathlib.GroupTheory.Finiteness
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Piece

/-!
# The decomposition along a hierarchy

The decomposition wanted by the assembly of hyperbolisation is the induction over a tower of cuts:
the manifold starts as a stage without faces, a stage is cut into a tree of pieces whose children
are again stages, and a stage on a ball is a pattern on a sphere, realised by planes.

## Main results

* `Manifold3.Pattern.HasCutTower.decomposes`: the induction.
* `Manifold3.exists_decomposes_of_steps`: the decomposition from the tower and the steps.
-/

open TopManifold
open scoped Manifold ContDiff

open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

noncomputable section

namespace Manifold3

namespace Pattern

/-- A stage can be cut: an atoroidal tree of pieces with all children again stages. -/
def CutStep : Prop :=
  ∀ (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [T2Space X'] [CompactSpace X'] (m : Marking X) (m' : Marking X'),
    IsTopologicalManifold 3 X → Canon.IsOrientableManifold 3 X → IsIrreducible X →
    Cut m m' → ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
    ∀ (G : Type) [Group G] (F : Type) [MulAction G F] (D : SimpleGraph F) (st : Stage m p G D),
    ∃ (hD : CoxeterExtension.IsInvariant G D) (V K N : Type) (_ : MulAction G V)
      (_ : MulAction G K) (_ : MulAction G N) (𝒯 : TreeOfPieces G D st.sign V K N),
      𝒯.IsAtoroidal hD ∧
      ∀ v, ∃ (x : X') (W' : Type) (_ : TopologicalSpace W') (p' : W' → connectedComponent x),
        Canon.IsUniversalCover p' ∧ ∃ st' : Stage (m'.restrict (connectedComponent x)) p'
          (MulAction.stabilizer G v) (𝒯.childGraph v), st'.sign = 𝒯.childSign v

/-- **The induction over a tower of cuts.** -/
theorem HasCutTower.decomposes (hcut : CutStep)
    {X : Type} [TopologicalSpace X] {m : Marking X} (h : HasCutTower X m) :
    ∀ (W : Type) [TopologicalSpace W] (p : W → X), Canon.IsUniversalCover p →
      ∀ (G : Type) [Group G] (F : Type) [MulAction G F] (D : SimpleGraph F)
        (st : Stage m p G D), Decomposes G F D st.sign := by
  induction h with
  | ball e hcusp hsides hconn hoff =>
    intro W _ p hp G _ F _ D st
    have heuler := st.patternEuler_eq_two hp e hcusp hsides hconn hoff
    obtain ⟨_, _, hS, hcon, a, b, c, d, h⟩ := st.ball_pattern hp e hconn hoff
    obtain ⟨τ, hτ, -⟩ := st.sign_oriented
    exact .base (nonempty_realisation_of_spherePattern hS hcon heuler h ⟨τ, hτ⟩)
  | cut hX hor hi c _ ih =>
    intro W _ p hp G _ F _ D st
    obtain ⟨hD, V, K, N, _, _, _, 𝒯, hat, hchild⟩ :=
      hcut _ _ _ _ hX hor hi c W p hp G F D st
    refine .cut hD 𝒯 hat fun v => ?_
    obtain ⟨x, W', _, p', hp', st', hst'⟩ := hchild v
    exact hst' ▸ ih x W' p' hp' _ _ _ st'

end Pattern

/-- **Decomposition.**  The manifolds of the hyperbolisation theorem that have three boundary tori
or whose classes have kernels that are not finitely generated decompose into patterned pieces,
given a tower of cuts that starts with a stage and the step along one cut. -/
theorem exists_decomposes_of_steps
    (htower : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N →
      ((∃ (k : ℕ) (_ : BoundaryTori N k), 3 ≤ k) ∨
        ∀ φ : FundamentalGroup N x →* Multiplicative ℤ, Function.Surjective φ → ¬ φ.ker.FG) →
      ∃ m : Pattern.Marking N, m.cusp = TopManifold.boundary 3 N ∧ m.sides = ∅ ∧
        Pattern.HasCutTower N m)
    (htop : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N →
      ∀ m : Pattern.Marking N, m.cusp = TopManifold.boundary 3 N → m.sides = ∅ →
      ∃ (F : Type) (_ : MulAction (FundamentalGroup N x) F) (D : SimpleGraph F) (W : Type)
        (_ : TopologicalSpace W) (p : W → N), Canon.IsUniversalCover p ∧
          Nonempty (Pattern.Stage m p (FundamentalGroup N x) D))
    (hcut : Pattern.CutStep)
    (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
    [ConnectedSpace N] (hor : Manifold.IsOrientableB (𝓡∂ 3) N) (hirr : IsIrreducible N)
    (htori : HasToroidalBoundary N) (hne : (TopManifold.boundary 3 N).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 N)) (x : N)
    (hperiph : ∀ H : Subgroup (FundamentalGroup N x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K)
    (hvb : ¬ IsVirtuallyBoundary N)
    (hcase : (∃ (k : ℕ) (_ : BoundaryTori N k), 3 ≤ k) ∨
      ∀ φ : FundamentalGroup N x →* Multiplicative ℤ, Function.Surjective φ → ¬ φ.ker.FG) :
    ∃ (F : Type) (_ : MulAction (FundamentalGroup N x) F) (D : SimpleGraph F)
      (σ : F → F → F → SignType), Pattern.Decomposes (FundamentalGroup N x) F D σ := by
  obtain ⟨m, hm, hs, hT⟩ := htower N hor hirr htori hne hinj x hperiph hvb hcase
  obtain ⟨F, inst, D, W, _, p, hp, ⟨st⟩⟩ :=
    htop N hor hirr htori hne hinj x hperiph hvb m hm hs
  exact ⟨F, inst, D, st.sign, hT.decomposes hcut W p hp _ F D st⟩

end Manifold3

end
