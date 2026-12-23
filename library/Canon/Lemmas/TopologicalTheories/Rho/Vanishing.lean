/-
The reduced signature of a manifold bounded by the boundary of one with zero signatures.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Additivity
import Canon.Lemmas.TopologicalTheories.Rho.Rank
import Canon.Lemmas.TopologicalTheories.Rho.TrivialSystem
import Canon.Lemmas.TopologicalFour.LTwoSignature.LocalDuality
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Vanishing of reduced signatures

Let `W` have twisted and ordinary signature zero and let `V` have the same boundary `M` and induce
the same homomorphism on it.  If the signatures of closed manifolds agree over `Γ` and over the
trivial group, then the reduced signature of `V` is zero, by gluing and additivity.

## Main definitions

* `FarTopology.Rho.HasClosedSignatures Γ`: closed four-manifolds have equal signatures.

## Main results

* `FarTopology.Rho.reducedSignature_eq_zero`: the vanishing.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Function Topology SingularSimplex
open GroupRing TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho

/-- Cocycles inducing one homomorphism on the fundamental group agree on loops. -/
theorem apply_ofPath_eq_of_inducesHom {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ]
    {a a' : singularCochain X Γ 1} {x : X} {φ : FundamentalGroup X x →* Γ}
    (h : InducesHom a x φ) (h' : InducesHom a' x φ) (γ : Path x x) :
    a (ofPath γ) = a' (ofPath γ) := by
  rw [← pathSimplex_eq_ofPath, h γ, h' γ]

/-- On every closed four-manifold the twisted signature of a locally generating cycle over `Γ` is
the one over the trivial group. -/
def HasClosedSignatures (Γ : Type) [Group Γ] : Prop :=
  ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T2Space X → SecondCountableTopology X →
    (∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source) →
    ∀ (a : singularCochain X Γ 1) (z : singularChain X 4), IsGroupCocycle a →
      IsLocallyGenerating z → ∃ s, HasPairingSignature (cocyclePairing a z ∅) s ∧
        HasPairingSignature (cocyclePairing (fun _ => (1 : Γ)) z ∅) s

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}
  {S : Set X} {z b : singularChain X 4}

/-- The pairing is hermitian on relative cocycles. -/
theorem cocyclePairing_symm (ha : IsGroupCocycle a)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) (x y : equivariantCocycles a S) :
    cocyclePairing a z S x y = adjointElement (cocyclePairing a z S y x) :=
  equivariantPairing_symm ha hz x.2 y.2

/-- A chain in the subspace does not change the pairing of relative cocycles. -/
theorem cocyclePairing_sub_chain (hb : b ∈ singularChainsIn X S 4) :
    cocyclePairing a (z - b) S = cocyclePairing a z S := by
  funext x y
  have h := cupValue_eq_zero_of_left (a := a) (q := 2) hb x.2.1 y.1
  rw [cupValue_apply] at h
  simp only [cocyclePairing, equivariantPairing_eq_cupValue, cupValue_apply, map_sub]
  rw [h, sub_zero]

/-- A chain with boundary in the subspace up to a boundary has boundary in it. -/
theorem boundary_mem_of_eq {M : Type} [TopologicalSpace M] {i : C(M, X)} {zM : singularChain M 3}
    (hS : range i = S) (hb : b ∈ singularChainsIn X S 4)
    (h : singularChainBoundary X 4 z =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋3⦌)) zM +
        singularChainBoundary X 4 b) :
    singularChainBoundary X 4 z ∈ singularChainsIn X S 3 := by
  rw [h]
  refine Submodule.add_mem _ ?_ (singularChainBoundary_mem_singularChainsIn (n := 4) hb)
  exact singularChainPush_mem_singularChainsIn_of_forall 3 i (fun m => hS ▸ mem_range_self m) zM

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

/-- The reduced signature gives the signatures of the pairings. -/
theorem exists_of_isReducedSignature [CompactSpace X] (hX : IsTopologicalManifold 4 X)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X (boundary 4 X) 3) {r : ℝ}
    (hr : IsReducedSignature a z r) :
    ∃ s s₀, HasPairingSignature (cocyclePairing a z (boundary 4 X)) s ∧
      HasPairingSignature (cocyclePairing (fun _ => (1 : Γ)) z (boundary 4 X)) s₀ ∧
        r = s - s₀ := by
  have := hX.t2Space
  have := hX.1
  let _ := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨s, s₀, hs, hs₀, rfl⟩ := hr
  have := uniqueProds_of_isPolyTorsionFreeAbelian hs₀.1
  have h1 : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ => (1 : Γ) := fun _ =>
    one_mul 1
  exact ⟨s, s₀, (isEquivariantL2Signature_iff hX hΓ ha hz (cocyclePairing_symm ha hz)).1 hs,
    hasPairingSignature_trivial (cocyclePairing_symm h1 hz)
      ((isEquivariantL2Signature_iff hX hs₀.1 (fun _ => rfl) hz
        (cocyclePairing_symm (fun _ => rfl) hz)).1 hs₀), rfl⟩

variable {M V W : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  [CompactSpace V] [CompactSpace W] [PathConnectedSpace M]

/-- **Vanishing.**  Over a group with equal closed signatures, a manifold glued to one with zero
signatures along the same homomorphism has reduced signature zero. -/
theorem reducedSignature_eq_zero (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    (hclosed : HasClosedSignatures Γ) {iV : C(M, V)} {iW : C(M, W)}
    (hV : IsTopologicalManifold 4 V) (hW : IsTopologicalManifold 4 W) (hiV : IsEmbedding iV)
    (hiW : IsEmbedding iW) (hbV : range iV = boundary 4 V) (hbW : range iW = boundary 4 W)
    {zM : singularChain M 3} {zV bV : singularChain V 4} {zW bW : singularChain W 4}
    (hbV' : bV ∈ singularChainsIn V (boundary 4 V) 4)
    (hbW' : bW ∈ singularChainsIn W (boundary 4 W) 4)
    (hzV : singularChainBoundary V 4 zV =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iV)).app (op ⦋3⦌)) zM +
        singularChainBoundary V 4 bV)
    (hzW : singularChainBoundary W 4 zW =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iW)).app (op ⦋3⦌)) zM +
        singularChainBoundary W 4 bW)
    (hcycle : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (G : Glued iV iW X), IsLocallyGenerating (G.glueChain (zV - bV) (zW - bW)))
    (hM : ∀ aM : singularCochain M Γ 1, IsGroupCocycle aM → IsSeamNondegenerate aM zM)
    {aV : singularCochain V Γ 1} {aW : singularCochain W Γ 1} (haV : IsGroupCocycle aV)
    (haW : IsGroupCocycle aW) {x : M}
    (hloop : ∀ γ : Path x x, pullCochain iV aV (ofPath γ) = pullCochain iW aW (ofPath γ))
    (hW0 : HasPairingSignature (cocyclePairing aW zW (boundary 4 W)) 0)
    (hW1 : HasPairingSignature (cocyclePairing (fun _ => (1 : Γ)) zW (boundary 4 W)) 0)
    {r : ℝ} (hr : IsReducedSignature aV zV r) : r = 0 := by
  have hF := hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ
  have := compactSpace_of_range_eq_boundary (n := 3) hW hiW hbW
  have hzV0 := boundary_mem_of_eq hbV hbV' hzV
  obtain ⟨sV, s₀, hsV, hs₀, rfl⟩ := exists_of_isReducedSignature hV hΓ haV hzV0 hr
  obtain ⟨X, _, _, _, _, ⟨G⟩⟩ := exists_glued hV hW hiV hiW hbV hbW
  obtain ⟨a, uV, uW, ha, hA, hB⟩ := G.exists_cocycle haV haW x hloop
  obtain ⟨s, hs, hs'⟩ := hclosed X ‹_› ‹_› ‹_› G.exists_chart a _ ha (hcycle X G)
  have hzV' : singularChainBoundary V 4 (zV - bV) =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iV)).app (op ⦋3⦌)) zM := by
    rw [map_sub, hzV, add_sub_cancel_right]
  have hzW' : singularChainBoundary W 4 (zW - bW) =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iW)).app (op ⦋3⦌)) zM := by
    rw [map_sub, hzW, add_sub_cancel_right]
  have hV0 : singularChainBoundary V 4 (zV - bV) ∈ singularChainsIn V (range iV) 3 := by
    rw [hzV']
    exact singularChainPush_mem_singularChainsIn_of_forall 3 iV (fun m => mem_range_self m) zM
  have hW0' : singularChainBoundary W 4 (zW - bW) ∈ singularChainsIn W (range iW) 3 := by
    rw [hzW']
    exact singularChainPush_mem_singularChainsIn_of_forall 3 iW (fun m => mem_range_self m) zM
  rw [← hbV, ← cocyclePairing_sub_chain (hbV ▸ hbV')] at hsV hs₀
  rw [← hbW, ← cocyclePairing_sub_chain (hbW ▸ hbW')] at hW0 hW1
  have h1 : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ => (1 : Γ) := fun _ =>
    one_mul 1
  have key : s = sV - 0 := by
    refine G.signature_eq_sub hF ha (hM _ (isGroupCocycle_pullCochain ha _)) hzV' hzW' ?_ ?_ hs
    · rw [hA]
      exact hasPairingSignature_gauge uV
        (cocyclePairing_symm (isGroupCocycle_gauge haV uV) hV0) hsV
    · rw [hB]
      exact hasPairingSignature_gauge uW
        (cocyclePairing_symm (isGroupCocycle_gauge haW uW) hW0') hW0
  have key' : s = s₀ - 0 :=
    G.signature_eq_sub hF h1 (hM _ (isGroupCocycle_pullCochain h1 _)) hzV' hzW' hs₀ hW1 hs'
  linarith

end FarTopology.Rho

end
