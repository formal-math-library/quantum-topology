/-
Additivity of the signature along a seam.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.TopologicalTheories.Rho.Closed.Symmetry
import Canon.Lemmas.TopologicalTheories.Rho.Glue.ExtendCochain
import Canon.Lemmas.TopologicalTheories.Rho.Glue.PairingMap

/-!
# Additivity of the twisted signature

On the manifold glued from two pieces the coboundaries of the cocycles of the seam, extended by
zero, span an isotropic submodule.  A class orthogonal to them is, by non-degeneracy of the seam,
up to a nonzero factor a coboundary on the seam, so it pairs as a sum of two relative classes of
the pieces.  So the signature of the glued manifold is the difference of those of the two pieces.

## Main definitions

* `FarTopology.Rho.IsSeamNondegenerate`: non-degeneracy in degrees one and two up to factors.
* `FarTopology.Rho.Glued.glueChain`: the chain of the glued manifold.

## Main results

* `FarTopology.Rho.Glued.signature_eq_sub`: additivity.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Function Topology SingularSimplex
open GroupRing TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour
open TopologicalFour.InfiniteRank TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho

/-- Every twisted `2`-cocycle that pairs to zero with all `1`-cocycles on the chain is, up to a
nonzero factor, a coboundary. -/
def IsSeamNondegenerate {M : Type} [TopologicalSpace M] {Γ : Type} [Group Γ]
    (a : singularCochain M Γ 1) (zM : singularChain M 3) : Prop :=
  ∀ y : singularCochain M (MonoidAlgebra ℂ Γ) 2, equivariantCoboundary a y = 0 →
    (∀ η, equivariantCoboundary a η = 0 → cupValue a 1 2 3 zM η y = 0) →
      ∃ t : MonoidAlgebra ℂ Γ, t ≠ 0 ∧ ∃ v : singularCochain M (MonoidAlgebra ℂ Γ) 1,
        equivariantCoboundary a v = MulOpposite.op t • y

namespace Glued

variable {M V W X : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace X] {iV : C(M, V)} {iW : C(M, W)} {Γ : Type} [Group Γ]
  (G : Glued iV iW X) {a : singularCochain X Γ 1}

/-- The chain of the glued manifold: the first chain minus the second. -/
def glueChain (zV : singularChain V 4) (zW : singularChain W 4) : singularChain X 4 :=
  Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom G.eA)).app (op ⦋4⦌)) zV -
    Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom G.eB)).app (op ⦋4⦌)) zW

/-- Intersection numbers on the glued chain are differences of those of the pieces. -/
theorem cupValue_glueChain (zV : singularChain V 4) (zW : singularChain W 4)
    (φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) 2) :
    cupValue a 2 2 4 (G.glueChain zV zW) φ ψ =
      cupValue (pullCochain G.eA a) 2 2 4 zV (pullCochain G.eA φ) (pullCochain G.eA ψ) -
        cupValue (pullCochain G.eB a) 2 2 4 zW (pullCochain G.eB φ) (pullCochain G.eB ψ) := by
  rw [← cupValue_map G.eA 2 2 zV φ ψ, ← cupValue_map G.eB 2 2 zW φ ψ, cupValue_apply,
    cupValue_apply, cupValue_apply, glueChain, map_sub]

omit [Group Γ] in
/-- The boundary of the first piece is the seam. -/
theorem pullCochain_iV_eA {A : Type} {n : ℕ} (φ : singularCochain X A n) :
    pullCochain iV (pullCochain G.eA φ) = pullCochain G.seam.mid φ := by
  rw [pullCochain_pullCochain, G.eA_comp]

omit [Group Γ] in
/-- The boundary of the second piece is the seam. -/
theorem pullCochain_iW_eB {A : Type} {n : ℕ} (φ : singularCochain X A n) :
    pullCochain iW (pullCochain G.eB φ) = pullCochain G.seam.mid φ := by
  rw [pullCochain_pullCochain, G.eB_comp]

variable {zM : singularChain M 3} {zV : singularChain V 4} {zW : singularChain W 4}

/-- With the seam as common boundary the glued chain is a cycle. -/
theorem singularChainBoundary_glueChain
    (hzV : singularChainBoundary V 4 zV =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iV)).app (op ⦋3⦌)) zM)
    (hzW : singularChainBoundary W 4 zW =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iW)).app (op ⦋3⦌)) zM) :
    singularChainBoundary X 4 (G.glueChain zV zW) = 0 := by
  show singularChainBoundary X 4 (singularChainPush 4 G.eA zV - singularChainPush 4 G.eB zW) = 0
  rw [map_sub, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush,
    hzV, hzW]
  show singularChainPush 3 G.eA (singularChainPush 3 iV zM) -
    singularChainPush 3 G.eB (singularChainPush 3 iW zM) = 0
  rw [← singularChainPush_comp, ← singularChainPush_comp, G.eA_comp, G.eB_comp, sub_self]

/-- The classes of the glued manifold that are zero on the second piece and exact on the first. -/
def seamClasses (a : singularCochain X Γ 1) :
    Submodule (MonoidAlgebra ℂ Γ)ᵐᵒᵖ (twistedCocycles a ∅) :=
  Submodule.comap (twistedCocycles a ∅).subtype (LinearMap.ker (pullLinear G.eB 2) ⊓
    Submodule.comap (pullLinear G.eA 2)
      (LinearMap.range (twistedCoboundary (pullCochain G.eA a) 1)))

/-- Such a class pairs with a cocycle as the primitive does with its restriction to the seam. -/
theorem cupValue_seam (ha : IsGroupCocycle a)
    (hzV : singularChainBoundary V 4 zV =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iV)).app (op ⦋3⦌)) zM)
    {θ y : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hy : equivariantCoboundary a y = 0)
    (hθB : pullCochain G.eB θ = 0) {ε : singularCochain V (MonoidAlgebra ℂ Γ) 1}
    (hε : equivariantCoboundary (pullCochain G.eA a) ε = pullCochain G.eA θ) :
    cupValue a 2 2 4 (G.glueChain zV zW) θ y =
      cupValue (pullCochain G.seam.mid a) 1 2 3 zM (pullCochain iV ε)
        (pullCochain G.seam.mid y) := by
  have hyA : equivariantCoboundary (pullCochain G.eA a) (pullCochain G.eA y) = 0 := by
    rw [equivariantCoboundary_pullCochain, hy]; rfl
  have hst := cupValue_singularChainBoundary (isGroupCocycle_pullCochain ha G.eA) 1 2 zV ε
    (pullCochain G.eA y)
  rw [hyA, map_zero, smul_zero, add_zero, hε, hzV] at hst
  have h0 : cupValue (pullCochain G.eB a) 2 2 4 zW 0 (pullCochain G.eB y) = 0 := by
    simpa using cupValue_smul_left (a := pullCochain G.eB a) zW 0 0 (pullCochain G.eB y)
  rw [G.cupValue_glueChain, hθB, h0, sub_zero, ← G.pullCochain_iV_eA a,
    ← G.pullCochain_iV_eA y, ← cupValue_map iV 1 2 zM ε (pullCochain G.eA y)]
  exact hst.symm

/-- The seam classes are isotropic. -/
theorem seamClasses_isotropic (ha : IsGroupCocycle a)
    (hzV : singularChainBoundary V 4 zV =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iV)).app (op ⦋3⦌)) zM) :
    ∀ x ∈ G.seamClasses a, ∀ y ∈ G.seamClasses a,
      cupValue a 2 2 4 (G.glueChain zV zW) x.1 y.1 = 0 := by
  rintro x ⟨hxB, ε, hε⟩ y ⟨hyB, -⟩
  have hy : pullCochain G.seam.mid y.1 = 0 := by
    rw [← G.pullCochain_iW_eB, show pullCochain G.eB y.1 = 0 from hyB]; rfl
  rw [G.cupValue_seam ha hzV y.2.2 hxB hε, hy, map_zero]

variable [T2Space X] [CompactSpace M]

/-- A cocycle orthogonal to the seam classes pairs to zero with the cocycles of the seam. -/
theorem cupValue_seam_eq_zero (ha : IsGroupCocycle a)
    (hzV : singularChainBoundary V 4 zV =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iV)).app (op ⦋3⦌)) zM)
    (hzW : singularChainBoundary W 4 zW =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iW)).app (op ⦋3⦌)) zM)
    {y : twistedCocycles a ∅}
    (hy : ∀ l ∈ G.seamClasses a, cupValue a 2 2 4 (G.glueChain zV zW) y.1 l.1 = 0)
    {η : singularCochain M (MonoidAlgebra ℂ Γ) 1}
    (hη : equivariantCoboundary (pullCochain G.seam.mid a) η = 0) :
    cupValue (pullCochain G.seam.mid a) 1 2 3 zM η (pullCochain G.seam.mid y.1) = 0 := by
  obtain ⟨θ, hθ, hθA, hθB⟩ := G.seam.collapseA.exists_coboundary_extension ha
    (extendCochain G.seam.mid η) (by
      rw [G.seam.inter_eq, mem_vanishingCochains_range_iff G.seam.isEmbedding_mid,
        ← equivariantCoboundary_pullCochain, pullCochain_extendCochain G.seam.isEmbedding_mid, hη])
  have hB : pullCochain G.eB θ = 0 :=
    (mem_vanishingCochains_range_iff G.isEmbedding_eB).1 (G.range_eB.symm ▸ hθB)
  have hA : equivariantCoboundary (pullCochain G.eA a)
      (pullCochain G.eA (extendCochain G.seam.mid η)) = pullCochain G.eA θ := by
    rw [← G.range_eA, mem_vanishingCochains_range_iff G.isEmbedding_eA] at hθA
    rw [equivariantCoboundary_pullCochain]
    exact (sub_eq_zero.1 hθA).symm
  have hθ' : θ ∈ twistedCocycles a ∅ :=
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, hθ⟩
  have h := hy ⟨θ, hθ'⟩ ⟨hB, _, hA⟩
  have hz0 : singularChainBoundary X 4 (G.glueChain zV zW) ∈ singularChainsIn X ∅ 3 := by
    rw [G.singularChainBoundary_glueChain hzV hzW]; exact zero_mem _
  rw [← equivariantPairing_eq_cupValue, equivariantPairing_symm ha hz0 y.2 hθ',
    adjointElement_eq_zero, equivariantPairing_eq_cupValue, G.cupValue_seam ha hzV y.2.2 hB hA,
    G.pullCochain_iV_eA, pullCochain_extendCochain G.seam.isEmbedding_mid] at h
  exact h

/-- Two relative classes of the pieces give a cocycle with these restrictions. -/
theorem exists_sum_cocycle (ha : IsGroupCocycle a)
    (x : twistedCocycles (pullCochain G.eA a) (range iV))
    (x' : twistedCocycles (pullCochain G.eB a) (range iW)) :
    ∃ ψ : twistedCocycles a ∅, pullCochain G.eA ψ.1 = x.1 ∧ pullCochain G.eB ψ.1 = x'.1 := by
  have hA : G.eA ⁻¹' G.seam.B ⊆ range iV := fun v hv => by
    obtain ⟨m, hm⟩ := G.seam.inter_eq.subset ⟨G.range_eA ▸ mem_range_self v, hv⟩
    rw [← G.eA_comp] at hm
    exact ⟨m, G.isEmbedding_eA.injective hm⟩
  have hB : G.eB ⁻¹' G.seam.A ⊆ range iW := fun v hv => by
    obtain ⟨m, hm⟩ := G.seam.inter_eq.subset ⟨hv, G.range_eB ▸ mem_range_self v⟩
    rw [← G.eB_comp] at hm
    exact ⟨m, G.isEmbedding_eB.injective hm⟩
  obtain ⟨ψ, hψ, hψA, hψB⟩ := exists_cocycle_extension ha G.isEmbedding_eA G.seam.collapseA
    G.range_eA hA x.2.1 x.2.2
  obtain ⟨ψ', hψ', hψB', hψA'⟩ := exists_cocycle_extension ha G.isEmbedding_eB G.seam.collapseB
    G.range_eB hB x'.2.1 x'.2.2
  rw [← G.range_eB, mem_vanishingCochains_range_iff G.isEmbedding_eB] at hψB
  rw [← G.range_eA, mem_vanishingCochains_range_iff G.isEmbedding_eA] at hψA'
  refine ⟨⟨ψ + ψ', mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim,
    ?_⟩, ?_, ?_⟩
  · rw [← twistedCoboundary_apply, map_add, twistedCoboundary_apply, twistedCoboundary_apply,
      hψ, hψ', add_zero]
  · show pullCochain G.eA ψ + pullCochain G.eA ψ' = x.1
    rw [hψA, hψA', add_zero]
  · show pullCochain G.eB ψ + pullCochain G.eB ψ' = x'.1
    rw [hψB, hψB', zero_add]

/-- A cocycle orthogonal to the seam classes pairs, up to a nonzero factor, as a pair of relative
classes of the pieces. -/
theorem exists_split (ha : IsGroupCocycle a)
    (hM : IsSeamNondegenerate (pullCochain G.seam.mid a) zM)
    (hzV : singularChainBoundary V 4 zV =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iV)).app (op ⦋3⦌)) zM)
    (hzW : singularChainBoundary W 4 zW =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iW)).app (op ⦋3⦌)) zM)
    {y : twistedCocycles a ∅}
    (hy : ∀ l ∈ G.seamClasses a, cupValue a 2 2 4 (G.glueChain zV zW) y.1 l.1 = 0) :
    ∃ t ≠ 0, ∃ (x : twistedCocycles (pullCochain G.eA a) (range iV))
      (x' : twistedCocycles (pullCochain G.eB a) (range iW)),
      ∀ ψ : twistedCocycles a ∅, pullCochain G.eA ψ.1 = x.1 → pullCochain G.eB ψ.1 = x'.1 →
        ∀ w : twistedCocycles a ∅, adjointElement t * cupValue a 2 2 4 (G.glueChain zV zW) y.1 w.1 =
          cupValue a 2 2 4 (G.glueChain zV zW) ψ.1 w.1 := by
  obtain ⟨t, ht, v, hv⟩ := hM _
    (by rw [equivariantCoboundary_pullCochain, y.2.2]; rfl)
    fun η hη => G.cupValue_seam_eq_zero ha hzV hzW hy hη
  set ε := extendCochain G.seam.mid v
  set y' := MulOpposite.op t • y.1 - equivariantCoboundary a ε with hy'
  have hδ : equivariantCoboundary a y' = 0 := by
    rw [hy', ← twistedCoboundary_apply, map_sub, map_smul, twistedCoboundary_apply,
      twistedCoboundary_apply, y.2.2, twistedCoboundary_twistedCoboundary ha, smul_zero, sub_zero]
  have hmid : pullCochain G.seam.mid y' = 0 := by
    show MulOpposite.op t • pullCochain G.seam.mid y.1 -
      equivariantCoboundary (pullCochain G.seam.mid a) (pullCochain G.seam.mid ε) = 0
    rw [pullCochain_extendCochain G.seam.isEmbedding_mid, hv, sub_self]
  have hxA : pullCochain G.eA y' ∈ twistedCocycles (pullCochain G.eA a) (range iV) := by
    refine ⟨(mem_vanishingCochains_range_iff (IsEmbedding.of_comp iV.continuous
      G.eA.continuous ?_)).2 (by rw [G.pullCochain_iV_eA, hmid]), ?_⟩
    · rw [← ContinuousMap.coe_comp, G.eA_comp]; exact G.seam.isEmbedding_mid
    · rw [equivariantCoboundary_pullCochain, hδ]; rfl
  have hxB : pullCochain G.eB y' ∈ twistedCocycles (pullCochain G.eB a) (range iW) := by
    refine ⟨(mem_vanishingCochains_range_iff (IsEmbedding.of_comp iW.continuous
      G.eB.continuous ?_)).2 (by rw [G.pullCochain_iW_eB, hmid]), ?_⟩
    · rw [← ContinuousMap.coe_comp, G.eB_comp]; exact G.seam.isEmbedding_mid
    · rw [equivariantCoboundary_pullCochain, hδ]; rfl
  refine ⟨t, ht, ⟨_, hxA⟩, ⟨_, hxB⟩, fun ψ hψA hψB w => ?_⟩
  have hst := cupValue_singularChainBoundary ha 1 2 (G.glueChain zV zW) ε w.1
  rw [show singularChainBoundary X (1 + 2 + 1) (G.glueChain zV zW) = 0 from
      G.singularChainBoundary_glueChain hzV hzW, cupValue_apply, map_zero, w.2.2, map_zero,
    smul_zero, add_zero] at hst
  rw [← MulOpposite.unop_op t, ← cupValue_smul_left, ← sub_zero
    (cupValue a 2 2 4 _ (MulOpposite.op t • y.1) w.1)]
  rw [show (0 : MonoidAlgebra ℂ Γ) =
    cupValue a 2 2 4 (G.glueChain zV zW) (equivariantCoboundary a ε) w.1 from hst,
    ← cupValue_sub_left, ← hy', G.cupValue_glueChain, G.cupValue_glueChain, hψA, hψB]

/-- **Additivity of the signature.** The signature of the glued manifold is that of the first
piece minus that of the second. -/
theorem signature_eq_sub [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (hΓ : HasFolnerSets Γ)
    (ha : IsGroupCocycle a) (hM : IsSeamNondegenerate (pullCochain G.seam.mid a) zM)
    (hzV : singularChainBoundary V 4 zV =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iV)).app (op ⦋3⦌)) zM)
    (hzW : singularChainBoundary W 4 zW =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom iW)).app (op ⦋3⦌)) zM)
    {sV sW s : ℝ}
    (hV : HasPairingSignature (cocyclePairing (pullCochain G.eA a) zV (range iV)) sV)
    (hW : HasPairingSignature (cocyclePairing (pullCochain G.eB a) zW (range iW)) sW)
    (hX : HasPairingSignature (cocyclePairing a (G.glueChain zV zW) ∅) s) : s = sV - sW := by
  have hA := hermitianPairing_cocycles (S := range iV) (z := zV)
    (isGroupCocycle_pullCochain ha G.eA) (by
      rw [hzV]
      exact singularChainPush_mem_singularChainsIn_of_forall 3 iV (fun m => mem_range_self m) zM)
  have hB := hermitianPairing_cocycles (S := range iW) (z := zW)
    (isGroupCocycle_pullCochain ha G.eB) (by
      rw [hzW]
      exact singularChainPush_mem_singularChainsIn_of_forall 3 iW (fun m => mem_range_self m) zM)
  have hH := hermitianPairing_cocycles (S := (∅ : Set X)) (z := G.glueChain zV zW) ha (by
    rw [G.singularChainBoundary_glueChain hzV hzW]; exact zero_mem _)
  have hO := hH.hasPairingSignature_orth hΓ hX (G.seamClasses a) (G.seamClasses_isotropic ha hzV)
  have hV' : HasPairingSignature (fun p q : twistedCocycles (pullCochain G.eA a) (range iV) =>
      cupValue (pullCochain G.eA a) 2 2 4 zV p.1 q.1) sV := hV
  have hW' : HasPairingSignature (fun p q : twistedCocycles (pullCochain G.eB a) (range iW) =>
      cupValue (pullCochain G.eB a) 2 2 4 zW p.1 q.1) sW := hW
  have hsum := HasPairingSignature.prod hΓ (a := 0) hA.zero_left hA.zero_right (b := 0)
    (fun w => neg_eq_zero.2 (hB.zero_left w)) (fun w => neg_eq_zero.2 (hB.zero_right w)) hV'
    (hasPairingSignature_neg hB.symm hW')
  refine HasPairingSignature.unique hΓ (fun p q => hH.symm _ _) hO ?_
  rw [sub_eq_add_neg]
  choose f hfA hfB using fun p : twistedCocycles (pullCochain G.eA a) (range iV) ×
    twistedCocycles (pullCochain G.eB a) (range iW) => G.exists_sum_cocycle ha p.1 p.2
  have hmid : ∀ p, pullCochain G.seam.mid (f p).1 = 0 := fun p => by
    rw [← G.pullCochain_iV_eA, hfA]
    exact funext fun σ => mem_relativeCochains_iff_forall.1 p.1.2.1 _ fun s => mem_range_self _
  have horth : ∀ p, ∀ l ∈ G.seamClasses a,
      cupValue a 2 2 4 (G.glueChain zV zW) (f p).1 l.1 = 0 := by
    rintro p l ⟨hlB, ε, hε⟩
    rw [hH.symm (f p) l, G.cupValue_seam ha hzV (f p).2.2 hlB hε, hmid, map_zero,
      adjointElement_zero]
  refine hasPairingSignature_of_map_mul (fun p => ⟨f p, horth p⟩) (fun p q => ?_)
    (fun p q => hH.symm _ _) (fun y => ?_) hsum
  · rw [G.cupValue_glueChain, hfA, hfA, hfB, hfB, sub_eq_add_neg]
  · obtain ⟨t, ht, x, x', h⟩ := G.exists_split ha hM hzV hzW y.2
    exact ⟨adjointElement t, fun h0 => ht (adjointElement_eq_zero.1 h0), (x, x'),
      fun w => h _ (hfA _) (hfB _) w.1⟩

end Glued

end FarTopology.Rho

end
