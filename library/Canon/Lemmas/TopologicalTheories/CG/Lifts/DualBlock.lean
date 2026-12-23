/-
An isotropic family in an infinite cyclic covering completed to a nonsingular Gram matrix.
-/
import Canon.Lemmas.TopologicalTheories.CG.Anchor.DeckEmbedding
import Canon.Lemmas.TopologicalTheories.CG.CapPiece.Piece
import Canon.Lemmas.TopologicalTheories.CG.Lifts.Pairs
import Canon.Lemmas.TopologicalTheories.CG.WittCircle.Chord
import Canon.Lemmas.TopologicalTheories.Rho.Solution.DualCocycles
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A hyperbolic block in an infinite cyclic covering

Cocycles with compact support on an infinite cyclic covering of an oriented four-manifold whose
translates are orthogonal and take unit diagonal values on cycles have, by Poincaré duality, dual
cocycles with compact support: together their Gram matrix of translates is nonsingular at `1`.
The dual cocycles of the lifted Lagrangian of a solution are such a family.

## Main results

* `FarTopology.CG.exists_dualBlock`: the duals.
* `FarTopology.CG.exists_lagrangianBlock`: the family of a solution.
-/

open Function Set Topology AlgebraicTopology CategoryTheory CassonGordon CyclicCovering TopManifold
open Simplicial Opposite
open FarTopology.CG.Anchor (deckPairing deckGram)
open Knot.CassonGordon (evalUnit)
open Finsupp (linearCombination)
open scoped LaurentPolynomial

noncomputable section

namespace FarTopology.CG

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] [AddAction ℤ E]
  {p : E → B} (hp : IsAddQuotientCoveringMap p ℤ)

/-- The sum of all translates of a cochain. -/
def periodicSum (φ : singularCochain E ℚ 2) : singularCochain E ℚ 2 := fun σ =>
  ∑ᶠ j : ℤ, singularCochainMap ℚ ℚ 2 (deck hp j) φ σ

/-- On a compact set the sum of all translates of a cochain with compact support is a finite
one. -/
theorem exists_finset_periodicSum {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    {φ : singularCochain E ℚ 2} (hφK : IsVanishingOn φ Kᶜ) :
    ∃ S : Finset ℤ, (∀ j ∉ S, IsVanishingOn (singularCochainMap ℚ ℚ 2 (deck hp j) φ) L) ∧
      IsVanishingOn (periodicSum hp φ - ∑ j ∈ S, singularCochainMap ℚ ℚ 2 (deck hp j) φ) L := by
  have hfin := finite_setOf_vadd_mem
    (hp.homeomorph_comp (Homeomorph.Set.univ B).symm) (hK.union hL)
  have hS : ∀ j ∉ hfin.toFinset, IsVanishingOn (singularCochainMap ℚ ℚ 2 (deck hp j) φ) L :=
    fun j hj σ hσ => hφK _ fun t ht => hj (hfin.mem_toFinset.2
      ⟨_, Or.inr (hσ t), Or.inl ht⟩)
  refine ⟨hfin.toFinset, hS, fun σ hσ => ?_⟩
  rw [Pi.sub_apply, Finset.sum_apply, sub_eq_zero, periodicSum]
  exact finsum_eq_sum_of_support_subset _ fun j hj => by_contra fun h => hj (hS j h σ hσ)

/-- The sum of all translates of a cocycle with compact support is a cocycle. -/
theorem periodicSum_mem_cocycles {φ : singularCochain E ℚ 2}
    (hφ : φ ∈ compactSupportCocycles (univ : Set E) 2) :
    periodicSum hp φ ∈ singularCocyclesB ℚ E ℚ 2 := by
  obtain ⟨⟨K, hK, -, hφK⟩, hd⟩ := hφ
  refine LinearMap.mem_ker.2 (funext fun σ => ?_)
  obtain ⟨S, -, hS⟩ := exists_finset_periodicSum hp hK
    (isCompact_range (SingularSimplex.toMap σ).continuous) hφK
  have hv := hS.singularCoboundary ℚ σ fun t => mem_range_self t
  rw [map_sub, map_sum, Finset.sum_eq_zero fun j _ => by
    rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 hd, map_zero], sub_zero] at hv
  exact hv

/-- The values of the sum of all translates on a chain. -/
theorem linearCombination_periodicSum {φ : singularCochain E ℚ 2}
    (hφ : φ ∈ compactSupportCocycles (univ : Set E) 2) (c : singularChain E 2) :
    (support fun j : ℤ => linearCombination ℤ φ (singularChainPush 2 (deck hp j) c)).Finite ∧
      linearCombination ℤ (periodicSum hp φ) c =
        ∑ᶠ j : ℤ, linearCombination ℤ φ (singularChainPush 2 (deck hp j) c) := by
  obtain ⟨⟨K, hK, -, hφK⟩, -⟩ := hφ
  obtain ⟨L, hL, hcL⟩ := exists_isCompact_mem_singularChainsIn c
  obtain ⟨S, hS, hS'⟩ := exists_finset_periodicSum hp hK hL hφK
  have hzero : ∀ j ∉ S, linearCombination ℤ φ (singularChainPush 2 (deck hp j) c) = 0 :=
    fun j hj => by
      rw [← linearCombination_singularCochainMap_eq (R := ℚ)]
      exact (hS j hj).linearCombination_eq_zero hcL
  refine ⟨S.finite_toSet.subset fun j hj => by_contra fun h => hj (hzero j h), ?_⟩
  have h := hS'.linearCombination_eq_zero hcL
  rw [linearCombination_sub_cochain, sub_eq_zero] at h
  rw [h, finsum_eq_sum_of_support_subset _ (s := S) fun j hj => by_contra fun h => hj (hzero j h),
    Rho.linearCombination_sum]
  exact Finset.sum_congr rfl fun j _ => linearCombination_singularCochainMap_eq 2 _ _ _

variable {O : singularChain E 4 → E → Prop}

/-- The sum of all translates pairs as the sum of the pairings of the translates. -/
theorem cupPairing_periodicSum [T2Space E] (hO : IsOrientation O) {φ ψ : singularCochain E ℚ 2}
    (hφ : φ ∈ compactSupportCocycles (univ : Set E) 2)
    (hψ : ψ ∈ compactSupportCocycles (univ : Set E) 2) :
    (support fun j : ℤ => Oriented.cupPairing O univ
        (singularCochainMap ℚ ℚ 2 (deck hp j) φ) ψ).Finite ∧
      Oriented.cupPairing O univ (periodicSum hp φ) ψ =
        ∑ᶠ j : ℤ, Oriented.cupPairing O univ (singularCochainMap ℚ ℚ 2 (deck hp j) φ) ψ := by
  classical
  have hφd := periodicSum_mem_cocycles hp hφ
  obtain ⟨⟨K, hK, -, hφK⟩, hd⟩ := hφ
  obtain ⟨⟨K', hK', -, hψK⟩, hψd⟩ := hψ
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO hK'
  obtain ⟨L, hL, hzL⟩ := exists_isCompact_mem_singularChainsIn z
  obtain ⟨S, hS, hS'⟩ := exists_finset_periodicSum hp hK hL hφK
  have hpair : ∀ a ∈ singularCocyclesB ℚ E ℚ 2, Oriented.cupPairing O univ a ψ =
      linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 a ψ) z := fun a ha =>
    Oriented.cupPairing_eq hO isOpen_univ rfl (by rwa [cocyclesOn_univ]) hψd hK' (subset_univ _)
      hψK ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz
  have hdeck : ∀ j, singularCochainMap ℚ ℚ 2 (deck hp j) φ ∈ singularCocyclesB ℚ E ℚ 2 :=
    fun j => (singularCocycleMap ℚ ℚ 2 (deck hp j) ⟨φ, hd⟩).2
  have hzero : ∀ j ∉ S,
      Oriented.cupPairing O univ (singularCochainMap ℚ ℚ 2 (deck hp j) φ) ψ = 0 := fun j hj => by
    rw [hpair _ (hdeck j)]
    exact (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) 2 4 ψ (hS j hj))
      |>.linearCombination_eq_zero hzL
  refine ⟨S.finite_toSet.subset fun j hj => by_contra fun h => hj (hzero j h), ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun j hj => by_contra fun h => hj (hzero j h),
    hpair _ hφd, Finset.sum_congr rfl fun j _ => hpair _ (hdeck j)]
  have h0 := (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) 2 4 ψ hS')
    |>.linearCombination_eq_zero hzL
  rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero, map_sum,
    LinearMap.sum_apply] at h0
  rw [h0, Rho.linearCombination_sum]

/-- The value at `1` of a pairing of translates. -/
theorem evalUnit_one_deckPairing [T2Space E] (hO : IsOrientation O) {φ ψ : singularCochain E ℚ 2}
    (hφ : φ ∈ compactSupportCocycles (univ : Set E) 2)
    (hψ : ψ ∈ compactSupportCocycles (univ : Set E) 2) :
    evalUnit 1 (deckPairing hp O φ ψ) =
      (Oriented.cupPairing O univ (periodicSum hp φ) ψ : ℂ) := by
  obtain ⟨hfin, hsum⟩ := cupPairing_periodicSum hp hO hφ hψ
  rw [evalUnit_deckPairing hp O φ ψ hfin, hsum,
    show ((∑ᶠ j : ℤ, Oriented.cupPairing O univ (singularCochainMap ℚ ℚ 2 (deck hp j) φ) ψ : ℚ) : ℂ)
      = ∑ᶠ j : ℤ, ((Oriented.cupPairing O univ
        (singularCochainMap ℚ ℚ 2 (deck hp j) φ) ψ : ℚ) : ℂ) from
      map_finsum (Rat.castHom ℂ) hfin]
  simp

/-- **The dual block.** -/
theorem exists_dualBlock [T2Space E] (hO : IsOrientation O)
    (hdeck : ∀ k : ℤ, MapsOrientation (deck hp k) O O) {c : ℕ}
    {ψ : Fin c → singularCochain E ℚ 2}
    (hψ : ∀ a, ψ a ∈ compactSupportCocycles (univ : Set E) 2)
    (hiso : ∀ (j : ℤ) a b,
      Oriented.cupPairing O univ (singularCochainMap ℚ ℚ 2 (deck hp j) (ψ a)) (ψ b) = 0)
    (z : Fin c → singularChain E 2) (hz : ∀ a, singularChainBoundary E 2 (z a) = 0)
    (hoff : ∀ (j : ℤ) a b, ¬(j = 0 ∧ a = b) →
      linearCombination ℤ (ψ a) (singularChainPush 2 (deck hp j) (z b)) = 0)
    (hdiag : ∀ a, linearCombination ℤ (ψ a) (z a) ≠ 0) :
    ∃ φ : Fin c → singularCochain E ℚ 2,
      (∀ a, φ a ∈ compactSupportCocycles (univ : Set E) 2) ∧
      (∀ a b, deckPairing hp O (ψ a) (ψ b) = 0) ∧
      ((deckGram hp O (Fin.append ψ φ)).map (evalUnit 1)).det ≠ 0 := by
  classical
  have hX : ∀ a, periodicSum hp (ψ a) ∈ cocyclesOn (univ : Set E) 2 := fun a => by
    rw [cocyclesOn_univ]
    exact periodicSum_mem_cocycles hp (hψ a)
  have hdeck0 : deck hp 0 = ContinuousMap.id E :=
    ContinuousMap.ext fun e => zero_vadd ℤ e
  -- the pairings with the sums of translates are independent
  let L : compactSupportCocycles (univ : Set E) 2 →ₗ[ℚ] (Fin c → ℚ) := LinearMap.pi fun a =>
    { toFun := fun φ => Oriented.cupPairing O univ (periodicSum hp (ψ a)) φ.1
      map_add' := fun φ φ' =>
        Oriented.cupPairing_add_right hO isOpen_univ rfl (hX a) φ.2 φ'.2
      map_smul' := fun r φ =>
        Oriented.cupPairing_smul_right hO isOpen_univ rfl r (hX a) φ.2 }
  have hL : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    by_contra h
    obtain ⟨f, hf, hfT⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h)
      inferInstance
    let v : Fin c → ℚ := fun a => f (Pi.single a 1)
    set X := ∑ a, v a • periodicSum hp (ψ a) with hXdef
    have hXm : X ∈ cocyclesOn (univ : Set E) 2 :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hX a)
    have hlin : ∀ (s : Finset (Fin c)) (χ : singularCochain E ℚ 2),
        χ ∈ compactSupportCocycles (univ : Set E) 2 →
        Oriented.cupPairing O univ (∑ a ∈ s, v a • periodicSum hp (ψ a)) χ =
          ∑ a ∈ s, v a * Oriented.cupPairing O univ (periodicSum hp (ψ a)) χ := fun s χ hχ => by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ rfl
          (zero_mem _) hχ
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Oriented.cupPairing_add_left hO isOpen_univ rfl (Submodule.smul_mem _ _ (hX a))
            (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hX b)) hχ,
          Oriented.cupPairing_smul_left hO isOpen_univ rfl _ (hX a) hχ, ih]
    have hXb : X ∈ coboundariesOn (univ : Set E) 2 := by
      refine (Oriented.isPoincareDualityOn_univ hO (by norm_num)).mem_coboundariesOn hXm
        fun q hq χ hχ => ?_
      obtain rfl : q = 2 := by omega
      rw [hlin _ χ hχ]
      have h0 : f (L ⟨χ, hχ⟩) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (LinearMap.mem_range_self L ⟨χ, hχ⟩)
        rwa [hfT, Submodule.mem_bot] at this
      refine Eq.trans ?_ h0
      conv_rhs => rw [pi_eq_sum_univ' (L ⟨χ, hχ⟩), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    refine hf (LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_)
    show v b = 0
    have hzero := linearCombination_eq_zero_of_mem_coboundariesOn hXb
      ((mem_singularChainsIn_iff (z b)).2 fun _ _ _ => mem_univ _) (hz b)
    rw [hXdef, Rho.linearCombination_sum, Finset.sum_eq_single b (fun a _ hab => ?_)
      fun h => absurd (Finset.mem_univ b) h] at hzero
    · simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply, smul_comm _ (v b),
        ← Finset.smul_sum] at hzero
      refine (smul_eq_zero.1 hzero).resolve_right fun h0 => hdiag b ?_
      have h1 := (linearCombination_periodicSum hp (hψ b) (z b)).2
      rw [finsum_eq_single _ (0 : ℤ) fun j hj => hoff j b b fun h => hj h.1, hdeck0] at h1
      simp only [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      rw [h0] at h1
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, singularChainPush,
        show singularSimplexMap 2 (ContinuousMap.id E) = id from
          funext fun _ => SingularSimplex.ext_toMap fun _ => rfl] using h1.symm
    · have h1 := (linearCombination_periodicSum hp (hψ a) (z b)).2
      rw [finsum_eq_zero_of_forall_eq_zero fun j => hoff j a b fun h => hab h.2] at h1
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply,
        smul_comm _ (v a), ← Finset.smul_sum] at h1 ⊢
      rw [h1, smul_zero]
  choose φ hφ using fun b : Fin c => hL (Pi.single b 1)
  have hiso' : ∀ a b, deckPairing hp O (ψ a) (ψ b) = 0 := fun a b =>
    finsum_eq_zero_of_forall_eq_zero fun j => by rw [hiso j a b]; simp
  refine ⟨fun b => (φ b).1, fun b => (φ b).2, hiso', ?_⟩
  set G := (deckGram hp O (Fin.append ψ fun b => (φ b).1)).map (evalUnit 1)
  set Y : Matrix (Fin c) (Fin c) ℂ :=
    Matrix.of fun a b => evalUnit 1 (deckPairing hp O (φ a).1 (φ b).1)
  have hone : ∀ a b, evalUnit 1 (deckPairing hp O (ψ a) (φ b).1) =
      (1 : Matrix (Fin c) (Fin c) ℂ) a b := fun a b => by
    rw [evalUnit_one_deckPairing hp hO (hψ a) (φ b).2,
      show Oriented.cupPairing O univ (periodicSum hp (ψ a)) (φ b).1 =
        (Pi.single b 1 : Fin c → ℚ) a from congrFun (hφ b) a, Matrix.one_apply, Pi.single_apply]
    split_ifs <;> simp
  have hone' : ∀ a b, evalUnit 1 (deckPairing hp O (φ a).1 (ψ b)) =
      (1 : Matrix (Fin c) (Fin c) ℂ) a b := fun a b => by
    rw [← Anchor.conjugate_deckPairing hp hO hdeck (φ a).2 (hψ b),
      WittCircle.evalUnit_conjugate, map_one, inv_one, hone, Matrix.one_apply, Matrix.one_apply]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  have hG : G.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks 0 1 1 Y := by
    ext (a | a) (b | b) <;>
      show evalUnit 1 (deckPairing hp O (Fin.append ψ _ _) (Fin.append ψ _ _)) = _ <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
        Fin.append_right, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, hiso', map_zero,
        hone, hone', Y, Matrix.of_apply]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hG]
  have hinv : Matrix.fromBlocks 0 1 1 Y * Matrix.fromBlocks (-Y) 1 1 0 = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp
  intro h0
  have := congrArg Matrix.det hinv
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- **The block of a solution.**  Let `E` be a covering with commutative group `D` of a space
containing the interior of a solution, and also an infinite cyclic covering along `ρ` with
`n` representatives.  The dual cocycles of the lifted Lagrangian and their duals are twice `k n`
cocycles with compact support, the first `k n` orthogonal, with Gram matrix of translates
nonsingular at `1`. -/
theorem exists_lagrangianBlock {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [ConnectedSpace M] [CompactSpace M] {m : ℕ} (hm : 2 ≤ m) {i : C(M, W)} (hi : IsSolution m i)
    {W₁ : Type} [TopologicalSpace W₁] [T2Space W₁] (f : C(↥(manifoldInterior 4 W), W₁))
    (hf : IsOpenEmbedding f) {D : Type} [CommGroup D] [MulAction D E] [ContinuousConstSMul D E]
    {q : C(E, W₁)} (hq : IsQuotientCoveringMap q D) {OB : singularChain B 4 → B → Prop}
    (hOB : IsOrientation OB) (ρ : Multiplicative ℤ →* D)
    (hρ : ∀ (j : ℤ) (e : E), j +ᵥ e = ρ (Multiplicative.ofAdd j) • e) {n : ℕ} (r : Fin n → D)
    (hr : ∀ a b j, r a * ρ (Multiplicative.ofAdd j) = r b → j = 0 ∧ a = b) :
    ∃ (k : ℕ) (ψ : Fin (k * n + k * n) → singularCochain E ℚ 2),
      Nonempty (Module.Basis (Fin k ⊕ Fin k) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))) ∧
      (∀ a, ψ a ∈ compactSupportCocycles (univ : Set E) 2) ∧
      (∀ a b : Fin (k * n), deckPairing hp (pullbackOrientation ⟨p, hp.continuous⟩ OB)
        (ψ (a.castAdd _)) (ψ (b.castAdd _)) = 0) ∧
      ((deckGram hp (pullbackOrientation ⟨p, hp.continuous⟩ OB) ψ).map (evalUnit 1)).det ≠ 0 := by
  classical
  have : T2Space E := IsCoveringMap.t2Space (p := p) hp.isCoveringMap
  have := hp.toContinuousConstVAdd
  set pc : C(E, B) := ⟨p, hp.continuous⟩
  set OE := pullbackOrientation pc OB
  have hOE : IsOrientation OE := hOB.pullback hp.isCoveringMap.isLocalHomeomorph
  have hdeck : ∀ k : ℤ, MapsOrientation (deck hp k) OE OE := fun k =>
    mapsOrientation_pullbackOrientation_of_comp_eq (Homeomorph.vadd k).injective
      (Homeomorph.vadd k).isOpenMap fun e => hp.map_vadd k
  obtain ⟨k, zE, ζ, hb, hzE, hζ, hzero, hunit, hiso⟩ := exists_lifted_pairs hm hi f hf hq
  let s : D → C(E, E) := fun δ => (Homeomorph.smul δ : E ≃ₜ E)
  let idx : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
  let ψ : Fin (k * n) → singularCochain E ℚ 2 := fun a =>
    singularCochainMap ℚ ℚ 2 (s (r (idx a).2)) (ratCochain (ζ (.inl (idx a).1)))
  have hψ : ∀ a, ψ a ∈ compactSupportCocycles (univ : Set E) 2 := fun a => by
    obtain ⟨h0, K, hK, -, hζK⟩ := hζ (.inl (idx a).1)
    rw [← preimage_univ (f := s (r (idx a).2))]
    exact singularCochainMap_mem_compactSupportCocycles (Homeomorph.smul (r (idx a).2) : E ≃ₜ E)
      (MixedLemmas.ratCochain_mem_compactSupportCocycles hK
        ⟨mem_relativeCochains_iff_isVanishingOn.2 hζK, h0⟩)
  have hdeckρ : ∀ j : ℤ, deck hp j = s (ρ (Multiplicative.ofAdd j)) := fun j =>
    ContinuousMap.ext (hρ j)
  have hscomp : ∀ δ ε : D, (s δ).comp (s ε) = s (δ * ε) := fun δ ε =>
    ContinuousMap.ext fun e => (mul_smul δ ε e).symm
  have hsmap : ∀ (δ ε : D) (χ : singularCochain E ℚ 2),
      singularCochainMap ℚ ℚ 2 (s ε) (singularCochainMap ℚ ℚ 2 (s δ) χ) =
        singularCochainMap ℚ ℚ 2 (s (δ * ε)) χ := fun δ ε χ => by
    rw [← hscomp, singularCochainMap_comp]
    rfl
  let z : Fin (k * n) → singularChain E 2 := fun a =>
    translate (r (idx a).2)⁻¹ 2 (zE (.inr (idx a).1))
  have hval : ∀ (j : ℤ) a b, linearCombination ℤ (ψ a) (singularChainPush 2 (deck hp j) (z b)) =
      ((linearCombination ℤ (ζ (.inl (idx a).1))
        (translate (r (idx a).2 * ρ (Multiplicative.ofAdd j) * (r (idx b).2)⁻¹) 2
          (zE (.inr (idx b).1))) : ℤ) : ℚ) := fun j a b => by
    rw [linearCombination_singularCochainMap_eq, hdeckρ]
    simp only [z, translate, ← singularChainPush_comp]
    rw [show (((Homeomorph.smul (r (idx b).2)⁻¹ : E ≃ₜ E) : C(E, E))) = s (r (idx b).2)⁻¹ from rfl,
      ← ContinuousMap.comp_assoc, hscomp, hscomp, linearCombination_ratCochain]
  -- orthogonality, moved to the representative of the second
  have hI : ∀ (j : ℤ) a b, Oriented.cupPairing OE univ
      (singularCochainMap ℚ ℚ 2 (deck hp j) (ψ a)) (ψ b) = 0 := by
    intro j a b
    let ι := s (r (idx b).2)⁻¹
    have hι : IsOpenEmbedding ι := (Homeomorph.smul (r (idx b).2)⁻¹ : E ≃ₜ E).isOpenEmbedding
    have hOι : IsOrientation (pullbackOrientation ι OE) :=
      hOE.pullback (Homeomorph.smul (r (idx b).2)⁻¹ : E ≃ₜ E).isLocalHomeomorph
    have hr' : ψ b ∈ compactSupportCocycles (range ι) 2 := by
      rw [show range ι = univ from
        (Homeomorph.smul (r (idx b).2)⁻¹ : E ≃ₜ E).surjective.range_eq]
      exact hψ b
    rw [← Oriented.cupPairing_singularCochainMap_of_isOpenEmbedding hι hOι hOE
      (mapsOrientation_pullbackOrientation_self hOE hι.injective) rfl
      (show singularCochainMap ℚ ℚ 2 (deck hp j) (ψ a) ∈ singularCocyclesB ℚ E ℚ 2 from
        (singularCocycleMap ℚ ℚ 2 (deck hp j) ⟨ψ a, (hψ a).2⟩).2) hr', hdeckρ]
    simp only [ψ, ι, hsmap, mul_inv_cancel]
    rw [show s (1 : D) = ContinuousMap.id E from ContinuousMap.ext fun e => one_smul D e,
      singularCochainMap_id]
    exact hiso _ hOι _ _ _
  have hoff : ∀ (j : ℤ) a b, ¬(j = 0 ∧ a = b) →
      linearCombination ℤ (ψ a) (singularChainPush 2 (deck hp j) (z b)) = 0 := by
    intro j a b h
    rw [hval, hzero _ _ _ (Or.inl rfl) fun h' => h ?_, Int.cast_zero]
    obtain ⟨h1, h2⟩ := hr _ _ _ (mul_inv_eq_one.1 h'.1)
    exact ⟨h1, idx.injective (Prod.ext (Sum.inr_injective h'.2).symm h2)⟩
  have hdiag : ∀ a, linearCombination ℤ (ψ a) (z a) ≠ 0 := by
    intro a
    have hsd : deck hp 0 = ContinuousMap.id E := ContinuousMap.ext fun e => zero_vadd ℤ e
    have h := hval 0 a a
    rw [hsd, singularChainPush, show singularSimplexMap 2 (ContinuousMap.id E) = id from
      funext fun _ => SingularSimplex.ext_toMap fun _ => rfl] at h
    simp only [ofAdd_zero, map_one, mul_one, mul_inv_cancel] at h
    have h1 : ∀ c : singularChain E 2, translate (1 : D) 2 c = c := fun c => by
      rw [translate, singularChainPush, show singularSimplexMap 2
        ((Homeomorph.smul (1 : D) : E ≃ₜ E) : C(E, E)) = id from
          funext fun σ => SingularSimplex.ext_toMap fun v => one_smul D _]
      exact Finsupp.mapDomain_id
    rw [h1] at h
    have hu := hunit (.inl (idx a).1)
    simp only [Sum.swap_inl] at hu
    intro h0
    refine hu.ne_zero ((Int.cast_eq_zero (α := ℚ)).1 ?_)
    rw [← h, ← h0]
    simp
  obtain ⟨φ, hφ, hisoψ, hdet⟩ := exists_dualBlock hp hOE hdeck hψ hI z
    (fun a => singularChainBoundary_translate _ (hzE _)) hoff hdiag
  refine ⟨k, Fin.append ψ φ, hb, fun a => ?_, fun a b => ?_, hdet⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · rw [Fin.append_left]
      exact hψ a
    · rw [Fin.append_right]
      exact hφ a
  · rw [Fin.append_left, Fin.append_left]
    exact hisoψ a b

end FarTopology.CG

end
