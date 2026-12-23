/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Solvable.Lagrangian
import Canon.Lemmas.Duality.CompactSupportLow
import Canon.Lemmas.Duality.LocallyConstantFactor
import Canon.Lemmas.Duality.Oriented.CompactExtension
import Canon.Lemmas.Duality.Oriented.EndPages
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Canon.Lemmas.Knot.HalfSolvable.CircleExtension
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.TopManifold.CollarRestriction

/-!
# The interior of an `H₁`-bordism, and the third cohomology

Pushing a collar inwards, the interior of an `H₁`-bordism is path connected, has one end and
carries the absolute cohomology. As the first homology of the boundary maps onto that of the
bordism, a rational `1`-cocycle of the interior with compact support bounds with compact support; by
duality the third cohomology of the bordism vanishes.

## Main results

* `FarTopology.Rho.exists_pushCollar`, `FarTopology.Rho.pathConnectedSpace_manifoldInterior`.
* `FarTopology.Rho.exists_coboundary_eq_three`: `H³(W; ℂ) = 0`.
-/

open Set Topology CategoryTheory AlgebraicTopology TopManifold
open scoped unitInterval

noncomputable section

/-- A point lies in the interior exactly if it is not a boundary point. -/
theorem TopManifold.mem_manifoldInterior_iff {n : ℕ} [NeZero n] {W : Type} [TopologicalSpace W]
    {y : W} : y ∈ manifoldInterior n W ↔ y ∉ boundary n W :=
  ⟨fun h => h, fun h {_} => h⟩

namespace FarTopology.Rho

/-- The inclusion of the interior of a space. -/
abbrev interiorInclusion (W : Type) [TopologicalSpace W] : C(↥(manifoldInterior 4 W), W) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W]

/-- The interior of a compact four-manifold is open. -/
theorem isOpenEmbedding_interiorInclusion (hW : IsTopologicalManifold 4 W) :
    IsOpenEmbedding (interiorInclusion W) := by
  have hY : IsClosed (boundary 4 W) :=
    isClosed_boundary_of_forall_exists_chart fun x => hW.exists_halfSpace_chart x
  refine IsOpen.isOpenEmbedding_subtypeVal ?_
  rw [show manifoldInterior 4 W = (boundary 4 W)ᶜ from Set.ext fun _ => mem_manifoldInterior_iff]
  exact hY.isOpen_compl

/-- A point of the boundary is not in the interior. -/
theorem notMem_manifoldInterior {y : W} (hy : y ∈ boundary 4 W) : y ∉ manifoldInterior 4 W :=
  fun h => mem_manifoldInterior_iff.1 h hy

/-- An `H₁`-bordism has a collar and a deformation of it into its interior. -/
theorem exists_pushCollar {i : C(M, W)} (hi : IsH1Bordism i) :
    ∃ (c : C(Ico (0 : ℝ) 1 × M, W)) (H : C(I × W, W)), IsOpenEmbedding c ∧
      (∀ x, c (⟨0, left_mem_Ico.2 one_pos⟩, x) = i x) ∧
      (∀ t x, c (t, x) ∈ boundary 4 W → (t : ℝ) = 0) ∧ (∀ y, H (0, y) = y) ∧
      (∀ s y, y ∈ manifoldInterior 4 W → H (s, y) ∈ manifoldInterior 4 W) ∧
      ∀ y, H (1, y) ∈ manifoldInterior 4 W := by
  have := hi.1.2.1
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hi.1.1
  let j : M ≃ₜ boundary 4 W := hi.2.2.1.toHomeomorph.trans (Homeomorph.setCongr hi.2.2.2.1)
  let u : C(Ico (0 : ℝ) 1 × M, boundary 4 W × I) :=
    ⟨fun p => (j p.2, ⟨p.1, p.1.2.1, p.1.2.2.le⟩), by fun_prop⟩
  have hu : IsEmbedding u := (j.isEmbedding.prodMap (IsEmbedding.inclusion
    (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ Icc 0 1))).comp (Homeomorph.prodComm _ M).isEmbedding
  obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk hop
    ⟨fun p => ⟨max p.1 (p.2 / 2), le_max_of_le_left p.1.2.1,
      max_le p.1.2.2 (by linarith [p.2.2.2])⟩, by fun_prop⟩
    fun s => Subtype.ext (max_eq_left (by simp; linarith [s.2.2]))
  -- a point of positive height, or off the collar, lies in the interior
  have hmem : ∀ (y : W) (s : I), (y ∈ manifoldInterior 4 W ∨ (0 : ℝ) < s) →
      G (y, s) ∈ manifoldInterior 4 W := by
    intro y s hy
    refine mem_manifoldInterior_iff.2 fun hb => ?_
    by_cases hyk : y ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hyk
      rw [hGk] at hb
      have h0 : max (τ : ℝ) (s / 2) = 0 := congrArg Subtype.val (hkY _ _ hb)
      rcases hy with hy | hy
      · have hτ : τ = 0 := Subtype.ext (le_antisymm ((le_max_left _ _).trans h0.le) τ.2.1)
        rw [hτ, hk0] at hy
        exact mem_manifoldInterior_iff.1 hy q.2
      · linarith [(le_max_right (τ : ℝ) (s / 2)).trans h0.le]
    · rw [hGout y hyk] at hb
      exact hyk ⟨(⟨y, hb⟩, 0), hk0 _⟩
  refine ⟨k.comp u, G.comp ⟨Prod.swap, continuous_swap⟩, ⟨hk.isEmbedding.comp hu, ?_⟩, fun x => hk0 _,
    fun t x h => congrArg Subtype.val (hkY _ _ h), fun y => ?_, fun s y hy => hmem y s (.inl hy),
    fun y => hmem y 1 (.inr one_pos)⟩
  · convert hop
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨u p, p.1.2.2, rfl⟩
    · rintro ⟨⟨q, τ⟩, hτ, rfl⟩
      exact ⟨(⟨τ, τ.2.1, hτ⟩, j.symm q), congrArg k (Prod.ext (j.apply_symm_apply q) rfl)⟩
  · show G (y, 0) = y
    by_cases hyk : y ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hyk
      rw [hGk]
      exact congrArg k (Prod.ext rfl (Subtype.ext (by simpa using τ.2.1)))
    · exact hGout y hyk 0

/-- The interior of an `H₁`-bordism is path connected. -/
theorem pathConnectedSpace_manifoldInterior [ConnectedSpace M] [CompactSpace M]
    {i : C(M, W)} (hi : IsH1Bordism i) : PathConnectedSpace ↥(manifoldInterior 4 W) := by
  obtain ⟨c, H, -, -, -, hH0, hHint, hH1⟩ := exists_pushCollar hi
  have := hi.2.1
  have := hi.1.1.pathConnectedSpace
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  refine ⟨⟨⟨H (1, w), hH1 w⟩⟩, fun x y => ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined x.1 y.1
  let track : ∀ z : ↥(manifoldInterior 4 W), Joined z ⟨H (1, z.1), hH1 _⟩ := fun z =>
    ⟨{ toFun := fun s => ⟨H (s, z.1), hHint s _ z.2⟩
       source' := Subtype.ext (hH0 _)
       target' := rfl }⟩
  exact ((track x).trans ⟨γ.map
    (f := fun z => (⟨H (1, z), hH1 z⟩ : ↥(manifoldInterior 4 W))) (by fun_prop)⟩).trans
    (track y).symm

/-- The value of a coboundary on a cycle is zero. -/
theorem linearCombination_coboundary_eq_zero {X : Type} [TopologicalSpace X] {A : Type}
    [AddCommGroup A] {R : Type} [CommRing R] [Module R A] {n : ℕ} (f : singularCochain X A n)
    {d : singularChain X (n + 1)} (hd : singularChainBoundary X (n + 1) d = 0) :
    Finsupp.linearCombination ℤ (singularCoboundary R X A n f) d = 0 := by
  rw [linearCombination_singularCoboundary_eq, hd, map_zero]

/-- A cochain with value zero on every cycle is a coboundary. -/
theorem exists_coboundary_eq_of_forall_cycle {X : Type} [TopologicalSpace X] {A : Type}
    [AddCommGroup A] {R : Type} [CommRing R] [Module R A] (hA : Module.Baer ℤ A) {n : ℕ}
    {φ : singularCochain X A (n + 1)}
    (h : ∀ d, singularChainBoundary X (n + 1) d = 0 → Finsupp.linearCombination ℤ φ d = 0) :
    ∃ χ : singularCochain X A n, singularCoboundary R X A n χ = φ := by
  obtain ⟨χ, -, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := R) (S := (∅ : Set X)) hA
    fun d hd => h d (eq_zero_of_mem_singularChainsIn_empty rfl (mem_relativeCycles.1 hd))
  exact ⟨χ, hχ⟩

/-- Every `1`-cycle of an `H₁`-bordism is homologous to one of its boundary. -/
theorem exists_homologous_oneCycle {i : C(M, W)} (hi : IsH1Bordism i)
    {d : singularChain W 1} (hd : singularChainBoundary W 1 d = 0) :
    ∃ (e : singularChain M 1) (w : singularChain W 2),
      singularChainBoundary W 2 w = d - singularChainPush 1 i e := by
  obtain ⟨y, hy⟩ := hi.2.2.2.2.2 (cycleClass ℤ (singularChainComplexB ℤ W) 1
    ((singularChainLinearEquivFinsupp ℤ W 1).symm d))
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass (R := ℤ) 1 y
  obtain ⟨e, rfl⟩ := (singularChainLinearEquivFinsupp ℤ M 1).symm.surjective x
  have he : singularChainBoundary M 1 e = 0 := by
    have h1 := (isCycle_succ_iff ℤ 0 _).1 hx
    rw [← singularChainLinearEquivFinsupp_symm_singularChainBoundary] at h1
    exact (LinearEquiv.map_eq_zero_iff _).1 h1
  obtain ⟨w, hw⟩ := (cycleClass_symm_eq_iff d (singularChainPush 1 i e) hd (by
    rw [singularChainBoundary_singularChainPush, he, map_zero])).1
    (hy.symm.trans (homologyMap_cycleClass_symm i e he))
  exact ⟨e, w, hw⟩

variable [ConnectedSpace M] [CompactSpace M] {i : C(M, W)} (hi : IsH1Bordism i)
include hi

/-- A rational `1`-cocycle of the interior of an `H₁`-bordism with compact support bounds with
compact support. -/
theorem compactSupportCocycles_interior_one_le :
    compactSupportCocycles (univ : Set ↥(manifoldInterior 4 W)) 1 ≤
      compactSupportCoboundaries univ 1 := by
  obtain ⟨c, H, hc, hc0, hcb, -, -, -⟩ := exists_pushCollar hi
  have := hi.1.2.1
  have hW := hi.1.1
  have := hW.t2Space
  have hι := isOpenEmbedding_interiorInclusion hW
  have : IsTopologicalManifold 3 M := (hW.boundary (n := 3)).1.of_homeomorph
    (hi.2.2.1.toHomeomorph.trans (Homeomorph.setCongr hi.2.2.2.1)).symm
  have := this.pathConnectedSpace
  refine compactSupportCocycles_one_le (fun L hL => ?_) fun L hL φ hφ hφL => ?_
  · -- below some height the collar misses `L`
    obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (⟨0, left_mem_Ico.2 one_pos⟩ : Ico (0 : ℝ) 1)))
      (isCompact_univ (X := M)) ((hL.image (interiorInclusion W).continuous).isClosed.isOpen_compl
        |>.preimage c.continuous) (fun p hp hmem => by
        obtain ⟨z, -, hz⟩ := hmem
        obtain ⟨t, x⟩ := p
        obtain rfl : t = ⟨0, left_mem_Ico.2 one_pos⟩ := hp.1
        refine notMem_manifoldInterior (hi.2.2.2.1.subset ⟨x, rfl⟩) ?_
        rw [← hc0 x, ← hz]
        exact z.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu _ (h0u rfl)
    let N : Set W := c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) < δ} ×ˢ univ)
    have hN : IsOpen N :=
      hc.isOpenMap _ ((isOpen_lt continuous_subtype_val continuous_const).prod isOpen_univ)
    have hbN : boundary 4 W ⊆ N := fun y hy => by
      rw [← hi.2.2.2.1] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨(⟨0, left_mem_Ico.2 one_pos⟩, x), ⟨hδ, mem_univ x⟩, hc0 x⟩
    have hsub : ∀ p ∈ ({t : Ico (0 : ℝ) 1 | (t : ℝ) < δ} ×ˢ univ : Set (Ico (0 : ℝ) 1 × M)),
        c p ∉ interiorInclusion W '' L := fun p hp => huv ⟨hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg p.1.2.1]
      exact hp.1), hv (mem_univ _)⟩
    refine ⟨interiorInclusion W ⁻¹' Nᶜ, hι.isInducing.isCompact_preimage'
      hN.isClosed_compl.isCompact (fun y hy => ?_), fun y hy hyN => ?_, fun x hx y hy => ?_⟩
    · exact ⟨⟨y, mem_manifoldInterior_iff.2 fun hb => hy (hbN hb)⟩, rfl⟩
    · obtain ⟨p, hp, hpy⟩ := hyN
      exact hsub p hp ⟨y, hy, hpy.symm⟩
    simp only [mem_preimage, mem_compl_iff, not_not] at hx hy
    obtain ⟨⟨t, a⟩, hta, hx'⟩ := hx
    obtain ⟨⟨t', a'⟩, hta', hy'⟩ := hy
    have ht : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => notMem_manifoldInterior
      (y := x.1) (hi.2.2.2.1.subset ⟨a, by
        rw [← hc0 a, show x.1 = c (t, a) from hx'.symm]
        exact congrArg (fun s => c (s, a)) (Subtype.ext h)⟩) x.2
    have ht' : (0 : ℝ) < (t' : ℝ) := lt_of_le_of_ne t'.2.1 fun h => notMem_manifoldInterior
      (y := y.1) (hi.2.2.2.1.subset ⟨a', by
        rw [← hc0 a', show y.1 = c (t', a') from hy'.symm]
        exact congrArg (fun s => c (s, a')) (Subtype.ext h)⟩) y.2
    let γ := PathConnectedSpace.somePath a a'
    let τ : I → Ico (0 : ℝ) 1 := fun s => ⟨(1 - (s : ℝ)) * t + s * t',
      convex_Ico (0 : ℝ) 1 t.2 t'.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩
    have hτ : ∀ s, 0 < (τ s : ℝ) ∧ (τ s : ℝ) < δ := fun s =>
      convex_Ioo (0 : ℝ) δ ⟨ht, hta.1⟩ ⟨ht', hta'.1⟩ (by linarith [s.2.2]) s.2.1 (by ring)
    have hmem : ∀ s, c (τ s, γ s) ∈ manifoldInterior 4 W := fun s =>
      mem_manifoldInterior_iff.2 fun hb => (hτ s).1.ne' (hcb _ _ hb)
    refine ⟨{ toFun := fun s => ⟨c (τ s, γ s), hmem s⟩
              source' := Subtype.ext ?_
              target' := Subtype.ext ?_ }, fun s hs => ?_⟩
    · exact (congrArg c (Prod.ext (Subtype.ext (by simp [τ])) γ.source)).trans hx'
    · exact (congrArg c (Prod.ext (Subtype.ext (by simp [τ])) γ.target)).trans hy'
    · exact hsub (τ s, γ s) ⟨(hτ s).2, mem_univ _⟩ ⟨_, hs, rfl⟩
  · -- the cocycle extends by zero, and is zero on the loops of the boundary
    obtain ⟨φW, hφW, hδ, η, -, hη⟩ := exists_isVanishingOn_compl_image_extension hι hL hφL hφ
    refine mem_singularCoboundaries_succ_iff.2
      (exists_coboundary_eq_of_forall_cycle (Module.Baer.of_divisible ℚ) fun d hd => ?_)
    obtain ⟨e, w, hw⟩ := exists_homologous_oneCycle hi
      (d := singularChainPush 1 (interiorInclusion W) d) (by
        rw [singularChainBoundary_singularChainPush, hd, map_zero])
    have h1 := congrArg (Finsupp.linearCombination ℤ φW) hw
    rw [← linearCombination_singularCoboundary_eq (R := ℚ), hδ, linearCombination_zero_cochain,
      map_sub, linearCombination_singularChainPush (f := i),
      show φW ∘ singularSimplexMap 1 i = 0 from funext fun τ => hφW _ fun t => by
        rintro ⟨z, -, hz⟩
        refine notMem_manifoldInterior (y := z.1) ?_ z.2
        rw [← hi.2.2.2.1]
        exact ⟨SingularSimplex.toMap τ t, hz.symm⟩,
      linearCombination_zero_cochain, sub_zero, ← linearCombination_singularCochainMap_eq (R := ℚ),
      hη, linearCombination_add_cochain, linearCombination_coboundary_eq_zero η hd, add_zero] at h1
    exact h1.symm

/-- **The third cohomology of an `H₁`-bordism vanishes.** -/
theorem exists_coboundary_eq_three {φ : singularCochain W ℂ 3}
    (hφ : singularCoboundary ℂ W ℂ 3 φ = 0) :
    ∃ u : singularCochain W ℂ 2, singularCoboundary ℂ W ℂ 2 u = φ := by
  obtain ⟨c, H, -, -, -, hH0, hHint, hH1⟩ := exists_pushCollar hi
  have := hi.1.2.1
  have hW := hi.1.1
  have := hW.t2Space
  obtain ⟨O, hO⟩ := hi.1.exists_isOrientation
  refine exists_coboundary_eq_of_forall_cycle (Module.Baer.of_divisible ℂ) fun d hd => ?_
  -- rational cocycles vanish on the cycle pushed into the interior
  have key : ∀ ψ ∈ cocyclesOn (univ : Set W) 3, Finsupp.linearCombination ℤ ψ d = 0 := by
    intro ψ hψ
    let P : C(W, ↥(manifoldInterior 4 W)) :=
      ⟨fun y => ⟨H (1, y), hH1 y⟩, by fun_prop⟩
    let ψY := singularCochainMap ℚ ℚ 3 (interiorInclusion W) ψ
    have hψY : singularCoboundary ℚ ↥(manifoldInterior 4 W) ℚ 3 ψY = 0 := by
      rw [cocyclesOn_univ] at hψ
      rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 hψ, map_zero]
    obtain ⟨β, hβ⟩ : ∃ β, singularCoboundary ℚ _ ℚ 2 β = ψY := by
      have h := (Oriented.isPoincareDualityOn_univ hO (by norm_num)).mem_coboundariesOn
        (ψ := ψY) (by rw [cocyclesOn_univ]; exact hψY) fun q hq χ hχ => by
          obtain rfl : q = 1 := by omega
          exact Oriented.cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO isOpen_univ
            (by norm_num) (by rw [cocyclesOn_univ]; exact hψY)
            (compactSupportCocycles_interior_one_le hi hχ)
      rw [coboundariesOn_univ] at h
      exact mem_singularCoboundaries_succ_iff.1 h
    have h0 := linearCombination_singularChainPush_eq_of_homotopy H (fun _ => mem_univ _) hψ hd
    rw [show homotopySlice H 1 = (interiorInclusion W).comp P from
        ContinuousMap.ext fun y => rfl,
      show homotopySlice H 0 = ContinuousMap.id W from ContinuousMap.ext hH0,
      singularChainPush_comp, ← linearCombination_singularCochainMap_eq (R := ℚ),
      show singularCochainMap ℚ ℚ 3 (interiorInclusion W) ψ = ψY from rfl, ← hβ,
      linearCombination_coboundary_eq_zero β (by
        rw [singularChainBoundary_singularChainPush, hd, map_zero]),
      show singularChainPush 3 (ContinuousMap.id W) d = d from Finsupp.mapDomain_id] at h0
    exact h0.symm
  obtain ⟨k, hk, A, -, hA⟩ := exists_zsmul_eq_boundary_of_forall_cocyclesOn key
  have h1 := congrArg (Finsupp.linearCombination ℤ φ) hA
  rw [← linearCombination_singularCoboundary_eq (R := ℂ), hφ, linearCombination_zero_cochain,
    map_zsmul] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left hk

end FarTopology.Rho

end
