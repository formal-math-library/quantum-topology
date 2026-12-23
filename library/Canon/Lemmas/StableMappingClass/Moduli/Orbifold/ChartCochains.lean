/-
Rational cochains on the target of an orbifold chart and on its domain.
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.MayerVietorisDuality
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Chart
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.RelativeCochains
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Relative

/-!
# Cochains along an orbifold chart

Through the transfer for pairs, a rational cochain on a pair of open subsets of the target of a
chart which kills the images of the relative cycles of the domain kills all relative cycles, and a
cochain on the preimages descends: some cochain below has, on the image of a relative cycle, the
value of the given one on the sum of the translates.  For the complements of compact sets this
gives exactness and descent of cocycles with compact support.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.translateSum`: the sum of the translates of a cochain.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.linearCombination_eq_zero_of_forall`: exactness.
* `StableMappingClass.Moduli.OrbifoldChart.exists_descent`: descent.
* `StableMappingClass.Moduli.OrbifoldChart.mem_compactSupportCoboundaries_of_map`,
  `StableMappingClass.Moduli.OrbifoldChart.exists_descent_compactSupport`: with compact supports.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology

noncomputable section

namespace StableMappingClass.Moduli.OrbifoldChart

variable {d : ℕ} {X : Type} [TopologicalSpace X] (c : OrbifoldChart d X)

instance : Fintype c.G :=
  Fintype.ofFinite c.G

/-- A group element in the real coordinates. -/
def realAct (γ : c.G) : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
  ((realCoord d : (Fin d → ℂ) →L[ℝ] _).comp
    (((c.act γ : (Fin d → ℂ) →L[ℂ] _)).restrictScalars ℝ)).comp
      ((realCoord d).symm : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] _)

/-- The coordinates are equivariant. -/
theorem coord_smul (γ : c.G) (v : c.source) : c.coord (γ • v) = c.realAct γ (c.coord v) := by
  change realCoord d (c.act γ (v : Fin d → ℂ)) =
    realCoord d (c.act γ ((realCoord d).symm (realCoord d v)))
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The sum of the translates of a cochain of the domain. -/
def translateSum (k : ℕ) : singularCochain c.source ℚ k →ₗ[ℚ] singularCochain c.source ℚ k :=
  ∑ γ : c.G, singularCochainMap ℚ ℚ k (translateMap c.G γ)

/-- The value of the sum of the translates is the value on the sum of the translates. -/
theorem linearCombination_translateSum (k : ℕ) (φ : singularCochain c.source ℚ k)
    (b : singularChain c.source k) :
    Finsupp.linearCombination ℤ (c.translateSum k φ) b =
      Finsupp.linearCombination ℤ φ (transferSum c.G k b) := by
  classical
  rw [transferSum_apply, map_sum, translateSum, LinearMap.sum_apply]
  refine Finset.induction_on Finset.univ (by simp) fun γ s hγ h => ?_
  rw [Finset.sum_insert hγ, Finset.sum_insert hγ, linearCombination_add_cochain,
    linearCombination_singularCochainMap_eq, h]

section Pairs

variable {W A : Set X} {k : ℕ}

/-- **Exactness.**  A cochain on a pair of open subsets of the target which kills the images of
the relative cycles of the preimages kills the relative cycles. -/
theorem linearCombination_eq_zero_of_forall (hA : IsOpen A) (hW : IsOpen W) (hAW : A ⊆ W)
    (hWc : W ⊆ c.target) {φ : singularCochain X ℚ k} (hφA : IsVanishingOn φ A)
    (hφW : IsVanishingOn (singularCoboundary ℚ X ℚ k φ) W)
    (h : ∀ b ∈ singularChainsIn c.source (c.map ⁻¹' W) k,
      singularChainBoundary c.source k b ∈ singularChainsIn c.source (c.map ⁻¹' A) (k - 1) →
      Finsupp.linearCombination ℤ φ (singularChainPush k c.map b) = 0)
    {z : singularChain X k} (hz : z ∈ singularChainsIn X W k)
    (hdz : singularChainBoundary X k z ∈ singularChainsIn X A (k - 1)) :
    Finsupp.linearCombination ℤ φ z = 0 := by
  obtain ⟨N, hN, b, hb, hdb, r, hr, u, hu, hNz⟩ := exists_relativeCycle_lift
    (G := c.G) (L := c.realAct) c.isOpenEmbedding_coord c.coord_smul (q := c.map)
    c.isOpenMap_map c.map_eq_iff hA hW hAW (hWc.trans c.range_map.symm.subset) hz hdz
  have e := congrArg (Finsupp.linearCombination ℤ φ) hNz
  rw [map_add, map_add, map_zsmul, h b hb hdb, hφA.linearCombination_eq_zero hu,
    show Finsupp.linearCombination ℤ φ (succBoundary X k r) = 0 by
      rw [succBoundary, ← linearCombination_singularCoboundary_eq (R := ℚ)]
      exact hφW.linearCombination_eq_zero hr,
    add_zero, add_zero, smul_eq_zero] at e
  exact e.resolve_left hN

/-- **Descent.**  For a cochain on the preimages of a pair of open subsets of the target there is
a cochain of the pair whose value on the image of a relative cycle is the value of the given one
on the sum of the translates. -/
theorem exists_descent (hA : IsOpen A) (hW : IsOpen W) (hAW : A ⊆ W) (hWc : W ⊆ c.target)
    {φ : singularCochain c.source ℚ k} (hφA : IsVanishingOn φ (c.map ⁻¹' A))
    (hφW : IsVanishingOn (singularCoboundary ℚ c.source ℚ k φ) (c.map ⁻¹' W)) :
    ∃ ψ : singularCochain X ℚ k, IsVanishingOn ψ A ∧
      IsVanishingOn (singularCoboundary ℚ X ℚ k ψ) W ∧
      ∀ b ∈ singularChainsIn c.source (c.map ⁻¹' W) k,
        singularChainBoundary c.source k b ∈ singularChainsIn c.source (c.map ⁻¹' A) (k - 1) →
        Finsupp.linearCombination ℤ ψ (singularChainPush k c.map b) =
          Finsupp.linearCombination ℤ φ (transferSum c.G k b) := by
  classical
  -- a lift of a multiple `N • z` of a relative cycle `z`
  let IsLift : singularChain X k → ℤ → singularChain c.source k → Prop := fun z N b =>
    b ∈ singularChainsIn c.source (c.map ⁻¹' W) k ∧
      singularChainBoundary c.source k b ∈ singularChainsIn c.source (c.map ⁻¹' A) (k - 1) ∧
      ∃ r ∈ singularChainsIn X W (k + 1), ∃ u ∈ singularChainsIn X A k,
        N • z = singularChainPush k c.map b + succBoundary X k r + u
  let val : singularChain c.source k → ℚ := fun b =>
    Finsupp.linearCombination ℤ φ (transferSum c.G k b)
  have huniq : ∀ z N b N' b', IsLift z N b → IsLift z N' b' →
      (N' : ℚ) * val b = N * val b' := by
    rintro z N b N' b' ⟨hb, hdb, r, hr, u, hu, e⟩ ⟨hb', hdb', r', hr', u', hu', e'⟩
    have hcu : singularChainPush k c.map (N' • b - N • b') =
        succBoundary X k (N • r' - N' • r) + (N • u' - N' • u) := by
      have h1 : N' • (N • z) = N • (N' • z) := smul_comm N' N z
      rw [e, e', smul_add, smul_add, smul_add, smul_add] at h1
      rw [map_sub, map_sub, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
        ← sub_eq_zero, ← sub_eq_zero.2 h1]
      abel
    obtain ⟨M, hM, w, hw, v, hv, ev⟩ := exists_relativeBoundary_transferSum
      (G := c.G) (L := c.realAct) c.isOpenEmbedding_coord c.coord_smul (q := c.map)
      c.isOpenMap_map c.map_eq_iff hA hW hAW (hWc.trans c.range_map.symm.subset)
      (Submodule.sub_mem _ (Submodule.smul_mem _ N' hb) (Submodule.smul_mem _ N hb'))
      (by
        rw [map_sub, map_zsmul, map_zsmul]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ N' hdb) (Submodule.smul_mem _ N hdb'))
      (Submodule.sub_mem _ (Submodule.smul_mem _ N hr') (Submodule.smul_mem _ N' hr))
      (Submodule.sub_mem _ (Submodule.smul_mem _ N hu') (Submodule.smul_mem _ N' hu)) hcu
    have e2 := congrArg (Finsupp.linearCombination ℤ φ) ev
    rw [map_add, hφA.linearCombination_eq_zero hv,
      show Finsupp.linearCombination ℤ φ (succBoundary c.source k w) = 0 by
        rw [succBoundary, ← linearCombination_singularCoboundary_eq (R := ℚ)]
        exact hφW.linearCombination_eq_zero hw,
      add_zero, map_zsmul, eq_comm, smul_eq_zero] at e2
    have e3 := e2.resolve_left hM
    rw [map_sub, map_zsmul, map_zsmul, map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
      sub_eq_zero] at e3
    exact e3
  let f : singularChain X k → ℚ := fun z =>
    if h : ∃ (N : ℤ) (b : _), N ≠ 0 ∧ IsLift z N b then val h.choose_spec.choose / h.choose else 0
  have hf : ∀ z N b, N ≠ 0 → IsLift z N b → f z = val b / N := by
    intro z N b hN hl
    have h : ∃ (N : ℤ) (b : _), N ≠ 0 ∧ IsLift z N b := ⟨N, b, hN, hl⟩
    rw [show f z = val h.choose_spec.choose / h.choose from dif_pos h,
      div_eq_div_iff (Int.cast_ne_zero.2 h.choose_spec.choose_spec.1) (Int.cast_ne_zero.2 hN),
      mul_comm _ (N : ℚ), mul_comm _ (h.choose : ℚ)]
    exact huniq z _ _ _ _ h.choose_spec.choose_spec.2 hl
  have hadd : ∀ z z', z ∈ singularChainsIn X W k →
      singularChainBoundary X k z ∈ singularChainsIn X A (k - 1) → z' ∈ singularChainsIn X W k →
      singularChainBoundary X k z' ∈ singularChainsIn X A (k - 1) → f (z + z') = f z + f z' := by
    intro z z' hz hdz hz' hdz'
    obtain ⟨N, hN, b, hb⟩ := exists_relativeCycle_lift
      (G := c.G) (L := c.realAct) c.isOpenEmbedding_coord c.coord_smul (q := c.map)
      c.isOpenMap_map c.map_eq_iff hA hW hAW (hWc.trans c.range_map.symm.subset) hz hdz
    obtain ⟨N', hN', b', hb'⟩ := exists_relativeCycle_lift
      (G := c.G) (L := c.realAct) c.isOpenEmbedding_coord c.coord_smul (q := c.map)
      c.isOpenMap_map c.map_eq_iff hA hW hAW (hWc.trans c.range_map.symm.subset) hz' hdz'
    have hNQ : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 hN
    have hN'Q : (N' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hN'
    rw [hf z N b hN hb, hf z' N' b' hN' hb',
      hf (z + z') (N * N') (N' • b + N • b') (mul_ne_zero hN hN') ?_]
    · simp only [val, map_add, map_zsmul, zsmul_eq_mul, Int.cast_mul]
      field_simp
    · obtain ⟨hb, hdb, r, hr, u, hu, e⟩ := hb
      obtain ⟨hb', hdb', r', hr', u', hu', e'⟩ := hb'
      refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ hb'), by
        rw [map_add, map_zsmul, map_zsmul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hdb) (Submodule.smul_mem _ _ hdb'),
        N' • r + N • r', Submodule.add_mem _ (Submodule.smul_mem _ _ hr)
          (Submodule.smul_mem _ _ hr'), N' • u + N • u',
        Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hu'), ?_⟩
      rw [smul_add, show (N * N') • z = N' • (N • z) by rw [smul_smul, mul_comm],
        mul_smul, e, e', map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul]
      module
  have hfA : ∀ u ∈ singularChainsIn X A k, f u = 0 := by
    intro u hu
    rw [hf u 1 0 one_ne_zero ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _,
      0, Submodule.zero_mem _, u, hu, by rw [map_zero, map_zero, one_smul, add_zero, zero_add]⟩]
    simp [val]
  have hfb : ∀ w ∈ singularChainsIn X W (k + 1), f (singularChainBoundary X (k + 1) w) = 0 := by
    intro w hw
    rw [hf _ 1 0 one_ne_zero ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _,
      w, hw, 0, Submodule.zero_mem _, by rw [map_zero, one_smul, zero_add, add_zero]; rfl⟩]
    simp [val]
  obtain ⟨ψ, hψA, hψW, hψ⟩ := exists_cochain_of_relativeCycles hAW f hadd hfA hfb
  refine ⟨ψ, hψA, hψW, fun b hb hdb => ?_⟩
  rw [hψ _ (singularChainPush_mem_singularChainsIn k c.map (fun _ h => h) hb) (by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ c.map (fun _ h => h) hdb),
    hf _ 1 b one_ne_zero ⟨hb, hdb, 0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by
      rw [one_smul, map_zero, add_zero, add_zero]⟩]
  simp [val]

end Pairs

section CompactSupport

variable [T2Space X] {W K : Set X} {q : ℕ}

omit [T2Space X] in
/-- A chain of the domain with boundary off the preimage of `K` has its boundary in the preimage
of the complement of `K` in the target. -/
theorem boundary_mem_preimage_diff {b : singularChain c.source q}
    (hdb : singularChainBoundary c.source q b ∈ singularChainsIn c.source (c.map ⁻¹' K)ᶜ (q - 1)) :
    singularChainBoundary c.source q b ∈
      singularChainsIn c.source (c.map ⁻¹' (c.target \ K)) (q - 1) :=
  singularChainsIn_mono (show (c.map ⁻¹' K)ᶜ ⊆ c.map ⁻¹' (c.target \ K) from fun v hv =>
    ⟨c.range_map.subset (mem_range_self v), hv⟩) _ hdb

/-- **Exactness with compact supports.**  A cocycle with compact support in an open subset of the
target whose pull-back to the domain is a coboundary with compact support is one. -/
theorem mem_compactSupportCoboundaries_of_map (hWc : W ⊆ c.target)
    {φ : singularCochain X ℚ q} (hφ : φ ∈ compactSupportCocycles W q)
    (h : singularCochainMap ℚ ℚ q c.map φ ∈ compactSupportCoboundaries (c.map ⁻¹' W) q) :
    φ ∈ compactSupportCoboundaries W q := by
  obtain ⟨K₀, hK₀, hK₀W, hφK₀⟩ := hφ.1
  obtain ⟨K, hK, hKW, hφK, hval⟩ : ∃ K : Set X, IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ ∧
      ∀ b : singularChain c.source q,
        singularChainBoundary c.source q b ∈ singularChainsIn c.source (c.map ⁻¹' K)ᶜ (q - 1) →
        Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ q c.map φ) b = 0 := by
    cases q with
    | zero =>
      refine ⟨K₀, hK₀, hK₀W, hφK₀, fun b _ => ?_⟩
      rw [mem_compactSupportCoboundaries_zero.1 h]
      exact linearCombination_zero_cochain b
    | succ m =>
      obtain ⟨β, ⟨C, hC, hCW, hβC⟩, hβ⟩ := mem_compactSupportCoboundaries_succ.1 h
      refine ⟨K₀ ∪ c.map '' C, hK₀.union (hC.image c.map.continuous),
        union_subset hK₀W (image_subset_iff.2 hCW),
        hφK₀.mono (compl_subset_compl.2 subset_union_left), fun b hdb => ?_⟩
      rw [← hβ, linearCombination_singularCoboundary_eq]
      exact hβC.linearCombination_eq_zero (singularChainsIn_mono (compl_subset_compl.2
        fun v hv => Or.inr (mem_image_of_mem _ hv)) _ hdb)
  refine mem_compactSupportCoboundaries_of_forall hK hKW fun z hdz => ?_
  obtain ⟨z', hz', hzz'⟩ :=
    exists_mem_homologousRel hK.isClosed c.isOpen_target (hKW.trans hWc) hdz
  rw [hzz'.linearCombination_eq hφK (mem_compactSupportCocycles.1 hφ).2]
  refine c.linearCombination_eq_zero_of_forall (A := c.target \ K)
    (c.isOpen_target.sdiff hK.isClosed) c.isOpen_target sdiff_subset Subset.rfl
    (hφK.mono fun x hx => hx.2)
    (by rw [(mem_compactSupportCocycles.1 hφ).2]; exact isVanishingOn_zero _ _)
    (fun b _ hdb => ?_) hz'
    (mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn hz')
      (boundary_mem_of_homologousRel hdz hzz'))
  rw [← linearCombination_singularCochainMap_eq (R := ℚ)]
  exact hval b (singularChainsIn_mono (fun v hv => hv.2) _ hdb)

/-- **Descent with compact supports.**  A cocycle of the domain which vanishes off the preimage
of the compact subset `K` of the target has, below, a cocycle vanishing off `K` whose value on
the image of a relative cycle is its value on the sum of the translates. -/
theorem exists_descent_compactSupport (hK : IsCompact K) (hKc : K ⊆ c.target)
    {φ : singularCochain c.source ℚ q} (hφK : IsVanishingOn φ (c.map ⁻¹' K)ᶜ)
    (hφ : singularCoboundary ℚ c.source ℚ q φ = 0) :
    ∃ ψ : singularCochain X ℚ q, singularCoboundary ℚ X ℚ q ψ = 0 ∧ IsVanishingOn ψ Kᶜ ∧
      ∀ b, singularChainBoundary c.source q b ∈
          singularChainsIn c.source (c.map ⁻¹' K)ᶜ (q - 1) →
        Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ q c.map ψ) b =
          Finsupp.linearCombination ℤ (c.translateSum q φ) b := by
  obtain ⟨ψ₀, hψ₀A, hψ₀W, hψ₀⟩ := c.exists_descent (W := c.target) (A := c.target \ K)
    (c.isOpen_target.sdiff hK.isClosed) c.isOpen_target sdiff_subset Subset.rfl
    (φ := φ) (hφK.mono fun v hv => hv.2) (by rw [hφ]; exact isVanishingOn_zero _ _)
  obtain ⟨Ψ, hΨ, hΨ₀, hΨK⟩ := exists_mem_cocyclesOn_union_of_isVanishingOn_sub c.isOpen_target
    hK.isClosed.isOpen_compl (mem_cocyclesOn.2 hψ₀W) (Submodule.zero_mem _)
    (by rw [sub_zero]; exact hψ₀A.mono fun x hx => ⟨hx.1, hx.2⟩)
  have hcov : c.target ∪ Kᶜ = univ :=
    eq_univ_of_forall fun x => (em (x ∈ K)).imp (fun hx => hKc hx) id
  rw [hcov, mem_cocyclesOn, isVanishingOn_univ_iff] at hΨ
  rw [sub_zero] at hΨK
  refine ⟨Ψ, hΨ, hΨK, fun b hdb => ?_⟩
  have hb : b ∈ singularChainsIn c.source (c.map ⁻¹' c.target) q :=
    (mem_singularChainsIn_iff b).2 fun _ _ _ => c.range_map.subset (mem_range_self _)
  rw [linearCombination_singularCochainMap_eq, c.linearCombination_translateSum,
    ← hψ₀ b hb (c.boundary_mem_preimage_diff hdb)]
  have h := hΨ₀.linearCombination_eq_zero (singularChainPush_mem_singularChainsIn q c.map
    (fun _ h => h) hb)
  rwa [linearCombination_sub_cochain, sub_eq_zero] at h

end CompactSupport

end StableMappingClass.Moduli.OrbifoldChart
