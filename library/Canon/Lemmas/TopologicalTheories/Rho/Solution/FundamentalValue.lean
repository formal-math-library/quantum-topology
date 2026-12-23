/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Duality.LocallyConstantFactor
import Canon.Lemmas.Duality.Oriented.CompactExtension
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.Duality.SmallCochains

/-!
# The value on a fundamental cycle

Let a path connected oriented `n`-manifold `Y` be openly embedded in a space `X`, and let `z` be an
`n`-chain with boundary off it which generates the local homology at one of its points. By
Poincaré duality the top cohomology with compact support of `Y` is one-dimensional, so the value on
`z` of a cocycle supported in a compact subset of `Y` is a fixed nonzero multiple of its value on
the orientation.

## Main results

* `FarTopology.Rho.mem_compactSupportCoboundaries_of_value_eq_zero`.
* `FarTopology.Rho.exists_value_eq_mul`.
* `FarTopology.Rho.exists_value_eq_smul`: the same with values in a rational vector space.
-/

open Set Topology CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace FarTopology.Rho

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {n : ℕ}
  {O : singularChain Y n → Y → Prop}

/-- A cocycle supported in a compact set has the same value on all its fundamental chains. -/
theorem value_eq_of_fundamentalChains (hO : IsOrientation O) {K : Set Y} (hK : IsCompact K)
    {φ : singularCochain Y ℚ n} (hφ : singularCoboundary ℚ Y ℚ n φ = 0) (hφK : IsVanishingOn φ Kᶜ)
    {z z' : singularChain Y n} (hz : IsOrientedFundamentalChain O K z)
    (hz' : IsOrientedFundamentalChain O K z') :
    Finsupp.linearCombination ℤ φ z = Finsupp.linearCombination ℤ φ z' := by
  obtain ⟨w, u, hu, hw⟩ := hz'.homologousRel hO hK hz
  have h := congrArg (Finsupp.linearCombination ℤ φ) hw
  rw [← linearCombination_singularCoboundary_eq (R := ℚ), hφ, linearCombination_zero_cochain,
    map_sub, map_sub, hφK.linearCombination_eq_zero hu, sub_zero] at h
  exact sub_eq_zero.1 h.symm

/-- At every point of an oriented manifold some cocycle supported at the point has value one on the
orientation. -/
theorem exists_point_cocycle (hO : IsOrientation O) (hn : n ≠ 0) (x : Y) :
    ∃ φ : singularCochain Y ℚ n, IsVanishingOn φ {x}ᶜ ∧ singularCoboundary ℚ Y ℚ n φ = 0 ∧
      ∃ z, IsOrientedFundamentalChain O {x} z ∧ Finsupp.linearCombination ℤ φ z = 1 := by
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (isCompact_singleton (x := x))
  have hex : ∀ c : relativeCycles Y {x}ᶜ n,
      ∃ k : ℤ, HomologousRel {x}ᶜ (c : singularChain Y n) (k • z) := fun c =>
    hO.exists_homologousRel_zsmul hn (hz.2 x rfl) c c.2
  choose deg hdeg using hex
  have huniq : ∀ (c : relativeCycles Y {x}ᶜ n) (k : ℤ),
      HomologousRel {x}ᶜ (c : singularChain Y n) (k • z) → deg c = k :=
    fun c k hk => hO.eq_of_homologousRel_zsmul hn (hz.2 x rfl) ((hdeg c).symm.trans hk)
  have hadd : ∀ c c', deg (c + c') = deg c + deg c' := fun c c' =>
    huniq _ _ (by rw [add_smul]; exact (hdeg c).add (hdeg c'))
  obtain ⟨φ, hφS, hφ, hφl⟩ := exists_isVanishingOn_cocycle_eq (R := ℚ)
    (Module.Baer.of_divisible ℚ)
    ((Int.castAddHom ℚ).comp (AddMonoidHom.mk' deg hadd)).toIntLinearMap
    (fun c hc => Int.cast_eq_zero.2 (huniq c 0 (by
      rw [zero_smul]
      exact HomologousRel.of_mem hc)))
    (fun w c hc => Int.cast_eq_zero.2 (huniq c 0 (by
      rw [zero_smul, hc]
      exact ⟨-w, 0, Submodule.zero_mem _, by rw [map_neg, sub_zero, zero_sub]⟩)))
  refine ⟨φ, hφS, hφ, z, hz, (hφl ⟨z, hz.1⟩).trans ?_⟩
  exact Int.cast_eq_one.2 (huniq _ 1 (by rw [one_smul]; exact HomologousRel.refl _ _))

variable [PathConnectedSpace Y]

/-- On a path connected oriented manifold a top cocycle with compact support and value zero on the
orientation bounds with compact support. -/
theorem mem_compactSupportCoboundaries_of_value_eq_zero (hO : IsOrientation O) (hn : n ≠ 0)
    {φ : singularCochain Y ℚ n} (hφ : singularCoboundary ℚ Y ℚ n φ = 0) {K : Set Y}
    (hK : IsCompact K) (hφK : IsVanishingOn φ Kᶜ) {zK : singularChain Y n}
    (hzK : IsOrientedFundamentalChain O K zK) (h0 : Finsupp.linearCombination ℤ φ zK = 0) :
    φ ∈ compactSupportCoboundaries (univ : Set Y) n := by
  by_contra hne
  obtain ⟨l, hlφ, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  obtain ⟨ψ, hψ, hψl⟩ := (Oriented.isPoincareDualityOn_univ hO hn).exists_cupPairing_eq
    (j := 0) (Nat.zero_add n) l fun x hx => by
      have := Submodule.mem_map_of_mem (f := l) hx
      rwa [hl, Submodule.mem_bot] at this
  refine hlφ ?_
  rw [← hψl φ ⟨⟨K, hK, subset_univ _, hφK⟩, hφ⟩,
    Oriented.cupPairing_eq hO isOpen_univ (Nat.zero_add n) hψ hφ hK (subset_univ _) hφK
      ((mem_singularChainsIn_iff zK).2 fun _ _ _ => mem_univ _) hzK, cochainCupAux_zero_left]
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  rw [cocyclesOn_univ] at hψ
  have hconst : ∀ y, ψ (SingularSimplex.vertexAt y) = ψ (SingularSimplex.vertexAt y₀) := fun y => by
    have h1 := congrFun (LinearMap.mem_ker.1 hψ)
      (SingularSimplex.ofPath (PathConnectedSpace.somePath y₀ y))
    rw [singularCoboundary_zero_apply, SingularSimplex.δ_zero_ofPath,
      SingularSimplex.δ_one_ofPath] at h1
    exact sub_eq_zero.1 h1
  rw [show scaleCochain (fun x => ψ (SingularSimplex.vertexAt x)) φ =
      ψ (SingularSimplex.vertexAt y₀) • φ from funext fun s => by
    rw [scaleCochain, hconst]; rfl, linearCombination_smul_cochain, h0, smul_zero]

variable {X : Type} [TopologicalSpace X] [T2Space X] {ι : C(Y, X)}

/-- **The value on a generating chain** of the cocycles supported in compact subsets of an openly
embedded oriented manifold is a nonzero multiple of the value on the orientation. -/
theorem exists_value_eq_mul {d : ℕ} {O : singularChain Y (d + 1) → Y → Prop}
    (hO : IsOrientation O) (hι : IsOpenEmbedding ι) {z : singularChain X (d + 1)} {S : Set X}
    (hzS : singularChainBoundary X (d + 1) z ∈ singularChainsIn X S d)
    (hS : Disjoint S (range ι)) (x : Y)
    (hgen : ∀ c : singularChain X (d + 1),
      singularChainBoundary X (d + 1) c ∈ singularChainsIn X {ι x}ᶜ d →
        ∃ (m : ℤ) (w : singularChain X (d + 2)) (u : singularChain X (d + 1)),
          u ∈ singularChainsIn X {ι x}ᶜ (d + 1) ∧
            singularChainBoundary X (d + 2) w = c - m • z - u) :
    ∃ r : ℚ, r ≠ 0 ∧ ∀ (K : Set Y), IsCompact K → ∀ ω : singularCochain X ℚ (d + 1),
      singularCoboundary ℚ X ℚ (d + 1) ω = 0 → IsVanishingOn ω (ι '' K)ᶜ →
        ∀ zK, IsOrientedFundamentalChain O K zK → Finsupp.linearCombination ℤ ω z =
          r * Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ (d + 1) ι ω) zK := by
  obtain ⟨φ₀, hφ₀, K₀, z₀, hK₀, hK₀x, hφ₀K, -, hz₀, hφ₀1⟩ :=
    Oriented.exists_compactSupportCocycle_linearCombination_eq_one hO (Nat.succ_ne_zero d)
      isOpen_univ ⟨x, mem_univ x⟩
  obtain ⟨ω₀, hω₀K, hω₀, η₀, hη₀, hpull₀⟩ :=
    exists_isVanishingOn_compl_image_extension hι hK₀ hφ₀K hφ₀.2
  -- the value of the pulled back extension on a fundamental chain of a larger compact set
  have hval₀ : ∀ {L : Set Y}, K₀ ⊆ L → ∀ zL, IsOrientedFundamentalChain O L zL →
      Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ (d + 1) ι ω₀) zL = 1 :=
        fun hL zL hzL => by
    rw [hpull₀, linearCombination_add_cochain, linearCombination_singularCoboundary_eq,
      hη₀.linearCombination_eq_zero (singularChainsIn_mono (compl_subset_compl.2 hL) _ hzL.1),
      add_zero, ← hφ₀1]
    refine value_eq_of_fundamentalChains hO hK₀ hφ₀.2 hφ₀K (hzL.mono hL) hz₀
  -- every supported cocycle is a multiple of that one up to a supported coboundary
  have key : ∀ (K : Set Y), IsCompact K → ∀ ω : singularCochain X ℚ (d + 1),
      singularCoboundary ℚ X ℚ (d + 1) ω = 0 → IsVanishingOn ω (ι '' K)ᶜ →
        ∀ zK, IsOrientedFundamentalChain O K zK → Finsupp.linearCombination ℤ ω z =
          Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ (d + 1) ι ω) zK *
            Finsupp.linearCombination ℤ ω₀ z := by
    intro K hK ω hω hωK zK hzK
    have hL : IsCompact (K ∪ K₀) := hK.union hK₀
    obtain ⟨zL, hzL⟩ := exists_isOrientedFundamentalChain hO hL
    let ωY := singularCochainMap ℚ ℚ (d + 1) ι ω
    have hωY : singularCoboundary ℚ Y ℚ (d + 1) ωY = 0 := by
      rw [← singularCochainMap_singularCoboundary, hω, map_zero]
    have hωYK : IsVanishingOn ωY Kᶜ := by
      have h := IsVanishingOn.singularCochainMap ℚ ι hωK
      rwa [preimage_compl, preimage_image_eq _ hι.injective] at h
    set v := Finsupp.linearCombination ℤ ωY zK
    have hv : Finsupp.linearCombination ℤ ωY zL = v :=
      value_eq_of_fundamentalChains hO hK hωY hωYK (hzL.mono subset_union_left) hzK
    let D := ω - v • ω₀
    have hDK : IsVanishingOn D (ι '' (K ∪ K₀))ᶜ :=
      (hωK.mono (compl_subset_compl.2 (image_mono subset_union_left))).sub
        fun σ hσ => by
          rw [Pi.smul_apply, (hω₀K.mono (compl_subset_compl.2
            (image_mono subset_union_right))) σ hσ, smul_zero]
    let DY := singularCochainMap ℚ ℚ (d + 1) ι D
    have hDY : DY = ωY - v • singularCochainMap ℚ ℚ (d + 1) ι ω₀ := by
      simp only [DY, D, map_sub, map_smul]
      rfl
    have hDδ : singularCoboundary ℚ X ℚ (d + 1) D = 0 := by
      simp [D, hω, hω₀]
    have hmem := mem_compactSupportCoboundaries_of_value_eq_zero hO (Nat.succ_ne_zero d)
      (φ := DY) (by rw [← singularCochainMap_singularCoboundary, hDδ, map_zero]) hL
      (by
        have h := IsVanishingOn.singularCochainMap ℚ ι hDK
        rwa [preimage_compl, preimage_image_eq _ hι.injective] at h) hzL (by
        rw [hDY, linearCombination_sub_cochain, linearCombination_smul_cochain, hv,
          hval₀ subset_union_right zL hzL, smul_eq_mul, mul_one, sub_self])
    obtain ⟨η, ⟨Kη, hKη, -, hη⟩, hηD⟩ := hmem
    -- the primitive extended by zero
    classical
    let lift : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋d⦌,
        (∀ t, SingularSimplex.toMap σ t ∈ range ι) → (TopCat.toSSet.obj (TopCat.of Y)) _⦋d⦌ :=
      fun σ hσ => SingularSimplex.ofMap ((hι.isEmbedding.toHomeomorph.symm :
        C(range ι, Y)).comp ⟨fun t => ⟨SingularSimplex.toMap σ t, hσ t⟩, by fun_prop⟩)
    let ηX : singularCochain X ℚ d := fun σ =>
      if h : ∀ t, SingularSimplex.toMap σ t ∈ range ι then η (lift σ h) else 0
    have hlift : ∀ σ h t, ι (SingularSimplex.toMap (lift σ h) t) = SingularSimplex.toMap σ t :=
      fun σ h t => by
        simp only [lift, SingularSimplex.toMap_ofMap, ContinuousMap.comp_apply]
        exact congrArg Subtype.val (hι.isEmbedding.toHomeomorph.apply_symm_apply _)
    have hηι : singularCochainMap ℚ ℚ d ι ηX = η := funext fun τ => by
      have h : ∀ t, SingularSimplex.toMap (singularSimplexMap d ι τ) t ∈ range ι := fun t =>
        ⟨_, rfl⟩
      show ηX (singularSimplexMap d ι τ) = η τ
      rw [show ηX (singularSimplexMap d ι τ) = η (lift _ h) from dif_pos h]
      exact congrArg η (SingularSimplex.ext_toMap fun t => hι.injective (hlift _ h t))
    have hηX : IsVanishingOn ηX (ι '' Kη)ᶜ := fun σ hσ => by
      show dite _ _ _ = _
      split_ifs with h
      · exact hη _ fun t ht => hσ t ⟨_, ht, hlift σ h t⟩
      · rfl
    have hsub : ι '' (K ∪ K₀) ∪ ι '' Kη ⊆ range ι :=
      union_subset (image_subset_range _ _) (image_subset_range _ _)
    let C := ι '' (K ∪ K₀) ∪ ι '' Kη
    have hC : IsCompact C := (hL.image ι.continuous).union (hKη.image ι.continuous)
    have h𝒰 : ⋃ U ∈ ({range ι, Cᶜ} : Set (Set X)), interior U = univ := by
      rw [biUnion_insert, biUnion_singleton, hι.isOpen_range.interior_eq,
        hC.isClosed.isOpen_compl.interior_eq, eq_univ_iff_forall]
      exact fun y => (em (y ∈ C)).imp (fun h => hsub h) id
    obtain ⟨-, -, hsmall⟩ := exists_small_cochain_operators (R := ℚ) (A := ℚ) h𝒰
    have hvan : IsVanishingOnSmall ({range ι, Cᶜ} : Set (Set X))
        (D - singularCoboundary ℚ X ℚ d ηX) := by
      rintro σ ⟨U, hU, hσ⟩
      rcases hU with rfl | rfl
      · obtain ⟨τ, rfl⟩ : ∃ τ, singularSimplexMap (d + 1) ι τ = σ :=
          ⟨SingularSimplex.ofMap ((hι.isEmbedding.toHomeomorph.symm : C(range ι, Y)).comp
            ⟨fun t => ⟨SingularSimplex.toMap σ t, hσ ⟨t, rfl⟩⟩, by fun_prop⟩),
            SingularSimplex.ext_toMap fun t => congrArg Subtype.val
              (hι.isEmbedding.toHomeomorph.apply_symm_apply _)⟩
        show DY τ - singularCochainMap ℚ ℚ (d + 1) ι (singularCoboundary ℚ X ℚ d ηX) τ = 0
        rw [singularCochainMap_singularCoboundary, hηι, hηD]
        exact sub_self _
      · have hσ' : ∀ t, SingularSimplex.toMap σ t ∈ Cᶜ := fun t => hσ ⟨t, rfl⟩
        rw [Pi.sub_apply, hDK σ fun t h => hσ' t (Or.inl h),
          (hηX.singularCoboundary ℚ) σ fun t h => hσ' t (Or.inr h), sub_zero]
    obtain ⟨ζ, hζ, hζD⟩ := hsmall d _ hvan (by
      rw [map_sub, hDδ, singularCoboundary_singularCoboundary, sub_zero])
    have hzC : singularChainBoundary X (d + 1) z ∈ singularChainsIn X Cᶜ d :=
      singularChainsIn_mono (fun y hy hyC => hS.notMem_of_mem_left hy (hsub hyC)) _ hzS
    have hz0 : Finsupp.linearCombination ℤ D z = 0 := by
      rw [← sub_add_cancel D (singularCoboundary ℚ X ℚ d ηX), ← hζD, linearCombination_add_cochain,
        linearCombination_singularCoboundary_eq, linearCombination_singularCoboundary_eq,
        (hηX.mono (compl_subset_compl.2 subset_union_right)).linearCombination_eq_zero hzC,
        IsVanishingOnSmall.linearCombination_eq_zero hζ fun τ hτ => ⟨Cᶜ, Or.inr rfl, ?_⟩,
        add_zero]
      rintro _ ⟨t, rfl⟩
      exact (mem_singularChainsIn_iff _).1 hzC τ hτ t
    rw [linearCombination_sub_cochain, linearCombination_smul_cochain, sub_eq_zero] at hz0
    rw [hz0, smul_eq_mul]
  refine ⟨Finsupp.linearCombination ℤ ω₀ z, fun h0 => ?_, fun K hK ω hω hωK zK hzK =>
    (key K hK ω hω hωK zK hzK).trans (mul_comm _ _)⟩
  -- a generator cannot have value zero
  obtain ⟨φ₁, hφ₁x, hφ₁, z₁, hz₁, hφ₁1⟩ := exists_point_cocycle hO (Nat.succ_ne_zero d) x
  obtain ⟨ω₁, hω₁x, hω₁, η₁, hη₁, hpull₁⟩ :=
    exists_isVanishingOn_compl_image_extension hι isCompact_singleton hφ₁x hφ₁
  have h1 := key {x} isCompact_singleton ω₁ hω₁ hω₁x z₁ hz₁
  rw [h0, mul_zero] at h1
  rw [image_singleton] at hω₁x
  obtain ⟨m, w, u, hu, hw⟩ := hgen (singularChainPush (d + 1) ι z₁) (by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ ι (S := {x}ᶜ) (T := {ι x}ᶜ)
      (fun y hy h => hy (hι.injective h)) hz₁.1)
  have h2 := congrArg (Finsupp.linearCombination ℤ ω₁) hw
  rw [← linearCombination_singularCoboundary_eq (R := ℚ), hω₁, linearCombination_zero_cochain,
    map_sub, map_sub, map_zsmul, h1, smul_zero, sub_zero, hω₁x.linearCombination_eq_zero hu,
    sub_zero, ← linearCombination_singularCochainMap_eq (R := ℚ), hpull₁,
    linearCombination_add_cochain, linearCombination_singularCoboundary_eq,
    hη₁.linearCombination_eq_zero hz₁.1, add_zero, hφ₁1] at h2
  exact one_ne_zero h2.symm

/-- The same for cocycles with values in a rational vector space. -/
theorem exists_value_eq_smul {d : ℕ} {O : singularChain Y (d + 1) → Y → Prop}
    (hO : IsOrientation O) (hι : IsOpenEmbedding ι) {z : singularChain X (d + 1)} {S : Set X}
    (hzS : singularChainBoundary X (d + 1) z ∈ singularChainsIn X S d)
    (hS : Disjoint S (range ι)) (x : Y)
    (hgen : ∀ c : singularChain X (d + 1),
      singularChainBoundary X (d + 1) c ∈ singularChainsIn X {ι x}ᶜ d →
        ∃ (m : ℤ) (w : singularChain X (d + 2)) (u : singularChain X (d + 1)),
          u ∈ singularChainsIn X {ι x}ᶜ (d + 1) ∧
            singularChainBoundary X (d + 2) w = c - m • z - u) (A : Type) [AddCommGroup A]
    [Module ℚ A] :
    ∃ r : ℚ, r ≠ 0 ∧ ∀ (K : Set Y), IsCompact K → ∀ ω : singularCochain X A (d + 1),
      singularCoboundary ℤ X A (d + 1) ω = 0 → IsVanishingOn ω (ι '' K)ᶜ →
        ∀ zK, IsOrientedFundamentalChain O K zK → Finsupp.linearCombination ℤ ω z =
          r • Finsupp.linearCombination ℤ (singularCochainMap ℤ A (d + 1) ι ω) zK := by
  obtain ⟨r, hr, h⟩ := exists_value_eq_mul hO hι hzS hS x hgen
  refine ⟨r, hr, fun K hK ω hω hωK zK hzK => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_)⟩
  have h1 := h K hK (f.toAddMonoidHom ∘ ω) (by
    rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ ℚ f.toAddMonoidHom ω, hω]
    exact funext fun _ => map_zero f)
    (fun σ hσ => (congrArg f (hωK σ hσ)).trans (map_zero f)) zK hzK
  rw [map_sub, map_smul, sub_eq_zero]
  exact (linearCombination_comp_addMonoidHom f.toAddMonoidHom ω z).symm.trans
    (h1.trans (congrArg (r * ·) (linearCombination_comp_addMonoidHom f.toAddMonoidHom
      (singularCochainMap ℤ A (d + 1) ι ω) zK)))

end FarTopology.Rho

end
