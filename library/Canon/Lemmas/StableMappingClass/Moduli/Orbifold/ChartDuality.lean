/-
Poincaré duality inside an orbifold chart.
-/
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ChartCochains
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Union

/-!
# Poincaré duality inside an orbifold chart

Let `z` be a cycle of degree `2d` which near every compact subset of the target of a chart is
`L / |G|` times the image of the fundamental class of the domain.  Then the pairing of `z` on an
open subset of the target is `L / |G|` times the cup pairing of the pull-backs to the domain, and
Poincaré duality of the domain descends: `z` gives duality on every open subset of the target.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.IsChartClass`: the hypothesis on the cycle.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.card_mul_cyclePairing`: the comparison of pairings.
* `StableMappingClass.Moduli.OrbifoldChart.isCycleDualityOn`: duality on the open subsets.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology

noncomputable section

namespace StableMappingClass.Moduli.OrbifoldChart

variable {d : ℕ} {X : Type} [TopologicalSpace X] (c : OrbifoldChart d X)

/-- Near every compact subset `K` of the target the cycle `z` is, rationally, `L / |G|` times the
image of a fundamental chain of the preimage of `K`. -/
def IsChartClass (z : singularChain X (2 * d)) (L : ℤ) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ c.target → ∀ b : singularChain c.source (2 * d),
    IsOrientedFundamentalChain c.orientation (c.map ⁻¹' K) b →
    ∃ N : ℤ, N ≠ 0 ∧ HomologousRel Kᶜ ((N * Nat.card c.G) • z)
      ((N * L) • singularChainPush (2 * d) c.map b)

/-- The preimage of a subset of the image is invariant. -/
theorem image_translateMap_preimage (γ : c.G) (W : Set X) :
    translateMap c.G γ '' (c.map ⁻¹' W) = c.map ⁻¹' W := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    change c.map (γ • w) ∈ W
    rwa [c.map_smul]
  · exact fun hv => ⟨γ⁻¹ • v, show c.map (γ⁻¹ • v) ∈ W by rwa [c.map_smul], smul_inv_smul γ v⟩

/-- Pull-backs along the chart map are invariant. -/
theorem singularCochainMap_translate_map (γ : c.G) (k : ℕ) (φ : singularCochain X ℚ k) :
    singularCochainMap ℚ ℚ k (translateMap c.G γ) (singularCochainMap ℚ ℚ k c.map φ) =
      singularCochainMap ℚ ℚ k c.map φ := by
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp,
    show c.map.comp (translateMap c.G γ) = c.map from ContinuousMap.ext fun v => c.map_smul γ v]

variable [T2Space X] {W : Set X}

/-- The pull-back of a cocycle with compact support in an open subset of the target. -/
theorem map_mem_compactSupportCocycles (hWc : W ⊆ c.target) {q : ℕ} {φ : singularCochain X ℚ q}
    (hφ : φ ∈ compactSupportCocycles W q) :
    singularCochainMap ℚ ℚ q c.map φ ∈ compactSupportCocycles (c.map ⁻¹' W) q := by
  obtain ⟨⟨K, hK, hKW, hφK⟩, hδ⟩ := mem_compactSupportCocycles.1 hφ
  exact mem_compactSupportCocycles.2 ⟨⟨c.map ⁻¹' K, c.isCompact_preimage hK (hKW.trans hWc),
    preimage_mono hKW, IsVanishingOn.singularCochainMap ℚ c.map hφK⟩,
    by rw [← singularCochainMap_singularCoboundary, hδ, map_zero]⟩

/-- A compact subset of the preimage lies in the compact preimage of its image. -/
theorem exists_preimage_isCompact (hWc : W ⊆ c.target) {C : Set c.source} (hC : IsCompact C)
    (hCW : C ⊆ c.map ⁻¹' W) :
    IsCompact (c.map '' C) ∧ c.map '' C ⊆ W ∧ IsCompact (c.map ⁻¹' (c.map '' C)) :=
  have h := image_subset_iff.2 hCW
  ⟨hC.image c.map.continuous, h,
    c.isCompact_preimage (hC.image c.map.continuous) (h.trans hWc)⟩

/-- A translate of a cocycle with compact support in the preimage has compact support in it. -/
theorem translate_mem_compactSupportCocycles (hWc : W ⊆ c.target) (γ : c.G) {q : ℕ}
    {φ : singularCochain c.source ℚ q} (hφ : φ ∈ compactSupportCocycles (c.map ⁻¹' W) q) :
    singularCochainMap ℚ ℚ q (translateMap c.G γ) φ ∈
      compactSupportCocycles (c.map ⁻¹' W) q := by
  obtain ⟨⟨C, hC, hCW, hφC⟩, hδ⟩ := mem_compactSupportCocycles.1 hφ
  obtain ⟨-, hKW, hK⟩ := c.exists_preimage_isCompact hWc hC hCW
  refine mem_compactSupportCocycles.2 ⟨⟨_, hK, preimage_mono hKW,
    (IsVanishingOn.singularCochainMap ℚ (translateMap c.G γ) hφC).mono fun v hv hvC =>
      hv ⟨γ • v, hvC, c.map_smul γ v⟩⟩,
    by rw [← singularCochainMap_singularCoboundary, hδ, map_zero]⟩

omit [T2Space X] in
/-- A translate of a cocycle on the preimage is a cocycle on it. -/
theorem translate_mem_cocyclesOn (γ : c.G) {j : ℕ} {ψ : singularCochain c.source ℚ j}
    (hψ : ψ ∈ cocyclesOn (c.map ⁻¹' W) j) :
    singularCochainMap ℚ ℚ j (translateMap c.G γ) ψ ∈ cocyclesOn (c.map ⁻¹' W) j :=
  cocyclesOn_anti (fun v hv => show c.map (γ • v) ∈ W by rwa [c.map_smul]) j
    (singularCochainMap_mem_cocyclesOn (translateMap c.G γ) hψ)

/-- The cup pairing on the preimage is invariant. -/
theorem cupPairing_translate (hW : IsOpen W) (hWc : W ⊆ c.target) (γ : c.G) {j q : ℕ}
    (hjq : j + q = 2 * d) {ψ : singularCochain c.source ℚ j}
    (hψ : ψ ∈ cocyclesOn (c.map ⁻¹' W) j) {φ : singularCochain c.source ℚ q}
    (hφ : φ ∈ compactSupportCocycles (c.map ⁻¹' W) q) :
    Oriented.cupPairing c.orientation (c.map ⁻¹' W)
        (singularCochainMap ℚ ℚ j (translateMap c.G γ) ψ)
        (singularCochainMap ℚ ℚ q (translateMap c.G γ) φ) =
      Oriented.cupPairing c.orientation (c.map ⁻¹' W) ψ φ := by
  obtain ⟨⟨C, hC, hCW, hφC⟩, hδ⟩ := mem_compactSupportCocycles.1 hφ
  obtain ⟨-, hKW, hK⟩ := c.exists_preimage_isCompact hWc hC hCW
  have hO := c.isOrientation_orientation
  have hWo : IsOpen (c.map ⁻¹' W) := hW.preimage c.map.continuous
  have hφK : IsVanishingOn φ (c.map ⁻¹' (c.map '' C))ᶜ :=
    hφC.mono (compl_subset_compl.2 (subset_preimage_image _ _))
  obtain ⟨b, hb, hbK⟩ := exists_isOrientedFundamentalChain_mem hO hK hWo (preimage_mono hKW)
  have hb' := hbK.singularChainPush (MulAction.injective γ) (c.mapsOrientation_translate γ)
  rw [c.image_translateMap_preimage] at hb'
  have hbW : singularChainPush (2 * d) (translateMap c.G γ) b ∈
      singularChainsIn c.source (c.map ⁻¹' W) (2 * d) :=
    singularChainPush_mem_singularChainsIn _ _
      (fun v hv => show c.map (γ • v) ∈ W by rwa [c.map_smul]) hb
  have hφK' : IsVanishingOn (singularCochainMap ℚ ℚ q (translateMap c.G γ) φ)
      (c.map ⁻¹' (c.map '' C))ᶜ :=
    (IsVanishingOn.singularCochainMap ℚ (translateMap c.G γ) hφC).mono fun v hv hvC =>
      hv ⟨γ • v, hvC, c.map_smul γ v⟩
  rw [Oriented.cupPairing_eq hO hWo hjq (c.translate_mem_cocyclesOn γ hψ)
      (by rw [← singularCochainMap_singularCoboundary, hδ, map_zero]) hK (preimage_mono hKW)
      hφK' hb hbK,
    Oriented.cupPairing_eq hO hWo hjq hψ hδ hK (preimage_mono hKW) hφK hbW hb',
    ← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq]

/-- The cup pairing of an invariant cocycle with the sum of the translates. -/
theorem cupPairing_translateSum_right (hW : IsOpen W) (hWc : W ⊆ c.target) {j q : ℕ}
    (hjq : j + q = 2 * d) {ψ : singularCochain c.source ℚ j}
    (hψ : ψ ∈ cocyclesOn (c.map ⁻¹' W) j)
    (hinv : ∀ γ : c.G, singularCochainMap ℚ ℚ j (translateMap c.G γ) ψ = ψ)
    {φ : singularCochain c.source ℚ q} (hφ : φ ∈ compactSupportCocycles (c.map ⁻¹' W) q) :
    c.translateSum q φ ∈ compactSupportCocycles (c.map ⁻¹' W) q ∧
      Oriented.cupPairing c.orientation (c.map ⁻¹' W) ψ (c.translateSum q φ) =
        Nat.card c.G * Oriented.cupPairing c.orientation (c.map ⁻¹' W) ψ φ := by
  have hO := c.isOrientation_orientation
  have hWo : IsOpen (c.map ⁻¹' W) := hW.preimage c.map.continuous
  obtain ⟨F, hF⟩ := Oriented.exists_linearMap_eq_cupPairing (q := q) hO hWo hjq hψ
  have hmem : c.translateSum q φ ∈ compactSupportCocycles (c.map ⁻¹' W) q := by
    rw [translateSum, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun γ _ => c.translate_mem_compactSupportCocycles hWc γ hφ
  refine ⟨hmem, ?_⟩
  rw [← hF _ hmem, translateSum, LinearMap.sum_apply, map_sum, Nat.card_eq_fintype_card]
  have h : ∀ γ : c.G, F (singularCochainMap ℚ ℚ q (translateMap c.G γ) φ) =
      Oriented.cupPairing c.orientation (c.map ⁻¹' W) ψ φ := fun γ => by
    rw [hF _ (c.translate_mem_compactSupportCocycles hWc γ hφ)]
    conv_lhs => rw [← hinv γ]
    exact c.cupPairing_translate hW hWc γ hjq hψ hφ
  rw [Finset.sum_congr rfl fun γ _ => h γ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The cup pairing of the sum of the translates with an invariant cocycle with compact
support. -/
theorem cupPairing_translateSum_left (hW : IsOpen W) (hWc : W ⊆ c.target) {j q : ℕ}
    (hjq : j + q = 2 * d) {ψ : singularCochain c.source ℚ j}
    (hψ : ψ ∈ cocyclesOn (c.map ⁻¹' W) j) {φ : singularCochain c.source ℚ q}
    (hφ : φ ∈ compactSupportCocycles (c.map ⁻¹' W) q)
    (hinv : ∀ γ : c.G, singularCochainMap ℚ ℚ q (translateMap c.G γ) φ = φ) :
    c.translateSum j ψ ∈ cocyclesOn (c.map ⁻¹' W) j ∧
      Oriented.cupPairing c.orientation (c.map ⁻¹' W) (c.translateSum j ψ) φ =
        Nat.card c.G * Oriented.cupPairing c.orientation (c.map ⁻¹' W) ψ φ := by
  classical
  have hO := c.isOrientation_orientation
  have hWo : IsOpen (c.map ⁻¹' W) := hW.preimage c.map.continuous
  have hmem : ∀ s : Finset c.G, ∑ γ ∈ s, singularCochainMap ℚ ℚ j (translateMap c.G γ) ψ ∈
      cocyclesOn (c.map ⁻¹' W) j :=
    fun s => Submodule.sum_mem _ fun γ _ => c.translate_mem_cocyclesOn γ hψ
  have h : ∀ s : Finset c.G, Oriented.cupPairing c.orientation (c.map ⁻¹' W)
      (∑ γ ∈ s, singularCochainMap ℚ ℚ j (translateMap c.G γ) ψ) φ =
        s.card * Oriented.cupPairing c.orientation (c.map ⁻¹' W) ψ φ := fun s => by
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO hWo hjq (Submodule.zero_mem _) hφ
    | insert γ s hγ ih =>
      rw [Finset.sum_insert hγ, Oriented.cupPairing_add_left hO hWo hjq
        (c.translate_mem_cocyclesOn γ hψ) (hmem s) hφ, ih, Finset.card_insert_of_notMem hγ,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _)]
      congr 1
      conv_lhs => rw [← hinv γ]
      exact c.cupPairing_translate hW hWc γ hjq hψ hφ
  rw [translateSum, LinearMap.sum_apply]
  refine ⟨hmem _, ?_⟩
  rw [h, Finset.card_univ, Nat.card_eq_fintype_card]

variable {z : singularChain X (2 * d)} {L : ℤ}

/-- **Comparison of the pairings.**  On an open subset of the target, `|G|` times the pairing of
the cycle is `L` times the cup pairing of the pull-backs on the preimage. -/
theorem card_mul_cyclePairing (hz : singularChainBoundary X (2 * d) z = 0)
    (hc : c.IsChartClass z L) (hW : IsOpen W) (hWc : W ⊆ c.target) {j q : ℕ}
    (hjq : j + q = 2 * d) {ψ : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    {φ : singularCochain X ℚ q} (hφ : φ ∈ compactSupportCocycles W q) :
    (Nat.card c.G : ℚ) * cyclePairing z W ψ φ =
      L * Oriented.cupPairing c.orientation (c.map ⁻¹' W) (singularCochainMap ℚ ℚ j c.map ψ)
        (singularCochainMap ℚ ℚ q c.map φ) := by
  obtain ⟨K, e, hK, hKW, hφK, he, heK⟩ :=
    exists_chain_of_mem_compactSupportCochains hz hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  have hKc := hKW.trans hWc
  have hWo : IsOpen (c.map ⁻¹' W) := hW.preimage c.map.continuous
  have hK' := c.isCompact_preimage hK hKc
  obtain ⟨b, hb, hbK⟩ := exists_isOrientedFundamentalChain_mem c.isOrientation_orientation hK'
    hWo (preimage_mono hKW)
  obtain ⟨N, hN, hN'⟩ := hc K hK hKc b hbK
  have h := linearCombination_cup_eq_of_homologousRel hW hjq hψ hδ hK hKW hφK
    (Submodule.smul_mem _ (N * Nat.card c.G) he)
    (Submodule.smul_mem _ (N * L) (singularChainPush_mem_singularChainsIn _ c.map
      (fun _ h => h) hb)) (((heK.zsmul (N * Nat.card c.G)).symm).trans hN')
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, mul_assoc, mul_assoc] at h
  rw [cyclePairing_eq hz hW hjq hψ hδ hK hKW hφK he heK,
    Oriented.cupPairing_eq c.isOrientation_orientation hWo hjq
      (singularCochainMap_mem_cocyclesOn c.map hψ)
      (by rw [← singularCochainMap_singularCoboundary, hδ, map_zero]) hK' (preimage_mono hKW)
      (IsVanishingOn.singularCochainMap ℚ c.map hφK) hb hbK,
    ← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq]
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 hN) h

/-- The pull-back of a descended cocycle with compact support differs from the sum of the
translates by a coboundary with compact support. -/
theorem exists_descent_sub_mem (hWc : W ⊆ c.target) {q : ℕ}
    {φ : singularCochain c.source ℚ q} (hφ : φ ∈ compactSupportCocycles (c.map ⁻¹' W) q) :
    ∃ φ' ∈ compactSupportCocycles W q, singularCochainMap ℚ ℚ q c.map φ' - c.translateSum q φ ∈
      compactSupportCoboundaries (c.map ⁻¹' W) q := by
  obtain ⟨⟨C, hC, hCW, hφC⟩, hδ⟩ := mem_compactSupportCocycles.1 hφ
  obtain ⟨hK, hKW, hK'⟩ := c.exists_preimage_isCompact hWc hC hCW
  obtain ⟨φ', hδ', hφ'K, h⟩ := c.exists_descent_compactSupport hK (hKW.trans hWc)
    (hφC.mono (compl_subset_compl.2 (subset_preimage_image _ _))) hδ
  refine ⟨φ', mem_compactSupportCocycles.2 ⟨⟨_, hK, hKW, hφ'K⟩, hδ'⟩,
    mem_compactSupportCoboundaries_of_forall hK' (preimage_mono hKW) fun b hdb => ?_⟩
  rw [linearCombination_sub_cochain, h b hdb, sub_self]

/-- **Poincaré duality inside a chart.**  A cycle which is the chart class on an orbifold chart
of positive dimension gives duality on every open subset of the target. -/
theorem isCycleDualityOn (hd : d ≠ 0) (hL : L ≠ 0)
    (hz : singularChainBoundary X (2 * d) z = 0) (hc : c.IsChartClass z L) (hW : IsOpen W)
    (hWc : W ⊆ c.target) : IsCycleDualityOn z W := by
  have hO := c.isOrientation_orientation
  have hWo : IsOpen (c.map ⁻¹' W) := hW.preimage c.map.continuous
  have hPD := Oriented.isPoincareDualityOn_of_isOpen hO (show 2 * d ≠ 0 by omega) hWo
  have hG : (Nat.card c.G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hLQ : (L : ℚ) ≠ 0 := Int.cast_ne_zero.2 hL
  refine ⟨fun {j ψ} hψ h0 => ?_, fun j q hjq l hl => ?_, fun q hq φ hφ => ?_⟩
  · -- the pull-back is orthogonal to every cocycle with compact support upstairs
    have hψ' := singularCochainMap_mem_cocyclesOn c.map hψ
    have hex : singularCochainMap ℚ ℚ j c.map ψ ∈ coboundariesOn (c.map ⁻¹' W) j :=
      hPD.mem_coboundariesOn hψ' fun q hjq φ hφ => by
        obtain ⟨hS, hSφ⟩ := c.cupPairing_translateSum_right hW hWc hjq hψ'
          (fun γ => c.singularCochainMap_translate_map γ j ψ) hφ
        obtain ⟨φ', hφ', hsub⟩ := c.exists_descent_sub_mem hWc hφ
        obtain ⟨F, hF⟩ := Oriented.exists_linearMap_eq_cupPairing (q := q) hO hWo hjq hψ'
        have e := hF _ (compactSupportCoboundaries_le_compactSupportCocycles _ q hsub)
        rw [Oriented.cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO hWo hjq hψ' hsub,
          map_sub, hF _ (c.map_mem_compactSupportCocycles hWc hφ'), hF _ hS, sub_eq_zero, hSφ]
          at e
        have e' := c.card_mul_cyclePairing hz hc hW hWc hjq hψ hφ'
        rw [h0 q hjq φ' hφ', mul_zero, e, eq_comm, mul_eq_zero, mul_eq_zero] at e'
        exact (e'.resolve_left hLQ).resolve_left hG
    refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun y hy hdy => ?_
    refine c.linearCombination_eq_zero_of_forall isOpen_empty hW (empty_subset W) hWc
      (fun σ h => absurd (h (Classical.arbitrary _)) (Set.notMem_empty _)) (mem_cocyclesOn.1 hψ)
      (fun b hb hdb => ?_) hy (by rw [hdy]; exact Submodule.zero_mem _)
    rw [preimage_empty] at hdb
    rw [← linearCombination_singularCochainMap_eq (R := ℚ)]
    exact linearCombination_eq_zero_of_mem_coboundariesOn hex hb
      (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ =>
        (mem_singularChainsIn_iff _).1 hdb σ hσ (Classical.arbitrary _)))
  · -- transport the functional to the domain
    let G : Submodule ℚ (singularCochain c.source ℚ q × singularCochain X ℚ q) :=
      (compactSupportCocycles W q).map ((singularCochainMap ℚ ℚ q c.map).prod LinearMap.id)
    obtain ⟨l', hl'Y, hl'G⟩ := Submodule.exists_linearMap_of_relation G
      (compactSupportCoboundaries (c.map ⁻¹' W) q) l (by
        rintro _ ⟨φ, hφ, rfl⟩ hY
        exact hl (c.mem_compactSupportCoboundaries_of_map hWc hφ hY))
    obtain ⟨ψ', hψ', hP⟩ := hPD.exists_cupPairing_eq hjq l' fun x hx => hl'Y x hx
    obtain ⟨ψ, -, hψ, hdesc⟩ := c.exists_descent (A := ∅) isOpen_empty hW (empty_subset W) hWc
      (φ := ψ') (fun σ h => absurd (h (Classical.arbitrary _)) (by simp))
      (mem_cocyclesOn.1 hψ')
    refine ⟨(L : ℚ)⁻¹ • ψ, Submodule.smul_mem _ _ (mem_cocyclesOn.2 hψ), fun φ hφ => ?_⟩
    have hφ' := c.map_mem_compactSupportCocycles hWc hφ
    obtain ⟨hS, hSψ⟩ := c.cupPairing_translateSum_left hW hWc hjq hψ' hφ'
      fun γ => c.singularCochainMap_translate_map γ q φ
    have hψc := singularCochainMap_mem_cocyclesOn c.map (mem_cocyclesOn.2 hψ)
    have hsub : singularCochainMap ℚ ℚ j c.map ψ - c.translateSum j ψ' ∈
        coboundariesOn (c.map ⁻¹' W) j :=
      mem_coboundariesOn_of_forall_linearCombination_eq_zero fun b hb hdb => by
        rw [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq,
          c.linearCombination_translateSum,
          hdesc b hb (by rw [hdb]; exact Submodule.zero_mem _), sub_self]
    have e := Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO hWo hjq hsub hφ'
    rw [Oriented.cupPairing_sub_left hO hWo hjq hψc hS hφ', sub_eq_zero, hSψ, hP _ hφ',
      show l' (singularCochainMap ℚ ℚ q c.map φ) = l φ from hl'G _ ⟨φ, hφ, rfl⟩] at e
    have e' := c.card_mul_cyclePairing hz hc hW hWc hjq (mem_cocyclesOn.2 hψ) hφ
    rw [e, ← mul_assoc, mul_comm (L : ℚ), mul_assoc] at e'
    rw [cyclePairing_smul_left hz hW hjq _ (mem_cocyclesOn.2 hψ) hφ, mul_left_cancel₀ hG e',
      inv_mul_cancel_left₀ hLQ]
  · exact c.mem_compactSupportCoboundaries_of_map hWc hφ
      (hPD.compactSupportCocycles_le q hq (c.map_mem_compactSupportCocycles hWc hφ))

end StableMappingClass.Moduli.OrbifoldChart
