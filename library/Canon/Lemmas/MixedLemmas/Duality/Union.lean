/-
Integral duality on the union of two open subsets of an oriented manifold.
-/
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.MixedLemmas.Duality.CapDual

/-!
# The union of two open sets

If integral duality holds on two open subsets of an oriented manifold and on their intersection, it
holds on their union.

## Main results

* `MixedLemmas.Duality.HasDuality.union`.
-/

open AlgebraicTopology CategoryTheory Set

noncomputable section

namespace MixedLemmas.Duality

variable {M : Type} [TopologicalSpace M] {n p q : ℕ} {K L : Set M} {α β : singularCochain M ℤ q}

/-- The boundary of the cap product of a cochain with a chain whose boundary misses its support. -/
theorem singularChainBoundary_capChain_of_mem (hpq : p + 1 + q = n)
    (hβ : β ∈ relativeCochains ℤ M ℤ Kᶜ q) {c : singularChain M n}
    (hc : singularChainBoundary M n c ∈ singularChainsIn M Kᶜ (n - 1)) :
    singularChainBoundary M (p + 1) (capChain (p + 1) q n β c) =
      (-1 : ℤ) ^ (p + 1) • capChain p (q + 1) n (singularCoboundary ℤ M ℤ q β) c := by
  rw [singularChainBoundary_capChain p q n (by omega) β c,
    capChain_eq_zero_of_mem_relativeCochains hβ hc, zero_add]

/-- A cochain with support in the union of two sets is the sum of cochains with supports in the
sets, whose coboundaries have their supports in the intersection. -/
theorem exists_add_of_mem_relativeCocycles_union (hK : IsClosed K) (hL : IsClosed L)
    (hα : α ∈ relativeCocycles ℤ M ℤ (K ∪ L)ᶜ q) :
    ∃ β ∈ relativeCochains ℤ M ℤ Kᶜ q, ∃ γ ∈ relativeCochains ℤ M ℤ Lᶜ q, α = β + γ ∧
      singularCoboundary ℤ M ℤ q β ∈ relativeCocycles ℤ M ℤ (K ∩ L)ᶜ (q + 1) := by
  classical
  have hα' := mem_relativeCochains_iff_forall.1 hα.1
  let β₀ : singularCochain M ℤ q := fun σ => if ∃ t, SingularSimplex.toMap σ t ∈ K then α σ else 0
  have hβ₀ : IsVanishingOn β₀ Kᶜ := fun σ hσ => if_neg fun ⟨t, ht⟩ => hσ t ht
  have hγ₀ : IsVanishingOn (α - β₀) Lᶜ := fun σ hσ => by
    by_cases h : ∃ t, SingularSimplex.toMap σ t ∈ K
    · exact sub_eq_zero.2 (if_pos h).symm
    · exact sub_eq_zero.2 ((hα' σ fun t ht => ht.elim (fun h' => h ⟨t, h'⟩) (hσ t)).trans
        (if_neg h).symm)
  have hd : singularCoboundary ℤ M ℤ q β₀ = -singularCoboundary ℤ M ℤ q (α - β₀) := by
    rw [map_sub, show singularCoboundary ℤ M ℤ q α = 0 from hα.2, zero_sub, neg_neg]
  have hdL : IsVanishingOn (singularCoboundary ℤ M ℤ q β₀) Lᶜ := fun σ hσ => by
    rw [hd]
    exact neg_eq_zero.2 (hγ₀.singularCoboundary ℤ σ hσ)
  obtain ⟨ζ, hζK, hζL, hζ⟩ := exists_isVanishingOn_sub_coboundary_union hK.isOpen_compl
    hL.isOpen_compl (singularCoboundary ℤ M ℤ q β₀) (hβ₀.singularCoboundary ℤ) hdL (by
      rw [show singularCoboundary ℤ M ℤ (q + 1) (singularCoboundary ℤ M ℤ q β₀) = 0 from
        singularCoboundary_sq_apply ℤ M ℤ q β₀]
      exact isVanishingOn_zero _ _)
  refine ⟨β₀ - ζ, mem_relativeCochains_iff_forall.2 (hβ₀.sub hζK), α - β₀ + ζ,
    mem_relativeCochains_iff_forall.2 (hγ₀.add hζL), by abel,
    mem_relativeCochains_iff_forall.2 ?_, singularCoboundary_sq_apply ℤ M ℤ q _⟩
  rw [map_sub, compl_inter]
  exact hζ

variable [T2Space M] {O : singularChain M n → M → Prop} (hO : IsOrientation O) {U V : Set M}
  (hU : IsOpen U) (hV : IsOpen V)

include hO hU hV

/-- **Every cycle of the union is dual to a cocycle.** -/
theorem exists_isDual_union (dU : HasDuality O U) (dV : HasDuality O V)
    (dI : HasDuality O (U ∩ V)) (hpq : p + q = n) {z : singularChain M p}
    (hz : z ∈ singularChainsIn M (U ∪ V) p) (hdz : singularChainBoundary M p z = 0) :
    ∃ α, IsDual O (U ∪ V) p q α z := by
  obtain ⟨e, he, u, hu, v, hv, h⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hU hV hz (by rw [hdz]; exact zero_mem _)
  suffices hs : ∃ α, IsDual O (U ∪ V) p q α (u + v) from
    hs.imp fun α hα => hα.of_sub_mem ⟨-e, Submodule.neg_mem _ he, by rw [map_neg, h]; abel⟩
  obtain _ | p := p
  · obtain ⟨α, hα⟩ := dU.exists_isDual hpq u hu rfl
    obtain ⟨β, hβ⟩ := dV.exists_isDual hpq v hv rfl
    exact ⟨α + β, (hα.mono subset_union_left).add hO (hU.union hV) (hβ.mono subset_union_right) hpq⟩
  have huv : singularChainBoundary M (p + 1) v = -singularChainBoundary M (p + 1) u := by
    have h1 := congrArg (singularChainBoundary M (p + 1)) h
    rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub, hdz, zero_sub] at h1
    exact (sub_eq_zero.1 h1.symm).symm
  have hw : singularChainBoundary M (p + 1) u ∈ singularChainsIn M (U ∩ V) p := by
    refine mem_singularChainsIn_inter (singularChainBoundary_mem hu) ?_
    rw [← neg_neg (singularChainBoundary M (p + 1) u), ← huv]
    exact Submodule.neg_mem _ (singularChainBoundary_mem hv)
  have hp : p + (q + 1) = n := by omega
  -- the common boundary is dual to a cocycle of the intersection
  obtain ⟨α, hα⟩ := dI.exists_isDual hp _ hw
    (singularChainBoundary_pred_singularChainBoundary (p + 1) u)
  obtain ⟨K, hK, hKU, β, hβ, hβα⟩ := dU.isCompactCoboundary hp
    ((hα.mono inter_subset_left).of_sub_mem ⟨u, hu, (sub_zero _).symm⟩)
  obtain ⟨L, hL, hLV, γ, hγ, hγα⟩ := dV.isCompactCoboundary hp
    ((hα.mono inter_subset_right).of_sub_mem ⟨-v, Submodule.neg_mem _ hv, by
      rw [map_neg, huv, neg_neg, sub_zero]⟩)
  obtain ⟨C, hC, hCI, hαC, -⟩ := id hα
  -- a fundamental chain in three parts
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, μ₃, hμ₃, hμ, hμK, hμL, hμC⟩ :=
    exists_isOrientedFundamentalChain_add_add hO (hK.union hC) (hL.union hC) hU hV
      (union_subset hKU (hCI.trans inter_subset_left))
      (union_subset hLV (hCI.trans inter_subset_right))
  have hβ' : β ∈ relativeCochains ℤ M ℤ (K ∪ C)ᶜ q :=
    relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_left) _ hβ
  have hγ' : γ ∈ relativeCochains ℤ M ℤ (L ∪ C)ᶜ q :=
    relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_left) _ hγ
  obtain ⟨c, hc, hdc⟩ := hα.sub_mem_boundariesIn hO (hU.inter hV) hp hC hCI hαC hμ₂
    (hμC.mono (subset_inter subset_union_right subset_union_right))
  set s : ℤ := (-1) ^ (p + 1) with hsd
  have hs : s * s = 1 := by rw [hsd, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h₁ : capChain p (q + 1) n α μ₁ = 0 := capChain_eq_zero_of_mem_relativeCochains hαC.1
    (singularChainsIn_mono (show U \ (L ∪ C) ⊆ Cᶜ from fun x hx h => hx.2 (.inr h)) _ hμ₁)
  have h₃ : capChain p (q + 1) n α μ₃ = 0 := capChain_eq_zero_of_mem_relativeCochains hαC.1
    (singularChainsIn_mono (show V \ (K ∪ C) ⊆ Cᶜ from fun x hx h => hx.2 (.inr h)) _ hμ₃)
  set x := capChain (p + 1) q n β (μ₁ + μ₂) with hx
  set y := capChain (p + 1) q n γ (μ₂ + μ₃) with hy
  have hdx : singularChainBoundary M (p + 1) x = s • capChain p (q + 1) n α μ₂ := by
    rw [hx, singularChainBoundary_capChain_of_mem hpq hβ' hμK.1, hβα, map_add, h₁, zero_add]
  have hdy : singularChainBoundary M (p + 1) y = s • capChain p (q + 1) n α μ₂ := by
    rw [hy, singularChainBoundary_capChain_of_mem hpq hγ' hμL.1, hγα, map_add, h₃, add_zero]
  have hxU : x ∈ singularChainsIn M U (p + 1) := capChain_mem β (Submodule.add_mem _
    (singularChainsIn_mono sdiff_subset _ hμ₁) (singularChainsIn_mono inter_subset_left _ hμ₂))
  have hyV : y ∈ singularChainsIn M V (p + 1) := capChain_mem γ (Submodule.add_mem _
    (singularChainsIn_mono inter_subset_right _ hμ₂) (singularChainsIn_mono sdiff_subset _ hμ₃))
  -- the cycles of the two sets
  obtain ⟨a, ha⟩ := dU.exists_isDual hpq (u + c - s • x)
    (Submodule.sub_mem _ (Submodule.add_mem _ hu (singularChainsIn_mono inter_subset_left _ hc))
      (Submodule.smul_mem _ s hxU)) (by
      rw [map_sub, map_add, map_zsmul, hdc, hdx, smul_smul, hs, one_smul]
      exact sub_eq_zero.2 (add_sub_cancel _ _))
  obtain ⟨b, hb⟩ := dV.exists_isDual hpq (v - c + s • y)
    (Submodule.add_mem _ (Submodule.sub_mem _ hv (singularChainsIn_mono inter_subset_right _ hc))
      (Submodule.smul_mem _ s hyV)) (by
      rw [map_add, map_sub, map_zsmul, hdc, hdy, smul_smul, hs, one_smul, huv, ← neg_add']
      exact neg_add_eq_zero.2 (add_sub_cancel _ _))
  have hd : IsDual O (U ∪ V) (p + 1) q (s • (β - γ)) (s • (x - y)) := by
    refine ⟨K ∪ C ∪ (L ∪ C), (hK.union hC).union (hL.union hC), ?_, ⟨?_, ?_⟩, μ₁ + μ₂ + μ₃, ?_, hμ,
      ?_⟩
    · exact union_subset_union (union_subset hKU (hCI.trans inter_subset_left))
        (union_subset hLV (hCI.trans inter_subset_right))
    · exact Submodule.smul_mem _ s (Submodule.sub_mem _
        (relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_left) _ hβ')
        (relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_right) _ hγ'))
    · change singularCoboundary ℤ M ℤ q (s • (β - γ)) = 0
      rw [map_zsmul, map_sub, hβα, hγα, sub_self, smul_zero]
    · exact Submodule.add_mem _ (Submodule.add_mem _
        (singularChainsIn_mono (sdiff_subset.trans subset_union_left) _ hμ₁)
        (singularChainsIn_mono (inter_subset_left.trans subset_union_left) _ hμ₂))
        (singularChainsIn_mono (sdiff_subset.trans subset_union_right) _ hμ₃)
    · have h₄ : capChain (p + 1) q n β μ₃ = 0 := capChain_eq_zero_of_mem_relativeCochains hβ'
        (singularChainsIn_mono (show V \ (K ∪ C) ⊆ (K ∪ C)ᶜ from fun x hx => hx.2) _ hμ₃)
      have h₅ : capChain (p + 1) q n γ μ₁ = 0 := capChain_eq_zero_of_mem_relativeCochains hγ'
        (singularChainsIn_mono (show U \ (L ∪ C) ⊆ (L ∪ C)ᶜ from fun x hx => hx.2) _ hμ₁)
      rw [capChain_zsmul_left, ← smul_sub, capChain_sub_left, map_add _ (μ₁ + μ₂) μ₃, h₄, add_zero,
        add_assoc μ₁, map_add _ μ₁ (μ₂ + μ₃), h₅, zero_add, sub_self, smul_zero]
      exact zero_mem _
  refine ⟨_, (((ha.mono subset_union_left).add hO (hU.union hV) (hb.mono subset_union_right)
    hpq).add hO (hU.union hV) hd hpq).of_sub_mem ?_⟩
  convert zero_mem (boundariesIn (U ∪ V) (p + 1)) using 1
  rw [smul_sub]
  abel

omit hO hV hU [T2Space M] in
/-- A cocycle with compact support in the union whose coboundary term is a coboundary with compact
support in the intersection is a sum of cocycles with compact supports in the two sets. -/
theorem exists_relativeCocycles_add (hK : IsCompact K) (hL : IsCompact L) (hKU : K ⊆ U)
    (hLV : L ⊆ V) (hβ : α ∈ relativeCochains ℤ M ℤ Kᶜ q) (hγ : β ∈ relativeCochains ℤ M ℤ Lᶜ q)
    (hd : singularCoboundary ℤ M ℤ q (α + β) = 0)
    (h : IsCompactCoboundary (U ∩ V) (singularCoboundary ℤ M ℤ q α)) :
    ∃ K' L', IsCompact K' ∧ IsCompact L' ∧ K' ⊆ U ∧ L' ⊆ V ∧ ∃ α' ∈ relativeCocycles ℤ M ℤ K'ᶜ q,
      ∃ β' ∈ relativeCocycles ℤ M ℤ L'ᶜ q, α + β = α' + β' := by
  obtain ⟨C, hC, hCI, ε, hε, hεα⟩ := h
  have h1 : singularCoboundary ℤ M ℤ q (α - ε) = 0 := by rw [map_sub, hεα, sub_self]
  have h2 : α + β = α - ε + (β + ε) := by abel
  refine ⟨K ∪ C, L ∪ C, hK.union hC, hL.union hC, union_subset hKU (hCI.trans inter_subset_left),
    union_subset hLV (hCI.trans inter_subset_right), α - ε, ⟨Submodule.sub_mem _
      (relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_left) _ hβ)
      (relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_right) _ hε), h1⟩, β + ε,
    ⟨Submodule.add_mem _
      (relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_left) _ hγ)
      (relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_right) _ hε), ?_⟩, h2⟩
  rw [h2, map_add, h1, zero_add] at hd
  exact hd

/-- The cap products of two cochains, whose sum is a cocycle dual to zero in the union, with
fundamental chains of their supports differ by boundaries from a chain of the intersection. -/
theorem exists_capChain_sub_mem_boundariesIn (hpq : p + q = n) (hK : IsCompact K)
    (hL : IsCompact L) (hKU : K ⊆ U) (hLV : L ⊆ V) (hα : α ∈ relativeCochains ℤ M ℤ Kᶜ q)
    (hβ : β ∈ relativeCochains ℤ M ℤ Lᶜ q) (h : IsDual O (U ∪ V) p q (α + β) 0) :
    ∃ μ ∈ singularChainsIn M U n, IsOrientedFundamentalChain O K μ ∧
      ∃ ν ∈ singularChainsIn M V n, IsOrientedFundamentalChain O L ν ∧
        ∃ κ ∈ singularChainsIn M (U ∩ V) n, IsOrientedFundamentalChain O (K ∩ L) κ ∧
          μ - κ ∈ singularChainsIn M Lᶜ n ∧
            ∃ w ∈ singularChainsIn M (U ∩ V) p, capChain p q n α μ - w ∈ boundariesIn U p ∧
              capChain p q n β ν + w ∈ boundariesIn V p := by
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, μ₃, hμ₃, hμ, hμK, hμL, hμI⟩ :=
    exists_isOrientedFundamentalChain_add_add hO hK hL hU hV hKU hLV
  have hμU := Submodule.add_mem _ (singularChainsIn_mono sdiff_subset _ hμ₁)
    (singularChainsIn_mono inter_subset_left _ hμ₂)
  have hμV := Submodule.add_mem _ (singularChainsIn_mono inter_subset_right _ hμ₂)
    (singularChainsIn_mono sdiff_subset _ hμ₃)
  have hαβ : α + β ∈ relativeCocycles ℤ M ℤ (K ∪ L)ᶜ q := by
    obtain ⟨_, -, -, hc, -⟩ := h
    exact ⟨Submodule.add_mem _
      (relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_left) _ hα)
      (relativeCochains_le_of_subset (compl_subset_compl.2 subset_union_right) _ hβ), hc.2⟩
  obtain ⟨ζ, hζ, hdζ⟩ := h.sub_mem_boundariesIn hO (hU.union hV) hpq (hK.union hL)
    (union_subset_union hKU hLV) hαβ (Submodule.add_mem _
      (singularChainsIn_mono subset_union_left _ hμU)
      (singularChainsIn_mono (sdiff_subset.trans subset_union_right) _ hμ₃)) hμ
  have h₁ : capChain p q n α μ₃ = 0 := capChain_eq_zero_of_mem_relativeCochains hα
    (singularChainsIn_mono (show V \ K ⊆ Kᶜ from fun x hx => hx.2) _ hμ₃)
  have h₂ : capChain p q n β μ₁ = 0 := capChain_eq_zero_of_mem_relativeCochains hβ
    (singularChainsIn_mono (show U \ L ⊆ Lᶜ from fun x hx => hx.2) _ hμ₁)
  rw [sub_zero, capChain_add_left, map_add _ (μ₁ + μ₂) μ₃, h₁, add_zero, add_assoc μ₁,
    map_add _ μ₁ (μ₂ + μ₃), h₂, zero_add] at hdζ
  obtain ⟨e, -, a, ha, b, hb, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union hU hV hζ
    (by
      rw [hdζ]
      exact Submodule.add_mem_sup (capChain_mem α hμU) (capChain_mem β hμV))
  obtain ⟨a', ha'⟩ : ∃ a' : singularChain M p, singularChainBoundary M (p + 1) a = a' := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : singularChain M p, singularChainBoundary M (p + 1) b = b' := ⟨_, rfl⟩
  have hab : capChain p q n α (μ₁ + μ₂) - a' = b' - capChain p q n β (μ₂ + μ₃) := by
    have h1 := congrArg (singularChainBoundary M (p + 1)) he
    rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub, hdζ, ha', hb',
      add_sub_right_comm, add_sub_assoc, eq_comm] at h1
    exact (eq_neg_of_add_eq_zero_left h1).trans (neg_sub _ _)
  refine ⟨_, hμU, hμK, _, hμV, hμL, μ₂, hμ₂, hμI, ?_, capChain p q n α (μ₁ + μ₂) - a', ?_,
    ⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
  · rw [add_sub_cancel_right]
    exact singularChainsIn_mono (show U \ L ⊆ Lᶜ from fun x hx => hx.2) _ hμ₁
  · refine mem_singularChainsIn_inter (Submodule.sub_mem _ (capChain_mem α hμU)
      (ha' ▸ singularChainBoundary_mem ha)) ?_
    rw [hab]
    exact Submodule.sub_mem _ (hb' ▸ singularChainBoundary_mem hb) (capChain_mem β hμV)
  · rw [sub_sub_cancel]
    exact ha'
  · rw [hab, add_sub_cancel]
    exact hb'

/-- The coboundary term of a cocycle dual to zero in the union is a coboundary with compact support
in the intersection. -/
theorem isCompactCoboundary_singularCoboundary (dI : HasDuality O (U ∩ V)) (hpq : p + q = n)
    (hK : IsCompact K) (hL : IsCompact L) (hKU : K ⊆ U) (hLV : L ⊆ V)
    (hα : α ∈ relativeCochains ℤ M ℤ Kᶜ q) (hβ : β ∈ relativeCochains ℤ M ℤ Lᶜ q)
    (hd : singularCoboundary ℤ M ℤ q α ∈ relativeCocycles ℤ M ℤ (K ∩ L)ᶜ (q + 1))
    (h : IsDual O (U ∪ V) p q (α + β) 0) :
    IsCompactCoboundary (U ∩ V) (singularCoboundary ℤ M ℤ q α) := by
  have hI := hK.inter hL
  have hIUV := inter_subset_inter hKU hLV
  obtain _ | p := p
  · exact dI.isCompactCoboundary_of_lt (by omega) hI hIUV hd
  obtain ⟨μ, -, hμ, -, -, -, κ, hκ, hκI, hμκ, w, hw, ⟨a, -, ha⟩, -⟩ :=
    exists_capChain_sub_mem_boundariesIn hO hU hV hpq hK hL hKU hLV hα hβ h
  refine dI.isCompactCoboundary (p := p) (by omega) ⟨K ∩ L, hI, hIUV, hd, κ, hκ, hκI,
    (-1 : ℤ) ^ (p + 1) • w, Submodule.smul_mem _ _ hw, ?_⟩
  have h1 := congrArg (singularChainBoundary M (p + 1)) ha
  rw [singularChainBoundary_singularChainBoundary, map_sub,
    singularChainBoundary_capChain_of_mem hpq hα hμ.1] at h1
  have h2 : capChain p (q + 1) n (singularCoboundary ℤ M ℤ q α) (μ - κ) = 0 :=
    capChain_eq_zero_of_mem_relativeCochains hd.1
      (singularChainsIn_mono (compl_subset_compl.2 inter_subset_right) _ hμκ)
  rw [map_sub] at h2
  rw [map_zsmul, ← sub_eq_zero.1 h1.symm, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul, sub_zero]
  exact sub_eq_zero.1 h2

/-- **A cocycle dual to zero in the union is a coboundary with compact support.** -/
theorem isCompactCoboundary_union (dU : HasDuality O U) (dV : HasDuality O V)
    (dI : HasDuality O (U ∩ V)) (hpq : p + q = n) (h : IsDual O (U ∪ V) p q α 0) :
    IsCompactCoboundary (U ∪ V) α := by
  obtain ⟨C, hC, hCUV, hαC, -⟩ := id h
  obtain ⟨K, L, hK, hL, hKU, hLV, rfl⟩ := hC.binary_compact_cover hU hV hCUV
  obtain ⟨β, hβ, γ, hγ, rfl, hd⟩ :=
    exists_add_of_mem_relativeCocycles_union hK.isClosed hL.isClosed hαC
  obtain ⟨K', L', hK', hL', hKU', hLV', β', hβ', γ', hγ', he⟩ := exists_relativeCocycles_add hK hL
    hKU hLV hβ hγ hαC.2
      (isCompactCoboundary_singularCoboundary hO hU hV dI hpq hK hL hKU hLV hβ hγ hd h)
  rw [he] at h ⊢
  obtain ⟨μ, hμU, hμ, ν, hνV, hν, -, -, -, -, w, hw, ha, hb⟩ :=
    exists_capChain_sub_mem_boundariesIn hO hU hV hpq hK' hL' hKU' hLV' hβ'.1 hγ'.1 h
  have hdw : singularChainBoundary M p w = 0 := by
    obtain ⟨a, -, ha⟩ := ha
    have h1 := singularChainBoundary_pred_singularChainBoundary (p + 1) a
    rw [ha] at h1
    refine (sub_eq_zero.1 ((map_sub _ _ _).symm.trans h1)).symm.trans ?_
    exact singularChainBoundary_capChain_of_mem_relativeCocycles p q n hpq.symm hβ' hμ.1
  obtain ⟨ε, hε⟩ := dI.exists_isDual hpq w hw hdw
  have h₁ : IsDual O U p q β' w := ⟨K', hK', hKU', hβ', μ, hμU, hμ, ha⟩
  have h₂ : IsDual O V p q γ' (-w) := ⟨L', hL', hLV', hγ', ν, hνV, hν, by rwa [sub_neg_eq_add]⟩
  have h₁ := h₁.add hO hU (hε.mono inter_subset_left).neg hpq
  have h₂ := h₂.add hO hV (hε.mono inter_subset_right) hpq
  rw [add_neg_cancel] at h₁
  rw [neg_add_cancel] at h₂
  convert ((dU.isCompactCoboundary hpq h₁).mono subset_union_left).add
    ((dV.isCompactCoboundary hpq h₂).mono subset_union_right) using 1
  abel

/-- **Integral duality on a union.** -/
theorem HasDuality.union (dU : HasDuality O U) (dV : HasDuality O V)
    (dI : HasDuality O (U ∩ V)) : HasDuality O (U ∪ V) where
  exists_isDual hpq _ hz hdz := exists_isDual_union hO hU hV dU dV dI hpq hz hdz
  isCompactCoboundary hpq _ h := isCompactCoboundary_union hO hU hV dU dV dI hpq h
  isCompactCoboundary_of_lt hq C α hC hCUV hα := by
    obtain ⟨K, L, hK, hL, hKU, hLV, rfl⟩ := hC.binary_compact_cover hU hV hCUV
    obtain ⟨β, hβ, γ, hγ, rfl, hd⟩ :=
      exists_add_of_mem_relativeCocycles_union hK.isClosed hL.isClosed hα
    obtain ⟨K', L', hK', hL', hKU', hLV', β', hβ', γ', hγ', he⟩ := exists_relativeCocycles_add hK hL
      hKU hLV hβ hγ hα.2 (dI.isCompactCoboundary_of_lt (by omega) (hK.inter hL)
        (inter_subset_inter hKU hLV) hd)
    rw [he]
    exact ((dU.isCompactCoboundary_of_lt hq hK' hKU' hβ').mono subset_union_left).add
      ((dV.isCompactCoboundary_of_lt hq hL' hLV' hγ').mono subset_union_right)

end MixedLemmas.Duality
