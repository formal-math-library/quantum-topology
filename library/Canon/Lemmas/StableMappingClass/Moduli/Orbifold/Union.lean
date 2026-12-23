/-
Duality of a cycle on unions of open sets.
-/
import Canon.Lemmas.Duality.MayerVietorisDuality
import Canon.Lemmas.LinearAlgebra.FunctionalRelation
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CyclePairing

/-!
# Duality of a cycle on unions of open sets

Let `z` be an `n`-cycle of a Hausdorff space.  Duality of the pairing of `z` passes from open sets
`U`, `V` and `U ∩ V` to `U ∪ V` (the Mayer–Vietoris step of Poincaré duality, as in
`AlgebraicTopology.Oriented.IsPoincareDualityOn.union`; surjectivity needs full duality only on
the intersection).  Hence, on a compact space covered by open sets with duality on all their open
subsets, the cycle gives duality on every open subset.

## Main definitions

* `StableMappingClass.Moduli.RepresentsFunctionalsOn z W`: every functional on the cohomology
  with compact support of `W` is a pairing.
* `StableMappingClass.Moduli.IsCycleDualityOn z W`: duality on `W`, on representatives.

## Main results

* `StableMappingClass.Moduli.RepresentsFunctionalsOn.union`: the Mayer–Vietoris step.
* `StableMappingClass.Moduli.isCycleDualityOn_of_cover`: every open subset of a compact space.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type u} [TopologicalSpace X] {n : ℕ} {z : singularChain X n}

/-- Every linear functional on the cochains of degree `q` which kills the coboundaries with
compact support in `W` is, on the cocycles with compact support in `W`, the pairing with a cocycle
on `W` of the complementary degree. -/
def RepresentsFunctionalsOn (z : singularChain X n) (W : Set X) : Prop :=
  ∀ ⦃j q : ℕ⦄, j + q = n → ∀ l : singularCochain X ℚ q →ₗ[ℚ] ℚ,
    compactSupportCoboundaries W q ≤ LinearMap.ker l →
    ∃ ψ ∈ cocyclesOn W j, ∀ φ ∈ compactSupportCocycles W q, cyclePairing z W ψ φ = l φ

/-- **Duality of the cycle `z` on `W`**, on representatives: the pairing detects the coboundaries
on `W`, represents every functional, and the cohomology with compact support vanishes above the
degree of the cycle. -/
structure IsCycleDualityOn (z : singularChain X n) (W : Set X) : Prop where
  /-- The pairing detects the coboundaries on `W`. -/
  mem_coboundariesOn : ∀ {j : ℕ} {ψ : singularCochain X ℚ j}, ψ ∈ cocyclesOn W j →
    (∀ q, j + q = n → ∀ φ ∈ compactSupportCocycles W q, cyclePairing z W ψ φ = 0) →
    ψ ∈ coboundariesOn W j
  /-- Every functional is a pairing. -/
  exists_cyclePairing_eq : RepresentsFunctionalsOn z W
  /-- The cohomology with compact support vanishes above the degree of the cycle. -/
  compactSupportCocycles_le : ∀ q, n < q →
    compactSupportCocycles W q ≤ compactSupportCoboundaries W q

/-- **The Mayer–Vietoris step**, for surjectivity. -/
theorem RepresentsFunctionalsOn.union [T2Space X] (hz : singularChainBoundary X n z = 0)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (dU : RepresentsFunctionalsOn z U)
    (dV : RepresentsFunctionalsOn z V) (dI : IsCycleDualityOn z (U ∩ V)) :
    RepresentsFunctionalsOn z (U ∪ V) := by
  intro j q hjq l hl
  obtain ⟨ψU, hψU, hPU⟩ := dU hjq l
    ((compactSupportCoboundaries_mono Set.subset_union_left q).trans hl)
  obtain ⟨ψV, hψV, hPV⟩ := dV hjq l
    ((compactSupportCoboundaries_mono Set.subset_union_right q).trans hl)
  have hψUI : ψU ∈ cocyclesOn (U ∩ V) j := cocyclesOn_anti Set.inter_subset_left j hψU
  have hψVI : ψV ∈ cocyclesOn (U ∩ V) j := cocyclesOn_anti Set.inter_subset_right j hψV
  -- the two cocycles agree on the intersection up to a coboundary
  have hI : ψU - ψV ∈ coboundariesOn (U ∩ V) j :=
    dI.mem_coboundariesOn (Submodule.sub_mem _ hψUI hψVI) fun q' hq' φ hφ => by
      obtain rfl : q' = q := by omega
      rw [cyclePairing_sub_left hz (hU.inter hV) hjq hψUI hψVI hφ,
        cyclePairing_eq_of_subset hz hjq (hU.inter hV) hU Set.inter_subset_left hψU hφ,
        cyclePairing_eq_of_subset hz hjq (hU.inter hV) hV Set.inter_subset_right hψV hφ,
        hPU φ (compactSupportCocycles_mono Set.inter_subset_left q' hφ),
        hPV φ (compactSupportCocycles_mono Set.inter_subset_right q' hφ), sub_self]
  obtain ⟨Ψ₁, hΨ₁, hΨ₁U, hΨ₁V⟩ :=
    exists_mem_cocyclesOn_union_of_sub_mem_coboundariesOn hU hV hψU hψV hI
  -- the glued cocycle has the right pairing with the cocycles supported in `U` or in `V`
  have h1U : ∀ φ ∈ compactSupportCocycles U q, cyclePairing z (U ∪ V) Ψ₁ φ = l φ := by
    intro φ hφ
    have h := cyclePairing_sub_left hz hU hjq (cocyclesOn_anti Set.subset_union_left j hΨ₁) hψU hφ
    rw [cyclePairing_eq_zero_of_mem_coboundariesOn hz hU hjq hΨ₁U hφ, eq_comm, sub_eq_zero,
      cyclePairing_eq_of_subset hz hjq hU (hU.union hV) Set.subset_union_left hΨ₁ hφ,
      hPU φ hφ] at h
    exact h
  have h1V : ∀ φ ∈ compactSupportCocycles V q, cyclePairing z (U ∪ V) Ψ₁ φ = l φ := by
    intro φ hφ
    have h := cyclePairing_sub_left hz hV hjq (cocyclesOn_anti Set.subset_union_right j hΨ₁) hψV hφ
    rw [cyclePairing_eq_zero_of_mem_coboundariesOn hz hV hjq hΨ₁V hφ, eq_comm, sub_eq_zero,
      cyclePairing_eq_of_subset hz hjq hV (hU.union hV) Set.subset_union_right hΨ₁ hφ,
      hPV φ hφ] at h
    exact h
  obtain ⟨F₁, hF₁⟩ := exists_linearMap_eq_cyclePairing (q := q) hz (hU.union hV) hjq hΨ₁
  -- the defect `l - F₁` vanishes on the cocycles supported in `U` or in `V`
  have hkey : ∀ μ ∈ compactSupportCochains U q, ∀ ν ∈ compactSupportCochains V q,
      singularCoboundary ℚ X ℚ q μ = singularCoboundary ℚ X ℚ q ν →
      singularCoboundary ℚ X ℚ q μ ∈ compactSupportCoboundaries (U ∩ V) (q + 1) →
        (l - F₁) (μ - ν) = 0 := by
    intro μ hμ ν hν hμν hB
    obtain ⟨zU, hzU, zV, hzV, hz⟩ := exists_compactSupportCocycles_add_of_coboundary_mem hμ
      (Submodule.neg_mem _ hν) (by rw [map_add, map_neg, hμν, add_neg_cancel]) hB
    rw [show μ - ν = zU + zV by rw [hz, sub_eq_add_neg], map_add, LinearMap.sub_apply,
      LinearMap.sub_apply,
      hF₁ zU (compactSupportCocycles_mono Set.subset_union_left q hzU),
      hF₁ zV (compactSupportCocycles_mono Set.subset_union_right q hzV), h1U zU hzU, h1V zV hzV,
      sub_self, sub_self, add_zero]
  -- a cocycle with compact support in `U ∪ V` is a difference `μ - ν` as above
  have hsplit : ∀ φ ∈ compactSupportCocycles (U ∪ V) q,
      ∃ μ ∈ compactSupportCochains U q, ∃ ν ∈ compactSupportCochains V q, μ - ν = φ ∧
        singularCoboundary ℚ X ℚ q μ = singularCoboundary ℚ X ℚ q ν ∧
        singularCoboundary ℚ X ℚ q μ ∈ compactSupportCochains (U ∩ V) (q + 1) := by
    intro φ hφ
    obtain ⟨φU, hφU, φV, hφV, rfl, hδ⟩ :=
      exists_add_coboundary_mem_compactSupportCochains_inter hU hV hφ
    refine ⟨φU, hφU, -φV, Submodule.neg_mem _ hφV, sub_neg_eq_add _ _, ?_, hδ⟩
    have h := (mem_compactSupportCocycles.1 hφ).2
    rw [map_add] at h
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h
  cases j with
  | zero =>
    refine ⟨Ψ₁, hΨ₁, fun φ hφ => ?_⟩
    obtain ⟨μ, hμ, ν, hν, rfl, hμν, hδ⟩ := hsplit φ hφ
    have h := hkey μ hμ ν hν hμν (dI.compactSupportCocycles_le (q + 1) (by omega)
      (mem_compactSupportCocycles.2 ⟨hδ, singularCoboundary_singularCoboundary q μ⟩))
    rw [LinearMap.sub_apply, hF₁ _ hφ, sub_eq_zero] at h
    exact h.symm
  | succ i =>
    -- the connecting map of the cohomology with compact support, as a linear relation
    let T : singularCochain X ℚ q × singularCochain X ℚ q →ₗ[ℚ]
        singularCochain X ℚ (q + 1) × singularCochain X ℚ q :=
      LinearMap.prod (singularCoboundary ℚ X ℚ q ∘ₗ LinearMap.fst ℚ _ _)
        (LinearMap.fst ℚ _ _ - LinearMap.snd ℚ _ _)
    let S : Submodule ℚ (singularCochain X ℚ q × singularCochain X ℚ q) :=
      ((compactSupportCochains U q).prod (compactSupportCochains V q) ⊓
          LinearMap.ker (singularCoboundary ℚ X ℚ q ∘ₗ
            (LinearMap.fst ℚ _ _ - LinearMap.snd ℚ _ _))) ⊓
        (compactSupportCochains (U ∩ V) (q + 1)).comap
          (singularCoboundary ℚ X ℚ q ∘ₗ LinearMap.fst ℚ _ _)
    have hS : ∀ μ ∈ compactSupportCochains U q, ∀ ν ∈ compactSupportCochains V q,
        singularCoboundary ℚ X ℚ q μ = singularCoboundary ℚ X ℚ q ν →
        singularCoboundary ℚ X ℚ q μ ∈ compactSupportCochains (U ∩ V) (q + 1) →
          (singularCoboundary ℚ X ℚ q μ, μ - ν) ∈ S.map T := fun μ hμ ν hν hμν hδ =>
      ⟨(μ, ν), ⟨⟨⟨hμ, hν⟩, LinearMap.mem_ker.2 (by
        rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          map_sub]
        exact sub_eq_zero.2 hμν)⟩, hδ⟩, rfl⟩
    obtain ⟨Λ, hΛY, hΛG⟩ := Submodule.exists_linearMap_of_relation (S.map T)
      (compactSupportCoboundaries (U ∩ V) (q + 1)) (l - F₁) (by
        rintro _ ⟨⟨μ, ν⟩, ⟨⟨⟨hμ, hν⟩, hμν⟩, -⟩, rfl⟩ hB
        have hμν' := LinearMap.mem_ker.1 hμν
        rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          map_sub] at hμν'
        exact hkey μ hμ ν hν (sub_eq_zero.1 hμν') hB)
    obtain ⟨θ, hθ, hPθ⟩ := dI.exists_cyclePairing_eq (show i + (q + 1) = n by omega)
      (((-1 : ℚ) ^ (i + 1)) • Λ) fun x hx => by
        rw [LinearMap.mem_ker, LinearMap.smul_apply, hΛY x hx, smul_zero]
    obtain ⟨Ψ₂, hΨ₂, hΨ₂U, hΨ₂V⟩ := exists_mem_cocyclesOn_union_of_mem_cocyclesOn_inter hU hV hθ
    refine ⟨Ψ₁ + Ψ₂, Submodule.add_mem _ hΨ₁ hΨ₂, fun φ hφ => ?_⟩
    obtain ⟨μ, hμ, ν, hν, rfl, hμν, hδ⟩ := hsplit φ hφ
    have hsq := cyclePairing_sub_eq hz hU hV (show i + 1 + q = n by omega) hΨ₂ hΨ₂U (β := 0)
      (by rwa [map_zero, sub_zero]) hμ hν hμν hδ
    have hG := hΛG _ (hS μ hμ ν hν hμν hδ)
    rw [sub_zero, hPθ _ (mem_compactSupportCocycles.2
      ⟨hδ, singularCoboundary_singularCoboundary q μ⟩), LinearMap.smul_apply, hG,
      LinearMap.sub_apply, hF₁ _ hφ, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      smul_eq_mul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hsq
    rw [cyclePairing_add_left hz (hU.union hV) hjq hΨ₁ hΨ₂ hφ, hsq]
    ring

/-- **The Mayer–Vietoris step**, for detection. -/
theorem IsCycleDualityOn.mem_coboundariesOn_union [T2Space X]
    (hz : singularChainBoundary X n z = 0) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (dU : IsCycleDualityOn z U) (dV : IsCycleDualityOn z V) (dI : IsCycleDualityOn z (U ∩ V))
    {j : ℕ} {Ψ : singularCochain X ℚ j} (hΨ : Ψ ∈ cocyclesOn (U ∪ V) j)
    (hP : ∀ q, j + q = n → ∀ φ ∈ compactSupportCocycles (U ∪ V) q,
      cyclePairing z (U ∪ V) Ψ φ = 0) : Ψ ∈ coboundariesOn (U ∪ V) j := by
  have hΨU : Ψ ∈ coboundariesOn U j :=
    dU.mem_coboundariesOn (cocyclesOn_anti Set.subset_union_left j hΨ) fun q hq φ hφ => by
      rw [cyclePairing_eq_of_subset hz hq hU (hU.union hV) Set.subset_union_left hΨ hφ]
      exact hP q hq φ (compactSupportCocycles_mono Set.subset_union_left q hφ)
  have hΨV : Ψ ∈ coboundariesOn V j :=
    dV.mem_coboundariesOn (cocyclesOn_anti Set.subset_union_right j hΨ) fun q hq φ hφ => by
      rw [cyclePairing_eq_of_subset hz hq hV (hU.union hV) Set.subset_union_right hΨ hφ]
      exact hP q hq φ (compactSupportCocycles_mono Set.subset_union_right q hφ)
  cases j with
  | zero =>
    exact mem_coboundariesOn_zero.2 (isVanishingOn_union_of_isVanishingOn_zero (R := ℚ) hU hV Ψ
      (mem_coboundariesOn_zero.1 hΨU) (mem_coboundariesOn_zero.1 hΨV) (mem_cocyclesOn.1 hΨ))
  | succ i =>
    obtain ⟨α, hα⟩ := mem_coboundariesOn_succ.1 hΨU
    obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hΨV
    have hθ : α - β ∈ cocyclesOn (U ∩ V) i := sub_mem_cocyclesOn_inter hα hβ
    -- it suffices to correct `α` and `β` by cocycles on `U` and on `V`
    suffices h : ∃ α' ∈ cocyclesOn U i, ∃ β' ∈ cocyclesOn V i,
        (α - β) - (α' - β') ∈ coboundariesOn (U ∩ V) i by
      obtain ⟨α', hα', β', hβ', h⟩ := h
      refine mem_coboundariesOn_union_of_sub_mem_coboundariesOn hU hV hΨ (α := α - α')
        (β := β - β') ?_ ?_ (by rwa [sub_sub_sub_comm])
      · have h1 := hα.add (mem_cocyclesOn.1 hα')
        rwa [sub_add, ← map_sub] at h1
      · have h1 := hβ.add (mem_cocyclesOn.1 hβ')
        rwa [sub_add, ← map_sub] at h1
    by_cases hin : i ≤ n
    · obtain ⟨q', hq'⟩ : ∃ q', i + q' = n := ⟨n - i, by omega⟩
      obtain ⟨F₀, hF₀⟩ := exists_linearMap_eq_cyclePairing (q := q') hz (hU.inter hV) hq' hθ
      -- the pairing with `α - β` kills the image of the connecting map
      have hZ : ∀ χ ∈ compactSupportCocycles (U ∩ V) q',
          χ ∈ compactSupportCoboundaries U q' ⊓ compactSupportCoboundaries V q' → F₀ χ = 0 := by
        intro χ hχ hχUV
        cases q' with
        | zero => rw [mem_compactSupportCoboundaries_zero.1 hχUV.1, map_zero]
        | succ q =>
          obtain ⟨μ, hμ, hμχ⟩ := mem_compactSupportCoboundaries_succ.1 hχUV.1
          obtain ⟨ν, hν, hνχ⟩ := mem_compactSupportCoboundaries_succ.1 hχUV.2
          have hsq := cyclePairing_sub_eq hz hU hV (show i + 1 + q = n by omega) hΨ hα hβ hμ hν
            (hμχ.trans hνχ.symm) (by rw [hμχ]; exact hχ.1)
          have hμν : μ - ν ∈ compactSupportCocycles (U ∪ V) q :=
            mem_compactSupportCocycles.2 ⟨Submodule.sub_mem _
              (compactSupportCochains_mono Set.subset_union_left q hμ)
              (compactSupportCochains_mono Set.subset_union_right q hν),
              by rw [map_sub, hμχ, hνχ, sub_self]⟩
          rw [hP q (by omega) (μ - ν) hμν, hμχ] at hsq
          rw [hF₀ χ hχ]
          rcases neg_one_pow_eq_or ℤ (i + 1) with h | h
          · rw [h, one_smul] at hsq
            exact hsq.symm
          · rw [h, neg_smul, one_smul, eq_comm, neg_eq_zero] at hsq
            exact hsq
      obtain ⟨F, hFY, hFX⟩ := Submodule.exists_linearMap_eqOn_of_inf
        (compactSupportCocycles (U ∩ V) q')
        (compactSupportCoboundaries U q' ⊓ compactSupportCoboundaries V q') F₀ hZ
      obtain ⟨lU, hlU, hlUV⟩ := Submodule.exists_linearMap_eqOn_of_inf
        (compactSupportCoboundaries V q') (compactSupportCoboundaries U q') F
        fun x hxV hxU => hFY x ⟨hxU, hxV⟩
      obtain ⟨α', hα', hPα'⟩ := dU.exists_cyclePairing_eq hq' lU fun x hx => hlU x hx
      obtain ⟨β', hβ', hPβ'⟩ := dV.exists_cyclePairing_eq hq' (lU - F) fun x hx => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, hlUV x hx, sub_self]
      have hα'I : α' ∈ cocyclesOn (U ∩ V) i := cocyclesOn_anti Set.inter_subset_left i hα'
      have hβ'I : β' ∈ cocyclesOn (U ∩ V) i := cocyclesOn_anti Set.inter_subset_right i hβ'
      refine ⟨α', hα', β', hβ', dI.mem_coboundariesOn
        (Submodule.sub_mem _ hθ (Submodule.sub_mem _ hα'I hβ'I)) fun q'' hq'' χ hχ => ?_⟩
      obtain rfl : q'' = q' := by omega
      rw [cyclePairing_sub_left hz (hU.inter hV) hq' hθ (Submodule.sub_mem _ hα'I hβ'I) hχ,
        cyclePairing_sub_left hz (hU.inter hV) hq' hα'I hβ'I hχ, ← hF₀ χ hχ,
        cyclePairing_eq_of_subset hz hq' (hU.inter hV) hU Set.inter_subset_left hα' hχ,
        cyclePairing_eq_of_subset hz hq' (hU.inter hV) hV Set.inter_subset_right hβ' hχ,
        hPα' χ (compactSupportCocycles_mono Set.inter_subset_left q'' hχ),
        hPβ' χ (compactSupportCocycles_mono Set.inter_subset_right q'' hχ), LinearMap.sub_apply,
        hFX χ hχ]
      ring
    · exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by
        rw [sub_zero, sub_zero]
        exact dI.mem_coboundariesOn hθ fun q hq => by omega⟩

/-- **The Mayer–Vietoris step.** -/
theorem IsCycleDualityOn.union [T2Space X] (hz : singularChainBoundary X n z = 0) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (dU : IsCycleDualityOn z U) (dV : IsCycleDualityOn z V)
    (dI : IsCycleDualityOn z (U ∩ V)) : IsCycleDualityOn z (U ∪ V) where
  mem_coboundariesOn hΨ hP := dU.mem_coboundariesOn_union hz hU hV dV dI hΨ hP
  exists_cyclePairing_eq :=
    dU.exists_cyclePairing_eq.union hz hU hV dV.exists_cyclePairing_eq dI
  compactSupportCocycles_le q hq := compactSupportCocycles_union_le hU hV
    (dI.compactSupportCocycles_le (q + 1) (by omega)) (dU.compactSupportCocycles_le q hq)
    (dV.compactSupportCocycles_le q hq)

/-- Duality on the empty set. -/
theorem isCycleDualityOn_empty [T2Space X] (hz : singularChainBoundary X n z = 0) :
    IsCycleDualityOn z (∅ : Set X) where
  mem_coboundariesOn {j} ψ _ _ := by
    cases j with
    | zero =>
      exact mem_coboundariesOn_zero.2 fun σ h => absurd (h (Classical.arbitrary _))
        (Set.notMem_empty _)
    | succ i =>
      exact mem_coboundariesOn_succ.2 ⟨0, fun σ h => absurd (h (Classical.arbitrary _))
        (Set.notMem_empty _)⟩
  exists_cyclePairing_eq j q hjq l hl := by
    refine ⟨0, Submodule.zero_mem _, fun φ hφ => ?_⟩
    obtain ⟨K, -, hK, hφK⟩ := hφ.1
    rw [Set.subset_empty_iff.1 hK, Set.compl_empty] at hφK
    rw [cyclePairing_eq_zero_of_mem_coboundariesOn hz isOpen_empty hjq (Submodule.zero_mem _) hφ,
      isVanishingOn_univ_iff.1 hφK, map_zero]
  compactSupportCocycles_le q _ φ hφ := by
    obtain ⟨K, -, hK, hφK⟩ := hφ.1
    rw [Set.subset_empty_iff.1 hK, Set.compl_empty] at hφK
    rw [isVanishingOn_univ_iff.1 hφK]
    exact Submodule.zero_mem _

/-- **Duality on every open subset of a compact space.**  If open sets, on all open subsets of
which the cycle gives duality, cover a compact Hausdorff space, then it gives duality on every
open subset. -/
theorem isCycleDualityOn_of_cover [T2Space X] [CompactSpace X]
    (hz : singularChainBoundary X n z = 0) {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ i, ∀ W : Set X, IsOpen W → W ⊆ U i → IsCycleDualityOn z W) {W : Set X}
    (hW : IsOpen W) : IsCycleDualityOn z W := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    fun x _ => Set.mem_iUnion.2 (hcover x)
  suffices H : ∀ (t : Finset ι) (W : Set X), IsOpen W → W ⊆ (⋃ i ∈ t, U i) →
      IsCycleDualityOn z W from H s W hW ((Set.subset_univ W).trans hs)
  intro t
  induction t using Finset.induction with
  | empty =>
    intro W _ hW
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.subset_empty_iff] at hW
    exact hW ▸ isCycleDualityOn_empty hz
  | insert i t _ ih =>
    intro W hW hWt
    rw [Finset.set_biUnion_insert] at hWt
    have ho : IsOpen (⋃ k ∈ t, U k) := isOpen_biUnion fun k _ => hU k
    rw [← Set.inter_eq_left.2 hWt, Set.inter_union_distrib_left]
    exact (h i _ (hW.inter (hU i)) Set.inter_subset_right).union hz (hW.inter (hU i))
      (hW.inter ho) (ih _ (hW.inter ho) Set.inter_subset_right)
      (h i _ ((hW.inter (hU i)).inter (hW.inter ho)) fun x hx => hx.1.2)

end StableMappingClass.Moduli
