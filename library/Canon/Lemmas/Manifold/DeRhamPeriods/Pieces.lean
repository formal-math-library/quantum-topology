/-
Periods on clopen pieces.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Connecting

/-!
# The de Rham theorem on a clopen piece

A simplex of a space lies in a clopen subset or in its complement, so chains have components in a
clopen subset `S`, and a class of `(S, R ∩ S)` extends by zero to one of `(M, R)`.  Hence, when `M`
is determined by periods relative to `R`, a closed form on `S` has exactly one class with its
periods within `S`, and each class has the periods within of such a form.

## Main definitions

* `Manifold.DeRhamPeriods.chainRestrict S k`: the component of a chain in `S`.

## Main results

* `Manifold.DeRhamPeriods.HasPeriodsWithin.exists_extension`
* `Manifold.DeRhamPeriods.IsPeriodDetermined.existsUnique_hasPeriodsWithin`
-/

open Set Finsupp SingularSubdivision AlgebraicTopology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

section Restrict

variable {X : Type u} [TopologicalSpace X]

open Classical in
/-- The component of a chain in `S`: the simplices outside it are dropped. -/
def chainRestrict (S : Set X) (k : ℕ) : SChain X k →ₗ[ℤ] SChain ↥S k :=
  Finsupp.linearCombination ℤ fun σ =>
    if h : range σ ⊆ S then
      single ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ 1 else 0

variable {S : Set X} {k : ℕ}

/-- The component of a simplex in `S`. -/
theorem chainRestrict_single (τ : C(Splx k, ↥S)) :
    chainRestrict S k (single ((inclusion S).comp τ) 1) = single τ 1 := by
  rw [chainRestrict, linearCombination_single, one_smul,
    dif_pos (show range ((inclusion S).comp τ) ⊆ S by rintro _ ⟨t, rfl⟩; exact (τ t).2)]
  rfl

/-- The component of a simplex which is not in `S`. -/
theorem chainRestrict_single_of_not_subset {σ : C(Splx k, X)} (h : ¬ range σ ⊆ S) :
    chainRestrict S k (single σ 1) = 0 := by
  rw [chainRestrict, linearCombination_single, one_smul, dif_neg h]

/-- The component of a chain of `S` is the chain. -/
theorem chainRestrict_push (d : SChain ↥S k) :
    chainRestrict S k (push (inclusion S) k d) = d := by
  suffices h : chainRestrict S k ∘ₗ push (inclusion S) k = LinearMap.id from
    LinearMap.congr_fun h d
  refine schain_hom_ext fun τ => ?_
  rw [LinearMap.comp_apply, push_single, chainRestrict_single, LinearMap.id_apply]

/-- A simplex lies in a clopen set or in its complement. -/
theorem range_subset_or_subset_compl (hS : IsClopen S) (σ : C(Splx k, X)) :
    range σ ⊆ S ∨ range σ ⊆ Sᶜ := by
  have : IsPreconnected (range σ) := isPreconnected_range σ.continuous
  rcases (range σ ∩ S).eq_empty_or_nonempty with h | h
  · exact .inr fun x hx hxS => h.subset ⟨hx, hxS⟩
  · exact .inl (this.subset_isClopen hS h)

/-- Taking the component in a clopen set is a chain map. -/
theorem sbdry_chainRestrict (hS : IsClopen S) (c : SChain X (k + 1)) :
    sbdry ↥S k (chainRestrict S (k + 1) c) = chainRestrict S k (sbdry X k c) := by
  suffices h : sbdry ↥S k ∘ₗ chainRestrict S (k + 1) = chainRestrict S k ∘ₗ sbdry X k from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, sbdry_single, map_sum, map_zsmul]
  rcases range_subset_or_subset_compl hS σ with h | h
  · obtain ⟨τ, rfl⟩ : ∃ τ : C(Splx (k + 1), ↥S), (inclusion S).comp τ = σ :=
      ⟨⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, rfl⟩
    simp only [chainRestrict_single, sbdry_single, ContinuousMap.comp_assoc]
  · have hn : ∀ {j : ℕ} (e : C(Splx j, Splx (k + 1))), ¬ range (σ.comp e) ⊆ S := fun e he =>
      h ⟨e (stdSimplex.vertex 0), rfl⟩ (he ⟨stdSimplex.vertex 0, rfl⟩)
    rw [show σ = σ.comp (ContinuousMap.id _) from rfl, chainRestrict_single_of_not_subset (hn _),
      map_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [ContinuousMap.comp_assoc, chainRestrict_single_of_not_subset (hn _), smul_zero]

/-- The component in `S` of a chain carried by `R`. -/
theorem chainRestrict_mem_chainsIn {R : Set X} {c : SChain X k} (hc : c ∈ chainsIn R k) :
    chainRestrict S k c ∈ chainsIn (inclusion S ⁻¹' R) k := by
  classical
  rw [chainRestrict, linearCombination_apply]
  refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
  split_ifs with h
  · refine single_mem_chainsIn ?_ 1
    rintro _ ⟨t, rfl⟩
    exact hc hσ ⟨t, rfl⟩
  · exact Submodule.zero_mem _

/-- The component in `S` of a relative cycle. -/
theorem IsRelCycle.chainRestrict {R : Set X} (hS : IsClopen S) {z : SChain X k}
    (hz : IsRelCycle R k z) : IsRelCycle (inclusion S ⁻¹' R) k (chainRestrict S k z) := by
  cases k with
  | zero => exact trivial
  | succ k =>
    show sbdry ↥S k (DeRhamPeriods.chainRestrict S (k + 1) z) ∈ chainsIn _ k
    rw [sbdry_chainRestrict hS]
    exact chainRestrict_mem_chainsIn hz

open Classical in
/-- The component in `S`, as a chain of `X`, is the part of the chain in `S`. -/
theorem push_chainRestrict (c : SChain X k) :
    push (inclusion S) k (chainRestrict S k c) =
      c.filter fun σ : C(Splx k, X) => range σ ⊆ S := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, Finsupp.filter_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, filter_add]
  | single σ a =>
    rw [← smul_single_one σ a, map_zsmul, map_zsmul, filter_smul]
    by_cases h : range σ ⊆ S
    · obtain ⟨τ, rfl⟩ : ∃ τ : C(Splx k, ↥S), (inclusion S).comp τ = σ :=
        ⟨⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, rfl⟩
      rw [chainRestrict_single, push_single,
        filter_single_of_pos (fun σ : C(Splx k, X) => range σ ⊆ S) h]
    · rw [chainRestrict_single_of_not_subset h, map_zero,
        filter_single_of_neg (fun σ : C(Splx k, X) => range σ ⊆ S) h]

end Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {R S : Set M} {q : ℕ}

open Classical in
/-- The form which is `η` on `S` and zero elsewhere. -/
def formExtend (S : Set M) (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ :=
  fun x => if x ∈ S then η x else 0

/-- The integral of the extension by zero is that over the component in `S`. -/
theorem schainIntegral_formExtend (hS : IsClopen S)
    (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (z : SChain M q) :
    schainIntegral I (formExtend S η) z =
      schainIntegral I η (push (inclusion S) q (chainRestrict S q z)) := by
  classical
  rw [push_chainRestrict]
  conv_lhs => rw [← filter_add_filter_not z fun σ : C(Splx q, M) => range σ ⊆ S]
  rw [map_add, schainIntegral_congr (L := S) (η := formExtend S η) (θ := η) (fun σ hσ => ?_)
      fun x hx => if_pos hx,
    schainIntegral_congr (L := Sᶜ) (c := z.filter fun σ : C(Splx q, M) => ¬ range σ ⊆ S)
      (η := formExtend S η) (θ := 0) (fun σ hσ => ?_) fun x hx => if_neg hx,
    schainIntegral_zero, add_zero]
  · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
    exact (range_subset_or_subset_compl hS σ).resolve_left hσ.2
  · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
    exact hσ.2

/-- **Extension by zero.**  A class of a clopen piece with the periods within of `η` is the
restriction of a class with the periods of the extension of `η` by zero. -/
theorem HasPeriodsWithin.exists_extension (hS : IsClopen S)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    {c : relativeCohomology ℝ ↥S ℝ (inclusion S ⁻¹' R) q}
    (hc : HasPeriodsWithin S (inclusion S ⁻¹' R) η c) :
    ∃ ξ : relativeCohomology ℝ M ℝ R q, HasPeriods R (formExtend S η) ξ ∧
      relativeCohomology.map ℝ ℝ q (inclusion S) (mapsTo_preimage _ R) ξ = c := by
  obtain ⟨⟨ψ, hψ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨hψc, hψd⟩ := mem_relativeCocycles_iff.1 hψ
  set L : SChain M q →ₗ[ℤ] ℝ := (Finsupp.linearCombination ℤ ψ ∘ₗ
    (chainEquiv (TopCat.of ↥S) q).symm.toLinearMap) ∘ₗ chainRestrict S q with hL
  set φ : singularCochain M ℝ q :=
    cochainOfLinearMap (L ∘ₗ (chainEquiv (TopCat.of M) q).toLinearMap)
  have hLb : ∀ w, L (sbdry M q w) = 0 := fun w => by
    have e₁ := linearCombination_singularCoboundaryTo (R := ℝ) (A := ℝ) (n := q + 1) (η := ψ)
      ((chainEquiv (TopCat.of ↥S) (q + 1)).symm (chainRestrict S (q + 1) w))
    rw [show singularCoboundaryTo ℝ ↥S ℝ (q + 1) ψ = singularCoboundary ℝ ↥S ℝ q ψ from rfl,
      hψd] at e₁
    have hb : (chainEquiv (TopCat.of ↥S) q).symm (chainRestrict S q (sbdry M q w)) =
        singularChainBoundary ↥S (q + 1)
          ((chainEquiv (TopCat.of ↥S) (q + 1)).symm (chainRestrict S (q + 1) w)) := by
      refine (chainEquiv (TopCat.of ↥S) q).injective ?_
      rw [chainEquiv_singularChainBoundary, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, sbdry_chainRestrict hS]
    simp only [hL, LinearMap.comp_apply, LinearEquiv.coe_coe, hb]
    exact e₁.symm.trans (by simp)
  have hφ : φ ∈ relativeCocycles ℝ M ℝ R q := by
    refine mem_relativeCocycles_iff.2
      ⟨LinearMap.mem_ker.2 ((singularCochainMap_restrict_eq_zero_iff ℝ).2 fun σ hσ => ?_),
        funext fun τ => ?_⟩
    · exact linearCombination_eq_zero_of_mem_relativeCochains hψc
        (mem_singularChainsIn_iff_chainsIn.2 (by
          simpa using chainRestrict_mem_chainsIn (mem_singularChainsIn_iff_chainsIn.1
            (single_mem_singularChainsIn_of_forall_mem σ hσ 1))))
    · rw [singularCoboundary_cochainOfLinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        chainEquiv_singularChainBoundary, hLb]
      rfl
  refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, fun z hz => ?_, ?_⟩
  · refine (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ ⟨φ, hφ⟩).trans ?_
    rw [linearCombination_cochainOfLinearMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, schainIntegral_formExtend hS]
    refine (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _
      (symm_mem_relativeCycles_iff.2 ((mem_relCycles.1 hz).2.chainRestrict hS)) ⟨ψ, hψ⟩).symm.trans
        (hc _ _ ?_)
    classical
    rw [push_chainRestrict]
    intro σ hσ
    rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
    exact (relCycles_le_smoothIn hz).1 hσ.1
  · rw [relativeCohomology.map_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
    show singularCochainMap ℝ ℝ q (inclusion S) φ σ = ψ σ
    have h := linearCombination_singularCochainMap_eq (R := ℝ) q (inclusion S) φ (single σ 1)
    rw [linearCombination_single, one_smul] at h
    rw [h, linearCombination_cochainOfLinearMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
    obtain ⟨τ, rfl⟩ := (simplexEquiv (TopCat.of ↥S) q).symm.surjective σ
    rw [← chainEquiv_symm_single, singularChainPush_symm, LinearEquiv.apply_symm_apply, hL,
      LinearMap.comp_apply, chainRestrict_push]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [chainEquiv_symm_single, linearCombination_single, one_smul]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The extension by zero of a closed form on a clopen set is closed. -/
theorem formExtend_mem_cocyclesOn (hS : IsClopen S)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ cocyclesOn P S q) :
    formExtend S η ∈ cocyclesOn P univ q := by
  classical
  have hin : ∀ x ∈ S, ∀ᶠ y in nhds x, formExtend S η y = η y := fun x hx =>
    Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => if_pos hy
  have hout : ∀ x ∉ S, ∀ᶠ y in nhds x,
      formExtend S η y = (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) y := fun x hx =>
    Filter.eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds hx) fun y hy => if_neg hy
  refine ⟨mem_smoothFormsOn_of_eventuallyEq fun x _ => ?_, fun x _ => ?_⟩
  · by_cases hx : x ∈ S
    · exact ⟨η, (hη.1 x hx).1, (hη.1 x hx).2, hin x hx⟩
    · exact ⟨0, by rw [formInChart_zero]; exact contDiffWithinAt_const, (P q x).zero_mem, hout x hx⟩
  · by_cases hx : x ∈ S
    · rw [extDeriv_congr_of_eventuallyEq (hin x hx)]
      exact hη.2 x hx
    · rw [extDeriv_congr_of_eventuallyEq (hout x hx)]
      exact extDeriv_zero_apply x

/-- **The de Rham theorem on a clopen piece**: a closed form on it has exactly one class with its
periods within. -/
theorem IsPeriodDetermined.existsUnique_hasPeriodsWithin
    (h : IsPeriodDetermined P R (univ : Set M)) (hvan : IntegralVanishesOn P R) (hS : IsClopen S)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ cocyclesOn P S q) :
    ∃! c : relativeCohomology ℝ ↥S ℝ (inclusion S ⁻¹' R) q,
      HasPeriodsWithin S (inclusion S ⁻¹' R) η c := by
  classical
  obtain ⟨ξ, hξ, huniq⟩ := h.existsUnique_hasPeriods hvan (formExtend_mem_cocyclesOn hS hη)
  refine ⟨relativeCohomology.map ℝ ℝ q (inclusion S) (mapsTo_preimage _ R) ξ,
    fun z hz hsm => ?_, fun c hc => ?_⟩
  · rw [hξ.restrict S (mapsTo_preimage _ R) z hz hsm, schainIntegral_formExtend hS,
      chainRestrict_push]
  · obtain ⟨ξ', hξ', rfl⟩ := hc.exists_extension hS
    rw [huniq ξ' hξ']

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- Every class of a clopen piece has the periods within of a closed form. -/
theorem IsPeriodDetermined.exists_cocycle_hasPeriodsWithin
    (h : IsPeriodDetermined P R (univ : Set M)) (hS : IsClopen S)
    (c : relativeCohomology ℝ ↥S ℝ (inclusion S ⁻¹' R) q) :
    ∃ η ∈ cocyclesOn P univ q, HasPeriodsWithin S (inclusion S ⁻¹' R) η c := by
  obtain ⟨⟨ψ, hψ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨hψc, hψd⟩ := mem_relativeCocycles_iff.1 hψ
  obtain ⟨η, hη, he⟩ := h.exists_cocycle_periods
    ((Finsupp.linearCombination ℤ ψ ∘ₗ (chainEquiv (TopCat.of ↥S) q).symm.toLinearMap) ∘ₗ
      chainRestrict S q)
    (fun w => by
      have e₁ := linearCombination_singularCoboundaryTo (R := ℝ) (A := ℝ) (n := q + 1) (η := ψ)
        ((chainEquiv (TopCat.of ↥S) (q + 1)).symm (chainRestrict S (q + 1) w))
      rw [show singularCoboundaryTo ℝ ↥S ℝ (q + 1) ψ = singularCoboundary ℝ ↥S ℝ q ψ from rfl,
        hψd] at e₁
      rw [LinearMap.comp_apply, ← sbdry_chainRestrict hS]
      refine (congrArg (Finsupp.linearCombination ℤ ψ)
        ((chainEquiv (TopCat.of ↥S) q).injective ?_)).trans (e₁.symm.trans (by simp))
      rw [chainEquiv_singularChainBoundary, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply])
    fun r hr => linearCombination_eq_zero_of_mem_relativeCochains hψc
      (mem_singularChainsIn_iff_chainsIn.2 (by simpa using chainRestrict_mem_chainsIn hr))
  refine ⟨η, hη, fun z hz hsm => ?_⟩
  rw [he _ (mem_relCycles.2 ⟨⟨hsm, fun _ _ => subset_univ _⟩,
    (symm_mem_relativeCycles_iff.1 hz).push (mapsTo_preimage _ R)⟩)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, chainRestrict_push]
  exact relativeCohomology.evalChain_mk _ _ ⟨ψ, hψ⟩

end Manifold.DeRhamPeriods
