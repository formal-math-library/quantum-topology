/-
Smooth cycles of an open set relative to a subset, and their periods.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Chains

/-!
# Periods on relative cycles

A smooth chain in a set `S` is a relative cycle when its boundary lies in a fixed subset `R`; the
boundaries of smooth chains in `S` and the smooth chains in `S ∩ R` span the relative boundaries.
For a pointwise condition on forms whose smooth sections integrate to zero over smooth chains in
`R`, closed forms have periods on relative cycles which vanish on relative boundaries, and exact
forms have zero periods.

## Main definitions

* `Manifold.DeRhamPeriods.smoothIn I S k`: the smooth chains in `S`.
* `Manifold.DeRhamPeriods.relCycles I R S k`, `relBoundaries I R S k`.
* `Manifold.DeRhamPeriods.IntegralVanishesOn P R`: forms with the condition `P` integrate to zero
  over smooth chains in `R`.

## Main results

* `Manifold.DeRhamPeriods.schainIntegral_eq_zero_of_mem_relBoundaries`
* `Manifold.DeRhamPeriods.schainIntegral_eq_zero_of_mem_coboundariesOn`
* `Manifold.DeRhamPeriods.exists_relCycles_decomposition`: relative cycles in a union of two open
  sets.
-/

open Set Filter SingularSubdivision Finsupp
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

/-- Two functions whose sum is supported in `t` differ from functions supported in `t` by opposite
functions carried by both supports. -/
theorem exists_common_part {α : Type*} (t : Set α) {f g : α →₀ ℤ}
    (h : f + g ∈ supported ℤ ℤ t) :
    ∃ u : α →₀ ℤ, u.support ⊆ f.support ∧ u.support ⊆ g.support ∧
      f - u ∈ supported ℤ ℤ t ∧ g + u ∈ supported ℤ ℤ t := by
  classical
  have hfu : f - f.filter (fun a => a ∉ t) ∈ supported ℤ ℤ t := by
    refine (mem_supported' ℤ _).2 fun a ha => ?_
    rw [Finsupp.sub_apply, filter_apply_pos (p := fun a => a ∉ t) _ ha, sub_self]
  refine ⟨f.filter fun a => a ∉ t, fun a ha => ?_, fun a ha => ?_, hfu, ?_⟩
  · rw [support_filter, Finset.mem_filter] at ha
    exact ha.1
  · rw [support_filter, Finset.mem_filter] at ha
    rw [Finsupp.mem_support_iff] at ha ⊢
    intro hga
    have := (mem_supported' ℤ _).1 h a ha.2
    rw [Finsupp.add_apply, hga, add_zero] at this
    exact ha.1 this
  · rw [show g + f.filter (fun a => a ∉ t) = (f + g) - (f - f.filter fun a => a ∉ t) by abel]
    exact Submodule.sub_mem _ h hfu

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {R S T : Set M} {k : ℕ}

variable (I) in
/-- The smooth chains in `S`. -/
def smoothIn (S : Set M) (k : ℕ) : Submodule ℤ (SChain M k) :=
  smoothChains I M k ⊓ chainsIn S k

/-- The smooth chains in a smaller set are smooth chains in a larger one. -/
theorem smoothIn_mono (h : S ⊆ T) : smoothIn I S k ≤ smoothIn I T k :=
  inf_le_inf_left _ (chainsIn_mono h)

variable (I) in
/-- The smooth chains in `S` whose boundary lies in `R`. -/
def relCycles (R S : Set M) : (k : ℕ) → Submodule ℤ (SChain M k)
  | 0 => smoothIn I S 0
  | k + 1 => smoothIn I S (k + 1) ⊓ (chainsIn R k).comap (sbdry M k)

variable (I) in
/-- The span of the boundaries of smooth chains in `S` and of the smooth chains in `S ∩ R`. -/
def relBoundaries (R S : Set M) (k : ℕ) : Submodule ℤ (SChain M k) :=
  (smoothIn I S (k + 1)).map (sbdry M k) ⊔ smoothIn I (S ∩ R) k

/-- Relative cycles are smooth chains. -/
theorem relCycles_le_smoothIn : relCycles I R S k ≤ smoothIn I S k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact inf_le_left

/-- The relative cycles are the smooth chains in `S` which are relative cycles. -/
theorem mem_relCycles {z : SChain M k} :
    z ∈ relCycles I R S k ↔ z ∈ smoothIn I S k ∧ IsRelCycle R k z := by
  cases k with
  | zero => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | succ k => exact Iff.rfl

/-- The relative cycles in a smaller set are relative cycles in a larger one. -/
theorem relCycles_mono (h : S ⊆ T) : relCycles I R S k ≤ relCycles I R T k := fun _ hz =>
  mem_relCycles.2 ⟨smoothIn_mono h (mem_relCycles.1 hz).1, (mem_relCycles.1 hz).2⟩

/-- The relative boundaries in a smaller set are relative boundaries in a larger one. -/
theorem relBoundaries_mono (h : S ⊆ T) : relBoundaries I R S k ≤ relBoundaries I R T k :=
  sup_le_sup (Submodule.map_mono (smoothIn_mono h))
    (smoothIn_mono (inter_subset_inter_left R h))

/-- The boundary of a smooth chain is a relative boundary. -/
theorem sbdry_mem_relBoundaries {a : SChain M (k + 1)} (ha : a ∈ smoothIn I S (k + 1)) :
    sbdry M k a ∈ relBoundaries I R S k :=
  Submodule.mem_sup_left (Submodule.mem_map_of_mem ha)

/-- A point is a relative cycle of degree zero. -/
theorem single_mem_relCycles_zero {x : M} (hx : x ∈ S) (a : ℤ) :
    single (ContinuousMap.const (Splx 0) x) a ∈ relCycles I R S 0 := by
  refine ⟨mem_smoothChains_zero _, single_mem_chainsIn ?_ a⟩
  rintro _ ⟨_, rfl⟩
  exact hx

/-- A linear function on chains of points which vanishes on the points of a set vanishes on the
chains in it. -/
theorem eq_zero_of_mem_chainsIn_zero {N : Type*} [AddCommGroup N] (f : SChain M 0 →ₗ[ℤ] N)
    (h : ∀ x ∈ S, f (single (ContinuousMap.const (Splx 0) x) 1) = 0) {z : SChain M 0}
    (hz : z ∈ chainsIn S 0) : f z = 0 := by
  rw [chainsIn, supported_eq_span_single] at hz
  refine (Submodule.span_le (p := LinearMap.ker f)).2 ?_ hz
  rintro _ ⟨σ, hσ, rfl⟩
  have : σ = ContinuousMap.const (Splx 0) (σ (stdSimplex.vertex 0)) :=
    ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim _ _)
  show f (single σ 1) = 0
  rw [this]
  exact h _ (hσ ⟨_, rfl⟩)

section Manifold

variable [IsManifold I ∞ M]

/-- The boundary of a smooth chain in `S` is a smooth chain in `S`. -/
theorem sbdry_mem_smoothIn {c : SChain M (k + 1)} (hc : c ∈ smoothIn I S (k + 1)) :
    sbdry M k c ∈ smoothIn I S k :=
  ⟨sbdry_mem_smoothChains hc.1, sbdry_mem_chainsIn hc.2⟩

/-- Relative boundaries are relative cycles. -/
theorem relBoundaries_le_relCycles : relBoundaries I R S k ≤ relCycles I R S k := by
  refine sup_le ?_ fun z hz => mem_relCycles.2
    ⟨smoothIn_mono inter_subset_left hz,
      isRelCycle_of_mem (chainsIn_mono inter_subset_right hz.2)⟩
  rintro _ ⟨a, ha, rfl⟩
  exact mem_relCycles.2 ⟨sbdry_mem_smoothIn ha, isRelCycle_sbdry a⟩

/-- A relative cycle in a union of two open sets is, modulo relative boundaries, the sum of two
smooth chains in the sets. -/
theorem exists_relCycles_decomposition [T2Space M] {V₁ V₂ : Set M} (h₁ : IsOpen V₁)
    (h₂ : IsOpen V₂) {z : SChain M (k + 1)} (hz : z ∈ relCycles I R (V₁ ∪ V₂) (k + 1)) :
    ∃ a ∈ smoothIn I V₁ (k + 1), ∃ b ∈ smoothIn I V₂ (k + 1),
      sbdry M k a + sbdry M k b ∈ chainsIn R k ∧
        z - (a + b) ∈ relBoundaries I R (V₁ ∪ V₂) (k + 1) := by
  obtain ⟨⟨hzs, hzc⟩, hzR⟩ := hz
  obtain ⟨D, hDin, hDs', a, ha, b, hb, heq, hab'⟩ := exists_small_decomposition h₁ h₂ hzc
  have hDs := hDs' _ (isAffineStable_smoothMaps I M)
  have hab := hab' _ (isAffineStable_smoothMaps I M)
  have hD₁ : D (k + 1) z ∈ smoothIn I (V₁ ∪ V₂) (k + 2) :=
    ⟨hDs _ _ hzs, hDin _ _ _ hzc⟩
  have hD₀ : D k (sbdry M k z) ∈ smoothIn I ((V₁ ∪ V₂) ∩ R) (k + 1) := by
    refine ⟨hDs _ _ (sbdry_mem_smoothChains hzs), ?_⟩
    rw [chainsIn_inter]
    exact ⟨hDin _ _ _ (sbdry_mem_chainsIn hzc), hDin _ _ _ hzR⟩
  refine ⟨a, ⟨(hab hzs).1, ha⟩, b, ⟨(hab hzs).2, hb⟩, ?_, ?_⟩
  · have : sbdry M k a + sbdry M k b = sbdry M k z - sbdry M k (D k (sbdry M k z)) := by
      conv_rhs => arg 1; rw [heq]
      simp only [map_add, sbdry_sbdry]
      abel
    rw [this]
    exact Submodule.sub_mem _ hzR
      (sbdry_mem_chainsIn (chainsIn_mono inter_subset_right hD₀.2))
  · rw [show z - (a + b) = sbdry M (k + 1) (D (k + 1) z) + D k (sbdry M k z) by
      conv_lhs => arg 1; rw [heq]
      abel]
    exact Submodule.add_mem _ (sbdry_mem_relBoundaries hD₁) (Submodule.mem_sup_right hD₀)

end Manifold

section Forms

variable (P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ))

/-- The forms with the condition `P` integrate to zero over the smooth chains in `R`. -/
def IntegralVanishesOn [IsManifold I ∞ M] (R : Set M) : Prop :=
  ∀ (k : ℕ) (U : Set M), IsOpen U → ∀ η ∈ smoothFormsOn P U k, ∀ c ∈ smoothIn I (U ∩ R) k,
    schainIntegral I η c = 0

variable {P} [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A form of degree zero with zero periods at the points of a set vanishes there. -/
theorem eq_zero_of_forall_schainIntegral_zero
    {η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ}
    (h : ∀ z ∈ relCycles I R S 0, schainIntegral I η z = 0) {x : M} (hx : x ∈ S) : η x = 0 := by
  have := h _ (single_mem_relCycles_zero hx 1)
  rw [schainIntegral_single_zero, one_smul] at this
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Subsingleton.elim v ![]]
  exact this

/-- A closed form restricted to a smaller open set is closed. -/
theorem cocyclesOn_mono {U V : Set M} (h : V ⊆ U)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : η ∈ cocyclesOn P U k) :
    η ∈ cocyclesOn P V k :=
  cocyclesOn_anti h k hη

/-- The exterior derivative of a form smooth on an open set is closed there. -/
theorem extDeriv_mem_cocyclesOn (hd : IsStableUnderExtDeriv P) {U : Set M} (hU : IsOpen U)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : η ∈ smoothFormsOn P U k) :
    extDeriv I η ∈ cocyclesOn P U (k + 1) :=
  ⟨fun x hx => ⟨contDiffWithinAt_formInChart_extDeriv hU (fun y hy => (hη y hy).1) hx,
      hd k U hU η hη x hx⟩,
    fun _ hx => extDeriv_extDeriv_apply hU (fun y hy => (hη y hy).1) hx⟩

/-- Two closed forms which agree on the intersection of two open sets glue to a closed form. -/
theorem exists_glued_cocycle {V₁ V₂ : Set M} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    {a b : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (ha : a ∈ cocyclesOn P V₁ k)
    (hb : b ∈ cocyclesOn P V₂ k) (hab : ∀ x ∈ V₁ ∩ V₂, a x = b x) :
    ∃ w ∈ cocyclesOn P (V₁ ∪ V₂) k, (∀ x ∈ V₁, w x = a x) ∧ ∀ x ∈ V₂, w x = b x := by
  classical
  set w : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
    fun x => if x ∈ V₁ then a x else b x with hw
  have h₁ : ∀ x ∈ V₁, w x = a x := fun _ hx => if_pos hx
  have h₂ : ∀ x ∈ V₂, w x = b x := fun x hx => by
    by_cases h : x ∈ V₁
    · rw [h₁ x h, hab x ⟨h, hx⟩]
    · exact if_neg h
  have e₁ : ∀ x ∈ V₁, ∀ᶠ y in 𝓝 x, w y = a y := fun x hx =>
    eventually_of_mem (hV₁.mem_nhds hx) h₁
  have e₂ : ∀ x ∈ V₂, ∀ᶠ y in 𝓝 x, w y = b y := fun x hx =>
    eventually_of_mem (hV₂.mem_nhds hx) h₂
  refine ⟨w, ⟨mem_smoothFormsOn_of_eventuallyEq fun x hx => ?_, fun x hx => ?_⟩, h₁, h₂⟩
  · exact hx.elim (fun h => ⟨a, (ha.1 x h).1, (ha.1 x h).2, e₁ x h⟩)
      fun h => ⟨b, (hb.1 x h).1, (hb.1 x h).2, e₂ x h⟩
  · rcases hx with h | h
    · rw [extDeriv_congr_of_eventuallyEq (e₁ x h), ha.2 x h]
    · rw [extDeriv_congr_of_eventuallyEq (e₂ x h), hb.2 x h]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- A closed form has zero periods on relative boundaries. -/
theorem schainIntegral_eq_zero_of_mem_relBoundaries (hvan : IntegralVanishesOn P R) {U : Set M}
    (hU : IsOpen U) {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn P U k) {z : SChain M k} (hz : z ∈ relBoundaries I R U k) :
    schainIntegral I η z = 0 := by
  obtain ⟨_, ⟨a, ha, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add, schainIntegral_sbdry_eq_zero hU hη ha.1 ha.2, hvan k U hU η hη.1 r hr, add_zero]

/-- An exact form has zero periods. -/
theorem schainIntegral_eq_zero_of_mem_coboundariesOn (hvan : IntegralVanishesOn P R) {U : Set M}
    (hU : IsOpen U) {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : η ∈ coboundariesOn P U k) {z : SChain M k} (hz : z ∈ relCycles I R U k) :
    schainIntegral I η z = 0 := by
  cases k with
  | zero =>
    rw [schainIntegral_congr hz.2 (θ := 0) fun y hy => hη y hy, schainIntegral_zero]
  | succ k =>
    obtain ⟨α, hα, hαd⟩ := hη
    rw [schainIntegral_congr hz.1.2 (θ := extDeriv I α) fun y hy => (hαd y hy).symm,
      schainIntegral_extDeriv hU hα hz.1.1 hz.1.2]
    refine hvan k U hU α hα _ ⟨sbdry_mem_smoothChains hz.1.1, ?_⟩
    rw [chainsIn_inter]
    exact ⟨sbdry_mem_chainsIn hz.1.2, hz.2⟩

end Forms

end Manifold.DeRhamPeriods
