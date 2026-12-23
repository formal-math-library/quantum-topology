/-
From the compact sets of a manifold to the whole manifold.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Boundary

/-!
# The de Rham theorem along an exhaustion by compact sets

If every compact set of a manifold is determined by periods, then so is the manifold.  Closed forms
near the sets of an exhaustion with the periods of one function on chains differ by exact forms;
these are cut off and subtracted, and the forms become restrictions of one form.

## Main results

* `Manifold.DeRhamPeriods.exists_smoothFormsOn_univ`
* `Manifold.DeRhamPeriods.isPeriodDetermined_univ_of_forall_isCompact`
* `Manifold.DeRhamPeriods.isPeriodDetermined_univ_of_sigmaCompactSpace`
-/

open Set Filter SingularSubdivision Finsupp
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)} {R : Set M} {q : ℕ}

/-- A form exact near a closed set agrees on it with a closed form exact everywhere. -/
theorem exists_mem_coboundariesOn_univ (hd : IsStableUnderExtDeriv P) {K W : Set M}
    (hK : IsClosed K) (hW : IsOpen W) (hKW : K ⊆ W)
    {δ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hδ : δ ∈ coboundariesOn P W q) :
    ∃ e ∈ cocyclesOn P univ q, e ∈ coboundariesOn P univ q ∧ ∀ x ∈ K, e x = δ x := by
  classical
  cases q with
  | zero => exact ⟨0, zero_mem _, zero_mem _, fun x hx => (hδ x (hKW hx)).symm⟩
  | succ q =>
    obtain ⟨β, hβ, hβδ⟩ := hδ
    have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    have := Manifold.metrizableSpace I M
    obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
      hW.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKW)
    have hγ := indicator_fun_smul_mem (V := univ) hW f.contMDiff hβ fun x _ => by
      by_cases hx : x ∈ W
      · exact Or.inr hx
      · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf0 hx)
    refine ⟨_, extDeriv_mem_cocyclesOn hd isOpen_univ hγ, ⟨_, hγ, fun _ _ => rfl⟩, fun x hx => ?_⟩
    rw [← hβδ x (hKW hx)]
    refine extDeriv_congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds (hKW hx), eventually_nhdsSet_iff_forall.1 hf1 x hx] with y hyW hy
    have hy' : f y = 1 := hy
    rw [if_pos hyW, hy', one_smul]

/-- **A form from forms near compact sets.**  If near every compact set there is a form with the
derivative `ξ` and with the periods `φ`, and the compact sets are determined by periods, then there
is such a form on the manifold. -/
theorem exists_smoothFormsOn_univ (hd : IsStableUnderExtDeriv P) (hvan : IntegralVanishesOn P R)
    (h : ∀ K, IsCompact K → IsPeriodDetermined P R K)
    {ξ : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ} {φ : SChain M q →ₗ[ℤ] ℝ}
    (hξ : ∀ K, IsCompact K → ∃ W, IsOpen W ∧ K ⊆ W ∧ ∃ α ∈ smoothFormsOn P W q,
      (∀ x ∈ W, extDeriv I α x = ξ x) ∧ ∀ z ∈ relCycles I R W q, schainIntegral I α z = φ z) :
    ∃ θ ∈ smoothFormsOn P univ q, (∀ x, extDeriv I θ x = ξ x) ∧
      ∀ z ∈ relCycles I R univ q, schainIntegral I θ z = φ z := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K : CompactExhaustion M := default
  choose W hW hKW α hα hαξ hαφ using fun n => hξ (K n) (K.isCompact n)
  -- the differences agree with exact forms
  have hdiff (n : ℕ) : ∃ e ∈ cocyclesOn P univ q, e ∈ coboundariesOn P univ q ∧
      ∀ x ∈ K n, e x = (α (n + 1) - α n) x := by
    have hV : IsOpen (W (n + 1) ∩ W n) := (hW _).inter (hW n)
    have h₁ := smoothFormsOn_anti (V := W (n + 1) ∩ W n) inter_subset_left q (hα (n + 1))
    have h₀ := smoothFormsOn_anti (V := W (n + 1) ∩ W n) inter_subset_right q (hα n)
    obtain ⟨V, hV, hKV, -, hex⟩ := (h (K n) (K.isCompact n)).exists_primitive q _ hV
      (subset_inter ((K.subset_succ n).trans (hKW _)) (hKW n)) (α (n + 1) - α n)
      ⟨sub_mem h₁ h₀, fun x hx => by
        rw [extDeriv_sub_apply h₁ h₀ hx, hαξ _ x hx.1, hαξ _ x hx.2, sub_self]⟩ fun z hz => by
        rw [schainIntegral_sub hV h₁ h₀ (relCycles_le_smoothIn hz).1 (relCycles_le_smoothIn hz).2,
          hαφ _ z (relCycles_mono inter_subset_left hz),
          hαφ _ z (relCycles_mono inter_subset_right hz), sub_self]
    exact exists_mem_coboundariesOn_univ hd (K.isCompact n).isClosed hV hKV hex
  choose e he he' heα using hdiff
  let s (n : ℕ) : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ := ∑ k ∈ Finset.range n, e k
  have hs (n : ℕ) : s n ∈ cocyclesOn P univ q := sum_mem fun k _ => he k
  have hs' (n : ℕ) : s n ∈ coboundariesOn P univ q := sum_mem fun k _ => he' k
  let θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ := fun x => (α (K.find x) - s (K.find x)) x
  have hθ (n : ℕ) (x : M) (hx : x ∈ K n) : θ x = (α n - s n) x := by
    induction n, K.mem_iff_find_le.1 hx using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hxn := K.mem_iff_find_le.2 hn
      rw [ih hxn]
      show α n x - s n x = α (n + 1) x - (∑ k ∈ Finset.range (n + 1), e k) x
      rw [Finset.sum_range_succ, Pi.add_apply, heα n x hxn]
      show α n x - s n x = α (n + 1) x - (s n x + (α (n + 1) x - α n x))
      abel
  have hev (x : M) : ∃ n, x ∈ W n ∧ ∀ᶠ y in 𝓝 x, θ y = (α n - s n) y := by
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    exact ⟨n, hKW n (mem_of_mem_nhds hn), eventually_of_mem hn (hθ n)⟩
  have hαs (n : ℕ) : α n - s n ∈ smoothFormsOn P (W n) q :=
    sub_mem (hα n) (smoothFormsOn_anti (subset_univ _) q (hs n).1)
  refine ⟨θ, mem_smoothFormsOn_of_eventuallyEq fun x _ => ?_, fun x => ?_, fun z hz => ?_⟩
  · obtain ⟨n, hxn, hn⟩ := hev x
    exact ⟨_, (hαs n x hxn).1, (hαs n x hxn).2, hn⟩
  · obtain ⟨n, hxn, hn⟩ := hev x
    rw [extDeriv_congr_of_eventuallyEq hn,
      extDeriv_sub_apply (hα n) (smoothFormsOn_anti (subset_univ _) q (hs n).1) hxn, hαξ n x hxn,
      (hs n).2 x (mem_univ x), sub_zero]
  · obtain ⟨L, hL, -, hzL⟩ := exists_isCompact_mem_chainsIn (relCycles_le_smoothIn hz).2
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hL
    have hzW := chainsIn_mono (hn.trans (hKW n)) hzL
    rw [schainIntegral_congr hzL fun y hy => hθ n y (hn hy),
      schainIntegral_sub (hW n) (hα n) (smoothFormsOn_anti (subset_univ _) q (hs n).1)
        (relCycles_le_smoothIn hz).1 hzW,
      schainIntegral_eq_zero_of_mem_coboundariesOn hvan isOpen_univ (hs' n) hz, sub_zero]
    exact hαφ n z (mem_relCycles.2 ⟨⟨(relCycles_le_smoothIn hz).1, hzW⟩, (mem_relCycles.1 hz).2⟩)

/-- **A manifold whose compact sets are determined by periods is determined by periods.** -/
theorem isPeriodDetermined_univ_of_forall_isCompact (hd : IsStableUnderExtDeriv P)
    (hvan : IntegralVanishesOn P R) (h : ∀ K, IsCompact K → IsPeriodDetermined P R K) :
    IsPeriodDetermined P R (univ : Set M) where
  exists_primitive q U hU hKU η hη hz := by
    obtain rfl := univ_subset_iff.1 hKU
    refine ⟨univ, hU, subset_rfl, subset_rfl, ?_⟩
    cases q with
    | zero => exact fun x hx => eq_zero_of_forall_schainIntegral_zero hz hx
    | succ p =>
      -- a function on chains with the periods of all primitives
      let pa : smoothIn I (univ : Set M) (p + 1) × smoothIn I (univ ∩ R) p →ₗ[ℤ]
          SChain M (p + 1) := (smoothIn I univ (p + 1)).subtype ∘ₗ LinearMap.fst ℤ _ _
      let pr : smoothIn I (univ : Set M) (p + 1) × smoothIn I (univ ∩ R) p →ₗ[ℤ] SChain M p :=
        (smoothIn I (univ ∩ R) p).subtype ∘ₗ LinearMap.snd ℤ _ _
      obtain ⟨φ, hφ⟩ := AlgebraicTopology.exists_linearMap_comp_eq_of_ker_le
        (Module.Baer.of_divisible ℝ) (sbdry M p ∘ₗ pa + pr) (schainIntegral I η ∘ₗ pa)
        fun ⟨⟨a, ha⟩, ⟨r, hr⟩⟩ hker => hz a ⟨ha, by
          have e : sbdry M p a + r = 0 := hker
          show sbdry M p a ∈ chainsIn R p
          rw [eq_neg_of_add_eq_zero_left e]
          exact neg_mem (chainsIn_mono inter_subset_right hr.2)⟩
      have hφ' : ∀ a ∈ smoothIn I (univ : Set M) (p + 1), ∀ r ∈ smoothIn I (univ ∩ R) p,
          φ (sbdry M p a + r) = schainIntegral I η a :=
        fun a ha r hr => LinearMap.congr_fun hφ (⟨a, ha⟩, ⟨r, hr⟩)
      obtain ⟨θ, hθ, hθd, -⟩ := exists_smoothFormsOn_univ hd hvan h (ξ := η) (φ := φ)
        fun K hK => by
          obtain ⟨W, hW, hKW, -, α, hα, hαd⟩ :=
            (h K hK).exists_primitive (p + 1) univ hU (subset_univ _) η hη hz
          obtain ⟨V, hV, hKV, hVW, γ, hγ, hγφ⟩ :=
            (h K hK).exists_form p W hW hKW (schainIntegral I α - φ) fun z hz => by
              obtain ⟨_, ⟨a, ha, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 hz
              rw [LinearMap.sub_apply, hφ' a (smoothIn_mono (subset_univ _) ha) r
                (smoothIn_mono (inter_subset_inter_left R (subset_univ _)) hr), map_add,
                hvan p W hW α hα r hr, ← schainIntegral_extDeriv hW hα ha.1 ha.2,
                schainIntegral_congr ha.2 hαd, add_zero, sub_self]
          have hα' := smoothFormsOn_anti hVW p hα
          refine ⟨V, hV, hKV, α - γ, sub_mem hα' hγ.1, fun x hx => ?_, fun z hz => ?_⟩
          · rw [extDeriv_sub_apply hα' hγ.1 hx, hγ.2 x hx, sub_zero, hαd x (hVW hx)]
          · rw [schainIntegral_sub hV hα' hγ.1 (relCycles_le_smoothIn hz).1
              (relCycles_le_smoothIn hz).2, hγφ z hz]
            exact sub_sub_cancel _ _
      exact ⟨θ, hθ, fun x _ => hθd x⟩
  exists_form q U hU hKU c hc := by
    obtain rfl := univ_subset_iff.1 hKU
    obtain ⟨θ, hθ, hθd, hθc⟩ := exists_smoothFormsOn_univ hd hvan h (ξ := 0) (φ := c)
      fun K hK => by
        obtain ⟨W, hW, hKW, -, η, hη, hηc⟩ := (h K hK).exists_form q univ hU (subset_univ _) c hc
        exact ⟨W, hW, hKW, η, hη.1, hη.2, hηc⟩
    exact ⟨univ, hU, subset_rfl, subset_rfl, θ, ⟨hθ, fun x _ => hθd x⟩, hθc⟩
  exists_smoothing U hU hKU := by
    obtain rfl := univ_subset_iff.1 hKU
    refine ⟨univ, hU, subset_rfl, subset_rfl, fun k c hc hdc => ?_⟩
    obtain ⟨L, hL, -, hcL⟩ := exists_isCompact_mem_chainsIn hc.1
    obtain ⟨W, -, hLW, -, hs⟩ := (h L hL).exists_smoothing univ hU (subset_univ _)
    exact hs k c ⟨chainsIn_mono hLW hcL, hc.2⟩ hdc

section HalfSpace

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {R : Set M} (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ n).boundary M)
  (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R)

include hRc hRb hRo

/-- **A compact subset of a manifold with boundary is determined by periods** relative to a part
of the boundary which is closed and open in it. -/
theorem isPeriodDetermined_of_isCompact {K : Set M} (hK : IsCompact K) :
    IsPeriodDetermined (I := 𝓡∂ n) (tangentialZero R) R K := by
  have : LocallyCompactSpace (EuclideanHalfSpace n) := (𝓡∂ n).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace n) M
  have hu (K₁ K₂ : Set M) (hc₁ : IsCompact K₁) (hc₂ : IsCompact K₂)
      (a : IsPeriodDetermined (I := 𝓡∂ n) (tangentialZero R) R K₁)
      (b : IsPeriodDetermined (I := 𝓡∂ n) (tangentialZero R) R K₂)
      (d : IsPeriodDetermined (I := 𝓡∂ n) (tangentialZero R) R (K₁ ∩ K₂)) :
      IsPeriodDetermined (I := 𝓡∂ n) (tangentialZero R) R (K₁ ∪ K₂) :=
    IsPeriodDetermined.union (isStableUnderExtDeriv_tangentialZero hRb hRo)
      (integralVanishesOn_tangentialZero hRb) hc₁ hc₂ a b d
  choose L hL hxL hLs using fun x : M => exists_compact_subset
    (isOpen_extChartAt_source (I := 𝓡∂ n) x) (mem_extChartAt_source x)
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover L fun x _ => mem_interior_iff_mem_nhds.1 (hxL x)
  rw [← inter_eq_right.2 hs, iUnion₂_inter]
  exact biUnion_induction isPeriodDetermined_empty hu
    {D | IsCompact D ∧ ∃ c, D ⊆ (extChartAt (𝓡∂ n) c).source} (fun D hD => hD.1)
    (fun D hD D' hD' => ⟨hD.1.inter hD'.1, hD.2.imp fun _ h => inter_subset_left.trans h⟩)
    (fun D hD => hD.2.elim fun _ h => induction_subset_source isPeriodDetermined_empty hu
      (fun _ h => isPeriodDetermined_of_forall_exists_between h)
      (fun _ _ h => isPeriodDetermined_of_exists_chartBox hRc hRb hRo h) hD.1 h)
    s _ fun x _ => ⟨(hL x).inter hK, x, inter_subset_left.trans (hLs x)⟩

/-- **A σ-compact manifold with boundary is determined by periods** relative to a part of its
boundary which is closed and open in it. -/
theorem isPeriodDetermined_univ_of_sigmaCompactSpace :
    IsPeriodDetermined (I := 𝓡∂ n) (tangentialZero R) R (univ : Set M) :=
  isPeriodDetermined_univ_of_forall_isCompact (isStableUnderExtDeriv_tangentialZero hRb hRo)
    (integralVanishesOn_tangentialZero hRb) fun _ => isPeriodDetermined_of_isCompact hRc hRb hRo

end HalfSpace

end Manifold.DeRhamPeriods
