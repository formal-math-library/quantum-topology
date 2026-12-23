/-
The differential of pull-backs across strata.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Strata
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Differentials of pull-backs across strata

When two forms regular along the strata are a form and its differential off them for small
heights, so are their pull-backs by a map which meets the strata flatly, with small heights.  Near
a point each height either has a sign or vanishes nearby, on a dense set; there a further
parameter moves the vanishing heights off the strata, and the law at positive values of the
parameter passes to the value zero by continuity.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.extDeriv_strataPullback`: the law.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped ContDiff Topology

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {ι : Type*}
  [Fintype ι] [DecidableEq ι] {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set X} {V : Set E}
  {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ} {φ : E → X} {gp gm : ι → E → ℝ}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [DecidableEq ι] in
/-- The differential of a pull-back, smooth on an open set, is continuous there. -/
theorem continuousOn_extDeriv {G : E → E [⋀^Fin p]→L[ℝ] ℝ} (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ G V) : ContinuousOn (extDeriv G) V :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp_continuousOn
    (hG.continuousOn_fderiv_of_isOpen hV (by simp))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [DecidableEq ι] [NormedSpace ℝ E] in
/-- Of two non-negative functions one is positive, or both vanish, on part of each open set. -/
theorem exists_open_sign {f g : E → ℝ} (hf : ContinuousOn f V)
    (hg : ContinuousOn g V) (hf0 : ∀ z ∈ V, 0 ≤ f z) (hg0 : ∀ z ∈ V, 0 ≤ g z) {W : Set E}
    (hW : IsOpen W) (hWV : W ⊆ V) (hne : W.Nonempty) :
    ∃ W' : Set E, IsOpen W' ∧ W' ⊆ W ∧ W'.Nonempty ∧
      ((∀ z ∈ W', 0 < f z) ∨ (∀ z ∈ W', 0 < g z) ∨ ∀ z ∈ W', f z = 0 ∧ g z = 0) := by
  by_cases hp : ∃ z ∈ W, 0 < f z
  · refine ⟨W ∩ f ⁻¹' Ioi 0, (hf.mono hWV).isOpen_inter_preimage hW isOpen_Ioi,
      inter_subset_left, ?_, Or.inl fun z hz => hz.2⟩
    obtain ⟨z, hz, h⟩ := hp
    exact ⟨z, hz, h⟩
  by_cases hq : ∃ z ∈ W, 0 < g z
  · refine ⟨W ∩ g ⁻¹' Ioi 0, (hg.mono hWV).isOpen_inter_preimage hW isOpen_Ioi,
      inter_subset_left, ?_, Or.inr (Or.inl fun z hz => hz.2)⟩
    obtain ⟨z, hz, h⟩ := hq
    exact ⟨z, hz, h⟩
  push Not at hp hq
  exact ⟨W, hW, subset_rfl, hne, Or.inr (Or.inr fun z hz =>
    ⟨le_antisymm (hp z hz) (hf0 z (hWV hz)), le_antisymm (hq z hz) (hg0 z (hWV hz))⟩)⟩

/-- **Pull-back across strata commutes with the differential.** -/
theorem extDeriv_strataPullback {κ : Type*} [Fintype κ] (b : Basis κ ℝ X)
    {F' : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (hF : IsStrataRegular b U F) (hF' : IsStrataRegular b U F') (hV : IsOpen V) (hgp : ∀ i, IsFlat V (gp i))
    (hgm : ∀ i, IsFlat V (gm i)) (hzero : ∀ i, ∀ y ∈ V, gp i y = 0 ∨ gm i y = 0)
    (hφ : ContDiffOn ℝ ∞ φ V) (hmap : MapsTo φ V U)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : ∀ i, ∀ y ∈ V, |gp i y - gm i y| < δ)
    (hoff : ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => {a : ℝ | a ≠ 0 ∧ |a| < δ}))
    (hderiv : ∀ z ∈ U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ}, extDeriv F z = F' z)
    {y : E} (hy : y ∈ V) :
    extDeriv (strataPullback F φ gp gm) y = strataPullback F' φ gp gm y := by
  classical
  set G := strataPullback F φ gp gm
  have hG : ContDiffOn ℝ ∞ G V := contDiffOn_strataPullback b hF hV hgp hgm hzero hφ hmap
  have hGc := continuousOn_extDeriv hV hG
  set D := strataPullback F' φ gp gm with hD
  have hDc : ContinuousOn D V :=
    (contDiffOn_strataPullback b hF' hV hgp hgm hzero hφ hmap).continuousOn
  -- where the two sides agree is closed in `V`, so it is enough to reach every open subset
  suffices hdense : ∀ W : Set E, IsOpen W → W ⊆ V → W.Nonempty → ∃ z ∈ W, extDeriv G z = D z by
    by_contra h0
    obtain ⟨z, hz, hz0⟩ := hdense _ ((hGc.sub hDc).isOpen_inter_preimage hV
      (isOpen_compl_singleton (x := (0 : E [⋀^Fin (p + 1)]→L[ℝ] ℝ)))) inter_subset_left
      ⟨y, hy, sub_ne_zero.2 h0⟩
    exact hz.2 (sub_eq_zero.2 hz0)
  intro W hW hWV hne
  -- shrink until every height has a sign or vanishes
  obtain ⟨W', hW', hW'W, hne', hsign⟩ : ∃ W' : Set E, IsOpen W' ∧ W' ⊆ W ∧ W'.Nonempty ∧
      ∀ i, (∀ z ∈ W', 0 < gp i z) ∨ (∀ z ∈ W', 0 < gm i z) ∨
        ∀ z ∈ W', gp i z = 0 ∧ gm i z = 0 := by
    suffices H : ∀ s : Finset ι, ∃ W' : Set E, IsOpen W' ∧ W' ⊆ W ∧ W'.Nonempty ∧
        ∀ i ∈ s, (∀ z ∈ W', 0 < gp i z) ∨ (∀ z ∈ W', 0 < gm i z) ∨
          ∀ z ∈ W', gp i z = 0 ∧ gm i z = 0 by
      obtain ⟨W', h1, h2, h3, h4⟩ := H Finset.univ
      exact ⟨W', h1, h2, h3, fun i => h4 i (Finset.mem_univ i)⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨W, hW, subset_rfl, hne, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a t _ ih =>
      obtain ⟨W₁, h1, h2, h3, h4⟩ := ih
      obtain ⟨W₂, k1, k2, k3, k4⟩ := exists_open_sign (hgp a).1.continuousOn
        (hgm a).1.continuousOn (hgp a).2.1 (hgm a).2.1 h1 (h2.trans hWV) h3
      refine ⟨W₂, k1, k2.trans h2, k3, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact k4
      · rcases h4 i hi with h | h | h
        · exact Or.inl fun z hz => h z (k2 hz)
        · exact Or.inr (Or.inl fun z hz => h z (k2 hz))
        · exact Or.inr (Or.inr fun z hz => h z (k2 hz))
  obtain ⟨y₀, hy₀⟩ := hne'
  refine ⟨y₀, hW'W hy₀, ?_⟩
  have hW'V := hW'W.trans hWV
  -- the vanishing heights are moved off by a parameter
  set gp' : ι → E × ℝ → ℝ := fun i =>
    if ∀ z ∈ W', gp i z = 0 ∧ gm i z = 0 then expNegInvGlue ∘ Prod.snd else gp i ∘ Prod.fst
  set gm' : ι → E × ℝ → ℝ := fun i => gm i ∘ Prod.fst
  have hV' : IsOpen (W' ×ˢ (univ : Set ℝ)) := hW'.prod isOpen_univ
  have hfst : ∀ {f : E → ℝ}, IsFlat V f → IsFlat (W' ×ˢ (univ : Set ℝ)) (f ∘ Prod.fst) :=
    fun hf => hf.comp hV' hV contDiff_fst.contDiffOn fun z hz => hW'V hz.1
  have hgp' : ∀ i, IsFlat (W' ×ˢ (univ : Set ℝ)) (gp' i) := fun i => by
    by_cases h : ∀ z ∈ W', gp i z = 0 ∧ gm i z = 0
    · simp only [gp', if_pos h]
      exact isFlat_expNegInvGlue.comp hV' isOpen_univ contDiff_snd.contDiffOn (mapsTo_univ _ _)
    · simp only [gp', if_neg h]
      exact hfst (hgp i)
  have hzero' : ∀ i, ∀ z ∈ W' ×ˢ (univ : Set ℝ), gp' i z = 0 ∨ gm' i z = 0 := fun i z hz => by
    by_cases h : ∀ z ∈ W', gp i z = 0 ∧ gm i z = 0
    · exact Or.inr (h _ hz.1).2
    · simp only [gp', gm', if_neg h, Function.comp_apply]
      exact hzero i _ (hW'V hz.1)
  have hφ' : ContDiffOn ℝ ∞ (φ ∘ Prod.fst) (W' ×ˢ (univ : Set ℝ)) :=
    hφ.comp contDiff_fst.contDiffOn fun z hz => hW'V hz.1
  set G' := strataPullback F (φ ∘ Prod.fst) gp' gm'
  have hG' : ContDiffOn ℝ ∞ G' (W' ×ˢ (univ : Set ℝ)) := contDiffOn_strataPullback b hF hV' hgp'
    (fun i => hfst (hgm i)) hzero' hφ' fun z hz => hmap (hW'V hz.1)
  set h' : E × ℝ → X × (ι → ℝ) := fun z => (φ z.1, fun i => gp' i z - gm' i z)
  have hh' : ∀ z ∈ W' ×ˢ (univ : Set ℝ), HasFDerivAt h'
      ((fderiv ℝ (φ ∘ Prod.fst) z).prod
        (ContinuousLinearMap.pi fun i => fderiv ℝ (gp' i - gm' i) z)) z := fun z hz =>
    ((hφ'.contDiffAt (hV'.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_pi.2 fun i => ((((hgp' i).1.sub (hfst (hgm i)).1).contDiffAt
        (hV'.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt)
  have hh's : ContDiffOn ℝ ∞ h' (W' ×ˢ (univ : Set ℝ)) :=
    hφ'.prodMk (contDiffOn_pi.2 fun i => (hgp' i).1.sub (hfst (hgm i)).1)
  set D' := strataPullback F' (φ ∘ Prod.fst) gp' gm'
  -- the law at positive parameters
  have hpos : ∀ τ : ℝ, 0 < τ → expNegInvGlue τ < δ →
      extDeriv G' (y₀, τ) = D' (y₀, τ) := fun τ hτ hτδ => by
    have hz : (y₀, τ) ∈ W' ×ˢ (univ : Set ℝ) := ⟨hy₀, trivial⟩
    have hev : G' =ᶠ[𝓝 (y₀, τ)] fun z => (F (h' z)).compContinuousLinearMap (fderiv ℝ h' z) :=
      eventually_of_mem (hV'.mem_nhds hz) fun z hz => by
        simp only [G', strataPullback, (hh' z hz).fderiv]
        rfl
    have hmem : h' (y₀, τ) ∈ U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ} := by
      refine ⟨hmap (hW'V hy₀), fun i _ => ?_⟩
      have hg : ∀ {f : ι → E → ℝ}, (∀ i, IsFlat V (f i)) → 0 ≤ f i y₀ :=
        fun hf => (hf i).2.1 _ (hW'V hy₀)
      by_cases h : ∀ z ∈ W', gp i z = 0 ∧ gm i z = 0
      · simpa [h', gp', gm', if_pos h, (h _ hy₀).2, (expNegInvGlue.pos_of_pos hτ).ne',
          abs_of_nonneg (expNegInvGlue.nonneg τ)] using hτδ
      · rcases hsign i with hs | hs | hs
        · have h0 : gm i y₀ = 0 := (hzero i _ (hW'V hy₀)).resolve_left (hs _ hy₀).ne'
          simpa [h', gp', gm', if_neg h, h0, (hs _ hy₀).ne'] using hsmall i _ (hW'V hy₀)
        · have h0 : gp i y₀ = 0 := (hzero i _ (hW'V hy₀)).resolve_right (hs _ hy₀).ne'
          simpa [h', gp', gm', if_neg h, h0, (hs _ hy₀).ne'] using hsmall i _ (hW'V hy₀)
        · exact absurd hs h
    have hO : IsOpen (U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ}) :=
      hF.isOpen.prod (isOpen_set_pi finite_univ fun _ _ =>
        isOpen_ne.inter (isOpen_lt continuous_abs continuous_const))
    rw [hev.extDeriv.eq_of_nhds, extDeriv_pullback (r := ∞)
      ((hoff.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp))
      (hh's.contDiffAt (hV'.mem_nhds hz)) (by simp [minSmoothness_of_isRCLikeNormedField]; decide),
      hderiv _ hmem, (hh' _ hz).fderiv]
    rfl
  have hzero0 : extDeriv G' (y₀, 0) = D' (y₀, 0) := by
    have hc : ContinuousAt (fun τ : ℝ => extDeriv G' (y₀, τ)) 0 :=
      ((continuousOn_extDeriv hV' hG').continuousAt (hV'.mem_nhds ⟨hy₀, trivial⟩)).comp
        (continuousAt_const.prodMk continuousAt_id)
    have hc' : ContinuousAt (fun τ : ℝ => D' (y₀, τ)) 0 :=
      (((contDiffOn_strataPullback b hF' hV' hgp' (fun i => hfst (hgm i)) hzero' hφ' fun z hz =>
        hmap (hW'V hz.1)).continuousOn).continuousAt (hV'.mem_nhds ⟨hy₀, trivial⟩)).comp
          (continuousAt_const.prodMk continuousAt_id)
    exact tendsto_nhds_unique (hc.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      ((hc'.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).congr' (((expNegInvGlue.contDiff (n := 0)).continuous.tendsto' 0 0
        (expNegInvGlue.zero_of_nonpos le_rfl) |>.mono_left nhdsWithin_le_nhds |>.eventually
          (gt_mem_nhds hδ)).mp (eventually_of_mem self_mem_nhdsWithin fun τ hτ hτδ =>
        (hpos τ hτ hτδ).symm)))
  -- the slice at zero is the given pull-back
  have hslice : ∀ {q : ℕ} (K : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ), ∀ z ∈ W',
      strataPullback K φ gp gm z = (strataPullback K (φ ∘ Prod.fst) gp' gm'
        (ContinuousLinearMap.inl ℝ E ℝ z)).compContinuousLinearMap
          (fderiv ℝ (ContinuousLinearMap.inl ℝ E ℝ) z) := by
    intro q K z hz
    have hval : ∀ i, ∀ z ∈ W', gp' i (z, 0) = gp i z := fun i z hz => by
      by_cases h : ∀ z ∈ W', gp i z = 0 ∧ gm i z = 0
      · simp [gp', if_pos h, (h z hz).1]
      · simp [gp', if_neg h]
    have hd : ∀ i, (fderiv ℝ (gp' i - gm' i) (z, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ) =
        fderiv ℝ (gp i - gm i) z := fun i => by
      have hdi : DifferentiableAt ℝ (gp' i - gm' i) (ContinuousLinearMap.inl ℝ E ℝ z) :=
        (((hgp' i).1.sub (hfst (hgm i)).1).contDiffAt
          (hV'.mem_nhds ⟨hz, trivial⟩)).differentiableAt (by simp)
      have hc := fderiv_comp z hdi (ContinuousLinearMap.inl ℝ E ℝ).differentiableAt
      rw [(ContinuousLinearMap.inl ℝ E ℝ).fderiv] at hc
      refine hc.symm.trans (Filter.EventuallyEq.fderiv_eq ?_)
      filter_upwards [hW'.mem_nhds hz] with w hw
      simp [gm', hval i w hw]
    have hdφ : (fderiv ℝ (φ ∘ Prod.fst) (z, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ) =
        fderiv ℝ φ z := by
      rw [fderiv_comp (z, (0 : ℝ)) ((hφ.contDiffAt (hV.mem_nhds (hW'V hz))).differentiableAt
        (by simp)) differentiableAt_fst, fderiv_fst]
      exact ContinuousLinearMap.ext fun v => rfl
    rw [(ContinuousLinearMap.inl ℝ E ℝ).fderiv]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [strataPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.inl_apply, Function.comp_apply]
    have hpt : (φ z, fun i => gp' i (z, 0) - gm' i (z, 0)) = (φ z, fun i => gp i z - gm i z) := by
      simp [gm', hval _ z hz]
    rw [hpt]
    refine congrArg _ (funext fun s => Prod.ext ?_ (funext fun i => ?_))
    · simpa using (congrArg (fun M : E →L[ℝ] X => M (v s)) hdφ).symm
    · simpa using (congrArg (fun M : E →L[ℝ] ℝ => M (v s)) (hd i)).symm
  rw [(Filter.EventuallyEq.extDeriv (ω₁ := G) (eventually_of_mem (hW'.mem_nhds hy₀)
      (hslice F))).eq_of_nhds,
    extDeriv_pullback (r := ∞)
    ((hG'.contDiffAt (hV'.mem_nhds (show ContinuousLinearMap.inl ℝ E ℝ y₀ ∈ W' ×ˢ (univ : Set ℝ)
      from ⟨hy₀, trivial⟩))).differentiableAt (by simp))
    (ContinuousLinearMap.inl ℝ E ℝ).contDiff.contDiffAt
    (by simp [minSmoothness_of_isRCLikeNormedField]; decide)]
  simp only [ContinuousLinearMap.inl_apply, hzero0]
  exact (hslice F' y₀ hy₀).symm

end QuantisationTheory.BVBFV.SeamRegularisation
