/-
The centre lines of two parametrised relative framed links with the same cores.
-/
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Canon.Lemmas.Skein.Relative.OffCocores
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Topology.FinitePieces

/-!
# Relative framed links with the same centre lines

Two relative framed links may be framings of the same system of curves: their centre lines are
the same closed curves and arcs, as sets, while their bands differ.  This file holds what is
needed to bring the parametrisation of one of them to the centre lines of the other, parameter
by parameter.

The centre lines of the two parametrisations are matched as the connected components of the set
of cores, a closed centre line with a closed one and the centre line of a rectangle with that of
a rectangle.  Two parametrisations of one arc which agree near its ends differ by an increasing
diffeomorphism of `[0, 1]` which is the identity near the ends.

## Main results

* `Skein.RelFibred.exists_arc_reparam`: two parametrisations of one arc which agree near the
  ends differ by an increasing diffeomorphism.
* `Skein.IsRelLinkParam.exists_equiv_of_relCoreSet_eq`: the matching of the centre lines of two
  parametrised relative framed links with the same cores.
* `Skein.IsRelLinkParam.injective_mfderiv_arcCore`: the centre line of a rectangle is immersed.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RelFibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-! ### Changing the parameter of an arc -/

/-- A function `θ`, continuous at `s₀`, through which a curve `γ'` factors near `s₀` over a curve
`γ` is smooth at `s₀`, when `γ'` is smooth at `s₀` and `γ` is smooth and immersed at `θ s₀`. -/
theorem contDiffAt_of_comp_eq [IsManifold I ∞ W] {γ γ' : ℝ → W} {θ : ℝ → ℝ} {s₀ : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ (θ s₀))
    (hd : Function.Injective (mfderiv 𝓘(ℝ, ℝ) I γ (θ s₀)))
    (hγ' : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ' s₀) (hθ : ContinuousAt θ s₀)
    (h : ∀ᶠ s in 𝓝 s₀, γ' s = γ (θ s)) : ContDiffAt ℝ ∞ θ s₀ := by
  set y : W := γ (θ s₀) with hy
  have hs₀ : γ' s₀ = y := h.self_of_nhds
  -- the curve `γ` read in a chart at `y`, and a functional that sees its velocity
  have hF : ContDiffAt ℝ ∞ (extChartAt I y ∘ γ) (θ s₀) :=
    (contMDiffAt_iff_target.1 hγ).2.contDiffAt
  have hmem : γ (θ s₀) ∈ (extChartAt I y).source := mem_extChartAt_source (I := I) y
  have hFinj : Function.Injective (fderiv ℝ (extChartAt I y ∘ γ) (θ s₀)) := by
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (θ s₀) := hγ.mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (γ (θ s₀)) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hmem)
    have hcomp := mfderiv_comp (θ s₀) hcd hfd
    rw [mfderiv_eq_fderiv] at hcomp
    rw [hcomp]
    exact (isInvertible_mfderiv_extChartAt (I := I) hmem).injective.comp hd
  set v : E := fderiv ℝ (extChartAt I y ∘ γ) (θ s₀) 1
  have hv0 : v ≠ 0 := (map_ne_zero_iff _ hFinj).2 one_ne_zero
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv0)
  have hℓv : ℓ v ≠ 0 := by
    rw [hℓ]
    exact_mod_cast norm_ne_zero_iff.2 hv0
  -- the inverse function theorem for the real function `ℓ ∘ chart ∘ γ`
  have hg : ContDiffAt ℝ ∞ (fun u => ℓ (extChartAt I y (γ u))) (θ s₀) :=
    ℓ.contDiff.contDiffAt.comp (θ s₀) hF
  have hgd : HasDerivAt (fun u => ℓ (extChartAt I y (γ u))) (ℓ v) (θ s₀) := by
    have h1 : HasFDerivAt (extChartAt I y ∘ γ) (fderiv ℝ (extChartAt I y ∘ γ) (θ s₀)) (θ s₀) :=
      (hF.differentiableAt (by simp)).hasFDerivAt
    exact (ℓ.hasFDerivAt.comp (θ s₀) h1).hasDerivAt
  have hge := hgd.hasFDerivAt_equiv hℓv
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv := hg.to_localInverse hge hn
  have hleft : ∀ᶠ u in 𝓝 (θ s₀), hg.localInverse hge hn (ℓ (extChartAt I y (γ u))) = u :=
    (hg.hasStrictFDerivAt' hge hn).eventually_left_inverse
  -- the curve `γ'` read in the same chart
  have hG : ContDiffAt ℝ ∞ (fun s => ℓ (extChartAt I y (γ' s))) s₀ := by
    have h1 : ContDiffAt ℝ ∞ (extChartAt I (γ' s₀) ∘ γ') s₀ :=
      (contMDiffAt_iff_target.1 hγ').2.contDiffAt
    rw [hs₀] at h1
    exact ℓ.contDiff.contDiffAt.comp s₀ h1
  have hcomp : ContDiffAt ℝ ∞
      (fun s => hg.localInverse hge hn (ℓ (extChartAt I y (γ' s)))) s₀ := by
    refine ContDiffAt.comp s₀ ?_ hG
    rw [hs₀]
    exact hinv
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hθ.eventually hleft, h] with s hs hs'
  rw [hs']
  exact hs.symm

/-- If a curve `γ'`, immersed at `s₀`, factors near `s₀` over a curve `γ` by a function `θ`,
the derivative of `θ` at `s₀` does not vanish. -/
theorem deriv_ne_zero_of_eventually_comp_eq {γ γ' : ℝ → W} {θ : ℝ → ℝ} {s₀ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (θ s₀)) (hθ : DifferentiableAt ℝ θ s₀)
    (h : ∀ᶠ s in 𝓝 s₀, γ' s = γ (θ s))
    (hd' : Function.Injective (mfderiv 𝓘(ℝ, ℝ) I γ' s₀)) : deriv θ s₀ ≠ 0 := by
  intro h0
  have hfun : γ' =ᶠ[𝓝 s₀] γ ∘ θ := h
  have h1 : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ θ) s₀ =
      (mfderiv 𝓘(ℝ, ℝ) I γ (θ s₀)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ s₀) :=
    mfderiv_comp s₀ hγ hθ.mdifferentiableAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ s₀ = 0 := by
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [fderiv_eq_smul_deriv, h0, smul_zero]
    rfl
  rw [hfun.mfderiv_eq, h1, h2, ContinuousLinearMap.comp_zero] at hd'
  have h3 : (1 : ℝ) = 0 := @hd' (1 : ℝ) (0 : ℝ) rfl
  exact one_ne_zero h3

/-- **Two parametrisations of one arc.**  Let `α` and `α'` be two curves which on `[0, 1]` are
continuous and injective with the same image, are smooth and immersed at the parameters of the
open interval, and agree near the two ends.  Then `α` is `α'` read through an increasing
diffeomorphism `ρ` of the line which is the identity near the ends of `[0, 1]` and outside. -/
theorem exists_arc_reparam [T2Space W] [IsManifold I ∞ W] {α α' : ℝ → W} {η : ℝ} (hη : 0 < η)
    (hη' : η < 1 / 2) (hc : ContinuousOn α (Icc 0 1)) (hc' : ContinuousOn α' (Icc 0 1))
    (hinj : InjOn α (Icc 0 1)) (hinj' : InjOn α' (Icc 0 1))
    (himg : α '' Icc 0 1 = α' '' Icc 0 1)
    (hsm : ∀ σ ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ α σ)
    (hsm' : ∀ σ ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ α' σ)
    (himm : ∀ σ ∈ Ioo (0 : ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I α σ))
    (himm' : ∀ σ ∈ Ioo (0 : ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I α' σ))
    (hend : ∀ σ ∈ Icc 0 η, α' σ = α σ ∧ α' (1 - σ) = α (1 - σ)) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ σ, 0 < deriv ρ σ) ∧
      (∀ σ, σ ≤ η / 2 ∨ 1 - η / 2 ≤ σ → ρ σ = σ) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ρ σ ∈ Icc (0 : ℝ) 1 ∧ α' (ρ σ) = α σ := by
  classical
  have hex : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ σ' ∈ Icc (0 : ℝ) 1, α' σ' = α σ := fun σ hσ => by
    have h1 : α σ ∈ α' '' Icc 0 1 := himg ▸ mem_image_of_mem α hσ
    obtain ⟨σ', hσ', h⟩ := h1
    exact ⟨σ', hσ', h⟩
  choose! ρ₀ hρ₀mem hρ₀ using hex
  have huniq : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ σ' ∈ Icc (0 : ℝ) 1, α' σ' = α σ → ρ₀ σ = σ' :=
    fun σ hσ σ' hσ' h => hinj' (hρ₀mem σ hσ) hσ' ((hρ₀ σ hσ).trans h.symm)
  -- the change of parameter is the identity near the ends
  have hid0 : ∀ σ ∈ Icc 0 η, ρ₀ σ = σ := fun σ hσ =>
    huniq σ ⟨hσ.1, by linarith [hσ.2]⟩ σ ⟨hσ.1, by linarith [hσ.2]⟩ (hend σ hσ).1
  have hid1 : ∀ σ ∈ Icc (1 - η) 1, ρ₀ σ = σ := fun σ hσ => by
    have h1 : 1 - σ ∈ Icc 0 η := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have h2 := (hend (1 - σ) h1).2
    rw [sub_sub_cancel] at h2
    exact huniq σ ⟨by linarith [hσ.1], hσ.2⟩ σ ⟨by linarith [hσ.1], hσ.2⟩ h2
  -- it maps the open interval into itself
  have hint : ∀ σ ∈ Ioo (0 : ℝ) 1, ρ₀ σ ∈ Ioo (0 : ℝ) 1 := by
    intro σ hσ
    have hσI : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hσ
    have hm := hρ₀mem σ hσI
    refine ⟨lt_of_le_of_ne hm.1 fun h0 => ?_, lt_of_le_of_ne hm.2 fun h1 => ?_⟩
    · have e1 : α' 0 = α σ := by
        rw [h0]
        exact hρ₀ σ hσI
      have e2 : α' 0 = α 0 := (hend 0 ⟨le_rfl, hη.le⟩).1
      have e3 : σ = 0 := hinj hσI ⟨le_rfl, zero_le_one⟩ (e1.symm.trans e2)
      linarith [hσ.1]
    · have e1 : α' 1 = α σ := by
        rw [← h1]
        exact hρ₀ σ hσI
      have e2 : α' 1 = α 1 := by
        have h2 := (hend 0 ⟨le_rfl, hη.le⟩).2
        rwa [sub_zero] at h2
      have e3 : σ = 1 := hinj hσI ⟨zero_le_one, le_rfl⟩ (e1.symm.trans e2)
      linarith [hσ.2]
  -- it is continuous on the interval: `α'` is a closed map on the compact interval
  have hcont : ContinuousOn ρ₀ (Icc 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    have hK : IsCompact (α' '' (C ∩ Icc 0 1)) :=
      (isCompact_Icc.inter_left hC).image_of_continuousOn (hc'.mono inter_subset_right)
    obtain ⟨u, hu, hueq⟩ := (continuousOn_iff_isClosed.1 hc) _ hK.isClosed
    refine ⟨u, hu, ?_⟩
    rw [← hueq]
    ext σ
    constructor
    · rintro ⟨hσC, hσ⟩
      exact ⟨⟨ρ₀ σ, ⟨hσC, hρ₀mem σ hσ⟩, hρ₀ σ hσ⟩, hσ⟩
    · rintro ⟨⟨c, ⟨hcC, hcI⟩, hcσ⟩, hσ⟩
      refine ⟨?_, hσ⟩
      change ρ₀ σ ∈ C
      rw [huniq σ hσ c hcI hcσ]
      exact hcC
  -- it is smooth with nonvanishing derivative inside
  have hfac : ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ᶠ s in 𝓝 σ, α s = α' (ρ₀ s) := fun σ hσ => by
    filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with s hs
    exact (hρ₀ s (Ioo_subset_Icc_self hs)).symm
  have hsmρ : ∀ σ ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ ρ₀ σ := fun σ hσ =>
    contDiffAt_of_comp_eq (hsm' _ (hint σ hσ)) (himm' _ (hint σ hσ)) (hsm σ hσ)
      ((hcont σ (Ioo_subset_Icc_self hσ)).continuousAt (Icc_mem_nhds hσ.1 hσ.2)) (hfac σ hσ)
  have hderρ : ∀ σ ∈ Ioo (0 : ℝ) 1, deriv ρ₀ σ ≠ 0 := fun σ hσ =>
    deriv_ne_zero_of_eventually_comp_eq ((hsm' _ (hint σ hσ)).mdifferentiableAt (by simp))
      ((hsmρ σ hσ).differentiableAt (by simp)) (hfac σ hσ) (himm σ hσ)
  -- the change of parameter of the whole line
  set ρ : ℝ → ℝ := fun σ => if σ ≤ η / 2 ∨ 1 - η / 2 ≤ σ then σ else ρ₀ σ with hρdef
  have hρid : ∀ σ, σ ≤ η / 2 ∨ 1 - η / 2 ≤ σ → ρ σ = σ := fun σ h => by
    simp only [hρdef]
    rw [if_pos h]
  have hρeq : ∀ σ ∈ Icc (0 : ℝ) 1, ρ σ = ρ₀ σ := by
    intro σ hσ
    by_cases h : σ ≤ η / 2 ∨ 1 - η / 2 ≤ σ
    · rw [hρid σ h]
      rcases h with h | h
      · exact (hid0 σ ⟨hσ.1, by linarith⟩).symm
      · exact (hid1 σ ⟨by linarith, hσ.2⟩).symm
    · simp only [hρdef]
      rw [if_neg h]
  have hleft : ∀ σ, σ < η → ρ =ᶠ[𝓝 σ] id := by
    intro σ hσ
    filter_upwards [Iio_mem_nhds hσ] with s hs
    by_cases h : s ≤ η / 2 ∨ 1 - η / 2 ≤ s
    · exact hρid s h
    · push Not at h
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [hρeq s hsI]
      exact hid0 s ⟨hsI.1, (show s < η from hs).le⟩
  have hright : ∀ σ, 1 - η < σ → ρ =ᶠ[𝓝 σ] id := by
    intro σ hσ
    filter_upwards [Ioi_mem_nhds hσ] with s hs
    by_cases h : s ≤ η / 2 ∨ 1 - η / 2 ≤ s
    · exact hρid s h
    · push Not at h
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [hρeq s hsI]
      exact hid1 s ⟨(show 1 - η < s from hs).le, hsI.2⟩
  have hmid : ∀ σ, η / 2 < σ → σ < 1 - η / 2 → ρ =ᶠ[𝓝 σ] ρ₀ := by
    intro σ h1 h2
    filter_upwards [Ioo_mem_nhds h1 h2] with s hs
    simp only [hρdef]
    rw [if_neg]
    push Not
    exact ⟨hs.1, hs.2⟩
  have hρsm : ContDiff ℝ ∞ ρ := by
    refine contDiff_iff_contDiffAt.2 fun σ => ?_
    rcases lt_or_ge σ η with h | h
    · exact contDiffAt_id.congr_of_eventuallyEq (hleft σ h)
    · rcases lt_or_ge (1 - η) σ with h' | h'
      · exact contDiffAt_id.congr_of_eventuallyEq (hright σ h')
      · exact (hsmρ σ ⟨by linarith, by linarith⟩).congr_of_eventuallyEq
          (hmid σ (by linarith) (by linarith))
  have hρder : ∀ σ, deriv ρ σ ≠ 0 := by
    intro σ
    rcases lt_or_ge σ η with h | h
    · rw [(hleft σ h).deriv_eq]
      simp
    · rcases lt_or_ge (1 - η) σ with h' | h'
      · rw [(hright σ h').deriv_eq]
        simp
      · rw [(hmid σ (by linarith) (by linarith)).deriv_eq]
        exact hderρ σ ⟨by linarith, by linarith⟩
  have hρpos : ∀ σ, 0 < deriv ρ σ := by
    have hdc : Continuous (deriv ρ) := hρsm.continuous_deriv (by simp)
    have h0 : deriv ρ 0 = 1 := by
      rw [(hleft 0 hη).deriv_eq]
      simp
    intro σ
    by_contra hneg
    push Not at hneg
    obtain ⟨c, hc⟩ := intermediate_value_univ σ 0 hdc
      (show (0 : ℝ) ∈ Icc (deriv ρ σ) (deriv ρ 0) from ⟨hneg, by rw [h0]; exact zero_le_one⟩)
    exact hρder c hc
  refine ⟨ρ, hρsm, hρpos, hρid, fun σ hσ => ?_⟩
  rw [hρeq σ hσ]
  exact ⟨hρ₀mem σ hσ, hρ₀ σ hσ⟩

/-! ### The centre lines of two parametrisations -/

/-- Two decompositions of one set into finitely many pairwise disjoint connected closed pieces,
each indexed by a sum, such that every piece of the second kind of either decomposition meets a
piece of the second kind of the other one, are matched by bijections of the two kinds of
indices. -/
theorem exists_equiv_sum_of_iUnion_eq {X ι κ ι' κ' : Type*} [TopologicalSpace X] [Finite ι]
    [Finite κ] [Finite ι'] [Finite κ'] {P : ι ⊕ κ → Set X} {P' : ι' ⊕ κ' → Set X}
    (hP : ∀ x, IsConnected (P x)) (hPcl : ∀ x, IsClosed (P x)) (hPd : Pairwise (Disjoint on P))
    (hP' : ∀ x, IsConnected (P' x)) (hPcl' : ∀ x, IsClosed (P' x))
    (hPd' : Pairwise (Disjoint on P')) (h : ⋃ x, P x = ⋃ x, P' x)
    (hκ : ∀ j, ∃ j', (P (Sum.inr j) ∩ P' (Sum.inr j')).Nonempty)
    (hκ' : ∀ j', ∃ j, (P' (Sum.inr j') ∩ P (Sum.inr j)).Nonempty) :
    ∃ (σ : ι ≃ ι') (τ : κ ≃ κ'), (∀ i, P (Sum.inl i) = P' (Sum.inl (σ i))) ∧
      ∀ j, P (Sum.inr j) = P' (Sum.inr (τ j)) := by
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv hP hPcl hPd hP' hPcl' hPd' h
  have hr : ∀ j : κ, ∃ j' : κ', e (Sum.inr j) = Sum.inr j' := by
    intro j
    obtain ⟨j', x, hx, hx'⟩ := hκ j
    refine ⟨j', ?_⟩
    by_contra hne
    rw [he] at hx
    exact (hPd' hne).le_bot ⟨hx, hx'⟩
  have hr' : ∀ j' : κ', ∃ j : κ, e.symm (Sum.inr j') = Sum.inr j := by
    intro j'
    obtain ⟨j, x, hx', hx⟩ := hκ' j'
    refine ⟨j, ?_⟩
    by_contra hne
    have hx2 : x ∈ P (e.symm (Sum.inr j')) := by
      rw [he, e.apply_symm_apply]
      exact hx'
    exact (hPd hne).le_bot ⟨hx2, hx⟩
  have hl : ∀ i : ι, ∃ i' : ι', e (Sum.inl i) = Sum.inl i' := by
    intro i
    rcases hei : e (Sum.inl i) with i' | j'
    · exact ⟨i', rfl⟩
    · obtain ⟨j, hj⟩ := hr' j'
      rw [← hei, e.symm_apply_apply] at hj
      exact absurd hj (by simp)
  have hl' : ∀ i' : ι', ∃ i : ι, e.symm (Sum.inl i') = Sum.inl i := by
    intro i'
    rcases hei : e.symm (Sum.inl i') with i | j
    · exact ⟨i, rfl⟩
    · obtain ⟨j', hj'⟩ := hr j
      rw [← hei, e.apply_symm_apply] at hj'
      exact absurd hj' (by simp)
  choose fl hfl using hl
  choose gl hgl using hl'
  choose fr hfr using hr
  choose gr hgr using hr'
  refine ⟨⟨fl, gl, fun i => ?_, fun i' => ?_⟩, ⟨fr, gr, fun j => ?_, fun j' => ?_⟩,
    fun i => ?_, fun j => ?_⟩
  · have h1 := hgl (fl i)
    rw [← hfl, e.symm_apply_apply] at h1
    exact (Sum.inl_injective h1).symm
  · have h1 := hfl (gl i')
    rw [← hgl, e.apply_symm_apply] at h1
    exact (Sum.inl_injective h1).symm
  · have h1 := hgr (fr j)
    rw [← hfr, e.symm_apply_apply] at h1
    exact (Sum.inr_injective h1).symm
  · have h1 := hfr (gr j')
    rw [← hgr, e.apply_symm_apply] at h1
    exact (Sum.inr_injective h1).symm
  · have h1 := he (Sum.inl i)
    rwa [hfl] at h1
  · have h1 := he (Sum.inr j)
    rwa [hfr] at h1

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}

/-- The centre lines of a parametrised relative framed link: the closed centre lines of its
closed bands and the centre lines of its rectangles. -/
private def corePiece (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) : Fin n ⊕ Fin m → Set W :=
  Sum.elim (fun i => range fun θ : ℝ => b i (θ, 0)) fun j => (fun σ : ℝ => a j (σ, 0)) '' Icc 0 1

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The cores of a parametrised relative framed link are the union of its centre lines. -/
private theorem iUnion_corePiece (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) :
    ⋃ x, corePiece b a x = relCoreSet b a := by
  rw [iUnion_sum]
  ext x
  simp only [corePiece, Sum.elim_inl, Sum.elim_inr, mem_union, mem_iUnion, mem_range, mem_image,
    mem_Icc, relCoreSet, mem_ofPred_eq]
  constructor
  · rintro (⟨i, θ, rfl⟩ | ⟨j, σ, ⟨h0, h1⟩, rfl⟩)
    · exact Or.inl ⟨i, θ, rfl⟩
    · exact Or.inr ⟨j, σ, h0, h1, rfl⟩
  · rintro (⟨i, θ, rfl⟩ | ⟨j, σ, h0, h1, rfl⟩)
    · exact Or.inl ⟨i, θ, rfl⟩
    · exact Or.inr ⟨j, σ, ⟨h0, h1⟩, rfl⟩

/-- The centre lines of a parametrised relative framed link are connected. -/
private theorem isConnected_corePiece (h : IsRelLinkParam I N ξ b a) (x : Fin n ⊕ Fin m) :
    IsConnected (corePiece b a x) := by
  rcases x with i | j
  · exact isConnected_range ((h.1.1 i).continuous.comp (continuous_id.prodMk continuous_const))
  · exact (isConnected_Icc zero_le_one).image _ (h.continuousOn_arcCore j)

/-- The centre lines of a parametrised relative framed link are closed. -/
private theorem isClosed_corePiece (h : IsRelLinkParam I N ξ b a) (x : Fin n ⊕ Fin m) :
    IsClosed (corePiece b a x) := by
  rcases x with i | j
  · exact (Function.Periodic.compact_of_continuous (fun θ => h.1.2.1 i θ 0) one_ne_zero
      ((h.1.1 i).continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  · exact (isCompact_Icc.image_of_continuousOn (h.continuousOn_arcCore j)).isClosed

/-- The centre lines of a parametrised relative framed link are pairwise disjoint. -/
private theorem pairwise_disjoint_corePiece (h : IsRelLinkParam I N ξ b a) :
    Pairwise (Disjoint on corePiece b a) := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hba : ∀ i j, Disjoint (corePiece b a (Sum.inl i)) (corePiece b a (Sum.inr j)) := by
    intro i j
    rw [Set.disjoint_left]
    rintro x ⟨θ, rfl⟩ ⟨σ, hσ, hσx⟩
    exact h.2.2.2.2.2.1 i j θ 0 (by simp) (σ, 0) ⟨hσ, hz⟩ hσx.symm
  rintro (i | j) (i' | j') hne
  · rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨θ, rfl⟩ ⟨θ', hθ'⟩
    exact hne (congrArg Sum.inl (h.1.2.2.2.1 i' i θ' 0 θ 0 (by simp) (by simp) hθ').1.symm)
  · exact hba i j'
  · exact (hba i' j).symm
  · rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨σ, hσ, rfl⟩ ⟨σ', hσ', hσx⟩
    exact hne (congrArg Sum.inr
      (h.2.2.2.2.1 j' j (σ', 0) ⟨hσ', hz⟩ (σ, 0) ⟨hσ, hz⟩ hσx).1.symm)

/-- **The centre lines of two parametrisations with the same cores.**  Two parametrised relative
framed links with the same framed points and the same set of cores have the same closed centre
lines and the same centre lines of rectangles, up to bijections of the indices. -/
theorem _root_.Skein.IsRelLinkParam.exists_equiv_of_relCoreSet_eq (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a') (hcore : relCoreSet b a = relCoreSet b' a') :
    ∃ (σ : Fin n ≃ Fin n') (τ : Fin m ≃ Fin m'),
      (∀ i, (range fun θ : ℝ => b i (θ, 0)) = range fun θ : ℝ => b' (σ i) (θ, 0)) ∧
      ∀ j, (fun s : ℝ => a j (s, 0)) '' Icc 0 1 = (fun s : ℝ => a' (τ j) (s, 0)) '' Icc 0 1 := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- a centre line of a rectangle of one parametrisation and one of the other share the centre
  -- of a framed point
  have key : ∀ {n₁ m₁ n₂ m₂ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → W} {a₁ : Fin m₁ → ℝ × ℝ → W}
      {b₂ : Fin n₂ → ℝ × ℝ → W} {a₂ : Fin m₂ → ℝ × ℝ → W}, IsRelLinkParam I N ξ b₁ a₁ →
      IsRelLinkParam I N ξ b₂ a₂ → ∀ j₁ : Fin m₁, ∃ j₂ : Fin m₂,
        (corePiece b₁ a₁ (Sum.inr j₁) ∩ corePiece b₂ a₂ (Sum.inr j₂)).Nonempty := by
    intro n₁ m₁ n₂ m₂ b₁ a₁ b₂ a₂ h₁ h₂ j₁
    obtain ⟨i, i', hi⟩ := h₁.2.2.2.2.2.2.2.1 j₁
    have hi0 : a₁ j₁ (0, 0) = ξ i 0 := by
      have h1 := (hi 0 hz).1
      rwa [neg_zero] at h1
    obtain ⟨j₂, hj₂⟩ := h₂.2.2.2.2.2.2.2.2 i
    refine ⟨j₂, ξ i 0, ⟨0, left_mem_Icc.2 zero_le_one, hi0⟩, ?_⟩
    rcases hj₂ with hj₂ | hj₂
    · exact ⟨0, left_mem_Icc.2 zero_le_one, hj₂⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, hj₂⟩
  exact exists_equiv_sum_of_iUnion_eq (isConnected_corePiece h) (isClosed_corePiece h)
    (pairwise_disjoint_corePiece h) (isConnected_corePiece h') (isClosed_corePiece h')
    (pairwise_disjoint_corePiece h') (by rw [iUnion_corePiece, iUnion_corePiece, hcore])
    (key h h') (key h' h)

/-! ### The centre line of a rectangle -/

/-- The centre line of a rectangle of a parametrised relative framed link is immersed at the
parameters of the open interval `(0, 1)`. -/
theorem _root_.Skein.IsRelLinkParam.injective_mfderiv_arcCore (h : IsRelLinkParam I N ξ b a)
    (j : Fin m) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    Injective (mfderiv 𝓘(ℝ, ℝ) I (fun σ : ℝ => a j (σ, 0)) σ) := by
  have hnhds : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((σ, 0) : ℝ × ℝ) :=
    prod_mem_nhds (Icc_mem_nhds hσ.1 hσ.2) (Icc_mem_nhds (by norm_num) (by norm_num))
  have hmem : ((σ, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := mem_of_mem_nhds hnhds
  have hinj := h.2.2.2.1 j (σ, 0) hmem
  rw [mfderivWithin_of_mem_nhds hnhds] at hinj
  have had : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (a j) (σ, 0) :=
    ((h.2.2.1 j (σ, 0) hmem).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hd : HasFDerivAt (fun σ : ℝ => ((σ, 0) : ℝ × ℝ))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) σ :=
    (hasFDerivAt_id σ).prodMk (hasFDerivAt_const (0 : ℝ) σ)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (a j ∘ fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) σ =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (a j) (σ, 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) σ) :=
    mfderiv_comp σ had hd.differentiableAt.mdifferentiableAt
  intro x y hxy
  have hxy' : mfderiv 𝓘(ℝ, ℝ) I (a j ∘ fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) σ x =
      mfderiv 𝓘(ℝ, ℝ) I (a j ∘ fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) σ y := hxy
  rw [hcomp, mfderiv_eq_fderiv, hd.fderiv] at hxy'
  exact congrArg Prod.fst (hinj hxy')

end Skein.RelFibred
