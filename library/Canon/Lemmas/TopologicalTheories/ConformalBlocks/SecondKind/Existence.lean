/-
Normalised differentials of the second kind from the periods of the holomorphic forms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Potential

/-!
# Normalised differentials of the second kind

Two facts on the periods along `L` give these differentials: to every holomorphic `k` some
holomorphic `h` makes those of `h - k̄` vanish, which gives existence, and a holomorphic form
without periods on loops off a point is zero, which gives uniqueness.

## Main results

* `FarTopology.ConformalBlocks.exists_isNormalisedSecondKind_of_periods`: existence.
* `FarTopology.ConformalBlocks.IsNormalisedSecondKind.series_eq_and_eq`: the expansion is unique,
  and so is the form off its pole.
-/

open Set Filter StableMappingClass.Moduli LaurentSeries AlgebraicTopology
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2} [ChartedSpace ℂ S.carrier]
  [RiemannSurface S.carrier] {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
  {x : S.carrier} {ξ ξ' : OpenPartialHomeomorph S.carrier ℂ} {m : ℕ}
  {η η' : CovectorField S.carrier} {c c' : LaurentSeries ℂ}

/-- If every holomorphic `k` has an `h` for which `h - k̄` has no periods along `L`, then the
normalised differentials of the second kind exist. -/
theorem exists_isNormalisedSecondKind_of_periods (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hper : ∀ k ∈ RiemannSurface.holomorphicOneForms S.carrier,
      ∃ h ∈ RiemannSurface.holomorphicOneForms S.carrier,
        HasZeroPeriods S (covectorOfForm h - covectorOfConjForm fun e z => conj (k e z)) univ L)
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier) (hx : x ∈ ξ.source) (hξx : ξ x = 0)
    (m : ℕ) : ∃ η c, IsNormalisedSecondKind S L x ξ m η c := by
  obtain ⟨k, hk, -, hpot⟩ := exists_secondKind_potential hC hs hξ hx hξx m
  obtain ⟨h, hh, h0⟩ := hper k hk
  obtain ⟨η, c, f, hη, hpol, hf, hfη, hint⟩ := hpot h hh
  refine ⟨η, c, hη, fun a ha γ hγ hγx => ?_, hpol, f, hf, hfη⟩
  rw [hint γ hγ.1 hγ.2.1 hγx]
  exact h0 a ha γ hγ (subset_univ _)

omit [ChartedSpace ℂ S.carrier] [RiemannSurface S.carrier] in
/-- Coordinates equal near a point have equal differentials and inverses near it. -/
private theorem eventually_coefficient_eq (hx : x ∈ ξ.source) (hξx : ξ x = 0)
    (hx' : x ∈ ξ'.source) (heq : (ξ : S.carrier → ℂ) =ᶠ[𝓝 x] ξ') :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ξ.symm s ∈ (ξ.source ∩ ξ'.source) \ {x} ∧
      ξ' (ξ.symm s) = s ∧ ∀ v, coordinateDifferential ξ' (ξ.symm s) v =
        coordinateDifferential ξ (ξ.symm s) v := by
  have h0 : (0 : ℂ) ∈ ξ.target := hξx ▸ ξ.map_source hx
  have hx0 : ξ.symm 0 = x := by rw [← hξx, ξ.left_inv hx]
  have hc := ξ.continuousAt_symm h0
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ ξ.target ∧ ξ.symm s ∈ ξ'.source ∧
      (ξ : S.carrier → ℂ) =ᶠ[𝓝 (ξ.symm s)] ξ' := by
    refine Filter.Eventually.and (ξ.open_target.mem_nhds h0) (Filter.Eventually.and ?_ ?_)
    · exact hc.eventually (ξ'.open_source.mem_nhds (hx0.symm ▸ hx'))
    · exact hc.eventually (hx0.symm ▸ heq.eventuallyEq_nhds)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin]
    with s ⟨hst, hs', hev⟩ (hs0 : s ≠ 0)
  refine ⟨⟨⟨ξ.map_target hst, hs'⟩, fun h => hs0 ?_⟩, ?_, fun v => ?_⟩
  · rw [← ξ.right_inv hst]; exact (congrArg ξ h).trans hξx
  · rw [← hev.eq_of_nhds, ξ.right_inv hst]
  · unfold coordinateDifferential
    rw [hev.mfderiv_eq]

/-- Two forms with one pole, of one polar part and without periods along `L`, have expansions and
forms which agree, for coordinates equal near the point. -/
theorem IsNormalisedSecondKind.series_eq_and_eq (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hzero : ∀ θ ∈ holomorphicForms S.carrier, HasZeroPeriods S θ {x}ᶜ L → θ = 0)
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier) (hx : x ∈ ξ.source) (hξx : ξ x = 0)
    (hx' : x ∈ ξ'.source) (heq : (ξ : S.carrier → ℂ) =ᶠ[𝓝 x] ξ')
    (h : IsNormalisedSecondKind S L x ξ m η c) (h' : IsNormalisedSecondKind S L x ξ' m η' c') :
    c = c' ∧ ∀ y ≠ x, η y = η' y := by
  classical
  obtain ⟨hol, hper, hpol, f, hf, hfη⟩ := h
  obtain ⟨hol', hper', hpol', f', hf', hfη'⟩ := h'
  -- the difference
  set D : CovectorField S.carrier := η + (-1 : ℂ) • η'
  have hD : IsHolomorphicFormOn D {x}ᶜ := hol.add (hol'.const_smul (-1))
  have hdiff : ((c - c') : LaurentSeries ℂ).IsExpansionAtZero fun s => f s - f' s := by
    filter_upwards [hf, hf'] with s hs hs'
    simpa [sub_mul] using hs.sub hs'
  obtain ⟨A, hA, hAF, -⟩ := hdiff.exists_eq_zpow_mul (N := 0)
    fun n hn => by rw [HahnSeries.coeff_sub, hpol n hn, hpol' n hn, sub_self]
  have hcoeff := eventually_coefficient_eq hx hξx hx' heq
  have hnear : ∀ᶠ y in 𝓝[≠] x, y ∈ ξ.source ∧
      ∀ v, D y v = A (ξ y) * coordinateDifferential ξ y v := by
    have ht : Tendsto ξ (𝓝[≠] x) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hξx ▸ (ξ.continuousAt hx).tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (ξ.open_source.mem_nhds hx), self_mem_nhdsWithin]
        with y hy (hyx : y ≠ x) e
      exact hyx (ξ.injOn hy hx (e.trans hξx.symm))
    filter_upwards [nhdsWithin_le_nhds (ξ.open_source.mem_nhds hx), self_mem_nhdsWithin,
      ht.eventually (hcoeff.and hAF)] with y hy (hyx : y ≠ x) ⟨⟨hys, hval, hd⟩, hFA⟩
    rw [ξ.left_inv hy] at hys hval hd
    refine ⟨hy, fun v => ?_⟩
    show η y v + (-1 : ℂ) * η' y v = _
    rw [hfη y ⟨hy, hyx⟩ v, hfη' y ⟨hys.1.2, hyx⟩ v, hval, hd v]
    simp only [zpow_zero, one_mul] at hFA
    rw [← hFA]
    ring
  set w : CovectorField S.carrier := Function.update D x (A 0 • coordinateDifferential ξ x)
  have hne : ∀ y ≠ x, w y = D y := fun y hy => Function.update_of_ne hy _ _
  have hw : w ∈ holomorphicForms S.carrier := by
    intro e he
    obtain ⟨g, hg, hgD⟩ := hD e he
    rw [inter_univ]
    refine ⟨fun u => if e.symm u = x then A 0 * deriv (e.symm ≫ₕ ξ) u else g u, ?_,
      fun y hy v => ?_⟩
    · rintro u ⟨y, hy, rfl⟩
      by_cases hyx : y = x
      · subst hyx
        have hu : e y ∈ (e.symm ≫ₕ ξ).source :=
          ⟨e.map_source hy, by simpa [e.left_inv hy] using hx⟩
        have hd := differentiableOn_maximalAtlas_change he hξ
        have hA' : DifferentiableAt ℂ A ((e.symm ≫ₕ ξ) (e y)) := by
          rw [show (e.symm ≫ₕ ξ) (e y) = ξ y by simp [e.left_inv hy], hξx]
          exact hA.differentiableAt
        refine (((hA'.comp (e y) (hd.differentiableAt
          ((e.symm ≫ₕ ξ).open_source.mem_nhds hu))).mul
          ((hd.deriv (e.symm ≫ₕ ξ).open_source).differentiableAt
            ((e.symm ≫ₕ ξ).open_source.mem_nhds hu))).congr_of_eventuallyEq ?_
          ).differentiableWithinAt
        have ht := (e.continuousAt_symm (e.map_source hy)).tendsto
        rw [e.left_inv hy] at ht
        filter_upwards [(e.symm ≫ₕ ξ).open_source.mem_nhds hu,
          ht.eventually (eventually_nhdsWithin_iff.1 hnear)] with s hs hs'
        simp only [Pi.mul_apply, Function.comp_apply]
        by_cases h0 : e.symm s = y
        · rw [if_pos h0, show (e.symm ≫ₕ ξ) s = ξ (e.symm s) from rfl, h0, hξx]
        · obtain ⟨hsξ, hv⟩ := hs' h0
          have hse : e.symm s ∈ e.source := e.map_target hs.1
          rw [if_neg h0]
          refine hC.eq_of_mul_eq he hse fun v => ?_
          have h1 := (hgD _ ⟨hse, h0⟩ v).symm.trans (hv v)
          rw [coordinateDifferential_change hC he hξ hse hsξ,
            e.right_inv (show s ∈ e.target from hs.1), ← mul_assoc] at h1
          exact h1
      · have hu : e y ∈ e '' (e.source ∩ {x}ᶜ) := mem_image_of_mem _ ⟨hy, hyx⟩
        have hopen := (e.isOpen_image_of_subset_source
          (e.open_source.inter isOpen_compl_singleton) inter_subset_left).mem_nhds hu
        refine ((hg.differentiableAt hopen).congr_of_eventuallyEq ?_).differentiableWithinAt
        filter_upwards [hopen] with s hs
        obtain ⟨y', ⟨hy', hy'x⟩, rfl⟩ := hs
        exact if_neg (by rw [e.left_inv hy']; exact hy'x)
    · simp only [e.left_inv hy]
      by_cases hyx : y = x
      · subst hyx
        rw [if_pos rfl, show w y = A 0 • coordinateDifferential ξ y from Function.update_self ..]
        show A 0 * coordinateDifferential ξ y v = _
        rw [coordinateDifferential_change hC he hξ hy hx, mul_assoc]
      · rw [if_neg hyx, hne y hyx]
        exact hgD y ⟨hy, hyx⟩ v
  have hw0 : w = 0 := hzero w hw fun a ha γ hγ hγx => by
    have hcη := hol.continuous_velocity hC hs isOpen_compl_singleton hγ.1 hγx
    have hcη' := (hol'.const_smul (-1)).continuous_velocity hC hs isOpen_compl_singleton hγ.1 hγx
    have h1 : pathIntegral ((-1 : ℂ) • η') γ = 0 :=
      (intervalIntegral.integral_const_mul (-1 : ℂ) _).trans
        ((congrArg ((-1 : ℂ) * ·) (hper' a ha γ hγ hγx)).trans (mul_zero _))
    have h2 : pathIntegral w γ = pathIntegral D γ := intervalIntegral.integral_congr fun t _ => by
      rw [hne _ (hγx (mem_range_self t))]
    rw [h2, pathIntegral_add hcη hcη', hper a ha γ hγ hγx, h1, add_zero]
  have hD0 : ∀ y ≠ x, ∀ v, η y v = η' y v := fun y hy v => by
    have h1 : w y v = η y v + (-1 : ℂ) * η' y v := by rw [hne y hy]; rfl
    rw [hw0] at h1
    change (0 : ℂ) = _ at h1
    linear_combination -h1
  refine ⟨hf.eq_series (hf'.of_eventuallyEq ?_), fun y hy => ContinuousLinearMap.ext (hD0 y hy)⟩
  filter_upwards [hcoeff, eventually_nhdsWithin_of_eventually_nhds
    (ξ.open_target.mem_nhds (hξx ▸ ξ.map_source hx))] with s ⟨hys, hval, hd⟩ hst
  refine hC.eq_of_mul_eq hξ hys.1.1 fun v => ?_
  have h1 := hfη' _ ⟨hys.1.2, hys.2⟩ v
  rw [← hD0 _ hys.2 v, hfη _ ⟨hys.1.1, hys.2⟩ v, hval, hd v, ξ.right_inv hst] at h1
  exact h1.symm

/-- A series of the projective connection is determined by the coordinate near the point. -/
theorem IsProjectiveConnectionSeries.eq_of_eventuallyEq (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hzero : ∀ θ ∈ holomorphicForms S.carrier, HasZeroPeriods S θ {x}ᶜ L → θ = 0)
    {s s' : LaurentSeries ℂ} (heq : (ξ : S.carrier → ℂ) =ᶠ[𝓝 x] ξ')
    (h : IsProjectiveConnectionSeries S L x ξ s) (h' : IsProjectiveConnectionSeries S L x ξ' s') :
    s = s' := by
  obtain ⟨⟨hξ, hx, hξx⟩, η, c, hc, hneg, hs₁⟩ := h
  obtain ⟨⟨-, hx', -⟩, η', c', hc', hneg', hs₂⟩ := h'
  have e : ∀ m, c m = c' m := fun m =>
    ((hc m).series_eq_and_eq hC hs hzero hξ hx hξx hx' heq (hc' m)).1
  refine HahnSeries.ext (funext fun n => ?_)
  rcases lt_or_ge n 0 with hn | hn
  · rw [hneg n hn, hneg' n hn]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp only [hs₁ k, hs₂ k, e]

/-- If every holomorphic `k` has an `h` for which `h - k̄` has no periods along `L`, then every
coordinate has a series of the projective connection. -/
theorem exists_isProjectiveConnectionSeries_of_periods (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hper : ∀ k ∈ RiemannSurface.holomorphicOneForms S.carrier,
      ∃ h ∈ RiemannSurface.holomorphicOneForms S.carrier,
        HasZeroPeriods S (covectorOfForm h - covectorOfConjForm fun e z => conj (k e z)) univ L)
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier) (hx : x ∈ ξ.source) (hξx : ξ x = 0) :
    ∃ s, IsProjectiveConnectionSeries S L x ξ s := by
  choose η c hc using exists_isNormalisedSecondKind_of_periods hC hs hper hξ hx hξx
  let g : ℤ → ℂ := fun n => if 0 ≤ n then
    6 * ∑ m ∈ Finset.range (n.toNat + 1), (m + 1 : ℂ) * (c m).coeff (n - m) else 0
  have hg : BddBelow (Function.support g) :=
    ⟨0, fun n hn => le_of_not_gt fun hlt => hn (if_neg (not_le.2 hlt))⟩
  have hval : ∀ n, (HahnSeries.ofSuppBddBelow g hg : LaurentSeries ℂ).coeff n = g n := fun _ => rfl
  refine ⟨HahnSeries.ofSuppBddBelow g hg, ⟨hξ, hx, hξx⟩, η, c, hc, fun k hk => ?_, fun k => ?_⟩
  · rw [hval]
    exact if_neg (not_le.2 hk)
  · simp only [hval, g, Int.natCast_nonneg, if_true, Int.toNat_natCast]

end FarTopology.ConformalBlocks

end
