/-
Polar coefficients and constants of the families of functions near one parameter.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.ConformalBlock.Propagation.Functions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.FamilyPolar

/-!
# Combinations of the corrected monomials

An expansion is its polar part plus an analytic rest, a bounded function has no polar part, and a
combination of the corrected monomials has its coefficients as polar part.  A family of functions
stays one when on each component a function of the parameter is added.

## Main results

* `LaurentSeries.IsExpansionAtZero.exists_eq_polar_add`: polar parts.
* `FarTopology.ConformalBlocks.PointedCurve.PolarSystem.coeff_combination`: combinations.
* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.add_componentwise`: constants.
-/

noncomputable section

open Set Filter Metric BordismB HahnSeries
open scoped Topology Manifold ContDiff

namespace LaurentSeries

/-- An expansion is the sum of its polar part and an analytic function. -/
theorem IsExpansionAtZero.exists_eq_polar_add {ψ : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : ψ.IsExpansionAtZero F) {N : ℕ} (hN : ∀ k < -(N : ℤ), ψ.coeff k = 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      F s = (∑ k : Fin N, ψ.coeff (-(k + 1 : ℤ)) * (s ^ (k.1 + 1))⁻¹) + A s := by
  set T : LaurentSeries ℂ :=
    ∑ k : Fin N, ψ.coeff (-(k + 1 : ℤ)) • single (-(k + 1 : ℤ)) (1 : ℂ) with hT
  have hTe : T.IsExpansionAtZero fun s =>
      ∑ k : Fin N, ψ.coeff (-(k + 1 : ℤ)) * (s ^ (k.1 + 1))⁻¹ :=
    isExpansionAtZero_sum_smul Finset.univ _ _ _ fun k _ =>
      (isExpansionAtZero_monomial _ 1).of_eventuallyEq (.of_forall fun s => by
        simp only [one_mul, zpow_neg]
        norm_cast)
  have hr : ∀ n < (0 : ℤ), (ψ + (-1 : ℂ) • T).coeff n = 0 := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -(j + 1 : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    rw [coeff_add, coeff_smul, hT, coeff_sum]
    by_cases hj : j < N
    · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => by
        rw [coeff_smul, coeff_single_of_ne fun he => hk (Fin.ext (by
          show (k : ℕ) = j
          omega)), smul_zero]) (by simp), coeff_smul, coeff_single_same]
      simp
    · rw [Finset.sum_eq_zero fun k _ => by
        rw [coeff_smul, coeff_single_of_ne (by have := k.2; omega), smul_zero],
        hN _ (by omega)]
      simp
  obtain ⟨A, hA, hF, -⟩ := (h.add_series (hTe.smul_series (-1))).exists_eq_zpow_mul hr
  refine ⟨A, hA, ?_⟩
  filter_upwards [hF] with s hs
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zpow_zero, one_mul] at hs
  linear_combination hs

/-- A function with a limit at zero has no polar part. -/
theorem IsExpansionAtZero.coeff_eq_zero_of_tendsto {d : LaurentSeries ℂ} {F : ℂ → ℂ} {L : ℂ}
    (h : d.IsExpansionAtZero F) (hF : Tendsto F (𝓝[≠] 0) (𝓝 L)) :
    ∀ n < 0, d.coeff n = 0 := by
  intro n hn
  rcases eq_or_ne d 0 with rfl | hd
  · rfl
  have ho := (tendsto_nhds_iff_meromorphicOrderAt_nonneg h.meromorphicAt).1 ⟨L, hF⟩
  rw [h.meromorphicOrderAt_eq hd] at ho
  exact coeff_eq_zero_of_lt_order (hn.trans_le (by exact_mod_cast ho))

end LaurentSeries

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : P → PointedCurve S m} {p₀ : P}

/-- **The polar part of a combination** of the corrected monomials. -/
theorem PolarSystem.coeff_combination [DecidableEq (PointIndex S m)] (T : PolarSystem c p₀) {p : P}
    (hp : p ∈ T.base) {A : Type*} [Fintype A] (ι : A → (PointIndex S m × ℕ) × Bool) (b : A → ℝ)
    {v : S.surface.carrier → ℂ} (hv : IsLocallyConstant v)
    {φ : PointIndex S m → LaurentSeries ℂ}
    (hφ : ∀ i, (φ i).IsExpansionAtZero fun s =>
      (∑ a, (b a : ℂ) * T.fn (ι a) p ((c p).coordInv i s)) + v ((c p).coordInv i s))
    (i : PointIndex S m) (k : ℕ) :
    (φ i).coeff (-(k + 1 : ℤ)) =
      ∑ a, if (ι a).1 = (i, k) then (b a : ℂ) * polarUnit (ι a).2 else 0 := by
  choose R hR hRe using fun a => T.expansion (ι a) i
  set κ : A → ℂ := fun a => if (ι a).1.1 = i then (b a : ℂ) * polarUnit (ι a).2 else 0
  set T₀ : LaurentSeries ℂ := ∑ a, κ a • single (-((ι a).1.2 + 1 : ℤ)) (1 : ℂ) with hT₀
  have hT : T₀.IsExpansionAtZero fun s => ∑ a, κ a * (s ^ ((ι a).1.2 + 1))⁻¹ :=
    LaurentSeries.isExpansionAtZero_sum_smul Finset.univ _ _ _ fun a _ =>
      (LaurentSeries.isExpansionAtZero_monomial _ 1).of_eventuallyEq (.of_forall fun s => by
        simp only [one_mul, zpow_neg]
        norm_cast)
  set G : ℂ → ℂ := fun s => (∑ a, (b a : ℂ) * R a (p, s)) + v ((c p).coordInv i s)
  have hG : ContinuousAt G 0 := by
    refine (tendsto_finsetSum _ fun a _ => continuousAt_const.mul
      (((hR a).continuousOn.continuousAt ((T.isOpen_base.prod isOpen_ball).mem_nhds
        ⟨hp, mem_ball_self T.radius_pos⟩)).comp (continuousAt_const.prodMk continuousAt_id))).add ?_
    exact hv.continuous.continuousAt.comp
      (((c p).insertion.coord i).continuousAt_symm
        ((T.coordInv_mem i p hp 0 (mem_ball_self T.radius_pos)).1))
  have hd : (φ i + (-1 : ℂ) • T₀).IsExpansionAtZero G := by
    refine ((hφ i).add_series (hT.smul_series (-1))).of_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds 0 T.radius_pos)] with s (hs0 : s ≠ 0) hs
    have hterm : ∀ a, (b a : ℂ) * T.fn (ι a) p ((c p).coordInv i s) =
        κ a * (s ^ ((ι a).1.2 + 1))⁻¹ + (b a : ℂ) * R a (p, s) := fun a => by
      obtain ⟨h1, h2⟩ := hRe a p hp s hs hs0
      simp only [κ]
      split_ifs with hi
      · rw [h1 hi]
        ring
      · rw [h2 hi, zero_mul, zero_add]
    simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib]
    ring
  have h0 := hd.coeff_eq_zero_of_tendsto (hG.tendsto.mono_left nhdsWithin_le_nhds)
    (-(k + 1 : ℤ)) (by omega)
  rw [coeff_add, coeff_smul, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h0
  rw [h0, hT₀, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_smul]
  by_cases hk : (ι a).1.2 = k
  · rw [hk, coeff_single_same, smul_eq_mul, mul_one]
    simp only [κ, Prod.ext_iff, hk, and_true]
  · rw [coeff_single_of_ne (by omega), smul_zero]
    exact (if_neg fun h => hk (congrArg Prod.snd h)).symm

/-- **Constants on the components** may be added to a family of functions. -/
theorem IsFunctionFamily.add_componentwise {U : Set P} {N : PointIndex S m → ℕ}
    {f : P → S.surface.carrier → ℂ} (hU : IsOpen U) (hf : IsFunctionFamily c U N f)
    {idx : S.surface.carrier → PointIndex S m} (hidx : IsLocallyConstant idx)
    {a : P → PointIndex S m → ℂ} (ha : ∀ i, ContDiffOn ℝ ∞ (fun p => a p i) U) {r : ℝ} (hr : 0 < r)
    (hdisc : ∀ i, ∀ p ∈ U, ∀ s ∈ ball (0 : ℂ) r, s ∈ ((c p).insertion.coord i).target)
    (hpt : ∀ p ∈ U, ∀ i, idx ((c p).point i) = idx ((c p₀).point i)) :
    IsFunctionFamily c U N fun p y => f p y + a p (idx y) := by
  refine ⟨?_, fun p hp y hy => ?_, fun i => ?_⟩
  · rintro ⟨p, y⟩ hq
    refine (hf.contMDiffOn _ hq).add (ContMDiffAt.contMDiffWithinAt ?_)
    have h : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : P × S.surface.carrier => a q.1 (idx y)) (p, y) :=
      (contMDiffAt_iff_contDiffAt.2 ((ha (idx y)).contDiffAt (hU.mem_nhds hq.1))).comp (p, y)
        contMDiffAt_fst
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((hidx.isOpen_fiber (idx y)).mem_nhds rfl)] with q hq
    show a q.1 (idx q.2) = _
    rw [show idx q.2 = idx y from hq]
  · refine (MDifferentiableAt.add (hf.isHolomorphicOn p hp y hy)
      (mdifferentiableAt_const (c := a p (idx y)))).congr_of_eventuallyEq ?_
    filter_upwards [(hidx.isOpen_fiber (idx y)).mem_nhds rfl] with y' hy'
    show f p y' + a p (idx y') = _
    rw [show idx y' = idx y from hy']
    rfl
  · obtain ⟨r₁, hr₁, H, hH, hHd, hfH⟩ := hf.expansion i
    set j := idx ((c p₀).point i)
    refine ⟨min r r₁, lt_min hr hr₁, fun q => H q + q.2 ^ N i * a q.1 j, ?_, fun p hp => ?_,
      fun p hp s hs hs0 => ?_⟩
    · exact (hH.mono (prod_mono Subset.rfl (ball_subset_ball (min_le_right _ _)))).add
        ((contDiffOn_snd.pow _).mul ((ha j).comp contDiffOn_fst fun q hq => hq.1))
    · exact ((hHd p hp).mono (ball_subset_ball (min_le_right _ _))).fun_add
        (DifferentiableOn.mul_const (differentiableOn_pow (N i)) (a p j))
    · have hsr : s ∈ ball (0 : ℂ) r := ball_subset_ball (min_le_left _ _) hs
      have hj : idx ((c p).coordInv i s) = j := by
        rw [show j = idx ((c p).point i) from (hpt p hp i).symm, ← coordInv_zero (c p) i]
        exact hidx.apply_eq_of_isPreconnected
          ((convex_ball (0 : ℂ) r).isPreconnected.image _
            (((c p).insertion.coord i).continuousOn_symm.mono fun u hu => hdisc i p hp u hu))
          (mem_image_of_mem _ hsr) (mem_image_of_mem _ (mem_ball_self hr))
      simp only [hj, hfH p hp s (ball_subset_ball (min_le_right _ _) hs) hs0]
      field_simp

end FarTopology.ConformalBlocks.PointedCurve

end
