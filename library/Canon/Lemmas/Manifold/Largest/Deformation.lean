/-
Smooth families of functions near Lipschitz ones.
-/
import Canon.Lemmas.Manifold.ArgmaxDiffeomorph
import Canon.Lemmas.Manifold.Largest.Smooth
import Canon.Lemmas.Manifold.Largest.Smoothing

/-!
# Smoothing of deformations

A family of functions which is Lipschitz with independent largest functions is joined to smooth
families by deformations, and the smooth families joined to each other by deformations, also through
families which are not smooth, have the same strata of largest functions up to a diffeomorphism.

## Main definitions

* `Manifold.IsSmoothable`: families that can be smoothed inside an open set.
* `Manifold.HaveSameLargest`: families with the same strata up to a diffeomorphism.

## Main results

* `Manifold.eventually_isIndependentAt`: small changes that keep growth keep the largest functions
  independent.
* `Manifold.IsSmoothable.exists_isDeformation`: smoothing.
* `Manifold.haveSameLargest_of_eqvGen`: smooth families joined by deformations.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {N : ℕ} {F F' : M → Fin N → ℝ} {G G' : ℕ → M → Fin N → ℝ}

/-- Small changes that keep growth keep the largest functions independent. -/
theorem eventually_isIndependentAt {K : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M)
    (hF : ∀ x ∈ K, IsLipschitzAt I F x ∧ IsLipschitzAt I F' x)
    (hL : ∀ n, ∀ x ∈ K, IsLipschitzAt I (G n) x ∧ IsLipschitzAt I (G' n) x)
    (hG : ∀ x ∈ K, Tendsto (fun p : ℕ × M => G p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (F x)))
    (hG' : ∀ x ∈ K, Tendsto (fun p : ℕ × M => G' p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (F' x)))
    (hgrow : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (c : Fin N → ℝ) (u : E) (κ κ' : ℝ), κ' < κ →
      HasRateAt I (fun _ y => ∑ i, c i * ((1 - s) • F + s • F') y i) x u κ →
      HasRateAt I (fun n y => ∑ i, c i * ((1 - s) • G n + s • G' n) y i) x u κ')
    (hind : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, IsIndependentAt I ((1 - s) • F + s • F') x) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1,
      IsIndependentAt I ((1 - s) • G n + s • G' n) x := by
  let S : Set (Fin N → ℝ) := Metric.sphere 0 1 ∩ {c | ∑ i, c i = 0}
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have key : ∀ p ∈ K ×ˢ Icc (0 : ℝ) 1 ×ˢ S, ∀ᶠ q : ℕ × M × ℝ × (Fin N → ℝ) in atTop ×ˢ 𝓝 p,
      q.2.1 ∈ K → (∀ i, q.2.2.2 i ≠ 0 → ∀ j, ((1 - q.2.2.1) • G q.1 + q.2.2.1 • G' q.1) q.2.1 j ≤
        ((1 - q.2.2.1) • G q.1 + q.2.2.1 • G' q.1) q.2.1 i) →
      ∃ u, GrowsAt I (fun y => ∑ i, q.2.2.2 i *
        ((1 - q.2.2.1) • G q.1 + q.2.2.1 • G' q.1) y i) q.2.1 u := by
    rintro ⟨x, s, c⟩ ⟨hx, hs, hc, hc0⟩
    simp only at hx hs
    by_cases hm : ∀ i, c i ≠ 0 → ∀ j, ((1 - s) • F + s • F') x j ≤ ((1 - s) • F + s • F') x i
    · obtain ⟨u, hu⟩ := hind x hx s hs c (fun h => by simp [h] at hc) hc0 hm
      obtain ⟨κ, hκ, hu⟩ := growsAt_iff_exists_hasRateAt.1 hu
      have hu' := hgrow x hx s hs c u κ (κ / 2) (half_lt_self hκ) hu
      have hbound (i : Fin N) : ∃ B, ∀ᶠ q : ℕ × E × ℝ in
          atTop ×ˢ 𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0,
          |G q.1 ((extChartAt I x).symm (q.2.1 + q.2.2 • u)) i -
            G q.1 ((extChartAt I x).symm q.2.1) i| ≤ B * q.2.2 ∧
          |G' q.1 ((extChartAt I x).symm (q.2.1 + q.2.2 • u)) i -
            G' q.1 ((extChartAt I x).symm q.2.1) i| ≤ B * q.2.2 := by
        have h1 (s) (hs : s ∈ Icc (0 : ℝ) 1) (a : ℝ) : ∃ κ, HasRateAt I (fun n y =>
            a * ((1 - s) • G n + s • G' n) y i) x u κ := by
          obtain ⟨κ, h⟩ := ((hF x hx).1.sum_mul (hF x hx).2 s (Pi.single i a)).exists_hasRateAt u
          exact ⟨κ - 1, by
            simpa [Pi.single_apply] using hgrow x hx s hs _ u κ (κ - 1) (by linarith) h⟩
        obtain ⟨κ₁, h₁⟩ := h1 0 ⟨le_rfl, zero_le_one⟩ 1
        obtain ⟨κ₂, h₂⟩ := h1 0 ⟨le_rfl, zero_le_one⟩ (-1)
        obtain ⟨κ₃, h₃⟩ := h1 1 ⟨zero_le_one, le_rfl⟩ 1
        obtain ⟨κ₄, h₄⟩ := h1 1 ⟨zero_le_one, le_rfl⟩ (-1)
        refine ⟨|κ₁| + |κ₂| + |κ₃| + |κ₄|, ?_⟩
        have h0 := And.intro (abs_nonneg κ₁) (abs_nonneg κ₂)
        have h0' := And.intro (abs_nonneg κ₃) (abs_nonneg κ₄)
        filter_upwards [h₁.mono (κ' := -(|κ₁| + |κ₂| + |κ₃| + |κ₄|)) (by linarith [neg_abs_le κ₁]),
          h₂.mono (κ' := -(|κ₁| + |κ₂| + |κ₃| + |κ₄|)) (by linarith [neg_abs_le κ₂]),
          h₃.mono (κ' := -(|κ₁| + |κ₂| + |κ₃| + |κ₄|)) (by linarith [neg_abs_le κ₃]),
          h₄.mono (κ' := -(|κ₁| + |κ₂| + |κ₃| + |κ₄|)) (by linarith [neg_abs_le κ₄])]
          with q h₁ h₂ h₃ h₄
        simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add, one_mul, neg_mul]
          at h₁ h₂ h₃ h₄
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      choose B hB using hbound
      have hsmall : ∀ᶠ r : ℝ × (Fin N → ℝ) in 𝓝 (s, c), ∑ i, (|r.2 i * (1 - r.1) - c i * (1 - s)| +
          |r.2 i * r.1 - c i * s|) * B i < κ / 4 := by
        have : Continuous fun r : ℝ × (Fin N → ℝ) => ∑ i, (|r.2 i * (1 - r.1) - c i * (1 - s)| +
          |r.2 i * r.1 - c i * s|) * B i := by fun_prop
        exact this.tendsto _ |>.eventually_lt_const (by simp; positivity)
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hu'.and (eventually_all.2 hB))
      obtain ⟨pc, hpc, pd, hpd, hcd⟩ := eventually_prod_iff.1 hpb
      have hex : ContinuousAt (extChartAt I x) x := continuousAt_extChartAt x
      have hx' := (hex.eventually (eventually_eventually_nhds.2 hpc)).and
        (extChartAt_source_mem_nhds (I := I) x)
      have hall := hpa.prod_mk (hx'.prod_mk hsmall)
      rw [← nhds_prod_eq] at hall
      filter_upwards [hall] with q ⟨hq, ⟨hqx, hqs⟩, hqc⟩ hqK hqm
      refine exists_growsAt (hKI hqK) hqs ((hL q.1 _ hqK).1.sum_mul (hL q.1 _ hqK).2 _ _)
        (u := u) (κ := κ / 4) (by positivity) ?_
      filter_upwards [hqx.prod_mk hpd, tendsto_snd.eventually self_mem_nhdsWithin] with
        p hp (h0 : 0 < p.2)
      obtain ⟨hp1, hp2⟩ := hab hq (hcd hp.1 hp.2)
      let y₁ := (extChartAt I x).symm (p.1 + p.2 • u)
      let y₀ := (extChartAt I x).symm p.1
      have hterm : -∑ i, (|q.2.2.2 i * (1 - q.2.2.1) - c i * (1 - s)| +
          |q.2.2.2 i * q.2.2.1 - c i * s|) * B i * p.2 ≤
          ∑ i, ((q.2.2.2 i * (1 - q.2.2.1) - c i * (1 - s)) * (G q.1 y₁ i - G q.1 y₀ i) +
            (q.2.2.2 i * q.2.2.1 - c i * s) * (G' q.1 y₁ i - G' q.1 y₀ i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hp2 i).1
          (abs_nonneg (q.2.2.2 i * (1 - q.2.2.1) - c i * (1 - s)))
        have h2 := mul_le_mul_of_nonneg_left (hp2 i).2
          (abs_nonneg (q.2.2.2 i * q.2.2.1 - c i * s))
        rw [← abs_mul] at h1 h2
        linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
      have hc' := mul_lt_mul_of_pos_right hqc h0
      rw [Finset.sum_mul] at hc'
      have heq : ∑ i, q.2.2.2 i * ((1 - q.2.2.1) • G q.1 + q.2.2.1 • G' q.1) y₁ i -
          ∑ i, q.2.2.2 i * ((1 - q.2.2.1) • G q.1 + q.2.2.1 • G' q.1) y₀ i =
          ∑ i, c i * ((1 - s) • G q.1 + s • G' q.1) y₁ i -
            ∑ i, c i * ((1 - s) • G q.1 + s • G' q.1) y₀ i +
          ∑ i, ((q.2.2.2 i * (1 - q.2.2.1) - c i * (1 - s)) * (G q.1 y₁ i - G q.1 y₀ i) +
            (q.2.2.2 i * q.2.2.1 - c i * s) * (G' q.1 y₁ i - G' q.1 y₀ i)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      exact (by linarith : κ / 4 * p.2 ≤ _).trans heq.ge
    · push Not at hm
      obtain ⟨i, hi, j, hj⟩ := hm
      have hlim : Tendsto (fun q : ℕ × M × ℝ × (Fin N → ℝ) =>
          ((1 - q.2.2.1) • G q.1 + q.2.2.1 • G' q.1) q.2.1) (atTop ×ˢ 𝓝 (x, s, c))
          (𝓝 (((1 - s) • F + s • F') x)) := by
        have h1 : Tendsto (fun q : ℕ × M × ℝ × (Fin N → ℝ) => (q.1, q.2.1)) (atTop ×ˢ 𝓝 (x, s, c))
            (atTop ×ˢ 𝓝 x) :=
          tendsto_fst.prodMk ((continuous_fst.tendsto (x, s, c)).comp tendsto_snd)
        have h2 : Tendsto (fun q : ℕ × M × ℝ × (Fin N → ℝ) => q.2.2.1) (atTop ×ˢ 𝓝 (x, s, c))
            (𝓝 s) := ((continuous_fst.comp continuous_snd).tendsto (x, s, c)).comp tendsto_snd
        exact ((tendsto_const_nhds.sub h2).smul ((hG x hx).comp h1)).add
          (h2.smul ((hG' x hx).comp h1))
      have hlimi := (tendsto_pi_nhds.1 hlim i)
      have hlimj := (tendsto_pi_nhds.1 hlim j)
      have hci : Tendsto (fun q : ℕ × M × ℝ × (Fin N → ℝ) => q.2.2.2 i) (atTop ×ˢ 𝓝 (x, s, c))
          (𝓝 (c i)) := by
        have : Continuous fun q : M × ℝ × (Fin N → ℝ) => q.2.2 i := by fun_prop
        exact (this.tendsto (x, s, c)).comp tendsto_snd
      filter_upwards [hlimi.eventually_lt hlimj hj, hci.eventually_ne hi] with q h1 h2 _ h3
      exact absurd (h3 i h2 j) (not_le.2 h1)
  have := (hK.prod (isCompact_Icc.prod hS)).mem_prod_nhdsSet_of_forall key
  filter_upwards [Eventually.curry this] with n hn x hx s hs c hc hc0 hm
  have hc1 : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨u, hu⟩ := hn.self_of_nhdsSet (x, s, ‖c‖⁻¹ • c) ⟨hx, hs, by
      simp [norm_smul, hc1.ne'], by simp [← Finset.mul_sum, hc0]⟩ hx fun i hi =>
    hm i fun h => hi (by simp [h])
  refine ⟨u, ?_⟩
  convert hu.const_mul hc1 using 2 with y
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← mul_assoc, hc1.ne']

variable (I) in
/-- A continuous family of functions which can be smoothed inside the open set `U`: it is smooth
outside a compact set in `U`, and at the points of `U` it is Lipschitz with independent largest
functions. -/
structure IsSmoothable (U : Set M) (F : M → Fin N → ℝ) : Prop where
  continuous : Continuous F
  contMDiffAt : ∃ K ⊆ U, IsCompact K ∧ ∀ x ∉ K, ContMDiffAt I 𝓘(ℝ, Fin N → ℝ) ∞ F x
  isLipschitzAt : ∀ x ∈ U, IsLipschitzAt I F x
  isIndependentAt : ∀ x ∈ U, IsIndependentAt I F x

/-- **Smoothing of finitely many families**, which keeps deformations between them. -/
theorem exists_smooth_isDeformation [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    {U : Set M} (hU : IsOpen U) (hUI : U ⊆ I.interior M) {J : Type*} [Finite J]
    {F : J → M → Fin N → ℝ} (hF : ∀ j, IsSmoothable I U (F j)) :
    ∃ G : J → M → Fin N → ℝ, (∀ j, ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ (G j)) ∧
      (∀ j, IsDeformation I U (F j) (G j)) ∧
      ∀ j k, IsDeformation I U (F j) (F k) → IsDeformation I U (G j) (G k) := by
  have := Fintype.ofFinite J
  choose K₀ hK₀U hK₀ hsm using fun j => (hF j).contMDiffAt
  let F' : M → J → Fin N → ℝ := fun x j => F j x
  obtain ⟨G, hG, ⟨K, hKU, hK, hGK⟩, hGt, hGr⟩ := exists_smoothing (F := F')
    (isCompact_iUnion hK₀) hU (iUnion_subset hK₀U) hUI (continuous_pi fun j => (hF j).continuous)
    fun x hx => contMDiffAt_pi_space.2 fun j => hsm j x fun h => hx (mem_iUnion.2 ⟨j, h⟩)
  have hL (x) (hx : x ∈ U) : IsLipschitzAt I F' x := by
    choose C t ht hC using fun j => (hF j).isLipschitzAt x hx
    refine ⟨Finset.univ.sup C, ⋂ j, t j, iInter_mem.2 ht, fun y hy z hz => ?_⟩
    refine edist_pi_le_iff.2 fun j => (hC j (mem_iInter.1 hy j) (mem_iInter.1 hz j)).trans ?_
    gcongr
    exact Finset.le_sup (Finset.mem_univ j)
  have hGj (j n) : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ fun x => G n x j := contMDiff_pi_space.1 (hG n) j
  have hGL (j n) (x) (hx : x ∈ U) : IsLipschitzAt I (fun x => G n x j) x :=
    ((hGj j n x).of_le (by simp)).isLipschitzAt (hUI hx)
  have hGt' (j x) : Tendsto (fun p : ℕ × M => G p.1 p.2 j) (atTop ×ˢ 𝓝 x) (𝓝 (F j x)) :=
    tendsto_pi_nhds.1 (hGt x) j
  -- the functions between `F j` and `F k`
  let P (j : J) : (J → Fin N → ℝ) →L[ℝ] Fin N → ℝ := ContinuousLinearMap.proj j
  let L (j k : J) (s : ℝ) (c : Fin N → ℝ) : (J → Fin N → ℝ) →L[ℝ] ℝ := ∑ i, c i •
    (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ).comp ((1 - s) • P j + s • P k)
  have hLa (j k s c) (v : J → Fin N → ℝ) :
      L j k s c v = ∑ i, c i * ((1 - s) • v j + s • v k) i := by
    simp [L, P, mul_add]
  have h1 (j) : ∀ᶠ n in atTop, IsDeformation I U (F j) fun x => G n x j := by
    have hself (s : ℝ) : (1 - s) • F j + s • F j = F j := by rw [← add_smul]; simp
    filter_upwards [eventually_isIndependentAt (F := F j) (F' := F j) (G := fun _ => F j)
      (G' := fun n x => G n x j) hK (hKU.trans hUI)
      (fun x hx => ⟨(hF j).isLipschitzAt x (hKU hx), (hF j).isLipschitzAt x (hKU hx)⟩)
      (fun n x hx => ⟨(hF j).isLipschitzAt x (hKU hx), hGL j n x (hKU hx)⟩)
      (fun x _ => (hF j).continuous.continuousAt.tendsto.comp tendsto_snd) (fun x _ => hGt' j x)
      (fun x hx s hs c u κ κ' hκ h => by
        rw [hself] at h
        have h' := hGr x (hUI (hKU hx)) (hL x (hKU hx)) (L j j 0 c) u κ κ' hκ (by
          simpa only [Function.comp_def, hLa, sub_zero, one_smul, zero_smul, add_zero] using h)
        filter_upwards [h.mono hκ.le, h'] with q h1 h2
        simp only [Function.comp_apply, hLa, sub_zero, one_smul, zero_smul, add_zero] at h2
        have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs.2))
          (mul_le_mul_of_nonneg_left h2 hs.1)
        refine (by ring : κ' * q.2.2 = (1 - s) * (κ' * q.2.2) + s * (κ' * q.2.2)).le.trans
          (h3.trans_eq ?_)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          mul_left_comm (c _), ← Finset.mul_sum]
        ring)
      (fun x hx s _ => by rw [hself]; exact (hF j).isIndependentAt x (hKU hx))] with n hn
    exact ⟨K, hKU, hK, fun x hx => congrFun (hGK n x hx) j, fun x hx =>
      ⟨(hF j).isLipschitzAt x (hKU hx), hGL j n x (hKU hx), hn x hx⟩⟩
  have h2 (j k) : ∀ᶠ n in atTop, IsDeformation I U (F j) (F k) →
      IsDeformation I U (fun x => G n x j) fun x => G n x k := by
    by_cases h : IsDeformation I U (F j) (F k)
    swap
    · exact Eventually.of_forall fun n hn => absurd hn h
    obtain ⟨K₁, hK₁U, hK₁, hjk, hind⟩ := h
    have hKU' := union_subset hKU hK₁U
    filter_upwards [eventually_isIndependentAt (F := F j) (F' := F k) (G := fun n x => G n x j)
      (G' := fun n x => G n x k) (hK.union hK₁) (hKU'.trans hUI)
      (fun x hx => ⟨(hF j).isLipschitzAt x (hKU' hx), (hF k).isLipschitzAt x (hKU' hx)⟩)
      (fun n x hx => ⟨hGL j n x (hKU' hx), hGL k n x (hKU' hx)⟩)
      (fun x _ => hGt' j x) (fun x _ => hGt' k x)
      (fun x hx s _ c u κ κ' hκ h => by
        have := hGr x (hUI (hKU' hx)) (hL x (hKU' hx)) (L j k s c) u κ κ' hκ (by
          simpa only [Function.comp_def, hLa, Pi.add_apply, Pi.smul_apply] using h)
        simpa only [Function.comp_def, hLa, Pi.add_apply, Pi.smul_apply] using this)
      (fun x hx s hs => by
        by_cases hx1 : x ∈ K₁
        · exact (hind x hx1).2.2 s hs
        · refine ((hF j).isIndependentAt x (hKU' hx)).congr ?_
          filter_upwards [hK₁.isClosed.isOpen_compl.mem_nhds hx1] with y hy
          simp only [Pi.add_apply, Pi.smul_apply, hjk y hy]
          rw [← add_smul]
          simp)] with n hn _
    exact ⟨K ∪ K₁, hKU', hK.union hK₁, fun x hx => by
      simp only [hGK n x fun h => hx (Or.inl h)]
      exact hjk x fun h => hx (Or.inr h), fun x hx =>
      ⟨hGL j n x (hKU' hx), hGL k n x (hKU' hx), hn x hx⟩⟩
  obtain ⟨n, hn1, hn2⟩ := ((eventually_all.2 h1).and
    (eventually_all.2 fun j => eventually_all.2 (h2 j))).exists
  exact ⟨fun j x => G n x j, fun j => hGj j n, hn1, hn2⟩

/-! ### Joined smooth families -/

omit [IsManifold I ∞ M] in
theorem IsDeformation.refl (U : Set M) (F : M → Fin N → ℝ) : IsDeformation I U F F :=
  ⟨∅, empty_subset U, isCompact_empty, fun _ _ => rfl, fun _ => False.elim⟩

omit [IsManifold I ∞ M] in
theorem IsDeformation.symm {U : Set M} (h : IsDeformation I U F F') : IsDeformation I U F' F := by
  obtain ⟨K, hKU, hK, hFF, h⟩ := h
  refine ⟨K, hKU, hK, fun x hx => (hFF x hx).symm, fun x hx => ⟨(h x hx).2.1, (h x hx).1,
    fun s hs => ?_⟩⟩
  have := (h x hx).2.2 (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  rwa [sub_sub_cancel, add_comm] at this

omit [IsManifold I ∞ M] in
/-- A family that is joined to a smoothable one by a deformation is smoothable. -/
theorem IsSmoothable.of_isDeformation [T2Space M] {U : Set M} (hF : IsSmoothable I U F)
    (h : IsDeformation I U F F') : IsSmoothable I U F' := by
  obtain ⟨K, hKU, hK, hFF, h⟩ := h
  obtain ⟨K₀, hK₀U, hK₀, hs⟩ := hF.contMDiffAt
  have heq (x) (hx : x ∉ K) : F =ᶠ[𝓝 x] F' := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using (hFF y hy).symm
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, ⟨K ∪ K₀, union_subset hKU hK₀U, hK.union hK₀,
    fun x hx => (hs x fun h => hx (Or.inr h)).congr_of_eventuallyEq
      (heq x fun h => hx (Or.inl h)).symm⟩, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ K
    · exact (h x hx).2.1.continuousAt
    · exact hF.continuous.continuousAt.congr (heq x hx)
  · by_cases hxK : x ∈ K
    · exact (h x hxK).2.1
    · exact (hF.isLipschitzAt x hx).congr (heq x hxK)
  · by_cases hxK : x ∈ K
    · simpa using (h x hxK).2.2 1 ⟨zero_le_one, le_rfl⟩
    · exact (hF.isIndependentAt x hx).congr (heq x hxK)

variable (I) in
/-- A diffeomorphism that preserves orientations and is the identity outside a compact set in `U`
carries the strata of the largest functions of the family `l` to those of `l'`, with the differences
of the largest functions. -/
def HaveSameLargest (U : Set M) (l l' : M → Fin N → ℝ) : Prop :=
  ∃ ψ : M ≃ₘ^∞⟮I, I⟯ M, (∀ o : Orientation I M, o.Preserves o ψ) ∧
    (∃ K ⊆ U, IsCompact K ∧ ∀ x ∉ K, ψ x = x) ∧
    (∀ x i, (∀ j, l' (ψ x) j ≤ l' (ψ x) i) ↔ ∀ j, l x j ≤ l x i) ∧
    ∀ x i j, (∀ k, l x k ≤ l x i) → (∀ k, l x k ≤ l x j) →
      ∀ᶠ y in 𝓝 x, l' (ψ y) i - l' (ψ y) j = l y i - l y j

theorem HaveSameLargest.trans {U : Set M} {l l' l'' : M → Fin N → ℝ}
    (h : HaveSameLargest I U l l') (h' : HaveSameLargest I U l' l'') :
    HaveSameLargest I U l l'' := by
  obtain ⟨ψ, ho, ⟨K, hKU, hK, hψ⟩, hl, hd⟩ := h
  obtain ⟨ψ', ho', ⟨K', hKU', hK', hψ'⟩, hl', hd'⟩ := h'
  refine ⟨ψ.trans ψ', fun o => (ho' o).comp (ho o) (ψ'.contMDiff.mdifferentiable (by simp))
    (ψ.contMDiff.mdifferentiable (by simp)), ⟨K ∪ K', union_subset hKU hKU', hK.union hK',
      fun x hx => ?_⟩, fun x i => (hl' _ _).trans (hl _ _), fun x i j hi hj => ?_⟩
  · rw [Diffeomorph.coe_trans, Function.comp_apply, hψ x fun h => hx (Or.inl h),
      hψ' x fun h => hx (Or.inr h)]
  · filter_upwards [hd x i j hi hj, ψ.continuous.continuousAt.eventually
      (hd' (ψ x) i j ((hl x i).2 hi) ((hl x j).2 hj))] with y h1 h2
    exact h2.trans h1

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] {U : Set M}

theorem IsDeformation.haveSameLargest (hUI : U ⊆ I.interior M) (h : IsDeformation I U F F')
    (hF : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ F) (hF' : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ F') :
    HaveSameLargest I U F F' := by
  obtain ⟨K, hKU, hK, hFF, h⟩ := h
  obtain ⟨ψ, ho, hψ, h1, h2⟩ := exists_diffeomorph_keeping_argmax hF hF' hK (hKU.trans hUI) hFF
    fun t ht x hx => (isIndependentAt_iff ((((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := 1 - t)).smul
      hF).add ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := t)).smul hF')).of_le (by simp) x)
      (hUI (hKU hx))).1 ((h x hx).2.2 t ht)
  exact ⟨ψ, ho, ⟨K, hKU, hK, hψ⟩, h1, h2⟩

/-- A smoothable family is joined to a smooth one by a deformation. -/
theorem IsSmoothable.exists_isDeformation (hU : IsOpen U) (hUI : U ⊆ I.interior M)
    (hF : IsSmoothable I U F) :
    ∃ l, ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l ∧ IsDeformation I U F l := by
  obtain ⟨G, hG, hFG, -⟩ := exists_smooth_isDeformation hU hUI fun _ : Unit => hF
  exact ⟨G (), hG _, hFG _⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] in
theorem isSmoothable_iff_of_eqvGen (h : Relation.EqvGen (IsDeformation I U) F F') :
    IsSmoothable I U F ↔ IsSmoothable I U F' := by
  induction h with
  | rel F F' h => exact ⟨fun hF => hF.of_isDeformation h, fun hF => hF.of_isDeformation h.symm⟩
  | refl F => exact Iff.rfl
  | symm F F' _ ih => exact ih.symm
  | trans F F' F'' _ _ ih ih' => exact ih.trans ih'

/-- Two families that are smooth near a set `B` and differ only inside it are smoothed at once,
without a change on `B`. -/
theorem IsSmoothable.exists_isDeformation_pair (hU : IsOpen U) (hUI : U ⊆ I.interior M)
    (hF : IsSmoothable I U F) {C B O : Set M} (hC : IsClosed C) (hB : IsClosed B) (hO : IsOpen O)
    (hCB : C ⊆ B) (hBO : B ⊆ O)
    (hs : ∀ x ∈ O, ContMDiffAt I 𝓘(ℝ, Fin N → ℝ) ∞ F x ∧ ContMDiffAt I 𝓘(ℝ, Fin N → ℝ) ∞ F' x)
    (hFF : ∀ x ∉ C, F' x = F x) :
    ∃ l l' : M → Fin N → ℝ, ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l ∧ ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l' ∧
      IsDeformation I U F l ∧ IsDeformation I U F' l' ∧ (∀ x ∈ B, l x = F x ∧ l' x = F' x) ∧
      ∀ x ∉ C, l' x = l x := by
  obtain ⟨K₀, hK₀U, hK₀, hK₀s⟩ := hF.contMDiffAt
  have h₂ : IsSmoothable I (U \ B) F := ⟨hF.continuous, ⟨K₀ \ O, fun x hx =>
      ⟨hK₀U hx.1, fun h => hx.2 (hBO h)⟩, hK₀.diff hO, fun x hx => by
        by_cases hxO : x ∈ O
        · exact (hs x hxO).1
        · exact hK₀s x fun h => hx ⟨h, hxO⟩⟩,
    fun x hx => hF.isLipschitzAt x hx.1, fun x hx => hF.isIndependentAt x hx.1⟩
  obtain ⟨l, hl, K, hKU, hK, hlK, h⟩ := h₂.exists_isDeformation (hU.sdiff hB)
    (sdiff_subset.trans hUI)
  have heq (x) (hx : x ∉ C) : F =ᶠ[𝓝 x] F' := by
    filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy using (hFF y hy).symm
  have heq' (x) (hx : x ∉ C) : l =ᶠ[𝓝 x] fun y => l y + (F' y - F y) :=
    (heq x hx).mono fun y hy => by simp [hy]
  refine ⟨l, fun x => l x + (F' x - F x), hl, fun x => ?_, ⟨K, hKU.trans sdiff_subset, hK, hlK, h⟩,
    ⟨K, hKU.trans sdiff_subset, hK, fun x hx => by simp [hlK x hx], fun x hx => ?_⟩,
    fun x hx => ?_, fun x hx => by simp [hFF x hx]⟩
  · by_cases hx : x ∈ C
    · exact (hl x).add ((hs x (hBO (hCB hx))).2.sub (hs x (hBO (hCB hx))).1)
    · exact (hl x).congr_of_eventuallyEq (heq' x hx).symm
  · have hxC : x ∉ C := fun h => (hKU hx).2 (hCB h)
    refine ⟨(h x hx).1.congr (heq x hxC), (h x hx).2.1.congr (heq' x hxC), fun s hs =>
      ((h x hx).2.2 s hs).congr ?_⟩
    filter_upwards [heq x hxC] with y h1
    simp only [Pi.add_apply, Pi.smul_apply, h1, sub_self, add_zero]
  · have := hlK x fun h => (hKU h).2 hx
    simp [this]

private theorem IsSmoothable.haveSameLargest (hU : IsOpen U) (hUI : U ⊆ I.interior M)
    (hF : IsSmoothable I U F) (h : IsDeformation I U F F') {l l' : M → Fin N → ℝ}
    (hl : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l) (hl' : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l')
    (hFl : IsDeformation I U F l) (hFl' : IsDeformation I U F' l') : HaveSameLargest I U l l' := by
  obtain ⟨G, hG, hFG, hGG⟩ := exists_smooth_isDeformation hU hUI (F := ![l, F, F', l']) <| by
    have hF' := hF.of_isDeformation h
    simp [Fin.forall_fin_succ, hF, hF', hF.of_isDeformation hFl, hF'.of_isDeformation hFl']
  exact ((hFG 0).haveSameLargest hUI hl (hG 0)).trans <|
    ((hGG 0 1 hFl.symm).haveSameLargest hUI (hG 0) (hG 1)).trans <|
    ((hGG 1 2 h).haveSameLargest hUI (hG 1) (hG 2)).trans <|
    ((hGG 2 3 hFl').haveSameLargest hUI (hG 2) (hG 3)).trans <|
    (hFG 3).symm.haveSameLargest hUI (hG 3) hl'

/-- **Smooth families joined by deformations**, not necessarily smooth ones, have the same strata of
largest functions. -/
theorem haveSameLargest_of_eqvGen (hU : IsOpen U) (hUI : U ⊆ I.interior M)
    (hF : IsSmoothable I U F) (hFs : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ F)
    (hFs' : ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ F') (h : Relation.EqvGen (IsDeformation I U) F F') :
    HaveSameLargest I U F F' := by
  suffices key : ∀ F F' : M → Fin N → ℝ, Relation.EqvGen (IsDeformation I U) F F' →
      IsSmoothable I U F → ∀ l l' : M → Fin N → ℝ, ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l →
        ContMDiff I 𝓘(ℝ, Fin N → ℝ) ∞ l' → IsDeformation I U F l → IsDeformation I U F' l' →
          HaveSameLargest I U l l' ∧ HaveSameLargest I U l' l from
    (key F F' h hF F F' hFs hFs' (.refl U F) (.refl U F')).1
  intro F F' h
  induction h with
  | rel F F' h =>
    exact fun hF l l' hl hl' hFl hFl' => ⟨hF.haveSameLargest hU hUI h hl hl' hFl hFl',
      (hF.of_isDeformation h).haveSameLargest hU hUI h.symm hl' hl hFl' hFl⟩
  | refl F =>
    exact fun hF l l' hl hl' hFl hFl' => ⟨hF.haveSameLargest hU hUI (.refl U F) hl hl' hFl hFl',
      hF.haveSameLargest hU hUI (.refl U F) hl' hl hFl' hFl⟩
  | symm F F' h ih =>
    exact fun hF l l' hl hl' hFl hFl' =>
      (ih ((isSmoothable_iff_of_eqvGen h).2 hF) l' l hl' hl hFl' hFl).symm
  | trans F F' F'' h _ ih ih' =>
    intro hF l l'' hl hl'' hFl hFl''
    have hF' := (isSmoothable_iff_of_eqvGen h).1 hF
    obtain ⟨l', hl', hFl'⟩ := hF'.exists_isDeformation hU hUI
    have h1 := ih hF l l' hl hl' hFl hFl'
    have h2 := ih' hF' l' l'' hl' hl'' hFl' hFl''
    exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

end Manifold
