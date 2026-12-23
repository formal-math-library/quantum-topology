/-
Small changes of finite families of functions keep the largest ones independent.
-/
import Canon.Lemmas.Manifold.Largest.Deformation
import Canon.Lemmas.Manifold.Largest.Transport

/-!
# Small changes of finite families of functions

## Main results

* `Manifold.eventually_isIndependentAt_add_smul`: on a compact set small multiples of Lipschitz
  functions may be added.
* `Manifold.IsIndependentAt.of_notMem`: functions that are never the largest may be changed.
* `Manifold.isDeformation_ite`: such functions may be deformed into constants.
* `Manifold.IsExchangeAt.isDeformation`: before and after its one event an exchange is a
  deformation.
* `Manifold.IsExchangeAt.eventually_isIndependentAt`: the function of an exchange may be replaced
  near the time of the event.
-/

open Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
  {F F' φ φ' : M → Fin N → ℝ} {x : M}

theorem IsLipschitzAt.comp_contDiffAt {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] {f : M → G} {g : G → G'}
    (hg : ContDiffAt ℝ 1 g (f x)) (h : IsLipschitzAt I f x) : IsLipschitzAt I (g ∘ f) x := by
  obtain ⟨C, s, hs, hC⟩ := h
  obtain ⟨D, t, ht, hD⟩ := hg.exists_lipschitzOnWith
  have h1 : ContinuousAt (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
    hC.continuousOn.continuousAt hs
  refine ⟨D * C, s ∩ f ∘ (extChartAt I x).symm ⁻¹' t, inter_mem hs (h1.preimage_mem_nhds (by
    simpa using ht)), ?_⟩
  exact hD.comp (hC.mono inter_subset_left) inter_subset_right

/-- Functions which are not the largest ones may be changed, as long as they do not become the
largest. -/
theorem IsIndependentAt.of_notMem (h : IsIndependentAt I F x) {Q : Finset (Fin N)}
    (hQ : ∀ᶠ y in 𝓝 x, ∀ i ∈ Q, F' y i = F y i) (hF : ∀ i ∉ Q, ∃ j ∈ Q, F x i < F x j)
    (hF' : ∀ i ∉ Q, ∃ j, F' x i < F' x j) : IsIndependentAt I F' x := fun c hc hc0 hm => by
  have hcQ (i) (hi : c i ≠ 0) : i ∈ Q := by
    by_contra hiQ
    obtain ⟨j, hj⟩ := hF' i hiQ
    exact (hm i hi j).not_gt hj
  have hx := hQ.self_of_nhds
  obtain ⟨u, hu⟩ := h c hc hc0 fun i hi j => by
    have key (k) (hk : k ∈ Q) : F x k ≤ F x i := by
      rw [← hx k hk, ← hx i (hcQ i hi)]
      exact hm i hi k
    by_cases hj : j ∈ Q
    · exact key j hj
    · obtain ⟨k, hk, hjk⟩ := hF j hj
      exact hjk.le.trans (key k hk)
  refine ⟨u, hu.congr (hQ.mono fun y hy => Finset.sum_congr rfl fun i _ => ?_)⟩
  by_cases hi : c i = 0
  · simp [hi]
  · rw [hy i (hcQ i hi)]

variable [IsManifold I ∞ M]

/-- **Stability**: where the largest functions of a Lipschitz family are independent on a compact
set, they stay so when small multiples of Lipschitz functions are added, also between two such
families. -/
theorem eventually_isIndependentAt_add_smul {K : Set M} (hK : IsCompact K)
    (hKI : K ⊆ I.interior M) (hF : ∀ x ∈ K, IsLipschitzAt I F x ∧ IsIndependentAt I F x)
    (hφ : ∀ x ∈ K, IsLipschitzAt I φ x ∧ IsLipschitzAt I φ' x) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      IsIndependentAt I ((1 - t) • (F + s • φ) + t • (F + s • φ')) x := by
  refine eventually_iff_seq_eventually.2 fun s hs => ?_
  have hself (t : ℝ) : (1 - t) • F + t • F = F := by rw [← add_smul]; simp
  have hL (r : ℝ) {ψ : M → Fin N → ℝ} {x : M} (hx : x ∈ K) (h : IsLipschitzAt I ψ x) :
      IsLipschitzAt I (F + r • ψ) x :=
    (hF x hx).1.add ((lipschitzWith_smul r).isLipschitzAt_comp h)
  have hlim {ψ : M → Fin N → ℝ} {x : M} (hx : x ∈ K) (h : IsLipschitzAt I ψ x) :
      Tendsto (fun p : ℕ × M => (F + s p.1 • ψ) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (F x)) := by
    simpa using ((hF x hx).1.continuousAt.tendsto.comp (tendsto_snd (f := atTop))).add
      ((hs.comp (tendsto_fst (g := 𝓝 x))).smul (h.continuousAt.tendsto.comp tendsto_snd))
  refine eventually_isIndependentAt hK hKI (F := F) (F' := F) (G := fun n => F + s n • φ)
    (G' := fun n => F + s n • φ') (fun x hx => ⟨(hF x hx).1, (hF x hx).1⟩)
    (fun n x hx => ⟨hL _ hx (hφ x hx).1, hL _ hx (hφ x hx).2⟩) (fun x hx => hlim hx (hφ x hx).1)
    (fun x hx => hlim hx (hφ x hx).2) (fun x hx t _ c u κ κ' hκ hr => ?_)
    fun x hx t _ => by rw [hself]; exact (hF x hx).2
  have hψ := (hφ x hx).1.sum_mul (hφ x hx).2 t c
  obtain ⟨B, hB⟩ := hψ.exists_hasRateAt u
  obtain ⟨B', hB'⟩ := ((lipschitzWith_smul (-1 : ℝ)).isLipschitzAt_comp hψ).exists_hasRateAt u
  have hsmall : ∀ᶠ n in atTop, |s n| * (|B| + |B'|) < κ - κ' := by
    have : Tendsto (fun n => |s n| * (|B| + |B'|)) atTop (𝓝 0) := by
      simpa using hs.abs.mul_const (|B| + |B'|)
    exact this.eventually_lt_const (sub_pos.2 hκ)
  simp only [hself] at hr
  filter_upwards [hr, hB, hB', tendsto_fst.eventually hsmall,
    tendsto_snd.eventually (tendsto_snd.eventually (self_mem_nhdsWithin (a := (0 : ℝ))
      (s := Ioi 0)))] with q h1 h2 h3 h4 (h0 : 0 < q.2.2)
  simp only [Function.comp_apply, smul_eq_mul, neg_mul, one_mul] at h1 h2 h3 ⊢
  set y₁ := (extChartAt I x).symm (q.2.1 + q.2.2 • u)
  set y₀ := (extChartAt I x).symm q.2.1
  have h5 : |∑ i, c i * ((1 - t) • φ + t • φ') y₁ i - ∑ i, c i * ((1 - t) • φ + t • φ') y₀ i| ≤
      (|B| + |B'|) * q.2.2 := by
    refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith [neg_abs_le B, abs_nonneg B']
    · nlinarith [neg_abs_le B', abs_nonneg B]
  have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (s q.1))
  rw [← abs_mul] at h6
  have h7 (y : M) : ∑ i, c i * ((1 - t) • (F + s q.1 • φ) + t • (F + s q.1 • φ')) y i =
      ∑ i, c i * F y i + s q.1 * ∑ i, c i * ((1 - t) • φ + t • φ') y i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h7, h7]
  nlinarith [neg_abs_le (s q.1 * (∑ i, c i * ((1 - t) • φ + t • φ') y₁ i -
    ∑ i, c i * ((1 - t) • φ + t • φ') y₀ i))]

omit [IsManifold I ∞ M] in
/-- Functions which are not the largest ones may be deformed into constants. -/
theorem isDeformation_ite {U : Set M} (hUI : U ⊆ I.interior M) {Q : Finset (Fin N)}
    (hQ : Q.Nonempty) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hfc : IsCompact (tsupport f))
    (hfU : tsupport f ⊆ U) (hf1 : ∀ y, f y ∈ Icc (0 : ℝ) 1) {b : ℝ}
    (hb : ∀ y ∈ tsupport f, (∀ w ∉ Q, F y w < b) ∧ ∀ j ∈ Q, b < F y j)
    (hF : ∀ y ∈ tsupport f, IsLipschitzAt I F y ∧ IsIndependentAt I F y) :
    IsDeformation I U F fun y w => if w ∈ Q then F y w else (1 - f y) * F y w + f y * b := by
  refine ⟨tsupport f, hfU, hfc, fun y hy => ?_, fun y hy => ⟨(hF y hy).1, ?_, fun t ht => ?_⟩⟩
  · funext w
    simp [image_eq_zero_of_notMem_tsupport hy]
  · obtain ⟨C, s, hs, hC⟩ := (hF y hy).1
    obtain ⟨D, t, ht, hD⟩ := (hf y).isLipschitzAt (hUI (hfU hy))
    have h1 : IsLipschitzAt I (fun y => (f y, F y)) y := ⟨max D C, t ∩ s, inter_mem ht hs,
      (hD.mono inter_subset_left).prodMk (hC.mono inter_subset_right)⟩
    have h2 : ContDiff ℝ 1 fun (r : ℝ × (Fin N → ℝ)) w =>
        if w ∈ Q then r.2 w else (1 - r.1) * r.2 w + r.1 * b := contDiff_pi.2 fun w => by
      split_ifs <;> fun_prop
    exact h1.comp_contDiffAt h2.contDiffAt
  · obtain ⟨j, hj⟩ := hQ
    refine (hF y hy).2.of_notMem (Q := Q) (.of_forall fun z i hi => ?_) (fun i hi =>
      ⟨j, hj, ((hb y hy).1 i hi).trans ((hb y hy).2 j hj)⟩) fun i hi => ⟨j, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, if_true]
      ring
    · have h1 := (hb y hy).1 i hi
      have h2 := (hb y hy).2 j hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, hj, if_true, if_false]
      have h3 := mul_le_mul_of_nonneg_left h1.le (mul_nonneg ht.1 (hf1 y).1)
      have h4 := mul_le_of_le_one_right ht.1 (hf1 y).2
      have h5 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 (h4.trans ht.2))
      linarith

omit [IsManifold I ∞ M] in
/-- Before its one event, and after it, an exchange is a deformation. -/
theorem IsExchangeAt.isDeformation {U : Set M} {g : M → E} {Q : Finset (Fin N)} {c : Fin N → ℝ}
    {a : Fin N → E →L[ℝ] ℝ} {χ : M → ℝ} {s₀ : ℝ} (h : IsExchangeAt I U F F' x g Q c a χ s₀)
    (hUI : U ⊆ I.interior M) {s t : ℝ} (hst : uIcc s t ⊆ Icc 0 1) (h₀ : s₀ ∉ uIcc s t) :
    IsDeformation I U (fun y => F y + (s * χ y) • c) fun y => F y + (t * χ y) • c := by
  have hL (r : ℝ) (y : M) (hy : y ∈ tsupport χ) :
      IsLipschitzAt I (fun y => F y + (r * χ y) • c) y :=
    (h.isLipschitzAt y hy).add ((((contMDiff_const.mul h.contMDiff).smul contMDiff_const).of_le
      (by simp) y).isLipschitzAt (hUI (h.subset hy)))
  refine ⟨tsupport χ, h.subset, h.isCompact, fun y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy], fun y hy => ⟨hL s y hy, hL t y hy, fun r hr => ?_⟩⟩
  have hm : (1 - r) * s + r * t ∈ uIcc s t := by
    rw [← segment_eq_uIcc]
    exact ⟨1 - r, r, sub_nonneg.2 hr.2, hr.1, by ring, by simp⟩
  convert h.isIndependentAt y hy _ (hst hm) (.inr fun e => h₀ (e ▸ hm)) using 1
  funext z i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Near the time of its event the function `χ` of an exchange may be replaced by any other one
that is also `1` near the point of the event. -/
theorem IsExchangeAt.eventually_isIndependentAt {U : Set M} {g : M → E} {Q : Finset (Fin N)}
    {c : Fin N → ℝ} {a : Fin N → E →L[ℝ] ℝ} {χ : M → ℝ} {s₀ : ℝ}
    (h : IsExchangeAt I U F F' x g Q c a χ s₀) (hUI : U ⊆ I.interior M) {β : M → ℝ}
    (hβ : ContMDiff I 𝓘(ℝ, ℝ) ∞ β) (hβ1 : ∀ᶠ y in 𝓝 x, β y = 1) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ y ∈ tsupport χ, ∀ t ∈ Icc (0 : ℝ) 1, IsIndependentAt I
      ((1 - t) • (fun y => F y + ((s₀ + r) * χ y) • c) +
        t • fun y => F y + (s₀ * χ y + r * β y) • c) y := by
  have hL {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (y : M) (hy : y ∈ tsupport χ) :
      IsLipschitzAt I (fun y => ψ y • c) y :=
    ((hψ.smul contMDiff_const).of_le (by simp) y).isLipschitzAt (hUI (h.subset hy))
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (hβ1.and h.eventually_one)
  have h1 := eventually_isIndependentAt_add_smul (F := fun y => F y + (s₀ * χ y) • c)
    (φ := fun y => χ y • c) (φ' := fun y => β y • c) (h.isCompact.diff hWo)
    (fun y hy => hUI (h.subset hy.1)) (fun y hy => ⟨(h.isLipschitzAt y hy.1).add
      (hL (contMDiff_const.mul h.contMDiff) y hy.1), h.isIndependentAt y hy.1 s₀
        (Ioo_subset_Icc_self h.mem_Ioo) (.inl fun h' => hy.2 (h' ▸ hxW))⟩)
    fun y hy => ⟨hL h.contMDiff y hy.1, hL hβ y hy.1⟩
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), s₀ + r ∈ Ioo (0 : ℝ) 1 :=
    (continuous_const.add continuous_id).continuousAt.eventually_mem (by
      simpa using isOpen_Ioo.mem_nhds h.mem_Ioo)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r h1 h2 hr y hy t ht
  by_cases hyW : y ∈ W
  · refine (h.isIndependentAt y hy (s₀ + r) (Ioo_subset_Icc_self h2)
      (.inr (by simpa using hr))).congr ?_
    filter_upwards [hWo.mem_nhds hyW] with z hz
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hW z hz).1, (hW z hz).2]
    ring
  · convert h1 y ⟨hy, hyW⟩ t ht using 1
    funext z j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Manifold
