/-
A push of circles that fixes given points and follows another push at further ones.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.Sutured.DiagramOfField.TransverseOff

/-!
# An auxiliary push

In bands about circles `B` let `g` be small functions, so that a vertical push carries the
circles to the graphs of `g`, and suppose these cross given circles `A` transversally, as `B`
does.  Given an angle `a k` and another one `e k` in every band there is an isotopy that carries
`B` to circles crossing `A` transversally, fixes the points of `B` at the angles `a k`, and moves
those at the angles `e k` vertically to the graph of `g` as the push does.  At time one it is a
second isotopy, fixing both ends, after the vertical push to the graph of a function that
vanishes at `a k` and equals `g` at `e k`.

## Main results

* `Sutured.exists_verticalPush`: graphs of small functions are reached by vertical pushes.
* `Sutured.exists_auxiliaryPush`: the auxiliary push.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate Real
open FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace Sutured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [SigmaCompactSpace S]

/-- **Vertical pushes.**  The graphs of functions below a quarter are reached from the cores
along the vertical segments by an isotopy supported in the bands. -/
theorem exists_verticalPush {n : Type*} [Fintype n] {G : n → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    (hsame : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    {h : n → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hp : ∀ i, Periodic (h i) (2 * π))
    (hb : ∀ i t, |h i t| < 1 / 4) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ)
        (⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4)))ᶜ,
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ i t, Φ.map σ (G i (t, 0)) = G i (t, σ * h i t) := by
  set ρ : ℝ → ℝ := fun y => Real.smoothTransition (((3 / 4) ^ 2 - y ^ 2) / ((3 / 4) ^ 2 - 1 / 4))
  have hρ : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hρ0 : ∀ y, 3 / 4 ≤ |y| → ρ y = 0 := fun y hy => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs y]) (by norm_num))
  have hρ1 : ∀ y, |y| ≤ 1 / 2 → ρ y = 1 := fun y hy => Real.smoothTransition.one_of_one_le
    ((one_le_div (by norm_num)).2 (by nlinarith [sq_abs y, abs_nonneg y]))
  obtain ⟨Φ, hΦ⟩ := exists_bandPush hG hsame (f := fun i q => h i q.1 * ρ q.2)
    (fun i => ((hh i).comp contDiff_fst).mul (hρ.comp contDiff_snd))
    (fun i s t => by simp only [hp i s]) (r := 3 / 4) (by norm_num)
    (fun i q hq => by simp [hρ0 _ hq])
  refine ⟨Φ.restrict (compl_subset_compl.2 (iUnion_mono fun i => image_mono inter_subset_left)),
    fun σ hσ i t => ?_⟩
  show Φ.map σ (G i (t, 0)) = _
  rw [hΦ i t 0 (h i t) (fun u hu => ?_) σ hσ, zero_add]
  have h1 : |u * h i t| ≤ 1 / 2 := by
    rw [abs_mul]
    nlinarith [abs_le.2 (show -2 ≤ u ∧ u ≤ 2 from ⟨by linarith [hu.1], hu.2.le⟩), hb i t,
      abs_nonneg (h i t), abs_nonneg u]
  rw [zero_add]
  exact ⟨h1.trans_lt (by norm_num), by simp only [hρ1 _ h1, mul_one]⟩

omit [SigmaCompactSpace S] in
/-- Smooth circles that agree near a point have the same velocity there. -/
theorem velocity_eq_of_eventuallyEq {c c' : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hc' : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c') {z : Circle}
    (h : c =ᶠ[𝓝 z] c') : HeegaardFloer.velocity c z = HeegaardFloer.velocity c' z := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have he : (fun u : ℝ => c (Circle.exp u)) =ᶠ[𝓝 θ] fun u => c' (Circle.exp u) :=
    h.comp_tendsto Circle.exp.continuous.continuousAt
  rw [← RegionIndex.curveVelocity_comp_exp ((hc.comp contMDiff_circleExp).of_le (by simp)) θ,
    ← RegionIndex.curveVelocity_comp_exp ((hc'.comp contMDiff_circleExp).of_le (by simp)) θ,
    curveVelocity, curveVelocity, he.mfderiv_eq]
  rfl

/-- **The auxiliary push.** -/
theorem exists_auxiliaryPush {d : ℕ} {A B : Fin d → Circle → S}
    (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hB : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B j))
    (hBd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)))
    (hAB : HeegaardFloer.CurveFamily.Crosses A B)
    {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    (hsame : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    (h0 : ∀ j, range (B j) = range fun t => G j (t, 0))
    {g : Fin d → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgp : ∀ i, Periodic (g i) (2 * π))
    (hgb : ∀ i t, |g i t| < 1 / 4) {P : Set S} {Vg : AmbientIsotopy 𝓘(ℝ, ℂ) P}
    (hVg : ∀ k t, Vg.map 1 (G k (t, 0)) = G k (t, g k t))
    (hAg : HeegaardFloer.CurveFamily.Crosses A fun j => Vg.map 1 ∘ B j)
    {a e : Fin d → ℝ} (hae : ∀ k, Circle.exp (a k) ≠ Circle.exp (e k))
    {U : Set S} (hU : IsOpen U)
    (hGU : ∀ k (q : ℝ × ℝ), |q.2| ≤ 3 / 4 → G k q ∈ U) :
    ∃ (f : Fin d → ℝ → ℝ) (L L' : Set S) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
        (Ψ : AmbientIsotopy 𝓘(ℝ, ℂ) L'ᶜ),
      (∀ k, ContDiff ℝ ∞ (f k) ∧ Periodic (f k) (2 * π) ∧ ∀ t, |f k t| < 1 / 4) ∧
      (∀ k, f k (a k) = 0 ∧ f k (e k) = g k (e k)) ∧
      IsCompact L ∧ IsCompact L' ∧ L' ⊆ U ∧
      (HeegaardFloer.CurveFamily.Crosses A fun j => Φ.map 1 ∘ B j) ∧
      (∀ σ k, Ψ.map σ (G k (a k, 0)) = G k (a k, 0)) ∧
      (∀ σ k, Ψ.map σ (G k (e k, g k (e k))) = G k (e k, g k (e k))) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ k, Φ.map σ (G k (a k, 0)) = G k (a k, 0) ∧
        Φ.map σ (G k (e k, 0)) = G k (e k, σ * g k (e k))) ∧
      ∀ k t, Φ.map 1 (G k (t, 0)) = Ψ.map 1 (G k (t, f k t)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  -- the cutoffs
  have hc1 : ∀ k, Real.cos (a k - e k) < 1 := fun k =>
    (Real.cos_le_one _).lt_of_ne fun h => hae k (by
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
      exact Circle.exp_eq_exp.2 ⟨n, by linarith⟩)
  set c₀ : Fin d → ℝ := fun k => (2 * Real.cos (a k - e k) + 1) / 3 with hc₀
  set c₁ : Fin d → ℝ := fun k => (Real.cos (a k - e k) + 2) / 3 with hc₁
  set χ : Fin d → ℝ → ℝ :=
    fun k t => Real.smoothTransition ((Real.cos (t - e k) - c₀ k) / (c₁ k - c₀ k))
  set f : Fin d → ℝ → ℝ := fun k t => χ k t * g k t with hf
  have hχs : ∀ k, ContDiff ℝ ∞ (χ k) := fun k => Real.smoothTransition.contDiff.comp
    (((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)
  have hfp : ∀ k, Periodic (f k) (2 * π) := fun k t => by
    simp only [hf, χ, hgp k t, show t + 2 * π - e k = t - e k + 2 * π by ring,
      Real.cos_add_two_pi]
  have hfb : ∀ k t, |f k t| < 1 / 4 := fun k t => by
    rw [hf, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
      (hgb k t)
  have hfa : ∀ k, f k =ᶠ[𝓝 (a k)] fun _ => (0 : ℝ) := fun k => by
    have : ∀ᶠ t in 𝓝 (a k), Real.cos (t - e k) < c₀ k :=
      (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt
        continuousAt_const (by simp only [comp_apply, Pi.sub_apply, id, hc₀]; linarith [hc1 k])
    filter_upwards [this] with t ht
    simp only [hf, χ]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by simp only [hc₀, hc₁]; linarith [hc1 k])), zero_mul]
  have hfe : ∀ k, f k =ᶠ[𝓝 (e k)] g k := fun k => by
    have : ∀ᶠ t in 𝓝 (e k), c₁ k < Real.cos (t - e k) :=
      continuousAt_const.eventually_lt
        (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt
        (by simp [hc₁]; linarith [hc1 k])
    filter_upwards [this] with t ht
    simp only [hf, χ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by
      simp only [hc₀, hc₁]; linarith [hc1 k])).2 (by linarith)), one_mul]
  set L₀ : Set S := ⋃ k, G k '' (Icc 0 (2 * π) ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4))
  -- the push to the graphs of `f`
  obtain ⟨V, hV⟩ := exists_verticalPush hG hsame (h := f) (fun k => (hχs k).mul (hg k)) hfp hfb
  have hV1 : ∀ k t, V.map 1 (G k (t, 0)) = G k (t, f k t) := fun k t => by
    rw [hV 1 (right_mem_Icc.2 zero_le_one) k t, one_mul]
  set B' : Fin d → Circle → S := fun j => V.map 1 ∘ B j with hB'
  have hB's : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B' j) := fun j =>
    (hB j).diffeomorph_comp (V.map 1)
  have hB'd : Pairwise fun i j => Disjoint (range (B' i)) (range (B' j)) := fun i j hij => by
    simp only [hB', range_comp]
    exact disjoint_image_of_injective (V.map 1).injective (hBd hij)
  set seg : Fin d → Set S :=
    fun k => (fun u => G k (e k, u * g k (e k))) '' Icc (0 : ℝ) 1
  set K : Set S := (⋃ k, seg k) ∪ (range fun k => G k (a k, 0)) ∪ Uᶜ with hK
  have hKc : IsClosed K := by
    refine ((isClosed_iUnion_of_finite fun k => ?_).union (finite_range _).isClosed).union
      hU.isClosed_compl
    exact (isCompact_Icc.image ((hG k).contMDiff.continuous.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const)))).isClosed
  have hsym : ∀ {Q : Set S} (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) Q) {c : Circle → S}
      (_ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c),
      ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Φ.map 1 ∘ c) := fun Φ c hc =>
    (hc.diffeomorph_comp (Φ.map 1)).contMDiff
  -- near the points of `K` the pushed circles are those of `B` or of the other push
  have hnear : ∀ i j s t, A i s = B' j t → A i s ∈ K →
      B' j =ᶠ[𝓝 t] B j ∧ A i s = B j t ∨
        B' j =ᶠ[𝓝 t] Vg.map 1 ∘ B j ∧ A i s = Vg.map 1 (B j t) := by
    intro i j s t hst hsK
    obtain ⟨u, hu⟩ : ∃ u, G j (u, 0) = B j t := (h0 j).subset (mem_range_self t)
    have hval : A i s = G j (u, f j u) := by
      rw [hst, show B' j t = V.map 1 (B j t) from rfl, ← hu, hV1]
    -- the circle near `t` lies over the angles near `u`
    have hlift : ∀ N : Set ℝ, IsOpen N → u ∈ N →
        ∀ᶠ z in 𝓝 t, ∃ u', G j (u', 0) = B j z ∧ u' ∈ N := by
      intro N hN huN
      have hO : IsOpen (G j '' (N ×ˢ Ioo (-1) 1)) :=
        IsBand.isOpen_image (hG j) (hN.prod isOpen_Ioo) fun q hq => abs_lt.2 hq.2
      filter_upwards [(hB j).isEmbedding.continuous.continuousAt.preimage_mem_nhds
        (hO.mem_nhds ⟨(u, 0), ⟨huN, by norm_num, by norm_num⟩, hu⟩)] with z ⟨q, hq, hqz⟩
      obtain ⟨u', hu'⟩ := (h0 j).subset (mem_range_self z)
      obtain ⟨h2, -⟩ := (hG j).injective q (u', 0) (abs_lt.2 hq.2) (by simp) (hqz.trans hu'.symm)
      exact ⟨q.1, by rw [← hqz]; exact congrArg (G j) (Prod.ext rfl h2.symm), hq.1⟩
    have hfb1 : |f j u| < 1 := (hfb j u).trans (by norm_num)
    rcases hsK with (hs | ⟨k, hk⟩) | hs
    · obtain ⟨k, r, hr, hk⟩ := mem_iUnion.1 hs
      have hr1 : |r * g k (e k)| < 1 := by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans_lt
          ((hgb k _).trans (by norm_num))
      obtain rfl : k = j := hsame k j _ _ hr1 hfb1 (hk.trans hval)
      obtain ⟨-, m, hm⟩ := (hG k).injective _ _ hr1 hfb1 (hk.trans hval)
      obtain ⟨N, hNs, hN, hNu⟩ : ∃ N ⊆ {t | f k t = g k t}, IsOpen N ∧ u ∈ N := by
        rw [← mem_nhds_iff]
        have hu' : u = e k - m * (2 * π) := by simp only at hm; linarith
        filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
          (show ∀ᶠ v in 𝓝 (u + m * (2 * π)), f k v = g k v by
            rw [hu', sub_add_cancel]; exact hfe k)] with v hv
        simpa only [Pi.add_apply, id, (hfp k).int_mul m v, (hgp k).int_mul m v] using hv
      have hev : B' k =ᶠ[𝓝 t] Vg.map 1 ∘ B k := by
        filter_upwards [hlift N hN hNu] with z ⟨u', hu', hN'⟩
        simp only [hB', comp_apply, ← hu', hV1, hVg, show f k u' = g k u' from hNs hN']
      exact Or.inr ⟨hev, hst.trans hev.self_of_nhds⟩
    · have hb : |((a k, (0 : ℝ)) : ℝ × ℝ).2| < 1 := by simp
      obtain rfl : k = j := hsame k j _ _ hb hfb1 (hk.trans hval)
      obtain ⟨-, m, hm⟩ := (hG k).injective _ _ hb hfb1 (hk.trans hval)
      obtain ⟨N, hNs, hN, hNu⟩ : ∃ N ⊆ {t | f k t = 0}, IsOpen N ∧ u ∈ N := by
        rw [← mem_nhds_iff]
        have hu' : u = a k - m * (2 * π) := by simp only at hm; linarith
        filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
          (show ∀ᶠ v in 𝓝 (u + m * (2 * π)), f k v = 0 by
            rw [hu', sub_add_cancel]; exact hfa k)] with v hv
        simpa only [Pi.add_apply, id, (hfp k).int_mul m v] using hv
      have hev : B' k =ᶠ[𝓝 t] B k := by
        filter_upwards [hlift N hN hNu] with z ⟨u', hu', hN'⟩
        simp only [hB', comp_apply, ← hu', hV1, show f k u' = 0 from hNs hN']
      exact Or.inl ⟨hev, hst.trans hev.self_of_nhds⟩
    · exact absurd (hval ▸ hGU j _ ((hfb j u).le.trans (by norm_num))) hs
  -- general position off `K`
  obtain ⟨L', hL', hL'K, Ψ, hΨ⟩ := exists_transversalIsotopy_off hA hB's hB'd hKc
    fun i j s t hst hsK => by
      rcases hnear i j s t hst hsK with ⟨hev, he⟩ | ⟨hev, he⟩
      · rw [velocity_eq_of_eventuallyEq (hB's j).contMDiff (hB j).contMDiff hev]
        exact hAB i j s t he
      · rw [velocity_eq_of_eventuallyEq (hB's j).contMDiff (hsym Vg (hB j)) hev]
        exact hAg i j s t he
  -- both at once
  have hL₀ : IsCompact L₀ := isCompact_iUnion fun k =>
    (isCompact_Icc.prod isCompact_Icc).image (hG k).contMDiff.continuous
  let Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (L₀ ∪ L')ᶜ :=
    { map := fun σ => (V.map σ).trans (Ψ.map σ)
      contMDiff_map := Ψ.contMDiff_map.comp (contMDiff_fst.prodMk V.contMDiff_map)
      contMDiff_symm := V.contMDiff_symm.comp (contMDiff_fst.prodMk Ψ.contMDiff_symm)
      map_zero := fun z => by
        show Ψ.map 0 (V.map 0 z) = z
        rw [V.map_zero, Ψ.map_zero]
      map_eq_self := fun σ z hz => by
        show Ψ.map σ (V.map σ z) = z
        rw [V.map_eq_self σ z fun h => hz (Or.inl h), Ψ.map_eq_self σ z fun h => hz (Or.inr h)] }
  have hfix : ∀ σ, ∀ q ∈ K, Ψ.map σ q = q := fun σ q hq =>
    Ψ.map_eq_self σ q fun h => disjoint_left.1 hL'K h hq
  have haK : ∀ k, G k (a k, 0) ∈ K := fun k => Or.inl (Or.inr ⟨k, rfl⟩)
  refine ⟨f, L₀ ∪ L', L', Φ, Ψ, fun k => ⟨(hχs k).mul (hg k), hfp k, hfb k⟩,
    fun k => ⟨(hfa k).self_of_nhds, (hfe k).self_of_nhds⟩, hL₀.union hL', hL',
    fun q hq => by_contra fun h => disjoint_left.1 hL'K hq (Or.inr h), ?_,
    fun σ k => hfix σ _ (haK k), fun σ k => hfix σ _ (Or.inl (Or.inl (mem_iUnion.2
      ⟨k, 1, right_mem_Icc.2 zero_le_one, by simp⟩))), fun σ hσ k => ⟨?_, ?_⟩, fun k t => ?_⟩
  · exact fun i j s t hst => hΨ i j s t hst
  · show Ψ.map σ (V.map σ (G k (a k, 0))) = _
    rw [hV σ hσ, (hfa k).self_of_nhds, mul_zero]
    exact hfix σ _ (haK k)
  · show Ψ.map σ (V.map σ (G k (e k, 0))) = _
    rw [hV σ hσ, (hfe k).self_of_nhds]
    exact hfix σ _ (Or.inl (Or.inl (mem_iUnion.2 ⟨k, σ, hσ, rfl⟩)))
  · show Ψ.map 1 (V.map 1 (G k (t, 0))) = _
    rw [hV1]

end Sutured
