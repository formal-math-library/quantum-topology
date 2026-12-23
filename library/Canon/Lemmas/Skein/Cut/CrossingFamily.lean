/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.TangleLift
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.Order.FinitePositive

/-!
# The crossing parameters of a family of curves with a wall

A curve of a surface which crosses a closed set `W` transversally meets it at finitely many
parameters.  When the curve moves in a smooth family, these parameters move smoothly and their
number does not change, as long as the time stays near a time at which all the crossings are
transversal and the ends of the curve are not on `W`.  This is what allows a band which moves by
an isotopy to be cut at the wall smoothly in the time.

## Main statements

* `Skein.exists_contDiff_implicit_of_contDiffOn`: the implicit function theorem for one real
  equation, for a function which is smooth on an open set, with a solution which is smooth on the
  whole line.
* `Skein.IsTransverseAtB.eventually_notMem_nhdsNE`: a transversal crossing is isolated.
* `Skein.exists_crossingParams`: the crossing parameters of the curves near a time `u₀` are the
  values of finitely many smooth functions of the time.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Skein

/-- The implicit function theorem for one real equation in one real unknown and one real
parameter, for a function which is smooth on an open set only, with a solution which is smooth on
the whole line: if `G` is smooth on the open set `N`, vanishes at the point `(u₀, t₀)` of `N` and
has nonzero derivative in its second variable there, then there are a smooth function `τ` with
`τ u₀ = t₀` and a box around `(u₀, t₀)` inside `N` in which the zeros of `G` are exactly the
points `(u, τ u)`. -/
theorem exists_contDiff_implicit_of_contDiffOn {G : ℝ × ℝ → ℝ} {N : Set (ℝ × ℝ)} (hN : IsOpen N)
    (hG : ContDiffOn ℝ ∞ G N) {u₀ t₀ : ℝ} (h₀ : (u₀, t₀) ∈ N) (hz : G (u₀, t₀) = 0) {d : ℝ}
    (hd : d ≠ 0) (hder : HasDerivAt (fun t => G (u₀, t)) d t₀) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (τ : ℝ → ℝ) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧ δ ≤ δ₀ ∧ ContDiff ℝ ∞ τ ∧ τ u₀ = t₀ ∧
      ∀ u, |u - u₀| < ε → |τ u - t₀| < δ ∧
        ∀ t, |t - t₀| < δ → (u, t) ∈ N ∧ (G (u, t) = 0 ↔ t = τ u) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hN _ h₀
  let b : ContDiffBump ((u₀, t₀) : ℝ × ℝ) := ⟨ρ / 3, 2 * ρ / 3, by positivity, by linarith⟩
  set Φ : ℝ × ℝ → ℝ := fun q => b q * G q + (1 - b q) * (d * (q.2 - t₀)) with hΦ
  have hlin : ContDiff ℝ ∞ fun q : ℝ × ℝ => d * (q.2 - t₀) :=
    contDiff_const.mul (contDiff_snd.sub contDiff_const)
  have hΦc : ContDiff ℝ ∞ Φ := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : dist q (u₀, t₀) < ρ
    · have hGq : ContDiffAt ℝ ∞ G q := hG.contDiffAt (hN.mem_nhds (hball (Metric.mem_ball.2 hq)))
      exact (b.contDiffAt.mul hGq).add ((contDiffAt_const.sub b.contDiffAt).mul hlin.contDiffAt)
    · have hopen : IsOpen {x : ℝ × ℝ | 2 * ρ / 3 < dist x (u₀, t₀)} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hev : ∀ᶠ x in 𝓝 q, 2 * ρ / 3 < dist x (u₀, t₀) :=
        hopen.mem_nhds (show 2 * ρ / 3 < dist q (u₀, t₀) by linarith [not_lt.1 hq])
      refine hlin.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hev] with x hx
      have hbx : b x = 0 := b.zero_of_le_dist hx.le
      simp only [hΦ, hbx, zero_mul, zero_add, sub_zero, one_mul]
  have hone : ∀ u t, |u - u₀| < ρ / 3 → |t - t₀| < ρ / 3 → b (u, t) = 1 ∧ (u, t) ∈ N := by
    intro u t hu ht
    have hdist : dist ((u, t) : ℝ × ℝ) (u₀, t₀) < ρ / 3 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hu ht
    exact ⟨b.one_of_mem_closedBall (Metric.mem_closedBall.2 hdist.le),
      hball (Metric.mem_ball.2 (hdist.trans (by linarith)))⟩
  have hΦG : ∀ u t, |u - u₀| < ρ / 3 → |t - t₀| < ρ / 3 → Φ (u, t) = G (u, t) := by
    intro u t hu ht
    simp only [hΦ, (hone u t hu ht).1, one_mul, sub_self, zero_mul, add_zero]
  have hΦ0 : Φ (u₀, t₀) = 0 := by
    rw [hΦG u₀ t₀ (by simpa using (by positivity : 0 < ρ / 3))
      (by simpa using (by positivity : 0 < ρ / 3)), hz]
  have hΦd : deriv (fun t => Φ (u₀, t)) t₀ ≠ 0 := by
    have hev : (fun t => Φ (u₀, t)) =ᶠ[𝓝 t₀] fun t => G (u₀, t) := by
      have hop : IsOpen {t : ℝ | |t - t₀| < ρ / 3} :=
        isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
      filter_upwards [hop.mem_nhds (show |t₀ - t₀| < ρ / 3 by simpa using (by positivity : 0 < ρ / 3))]
        with t ht
      exact hΦG u₀ t (by simpa using (by positivity : 0 < ρ / 3)) ht
    rw [(hder.congr_of_eventuallyEq hev).deriv]
    exact hd
  obtain ⟨ψ, ε, δ, hε, hδ, hδle, hψ, hψ0, hsol⟩ :=
    ParametricMorse.exists_contDiff_implicit hΦc (p₀ := u₀) (y₀ := t₀) hΦ0 hΦd
      (δ₀ := min δ₀ (ρ / 3)) (lt_min hδ₀ (by positivity))
  refine ⟨ψ, min ε (ρ / 3), δ, lt_min hε (by positivity), hδ, hδle.trans (min_le_left _ _), hψ,
    hψ0, fun u hu => ?_⟩
  have hu1 : dist u u₀ < ε := by
    rw [Real.dist_eq]
    exact hu.trans_le (min_le_left _ _)
  have hu2 : |u - u₀| < ρ / 3 := hu.trans_le (min_le_right _ _)
  obtain ⟨h1, h2, h3⟩ := hsol u hu1
  have hδρ : δ ≤ ρ / 3 := hδle.trans (min_le_right _ _)
  refine ⟨h1, fun t ht => ⟨(hone u t hu2 (ht.trans_le hδρ)).2, ?_, ?_⟩⟩
  · intro hG0
    exact h3 t ht (by rw [hΦG u t hu2 (ht.trans_le hδρ), hG0])
  · rintro rfl
    rw [← hΦG u (ψ u) hu2 (h1.trans_le hδρ)]
    exact h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A transversal crossing is isolated: a continuous curve which crosses the set `c` transversally
at the time `t` does not meet `c` at the other times near `t`. -/
theorem IsTransverseAtB.eventually_notMem_nhdsNE {c : Set S} {γ : ℝ → S} {t : ℝ}
    (h : IsTransverseAtB I c γ t) (hγ : ContinuousAt γ t) : ∀ᶠ t' in 𝓝[≠] t, γ t' ∉ c := by
  obtain ⟨U, hU, φ, -, hcU, d, hd, hder⟩ := h
  have h1 : ∀ᶠ t' in 𝓝[≠] t, γ t' ∈ U := (hγ.eventually_mem hU).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t' in 𝓝[≠] t, (φ ∘ γ) t' ≠ 0 := hder.eventually_ne hd
  filter_upwards [h1, h2] with t' ht1 ht2 hc
  have h3 : γ t' ∈ {z ∈ U | φ z = 0} := hcU ▸ ⟨hc, ht1⟩
  exact ht2 h3.2

/-- **The crossing parameters of a family of curves.**  Let `γ u`, `u` real, be a smooth family of
curves of the surface `S` on `[0, 1]`, and `W` a closed set.  If the curve `γ u₀` does not start
or end on `W` and crosses `W` transversally wherever it meets it, then for the times `u` near
`u₀` the parameters at which `γ u` meets `W` are the values at `u` of finitely many smooth
functions, which are strictly increasing in their index and take values in the open interval. -/
theorem exists_crossingParams {γ : ℝ → ℝ → S} {W : Set S} (hW : IsClosed W)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => γ q.1 q.2) (univ ×ˢ Icc (0 : ℝ) 1))
    {u₀ : ℝ} (h0 : γ u₀ 0 ∉ W) (h1 : γ u₀ 1 ∉ W)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, γ u₀ t ∈ W → IsTransverseAtB I W (γ u₀) t) :
    ∃ ε > 0, ∃ (r : ℕ) (τ : Fin r → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (τ i)) ∧
      ∀ u, |u - u₀| < ε → StrictMono (fun i => τ i u) ∧ (∀ i, τ i u ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (γ u t ∈ W ↔ ∃ i, t = τ i u) := by
  classical
  set Γ : ℝ × ℝ → S := fun q => γ q.1 q.2 with hΓ
  have hΓc : ContinuousOn Γ (univ ×ˢ Icc (0 : ℝ) 1) := hγ.continuousOn
  have hopenD : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
  have hsubD : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono subset_rfl Ioo_subset_Icc_self
  -- the curve at the time `u₀`
  have hγ₀ : ContinuousOn (γ u₀) (Icc (0 : ℝ) 1) := by
    have h : ContinuousOn (fun t : ℝ => Γ (u₀, t)) (Icc (0 : ℝ) 1) :=
      hΓc.comp (by fun_prop) fun t ht => ⟨mem_univ _, ht⟩
    exact h
  -- the crossing parameters at the time `u₀`
  set Z : Set ℝ := Icc (0 : ℝ) 1 ∩ γ u₀ ⁻¹' W with hZ
  have hZcl : IsClosed Z := hγ₀.preimage_isClosed_of_isClosed isClosed_Icc hW
  have hZint : ∀ t ∈ Z, t ∈ Ioo (0 : ℝ) 1 := by
    rintro t ⟨⟨ht0, ht1⟩, htW⟩
    refine ⟨lt_of_le_of_ne ht0 ?_, lt_of_le_of_ne ht1 ?_⟩
    · rintro rfl
      exact h0 htW
    · rintro rfl
      exact h1 htW
  have hZfin : Z.Finite := by
    have hdisc : IsDiscrete Z := by
      rw [isDiscrete_iff_nhdsNE]
      intro t ht
      rw [Filter.inf_principal_eq_bot]
      have hcont : ContinuousAt (γ u₀) t :=
        hγ₀.continuousAt (Icc_mem_nhds (hZint t ht).1 (hZint t ht).2)
      filter_upwards [(htr t ht.1 ht.2).eventually_notMem_nhdsNE hcont] with t' ht' hZ'
      exact ht' hZ'.2
    exact (isCompact_Icc.of_isClosed_subset hZcl inter_subset_left).finite hdisc
  -- the crossings at the time `u₀` in increasing order
  set r : ℕ := hZfin.toFinset.card with hr
  set e : Fin r ↪o ℝ := hZfin.toFinset.orderEmbOfFin rfl with he
  have heZ : ∀ i, e i ∈ Z := fun i =>
    hZfin.mem_toFinset.1 (Finset.orderEmbOfFin_mem hZfin.toFinset rfl i)
  have hZe : ∀ t ∈ Z, ∃ i, e i = t := by
    intro t ht
    have h : t ∈ Set.range (hZfin.toFinset.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hZfin.mem_toFinset.2 ht
    exact h
  -- a common bound for the sizes of the boxes
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := Finite.exists_pos_forall_le
    (f := fun p : Fin r × Fin r => if p.1 < p.2 then (e p.2 - e p.1) / 2 else 1) (fun p => by
      by_cases hp : p.1 < p.2
      · simp only [hp, if_true]
        have := e.strictMono hp
        linarith
      · simp only [hp, if_false]
        exact one_pos)
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := Finite.exists_pos_forall_le
    (f := fun i : Fin r => min (e i) (1 - e i)) (fun i =>
      lt_min (hZint _ (heZ i)).1 (sub_pos.2 (hZint _ (heZ i)).2))
  set δs : ℝ := min δ₁ δ₂ with hδs
  have hδs0 : 0 < δs := lt_min hδ₁ hδ₂
  have hgap : ∀ i i' : Fin r, i < i' → e i + 2 * δs ≤ e i' := by
    intro i i' hii
    have h := hδ₁le (i, i')
    simp only [hii, if_true] at h
    have := min_le_left δ₁ δ₂
    linarith
  have hin : ∀ i : Fin r, δs ≤ e i ∧ e i + δs ≤ 1 := by
    intro i
    have h := hδ₂le i
    have h' := min_le_right δ₁ δ₂
    have h1 := min_le_left (e i) (1 - e i)
    have h2 := min_le_right (e i) (1 - e i)
    exact ⟨by linarith, by linarith⟩
  -- the local solutions
  have hloc : ∀ i : Fin r, ∃ (τ : ℝ → ℝ) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧ δ ≤ δs ∧ ContDiff ℝ ∞ τ ∧
      ∀ u, |u - u₀| < ε → |τ u - e i| < δ ∧
        ∀ t, |t - e i| < δ → (γ u t ∈ W ↔ t = τ u) := by
    intro i
    obtain ⟨U, hU, φ, hφ, hcU, d, hd, hder⟩ := htr (e i) (heZ i).1 (heZ i).2
    set U' : Set S := interior U with hU'
    have hU'mem : γ u₀ (e i) ∈ U' := mem_interior_iff_mem_nhds.2 hU
    have hcU' : ∀ z ∈ U', (z ∈ W ↔ φ z = 0) := by
      intro z hz
      have hzU : z ∈ U := interior_subset hz
      constructor
      · intro hzW
        have h3 : z ∈ {z ∈ U | φ z = 0} := hcU ▸ ⟨hzW, hzU⟩
        exact h3.2
      · intro hz0
        have h3 : z ∈ W ∩ U := hcU ▸ (⟨hzU, hz0⟩ : z ∈ {z ∈ U | φ z = 0})
        exact h3.1
    set N : Set (ℝ × ℝ) := (univ ×ˢ Ioo (0 : ℝ) 1) ∩ Γ ⁻¹' U' with hN
    have hNo : IsOpen N := (hΓc.mono hsubD).isOpen_inter_preimage hopenD isOpen_interior
    have hGc : ContDiffOn ℝ ∞ (fun q => φ (Γ q)) N := by
      have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (φ ∘ Γ) N :=
        (hφ.mono interior_subset).comp (hγ.mono (inter_subset_left.trans hsubD))
          inter_subset_right
      exact contMDiffOn_iff_contDiffOn.1 h
    have hmem : (u₀, e i) ∈ N := ⟨⟨mem_univ _, hZint _ (heZ i)⟩, hU'mem⟩
    have hz : φ (Γ (u₀, e i)) = 0 := (hcU' _ hU'mem).1 (heZ i).2
    obtain ⟨τ, ε, δ, hε, hδ, hδle, hτ, -, hsol⟩ :=
      exists_contDiff_implicit_of_contDiffOn hNo hGc hmem hz hd hder hδs0
    refine ⟨τ, ε, δ, hε, hδ, hδle, hτ, fun u hu => ⟨(hsol u hu).1, fun t ht => ?_⟩⟩
    obtain ⟨hmemN, hiff⟩ := (hsol u hu).2 t ht
    exact (hcU' _ hmemN.2).trans hiff
  choose τ εi δi hεi hδi hδile hτ hsol using hloc
  -- away from the boxes the curves near `u₀` do not meet `W`
  set C : Set ℝ := Icc (0 : ℝ) 1 ∩ ⋂ i, {t | δi i ≤ |t - e i|} with hC
  have hCcomp : IsCompact C := by
    refine isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_iInter fun i => ?_))
      inter_subset_left
    exact isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)
  have hCW : ∀ t ∈ C, γ u₀ t ∉ W := by
    rintro t ⟨ht, htC⟩ htW
    obtain ⟨i, rfl⟩ := hZe t ⟨ht, htW⟩
    have h := mem_iInter.1 htC i
    simp only [mem_ofPred_eq, sub_self, abs_zero] at h
    exact absurd (hδi i) (not_lt.2 h)
  have htube : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ C, (u, t) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 → Γ (u, t) ∉ W := by
    refine hCcomp.eventually_forall_of_forall_eventually fun t ht => ?_
    have hcw : ContinuousWithinAt Γ (univ ×ˢ Icc (0 : ℝ) 1) (u₀, t) := hΓc _ ⟨mem_univ _, ht.1⟩
    have h := hcw (hW.isOpen_compl.mem_nhds (hCW t ht))
    exact eventually_nhdsWithin_iff.1 h
  obtain ⟨ε', hε', htube'⟩ := Metric.eventually_nhds_iff.1 htube
  obtain ⟨ε₁, hε₁, hε₁le⟩ := Finite.exists_pos_forall_le hεi
  refine ⟨min ε' ε₁, lt_min hε' hε₁, r, τ, hτ, fun u hu => ?_⟩
  have hui : ∀ i, |u - u₀| < εi i := fun i =>
    (hu.trans_le (min_le_right _ _)).trans_le (hε₁le i)
  have hu' : dist u u₀ < ε' := by
    rw [Real.dist_eq]
    exact hu.trans_le (min_le_left _ _)
  have hτi : ∀ i, |τ i u - e i| < δs := fun i => ((hsol i u (hui i)).1).trans_le (hδile i)
  refine ⟨fun i i' hii => ?_, fun i => ?_, fun t ht => ⟨fun htW => ?_, ?_⟩⟩
  · have h1 := abs_lt.1 (hτi i)
    have h2 := abs_lt.1 (hτi i')
    have h3 := hgap i i' hii
    show τ i u < τ i' u
    linarith
  · have h1 := abs_lt.1 (hτi i)
    have h2 := hin i
    exact ⟨by linarith, by linarith⟩
  · by_cases hbox : ∃ i, |t - e i| < δi i
    · obtain ⟨i, hi⟩ := hbox
      exact ⟨i, ((hsol i u (hui i)).2 t hi).1 htW⟩
    · exfalso
      have htC : t ∈ C := by
        refine ⟨ht, mem_iInter.2 fun i => ?_⟩
        exact not_lt.1 fun h => hbox ⟨i, h⟩
      exact htube' hu' t htC ⟨mem_univ _, ht⟩ htW
  · rintro ⟨i, rfl⟩
    exact ((hsol i u (hui i)).2 (τ i u) (hsol i u (hui i)).1).2 rfl

end Skein
