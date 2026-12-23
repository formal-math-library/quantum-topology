/-
Gauge transformations along a path tapered to one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatMatch
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Tapered gauge transformations

A gauge transformation between two families of connections on an open set, given along a path of
parameters which ends where it is `1`, extends from a closed part of the set to the manifold,
smoothly in the parameters and equal to `1` off a compact part of the set: away from the closed
part the parameter runs on, smoothed, to the end of the path.

* `FarTopology.InstantonClosed.Casson.exists_taperedGauge`: the extension.
* `FarTopology.InstantonClosed.Casson.contMDiffOn_gaugeTransform_family`: the transformed family.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  (e : OrientedFrame o) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The transforms of a smooth family by a smooth family of unit maps are a smooth family. -/
theorem contMDiffOn_gaugeTransform_family {O : Set W} (hO : IsOpen O) {f : W × M → ℍ[ℝ]}
    (hf : ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ f (O ×ˢ univ))
    (hn : ∀ p ∈ O ×ˢ (univ : Set M), ‖f p‖ = 1) {B : W → Form M}
    (hB : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => B p.1 a p.2)
    (a : Fin 3) :
    ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : W × M => gaugeTransform e (fun y => f (p.1, y)) (B p.1) a p.2) (O ×ˢ univ) := by
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hm : ContDiff ℝ ∞ fun p : ℍ[ℝ] × ℍ[ℝ] => p.1 * p.2 := contDiff_mul
  have h1 := (ContDiff.contMDiff hm).comp_contMDiffOn
    (((ContDiff.contMDiff hm).comp_contMDiffOn ((L.contMDiff.comp_contMDiffOn hf).prodMk_space
      ((hB a).contMDiffOn))).prodMk_space hf)
  refine (h1.add (contMDiffOn_gaugeTransform_zero_family e (hO.prod isOpen_univ) hf hn a)).congr
    fun p hp => ?_
  have hinv : (f p)⁻¹ = L (f p) := by
    rw [hL]
    exact inv_eq_of_mul_eq_one_right (by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn p hp]
      simp)
  simp [gaugeTransform, hinv]

/-- **The tapered gauge.**  If along the path `w` the families `B` and `A` are joined on the open
set `N` by gauge transformations with value `1` at `x₀`, and are trivial at the end, there is a
smooth family of gauge transformations of the manifold, over an open set about the path, equal to
them on `K₀` and to `1` at the end. -/
theorem exists_taperedGauge [CompactSpace M] {N : Set M} (hN : IsOpen N) (hNc : IsPreconnected N)
    {K : Set M} (hK : IsCompact K) (hKN : K ⊆ N) {x₀ : M} (hx₀ : x₀ ∈ N) {K₁ : Set M}
    (hK₁ : IsClosed K₁) {L₁ : Set M} (hL₁ : IsOpen L₁) (hL₁K : L₁ ⊆ K₁) {L₂ : Set M}
    (hL₂ : IsOpen L₂) (hK₁L : K₁ ⊆ L₂) (hL₂K : L₂ ⊆ K) {K₀ : Set M} (hK₀ : IsClosed K₀)
    (hK₀L : K₀ ⊆ L₁) {A B : W → Form M}
    (hA : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => A p.1 a p.2)
    (hA' : ∀ w, IsConnection (A w))
    (hB : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => B p.1 a p.2)
    (hB' : ∀ w, IsConnection (B w)) {w : ℝ → W} (hw : Continuous w) (π : W →L[ℝ] ℝ)
    (hπ : ∀ t ∈ Icc (0 : ℝ) 1, π (w t) = t) (hAend : A (w 1) = 0) (hBend : B (w 1) = 0)
    (hmatch : ∀ t ∈ Icc (0 : ℝ) 1, ∃ h, IsMatchOn e N (B (w t)) (A (w t)) h ∧ h x₀ = 1) :
    ∃ (O : Set W) (f : W × M → ℍ[ℝ]), IsOpen O ∧ (∀ t ∈ Icc (0 : ℝ) 1, w t ∈ O) ∧
      ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ f (O ×ˢ univ) ∧
      (∀ p ∈ O ×ˢ (univ : Set M), ‖f p‖ = 1) ∧ (∀ x, f (w 1, x) = 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ interior K₀,
        (∀ h, IsMatchOn e N (B (w t)) (A (w t)) h → h x₀ = 1 → f (w t, x) = h x) ∧
          ∀ a, A (w t) a x = gaugeTransform e (fun y => f (w t, y)) (B (w t)) a x := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨H, N', hN', hKN', hN'N, hH, hHh⟩ := exists_smoothMatch e hN hNc hK hKN hx₀ hB hB' hA hA'
    (c := fun _ => (1 : ℍ[ℝ])) contDiff_const
  have hone : IsMatchOn e N (B (w 1)) (A (w 1)) fun _ => 1 :=
    ⟨contMDiffOn_const, fun _ _ => norm_one, fun x _ a => by
      simp [hAend, hBend, gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]⟩
  -- the transformations do not vanish near the path
  have hZ : IsOpen {p : W × M | H p ≠ 0} := isOpen_ne.preimage hH.continuous
  have hcomp : IsCompact (w '' Icc 0 1) := isCompact_Icc.image hw
  obtain ⟨P, Q, hP, -, hwP, hKQ, hPQ⟩ := generalized_tube_lemma hcomp hK hZ (by
    rintro ⟨v, x⟩ ⟨⟨t, ht, rfl⟩, hx⟩
    obtain ⟨h, hh, h0⟩ := hmatch t ht
    show H (w t, x) ≠ 0
    rw [hHh _ h hh h0 x (hKN' hx)]
    intro h0'
    simpa [h0'] using hh.2.1 x (hKN hx))
  obtain ⟨δ, hδ, hδP⟩ := hcomp.exists_thickening_subset_open hP hwP
  -- the path, smoothed
  obtain ⟨g, hg, hgw, -⟩ := hw.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => δ / 3)
    continuous_const fun _ => by positivity
  set ŵ : ℝ → W := fun t => g t + (w 1 - g 1)
  have hŵ : ContDiff ℝ ∞ ŵ := hg.add contDiff_const
  have hŵd : ∀ t, dist (ŵ t) (w t) < δ := fun t => by
    have h1 := hgw t
    have h2 := hgw 1
    rw [dist_eq_norm] at h1 h2 ⊢
    calc ‖ŵ t - w t‖ = ‖(g t - w t) - (g 1 - w 1)‖ := by congr 1; simp only [ŵ]; abel
      _ ≤ ‖g t - w t‖ + ‖g 1 - w 1‖ := norm_sub_le _ _
      _ < δ := by linarith
  obtain ⟨χ₁, h₁0, h₁1, h₁I⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    (𝓡 3) hK₀ hL₁.isClosed_compl (disjoint_compl_right.mono_left hK₀L)
  obtain ⟨χ₂, h₂0, h₂1, h₂I⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    (𝓡 3) hK₁ hL₂.isClosed_compl (disjoint_compl_right.mono_left hK₁L)
  set V : W × M → W := fun p =>
    (1 - χ₁ p.2) • p.1 + χ₁ p.2 • ŵ (π p.1 + χ₂ p.2 * (1 - π p.1))
  have hV : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, W) ∞ V := by
    have e1 : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : W × M => χ₁ p.2 :=
      χ₁.contMDiff.comp contMDiff_snd
    have e2 : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : W × M => χ₂ p.2 :=
      χ₂.contMDiff.comp contMDiff_snd
    have e0 : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : W × M => π p.1 :=
      π.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.sub e1).smul contMDiff_fst).add
      (e1.smul (hŵ.contMDiff.comp (e0.add (e2.mul (contMDiff_const.sub e0)))))
  -- off `K` the parameter is the end of the path, where the transformation is `1`
  have hout : ∀ v, ∀ x, x ∉ L₂ → V (v, x) = w 1 := fun v x hx => by
    have hx₁ : x ∈ L₁ᶜ := fun h => hx (hK₁L (hL₁K h))
    simp [V, h₁1.self_of_nhdsSet x hx₁, h₂1.self_of_nhdsSet x hx, ŵ]
  have hend : ∀ x, V (w 1, x) = w 1 := fun x => by
    simp [V, hπ 1 (right_mem_Icc.2 zero_le_one), ŵ]
    module
  have hH1 : ∀ x ∈ N', H (w 1, x) = 1 := fun x hx => hHh _ _ hone rfl x hx
  set Φ : W × M → ℍ[ℝ] := fun p => if p.2 ∈ K then H (V p, p.2) else 1
  have hΦsm : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ := by
    rintro ⟨v, x⟩
    by_cases hx : x ∈ N'
    · refine ((hH.comp (hV.prodMk contMDiff_snd)) (v, x)).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (v, x)) (hN'.mem_nhds hx)] with p hp
      by_cases hpK : p.2 ∈ K
      · simp [Φ, hpK]
      · simp [Φ, hpK, hout p.1 p.2 fun h => hpK (hL₂K h), hH1 p.2 hp]
    · refine (contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (v, x))
        (hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hKN' h))] with p hp
      simp [Φ, show p.2 ∉ K from hp]
  set O : Set W := {v | ∀ x ∈ (univ : Set M), Φ (v, x) ≠ 0}
  have hO : IsOpen O := isOpen_iff_eventually.2 fun v hv =>
    isCompact_univ.eventually_forall_of_forall_eventually fun x hx =>
      hΦsm.continuous.continuousAt.eventually_ne (hv x hx)
  have hwO : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ O := fun t ht x _ => by
    by_cases hx : x ∈ K
    · simp only [Φ, if_pos hx]
      refine hPQ (a := (V (w t, x), x)) ⟨hδP (mem_thickening_iff.2 ?_), hKQ hx⟩
      by_cases h1 : x ∈ K₁
      · refine ⟨w t, mem_image_of_mem _ ht, ?_⟩
        have h2 : χ₂ x = 0 := h₂0.self_of_nhdsSet x h1
        simp only [V, h2, zero_mul, add_zero, hπ t ht, dist_eq_norm]
        rw [show (1 - χ₁ x) • w t + χ₁ x • ŵ t - w t = χ₁ x • (ŵ t - w t) by module, norm_smul,
          Real.norm_of_nonneg (h₁I x).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (h₁I x).2).trans_lt
          (by simpa [dist_eq_norm] using hŵd t)
      · have h1' : χ₁ x = 1 := h₁1.self_of_nhdsSet x fun h => h1 (hL₁K h)
        set r := t + χ₂ x * (1 - t)
        have hr : r ∈ Icc (0 : ℝ) 1 := by
          obtain ⟨a0, a1⟩ := h₂I x
          constructor <;> nlinarith [ht.1, ht.2]
        exact ⟨w r, mem_image_of_mem _ hr, by simpa [V, h1', hπ t ht, r] using hŵd r⟩
    · simp [Φ, hx]
  refine ⟨O, fun p => ‖Φ p‖⁻¹ • Φ p, hO, hwO, fun p hp => ?_, fun p hp => ?_, fun x => ?_,
    fun t ht x hx => ?_⟩
  · have h0 : Φ p ≠ 0 := hp.1 p.2 trivial
    have key : ContMDiffAt (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ) ∞ (fun p => ‖Φ p‖⁻¹) p := ?_
    exact (key.smul (hΦsm p)).contMDiffWithinAt
    exact (((contDiffAt_norm ℝ h0).contMDiffAt.comp p (hΦsm p)).inv₀ (norm_ne_zero_iff.2 h0))
  · have h0 : Φ p ≠ 0 := hp.1 p.2 trivial
    simp [norm_smul, h0]
  · by_cases hx : x ∈ K
    · simp [Φ, hx, hend, hH1 x (hKN' hx)]
    · simp [Φ, hx]
  · have hK₀K : K₀ ⊆ K := ((hK₀L.trans hL₁K).trans hK₁L).trans hL₂K
    have hxN := hKN (hK₀K (interior_subset hx))
    have hev : ∀ h, IsMatchOn e N (B (w t)) (A (w t)) h → h x₀ = 1 →
        (fun y => ‖Φ (w t, y)‖⁻¹ • Φ (w t, y)) =ᶠ[𝓝 x] h := fun h hh h0 => by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      have hy0 := interior_subset hy
      have hyK := hK₀K hy0
      have hV' : V (w t, y) = w t := by simp [V, h₁0.self_of_nhdsSet y hy0]
      simp [Φ, hyK, hV', hHh _ h hh h0 y (hKN' hyK), hh.2.1 y (hKN hyK)]
    refine ⟨fun h hh h0 => (hev h hh h0).self_of_nhds, fun a => ?_⟩
    obtain ⟨h, hh, h0⟩ := hmatch t ht
    rw [hh.2.2 x hxN a, gaugeTransform_congr_germ e (hev h hh h0) rfl]

end FarTopology.InstantonClosed.Casson
