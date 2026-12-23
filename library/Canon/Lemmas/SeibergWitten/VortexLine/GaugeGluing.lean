/-
Gauge transformations that are given in tubes and turn a spinor into a given direction elsewhere.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Phase
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields

/-!
# Gauge transformations from tubes

Let gauge transformations be given in tubes about closed orbits, such that they turn the main part
`α` of a spinor into a positive multiple of a unit spinor `φ` near the boundaries of the tubes. Then
there is a gauge transformation of the three-manifold with this property off the tubes that agrees
with the given ones.

## Main results

* `SeibergWitten.VortexLine.exists_mem_gaugeGroup`: this statement.
-/

open Complex Set Manifold MonopoleFloer SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The points of a tube at distance at most `d` from the orbit form a closed set. -/
theorem LinearTube.isClosed_image [T2Space Y] {T : LinearTube e} {d : ℝ} (hd : d < T.radius) :
    IsClosed (T '' {p | ‖p.2‖ ≤ d}) := by
  have h : T '' {p | ‖p.2‖ ≤ d} = T '' Icc 0 T.period ×ˢ Metric.closedBall 0 d := by
    refine Subset.antisymm ?_ (image_mono fun p hp => mem_closedBall_zero_iff.1 hp.2)
    rintro _ ⟨p, hp : ‖p.2‖ ≤ d, rfl⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico T.period_pos p.1 0
    refine ⟨(p.1 + k • T.period, p.2), ⟨⟨hk.1, by simpa using hk.2.le⟩, by simpa using hp⟩, ?_⟩
    exact (T.eq_iff (p.1 + k • T.period, p.2) p (hp.trans_lt hd) (hp.trans_lt hd)).2
      ⟨rfl, -k, by simp⟩
  rw [h]
  exact ((isCompact_Icc.prod (isCompact_closedBall 0 d)).image_of_continuousOn
    (T.contMDiffOn.continuousOn.mono fun p hp =>
      (mem_closedBall_zero_iff.1 hp.2).trans_lt hd)).isClosed

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}

/-- **A gauge transformation that turns a spinor into a given direction** off closed orbits, and is
given in tubes about them. -/
theorem exists_mem_gaugeGroup [T2Space Y] {ι : Type*} [Finite ι] {T : ι → LinearTube e}
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {α φ : Y → ℍ[ℝ]}
    (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ α)
    (hα1 : ∀ y, imQ (v y) * α y = α y * imQ (direction he u y)) {S : Set Y}
    (hφ : ∀ y ∉ S, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ y)
    (hφ1 : ∀ y ∉ S, imQ (v y) * φ y = φ y * imQ (direction he u y) ∧ ‖φ y‖ = 1)
    {η : ι → ℝ} (hη : ∀ i, 0 < η i ∧ 2 * η i ≤ (T i).radius)
    (hS : ∀ y, (∀ i, y ∉ (T i).image (η i)) → y ∉ S ∧ α y ≠ 0)
    {c : ι → ℝ × ℂ → ℂ} (hc : ∀ i, ContDiffOn ℝ ∞ (c i) {p | ‖p.2‖ < 2 * η i})
    (hcl : ∀ i t z, c i (t + (T i).period, z) = c i (t, z))
    (hc1 : ∀ i p, ‖p.2‖ < 2 * η i → ‖c i p‖ = 1)
    (hcα : ∀ i p, η i ≤ ‖p.2‖ → ‖p.2‖ < 2 * η i →
      spinorSMul (direction he u (T i p)) (c i p) (α (T i p)) = ‖α (T i p)‖ • φ (T i p)) :
    ∃ γ ∈ gaugeGroup Y, (∀ i p, ‖p.2‖ < 2 * η i → γ (T i p) = c i p) ∧
      ∀ y, (∀ i, y ∉ (T i).image (η i)) →
        spinorSMul (direction he u y) (γ y) (α y) = ‖α y‖ • φ y := by
  have h1 (y : Y) : ∃ z : ℂ, ‖z‖ = 1 ∧ (∀ i p, ‖p.2‖ < 2 * η i → T i p = y → z = c i p) ∧
      ((∀ i, y ∉ (T i).image (η i)) →
        spinorSMul (direction he u y) z (α y) = ‖α y‖ • φ y) := by
    by_cases hy : ∃ i p, ‖p.2‖ < 2 * η i ∧ T i p = y
    · obtain ⟨i, p, hp, rfl⟩ := hy
      refine ⟨c i p, hc1 i p hp, fun j p' hp' h => ?_, fun h => hcα i p (not_lt.1 fun hp' =>
        h i ⟨p, hp', rfl⟩) hp⟩
      obtain rfl : j = i := by
        by_contra hij
        exact disjoint_left.1 (hd hij) ⟨p', hp'.trans_le (hη j).2, h⟩
          ⟨p, hp.trans_le (hη i).2, rfl⟩
      obtain ⟨h2, k, h3⟩ := ((T j).eq_iff _ _ (hp'.trans_le (hη j).2) (hp.trans_le (hη j).2)).1 h
      have h4 : Function.Periodic (fun t => c j (t, p'.2)) (T j).period := fun t => hcl j t p'.2
      have h5 := h4.int_mul k p'.1
      simp only [← h3, h2] at h5
      rw [← Prod.mk.eta (p := p'), h2]
      exact h5
    · have hy' (i) : y ∉ (T i).image (η i) := fun ⟨p, hp, h⟩ =>
        hy ⟨i, p, hp.trans (by linarith [(hη i).1]), h⟩
      obtain ⟨h2, h3⟩ := hS y hy'
      obtain ⟨h4, h5⟩ := hφ1 y h2
      have h6 := norm_spinorQuotient (hn y) h4 (hα1 y) h5
      have h7 : ‖α y‖ ≠ 0 := norm_ne_zero_iff.2 h3
      refine ⟨‖α y‖ / spinorQuotient (direction he u y) (φ y) (α y), ?_,
        fun i p hp h => absurd ⟨i, p, hp, h⟩ hy, fun _ => ?_⟩
      · rw [norm_div, h6, norm_real, norm_norm, div_self h7]
      · rw [spinorSMul_eq_iff (hn y) h4 (hα1 y) h5, div_mul_cancel₀]
        rw [← norm_ne_zero_iff, h6]
        exact h7
  choose γ hγ1 hγ2 hγ3 using h1
  refine ⟨γ, ⟨fun y => ?_, hγ1⟩, fun i p hp => hγ2 _ i p hp rfl, hγ3⟩
  by_cases hy : ∃ i p, ‖p.2‖ < 2 * η i ∧ T i p = y
  · obtain ⟨i, p, hp, rfl⟩ := hy
    have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 p, ‖p.2‖ < 2 * η i :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp
    refine LinearTube.contMDiffAt_of_comp he (hp.trans_le (hη i).2)
      (((hc i).contDiffAt h1).congr_of_eventuallyEq ?_)
    filter_upwards [h1] with p hp using hγ2 _ i p hp rfl
  · have h1 : ∀ᶠ y' in 𝓝 y, ∀ i, y' ∉ (T i).image (η i) := by
      refine Filter.eventually_all.2 fun i => ?_
      have h2 := (LinearTube.isClosed_image (T := T i) (d := η i)
        (by linarith [(hη i).1, (hη i).2])).isOpen_compl.mem_nhds (x := y) fun ⟨p, hp, h⟩ =>
          hy ⟨i, p, lt_of_le_of_lt hp (by linarith [(hη i).1]), h⟩
      filter_upwards [h2] with y' hy' ⟨p, hp, h⟩ using hy' ⟨p, (show ‖p.2‖ < η i from hp).le, h⟩
    obtain ⟨h2, h3⟩ := hS y h1.self_of_nhds
    have h4 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞
        (fun y => spinorQuotient (direction he u y) (φ y) (α y)) y := by
      have hI {a b : Y → ℍ[ℝ]} (ha : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a y)
          (hb : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b y) :
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => ⟪a y, b y⟫) y :=
        ((innerSL ℝ).contMDiff.contMDiffAt.comp y ha).clm_apply hb
      have hN : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => φ y * imQ (direction he u y)) y :=
        ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.contMDiffAt.comp y (hφ y h2)).clm_apply
          (imQCLM.contMDiff.comp hdir).contMDiffAt
      have h5 := (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contMDiff.contMDiffAt.comp y
        ((hI (hφ y h2) hα.contMDiffAt).prodMk_space
          ((-ContinuousLinearMap.id ℝ ℝ).contMDiff.contMDiffAt.comp y (hI hN hα.contMDiffAt)))
      refine h5.congr_of_eventuallyEq (.of_forall fun y => ?_)
      apply Complex.ext <;> simp [spinorQuotient]
    have h5 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => (‖α y‖ : ℂ)) y :=
      (ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ h3)).contMDiffAt.comp y
        hα.contMDiffAt
    have h6 : spinorQuotient (direction he u y) (φ y) (α y) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_spinorQuotient (hn y) (hφ1 y h2).1 (hα1 y) (hφ1 y h2).2]
      exact norm_ne_zero_iff.2 h3
    refine (((contDiffAt_fst (𝕜 := ℝ)).mul (contDiffAt_snd.inv h6)).contMDiffAt.comp y
      (h5.prodMk_space h4)).congr_of_eventuallyEq ?_
    filter_upwards [h1] with y' hy'
    obtain ⟨h7, h8⟩ := hS y' hy'
    obtain ⟨h9, h10⟩ := hφ1 y' h7
    refine (eq_mul_inv_iff_mul_eq₀ ?_).2
      ((spinorSMul_eq_iff (hn y') h9 (hα1 y') h10).1 (hγ3 y' hy'))
    rw [← norm_ne_zero_iff, norm_spinorQuotient (hn y') h9 (hα1 y') h10]
    exact norm_ne_zero_iff.2 h8

end SeibergWitten.VortexLine
