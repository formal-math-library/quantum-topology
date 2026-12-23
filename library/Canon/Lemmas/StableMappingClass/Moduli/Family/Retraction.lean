/-
Smooth retractions of a family of curves to one of its fibres.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibreFunctions
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Retractions to a fibre

Near the fibre at the centre of a disc atlas, the surface mapped onto this fibre is a smooth
retract of the total space, the sections going to their values at the centre: the coordinates of
the discs are averaged in a Euclidean space into which the fibre embeds, and projected back.

## Main results

* `StableMappingClass.Moduli.exists_smooth_retraction_real`
* `StableMappingClass.Moduli.DiscAtlas.IsFibre.exists_retraction`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A compact Riemann surface is a smooth retract of an open subset of a Euclidean space. -/
theorem exists_smooth_retraction_real {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [ChartedSpace ℂ X] [RiemannSurface X] :
    ∃ (N : ℕ) (ι : X → EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin N)))
      (r : EuclideanSpace ℝ (Fin N) → X), ContMDiff 𝓘(ℝ, ℂ) (𝓡 N) ∞ ι ∧ IsOpen U ∧
        ContMDiffOn (𝓡 N) 𝓘(ℝ, ℂ) ∞ r U ∧ (∀ x, ι x ∈ U) ∧ ∀ x, r (ι x) = x := by
  have hmem : ∀ x : X, chartAt ℂ x x ∈ planeCoords.source := fun _ => mem_univ _
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 X hmem
  let Φ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 X hmem
  obtain ⟨N, ι, U, r, hι, hU, hr, hιU, hrι⟩ :=
    Manifold.exists_smooth_retraction (n := 2) (M := Manifold.ModelChange planeCoords X hmem)
  exact ⟨N, ι ∘ Φ, U, Φ.symm ∘ r, hι.comp Φ.contMDiff, hU, Φ.symm.contMDiff.comp_contMDiffOn hr,
    fun x => hιU _, fun x => by simp [hrι]⟩

namespace DiscAtlas.IsFibre

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {E : Type*} [TopologicalSpace E] [T2Space E] [ChartedSpace V E] [IsManifold 𝓘(ℂ, V) ω E]
  {σ : Type*} {π : E → P} {s : σ → P → E} {b₀ : P} {ι : Type*} [Finite ι]
  {A : DiscAtlas V π s b₀ ι} {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [Nonempty X] [ChartedSpace ℂ X] [RiemannSurface X] {i : X → E} {q : σ → X}

/-- **A fibre is a smooth retract of its neighbourhood**, the sections going to their values. -/
theorem exists_retraction (hF : A.IsFibre i b₀ q) (hπ : Continuous π) :
    ∃ (W : Set E) (ρ : E → X), IsOpen W ∧ ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ ρ W ∧
      (∀ x, i x ∈ W ∧ ρ (i x) = x) ∧ ∀ j, ∀ᶠ b in 𝓝 b₀, ρ (s j b) = q j := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ P := Module.Finite.trans ℂ P
  choose ψ hψ hψs hψc hψt hψi using hF.exists_coordinate
  obtain ⟨N, e, U, r, he, hU, hr, heU, hre⟩ := exists_smooth_retraction_real (X := X)
  let bz : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hR := A.radius_pos
  let bh : ContDiffBump (0 : P) := ⟨A.radius / 4, A.radius / 2, by linarith, by linarith⟩
  have := FiniteDimensional.proper ℂ P
  let C : ι → Set E := fun α =>
    (A.chart α).symm '' (closedBall 0 (3 / 4) ×ˢ closedBall 0 (A.radius / 2))
  have hCt : closedBall (0 : ℂ) (3 / 4) ×ˢ closedBall (0 : P) (A.radius / 2) ⊆
      ball 0 1 ×ˢ ball 0 A.radius :=
    prod_mono (closedBall_subset_ball (by norm_num)) (closedBall_subset_ball (by linarith))
  have hC : ∀ α, IsClosed (C α) := fun α =>
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((A.chart α).symm.continuousOn.mono (hCt.trans (A.target_subset α)))).isClosed
  let χ : ι → E → ℝ := fun α y =>
    if y ∈ (A.chart α).source then bz (A.chart α y).1 * bh (A.chart α y).2 else 0
  have hχC : ∀ α, ∀ y ∉ C α, χ α y = 0 := fun α y hy => by
    by_cases hs : y ∈ (A.chart α).source
    · simp only [χ, if_pos hs]
      by_contra h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      refine hy ⟨A.chart α y, ⟨?_, ?_⟩, (A.chart α).left_inv hs⟩
      · exact not_not.1 fun hh => h1 (bz.zero_of_le_dist (le_of_not_ge fun h' => hh h'))
      · exact not_not.1 fun hh => h2 (bh.zero_of_le_dist (le_of_not_ge fun h' => hh h'))
    · simp only [χ, if_neg hs]
  let g : ι → ℂ → EuclideanSpace ℝ (Fin N) := fun α z => e ((ψ α).symm z)
  have hg : ∀ α, ContDiffOn ℝ ∞ (g α) (ball 0 1) := fun α => by
    rw [← contMDiffOn_iff_contDiffOn]
    exact he.comp_contMDiffOn (contMDiffOn_real_of_mdifferentiableOn isOpen_ball
      (((contMDiffOn_symm_of_mem_maximalAtlas (hψ α)).mono (hψt α)).mdifferentiableOn (by simp)))
  let T : E → EuclideanSpace ℝ (Fin N) := fun y => ∑ α, χ α y • g α (A.chart α y).1
  let D : E → ℝ := fun y => ∑ α, χ α y
  have hloc : ∀ α, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (χ α) ∧
      ContMDiff 𝓘(ℝ, V) (𝓡 N) ∞ fun y => χ α y • g α (A.chart α y).1 := by
    intro α
    let O := (A.chart α).source ∩ A.chart α ⁻¹' (ball 0 1 ×ˢ univ)
    have hO : IsOpen O := (A.chart α).continuousOn.isOpen_inter_preimage (A.chart α).open_source
      (isOpen_ball.prod isOpen_univ)
    have hc : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ × P) ∞ (A.chart α) O :=
      (contMDiffOn_real_of_mdifferentiableOn (A.chart α).open_source
        (A.mdifferentiableOn α)).mono inter_subset_left
    have h1 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun y => (A.chart α y).1) O :=
      contDiff_fst.contMDiff.comp_contMDiffOn hc
    have h2 : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, P) ∞ (fun y => (A.chart α y).2) O :=
      contDiff_snd.contMDiff.comp_contMDiffOn hc
    have hχO : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (χ α) O :=
      ((bz.contDiff.contMDiff.comp_contMDiffOn h1).smul
        (bh.contDiff.contMDiff.comp_contMDiffOn h2)).congr
          fun y hy => by simp [χ, hy.1, smul_eq_mul]
    have hgO : ContMDiffOn 𝓘(ℝ, V) (𝓡 N) ∞ (fun y => g α (A.chart α y).1) O :=
      (hg α).contMDiffOn.comp h1 fun y hy => hy.2.1
    have hCO : C α ⊆ O := by
      rintro _ ⟨p, hp, rfl⟩
      have ht := A.target_subset α (hCt hp)
      exact ⟨(A.chart α).map_target ht, by
        rw [mem_preimage, (A.chart α).right_inv ht]; exact ⟨(hCt hp).1, mem_univ _⟩⟩
    have key : ∀ {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : E → M},
        ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, M) ∞ f O → (∀ y ∉ C α, f y = 0) →
          ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞ f := fun hf h0 y => by
      by_cases hy : y ∈ C α
      · exact hf.contMDiffAt (hO.mem_nhds (hCO hy))
      · exact contMDiffAt_const.congr_of_eventuallyEq
          (eventuallyEq_of_mem ((hC α).isOpen_compl.mem_nhds hy) fun z hz => h0 z hz)
    exact ⟨key hχO (hχC α), key (hχO.smul hgO) fun y hy => by simp [hχC α y hy]⟩
  have hT : ContMDiff 𝓘(ℝ, V) (𝓡 N) ∞ T := ContMDiff.sum fun α _ => (hloc α).2
  have hD : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ D := ContMDiff.sum fun α _ => (hloc α).1
  have hnn : ∀ α y, 0 ≤ χ α y := fun α y => by
    simp only [χ]
    split_ifs
    exacts [mul_nonneg bz.nonneg bh.nonneg, le_rfl]
  have hpos : ∀ y, π y ∈ closedBall b₀ (A.radius / 4) → 0 < D y := fun y hy => by
    obtain ⟨α, hα, hα'⟩ := A.cover y (closedBall_subset_ball (by linarith) hy)
    refine Finset.sum_pos' (fun β _ => hnn β y) ⟨α, Finset.mem_univ _, ?_⟩
    simp only [χ, if_pos hα]
    rw [bz.one_of_mem_closedBall (ball_subset_closedBall hα'), bh.one_of_mem_closedBall
      (by rw [A.snd_eq α y hα, mem_closedBall_zero_iff, ← dist_eq_norm]; exact hy)]
    norm_num
  let W₀ : Set E := π ⁻¹' ball b₀ (A.radius / 4)
  have hW₀ : IsOpen W₀ := isOpen_ball.preimage hπ
  let G : E → EuclideanSpace ℝ (Fin N) := fun y => (D y)⁻¹ • T y
  have hG : ContMDiffOn 𝓘(ℝ, V) (𝓡 N) ∞ G W₀ :=
    ((contDiffOn_inv ℝ).contMDiffOn.comp hD.contMDiffOn fun y hy =>
      (hpos y (ball_subset_closedBall hy)).ne').smul hT.contMDiffOn
  -- a common value of the discs is the value of the average
  have hval : ∀ y v, y ∈ W₀ → (∀ α, χ α y ≠ 0 → g α (A.chart α y).1 = v) → G y = v :=
    fun y v hy h => by
      change (D y)⁻¹ • T y = v
      have hTv : T y = D y • v := by
        simp only [T, D, Finset.sum_smul]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases h0 : χ α y = 0
        · rw [h0, zero_smul, zero_smul]
        · rw [h α h0]
      rw [hTv, inv_smul_smul₀ (hpos y (ball_subset_closedBall hy)).ne']
  have hiW : ∀ x, i x ∈ W₀ := fun x => by
    change π (i x) ∈ ball b₀ (A.radius / 4)
    rw [hF.proj]
    exact mem_ball_self (by linarith)
  have hGi : ∀ x, G (i x) = e x := fun x => hval _ _ (hiW x) fun α hα => by
    have hs : i x ∈ (A.chart α).source := by_contra fun h => hα (by simp [χ, h])
    simp only [g]
    rw [← hψc α x, (ψ α).left_inv (by rw [hψs]; exact hs)]
  refine ⟨W₀ ∩ G ⁻¹' U, r ∘ G, hG.continuousOn.isOpen_inter_preimage hW₀ hU,
    hr.comp (hG.mono inter_subset_left) fun y hy => hy.2,
    fun x => ⟨⟨hiW x, by rw [mem_preimage, hGi]; exact heU x⟩, by simp [hGi, hre]⟩, fun j => ?_⟩
  filter_upwards [ball_mem_nhds b₀ (show 0 < A.radius / 4 by linarith)] with b hb
  have hbA : b ∈ ball b₀ A.radius := ball_subset_ball (by linarith) hb
  obtain ⟨α₀, hα₀⟩ := A.exists_pole j
  obtain ⟨hs₀, hc₀⟩ := A.centre_mem α₀ j hα₀ b hbA
  have hy : s j b ∈ W₀ := by
    have h := A.snd_eq α₀ _ hs₀
    rw [hc₀] at h
    change π (s j b) ∈ ball b₀ (A.radius / 4)
    rwa [← sub_left_injective h]
  change r (G (s j b)) = q j
  rw [hval _ (e (q j)) hy fun α hα => ?_, hre]
  have hs : s j b ∈ (A.chart α).source := by_contra fun h => hα (by simp [χ, h])
  have hp : A.pole α = some j := by_contra fun h => A.avoid α j h b hbA hs
  have h0 : (ψ α) (q j) = 0 := by
    rw [hψc, hF.apply_pole, (A.centre_mem α j hp b₀ (mem_ball_self hR)).2]
  simp only [g]
  rw [(A.centre_mem α j hp b hbA).2]
  change e ((ψ α).symm 0) = e (q j)
  rw [← h0, (ψ α).left_inv (by
    rw [hψs, mem_preimage, hF.apply_pole]; exact (A.centre_mem α j hp b₀ (mem_ball_self hR)).1)]

end DiscAtlas.IsFibre

end StableMappingClass.Moduli
