import Canon.Other.Proofs.Lemmas.Analysis.ImplicitSolution
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Changes of parameter of regular curves on the unit interval

A continuous change of parameter between smooth curves on the unit interval is smooth where the
outer curve has non-zero velocity, also at the ends, and velocities change by its derivative.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity within a set of a reparametrised curve. -/
lemma mfderivWithin_curve_reparam {γ : ℝ → M} {u : ℝ → ℝ} {S T : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ T (u t)) (hu : DifferentiableWithinAt ℝ u S t)
    (hm : MapsTo u S T) (hS : UniqueDiffWithinAt ℝ S t) :
    (mfderivWithin 𝓘(ℝ) I (γ ∘ u) S t (1 : ℝ) : E) =
      derivWithin u S t • (mfderivWithin 𝓘(ℝ) I γ T (u t) (1 : ℝ) : E) := by
  rw [mfderivWithin_comp t hγ hu.mdifferentiableWithinAt hm hS.uniqueMDiffWithinAt]
  have e : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) u S t (1 : ℝ) =
      derivWithin u S t • (show TangentSpace 𝓘(ℝ) (u t) from (1 : ℝ)) := by
    rw [mfderivWithin_eq_fderivWithin]
    show fderivWithin ℝ u S t 1 = derivWithin u S t * (1 : ℝ)
    rw [mul_one, derivWithin]
  exact (congrArg (mfderivWithin 𝓘(ℝ) I γ T (u t)) e).trans (map_smul _ _ _)

/-- The velocity within a set of a curve that near a point is another one reparametrised. -/
lemma mfderivWithin_curve_of_eventuallyEq {γ g : ℝ → M} {v : ℝ → ℝ} {S T : Set ℝ} {t : ℝ}
    (hg : MDifferentiableWithinAt 𝓘(ℝ) I g T (v t)) (hv : DifferentiableWithinAt ℝ v S t)
    (hS : UniqueDiffWithinAt ℝ S t) (ht : t ∈ S)
    (hev : ∀ᶠ t' in 𝓝[S] t, v t' ∈ T ∧ γ t' = g (v t')) :
    (mfderivWithin 𝓘(ℝ) I γ S t (1 : ℝ) : E) =
      derivWithin v S t • (mfderivWithin 𝓘(ℝ) I g T (v t) (1 : ℝ) : E) := by
  set S' := S ∩ v ⁻¹' T
  have hS' : S' ∈ 𝓝[S] t := inter_mem self_mem_nhdsWithin (hev.mono fun _ h => h.1)
  have hset : S =ᶠ[𝓝 t] S' := by
    have h := mem_nhdsWithin_iff_eventuallyEq.1 hS'
    rwa [inter_eq_self_of_subset_right (show S' ⊆ S from inter_subset_left)] at h
  have hev' : γ =ᶠ[𝓝[S'] t] g ∘ v :=
    (hev.filter_mono (nhdsWithin_mono _ inter_subset_left)).mono fun _ h => h.2
  rw [mfderivWithin_congr_set hset, derivWithin_congr_set hset,
    hev'.mfderivWithin_eq (hev.self_of_nhdsWithin ht).2]
  exact mfderivWithin_curve_reparam hg (hv.mono inter_subset_left) (fun _ h => h.2)
    ((hS.inter' hS').mono inter_subset_right)

variable [IsManifold I ∞ M]

/-- A continuous change of parameter from a regular curve on the unit interval to a smooth one is
smooth. -/
theorem contDiffOn_of_curve_reparam {γ δ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ (Icc 0 1))
    (hv : ∀ w ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) w (1 : ℝ) : E) ≠ 0)
    (hδ : ContMDiffOn 𝓘(ℝ) I ∞ δ (Icc 0 1)) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hm : MapsTo u (Icc 0 1) (Icc 0 1)) (he : ∀ t ∈ Icc (0 : ℝ) 1, γ (u t) = δ t) :
    ContDiffOn ℝ ∞ u (Icc 0 1) := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  intro t₀ ht₀
  set w₀ := u t₀
  have hw₀ : w₀ ∈ Icc (0 : ℝ) 1 := hm ht₀
  set κ := extChartAt I (γ w₀)
  set S := (chartAt H (γ w₀)).source
  have hS : S ∈ 𝓝 (γ w₀) :=
    (chartAt H (γ w₀)).open_source.mem_nhds (mem_chart_source H _)
  have hκ : ContMDiffOn I 𝓘(ℝ, E) ∞ κ S := contMDiffOn_extChartAt
  have hvκ : derivWithin (κ ∘ γ) (Icc 0 1) w₀ ≠ 0 := by
    intro h0
    rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin,
      mfderiv_comp_mfderivWithin w₀ ((hκ.contMDiffAt hS).mdifferentiableAt (by simp))
        ((hγ w₀ hw₀).mdifferentiableWithinAt (by simp)) (hI.uniqueMDiffOn w₀ hw₀)] at h0
    obtain ⟨D, hD⟩ := isInvertible_mfderiv_extChartAt (I := I)
      (mem_extChartAt_source (I := I) (γ w₀))
    rw [← hD] at h0
    exact hv w₀ hw₀ (D.injective (h0.trans (map_zero _).symm))
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hvκ
  set b : ℝ → ℝ := fun y => l (κ (γ y))
  obtain ⟨V₁, hV₁, hw₁, hV₁S⟩ := mem_nhdsWithin.1
    ((hγ.continuousOn w₀ hw₀).preimage_mem_nhdsWithin hS)
  have hsm : ∀ {f : ℝ → M} {X : Set ℝ}, ContMDiffOn 𝓘(ℝ) I ∞ f X → MapsTo f X S →
      ContDiffOn ℝ ∞ (fun y => l (κ (f y))) X := fun hf hX =>
    (l.contDiff.contMDiff.comp_contMDiffOn (hκ.comp hf hX)).contDiffOn
  have hmaps₁ : MapsTo γ (Icc 0 1 ∩ V₁) S := fun y hy => hV₁S ⟨hy.2, hy.1⟩
  have hb : ContDiffOn ℝ ∞ b (Icc 0 1 ∩ V₁) := hsm (hγ.mono inter_subset_left) hmaps₁
  have hb0 : derivWithin b (Icc 0 1 ∩ V₁) w₀ = 1 := by
    rw [derivWithin_inter (hV₁.mem_nhds hw₁)]
    have hd : DifferentiableWithinAt ℝ (κ ∘ γ) (Icc 0 1) w₀ :=
      ((hκ.contMDiffAt hS).comp_contMDiffWithinAt w₀ (hγ w₀ hw₀)).contDiffWithinAt
        |>.differentiableWithinAt (by simp)
    exact ((l.hasFDerivAt.comp_hasDerivWithinAt w₀ hd.hasDerivWithinAt).derivWithin
      (hI w₀ hw₀)).trans hl
  obtain ⟨V₂, hV₂, hw₂, hV₂ne⟩ := mem_nhdsWithin.1
    (((hb.continuousOn_derivWithin (hI.inter hV₁) (by simp)) w₀
      ⟨hw₀, hw₁⟩).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds (by rw [hb0]; exact one_ne_zero) :
        {x : ℝ | x ≠ 0} ∈ 𝓝 (derivWithin b (Icc 0 1 ∩ V₁) w₀)))
  obtain ⟨V, hV, ht₀V, hVsub⟩ := mem_nhdsWithin.1
    ((hu t₀ ht₀).preimage_mem_nhdsWithin ((hV₁.inter hV₂).mem_nhds ⟨hw₁, hw₂⟩))
  have hmaps : MapsTo u (Icc 0 1 ∩ V) (Icc 0 1 ∩ (V₁ ∩ V₂)) := fun t ht =>
    ⟨hm ht.1, hVsub ⟨ht.2, ht.1⟩⟩
  have hd := contDiffOn_of_comp_eq (hI.inter hV) (hI.inter (hV₁.inter hV₂))
    (hsm (hδ.mono inter_subset_left) fun t ht => he t ht.1 ▸
      hmaps₁ ⟨(hmaps ht).1, (hmaps ht).2.1⟩)
    (hb.mono (inter_subset_inter_right _ inter_subset_left)) (hu.mono inter_subset_left) hmaps
    (fun t ht => by simp only [b, he t ht.1]) fun w hw => by
      rw [derivWithin_inter ((hV₁.inter hV₂).mem_nhds hw.2),
        ← derivWithin_inter (hV₁.mem_nhds hw.2.1)]
      exact hV₂ne ⟨hw.2.2, hw.1, hw.2.1⟩
  exact (contDiffWithinAt_inter (hV.mem_nhds ht₀V)).1 (hd t₀ ⟨ht₀, ht₀V⟩)

end Canon

end
