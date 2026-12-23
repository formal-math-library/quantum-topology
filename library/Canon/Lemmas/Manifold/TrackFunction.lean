/-
Smooth functions on a moving embedded compact manifold extend to the ambient space.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Functions on the track of a moving embedding

Let `F t` be a smooth family of embeddings of a compact manifold in a vector space.  For the times
of a compact set the parameter of a point of the moving submanifold, or any smooth function of it,
is the restriction of a smooth function on the product of the time with the vector space.

## Main results

* `Manifold.exists_contDiff_eq_on_track`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [CompactSpace X]

/-- **Functions on the track.**  For a smooth family of embeddings of a compact manifold in a vector
space, a smooth function of the parameter extends from the track over a compact set of times to a
smooth function of the time and the point. -/
theorem exists_contDiff_eq_on_track {F : ℝ × X → V}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ F) {J : Set ℝ} (hJ : IsCompact J)
    (hinj : ∀ t ∈ J, Injective fun x => F (t, x))
    (himm : ∀ t ∈ J, ∀ x, Injective (mfderiv I 𝓘(ℝ, V) (fun x => F (t, x)) x))
    {h : X → W} (hh : ContMDiff I 𝓘(ℝ, W) ∞ h) :
    ∃ g : ℝ × V → W, ContDiff ℝ ∞ g ∧ ∀ t ∈ J, ∀ x, g (t, F (t, x)) = h x := by
  set C : Set (ℝ × X) := J ×ˢ univ
  have hC : IsCompact C := hJ.prod isCompact_univ
  set G : ℝ × X → ℝ × V := fun p => (p.1, F p)
  have hG : Continuous G := continuous_fst.prodMk hF.continuous
  have hGinj : ∀ p ∈ C, ∀ p' ∈ C, G p = G p' → p = p' := by
    rintro ⟨t, x⟩ hp ⟨t', x'⟩ hp' e
    obtain rfl : t = t' := congrArg Prod.fst e
    exact Prod.ext rfl (hinj t hp.1 (congrArg Prod.snd e))
  suffices ∃ g : ℝ × V → W, ContDiff ℝ ∞ g ∧
      ∀ q, g q ∈ {w : W | ∀ p ∈ C, G p = q → w = h p.2} by
    obtain ⟨g, hg, hgh⟩ := this
    exact ⟨g, hg, fun t ht x => hgh _ (t, x) ⟨ht, trivial⟩ rfl⟩
  refine IsotopyExtension.exists_contDiff_forall_mem_convex_of_local
    (fun q v hv w hw a b _ _ hab p hp e => ?_) fun q₀ => ?_
  · rw [hv p hp e, hw p hp e]
    exact Convex.combo_self hab _
  by_cases hq₀ : q₀ ∈ G '' C
  swap
  · exact ⟨(G '' C)ᶜ, (hC.image hG).isClosed.isOpen_compl.mem_nhds hq₀, fun _ => 0,
      contDiffOn_const, fun q hq p hp e => absurd ⟨p, hp, e⟩ hq⟩
  obtain ⟨⟨s, x₀⟩, hp₀, rfl⟩ := hq₀
  set ψ := extChartAt I x₀
  have hψx : ψ.symm (ψ x₀) = x₀ := ψ.left_inv (mem_extChartAt_source x₀)
  -- the family in the chart
  set Z : Set (ℝ × E) := univ ×ˢ ψ.target
  have hZ : IsOpen Z := isOpen_univ.prod (isOpen_extChartAt_target x₀)
  have hz₀ : (s, ψ x₀) ∈ Z := ⟨trivial, mem_extChartAt_target x₀⟩
  set g : ℝ × E → ℝ × V := fun z => (z.1, F (z.1, ψ.symm z.2))
  have hg : ContDiffOn ℝ ∞ g Z := contDiffOn_fst.prodMk
    (hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm x₀).comp contDiff_snd.contMDiff.contMDiffOn
        fun z hz => hz.2))).contDiffOn
  have hd := ((hg.contDiffAt (hZ.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt
  have hdi : Injective (fderiv ℝ g (s, ψ x₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv1 : v.1 = 0 := by
      have h1 := DFunLike.congr_fun (hd.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, ψ x₀)))) v
      rw [ContinuousLinearMap.comp_apply, hv] at h1
      exact h1.symm
    have hslice : HasFDerivAt (fun u : E => F (s, ψ.symm u))
        ((ContinuousLinearMap.snd ℝ ℝ V).comp
          ((fderiv ℝ g (s, ψ x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E))) (ψ x₀) :=
      (hd.comp (ψ x₀) (hasFDerivAt_prodMk_right s (ψ x₀))).snd
    have hmd : MDifferentiableAt I 𝓘(ℝ, V) (fun x => F (s, x)) x₀ :=
      ((hF (s, x₀)).comp x₀ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have he : mfderiv I 𝓘(ℝ, V) (fun x => F (s, x)) x₀ =
        (ContinuousLinearMap.snd ℝ ℝ V).comp
          ((fderiv ℝ g (s, ψ x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
      rw [hmd.mfderiv, I.range_eq_univ, fderivWithin_univ]
      exact hslice.fderiv
    have h3 : mfderiv I 𝓘(ℝ, V) (fun x => F (s, x)) x₀ v.2 = (0 : V) := by
      rw [he]
      show (fderiv ℝ g (s, ψ x₀) (0, v.2)).2 = 0
      rw [← hv1, hv]
      rfl
    exact Prod.ext hv1 ((injective_iff_map_eq_zero _).1 (himm s hp₀.1 x₀) v.2 h3)
  -- a smooth left inverse
  obtain ⟨A₀, hA₀⟩ := (fderiv ℝ g (s, ψ x₀)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hdi)
  let A : ℝ × V →L[ℝ] ℝ × E := A₀.toContinuousLinearMap
  obtain ⟨Γ, h1, h2, h3, -, h4⟩ := exists_openPartialHomeomorph_contDiffOn hZ hz₀
    (A.contDiff.comp_contDiffOn hg) (A := ContinuousLinearEquiv.refl ℝ (ℝ × E))
    ((A.hasFDerivAt.comp _ hd).congr_fderiv
      (ContinuousLinearMap.ext fun v => DFunLike.congr_fun hA₀ v))
  set N : Set (ℝ × X) := (univ ×ˢ ψ.source) ∩ (fun p => (p.1, ψ p.2)) ⁻¹' Γ.source
  have hN : IsOpen N := (continuousOn_fst.prodMk ((continuousOn_extChartAt x₀).comp
    continuousOn_snd fun p hp => hp.2)).isOpen_inter_preimage
      (isOpen_univ.prod (isOpen_extChartAt_source x₀)) Γ.open_source
  have hAG : ∀ p ∈ N, Γ (p.1, ψ p.2) = A (G p) := fun p hp => by
    rw [h3]
    simp only [comp_apply, g, G, ψ.left_inv hp.1.2]
  refine ⟨A ⁻¹' Γ.target ∩ (G '' (C \ N))ᶜ, ((Γ.open_target.preimage A.continuous).inter
    ((hC.diff hN).image hG).isClosed.isOpen_compl).mem_nhds ⟨?_, ?_⟩,
    fun q => h (ψ.symm (Γ.symm (A q)).2), ?_, ?_⟩
  · rw [mem_preimage, ← hAG (s, x₀) ⟨⟨trivial, mem_extChartAt_source x₀⟩, h1⟩]
    exact Γ.map_source h1
  · rintro ⟨p, ⟨hp, hpN⟩, e⟩
    rw [hGinj p hp (s, x₀) hp₀ e] at hpN
    exact hpN ⟨⟨trivial, mem_extChartAt_source x₀⟩, h1⟩
  · refine (hh.comp_contMDiffOn ((contMDiffOn_extChartAt_symm x₀).comp
      (contDiff_snd.comp_contDiffOn (h4.comp A.contDiff.contDiffOn fun q hq => hq)).contMDiffOn
        fun q hq => (h2 (Γ.map_target hq)).2)).contDiffOn.mono inter_subset_left
  · rintro _ hq p hp rfl
    have hpN : p ∈ N := by
      by_contra hn
      exact hq.2 ⟨p, ⟨hp, hn⟩, rfl⟩
    simp only [← hAG p hpN, Γ.left_inv hpN.2, ψ.left_inv hpN.1.2]

end Manifold
