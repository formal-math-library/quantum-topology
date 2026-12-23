/-
Families of maps along an immersion, extended to families of maps of the manifold.
-/
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Extending a motion of an immersed patch

Let `R t`, for `t` near `a`, be a smooth family of maps of an open set of a vector space into a
manifold, such that `R a` is an immersion at `p₀`. Near `R a p₀` the motion of the immersed
patch extends to a smooth family `G t` of maps of the manifold with `G a` the identity and
`G t (R a p) = R t p` exactly: in a chart, a point is translated by the displacement of the point
of the patch that a linear projection assigns to it.

## Main statements

* `Manifold.exists_family_extending_immersion`: the extension.
-/

open Set Function Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Extension along an immersion.** A smooth family `R t` of maps of an open set of a vector
space into a manifold, with `R a` an immersion at `p₀`, extends near `R a p₀` to a smooth family
`G t` of maps of the manifold that starts at the identity at `t = a` and carries `R a p` to
`R t p` for all `p` near `p₀`. -/
theorem exists_family_extending_immersion {R : ℝ → P → N} {O : Set (ℝ × P)} (hO : IsOpen O)
    (hR : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) I ∞ (fun z : ℝ × P => R z.1 z.2) O)
    {a : ℝ} {p₀ : P} (h₀ : (a, p₀) ∈ O) (hinj : Injective (mfderiv 𝓘(ℝ, P) I (R a) p₀)) :
    ∃ (D : Set (ℝ × N)) (G : ℝ → N → N) (Q : Set P), IsOpen D ∧ (a, R a p₀) ∈ D ∧ IsOpen Q ∧
      p₀ ∈ Q ∧ ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × N => G z.1 z.2) D ∧
      (∀ y, (a, y) ∈ D → G a y = y) ∧
      ∀ p ∈ Q, (a, p) ∈ O ∧ ∀ t, (t, R a p) ∈ D → (t, p) ∈ O ∧ G t (R a p) = R t p := by
  set ψ := extChartAt I (R a p₀) with hψ
  have hcP : Continuous fun p : P => ((a, p) : ℝ × P) := continuous_const.prodMk continuous_id
  -- the patch in the chart
  set Oa : Set P := {p | (a, p) ∈ O ∧ R a p ∈ ψ.source} with hOa
  have hRa : ContMDiffOn 𝓘(ℝ, P) I ∞ (R a) {p | (a, p) ∈ O} :=
    hR.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun p hp => hp
  have hOao : IsOpen Oa :=
    hRa.continuousOn.isOpen_inter_preimage (hO.preimage hcP) (isOpen_extChartAt_source _)
  have hp₀ : p₀ ∈ Oa := ⟨h₀, mem_extChartAt_source _⟩
  set ga : P → E := fun p => ψ (R a p) with hga
  have hgasm : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ ga Oa :=
    (contMDiffOn_extChartAt (n := ∞)).comp (hRa.mono fun p hp => hp.1) fun p hp =>
      (extChartAt_source I (R a p₀) ▸ hp.2 :)
  have hder : HasFDerivAt ga (mfderiv 𝓘(ℝ, P) I (R a) p₀ : P →L[ℝ] E) p₀ := by
    have hd : MDifferentiableAt 𝓘(ℝ, P) I (R a) p₀ :=
      (hRa.contMDiffAt ((hO.preimage hcP).mem_nhds h₀)).mdifferentiableAt (by simp)
    have h := hd.hasMFDerivAt.2
    rw [hga, hψ]
    refine hasFDerivWithinAt_univ.1 ?_
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using h
  obtain ⟨π₀, hπ₀⟩ := (mfderiv 𝓘(ℝ, P) I (R a) p₀ : P →L[ℝ] E).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  set π : E →L[ℝ] P := LinearMap.toContinuousLinearMap π₀ with hπ
  set h : P → P := fun p => π (ga p) with hh
  have hhder : HasFDerivAt h (ContinuousLinearMap.id ℝ P) p₀ := by
    have h1 := π.hasFDerivAt.comp p₀ hder
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    exact LinearMap.congr_fun hπ₀ v
  have hhsm : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, P) ∞ h Oa := π.contMDiff.comp_contMDiffOn hgasm
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, P) 𝓘(ℝ, P) ∞ h p₀ := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      ((hOao.eventually_mem hp₀).mono fun y hy => hhsm.contMDiffAt (hOao.mem_nhds hy)) ?_
    rw [hhder.hasMFDerivAt.mfderiv]
    exact bijective_id
  -- the displacement of the assigned point
  set inv := hloc.localInverse with hinv
  set σ : N → P := fun y => inv (π (ψ y)) with hσ
  set Y : Set N := ψ.source ∩ ψ ⁻¹' (π ⁻¹' inv.source) with hY
  have hψc : ContinuousOn ψ ψ.source := continuousOn_extChartAt _
  have hYo : IsOpen Y :=
    hψc.isOpen_inter_preimage (isOpen_extChartAt_source _)
      (hloc.localInverse_open_source.preimage π.continuous)
  have hψsm : ContMDiffOn I 𝓘(ℝ, E) ∞ ψ Y :=
    (contMDiffOn_extChartAt (n := ∞)).mono fun y hy => (extChartAt_source I (R a p₀) ▸ hy.1 :)
  have hσsm : ContMDiffOn I 𝓘(ℝ, P) ∞ σ Y :=
    hloc.localInverse_contMDiffOn.comp (π.contMDiff.comp_contMDiffOn hψsm) fun y hy => hy.2
  set D₀ : Set (ℝ × N) := univ ×ˢ Y ∩ (fun z => ((z.1, σ z.2), (a, σ z.2))) ⁻¹' (O ×ˢ O) with hD₀
  have hsnd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : ℝ × N → N) (univ ×ˢ Y) :=
    contMDiffOn_snd
  have hσ' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, P) ∞ (fun z : ℝ × N => σ z.2) (univ ×ˢ Y) :=
    hσsm.comp hsnd fun z hz => hz.2
  have hD₀o : IsOpen D₀ :=
    ((contMDiffOn_fst.prodMk hσ').continuousOn.prodMk
      (continuousOn_const.prodMk hσ'.continuousOn)).isOpen_inter_preimage
      (isOpen_univ.prod hYo) (hO.prod hO)
  have hRt : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × N => R z.1 (σ z.2)) D₀ :=
    hR.comp ((contMDiffOn_fst.prodMk hσ').mono inter_subset_left) fun z hz => hz.2.1
  have hRs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × N => R a (σ z.2)) D₀ :=
    hR.comp ((contMDiffOn_const.prodMk hσ').mono inter_subset_left) fun z hz => hz.2.2
  set D₁ : Set (ℝ × N) := D₀ ∩ (fun z => (R z.1 (σ z.2), R a (σ z.2))) ⁻¹'
    (ψ.source ×ˢ ψ.source) with hD₁
  have hD₁o : IsOpen D₁ :=
    (hRt.continuousOn.prodMk hRs.continuousOn).isOpen_inter_preimage hD₀o
      ((isOpen_extChartAt_source _).prod (isOpen_extChartAt_source _))
  set Φ : ℝ × N → E := fun z => ψ z.2 + (ψ (R z.1 (σ z.2)) - ψ (R a (σ z.2))) with hΦ
  have hΦsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ Φ D₁ := by
    have hc := contMDiffOn_extChartAt (I := I) (n := ∞) (x := R a p₀)
    refine ((hψsm.comp hsnd fun z hz => hz.2).mono fun z hz => hz.1.1).add
      ((contDiff_fst.sub contDiff_snd).contMDiff.comp_contMDiffOn
        (ContMDiffOn.prodMk_space ?_ ?_))
    · exact hc.comp (hRt.mono inter_subset_left) fun z hz =>
        (extChartAt_source I (R a p₀) ▸ hz.2.1 :)
    · exact hc.comp (hRs.mono inter_subset_left) fun z hz =>
        (extChartAt_source I (R a p₀) ▸ hz.2.2 :)
  set D : Set (ℝ × N) := D₁ ∩ Φ ⁻¹' ψ.target with hD
  have hDo : IsOpen D :=
    hΦsm.continuousOn.isOpen_inter_preimage hD₁o (isOpen_extChartAt_target _)
  have hk : ∀ p ∈ inv.target, p ∈ Oa → σ (R a p) = p := fun p hp _ =>
    hloc.localInverse_left_inv hp
  have hσy₀ : σ (R a p₀) = p₀ := hk p₀ hloc.localInverse_mem_target hp₀
  have hy₀ : (a, R a p₀) ∈ D := by
    refine ⟨⟨⟨⟨mem_univ _, mem_extChartAt_source _, hloc.localInverse_mem_source⟩, ?_⟩, ?_⟩, ?_⟩
    · show (a, σ (R a p₀)) ∈ O ∧ (a, σ (R a p₀)) ∈ O
      rw [hσy₀]
      exact ⟨h₀, h₀⟩
    · show R a (σ (R a p₀)) ∈ ψ.source ∧ R a (σ (R a p₀)) ∈ ψ.source
      rw [hσy₀]
      exact ⟨mem_extChartAt_source _, mem_extChartAt_source _⟩
    · show ψ (R a p₀) + _ ∈ ψ.target
      rw [hσy₀, sub_self, add_zero]
      exact mem_extChartAt_target _
  refine ⟨D, fun t y => ψ.symm (Φ (t, y)), Oa ∩ inv.target, hDo, hy₀,
    hOao.inter inv.open_target, ⟨hp₀, hloc.localInverse_mem_target⟩,
    (contMDiffOn_extChartAt_symm _).comp (hΦsm.mono inter_subset_left) fun z hz => hz.2, ?_, ?_⟩
  · intro y hy
    show ψ.symm (ψ y + (ψ (R a (σ y)) - ψ (R a (σ y)))) = y
    rw [sub_self, add_zero, ψ.left_inv hy.1.1.1.2.1]
  · rintro p ⟨hp, hpt⟩
    refine ⟨hp.1, fun t ht => ?_⟩
    have e := hk p hpt hp
    have h1 : (t, σ (R a p)) ∈ O := ht.1.1.2.1
    have h2 : R t (σ (R a p)) ∈ ψ.source := ht.1.2.1
    rw [e] at h1 h2
    refine ⟨h1, ?_⟩
    show ψ.symm (ψ (R a p) + (ψ (R t (σ (R a p))) - ψ (R a (σ (R a p))))) = R t p
    rw [e, add_sub_cancel, ψ.left_inv h2]

end Manifold

end
