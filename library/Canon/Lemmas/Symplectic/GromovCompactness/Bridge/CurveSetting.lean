/-
The setting of Gromov compactness from a Lagrangian and converging tamed structures.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Form
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Structures

/-!
# A symplectic manifold with a Lagrangian as a setting for compactness

Tamed almost complex structures that converge in `C^∞` are tamed, together with their limit, with
one constant, because their family is continuous and compact.  So a compact symplectic manifold, a
compact Lagrangian submanifold and such a sequence are a setting for the compactness theory of
holomorphic curves, in which the taming field restricts to the symplectic form.

## Main results

* `Symplectic.GromovCompactness.exists_taming_constant`: the constant.
* `Symplectic.GromovCompactness.exists_isCurveSetting`: the setting.
-/

open Set Function Filter FloerAnalysis Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  {J : ℕ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The derivative of an embedding read in a chart is the embedding's after the chart's. -/
theorem fderiv_comp_symm_eq_pushTangent {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {e : M → W}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {y : E} (hy : y ∈ φ.target) (v : E) :
    fderiv ℝ (e ∘ φ.symm) y v =
      pushTangent e (φ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v) := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp y (he.mdifferentiableAt (by simp))
    ((mdifferentiable_of_mem_maximalAtlas hφ).mdifferentiableAt_symm hy)]
  rfl

/-- Converging tamed structures are tamed, with their limit, with one constant. -/
theorem exists_taming_constant (σ : SymplecticForm 𝓘(ℝ, E) M)
    (hJ : ∀ n, IsAlmostComplexStructure (J n)) (hJ' : IsAlmostComplexStructure J')
    (hJt : ∀ n, σ.IsTamed (J n)) (hJt' : σ.IsTamed J')
    (hlim : Manifold.TendstoSmoothlyEndomorphism 𝓘(ℝ, E) J J' atTop)
    {e : M → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    {Ω : M → W →L[ℝ] W →L[ℝ] ℝ} (hΩ : Continuous Ω)
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η]) :
    ∃ c > 0, ∀ k (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x),
      c * (‖pushTangent e x ξ‖ ^ 2 + ‖pushTangent e x (structuresWithLimit J J' k x ξ)‖ ^ 2) ≤
        Ω x (pushTangent e x ξ) (pushTangent e x (structuresWithLimit J J' k x ξ)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ c > 0, ∀ k, ∀ x ∈ U, ∀ ξ : TangentSpace 𝓘(ℝ, E) x,
      c * (‖pushTangent e x ξ‖ ^ 2 + ‖pushTangent e x (structuresWithLimit J J' k x ξ)‖ ^ 2) ≤
        Ω x (pushTangent e x ξ) (pushTangent e x (structuresWithLimit J J' k x ξ)) := by
    intro x₀
    set φ := chartAt E x₀
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
    have hx₀ : x₀ ∈ φ.source := mem_chart_source E x₀
    obtain ⟨r, hr, hrs⟩ :=
      nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds (φ.map_source hx₀))
    set A : E → E →L[ℝ] W := fderiv ℝ (e ∘ φ.symm)
    set C : OnePoint ℕ × E → E →L[ℝ] E := fun a =>
      chartCoeff φ (pathFamily (constantPaths J J') a.1) ((0, 0), a.2)
    set S : Set (OnePoint ℕ × E × E) := univ ×ˢ (closedBall (φ x₀) r ×ˢ sphere 0 1)
    have hS : IsCompact S :=
      isCompact_univ.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
    set num : OnePoint ℕ × E × E → ℝ := fun a =>
      Ω (φ.symm a.2.1) (A a.2.1 a.2.2) (A a.2.1 (C (a.1, a.2.1) a.2.2))
    set den : OnePoint ℕ × E × E → ℝ := fun a =>
      ‖A a.2.1 a.2.2‖ ^ 2 + ‖A a.2.1 (C (a.1, a.2.1) a.2.2)‖ ^ 2
    have htgt : ∀ a ∈ S, a.2.1 ∈ φ.target := fun a ha => hrs ha.2.1
    have hA : ContinuousOn (fun a : OnePoint ℕ × E × E => A a.2.1) S :=
      ((contDiffOn_comp_symm hφ he).continuousOn_fderiv_of_isOpen φ.open_target (by simp)).comp
        (by fun_prop) htgt
    have hC : ContinuousOn (fun a : OnePoint ℕ × E × E => C (a.1, a.2.1)) S :=
      (continuousOn_chartCoeff_pathFamily (continuous_constantPaths hlim)
        (fun k => isAlmostComplexPath_const
          (isAlmostComplexStructure_structuresWithLimit hJ hJ' k)) hφ 0).comp
        (f := fun a : OnePoint ℕ × E × E => (a.1, ((0 : ℝ), a.2.1))) (by fun_prop)
        fun a ha => ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, htgt a ha⟩
    have hv : ContinuousOn (fun a : OnePoint ℕ × E × E => a.2.2) S := by fun_prop
    have hAv := hA.clm_apply hv
    have hACv := hA.clm_apply (hC.clm_apply hv)
    have hnum : ContinuousOn num S :=
      ((hΩ.comp_continuousOn (φ.continuousOn_symm.comp (by fun_prop) htgt)).clm_apply
        hAv).clm_apply hACv
    have hpush : ∀ (a : OnePoint ℕ × E × E), a.2.1 ∈ φ.target →
        A a.2.1 (C (a.1, a.2.1) a.2.2) = pushTangent e (φ.symm a.2.1)
          (structuresWithLimit J J' a.1 (φ.symm a.2.1)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm a.2.1 a.2.2)) := fun a ha => by
      rw [fderiv_comp_symm_eq_pushTangent hφ he ha]
      have h1 := mfderiv_symm_apply_mfderiv hφ (φ.map_target ha)
      rw [φ.right_inv ha] at h1
      exact congrArg _ (h1 _)
    have hpos : ∀ a ∈ S, 0 < num a ∧ 0 < den a := fun a ha => by
      have hat := htgt a ha
      have hξ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm a.2.1 a.2.2 ≠ 0 := fun h => by
        have h1 := mfderiv_apply_mfderiv_symm hφ hat a.2.2
        rw [h] at h1
        have h0 : a.2.2 = 0 := h1.symm.trans (map_zero _)
        simpa [h0] using ha.2.2
      have hn : 0 < num a := by
        show 0 < Ω (φ.symm a.2.1) (A a.2.1 a.2.2) (A a.2.1 (C (a.1, a.2.1) a.2.2))
        rw [hpush a hat, fderiv_comp_symm_eq_pushTangent hφ he hat]
        erw [hΩσ]
        exact forall_structuresWithLimit (p := σ.IsTamed) hJt hJt' a.1 _ _ hξ
      refine ⟨hn, add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.2 fun h => ?_))
        (sq_nonneg _)⟩
      simp [num, h] at hn
    obtain ⟨c, hc, hcle⟩ : ∃ c > 0, ∀ a ∈ S, c ≤ num a / den a := by
      rcases S.eq_empty_or_nonempty with hSe | hSn
      · exact ⟨1, one_pos, fun a ha => absurd ha (hSe ▸ notMem_empty a)⟩
      · obtain ⟨a, ha, hmin⟩ := hS.exists_isMinOn hSn
          (hnum.div ((hAv.norm.pow 2).add (hACv.norm.pow 2)) fun a ha => (hpos a ha).2.ne')
        exact ⟨num a / den a, div_pos (hpos a ha).1 (hpos a ha).2, fun b hb => hmin hb⟩
    refine ⟨φ.source ∩ φ ⁻¹' ball (φ x₀) r, (φ.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hx₀, mem_ball_self hr⟩, c, hc, fun k x hx ξ => ?_⟩
    have key : ∀ y : E, y ∈ closedBall (φ x₀) r → ∀ ξ : TangentSpace 𝓘(ℝ, E) (φ.symm y),
        c * (‖pushTangent e (φ.symm y) ξ‖ ^ 2 +
            ‖pushTangent e (φ.symm y) (structuresWithLimit J J' k (φ.symm y) ξ)‖ ^ 2) ≤
          Ω (φ.symm y) (pushTangent e (φ.symm y) ξ)
            (pushTangent e (φ.symm y) (structuresWithLimit J J' k (φ.symm y) ξ)) := by
      intro y hy ξ
      set v : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y) ξ with hvdef
      have hξv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v = ξ := by
        have h1 := mfderiv_symm_apply_mfderiv hφ (φ.map_target (hrs hy)) ξ
        rwa [φ.right_inv (hrs hy)] at h1
      rcases eq_or_ne v 0 with hv0 | hv0
      · have hξ0 : ξ = 0 := by
          rw [← hξv, hv0]
          exact map_zero _
        subst hξ0
        have h0 : ∀ x : M, pushTangent e x (0 : TangentSpace 𝓘(ℝ, E) x) = (0 : W) := fun x =>
          map_zero _
        rw [map_zero, h0, norm_zero, map_zero]
        simp
      set a : OnePoint ℕ × E × E := (k, y, ‖v‖⁻¹ • v)
      have ha : a ∈ S := ⟨mem_univ _, hy, by simp [a, norm_smul, hv0]⟩
      have h1 : A y v = pushTangent e (φ.symm y) ξ := by
        rw [← hξv]; exact fderiv_comp_symm_eq_pushTangent hφ he (hrs hy) v
      have h2 : A y (C (k, y) v) =
          pushTangent e (φ.symm y) (structuresWithLimit J J' k (φ.symm y) ξ) := by
        rw [← hξv]; exact hpush (k, y, v) (hrs hy)
      have h3 := (le_div_iff₀ (hpos a ha).2).1 (hcle a ha)
      simp only [num, den, a, map_smul, smul_apply, norm_smul, mul_pow, smul_eq_mul] at h3
      rw [← h1, ← h2]
      have hs : 0 < ‖‖v‖⁻¹‖ ^ 2 := pow_pos (norm_pos_iff.2 (inv_ne_zero (norm_ne_zero_iff.2 hv0))) 2
      refine le_of_mul_le_mul_left ?_ hs
      rw [Real.norm_eq_abs, sq_abs] at h3 ⊢
      linarith
    have hxi := φ.left_inv hx.1
    have hk := key (φ x) (ball_subset_closedBall hx.2)
    revert hk
    rw [hxi]
    exact fun hk => hk ξ
  choose U hU c hc hcU using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, one_pos, fun k x => ?_⟩
    simpa using ht (mem_univ x)
  refine ⟨t.inf' hne c, (Finset.lt_inf'_iff hne).2 fun x _ => hc x, fun k x ξ => ?_⟩
  obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact (mul_le_mul_of_nonneg_right (Finset.inf'_le _ hx₀) (by positivity)).trans
    (hcU x₀ k x hx ξ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  {i : Y → M}

/-- **The setting.**  A compact symplectic manifold, a compact Lagrangian submanifold and tamed
structures converging in `C^∞` are a setting for compactness whose taming field restricts to the
symplectic form. -/
theorem exists_isCurveSetting [T2Space M] {σ : SymplecticForm 𝓘(ℝ, E) M}
    (hi : σ.IsLagrangianEmbedding 𝓘(ℝ, F) i) (hJ : ∀ n, IsAlmostComplexStructure (J n))
    (hJ' : IsAlmostComplexStructure J') (hJt : ∀ n, σ.IsTamed (J n)) (hJt' : σ.IsTamed J')
    (hlim : Manifold.TendstoSmoothlyEndomorphism 𝓘(ℝ, E) J J' atTop) :
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N))
      (Ω : M → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ),
      IsCurveSetting (range i) e Ω (structuresWithLimit J J') ∧
        ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
          Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η] := by
  obtain ⟨N, e, he⟩ := exists_isStripTarget hi.1
  obtain ⟨Ω, hΩ, hΩ0, hΩσ⟩ := exists_form_extension σ he.contMDiff he.injective_mfderiv
  exact ⟨N, e, Ω, ⟨isCompact_univ, he,
    isStructureFamily_structuresWithLimit hi hJ hJ' hJt hJt' hlim,
    fun x y hy => tendsto_chartCoeff_structuresWithLimit hJ hJ' hlim x hy, hΩ, hΩ0,
    exists_taming_constant σ hJ hJ' hJt hJt' hlim he.contMDiff hΩ hΩσ⟩, hΩσ⟩

end Symplectic.GromovCompactness
