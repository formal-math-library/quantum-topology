/-
An embedded smooth loop homotopic to a given one; loops detecting a first cohomology class.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.Approximation
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.CurvePosition
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.StableMappingClass.Recon.Structures.CompactRetraction
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Loops on which a class is not zero, in general position

A first cohomology class which is not zero is not zero on a loop.  In a manifold without boundary
a loop is homotopic to a smooth one, and in dimension at least three a smooth one to an embedded
one: it is first made regular on finitely many arcs, then finitely many pairs of arcs are
separated.

## Main results

* `FloerAnalysis.LoopSurgery.exists_circle_map_ne_zero`: the loop.
* `FloerAnalysis.LoopSurgery.exists_contMDiff_homotopic`: smoothing.
* `FloerAnalysis.LoopSurgery.exists_isEmbeddedLoop_homotopic`: embedding.
-/

open Set Function Filter Topology Module AlgebraicTopology
open HandleCalculus.Wall (IsEmbeddedLoop IsRegularAt IsStable IsMovedWithin)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.LoopSurgery

/-- A class of degree one which is not zero is not zero on some closed curve. -/
theorem exists_circle_map_ne_zero {X : Type} [TopologicalSpace X]
    {a : singularCohomologyB ℚ X ℚ 1} (ha : a ≠ 0) :
    ∃ c : C(Circle, X), singularCohomologyB.map ℚ ℚ 1 c a ≠ 0 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have hφ : (φ : singularCochain X ℚ 1) ∈ SingularCochain.oneCocycles X ℚ :=
    (SingularCochain.mem_oneCocyclesSubmodule ℚ).1 ((singularCocycles_one_eq ℚ X ℚ).le φ.2)
  obtain ⟨x, γ, hγ⟩ : ∃ (x : X) (γ : Path x x),
      (φ : singularCochain X ℚ 1) (SingularSimplex.ofPath γ) ≠ 0 := by
    by_contra h
    push Not at h
    exact ha ((Submodule.Quotient.mk_eq_zero _).2 ((singularCoboundaries_one_eq ℚ X ℚ).ge
      ((SingularCochain.mem_oneCoboundariesSubmodule ℚ).2
        (SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero ⟨_, hφ⟩ h))))
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap γ
  refine ⟨c, fun h0 => hγ ?_⟩
  have h1 : singularCochainMap ℚ ℚ 1 c (φ : singularCochain X ℚ 1)
      (SingularSimplex.ofPath (Circle.loop 0 1)) = 0 :=
    (congrArg (singularCohomologyB.evalLoop ℚ ℚ (Circle.loop 0 1)) h0).trans (map_zero _)
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath] at h1
  rw [← h1]
  refine congrArg (φ : singularCochain X ℚ 1) (SingularSimplex.ext_toMap fun z => ?_)
  rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
  exact (hc _).symm.trans (congrArg c (congrArg Circle.exp (by push_cast; ring)))

section Position

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- A closed curve is homotopic to a smooth one. -/
theorem exists_contMDiff_homotopic (γ : C(Circle, M)) :
    ∃ δ : C(Circle, M), ContMDiff (𝓡 1) (𝓡 n) ∞ δ ∧ γ.Homotopic δ := by
  obtain ⟨M', hKM, N, ι, U, r', hι, hU, hr', hmem, hinv⟩ :=
    StableMappingClass.Recon.exists_smooth_retraction_near_compact (n := n)
      (isCompact_range γ.continuous) (range_nonempty _)
  let γ' : Circle → M' := fun θ => ⟨γ θ, hKM (mem_range_self θ)⟩
  have hγ' : Continuous γ' := γ.continuous.subtype_mk _
  have hr : ContMDiffOn (𝓡 N) (𝓡 n) ∞ (fun x => (r' x : M)) U :=
    contMDiff_subtype_val.comp_contMDiffOn hr'
  obtain ⟨ε, hε, hεU⟩ := (isCompact_range (hι.continuous.comp hγ')).exists_thickening_subset_open
    hU (range_subset_iff.2 fun θ => hmem _)
  obtain ⟨g, hg, -⟩ := (hι.continuous.comp hγ').exists_contMDiff_approx (𝓡 1) (⊤ : ℕ∞)
    continuous_const (fun _ => hε)
  have hseg : ∀ (s : unitInterval) (θ : Circle),
      (1 - (s : ℝ)) • ι (γ' θ) + (s : ℝ) • g θ ∈ U := fun s θ =>
    hεU (Metric.mem_thickening_iff.2 ⟨ι (γ' θ), mem_range_self θ, by
      rw [dist_eq_norm, show (1 - (s : ℝ)) • ι (γ' θ) + (s : ℝ) • g θ - ι (γ' θ) =
        (s : ℝ) • (g θ - ι (γ' θ)) by module, norm_smul, Real.norm_of_nonneg s.2.1, ← dist_eq_norm]
      exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg s.2.2) (hg θ)⟩)
  have hgU : ∀ θ, g θ ∈ U := fun θ => by simpa using hseg 1 θ
  have hδ : ContMDiff (𝓡 1) (𝓡 n) ∞ fun θ => (r' (g θ) : M) :=
    hr.comp_contMDiff g.contMDiff hgU
  refine ⟨⟨_, hδ.continuous⟩, hδ, ⟨{
    toFun := fun x => (r' ((1 - (x.1 : ℝ)) • ι (γ' x.2) + (x.1 : ℝ) • g x.2) : M)
    continuous_toFun := hr.continuousOn.comp_continuous
      (by have := hι.continuous; have := g.contMDiff.continuous; fun_prop) fun x => hseg x.1 x.2
    map_zero_left := fun θ => by simp [hinv, γ']
    map_one_left := fun θ => by simp }⟩⟩

/-- **General position of one closed curve**: in dimension at least three a smooth closed curve is
homotopic to an embedded one. -/
theorem exists_isEmbeddedLoop_homotopic (hn : 2 < n) {γ : C(Circle, M)}
    (hγ : ContMDiff (𝓡 1) (𝓡 n) ∞ γ) :
    ∃ δ : C(Circle, M), ContMDiff (𝓡 1) (𝓡 n) ∞ δ ∧ IsEmbeddedLoop (𝓡 n) δ ∧
      γ.Homotopic δ := by
  classical
  have hdim : 2 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_euclideanSpace_fin]
  have htriv : IsStable (𝓡 n) fun _ : ℝ × Circle → M => True :=
    fun _ _ _ _ _ _ => Eventually.of_forall fun _ => trivial
  let F : ℝ × Circle → M := fun p => γ p.2
  have hF : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ F := hγ.comp contMDiff_snd
  have hbox : ∀ u : ℝ, ∃ r > (0 : ℝ), ∀ w ∈ Metric.closedBall u r,
      Real.cos (w - u) ≠ 0 ∧
        F (0, Circle.exp w) ∈ (extChartAt (𝓡 n) (F (0, Circle.exp u))).source := by
    intro u
    have h2 : ∀ᶠ w : ℝ in 𝓝 u, Real.cos (w - u) ≠ 0 :=
      (by fun_prop : Continuous fun w : ℝ => Real.cos (w - u)).continuousAt.eventually_ne (by simp)
    have h3 : ∀ᶠ w : ℝ in 𝓝 u,
        F (0, Circle.exp w) ∈ (extChartAt (𝓡 n) (F (0, Circle.exp u))).source :=
      (γ.continuous.comp Circle.exp.continuous).continuousAt.eventually_mem
        (extChartAt_source_mem_nhds _)
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h2.and h3)
    exact ⟨r, hr, fun w hw => hsub hw⟩
  choose r hr hrbox using hbox
  obtain ⟨t, -, htcover⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).elim_nhds_subcover
    (fun u => Metric.closedBall u (r u)) fun u _ => Metric.closedBall_mem_nhds u (hr u)
  have hK : ∀ u, IsCompact (({0} : Set ℝ) ×ˢ Metric.closedBall u (r u)) := fun u =>
    isCompact_singleton.prod (isCompact_closedBall _ _)
  obtain ⟨F₁, hF₁, hm₁, -, -, hQ₁⟩ := HandleCalculus.Wall.exists_moved_forall
    (T := (univ : Set ℝ)) htriv t
    (Pre := fun u F' => MapsTo F' ((fun y : ℝ × ℝ => (y.1, Circle.exp y.2)) ''
      (({0} : Set ℝ) ×ˢ Metric.closedBall u (r u)))
      (extChartAt (𝓡 n) (F (0, Circle.exp u))).source)
    (Post := fun u F' => ∀ y ∈ ({0} : Set ℝ) ×ˢ Metric.closedBall u (r u),
      IsRegularAt (𝓡 n) (fun θ => F' (y.1, θ)) y.2)
    (fun u _ => HandleCalculus.Wall.isStable_mapsTo ((hK u).image (by fun_prop))
      (isOpen_extChartAt_source _))
    (fun u _ => HandleCalculus.Wall.isStable_isRegularAt (hK u))
    (fun u _ F' hF' _ hpre C hC hCF => by
      obtain ⟨G, hG, hm, hCG, hGreg⟩ := HandleCalculus.Wall.exists_regular_step_at
        (one_lt_two.trans hdim) hF' (t := 0) (isCompact_closedBall u (r u)) (s := u)
        (fun w hw => (hrbox u w hw).1) (fun w hw => hpre ⟨(0, w), ⟨rfl, hw⟩, rfl⟩) hC hCF
      refine ⟨G, hG, hm, hCG, ?_⟩
      rintro ⟨_, w⟩ ⟨rfl, hw⟩
      exact hGreg w hw)
    F hF trivial (fun u _ => by
      rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
      rw [mem_singleton_iff] at hv
      subst hv
      exact (hrbox u w hw).2) _ htriv trivial
  have hper : ∀ G : ℝ × Circle → M, ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ G →
      (∀ y ∈ ({0} : Set ℝ) ×ˢ Icc (-Real.pi) Real.pi,
        IsRegularAt (𝓡 n) (fun θ => G (y.1, θ)) y.2) →
      ∀ s, IsRegularAt (𝓡 n) (fun θ => G (0, θ)) s := fun G hG hreg s => by
    have hmem := toIcoMod_mem_Ico (mul_pos two_pos Real.pi_pos) (-Real.pi) s
    have h1 := (HandleCalculus.Wall.isRegularAt_add_two_pi_mul (c := fun θ => G (0, θ))
      (hG.comp (contMDiff_const.prodMk contMDiff_id))
      (toIcoMod (mul_pos two_pos Real.pi_pos) (-Real.pi) s)
      (toIcoDiv (mul_pos two_pos Real.pi_pos) (-Real.pi) s)).2
      (hreg (0, toIcoMod (mul_pos two_pos Real.pi_pos) (-Real.pi) s)
        ⟨rfl, hmem.1, (by linarith [hmem.2] : toIcoMod _ (-Real.pi) s ≤ Real.pi)⟩)
    have hs := toIcoMod_add_toIcoDiv_zsmul (mul_pos two_pos Real.pi_pos) (-Real.pi) s
    rw [zsmul_eq_mul] at hs
    rwa [hs] at h1
  have hreg₁ : ∀ y ∈ ({0} : Set ℝ) ×ˢ Icc (-Real.pi) Real.pi,
      IsRegularAt (𝓡 n) (fun θ => F₁ (y.1, θ)) y.2 := fun y hy => by
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 (htcover hy.2)
    exact hQ₁ u hu y ⟨hy.1, hyu⟩
  have hBase := HandleCalculus.Wall.isStable_isRegularAt (I := 𝓡 n) (M := M)
    ((isCompact_singleton (x := (0 : ℝ))).prod (isCompact_Icc (a := -Real.pi) (b := Real.pi)))
  have hpair : ∀ x : Circle × Circle, ∃ N ∈ 𝓝 x,
      ∃ Pre Post : (ℝ × Circle → M) → Prop, IsStable (𝓡 n) Pre ∧ IsStable (𝓡 n) Post ∧
        Pre F₁ ∧
        (∀ F', ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ F' → Pre F' → ∀ C, IsStable (𝓡 n) C → C F' →
          ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ G ∧ IsMovedWithin univ F' G ∧ C G ∧
            Post G) ∧
        ∀ G, Post G → ∀ y ∈ N, G (0, y.1) = G (0, y.2) → y.1 = y.2 := by
    rintro ⟨p, q⟩
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨w, rfl⟩ : ∃ w : ℝ, Circle.exp w = p := ⟨_, Circle.exp_arg p⟩
      obtain ⟨U, hU, -, c, hc, hUc⟩ := HandleCalculus.Wall.exists_nhds_regular_injOn (I := 𝓡 n)
        (G := F₁) isOpen_univ hF₁.contMDiffOn (p := (0 : ℝ)) (mem_univ _) (hper F₁ hF₁ hreg₁ w)
      set A : Set Circle := Circle.exp '' Icc (w - c) (w + c)
      have hAnhds : A ∈ 𝓝 (Circle.exp w) :=
        (Manifold.isLocalDiffeomorph_circleExp.isOpenMap (n := ∞)).image_mem_nhds
          (Icc_mem_nhds (by linarith) (by linarith))
      have hst := HandleCalculus.Wall.isStable_injOn (I := 𝓡 n) (M := M)
        (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc.image (by fun_prop) : IsCompact A)
      refine ⟨A ×ˢ A, prod_mem_nhds hAnhds hAnhds, _, _, hst, hst, ⟨hreg₁, ?_⟩,
        fun F' hF' hP C _ hC => ⟨F', hF', .refl _ hF'.continuous, hC, hP⟩,
        fun G hG y hy h => hG.2 0 rfl hy.1 hy.2 h⟩
      rintro _ rfl _ ⟨x₁, h₁, rfl⟩ _ ⟨x₂, h₂, rfl⟩ h
      exact congrArg Circle.exp ((hUc 0 (mem_of_mem_nhds hU)).2 h₁ h₂ h)
    by_cases heq : F₁ (0, p) = F₁ (0, q)
    · obtain ⟨V, V', hV, hV', hpV, hqV', hVV'⟩ := t2_separation hpq
      set S := (extChartAt (𝓡 n) (F₁ (0, p))).source
      have h0 : Continuous fun θ => F₁ ((0 : ℝ), θ) :=
        hF₁.continuous.comp (Continuous.prodMk_right 0)
      obtain ⟨A, hAp, hAs, hAc⟩ := local_compact_nhds (inter_mem (hV.mem_nhds hpV)
        (h0.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds (I := 𝓡 n) (F₁ ((0 : ℝ), p)))))
      obtain ⟨A', hAq, hAs', hAc'⟩ := local_compact_nhds (inter_mem (hV'.mem_nhds hqV')
        (h0.continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source (I := 𝓡 n) (F₁ ((0 : ℝ), p))).mem_nhds
            (heq ▸ mem_extChartAt_source _))))
      have hJ : IsCompact ({0} : Set ℝ) := isCompact_singleton
      refine ⟨A ×ˢ A', prod_mem_nhds hAp hAq,
        fun F' => MapsTo F' (({0} : Set ℝ) ×ˢ A) S ∧ MapsTo F' (({0} : Set ℝ) ×ˢ A') S,
        fun F' => ∀ y ∈ ({0} : Set ℝ) ×ˢ A ×ˢ A', F' (y.1, y.2.1) ≠ F' (y.1, y.2.2),
        (HandleCalculus.Wall.isStable_mapsTo (hJ.prod hAc) (isOpen_extChartAt_source _)).and
          (HandleCalculus.Wall.isStable_mapsTo (hJ.prod hAc') (isOpen_extChartAt_source _)),
        HandleCalculus.Wall.isStable_ne (hJ.prod (hAc.prod hAc')),
        ⟨?_, ?_⟩,
        fun F' hF' hP C hCs hC => by
          obtain ⟨G, hG, hm, hCG, hne⟩ := HandleCalculus.Wall.exists_separated_step_at hdim hF'
            (t := 0) hAc hAc'.isClosed (hVV'.mono (fun y hy => (hAs hy).1) fun y hy => (hAs' hy).1)
            (fun y hy => hP.1 ⟨rfl, hy⟩) (fun y hy => hP.2 ⟨rfl, hy⟩) hCs hC
          refine ⟨G, hG, hm, hCG, ?_⟩
          rintro ⟨_, y⟩ ⟨rfl, hy⟩
          exact hne _ hy.1 _ hy.2,
        fun G hG y hy h => absurd h (hG (0, y) ⟨rfl, hy⟩)⟩
      · rintro ⟨_, y⟩ ⟨rfl, hy⟩
        exact (hAs hy).2
      · rintro ⟨_, y⟩ ⟨rfl, hy⟩
        exact (hAs' hy).2
    · have hc : Continuous fun y : Circle × Circle => (F₁ ((0 : ℝ), y.1), F₁ ((0 : ℝ), y.2)) :=
        (hF₁.continuous.comp (by fun_prop)).prodMk (hF₁.continuous.comp (by fun_prop))
      obtain ⟨N, hN, hNs, hNc⟩ := local_compact_nhds
        ((hc.continuousAt (x := (p, q))).preimage_mem_nhds
          (isClosed_diagonal.isOpen_compl.mem_nhds (show (F₁ (0, p), F₁ (0, q)) ∉ diagonal M from
            heq)))
      exact ⟨N, hN, _, _, HandleCalculus.Wall.isStable_ne
          ((isCompact_singleton (x := (0 : ℝ))).prod hNc),
        HandleCalculus.Wall.isStable_ne ((isCompact_singleton (x := (0 : ℝ))).prod hNc),
        fun y hy => by obtain ⟨v, y⟩ := y; obtain ⟨rfl, hy⟩ := hy; exact hNs hy,
        fun F' hF' hP C _ hC => ⟨F', hF', .refl _ hF'.continuous, hC, hP⟩,
        fun G hG y hy h => absurd h (hG (0, y) ⟨rfl, hy⟩)⟩
  choose N hN Pre Post hPre hPost hPre₁ hstep hsol using hpair
  obtain ⟨t', -, htcover'⟩ := (isCompact_univ (X := Circle × Circle)).elim_nhds_subcover N
    fun x _ => hN x
  obtain ⟨G, hG, hm, -, hR, hQ⟩ := HandleCalculus.Wall.exists_moved_forall
    (T := (univ : Set ℝ)) hBase t'
    (fun x _ => hPre x) (fun x _ => hPost x) (fun x _ F' hF' _ => hstep x F' hF')
    F₁ hF₁ hreg₁ (fun x _ => hPre₁ x) _ htriv trivial
  have hG0 : ContMDiff (𝓡 1) (𝓡 n) ∞ fun θ => G (0, θ) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨⟨_, hG0.continuous⟩, hG0, ⟨fun p q h => ?_, hper G hG hR⟩, ?_⟩
  · obtain ⟨x, hxt, hy⟩ := mem_iUnion₂.1 (htcover' (mem_univ (p, q)))
    exact hsol x G (hQ x hxt) _ hy h
  · obtain ⟨_, _, hH⟩ := hm₁.trans hm
    exact hH.homotopic.comp (ContinuousMap.Homotopic.refl
      (⟨fun θ => ((0 : ℝ), θ), Continuous.prodMk_right 0⟩ : C(Circle, ℝ × Circle)))

end Position

end FloerAnalysis.LoopSurgery
