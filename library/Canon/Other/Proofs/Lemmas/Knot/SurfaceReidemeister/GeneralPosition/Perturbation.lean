import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Jets
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GeneralPosition.Push

/-!
# Small perturbations of a moving link over a surface

A moving link is perturbed by pushes in finitely many discs whose parameters are trigonometric
polynomials vanishing at the times `0` and `1`. Small perturbations give moving links again, with
the same two ends.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}

omit [IsManifold J ∞ M] [FiniteDimensional ℝ E'] in
/-- The velocity of a curve is the derivative of its coordinates in the chart at its point. -/
lemma curveVelocity_eq_deriv_chart {γ : ℝ → M} {t : ℝ} (h : MDifferentiableAt 𝓘(ℝ) J γ t) :
    (curveVelocity J γ t : E') = deriv (fun u => extChartAt J (γ t) (γ u)) t := by
  show mfderiv 𝓘(ℝ) J γ t (1 : ℝ) = _
  rw [h.mfderiv]
  show fderivWithin ℝ (fun u => extChartAt J (γ t) (γ u)) (Set.range _) t 1 = _
  rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  exact fderiv_apply_one_eq_deriv

omit [FiniteDimensional ℝ E'] in
/-- A curve whose coordinates in some chart have nonzero derivative has nonzero velocity. -/
lemma curveVelocity_ne_zero_of_deriv_chart {γ : ℝ → M} {t : ℝ} {y : M}
    (h : MDifferentiableAt 𝓘(ℝ) J γ t) (hy : γ t ∈ (extChartAt J y).source)
    (hd : deriv (fun u => extChartAt J y (γ u)) t ≠ 0) : curveVelocity J γ t ≠ 0 := by
  intro hv
  have hψ : MDifferentiableAt J 𝓘(ℝ, E') (extChartAt J y) (γ t) :=
    (contMDiffAt_extChartAt' (n := ∞) (extChartAt_source J y ▸ hy)).mdifferentiableAt (by simp)
  refine hd ?_
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
    show (fun u => extChartAt J y (γ u)) = extChartAt J y ∘ γ from rfl, mfderiv_comp t hψ h]
  exact (congrArg (fun v => mfderiv J 𝓘(ℝ, E') (extChartAt J y) (γ t) v) hv).trans
    (ContinuousLinearMap.map_zero _)

namespace SurfaceFamily

variable {A : FibreAtlas I J hM o p} (G : SurfaceFamily A) {n : ℕ} (W : Fin n → A.Disc)

/-- The coefficients of a perturbation by the pushes in `n` discs. -/
abbrev Coefficients (n : ℕ) : Type := Fin n → PerturbCoefficients G.numComponents

/-- The parameters of the pushes at a time and a parameter. -/
def pushParam (q : G.Coefficients n) (i : Fin G.numComponents) (z : ℝ × ℝ) : Fin n → ℝ × ℝ :=
  fun a => perturbDeriv 0 (q a) i z

/-- The perturbed components. -/
def perturbCurve (q : G.Coefficients n) (i : Fin G.numComponents) (z : ℝ × ℝ) : M :=
  FibreAtlas.pushes W (G.pushParam q i z) (G.curve i z)

omit [IsManifold I ∞ F] [T2Space F] in
/-- The parameters of the pushes are smooth in the coefficients and the point together. -/
lemma contDiff_pushParam (i : Fin G.numComponents) :
    ContDiff ℝ ∞ fun x : G.Coefficients n × ℝ × ℝ => G.pushParam x.1 i x.2 :=
  contDiff_pi.2 fun a => (contDiff_perturbDeriv_uncurry 0 i).comp
    (((contDiff_apply ℝ (PerturbCoefficients G.numComponents) a).comp contDiff_fst).prodMk
      contDiff_snd)

omit [IsManifold I ∞ F] [T2Space F] in
/-- The zero perturbation changes nothing. -/
lemma perturbCurve_zero (i : Fin G.numComponents) : G.perturbCurve W 0 i = G.curve i := by
  funext z
  rw [perturbCurve, show G.pushParam (0 : G.Coefficients n) i z = 0 from funext fun a => by
    simp [pushParam, perturbDeriv, trigDeriv], FibreAtlas.pushes_zero]

/-- The perturbed components are smooth in the coefficients and the point together. -/
lemma contMDiff_perturbCurve_uncurry (i : Fin G.numComponents) :
    ContMDiff 𝓘(ℝ, G.Coefficients n × ℝ × ℝ) J ∞
      fun x : G.Coefficients n × ℝ × ℝ => G.perturbCurve W x.1 i x.2 :=
  (FibreAtlas.contMDiff_pushes W).comp ((G.contDiff_pushParam i).contMDiff.prodMk
    ((G.contMDiff i).comp contDiff_snd.contMDiff))

/-- Each perturbed component is smooth. -/
lemma contMDiff_perturbCurve (q : G.Coefficients n) (i : Fin G.numComponents) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (G.perturbCurve W q i) :=
  (G.contMDiff_perturbCurve_uncurry W i).comp (contDiff_const.prodMk contDiff_id).contMDiff

omit [IsManifold I ∞ F] [T2Space F] in
/-- The perturbed components have period one. -/
lemma periodic_perturbCurve (q : G.Coefficients n) (i : Fin G.numComponents) (τ t : ℝ) :
    G.perturbCurve W q i (τ, t + 1) = G.perturbCurve W q i (τ, t) := by
  rw [perturbCurve, perturbCurve, G.periodic i τ t]
  congr 1
  funext a
  simp [pushParam, perturbDeriv, periodic_trigDeriv 0 (q a).1 i t,
    periodic_trigDeriv 0 (q a).2 i t]

omit [IsManifold I ∞ F] [T2Space F] in
/-- At the times `0` and `1` nothing changes. -/
lemma perturbCurve_of_mul_eq_zero (q : G.Coefficients n) (i : Fin G.numComponents) {τ : ℝ}
    (h : τ * (1 - τ) = 0) (t : ℝ) : G.perturbCurve W q i (τ, t) = G.curve i (τ, t) := by
  rw [perturbCurve, show G.pushParam q i (τ, t) = 0 from funext fun a => by
    simp [pushParam, perturbDeriv, h], FibreAtlas.pushes_zero]

/-- A perturbation keeps the moving link embedded and immersed. -/
def IsAdmissible (q : G.Coefficients n) : Prop :=
  (∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j s t, G.perturbCurve W q i (τ, s) = G.perturbCurve W q j (τ, t) →
    i = j ∧ ∃ k : ℤ, t = s + k) ∧
  ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i t, curveVelocity J (fun u => G.perturbCurve W q i (τ, u)) t ≠ 0

variable {W}

/-- The perturbed moving link. -/
def perturb (q : G.Coefficients n) (h : G.IsAdmissible W q) : SurfaceFamily A where
  numComponents := G.numComponents
  curve := G.perturbCurve W q
  contMDiff := G.contMDiff_perturbCurve W q
  periodic := G.periodic_perturbCurve W q
  isInteriorPoint τ hτ i t := FibreAtlas.isInteriorPoint_pushes W _ (G.isInteriorPoint τ hτ i t)
  injective := h.1
  immersed := h.2

variable (W)

/-- At each parameter of an interior time a linear form on coordinates sees the velocity of all
small perturbations nearby. -/
lemma exists_form {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin G.numComponents) (s : ℝ) :
    ∃ (Λ : E' →L[ℝ] ℝ) (O : Set (G.Coefficients n × ℝ × ℝ)), IsOpen O ∧ (0, τ, s) ∈ O ∧
      ∀ x ∈ O, G.perturbCurve W x.1 i x.2 ∈ (extChartAt J (G.curve i (τ, s))).source ∧
        DifferentiableAt ℝ
          (fun u => extChartAt J (G.curve i (τ, s)) (G.perturbCurve W x.1 i (x.2.1, u))) x.2.2 ∧
        Λ (deriv (fun u => extChartAt J (G.curve i (τ, s)) (G.perturbCurve W x.1 i (x.2.1, u)))
          x.2.2) ≠ 0 := by
  set e := extChartAt J (G.curve i (τ, s)) with he
  set O₁ : Set (G.Coefficients n × ℝ × ℝ) :=
    (fun x => G.perturbCurve W x.1 i x.2) ⁻¹' e.source
  have hO₁ : IsOpen O₁ := (isOpen_extChartAt_source _).preimage
    (G.contMDiff_perturbCurve_uncurry W i).continuous
  set C : G.Coefficients n × ℝ × ℝ → E' := fun x => e (G.perturbCurve W x.1 i x.2)
  have hC : ContDiffOn ℝ ∞ C O₁ := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (n := ∞)).comp (G.contMDiff_perturbCurve_uncurry W i).contMDiffOn
      fun x hx => extChartAt_source J (G.curve i (τ, s)) ▸ hx)
  have hd : ∀ x ∈ O₁, HasDerivAt (fun u => C (x.1, x.2.1, u)) (fderiv ℝ C x (0, 0, 1)) x.2.2 :=
    fun x hx => ((hC.contDiffAt (hO₁.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt (f := fun u => (x.1, x.2.1, u)) x.2.2
        ((hasDerivAt_const x.2.2 x.1).prodMk
          ((hasDerivAt_const x.2.2 x.2.1).prodMk (hasDerivAt_id x.2.2)))
  have h₀ : (0, τ, s) ∈ O₁ := by
    simp only [O₁, mem_preimage, perturbCurve_zero]
    exact mem_extChartAt_source _
  have hne : fderiv ℝ C (0, τ, s) (0, 0, 1) ≠ 0 := by
    rw [← (hd _ h₀).deriv]
    have hm : MDifferentiableAt 𝓘(ℝ) J (fun u => G.curve i (τ, u)) s :=
      ((G.contMDiff i).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable
        (by simp) _
    show deriv (fun u => e (G.perturbCurve W 0 i (τ, u))) s ≠ 0
    rw [perturbCurve_zero, he]
    exact fun h => G.immersed τ hτ i s ((curveVelocity_eq_deriv_chart hm).trans h)
  obtain ⟨Λ, hΛ'⟩ : ∃ Λ : E' →L[ℝ] ℝ, Λ (fderiv ℝ C (0, τ, s) (0, 0, 1)) ≠ 0 := by
    by_contra! h
    exact hne ((Module.finBasis ℝ E').ext_elem fun k => by
      simpa using h (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E').coord k)))
  have hc : ContinuousOn (fun x => Λ (fderiv ℝ C x (0, 0, 1))) O₁ :=
    Λ.continuous.comp_continuousOn
      ((hC.continuousOn_fderiv_of_isOpen hO₁ (by simp)).clm_apply continuousOn_const)
  refine ⟨Λ, _, hc.isOpen_inter_preimage hO₁ isOpen_compl_singleton, ⟨h₀, hΛ'⟩, fun x hx => ?_⟩
  refine ⟨hx.1, (hd x hx.1).differentiableAt, ?_⟩
  rw [show deriv (fun u => e (G.perturbCurve W x.1 i (x.2.1, u))) x.2.2 = _ from (hd x hx.1).deriv]
  exact hx.2

/-- All small perturbations are admissible. -/
theorem eventually_isAdmissible [T2Space M] :
    ∀ᶠ q in 𝓝 (0 : G.Coefficients n), G.IsAdmissible W q := by
  have hI : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hcont := fun i => (G.contMDiff_perturbCurve_uncurry W i).continuous
  have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hinj : ∀ᶠ q in 𝓝 (0 : G.Coefficients n), ∀ i j,
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      G.perturbCurve W q i (w.1, w.2.1) = G.perturbCurve W q j (w.1, w.2.2) →
        i = j ∧ ∃ k : ℤ, w.2.2 = w.2.1 + k := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      hcpt.eventually_forall_of_forall_eventually fun ⟨τ, s, t⟩ ⟨hτ, hs, ht⟩ => ?_
    by_cases h : G.curve i (τ, s) = G.curve j (τ, t)
    · obtain ⟨rfl, k, rfl⟩ := G.injective τ hτ i j s t h
      obtain ⟨Λ, O, hO, hmem, hform⟩ := G.exists_form W hτ i s
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
      have hmap₁ : Tendsto (fun x : G.Coefficients n × ℝ × ℝ × ℝ => (x.1, x.2.1, x.2.2.1))
          (𝓝 (0, τ, s, s + k)) (𝓝 (0, τ, s)) :=
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))).tendsto _
      have hmap₂ : Tendsto (fun x : G.Coefficients n × ℝ × ℝ × ℝ =>
          (x.1, x.2.1, x.2.2.2 - (k : ℝ))) (𝓝 (0, τ, s, s + k)) (𝓝 (0, τ, s)) := by
        have : Continuous fun x : G.Coefficients n × ℝ × ℝ × ℝ =>
            (x.1, x.2.1, x.2.2.2 - (k : ℝ)) := by fun_prop
        simpa using this.tendsto (0, τ, s, s + k)
      filter_upwards [hmap₁.eventually (Metric.ball_mem_nhds _ hr),
        hmap₂.eventually (Metric.ball_mem_nhds _ hr)] with x h₁ h₂ he
      obtain ⟨q, τ', a, c⟩ := x
      dsimp only at h₁ h₂ he ⊢
      refine ⟨rfl, k, ?_⟩
      have hper : Function.Periodic (fun u => G.perturbCurve W q i (τ', u)) 1 :=
        G.periodic_perturbCurve W q i τ'
      have he' : G.perturbCurve W q i (τ', a) = G.perturbCurve W q i (τ', c - k) := by
        rw [he]
        simpa using (hper.sub_int_mul_eq k (x := c)).symm
      let φ : ℝ → ℝ := fun u =>
        Λ (extChartAt J (G.curve i (τ, s)) (G.perturbCurve W q i (τ', u)))
      have key : ∀ a b, (q, τ', a) ∈ Metric.ball (0, τ, s) r →
          (q, τ', b) ∈ Metric.ball (0, τ, s) r → a < b → φ a ≠ φ b := by
        intro a b ha hb hab he
        have hIcc : ∀ u ∈ Icc a b, (q, τ', u) ∈ O := fun u hu => hball (by
          simp only [← ball_prod_same, mem_prod] at ha hb ⊢
          exact ⟨ha.1, ha.2.1, (convex_ball s r).ordConnected.out ha.2.2 hb.2.2 hu⟩)
        have hd : ∀ u ∈ Icc a b, HasDerivAt φ (Λ (deriv (fun v => extChartAt J (G.curve i (τ, s))
            (G.perturbCurve W q i (τ', v))) u)) u := fun u hu =>
          Λ.hasFDerivAt.comp_hasDerivAt u (hform _ (hIcc u hu)).2.1.hasDerivAt
        obtain ⟨u, hu, hu₀⟩ := exists_hasDerivAt_eq_zero hab
          (fun u hu => (hd u hu).continuousAt.continuousWithinAt) he
          fun u hu => hd u (Ioo_subset_Icc_self hu)
        exact (hform _ (hIcc u (Ioo_subset_Icc_self hu))).2.2 hu₀
      rcases lt_trichotomy a (c - k) with hlt | heq | hlt
      · exact absurd (by simp only [φ, he']) (key _ _ h₁ h₂ hlt)
      · linarith
      · exact absurd (by simp only [φ, he']) (key _ _ h₂ h₁ hlt)
    · have hc₁ : Continuous fun x : G.Coefficients n × ℝ × ℝ × ℝ =>
          G.perturbCurve W x.1 i (x.2.1, x.2.2.1) :=
        (hcont i).comp (f := fun x : G.Coefficients n × ℝ × ℝ × ℝ => (x.1, x.2.1, x.2.2.1))
          (by fun_prop)
      have hc₂ : Continuous fun x : G.Coefficients n × ℝ × ℝ × ℝ =>
          G.perturbCurve W x.1 j (x.2.1, x.2.2.2) :=
        (hcont j).comp (f := fun x : G.Coefficients n × ℝ × ℝ × ℝ => (x.1, x.2.1, x.2.2.2))
          (by fun_prop)
      filter_upwards [(isOpen_ne_fun hc₁ hc₂).mem_nhds
        (show (0, τ, s, t) ∈ {x | _ ≠ _} by simpa [perturbCurve_zero] using h)] with x hx he
      exact absurd he hx
  have himm : ∀ᶠ q in 𝓝 (0 : G.Coefficients n), ∀ i, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      curveVelocity J (fun u => G.perturbCurve W q i (w.1, u)) w.2 ≠ 0 := by
    refine eventually_all.2 fun i => (isCompact_Icc.prod isCompact_Icc
      ).eventually_forall_of_forall_eventually fun ⟨τ, t⟩ ⟨hτ, ht⟩ => ?_
    obtain ⟨Λ, O, hO, hmem, hform⟩ := G.exists_form W hτ i t
    filter_upwards [hO.mem_nhds hmem] with x hx
    obtain ⟨hsrc, -, hΛ⟩ := hform x hx
    exact curveVelocity_ne_zero_of_deriv_chart
      (((G.contMDiff_perturbCurve W x.1 i).comp
        (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable (by simp) _) hsrc
      fun h => hΛ (by rw [h, map_zero])
  filter_upwards [hinj, himm] with q hq hq'
  have hper : ∀ l τ, Function.Periodic (fun v => G.perturbCurve W q l (τ, v)) 1 :=
    fun l τ => G.periodic_perturbCurve W q l τ
  have hfr : ∀ l τ u, G.perturbCurve W q l (τ, Int.fract u) = G.perturbCurve W q l (τ, u) :=
    fun l τ u => by simpa using (hper l τ).sub_int_mul_eq ⌊u⌋ (x := u)
  refine ⟨fun τ hτ i j s t he => ?_, fun τ hτ i t => ?_⟩
  · obtain ⟨rfl, k, hk⟩ := hq i j (τ, Int.fract s, Int.fract t) ⟨hτ, hI s, hI t⟩
      (by simp only [hfr, he])
    refine ⟨rfl, k + ⌊t⌋ - ⌊s⌋, ?_⟩
    simp only [Int.fract] at hk
    push_cast
    linarith
  · have h := hq' i (τ, Int.fract t) ⟨hτ, hI t⟩
    have hm : ∀ v, MDifferentiableAt 𝓘(ℝ) J (fun u => G.perturbCurve W q i (τ, u)) v := fun v =>
      ((G.contMDiff_perturbCurve W q i).comp
        (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable (by simp) v
    rw [ne_eq, curveVelocity_eq_deriv_chart (hm _), hfr] at h
    rw [ne_eq, curveVelocity_eq_deriv_chart (hm _)]
    have hd := deriv_comp_add_const (fun u => extChartAt J
      (G.perturbCurve W q i (τ, t)) (G.perturbCurve W q i (τ, u))) (⌊t⌋ : ℝ) (Int.fract t)
    simp only [show ∀ u, G.perturbCurve W q i (τ, u + (⌊t⌋ : ℝ)) = G.perturbCurve W q i (τ, u) from
      fun u => by simpa using ((hper i τ).int_mul ⌊t⌋) u, Int.fract_add_floor] at hd
    rwa [← hd]

end SurfaceFamily

end Canon
