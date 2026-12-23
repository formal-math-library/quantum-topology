/-
A short isotopy run to a varying time near a cone-locus.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Displacement
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.FrameIsotopy
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.StraightFrame
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Scale

/-!
# A short isotopy run to a varying time near a cone-locus

For a short time an isotopy is, near part of the cone-locus of a chart, a move along the
cone-locus after an isotopy which fixes it.  Running both to the times `lam * σ`, for a cut-off
`σ`, gives an isotopy near the cone-locus which is the given one where `σ` is one, stands still
where `σ` is zero and wherever the given one does, and keeps the cone-locus.

## Main results

* `Topology.Conical.exists_radius_of_eventually`.
* `Topology.BasicChart.exists_straightened`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

open Conical PartialFamily

/-- A property which holds near a point of a cone-locus holds on a box around it. -/
theorem Conical.exists_radius_of_eventually {E F Z : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [TopologicalSpace Z] [CompactSpace Z] {e : E} {q : F}
    {p : E × (F × OpenCone Z) → Prop} (h : ∀ᶠ w in 𝓝 (e, (q, OpenCone.apex)), p w) :
    ∃ ρ > 0, ∀ᶠ e' in 𝓝 e, ∀ x : F × OpenCone Z, ‖x.1 - q‖ ≤ ρ →
      (OpenCone.radius x.2 : ℝ) ≤ ρ → p (e', x) := by
  obtain ⟨Ne, hNe, N, hN, hsub⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨Nq, hNq, Nc, hNc, hsub'⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨ε, hε, hεq⟩ := Metric.mem_nhds_iff.1 hNq
  have hc : ∀ᶠ c in Filter.comap (fun c : OpenCone Z => (OpenCone.radius c : ℝ)) (𝓝 0), c ∈ Nc := by
    refine (OpenCone.tendsto_nhds_apex (f := id) ?_).eventually hNc
    rw [← NNReal.tendsto_coe, NNReal.coe_zero]
    exact tendsto_comap
  obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.1 hc
  obtain ⟨ε', hε', hεV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min (ε / 2) (ε' / 2), by positivity, mem_of_superset hNe fun e' he' x hx hx' => ?_⟩
  refine hsub ⟨he', hsub' ⟨hεq ?_, hVsub (hεV ?_)⟩⟩
  · exact mem_ball_iff_norm.2 ((hx.trans (min_le_left _ _)).trans_lt (half_lt_self hε))
  · rw [mem_ball_zero_iff, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact (hx'.trans (min_le_right _ _)).trans_lt (half_lt_self hε')

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}

/-- **A short isotopy run to a varying time near a cone-locus.** -/
theorem BasicChart.exists_straightened (hφ : φ ∈ Y.charts)
    (hCE : ControlledExtensionIn Y (φ.map '' {x | x.2 ≠ OpenCone.apex}))
    {H : PartialFamily (ℝ × E) Y} (hH : H.StartsAtId) {K₁ K₅ : Set E} (hK₁ : IsCompact K₁)
    (hK₅ : IsCompact K₅) (hK : K₁ ⊆ interior K₅) (q₀ : EuclideanSpace ℝ (Fin φ.dim)) {ρ : ℝ}
    (hρ : 0 < ρ) {r₀ : ℝ≥0} (hr₀ : 0 < r₀) {W : Set (E × Y.carrier)} (hW : IsOpen W)
    (hbox : ∀ e ∈ K₅, ∀ x : φ.Basic, x.1 ∈ Metric.closedBall q₀ (6 * ρ) →
      OpenCone.radius x.2 ≤ r₀ → (e, φ.map x) ∈ W ∩ H.sourceAtZero)
    {A : Set (E × Y.carrier)} (hA : H.FixedNear A) :
    ∃ T ∈ Ioc (0 : ℝ) 1, ∃ G : PartialFamily (ℝ × E) Y,
      ∃ S : Set (E × EuclideanSpace ℝ (Fin φ.dim)), IsOpen S ∧ IsCompact (closure S) ∧
      K₁ ×ˢ Metric.closedBall q₀ ρ ⊆ S ∧ G.StartsAtId ∧
      (∀ z ∈ S, ∀ τ ∈ Icc (0 : ℝ) 1, ∃ q,
        G.fn ((τ, z.1), φ.map (z.2, OpenCone.apex)) = φ.map (q, OpenCone.apex) ∧
          (z.1, q) ∈ S ∧ (z.1, φ.map (q, OpenCone.apex)) ∈ W) ∧
      (∀ z ∈ closure S, ∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)),
        ∀ τ ∈ Icc (0 : ℝ) 1, ((τ, w.1), φ.map w.2) ∈ G.source ∧
          (w.2.2 ≠ OpenCone.apex →
            G.fn ((τ, w.1), φ.map w.2) ∈ φ.map '' {x | x.2 ≠ OpenCone.apex})) ∧
      (∀ z ∈ closure S, z ∉ S ∨ (z.1, φ.map (z.2, OpenCone.apex)) ∈ A →
        ∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)),
          ∀ τ ∈ Icc (0 : ℝ) 1, G.fn ((τ, w.1), φ.map w.2) = φ.map w.2) ∧
      (∀ z ∈ closure S, ∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)),
        (H.scale T).clamp.TrivialAt w.1 →
          ∀ τ ∈ Icc (0 : ℝ) 1, G.fn ((τ, w.1), φ.map w.2) = φ.map w.2) ∧
      (∀ z ∈ K₁ ×ˢ Metric.closedBall q₀ ρ, ∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)),
        ∀ τ ∈ Icc (0 : ℝ) 1,
          G.fn ((τ, w.1), φ.map w.2) = (H.scale T).clamp.fn ((τ, w.1), φ.map w.2)) ∧
      ∀ e ∈ K₁, ∀ x : φ.Basic, x.1 ∈ Metric.closedBall q₀ ρ → OpenCone.radius x.2 ≤ r₀ →
        ∀ τ ∈ Icc (0 : ℝ) 1, ((T * τ, e), φ.map x) ∈ H.source ∧
          (e, H.fn ((T * τ, e), φ.map x)) ∈ W ∧
          (x.2 ≠ OpenCone.apex →
            H.fn ((T * τ, e), φ.map x) ∈ φ.map '' {x | x.2 ≠ OpenCone.apex}) := by
  have := Y.str.compactSpace_link hφ
  have hemb := Y.str.isOpenEmbedding_map hφ
  obtain ⟨K₂, hK₂, hK12, hK25⟩ := exists_compact_between hK₁ isOpen_interior hK
  obtain ⟨K₃, hK₃, hK23, hK35⟩ := exists_compact_between hK₂ isOpen_interior hK25
  obtain ⟨K₄, hK₄, hK34, hK45⟩ := exists_compact_between hK₃ isOpen_interior hK35
  obtain ⟨σ, hσ, hσI, hσ1, Cσ, hCσ, hCσsub, hσ0⟩ := Manifold.exists_contDiff_eq_one_near
    (hK₁.prod (isCompact_closedBall q₀ ρ)) (isOpen_interior.prod Metric.isOpen_ball)
    (prod_mono hK12 (Metric.closedBall_subset_ball (by linarith : ρ < 2 * ρ)))
  have hσc := hσ.continuous
  have hσ01 : ∀ z, |σ z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [(hσI z).1], (hσI z).2⟩
  obtain ⟨a, ha, v, hv, hvout, hv0, hvH, hbox', hpunct⟩ :=
    φ.exists_displacement hφ hH hK₅ hK₄ hK45 q₀ hρ hW hbox
  obtain ⟨χ, hχ, -, hχ1, Cχ, hCχ, -, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)) isOpen_univ (subset_univ _)
  have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  let f₀ : ℝ × (E × EuclideanSpace ℝ (Fin φ.dim)) → EuclideanSpace ℝ (Fin φ.dim) := fun x =>
    v ((x.1, x.2.1), x.2.2)
  have hf₀ : ContDiff ℝ (⊤ : ℕ∞) f₀ := by fun_prop
  let f₁ : ℝ × ((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) → EuclideanSpace ℝ (Fin φ.dim) := fun x =>
    v ((x.1 * Real.smoothTransition (χ x.2.1.1 * x.2.1.1 * σ (x.2.1.2, x.2.2)), x.2.1.2), x.2.2)
  have hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁ := by
    refine hv.comp (((contDiff_fst.mul (hst.comp ?_)).prodMk (by fun_prop)).prodMk (by fun_prop))
    fun_prop
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1
    ((eventually_small_lipschitz hf₀ (hK₅.prod (isCompact_closedBall q₀ (6 * ρ)))
      (fun t z hz => hvout t _ _ hz) (fun z => hv0 _ _) (η := ρ / 2) (half_pos hρ)).and
    (eventually_small_lipschitz hf₁
      ((hCχ.prod hK₅).prod (isCompact_closedBall q₀ (6 * ρ)))
      (fun t z hz => by
        by_cases hc : z.1.1 ∈ Cχ
        · exact hvout _ _ _ fun h => hz ⟨⟨hc, h.1⟩, h.2⟩
        · simp [f₁, hχ0 _ hc, hv0])
      (fun z => by simp [f₁, hv0]) (η := ρ / 2) (half_pos hρ)))
  set T := min (min 1 a) (ε / 2)
  have hT : 0 < T := lt_min (lt_min one_pos ha) (half_pos hε)
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, T * s ∈ Icc (-a) a ∧ T * s ∈ Metric.ball (0 : ℝ) ε := by
    intro s hs
    have h1 : T * s ≤ T := mul_le_of_le_one_right hT.le hs.2
    have h2 : (0 : ℝ) ≤ T * s := mul_nonneg hT.le hs.1
    refine ⟨⟨by linarith, h1.trans ((min_le_left _ _).trans (min_le_right _ _))⟩, ?_⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg h2]
    exact (h1.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hsT : ∀ s : ℝ, T * Real.smoothTransition s ∈ Icc (-a) a ∧
      T * Real.smoothTransition s ∈ Metric.ball (0 : ℝ) ε := fun s =>
    hball _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hTball : T ∈ Metric.ball (0 : ℝ) ε := by
    simpa using (hball 1 (right_mem_Icc.2 zero_le_one)).2
  set H₁ := (H.scale T).clamp with hH₁
  have hH₁0 : H₁.StartsAtId := (hH.scale T).clamp
  -- the straightened isotopy
  let δ₀ : (ℝ × E) × EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin φ.dim) := fun p =>
    v ((T * Real.smoothTransition p.1.1, p.1.2), p.2)
  have hδ₀ : ContDiff ℝ (⊤ : ℕ∞) δ₀ :=
    hv.comp ((((contDiff_const.mul (hst.comp contDiff_fst.fst))).prodMk contDiff_fst.snd).prodMk
      contDiff_snd)
  obtain ⟨F, hFU, hFB, hFr, hFfn⟩ := φ.exists_straightFrame hφ hH₁0 hδ₀
    (fun p => (hεsub (hsT p.1).2).1.1 p.2) (fun e q => by simp [δ₀, hv0]) (η := ρ / 2)
    (fun z => (hεsub (hsT z.1.1).2).1.2 (z.1.2, z.2)) (isOpen_interior (s := K₄)) (q₀ := q₀)
    (b := 5 * ρ) hr₀
    (fun τ e he q hq => hvH _ (hsT τ).1 e (interior_subset he) q (Metric.ball_subset_closedBall hq))
    fun τ e he x hx hx' => by
      obtain ⟨⟨h1, h2, -⟩, h3⟩ := hbox' _ (hsT τ).1 e (interior_subset (hK45 (interior_subset he)))
        x (Metric.closedBall_subset_closedBall (by linarith) hx) hx'.le
      exact ⟨⟨h1, h2⟩, h3⟩
  have hσ' : HasCompactSupport σ := HasCompactSupport.intro hCσ hσ0
  obtain ⟨G₀, hG₀, hG₀r, hG₀l, hG₀s⟩ := F.exists_isotopy hCE hK₃ (hFU ▸ hK34)
    (isCompact_closedBall q₀ (4 * ρ)) (hFB ▸ Metric.closedBall_subset_ball (by linarith))
    hσ hσ' hσ01
  rw [interior_closedBall q₀ (by positivity : 4 * ρ ≠ 0)] at hG₀l hG₀s
  -- the move along the cone-locus
  let δ₁ : (ℝ × E) × EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin φ.dim) := fun p =>
    f₁ (T, p)
  obtain ⟨L, hLs, -, hL⟩ := φ.exists_baseMove hφ δ₁ (hf₁.comp (contDiff_const.prodMk contDiff_id))
    (hεsub hTball).2.1
  have hδ₁η : ∀ p, ‖δ₁ p‖ ≤ ρ / 2 := (hεsub hTball).2.2
  let G := G₀.trans L
  have hGsrc : ∀ {z}, z ∈ G₀.source → z ∈ G.source := fun {z} hz =>
    mem_trans_source.2 ⟨hz, hLs ▸ ⟨trivial, (hG₀r z hz).2⟩⟩
  have hGfn : ∀ (p : ℝ × E) (y : Y.carrier) (w : φ.Basic), (p, y) ∈ G₀.source →
      G₀.fn (p, y) = φ.map w → G.fn (p, y) = φ.map (w.1 + δ₁ (p, w.1), w.2) :=
    fun p y w hs hw => (fn_trans hs).trans ((congrArg (fun y => L.fn (p, y)) hw).trans (hL p w))
  have hδ₁ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ e q,
      δ₁ ((τ, e), q) = v ((T * Real.smoothTransition (τ * σ (e, q)), e), q) := fun τ hτ e q => by
    simp [δ₁, f₁, hχ1.self_of_nhdsSet τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
  have hτ2 : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∈ Ioo (-2 : ℝ) 2 := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  set S : Set (E × EuclideanSpace ℝ (Fin φ.dim)) := interior K₂ ×ˢ Metric.ball q₀ (3 * ρ)
  have hScl : closure S ⊆ K₂ ×ˢ Metric.closedBall q₀ (3 * ρ) :=
    closure_minimal (prod_mono interior_subset Metric.ball_subset_closedBall)
      (hK₂.prod (isCompact_closedBall _ _)).isClosed
  have hS3 : ∀ z ∈ closure S, z.1 ∈ interior K₃ ∧ z.2 ∈ Metric.ball q₀ (4 * ρ) := fun z hz =>
    ⟨hK23 (hScl hz).1, Metric.closedBall_subset_ball (by linarith) (hScl hz).2⟩
  have hS4 : ∀ z ∈ closure S, z.1 ∈ interior K₄ ∧ z.2 ∈ Metric.ball q₀ (5 * ρ) := fun z hz =>
    ⟨hK34 (interior_subset (hS3 z hz).1),
      Metric.ball_subset_ball (by linarith) (hS3 z hz).2⟩
  have hG₀z : ∀ z ∈ closure S, ∀ τ ∈ Icc (0 : ℝ) 1,
      ((τ, z.1), φ.map (z.2, OpenCone.apex)) ∈ G₀.source ∧
        G₀.fn ((τ, z.1), φ.map (z.2, OpenCone.apex)) = φ.map (z.2, OpenCone.apex) :=
    fun z hz τ hτ => hG₀l τ (hτ2 τ hτ) z.1 (hS3 z hz).1 z.2 (hS3 z hz).2
  -- near a point of the cone-locus
  have hnear : ∀ z ∈ closure S, ∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)),
      w.1 ∈ interior K₄ ∧ w.2.1 ∈ Metric.ball q₀ (5 * ρ) ∧ OpenCone.radius w.2.2 < r₀ :=
    fun z hz => (isOpen_interior.prod (Metric.isOpen_ball.prod
      (isOpen_Iio.preimage OpenCone.continuous_radius))).mem_nhds
        ⟨(hS4 z hz).1, (hS4 z hz).2, by simpa using hr₀⟩
  have hFid : ∀ (τ : ℝ) (e : E) (x : φ.Basic), e ∈ interior K₄ → x.1 ∈ Metric.ball q₀ (5 * ρ) →
      OpenCone.radius x.2 < r₀ → H₁.fn ((τ, e), φ.map x) = φ.map x →
      H₁.fn ((τ, e), φ.map (x.1, OpenCone.apex)) = φ.map (x.1, OpenCone.apex) →
      F.family.fn ((τ, e), φ.map x) = φ.map x := fun τ e x he hx hr h1 h2 => by
    refine hFfn τ e he x hx hr x ?_
    have h3 := (hvH _ (hsT τ).1 e (interior_subset he) x.1
      (Metric.ball_subset_closedBall hx)).symm.trans h2
    have h4 : x.1 + δ₀ ((τ, e), x.1) = x.1 := congrArg Prod.fst (hemb.injective h3)
    rw [h4]
    exact h1
  have hLid : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (e : E) (x : φ.Basic), e ∈ interior K₄ →
      x.1 ∈ Metric.ball q₀ (5 * ρ) →
      H₁.fn ((τ * σ (e, x.1), e), φ.map (x.1, OpenCone.apex)) = φ.map (x.1, OpenCone.apex) →
      δ₁ ((τ, e), x.1) = 0 := fun τ hτ e x he hx h => by
    have h3 := (hvH _ (hsT (τ * σ (e, x.1))).1 e (interior_subset he) x.1
      (Metric.ball_subset_closedBall hx)).symm.trans h
    rw [hδ₁ τ hτ]
    exact add_eq_left.1 (congrArg Prod.fst (hemb.injective h3))
  -- stillness where the given isotopy stands still
  have hkey : ∀ z ∈ closure S, ∀ ρ' > 0, ρ' ≤ ρ → ρ' < r₀ → ∀ Q : E → Prop,
      (∀ e, e ∈ interior K₄ → Q e → ∀ x : φ.Basic, ‖x.1 - z.2‖ ≤ ρ' →
        (OpenCone.radius x.2 : ℝ) ≤ ρ' → ∀ τ : ℝ, H₁.fn ((τ, e), φ.map x) = φ.map x) →
      ∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)),
        Q w.1 → ∀ τ ∈ Icc (0 : ℝ) 1, G.fn ((τ, w.1), φ.map w.2) = φ.map w.2 := by
    intro z hz ρ' hρ' hρρ hρr Q hQ
    filter_upwards [hG₀s z.1 (hS3 z hz).1 z.2 (hS3 z hz).2 ρ' hρ', hnear z hz,
      (continuous_snd.fst.tendsto' (z.1, ((z.2, OpenCone.apex) : φ.Basic)) z.2 rfl).eventually
        (Metric.closedBall_mem_nhds z.2 hρ'),
      ((NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd.snd)).tendsto'
        (z.1, ((z.2, OpenCone.apex) : φ.Basic)) (0 : ℝ) (by simp)).eventually
          (eventually_le_nhds hρ')] with w hw ⟨hwe, hwq, hwr⟩ hwz hwρ hwQ τ hτ
    have hbase : ∀ q, ‖q - z.2‖ ≤ ρ' → q ∈ Metric.ball q₀ (5 * ρ) := fun q hq =>
      mem_ball_iff_norm.2 ((norm_sub_le_norm_sub_add_norm_sub q z.2 q₀).trans_lt (by
        have := mem_closedBall_iff_norm.1 (hScl hz).2
        linarith))
    have hid : ∀ (τ : ℝ) (x : φ.Basic), ‖x.1 - z.2‖ ≤ ρ' → (OpenCone.radius x.2 : ℝ) ≤ ρ' →
        F.family.fn ((τ, w.1), φ.map x) = φ.map x := fun τ x hx hx' =>
      hFid τ w.1 x hwe (hbase _ hx) (NNReal.coe_lt_coe.1 (hx'.trans_lt hρr))
        (hQ w.1 hwe hwQ x hx hx' τ)
        (hQ w.1 hwe hwQ (x.1, OpenCone.apex) hx (by simpa using hρ'.le) τ)
    obtain ⟨hs, hv'⟩ := hw (fun q' _ q'' _ x hx hx' lam _ =>
      (hid _ x hx hx').trans (hid _ x hx hx').symm) τ (hτ2 τ hτ)
    have hwz' := mem_closedBall_iff_norm.1 hwz
    rw [hid _ w.2 hwz' hwρ] at hv'
    rw [hGfn _ _ w.2 hs hv', hLid τ hτ w.1 w.2 hwe hwq
      (hQ w.1 hwe hwQ (w.2.1, OpenCone.apex) hwz' (by simpa using hρ'.le) _), add_zero]
  have hS : IsOpen S := isOpen_interior.prod Metric.isOpen_ball
  refine ⟨T, ⟨hT, (min_le_left _ _).trans (min_le_left _ _)⟩, G, S, hS,
    (hK₂.prod (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hScl,
    prod_mono hK12 (Metric.closedBall_subset_ball (by linarith)), fun e y hy => ?_,
    fun z hz τ hτ => ?_, fun z hz => ?_, fun z hz h => ?_, fun z hz => ?_, fun z hz => ?_,
    fun e he x hx hx' τ hτ => ?_⟩
  · have hy' := (mem_trans_source.1 hy).1
    obtain ⟨⟨x, rfl⟩, -⟩ := hG₀r _ hy'
    rw [hGfn _ _ x hy' (hG₀ e _ hy'), hδ₁ 0 (left_mem_Icc.2 zero_le_one)]
    simp [hv0]
  · obtain ⟨hs, hv'⟩ := hG₀z z (subset_closure hz) τ hτ
    refine ⟨_, hGfn _ _ (z.2, OpenCone.apex) hs hv', ⟨hz.1, ?_⟩, ?_⟩
    · by_cases hσz : z ∈ Cσ
      · refine mem_ball_iff_norm.2 ?_
        show ‖z.2 + δ₁ ((τ, z.1), z.2) - q₀‖ < 3 * ρ
        rw [add_sub_right_comm]
        refine (norm_add_le _ _).trans_lt ?_
        linarith [mem_ball_iff_norm.1 (hCσsub hσz).2, hδ₁η ((τ, z.1), z.2)]
      · show z.2 + δ₁ ((τ, z.1), z.2) ∈ _
        rw [hδ₁ τ hτ, show σ (z.1, z.2) = 0 from hσ0 z hσz]
        simpa [hv0] using hz.2
    · refine (hbox z.1 (interior_subset (hK45 (interior_subset (hS4 z (subset_closure hz)).1)))
        (z.2 + δ₁ ((τ, z.1), z.2), OpenCone.apex) ?_ (by simp)).1
      refine mem_closedBall_iff_norm.2 ?_
      show ‖z.2 + δ₁ ((τ, z.1), z.2) - q₀‖ ≤ 6 * ρ
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      linarith [mem_ball_iff_norm.1 (hS4 z (subset_closure hz)).2, hδ₁η ((τ, z.1), z.2)]
  · refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
    obtain ⟨hs, hv'⟩ := hG₀z z hz τ hτ
    set U : Set ((ℝ × E) × Y.carrier) := ((Ioo (-2 : ℝ) 2 ×ˢ interior K₃) ×ˢ univ) ∩
      (G₀.source ∩ G₀.fn ⁻¹' (φ.map '' (Metric.ball q₀ (4 * ρ) ×ˢ univ)))
    have hUo : IsOpen U := ((isOpen_Ioo.prod isOpen_interior).prod isOpen_univ).inter
      (G₀.continuousOn_fn.isOpen_inter_preimage G₀.open_source
        (hemb.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)))
    have hc : Tendsto (fun p : (E × φ.Basic) × ℝ => ((p.2, p.1.1), φ.map p.1.2))
        (𝓝 ((z.1, (z.2, OpenCone.apex)), τ)) (𝓝 ((τ, z.1), φ.map (z.2, OpenCone.apex))) :=
      ((continuous_snd.prodMk continuous_fst.fst).prodMk
        (hemb.continuous.comp continuous_fst.snd)).tendsto' _ _ rfl
    filter_upwards [hc.eventually (hUo.mem_nhds ⟨⟨⟨hτ2 τ hτ, (hS3 z hz).1⟩, trivial⟩, hs, by
      rw [mem_preimage, hv']
      exact ⟨(z.2, OpenCone.apex), ⟨(hS3 z hz).2, trivial⟩, rfl⟩⟩)]
      with p ⟨⟨⟨hp1, hp2⟩, _⟩, hps, u, ⟨hu, _⟩, hpu⟩
    refine ⟨hGsrc hps, fun hne => ⟨_, fun h0 => hne ?_, (hGfn _ _ u hps hpu.symm).symm⟩⟩
    obtain ⟨hls, hlv⟩ := hG₀l p.2 hp1 p.1.1 hp2 u.1 hu
    have h1 := G₀.eq_of_fn_eq hps hls (by
      rw [hlv, ← hpu]
      exact congrArg φ.map (Prod.ext rfl h0))
    exact congrArg Prod.snd (hemb.injective h1)
  · rcases h with h | h
    · have hzC : z ∉ Cσ := fun hzC => h (prod_mono subset_rfl
        (Metric.ball_subset_ball (by linarith)) (hCσsub hzC))
      obtain ⟨Ne, hNe, Nq, hNq, hN⟩ := mem_nhds_prod_iff.1
        (hCσ.isClosed.isOpen_compl.mem_nhds hzC)
      obtain ⟨ρ', hρ', hρN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hNq
      filter_upwards [hG₀s z.1 (hS3 z hz).1 z.2 (hS3 z hz).2 ρ' hρ', hnear z hz,
        (continuous_fst.tendsto' (z.1, ((z.2, OpenCone.apex) : φ.Basic)) z.1 rfl).eventually hNe,
        (continuous_snd.fst.tendsto' (z.1, ((z.2, OpenCone.apex) : φ.Basic)) z.2 rfl).eventually
          (Metric.closedBall_mem_nhds z.2 hρ')] with w hw ⟨hwe, hwq, hwr⟩ hwN hwz τ hτ
      have hσw : ∀ q ∈ Metric.closedBall z.2 ρ', σ (w.1, q) = 0 := fun q hq =>
        hσ0 _ (hN ⟨hwN, hρN hq⟩)
      obtain ⟨hs, hv'⟩ := hw (fun q' hq' q'' hq'' x _ _ lam _ => by
        rw [hσw q' hq', hσw q'' hq'']) τ (hτ2 τ hτ)
      rw [hσw _ hwz, mul_zero, F.startsAtId _ _ (F.mapsTo_range 0 (by norm_num) w.1 (hFU ▸ hwe)
        w.2 (hFB ▸ hwq) (hFr ▸ hwr)).1] at hv'
      rw [hGfn _ _ w.2 hs hv', hδ₁ τ hτ, hσw _ hwz]
      simp [hv0]
    · obtain ⟨ρA, hρA, hA'⟩ := exists_radius_of_eventually
        (p := fun w : E × φ.Basic => ∀ τ : ℝ, H.fn ((τ, w.1), φ.map w.2) = φ.map w.2)
        ((((continuous_fst.prodMk (hemb.continuous.comp continuous_snd)).tendsto'
          (z.1, ((z.2, OpenCone.apex) : φ.Basic)) _ rfl).eventually (hA _ h)).mono
            fun w hw τ => (hw τ).2)
      set ρ' := min (min ρA ρ) (r₀ / 2 : ℝ)
      have hρ'A : ρ' ≤ ρA := (min_le_left _ _).trans (min_le_left _ _)
      have h' := hkey z hz ρ' (by positivity) ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans_lt (half_lt_self (NNReal.coe_pos.2 hr₀)))
        (fun e => ∀ x : φ.Basic, ‖x.1 - z.2‖ ≤ ρA → (OpenCone.radius x.2 : ℝ) ≤ ρA →
          ∀ τ : ℝ, H.fn ((τ, e), φ.map x) = φ.map x)
        fun e _ he x hx hx' τ => he x (hx.trans hρ'A) (hx'.trans hρ'A) _
      filter_upwards [h', (continuous_fst.tendsto'
        (z.1, ((z.2, OpenCone.apex) : φ.Basic)) z.1 rfl).eventually hA'] with w hw hw'
      exact hw hw'
  · set ρ' := min ρ (r₀ / 2 : ℝ)
    have hr' : ρ' < r₀ := (min_le_right _ _).trans_lt (half_lt_self (NNReal.coe_pos.2 hr₀))
    refine hkey z hz ρ' (by positivity) (min_le_left _ _) hr' (fun e => H₁.TrivialAt e)
      fun e he hQ x hx hx' τ => hQ τ _ ?_
    refine (hbox' _ (hsT τ).1 e (interior_subset (hK45 (interior_subset he))) x ?_ ?_).1.1
    · refine mem_closedBall_iff_norm.2 ((norm_sub_le_norm_sub_add_norm_sub x.1 z.2 q₀).trans ?_)
      linarith [mem_closedBall_iff_norm.1 (hScl hz).2, min_le_left ρ (r₀ / 2 : ℝ)]
    · exact (NNReal.coe_lt_coe.1 (hx'.trans_lt hr')).le
  · have hzS : z ∈ closure S := subset_closure
      (prod_mono hK12 (Metric.closedBall_subset_ball (by linarith)) hz)
    have hN1 : {y : E × EuclideanSpace ℝ (Fin φ.dim) | σ y = 1} ∈ 𝓝 z :=
      mem_nhdsSet_iff_forall.1 hσ1 z hz
    obtain ⟨Ne, hNe, Nq, hNq, hN⟩ := mem_nhds_prod_iff.1 hN1
    obtain ⟨ρ', hρ', hρN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hNq
    have hval : ∀ᶠ w : E × φ.Basic in 𝓝 (z.1, (z.2, OpenCone.apex)), ∀ τ ∈ Icc (0 : ℝ) 1,
        G₀.fn ((τ, w.1), φ.map w.2) ∈ φ.map '' (Metric.ball z.2 ρ' ×ˢ univ) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
      obtain ⟨hs, hv'⟩ := hG₀z z hzS τ hτ
      have hc : Tendsto (fun p : (E × φ.Basic) × ℝ => G₀.fn ((p.2, p.1.1), φ.map p.1.2))
          (𝓝 ((z.1, (z.2, OpenCone.apex)), τ)) (𝓝 (φ.map (z.2, OpenCone.apex))) := by
        conv => arg 3; rw [← hv']
        exact (G₀.continuousOn_fn.continuousAt (G₀.open_source.mem_nhds hs)).tendsto.comp
          (((continuous_snd.prodMk continuous_fst.fst).prodMk
            (hemb.continuous.comp continuous_fst.snd)).tendsto' _ _ rfl)
      exact hc.eventually ((hemb.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)).mem_nhds
        ⟨_, ⟨Metric.mem_ball_self hρ', trivial⟩, rfl⟩)
    filter_upwards [hG₀s z.1 (hS3 z hzS).1 z.2 (hS3 z hzS).2 ρ' hρ', hnear z hzS, hval,
      (continuous_fst.tendsto' (z.1, ((z.2, OpenCone.apex) : φ.Basic)) z.1 rfl).eventually hNe,
      (continuous_snd.fst.tendsto' (z.1, ((z.2, OpenCone.apex) : φ.Basic)) z.2 rfl).eventually
        (Metric.closedBall_mem_nhds z.2 hρ')] with w hw ⟨hwe, hwq, hwr⟩ hwv hwN hwz τ hτ
    have hσw : ∀ q ∈ Metric.closedBall z.2 ρ', σ (w.1, q) = 1 := fun q hq =>
      (hN ⟨hwN, hρN hq⟩ : σ (w.1, q) = 1)
    obtain ⟨hs, hv'⟩ := hw (fun q' hq' q'' hq'' x _ _ lam _ => by
      rw [hσw q' hq', hσw q'' hq'']) τ (hτ2 τ hτ)
    obtain ⟨u, ⟨hu, -⟩, hpu⟩ := hwv τ hτ
    rw [hσw _ hwz, mul_one] at hv'
    rw [hGfn _ _ u hs hpu.symm, hδ₁ τ hτ, hσw _ (Metric.ball_subset_closedBall hu), mul_one]
    obtain ⟨⟨hs₁, ⟨y, hy⟩, -⟩, -⟩ := hbox' _ (hsT τ).1 w.1
      (interior_subset (hK45 (interior_subset hwe))) w.2
      (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hwq)) hwr.le
    obtain ⟨w', hw'⟩ : ∃ w' : φ.Basic, (w'.1 + δ₀ ((τ, w.1), w'.1), w'.2) = y := by
      obtain ⟨g, -, hg, -⟩ := exists_contDiff_inverse_add hδ₀ fun p => (hεsub (hsT p.1).2).1.1 p.2
      exact ⟨(g ((τ, w.1), y.1), y.2), Prod.ext (hg _ _) rfl⟩
    have hR := hFfn τ w.1 hwe w.2 hwq hwr w' (by rw [hw']; exact hy.symm)
    rw [← hv', ← hpu] at hR
    obtain rfl := hemb.injective hR
    show φ.map (u.1 + δ₀ ((τ, w.1), u.1), u.2) = _
    rw [hw', hy]
    rfl
  · obtain ⟨ht, -⟩ := hball τ hτ
    have he5 : e ∈ K₅ := interior_subset (hK he)
    obtain ⟨⟨h1, -, h3⟩, -⟩ := hbox' _ ht e he5 x
      (Metric.closedBall_subset_closedBall (by linarith) hx) hx'
    exact ⟨h1, h3, hpunct _ ht e (interior_subset (hK34 (interior_subset (hK23 (interior_subset
      (hK12 he)))))) x hx hx'⟩

end Topology
