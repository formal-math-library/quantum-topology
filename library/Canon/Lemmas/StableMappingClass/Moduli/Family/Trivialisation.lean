/-
Almost conformal trivialisations of a family of curves near a fibre.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.Retraction
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Trivialisations near a fibre

In a holomorphic family of compact curves with sections a smooth retraction to one fibre is on
each nearby fibre a diffeomorphism onto that fibre.  It takes the sections to their values, and
the dilatation of its inverse tends to zero at the given fibre.

## Main results

* `StableMappingClass.Moduli.eventually_inter_fibre_subset`
* `StableMappingClass.Moduli.eventually_near_id`
* `StableMappingClass.Moduli.exists_trivialisation`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff NNReal

noncomputable section

namespace StableMappingClass.Moduli

/-- The compact parts of the fibres near a given one are in a given neighbourhood of it. -/
theorem eventually_inter_fibre_subset {Z P : Type*} [TopologicalSpace Z] [TopologicalSpace P]
    [T2Space P] {f : Z → P} (hf : Continuous f) {K O : Set Z} (hK : IsCompact K) (hO : IsOpen O)
    {b₀ : P} (h : K ∩ f ⁻¹' {b₀} ⊆ O) : ∀ᶠ b in 𝓝 b₀, K ∩ f ⁻¹' {b} ⊆ O := by
  have hb : b₀ ∉ f '' (K \ O) := fun ⟨x, hx, hxb⟩ => hx.2 (h ⟨hx.1, hxb⟩)
  filter_upwards [((hK.diff hO).image hf).isClosed.isOpen_compl.mem_nhds hb] with b hb' y hy
  by_contra hyO
  exact hb' ⟨y, ⟨hy.1, hyO⟩, hy.2⟩

/-- A differentiable map of the plane with derivative near the identity has an inverse of small
dilatation. -/
theorem dilatation_symm_le {A : ℂ →L[ℝ] ℂ} {η ε : ℝ} (hA : ‖A - ContinuousLinearMap.id ℝ ℂ‖ ≤ η)
    (hη : η ≤ 1 / 4) (hηε : 4 * η ≤ ε) (hb : Bijective A) {L : ℂ →L[ℝ] ℂ}
    (hL : ∀ v, A (L v) = v) :
    Bijective L ∧ ‖L 1 + Complex.I * L Complex.I‖ ≤ ε * ‖L 1 - Complex.I * L Complex.I‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hA
  have hd : ∀ v : ℂ, ‖v‖ = 1 → ‖L v - v‖ ≤ 2 * η := fun v hv => by
    have h1 := (A - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le hA (L v)
    simp only [sub_apply, ContinuousLinearMap.id_apply, hL] at h1
    have h2 := norm_le_norm_add_norm_sub' (L v) v
    rw [norm_sub_rev v (L v)] at h1
    nlinarith [norm_nonneg (L v - v)]
  refine ⟨⟨fun a b h => by rw [← hL a, h, hL b], fun v => ⟨A v, hb.1 (by rw [hL])⟩⟩, ?_⟩
  have h1 := hd 1 norm_one
  have hI := hd Complex.I Complex.norm_I
  have e1 : L 1 + Complex.I * L Complex.I = (L 1 - 1) + Complex.I * (L Complex.I - Complex.I) := by
    linear_combination Complex.I_mul_I
  have e2 : L 1 - Complex.I * L Complex.I =
      2 + ((L 1 - 1) - Complex.I * (L Complex.I - Complex.I)) := by
    linear_combination -Complex.I_mul_I
  rw [e1, e2]
  have n1 := norm_add_le (L 1 - 1) (Complex.I * (L Complex.I - Complex.I))
  have n2 := norm_sub_le (L 1 - 1) (Complex.I * (L Complex.I - Complex.I))
  rw [norm_mul, Complex.norm_I, one_mul] at n1 n2
  have n3 := norm_sub_le_norm_add (2 : ℂ) ((L 1 - 1) - Complex.I * (L Complex.I - Complex.I))
  rw [Complex.norm_two] at n3
  nlinarith

/-- **A map that is the identity on a slice is near it the identity on the nearby slices**, with
its derivative along them. -/
theorem eventually_near_id {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T : ℂ × P → ℂ} {O : Set (ℂ × P)} (hO : IsOpen O) (hT : ContDiffOn ℝ 1 T O) {S : Set ℂ}
    (hS : IsCompact S) (hSO : ∀ z ∈ S, (z, (0 : P)) ∈ O)
    (h0 : ∀ z, (z, (0 : P)) ∈ O → T (z, 0) = z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h in 𝓝 (0 : P), ∀ z ∈ S, (z, h) ∈ O ∧ ‖T (z, h) - z‖ ≤ η ∧
      ‖fderiv ℝ (fun w => T (w, h)) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ η := by
  refine hS.eventually_forall_of_forall_eventually fun z hz => ?_
  have hzO := hSO z hz
  have hd : ∀ p ∈ O, HasFDerivAt (fun w => T (w, p.2))
      ((fderiv ℝ T p).comp (ContinuousLinearMap.inl ℝ ℂ P)) p.1 := fun p hp =>
    ((hT.contDiffAt (hO.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt.comp p.1
      (hasFDerivAt_prodMk_left p.1 p.2)
  have hslice : ∀ᶠ w in 𝓝 z, (w, (0 : P)) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hzO)
  have hid : (fderiv ℝ T (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ P) =
      ContinuousLinearMap.id ℝ ℂ :=
    (hd _ hzO).unique ((hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq
      (hslice.mono fun w hw => h0 w hw))
  have hc1 : ContinuousAt (fun p => ‖T p - p.1‖) (z, 0) :=
    ((hT.continuousOn.continuousAt (hO.mem_nhds hzO)).sub continuousAt_fst).norm
  have hc2 : ContinuousAt (fun p => ‖(fderiv ℝ T p).comp (ContinuousLinearMap.inl ℝ ℂ P) -
      ContinuousLinearMap.id ℝ ℂ‖) (z, 0) := by
    have h1 := (hT.continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt (hO.mem_nhds hzO)
    exact ((h1.clm_comp continuousAt_const).sub continuousAt_const).norm
  have hswap : Tendsto Prod.swap (𝓝 ((0 : P), z)) (𝓝 (z, (0 : P))) :=
    continuous_swap.tendsto _
  filter_upwards [hswap.eventually (hO.eventually_mem hzO),
    hswap.eventually (hc1.eventually_lt continuousAt_const
      (show ‖T (z, 0) - z‖ < η by simpa [h0 z hzO] using hη)),
    hswap.eventually (hc2.eventually_lt continuousAt_const
      (show ‖(fderiv ℝ T (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ P) -
        ContinuousLinearMap.id ℝ ℂ‖ < η by simpa [hid] using hη))] with p hpO hp1 hp2
  obtain ⟨h, w⟩ := p
  simp only [Prod.swap_prod_mk] at hpO hp1 hp2
  refine ⟨hpO, hp1.le, ?_⟩
  rw [(hd (w, h) hpO).fderiv]
  exact hp2.le

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {E : Type} [TopologicalSpace E] [T2Space E] [ChartedSpace V E] [IsManifold 𝓘(ℂ, V) ω E]
  {σ : Type} [Finite σ] {π : E → P} {s : σ → P → E} {b₀ : P} {R : ℝ}
  {B : Type*} {pt : B → P} {X : B → Type*} [∀ b, TopologicalSpace (X b)]
  [∀ b, CompactSpace (X b)] [∀ b, Nonempty (X b)] [∀ b, ChartedSpace ℂ (X b)]
  [∀ b, RiemannSurface (X b)] {i : ∀ b, X b → E} {q : ∀ b, σ → X b}

/-- **Almost conformal trivialisation of a family near a fibre.** -/
theorem exists_trivialisation (hR : 0 < R) (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1)
    (hsurj : ∀ x, π x = b₀ → Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π x))
    (hK : IsCompact (π ⁻¹' closedBall b₀ R))
    (hs : ∀ j, MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, V) (s j) (ball b₀ R) ∧
      ∀ b ∈ ball b₀ R, π (s j b) = b)
    (hsi : Injective fun j => s j b₀)
    (hfam : ∀ b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) (i b) ∧ Injective (i b) ∧
      (∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, V) (i b) x)) ∧
      range (i b) = π ⁻¹' {pt b} ∧ ∀ j, i b (q b j) = s j (pt b))
    {b₁ : B} (hb₁ : pt b₁ = b₀) :
    ∃ δ > (0 : ℝ), ∃ ρ : E → X b₁, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ ρ (π ⁻¹' ball b₀ δ) ∧
      (∀ x, ρ (i b₁ x) = x) ∧ (∀ b, pt b ∈ ball b₀ δ → ∀ j, ρ (i b (q b j)) = q b₁ j) ∧
      ∀ ε > (0 : ℝ), ∃ δ' > (0 : ℝ), ∀ b, pt b ∈ ball b₀ δ' →
        ∃ e : X b ≃ₜ X b₁, (∀ x, e x = ρ (i b x)) ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm ∧
          HasDilatationLE e.symm univ ε := by
  classical
  obtain ⟨t, A, -, -, hAR, -, -⟩ := exists_discAtlas (V := V) hR hπ hsurj hK hs hsi hdim ∅ (by simp)
  cases nonempty_fintype σ
  have hfib : ∀ b, pt b ∈ ball b₀ A.radius → A.IsFibre (i b) (pt b) (q b) := fun b hb =>
    ⟨(hfam b).1, (hfam b).2.1, (hfam b).2.2.1, (hfam b).2.2.2.1, (hfam b).2.2.2.2, hb⟩
  have hF₁ : A.IsFibre (i b₁) b₀ (q b₁) := by
    subst hb₁
    exact hfib b₁ (mem_ball_self A.radius_pos)
  obtain ⟨W, ρ, hW, hρ, hρi, hρs⟩ := hF₁.exists_retraction hπ.continuous
  choose ψ hψ hψs hψc hψt hψi using hF₁.exists_coordinate
  have hfib₀ : ∀ y, π y = b₀ → ∃ x, i b₁ x = y := fun y hy => hF₁.range_eq.superset hy
  -- the retraction in the coordinates of a disc
  let T : σ ⊕ ↥t → ℂ × P → ℂ := fun α p => ψ α (ρ ((A.chart α).symm p))
  let O₁ : σ ⊕ ↥t → Set (ℂ × P) := fun α =>
    (ball 0 1 ×ˢ ball 0 A.radius) ∩ (A.chart α).symm ⁻¹' W
  let O : σ ⊕ ↥t → Set (ℂ × P) := fun α =>
    O₁ α ∩ (fun p => ρ ((A.chart α).symm p)) ⁻¹' (ψ α).source
  have hO₁ : ∀ α, IsOpen (O₁ α) := fun α =>
    ((A.chart α).symm.continuousOn.mono (A.target_subset α)).isOpen_inter_preimage
      (isOpen_ball.prod isOpen_ball) hW
  have hR₁ : ∀ α, ContMDiffOn 𝓘(ℝ, ℂ × P) 𝓘(ℝ, ℂ) ∞ (fun p => ρ ((A.chart α).symm p)) (O₁ α) :=
    fun α => hρ.comp ((contMDiffOn_real_of_mdifferentiableOn (A.chart α).open_target
      (A.mdifferentiableOn_symm α)).mono (inter_subset_left.trans (A.target_subset α)))
      fun p hp => hp.2
  have hO : ∀ α, IsOpen (O α) := fun α =>
    (hR₁ α).continuousOn.isOpen_inter_preimage (hO₁ α) (ψ α).open_source
  have hT : ∀ α, ContDiffOn ℝ 1 (T α) (O α) := fun α =>
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_real_of_mdifferentiableOn (ψ α).open_source
      ((contMDiffOn_of_mem_maximalAtlas (hψ α)).mdifferentiableOn (by simp))).comp
      ((hR₁ α).mono inter_subset_left) fun p hp => hp.2)).of_le (by exact_mod_cast le_top)
  have hslice : ∀ α, ∀ z ∈ ball (0 : ℂ) 1, (A.chart α).symm (z, 0) = i b₁ ((ψ α).symm z) :=
    fun α z hz => by simpa using (hψi α z hz).symm
  have hT0 : ∀ α z, (z, (0 : P)) ∈ O α → T α (z, 0) = z := fun α z hz => by
    change ψ α (ρ ((A.chart α).symm (z, 0))) = z
    rw [hslice α z hz.1.1.1, (hρi _).2, (ψ α).right_inv (hψt α hz.1.1.1)]
  have hSO : ∀ α, ∀ z ∈ closedBall (0 : ℂ) (5 / 8), (z, (0 : P)) ∈ O α := fun α z hz => by
    have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz
    refine ⟨⟨⟨hz1, mem_ball_self A.radius_pos⟩, ?_⟩, ?_⟩
    · rw [mem_preimage, hslice α z hz1]
      exact (hρi _).1
    · change ρ ((A.chart α).symm (z, 0)) ∈ (ψ α).source
      rw [hslice α z hz1, (hρi _).2]
      exact (ψ α).map_target (hψt α hz1)
  have hnear : ∀ η > (0 : ℝ), ∀ᶠ h in 𝓝 (0 : P), ∀ α, ∀ z ∈ closedBall (0 : ℂ) (5 / 8),
      (z, h) ∈ O α ∧ ‖T α (z, h) - z‖ ≤ η ∧
        ‖fderiv ℝ (fun w => T α (w, h)) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ η := fun η hη =>
    eventually_all.2 fun α =>
      eventually_near_id (hO α) (hT α) (isCompact_closedBall 0 _) (hSO α) (hT0 α) hη
  have happrox : ∀ {α : σ ⊕ ↥t} {h : P} {η : ℝ≥0}, (∀ z ∈ closedBall (0 : ℂ) (5 / 8),
      (z, h) ∈ O α ∧ ‖T α (z, h) - z‖ ≤ η ∧
        ‖fderiv ℝ (fun w => T α (w, h)) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ η) →
      ApproximatesLinearOn (fun w => T α (w, h))
        (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) (closedBall 0 (5 / 8)) η := by
    intro α h η hh u hu v hv
    exact (convex_closedBall 0 _).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => DifferentiableAt.comp (g := T α) (f := fun w : ℂ => (w, h)) z
        (((hT α).contDiffAt ((hO α).mem_nhds (hh z hz).1)).differentiableAt one_ne_zero)
        (differentiableAt_id.prodMk (differentiableAt_const h)))
      (fun z hz => (hh z hz).2.2) hv hu
  have hη₂ : (Subsingleton ℂ ∨
      (1 / 2 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹) := by
    refine Or.inr ?_
    have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 :=
      NNReal.eq ContinuousLinearMap.norm_id
    rw [this, inv_one]
    exact NNReal.coe_lt_coe.1 (by norm_num)
  -- nearby fibres lie in the domain and the retraction is injective on them
  have hsmall : ∀ᶠ b in 𝓝 b₀, π ⁻¹' closedBall b₀ R ∩ π ⁻¹' {b} ⊆ W :=
    eventually_inter_fibre_subset hπ.continuous hK hW fun y hy => by
      obtain ⟨x, rfl⟩ := hfib₀ y hy.2
      exact (hρi x).1
  let good : Set (E × E) :=
    interior {p | π p.1 = π p.2 → ρ p.1 = ρ p.2 → p.1 = p.2}
  have hgood : ∀ x x', (i b₁ x, i b₁ x') ∈ good := by
    intro x x'
    refine mem_interior_iff_mem_nhds.2 ?_
    rcases ne_or_eq x x' with hne | rfl
    · have hc : ∀ x, ContinuousAt ρ (i b₁ x) := fun x =>
        hρ.continuousOn.continuousAt (hW.mem_nhds (hρi x).1)
      have h1 : Tendsto (fun p : E × E => (ρ p.1, ρ p.2)) (𝓝 (i b₁ x, i b₁ x'))
          (𝓝 (x, x')) := by
        have := ((hc x).comp (f := Prod.fst) (x := (i b₁ x, i b₁ x')) continuousAt_fst).prodMk
          ((hc x').comp (f := Prod.snd) (x := (i b₁ x, i b₁ x')) continuousAt_snd)
        simpa [ContinuousAt, (hρi x).2, (hρi x').2] using this
      filter_upwards [h1 (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with p hp _ he
      exact absurd he hp
    · obtain ⟨α, hα, hα'⟩ := A.cover (i b₁ x) (by rw [hF₁.proj]; exact mem_ball_self A.radius_pos)
      obtain ⟨δ, hδ, hδT⟩ := Metric.eventually_nhds_iff_ball.1 (hnear (1 / 2) one_half_pos)
      let N : Set E := (A.chart α).source ∩ A.chart α ⁻¹' (ball 0 (5 / 8) ×ˢ ball 0 δ)
      have hN : IsOpen N := (A.chart α).continuousOn.isOpen_inter_preimage (A.chart α).open_source
        (isOpen_ball.prod isOpen_ball)
      have hxN : i b₁ x ∈ N := by
        refine ⟨hα, ball_subset_ball (by norm_num) hα', ?_⟩
        rw [hF₁.snd_chart hα, sub_self]
        exact mem_ball_self hδ
      filter_upwards [(hN.prod hN).mem_nhds ⟨hxN, hxN⟩] with p hp hπp hρp
      obtain ⟨⟨hs1, hz1, hh1⟩, ⟨hs2, hz2, -⟩⟩ := hp
      have e2 : (A.chart α p.2).2 = (A.chart α p.1).2 := by
        rw [A.snd_eq α _ hs1, A.snd_eq α _ hs2, hπp]
      refine (A.chart α).injOn hs1 hs2 (Prod.ext ?_ e2.symm)
      refine ((happrox (α := α) (h := (A.chart α p.1).2)
        (η := 1 / 2) fun z hz => ?_).injOn hη₂) (ball_subset_closedBall hz1)
        (ball_subset_closedBall hz2) ?_
      · simpa using hδT _ hh1 α z hz
      · change ψ α (ρ ((A.chart α).symm ((A.chart α p.1).1, (A.chart α p.1).2))) =
          ψ α (ρ ((A.chart α).symm ((A.chart α p.2).1, (A.chart α p.1).2)))
        rw [← e2, (A.chart α).left_inv hs2, e2, (A.chart α).left_inv hs1, hρp]
  have hinj : ∀ᶠ b in 𝓝 b₀, ∀ y y', π y = b → π y' = b → ρ y = ρ y' → y = y' := by
    have hK2 : IsCompact ((π ⁻¹' closedBall b₀ R) ×ˢ (π ⁻¹' closedBall b₀ R) ∩
        {p : E × E | π p.1 = π p.2}) :=
      (hK.prod hK).inter_right (isClosed_eq (hπ.continuous.comp continuous_fst)
        (hπ.continuous.comp continuous_snd))
    filter_upwards [eventually_inter_fibre_subset (hπ.continuous.comp continuous_fst) hK2
      (isOpen_interior : IsOpen good) (fun p hp => by
        obtain ⟨x, hx⟩ := hfib₀ p.1 hp.2
        obtain ⟨x', hx'⟩ := hfib₀ p.2 (hp.1.2.symm.trans hp.2)
        have := hgood x x'
        rwa [hx, hx'] at this), closedBall_mem_nhds b₀ hR] with b hb hbR y y' hy hy' he
    exact interior_subset (hb (a := (y, y'))
      ⟨⟨⟨by rwa [mem_preimage, hy], by rwa [mem_preimage, hy']⟩, hy.trans hy'.symm⟩, hy⟩)
      (hy.trans hy'.symm) he
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hsmall.and hinj).and ((eventually_all.2 hρs).and
      ((eventually_of_mem (ball_mem_nhds b₀ A.radius_pos) fun _ h => h).and
        (eventually_of_mem (closedBall_mem_nhds b₀ hR) fun _ h => h))))
  refine ⟨δ, hδ, ρ, hρ.mono fun y hy =>
    (hδb _ hy).1.1 ⟨(hδb _ hy).2.2.2, rfl⟩, fun x => (hρi x).2, fun b hb j => by
      rw [(hfam b).2.2.2.2 j]
      exact (hδb _ hb).2.1 j, fun ε hε => ?_⟩
  let η : ℝ≥0 := ⟨min (1 / 16) (ε / 4), le_min (by norm_num) (by linarith)⟩
  have hη : (0 : ℝ) < η := lt_min (by norm_num) (by linarith)
  have hηle : (η : ℝ) ≤ 1 / 16 := min_le_left _ _
  have hηε : 4 * (η : ℝ) ≤ ε := by
    have : (η : ℝ) ≤ ε / 4 := min_le_right _ _
    linarith
  obtain ⟨δ₁, hδ₁, hδT⟩ := Metric.eventually_nhds_iff_ball.1 (hnear η hη)
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun b hb => ?_⟩
  obtain ⟨⟨hbW, hbinj⟩, -, hbA, hbR⟩ := hδb _ (ball_subset_ball (min_le_left _ _) hb)
  have hF := hfib b hbA
  have hh := hδT (pt b - b₀) (by
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    exact mem_ball.1 (ball_subset_ball (min_le_right _ _) hb))
  have hiW : ∀ x, i b x ∈ W := fun x =>
    hbW ⟨by rw [mem_preimage, hF.proj]; exact hbR, hF.proj x⟩
  choose φ hφ hφs hφc hφt hφi using hF.exists_coordinate
  have hbij : Bijective fun x => ρ (i b x) := by
    refine ⟨fun x x' h => hF.injective (hbinj _ _ (hF.proj x) (hF.proj x') h), fun x => ?_⟩
    obtain ⟨α, hα, hα'⟩ := A.cover (i b₁ x) (by rw [hF₁.proj]; exact mem_ball_self A.radius_pos)
    rw [← hψc α x] at hα'
    have hsub : closedBall (ψ α x) (1 / 8) ⊆ closedBall (0 : ℂ) (5 / 8) :=
      closedBall_subset_closedBall' (by linarith [mem_ball.1 hα'])
    obtain ⟨u, hu, hue⟩ := (happrox (hh α)).surjOn_closedBall_of_nonlinearRightInverse
      (ContinuousLinearEquiv.refl ℝ ℂ).toNonlinearRightInverse (by norm_num) hsub
      (show ψ α x ∈ closedBall _ _ by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        refine (hh α _ (hsub (mem_closedBall_self (by norm_num)))).2.1.trans ?_
        have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 :=
          NNReal.eq ContinuousLinearMap.norm_id
        change (η : ℝ) ≤ ((‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ : ℝ)⁻¹
          - η) * (1 / 8)
        rw [this, NNReal.coe_one, inv_one]
        linarith)
    have hu1 : u ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) (hsub hu)
    refine ⟨(φ α).symm u, (ψ α).injOn ?_ (by rw [hψs]; exact hα) ?_⟩
    · change ρ (i b ((φ α).symm u)) ∈ _
      rw [hφi α u hu1]
      exact (hh α u (hsub hu)).1.2
    · change ψ α (ρ (i b ((φ α).symm u))) = _
      rw [hφi α u hu1]
      exact hue
  have hcont : Continuous fun x => ρ (i b x) :=
    hρ.continuousOn.comp_continuous hF.mdifferentiable.continuous hiW
  let e : X b ≃ₜ X b₁ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hcont
  have hloc : ∀ x₀ : X b₁, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm x₀ ∧
      HasDilatationLE e.symm {x₀} ε := by
    intro x₀
    obtain ⟨x', rfl⟩ := e.surjective x₀
    obtain ⟨α, hα, hα'⟩ := A.cover (i b x') (by rw [hF.proj]; exact hbA)
    rw [← hφc α x'] at hα'
    set u' := φ α x'
    have hu' : (φ α).symm u' = x' := (φ α).left_inv (by rw [hφs]; exact hα)
    let f : ℂ → ℂ := fun w => T α (w, pt b - b₀)
    have hsb : ball (0 : ℂ) (5 / 8) ⊆ closedBall 0 (5 / 8) := ball_subset_closedBall
    have ha : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ)
        (ball 0 (5 / 8)) η := (happrox (hh α)).mono_set hsb
    have hη₁ : Subsingleton ℂ ∨
        η < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ :=
      hη₂.imp id fun h => lt_of_le_of_lt (NNReal.coe_le_coe.1 (by push_cast; linarith)) h
    let Q := ha.toOpenPartialHomeomorph f _ hη₁ isOpen_ball
    have hu'5 : u' ∈ ball (0 : ℂ) (5 / 8) := ball_subset_ball (by norm_num) hα'
    have hfu : ∀ w ∈ ball (0 : ℂ) (5 / 8),
        ψ α (e ((φ α).symm w)) = f w ∧ e ((φ α).symm w) ∈ (ψ α).source := fun w hw => by
      have h1 : e ((φ α).symm w) = ρ ((A.chart α).symm (w, pt b - b₀)) := by
        change ρ (i b ((φ α).symm w)) = _
        rw [hφi α w (ball_subset_ball (by norm_num) hw)]
      exact ⟨by rw [h1], h1 ▸ (hh α w (hsb hw)).1.2⟩
    let N : Set (X b₁) := (ψ α).source ∩ ψ α ⁻¹' Q.target
    have hN : IsOpen N := (ψ α).continuousOn.isOpen_inter_preimage (ψ α).open_source Q.open_target
    have hxe : ψ α (e x') = f u' ∧ e x' ∈ (ψ α).source := hu' ▸ hfu u' hu'5
    have hxN : e x' ∈ N := ⟨hxe.2, by rw [mem_preimage, hxe.1]; exact Q.map_source hu'5⟩
    have hQs : Q.symm (ψ α (e x')) = u' := by rw [hxe.1]; exact Q.left_inv hu'5
    have heq : (fun x => (φ α).symm (Q.symm (ψ α x))) =ᶠ[𝓝 (e x')] e.symm := by
      filter_upwards [hN.mem_nhds hxN] with x hx
      obtain ⟨h1, h2⟩ := hfu _ (Q.map_target hx.2)
      refine (e.symm_apply_apply _).symm.trans (congrArg e.symm ((ψ α).injOn h2 hx.1 ?_))
      rw [h1]
      exact Q.right_inv hx.2
    have hfd : ContDiffAt ℝ 1 f u' :=
      ContDiffAt.comp (g := T α) (f := fun w : ℂ => (w, pt b - b₀)) u'
        ((hT α).contDiffAt ((hO α).mem_nhds (hh α u' (hsb hu'5)).1))
        (contDiffAt_id.prodMk contDiffAt_const)
    have hA := (hh α u' (hsb hu'5)).2.2
    set Af := fderiv ℝ f u'
    have hAbij : Bijective Af := by
      have hi : Injective Af := (injective_iff_map_eq_zero _).2 fun v hv => by
        have h := (Af - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le hA v
        simp only [sub_apply, ContinuousLinearMap.id_apply, hv, zero_sub,
          norm_neg] at h
        have : (1 - (η : ℝ)) * ‖v‖ ≤ 0 := by linarith
        exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this (by linarith) |> id)
      exact ⟨hi, (LinearMap.injective_iff_surjective (f := Af.toLinearMap)).1 hi⟩
    let Ae : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective Af.toLinearMap hAbij).toContinuousLinearEquiv
    have hfA : HasFDerivAt Q (Ae : ℂ →L[ℝ] ℂ) u' :=
      (hfd.differentiableAt one_ne_zero).hasFDerivAt
    have hQd : HasFDerivAt Q.symm (Ae.symm : ℂ →L[ℝ] ℂ) (ψ α (e x')) :=
      Q.hasFDerivAt_symm hxN.2 (by rw [hQs]; exact hfA)
    have hQc : ContDiffAt ℝ 1 Q.symm (ψ α (e x')) :=
      Q.contDiffAt_symm hxN.2 (by rw [hQs]; exact hfA) (by rw [hQs]; exact hfd)
    have hψm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ α) (ψ α).source :=
      (contMDiffOn_of_mem_maximalAtlas (hψ α)).mdifferentiableOn (by simp)
    have hψm' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ α).symm (ψ α).target :=
      (contMDiffOn_symm_of_mem_maximalAtlas (hψ α)).mdifferentiableOn (by simp)
    have hφm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ α) (φ α).source :=
      (contMDiffOn_of_mem_maximalAtlas (hφ α)).mdifferentiableOn (by simp)
    have hφm' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ α).symm (φ α).target :=
      (contMDiffOn_symm_of_mem_maximalAtlas (hφ α)).mdifferentiableOn (by simp)
    have hu't : u' ∈ (φ α).target := hφt α (ball_subset_ball (by norm_num) hu'5)
    have hψC : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (ψ α) (e x') :=
      ((contMDiffOn_real_of_mdifferentiableOn (ψ α).open_source hψm).contMDiffAt
        ((ψ α).open_source.mem_nhds hxe.2)).of_le (by exact_mod_cast le_top)
    have hφC : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (φ α).symm (Q.symm (ψ α (e x'))) := by
      rw [hQs]
      exact ((contMDiffOn_real_of_mdifferentiableOn (φ α).open_target hφm').contMDiffAt
        ((φ α).open_target.mem_nhds hu't)).of_le (by exact_mod_cast le_top)
    have hQψ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Q.symm ∘ ψ α) (e x') :=
      hQc.contMDiffAt.comp _ hψC
    have hg := ContMDiffAt.comp (f := Q.symm ∘ ψ α) (e x') hφC hQψ
    refine ⟨hg.congr_of_eventuallyEq heq.symm, ?_⟩
    have d1 : HasDilatationLE (ψ α) {e x'} 0 := hasDilatationLE_of_leftInverse le_rfl
      (fun x hx => hx ▸ hψm.mdifferentiableAt ((ψ α).open_source.mem_nhds hxe.2))
      (fun x hx => hx ▸ hψm'.mdifferentiableAt
        ((ψ α).open_target.mem_nhds ((ψ α).map_source hxe.2)))
      (fun x hx => hx ▸ eventuallyEq_of_mem ((ψ α).open_source.mem_nhds hxe.2)
        fun y hy => (ψ α).left_inv hy)
    have d2 : HasDilatationLE Q.symm (ψ α '' {e x'}) ε := by
      rintro _ ⟨_, rfl, rfl⟩ L hL
      rw [mfderiv_eq_fderiv, hQd.fderiv] at hL
      subst hL
      exact dilatation_symm_le hA (by linarith) hηε hAbij fun v => Ae.apply_symm_apply v
    have d3 : HasDilatationLE (φ α).symm ((Q.symm ∘ ψ α) '' {e x'}) 0 := by
      rw [image_singleton, comp_apply, hQs]
      exact hasDilatationLE_of_leftInverse le_rfl
        (fun x hx => hx ▸ hφm'.mdifferentiableAt ((φ α).open_target.mem_nhds hu't))
        (fun x hx => hx ▸ hφm.mdifferentiableAt ((φ α).open_source.mem_nhds
          ((φ α).map_target hu't)))
        (fun x hx => hx ▸ eventuallyEq_of_mem ((φ α).open_target.mem_nhds hu't)
          fun y hy => (φ α).right_inv hy)
    have d12 := d2.comp d1 (fun x hx => hx ▸ hψC.mdifferentiableAt one_ne_zero)
      (fun x hx => hx ▸ hQc.contMDiffAt.mdifferentiableAt one_ne_zero) (by simp)
    simp only [zero_add, zero_mul, sub_zero, div_one] at d12
    have d := d3.comp d12 (fun x hx => hx ▸ hQψ.mdifferentiableAt one_ne_zero)
      (fun x hx => hx ▸ hφC.mdifferentiableAt one_ne_zero) (by simp)
    simp only [add_zero, mul_zero, sub_zero, div_one] at d
    intro x hx L hL
    obtain rfl : x = e x' := hx
    exact d _ rfl L (hL.trans heq.symm.mfderiv_eq)
  exact ⟨e, fun x => rfl, fun x => (hloc x).1, fun x _ => (hloc x).2 x rfl⟩

end StableMappingClass.Moduli
