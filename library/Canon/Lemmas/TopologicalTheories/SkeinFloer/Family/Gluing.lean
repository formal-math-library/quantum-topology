/-
Local families of charts in the same coordinates glue to one family.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.DarbouxCharts
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Gluing families of charts

Let `κ` be coordinates with parameters such that every parameter in an open set over the
intersection is the centre of a family of charts in the coordinates `κ`.  On boxes around the
centres with zero coordinates the graphs of the second Lagrangian and the generating functions
agree, the boxes of one parameter being nested, so there is one family containing all the centres.

## Main results

* `FarTopology.SkeinFloer.exists_isChartData_glued`
-/

open Set Filter Topology Metric

noncomputable section

namespace FarTopology.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V} {d : ℕ}

/-- Two functions on a ball of coordinates with one coordinate differential and one common value
are equal. -/
theorem eq_of_coordGradient_eq {n : ℕ} {f₁ f₂ : Coord d × Coord n → ℂ} {t : Coord d} {ε : ℝ}
    (h₁ : ∀ q ∈ ball (0 : Coord n) ε, DifferentiableAt ℂ f₁ (t, q))
    (h₂ : ∀ q ∈ ball (0 : Coord n) ε, DifferentiableAt ℂ f₂ (t, q))
    (hgrad : ∀ q ∈ ball (0 : Coord n) ε, coordGradient f₁ (t, q) = coordGradient f₂ (t, q))
    {q₀ q : Coord n} (hq₀ : q₀ ∈ ball (0 : Coord n) ε) (hq : q ∈ ball (0 : Coord n) ε)
    (h0 : f₁ (t, q₀) = f₂ (t, q₀)) : f₁ (t, q) = f₂ (t, q) := by
  classical
  have hd : ∀ {f : Coord d × Coord n → ℂ} {q : Coord n}, DifferentiableAt ℂ f (t, q) →
      HasFDerivAt (fun q => f (t, q))
        ((fderiv ℂ f (t, q)).comp (ContinuousLinearMap.inr ℂ (Coord d) (Coord n))) q :=
    fun h => h.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right t _)
  refine (convex_ball _ _).eqOn_of_fderivWithin_eq (𝕜 := ℂ)
    (fun q hq => (hd (h₁ q hq)).differentiableAt.differentiableWithinAt)
    (fun q hq => (hd (h₂ q hq)).differentiableAt.differentiableWithinAt)
    (isOpen_ball.uniqueDiffOn) (fun q hq => ?_) hq₀ h0 hq
  rw [fderivWithin_of_isOpen isOpen_ball hq, fderivWithin_of_isOpen isOpen_ball hq,
    (hd (h₁ q hq)).fderiv, (hd (h₂ q hq)).fderiv]
  refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
  exact congrFun (hgrad q hq) j

variable [FiniteDimensional ℂ V]

/-- A box around a centre of a family of charts in the coordinates `κ`, on whose base the
differential of the generating function is small and has a zero on every slice. -/
structure IsCentredBox (L : PairData V)
    (κ : Coord d × Coord L.halfDim × Coord L.halfDim → V) (P : Set (Coord d)) (t₀ : Coord d)
    (f : Coord d × Coord L.halfDim → ℂ) (U : Set (Coord d × Coord L.halfDim × Coord L.halfDim))
    (r δ τ : ℝ) : Prop where
  /-- The local data. -/
  data : IsChartData L κ f U
  /-- The radii are positive and ordered. -/
  radii : 0 < τ ∧ 0 < δ ∧ 0 < r ∧ δ ≤ r ∧ τ ≤ r
  /-- The parameters stay in the given set. -/
  subset : ball t₀ τ ⊆ P
  /-- The box lies in the domain. -/
  box : ball t₀ r ×ˢ (ball 0 r ×ˢ ball 0 r) ⊆ U
  /-- The graph stays in the box. -/
  small : ∀ z ∈ ball t₀ τ ×ˢ ball 0 δ, coordGradient f z ∈ ball 0 r
  /-- Every slice has a critical point. -/
  crit : ∀ t ∈ ball t₀ τ, ∃ q ∈ ball 0 δ, coordGradient f (t, q) = 0
  /-- Open subsets of the box have open images. -/
  isOpen_image : ∀ A : Set (Coord d × Coord L.halfDim × Coord L.halfDim), IsOpen A →
    A ⊆ ball t₀ r ×ˢ (ball 0 r ×ˢ ball 0 r) → ∀ t, ∃ O : Set V, IsOpen O ∧
      O ∩ L.ambient = (fun a => κ (t, a)) '' {a | (t, a) ∈ A}

/-- A centre of a family of charts has a centred box. -/
theorem exists_isCentredBox {κ : Coord d × Coord L.halfDim × Coord L.halfDim → V}
    {P : Set (Coord d)} (hP : IsOpen P) {t₀ : Coord d} (ht₀ : t₀ ∈ P)
    {χ : Coord L.halfDim × Coord L.halfDim → V} (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = κ (t₀, 0))
    (hχinj : Function.Injective (fderiv ℂ χ 0))
    (hle : 𝓝[L.ambient] κ (t₀, 0) ≤ map χ (𝓝 0))
    {f : Coord d × Coord L.halfDim → ℂ} {U : Set (Coord d × Coord L.halfDim × Coord L.halfDim)}
    (h : IsChartData L κ f U) (hU : (t₀, 0) ∈ U) (hf : coordGradient f (t₀, 0) = 0) :
    ∃ r δ τ : ℝ, IsCentredBox L κ P t₀ f U r δ τ := by
  have hU' : (t₀, (0 : Coord L.halfDim)) ∈ zeroSection U := hU
  obtain ⟨e, R, hye, hes, -, -, -, -, hopen, -⟩ := exists_localCoordinates hχ hχ0 hχinj hle
    (h.analyticOn_map _ hU) rfl ((h.isOpen_domain.eventually_mem hU).mono h.mem_ambient)
    (fun a ha => eq_zero_of_form_eq (h.form_eq _ hU) ha) (h.isOpen_domain.mem_nhds hU)
  obtain ⟨r, hr, hbox⟩ := Metric.isOpen_iff.1 e.open_source _ hye
  have hbox' : ball t₀ r ×ˢ (ball (0 : Coord L.halfDim) r ×ˢ ball (0 : Coord L.halfDim) r) ⊆
      e.source := by
    rwa [ball_prod_same, ← Prod.zero_eq_mk, ball_prod_same]
  have hG : ContinuousAt (coordGradient f) (t₀, 0) :=
    (h.family.analyticAt_coordGradient hU').continuousAt
  obtain ⟨δ₀, hδ₀, hsmall⟩ := Metric.eventually_nhds_iff_ball.1
    (hG.eventually (ball_mem_nhds (coordGradient f (t₀, 0)) hr))
  rw [hf] at hsmall
  obtain ⟨α, hα, hα0, hαev⟩ := h.family.exists_inverse hχ hχ0 hχinj hle (t₀ := t₀)
    (a₀ := ((0 : Coord L.halfDim), (0 : Coord L.halfDim))) hU rfl
  have hfst : κ (t₀, 0) ∈ L.fst := (h.mem_fst_iff t₀ 0 0 hU).2 rfl
  have hsnd : κ (t₀, 0) ∈ L.snd := (h.mem_snd_iff t₀ 0 0 hU).2 ⟨hU', hf.symm⟩
  set δ := min δ₀ r with hδ
  have hδ' : 0 < δ := lt_min hδ₀ hr
  have hα' : Tendsto α (𝓝 (t₀, κ (t₀, 0))) (𝓝 ((0 : Coord L.halfDim), (0 : Coord L.halfDim))) :=
    hα0 ▸ hα.continuousAt
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ P ∧ ∃ q ∈ ball (0 : Coord L.halfDim) δ,
      coordGradient f (t, q) = 0 := by
    have ht : Tendsto (fun t : Coord d => (t, κ (t₀, 0))) (𝓝 t₀) (𝓝 (t₀, κ (t₀, 0))) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [hP.mem_nhds ht₀, ht.eventually hαev,
      ((continuous_fst.tendsto _).comp (hα'.comp ht)).eventually (ball_mem_nhds _ hδ')]
      with t h₁ h₂ h₃
    obtain ⟨hdom, hmap⟩ := h₂ (L.fst_subset hfst)
    refine ⟨h₁, _, h₃, ?_⟩
    change κ (t, (α (t, κ (t₀, 0))).1, (α (t, κ (t₀, 0))).2) = κ (t₀, 0) at hmap
    have hp := (h.mem_fst_iff t _ _ hdom).1 (hmap.symm ▸ hfst)
    exact (((h.mem_snd_iff t _ _ hdom).1 (hmap.symm ▸ hsnd)).2.symm.trans hp)
  obtain ⟨τ₀, hτ₀, hτ⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r, δ, min τ₀ δ, h, ⟨lt_min hτ₀ hδ', hδ', hr, min_le_right _ _,
    (min_le_right _ _).trans (min_le_right _ _)⟩,
    fun t ht => (hτ t (ball_subset_ball (min_le_left _ _) ht)).1, hbox'.trans hes, ?_,
    fun t ht => (hτ t (ball_subset_ball (min_le_left _ _) ht)).2,
    fun A hA hAbox => hopen A hA (hAbox.trans hbox')⟩
  rintro ⟨t, q⟩ ⟨ht, hq⟩
  refine hsmall _ ?_
  rw [← ball_prod_same]
  exact ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht,
    ball_subset_ball (min_le_left _ _) hq⟩

/-- **Families of charts in the same coordinates glue.** -/
theorem exists_isChartData_glued {κ : Coord d × Coord L.halfDim × Coord L.halfDim → V}
    {P : Set (Coord d)} (hP : IsOpen P)
    (hamb : ∀ x ∈ L.fst ∩ L.snd, ∃ χ : Coord L.halfDim × Coord L.halfDim → V,
      AnalyticAt ℂ χ 0 ∧ χ 0 = x ∧ Function.Injective (fderiv ℂ χ 0) ∧
        𝓝[L.ambient] x ≤ map χ (𝓝 0))
    (hloc : ∀ t ∈ P, κ (t, 0) ∈ L.fst ∩ L.snd →
      ∃ (f : Coord d × Coord L.halfDim → ℂ)
        (U : Set (Coord d × Coord L.halfDim × Coord L.halfDim)),
        IsChartData L κ f U ∧ (t, 0) ∈ U ∧ coordGradient f (t, 0) = 0) :
    ∃ (f : Coord d × Coord L.halfDim → ℂ)
      (U : Set (Coord d × Coord L.halfDim × Coord L.halfDim)),
      IsChartData L κ f U ∧ (∀ y ∈ U, y.1 ∈ P) ∧
        ∀ t ∈ P, κ (t, 0) ∈ L.fst ∩ L.snd → (t, 0) ∈ U ∧ coordGradient f (t, 0) = 0 := by
  classical
  choose fl Ul hdata hmem hcrit using
    fun i : {t // t ∈ P ∧ κ (t, 0) ∈ L.fst ∩ L.snd} => hloc i.1 i.2.1 i.2.2
  have hbox : ∀ i, ∃ r δ τ : ℝ, IsCentredBox L κ P i.1 (fl i) (Ul i) r δ τ := by
    intro i
    obtain ⟨χ, hχ, hχ0, hχinj, hle⟩ := hamb _ i.2.2
    exact exists_isCentredBox hP i.2.1 hχ hχ0 hχinj hle (hdata i) (hmem i) (hcrit i)
  choose r δ τ hB using hbox
  let W : {t // t ∈ P ∧ κ (t, 0) ∈ L.fst ∩ L.snd} → Set (Coord d × Coord L.halfDim) :=
    fun i => ball i.1 (τ i) ×ˢ ball 0 (δ i)
  let B : {t // t ∈ P ∧ κ (t, 0) ∈ L.fst ∩ L.snd} →
      Set (Coord d × Coord L.halfDim × Coord L.halfDim) :=
    fun i => ball i.1 (τ i) ×ˢ (ball 0 (δ i) ×ˢ ball 0 (r i))
  have hWo : ∀ i, IsOpen (W i) := fun i => isOpen_ball.prod isOpen_ball
  have hBo : ∀ i, IsOpen (B i) := fun i => isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  have hBbox : ∀ i, B i ⊆ ball i.1 (r i) ×ˢ (ball 0 (r i) ×ˢ ball 0 (r i)) := fun i =>
    prod_mono (ball_subset_ball (hB i).radii.2.2.2.2)
      (prod_mono (ball_subset_ball (hB i).radii.2.2.2.1) Subset.rfl)
  have hBU : ∀ i, B i ⊆ Ul i := fun i => (hBbox i).trans (hB i).box
  have hWU : ∀ i, W i ⊆ zeroSection (Ul i) := fun i z hz =>
    hBU i ⟨hz.1, hz.2, mem_ball_self (hB i).radii.2.2.1⟩
  have hgraphB : ∀ i, ∀ z ∈ W i, (z.1, z.2, coordGradient (fl i) z) ∈ B i := fun i z hz =>
    ⟨hz.1, hz.2, (hB i).small z hz⟩
  -- the graphs agree
  have hG : ∀ i j, ∀ z ∈ W i, z ∈ W j → coordGradient (fl i) z = coordGradient (fl j) z := by
    have key : ∀ i j, r j ≤ r i → ∀ z ∈ W i, z ∈ W j →
        coordGradient (fl i) z = coordGradient (fl j) z := by
      intro i j hij z hzi hzj
      have hsnd : κ (z.1, z.2, coordGradient (fl j) z) ∈ L.snd :=
        ((hdata j).mem_snd_iff z.1 z.2 _ (hBU j (hgraphB j z hzj))).2 ⟨hWU j hzj, rfl⟩
      exact ((((hdata i).mem_snd_iff z.1 z.2 _ (hBU i ⟨hzi.1, hzi.2,
        ball_subset_ball hij ((hB j).small z hzj)⟩)).1 hsnd).2).symm
    intro i j z hzi hzj
    rcases le_total (r j) (r i) with h | h
    · exact key i j h z hzi hzj
    · exact (key j i h z hzj hzi).symm
  -- the generating functions agree
  have hF : ∀ i j, ∀ z ∈ W i, z ∈ W j → fl i z = fl j z := by
    have key : ∀ i j, δ j ≤ δ i → ∀ z ∈ W i, z ∈ W j → fl i z = fl j z := by
      rintro i j hij ⟨t, q⟩ hzi hzj
      obtain ⟨q₀, hq₀, hzero⟩ := (hB j).crit t hzj.1
      have hmi : ∀ q' ∈ ball (0 : Coord L.halfDim) (δ j), (t, q') ∈ W i := fun q' hq' =>
        ⟨hzi.1, ball_subset_ball hij hq'⟩
      have hmj : ∀ q' ∈ ball (0 : Coord L.halfDim) (δ j), (t, q') ∈ W j := fun q' hq' =>
        ⟨hzj.1, hq'⟩
      refine eq_of_coordGradient_eq
        (fun q' hq' => ((hdata i).analyticOn_gen _ (hWU i (hmi q' hq'))).differentiableAt)
        (fun q' hq' => ((hdata j).analyticOn_gen _ (hWU j (hmj q' hq'))).differentiableAt)
        (fun q' hq' => hG i j _ (hmi q' hq') (hmj q' hq')) hq₀ hzj.2 ?_
      rw [(hdata i).gen_eq_zero _ (hWU i (hmi q₀ hq₀))
        ((hG i j _ (hmi q₀ hq₀) (hmj q₀ hq₀)).trans hzero),
        (hdata j).gen_eq_zero _ (hWU j (hmj q₀ hq₀)) hzero]
    intro i j z hzi hzj
    rcases le_total (δ j) (δ i) with h | h
    · exact key i j h z hzi hzj
    · exact (key j i h z hzj hzi).symm
  let f : Coord d × Coord L.halfDim → ℂ :=
    fun z => if h : ∃ i, z ∈ W i then fl h.choose z else 0
  have hfeq : ∀ i, ∀ z ∈ W i, f z = fl i z := fun i z hz => by
    have h : ∃ i, z ∈ W i := ⟨i, hz⟩
    simp only [f, dif_pos h]
    exact hF _ _ z h.choose_spec hz
  have hfnhds : ∀ i, ∀ z ∈ W i, f =ᶠ[𝓝 z] fl i := fun i z hz =>
    eventually_of_mem ((hWo i).mem_nhds hz) (hfeq i)
  have hgrad : ∀ i, ∀ z ∈ W i, coordGradient f z = coordGradient (fl i) z := fun i z hz => by
    funext j
    rw [coordGradient, coordGradient, (hfnhds i z hz).fderiv_eq]
  have hgradd : ∀ i, ∀ z ∈ W i,
      fderiv ℂ (coordGradient f) z = fderiv ℂ (coordGradient (fl i)) z := fun i z hz =>
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem ((hWo i).mem_nhds hz) (hgrad i))
  have hzs : ∀ z, z ∈ zeroSection (⋃ i, B i) ↔ ∃ i, z ∈ W i := fun z =>
    ⟨fun h => (mem_iUnion.1 h).imp fun i hi => ⟨hi.1, hi.2.1⟩, fun ⟨i, hi⟩ =>
      mem_iUnion.2 ⟨i, hi.1, hi.2, mem_ball_self (hB i).radii.2.2.1⟩⟩
  refine ⟨f, ⋃ i, B i, ⟨isOpen_iUnion hBo, fun y hy => ?_, fun z hz => ?_, fun z hz => ?_,
    fun y hy => ?_, ?_, fun t => ?_, fun y hy => ?_, fun t q p hy => ?_, fun t q p hy => ?_,
    fun z hz h0 => ?_, fun z hz => ?_⟩, fun y hy => ?_, fun t ht hx => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact (hdata i).analyticOn_map _ (hBU i hi)
  · obtain ⟨i, hi⟩ := (hzs z).1 hz
    exact ((hdata i).analyticOn_gen _ (hWU i hi)).congr (hfnhds i z hi).symm
  · obtain ⟨i, hi⟩ := (hzs z).1 hz
    rw [hgrad i z hi]
    exact mem_iUnion.2 ⟨i, hgraphB i z hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact (hdata i).mem_ambient _ (hBU i hi)
  · have key : ∀ i j, r j ≤ r i → ∀ t a b, (t, a) ∈ B i → (t, b) ∈ B j →
        κ (t, a) = κ (t, b) → a = b := fun i j hij t a b ha hb =>
      (hdata i).injective t a b (hBU i ha) ((hB i).box ⟨(hBbox i ha).1,
        ball_subset_ball hij (hBbox j hb).2.1, ball_subset_ball hij (hBbox j hb).2.2⟩)
    intro t a b ha hb hab
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := mem_iUnion.1 hb
    rcases le_total (r j) (r i) with h | h
    · exact key i j h t a b hi hj hab
    · exact (key j i h t b a hj hi hab.symm).symm
  · choose O hO hOeq using fun i => (hB i).isOpen_image (B i) (hBo i) (hBbox i) t
    refine ⟨⋃ i, O i, isOpen_iUnion hO, ?_⟩
    rw [iUnion_inter, show {a | (t, a) ∈ ⋃ i, B i} = ⋃ i, {a | (t, a) ∈ B i} by ext a; simp,
      image_iUnion]
    exact iUnion_congr hOeq
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact (hdata i).form_eq _ (hBU i hi)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact (hdata i).mem_fst_iff t q p (hBU i hi)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    have hW : (t, q) ∈ W i := ⟨hi.1, hi.2.1⟩
    rw [(hdata i).mem_snd_iff t q p (hBU i hi), hgrad i _ hW]
    exact and_congr_left fun _ => iff_of_true (hWU i hW) ((hzs _).2 ⟨i, hW⟩)
  · obtain ⟨i, hi⟩ := (hzs z).1 hz
    rw [hfeq i z hi]
    exact (hdata i).gen_eq_zero z (hWU i hi) (by rwa [← hgrad i z hi])
  · obtain ⟨i, hi⟩ := (hzs z).1 hz
    simp only [projectionRatio, hgrad i z hi, hgradd i z hi]
    exact (hdata i).ratio_ne_zero z (hWU i hi)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact (hB i).subset hi.1
  · let i : {t // t ∈ P ∧ κ (t, 0) ∈ L.fst ∩ L.snd} := ⟨t, ht, hx⟩
    have hW : (t, (0 : Coord L.halfDim)) ∈ W i :=
      ⟨mem_ball_self (hB i).radii.1, mem_ball_self (hB i).radii.2.1⟩
    exact ⟨(hzs _).2 ⟨i, hW⟩, (hgrad i _ hW).trans (hcrit i)⟩

end FarTopology.SkeinFloer

end
