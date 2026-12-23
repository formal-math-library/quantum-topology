import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerDarts
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.GraphParam
import Canon.Other.Proofs.Lemmas.Manifold.GroupIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# The fingered system has a frame

The bands along the beta circles are pushed with them, those along the alpha circles are kept. A
dart away from the chart goes to the quadrant of the new chart which holds its quadrant; the
quadrants at the two new crossings are told by the sides of the alpha line and of the finger.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.FingerChart.IsFingered.beta_eq_image`: the pushed circles;
* `Canon.Floer.Heegaard.CurveSystem.FingerChart.IsFingered.nonempty_fingerFrame`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.FingerChart

open Nice
open Examples (E2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o}

/-- A beta circle is not within the chart. -/
theorem exists_core_notMem (c : H.FingerChart o) (F : H.CurveFrame o) (i : Fin m) :
    ∃ t, F.core false i t ∉ c.chart.source := by
  by_contra! hall
  have hsub : H.beta i ⊆ c.chart.source := by
    show H.circle false i ⊆ _
    rw [← F.range_core false i]
    rintro _ ⟨t, rfl⟩
    exact hall t
  have hi : IsCompact (H.beta i) := F.isCompact_circle false i
  obtain ⟨z, hz, hmax⟩ := hi.exists_isMaxOn ⟨_, F.core_mem_circle false i 0⟩
    (((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp_continuousOn
      (c.chart.continuousOn.mono hsub)) : ContinuousOn (fun z => c.chart z 0) (H.beta i))
  set x₀ := c.chart z 0
  have hzline : c.chart.symm !₂[x₀, 0] = z := by
    conv_rhs => rw [← c.chart.left_inv (hsub hz)]
    have := (c.beta_iff z (hsub hz)).1 (mem_iUnion.2 ⟨i, hz⟩)
    congr 1
    ext l; fin_cases l <;> simp [x₀, this]
  have hcl : IsClosed (⋃ j : {j // j ≠ i}, H.beta j) :=
    isClosed_iUnion_of_finite fun j : {j // j ≠ i} => (F.isCompact_circle false j).isClosed
  have hout : z ∈ (⋃ j : {j // j ≠ i}, H.beta j)ᶜ := fun h => by
    obtain ⟨⟨j, hj⟩, hjz⟩ := mem_iUnion.1 h
    exact Set.disjoint_left.1 (F.disjoint false hj) hjz hz
  have ht : Tendsto (fun e : ℝ => c.chart.symm !₂[x₀ + e, 0]) (𝓝[>] 0) (𝓝 z) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((c.continuous_symm.comp (by fun_prop)).tendsto' 0 z
      (by simpa using hzline))
  obtain ⟨e, he, hepos⟩ :=
    ((ht.eventually (hcl.isOpen_compl.mem_nhds hout)).and self_mem_nhdsWithin).exists
  have hmem : c.chart.symm !₂[x₀ + e, 0] ∈ H.beta i := by
    obtain ⟨j, hj⟩ := mem_iUnion.1
      ((c.beta_iff _ (c.symm_mem_source !₂[x₀ + e, 0])).2 (by rw [c.apply_symm]; simp))
    by_cases e' : j = i
    · exact e' ▸ hj
    · exact absurd (mem_iUnion.2 ⟨⟨j, e'⟩, hj⟩) he
  have := hmax hmem
  simp [c.apply_symm, x₀] at this
  exact (not_lt.2 this) hepos

omit [T2Space S] in
/-- A map which moves only points of a set of the chart keeps the chart. -/
theorem apply_mem_source_iff (c : H.FingerChart o) {φ : S → S} (hφ : Injective φ) {K : Set S}
    (hKc : K ⊆ c.chart.source) (hout : ∀ z ∉ K, φ z = z) {z : S} :
    φ z ∈ c.chart.source ↔ z ∈ c.chart.source := by
  constructor
  · intro h
    by_contra hz
    rw [hout z fun hK => hz (hKc hK)] at h
    exact hz h
  · intro h
    by_contra hz
    have := hφ (hout (φ z) fun hK => hz (hKc hK))
    exact hz (this.symm ▸ h)

/-- The beta circles of the fingered system are the pushed ones, circle by circle. -/
theorem IsFingered.beta_eq_image (hf : c.IsFingered H') (F : H.CurveFrame o)
    (F₀ : H'.CurveFrame o) {φ : S → S} (hφ : Bijective φ) (hφc : Continuous φ) {K : Set S}
    (hKc : K ⊆ c.chart.source) (hout : ∀ z ∉ K, φ z = z)
    (himg : ∀ z ∈ c.chart.source,
      z ∈ φ '' H.betaUnion ↔ c.chart z 1 = fingerProfile (c.chart z 0)) (i : Fin m) :
    H'.beta i = φ '' H.beta i := by
  have hU : φ '' H.betaUnion = H'.betaUnion := by
    ext z
    by_cases hz : z ∈ c.chart.source
    · rw [himg z hz, hf.beta_iff z hz]
    · rw [(hf.eventually_betaUnion_iff hz).self_of_nhds]
      conv_lhs => rw [← hout z fun h => hz (hKc h)]
      exact hφ.1.mem_set_image
  have hsub : ∀ j, φ '' H.beta j ⊆ H'.beta j := by
    intro j
    obtain ⟨t, ht⟩ := c.exists_core_notMem F j
    set z := F.core false j t
    have hzj : z ∈ H'.beta j :=
      ((hf.eventually_beta_iff z ht).self_of_nhds j).2 (F.core_mem_circle false j t)
    have hpre : IsPreconnected (φ '' H.beta j) := by
      refine IsPreconnected.image ?_ _ hφc.continuousOn
      show IsPreconnected (H.circle false j)
      rw [← F.range_core false j]
      exact isPreconnected_range ((F.continuous_band false j).comp (Continuous.prodMk_left 0))
    have hzim : z ∈ φ '' H.beta j :=
      ⟨z, F.core_mem_circle false j t, hout z fun h => ht (hKc h)⟩
    set V := ⋃ l : {l // l ≠ j}, H'.beta l
    have hdj : ∀ y, y ∈ H'.beta j → y ∉ V := fun y hy hV => by
      obtain ⟨⟨l, hl⟩, hly⟩ := mem_iUnion.1 hV
      exact Set.disjoint_left.1 (F₀.disjoint false hl) hly hy
    have hcov : φ '' H.beta j ⊆ H'.beta j ∪ V := fun y hy => by
      have hy' : y ∈ H'.betaUnion := hU ▸ image_mono (fun x hx => mem_iUnion.2 ⟨j, hx⟩) hy
      obtain ⟨l, hl⟩ := mem_iUnion.1 hy'
      by_cases e : l = j
      · exact Or.inl (e ▸ hl)
      · exact Or.inr (mem_iUnion.2 ⟨⟨l, e⟩, hl⟩)
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ V
      (F₀.isCompact_circle false j).isClosed
      (isClosed_iUnion_of_finite fun l : {l // l ≠ j} => (F₀.isCompact_circle false l).isClosed)
      hcov ?_).resolve_right fun h => hdj z hzj (h hzim)
    exact eq_empty_iff_forall_notMem.2 fun y hy => hdj y hy.2.1 hy.2.2
  refine Subset.antisymm (fun y hy => ?_) (hsub i)
  have hy' : y ∈ φ '' H.betaUnion := hU.symm ▸ mem_iUnion.2 ⟨i, hy⟩
  obtain ⟨x, hx, rfl⟩ := hy'
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  obtain rfl : j = i := by
    by_contra hne
    exact Set.disjoint_left.1 (F₀.disjoint false hne) (hsub j ⟨x, hj, rfl⟩) hy
  exact ⟨x, hj, rfl⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The values of a continuous function of times at which a periodic set is avoided stay in the
period of one of them. -/
theorem mem_Ioo_of_avoid {W : Set ℝ} {T : ℝ → ℝ} (hT : Continuous T) (hW : ∀ x, T x ∈ W) {b : ℝ}
    (hb : b ∉ W) (hb' : b + 1 ∉ W) {x₀ : ℝ} (h₀ : T x₀ ∈ Ioo b (b + 1)) (x : ℝ) :
    T x ∈ Ioo b (b + 1) := by
  have key : ∀ y, y ∈ uIcc (T x₀) (T x) → y ∈ W := fun y hy => by
    obtain ⟨x', -, rfl⟩ := intermediate_value_uIcc hT.continuousOn hy
    exact hW x'
  constructor
  · by_contra! h
    exact hb (key b (mem_uIcc.2 (Or.inr ⟨h, h₀.1.le⟩)))
  · by_contra! h
    exact hb' (key _ (mem_uIcc.2 (Or.inl ⟨h₀.2.le, h⟩)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The side of the finger at height one, near a crossing with the alpha line. -/
theorem sgn_mul_fingerProfile_sub_one {r b : Bool} {x : ℝ} (hx : |x - sgn r| < 1)
    (h : 0 < -(sgn r * sgn b) * (x - sgn r)) : 0 < sgn b * (fingerProfile x - 1) := by
  rw [abs_lt] at hx
  cases r <;> cases b <;> simp only [sgn_true, sgn_false] at hx h ⊢
  · have := fingerProfile_lt_one_iff.2 (show 1 < x ^ 2 by nlinarith); linarith
  · have := one_lt_fingerProfile_iff.2 (show x ^ 2 < 1 by nlinarith); linarith
  · have := fingerProfile_lt_one_iff.2 (show 1 < x ^ 2 by nlinarith); linarith
  · have := one_lt_fingerProfile_iff.2 (show x ^ 2 < 1 by nlinarith); linarith

variable [CompactSpace S]

/-- The system fingered in a chart between a beta and an alpha edge has a frame with the old
darts and eight new ones. -/
theorem IsFingered.nonempty_fingerFrame (hf : c.IsFingered H') (F : H.CurveFrame o)
    (F₀ : H'.CurveFrame o) {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool}
    (h₁ : c.chart.symm !₂[0, 0] = F.core false i u₁)
    (h₂ : c.chart.symm !₂[0, 1] = F.core true j u₂)
    (hv : ∀ᶠ w in 𝓝[>] 0, F.band false i (u₁, sgn v * w) ∈ c.chart.source ∧
      0 < c.chart (F.band false i (u₁, sgn v * w)) 1)
    (hv' : ∀ᶠ w in 𝓝[>] 0, F.band true j (u₂, sgn v' * w) ∈ c.chart.source ∧
      c.chart (F.band true j (u₂, sgn v' * w)) 1 < 1) :
    Nonempty (c.FingerFrame F H' i j u₁ u₂ v v') := by
  classical
  obtain ⟨Φ, K, hK, hKc, hΦ, h0, hout, himg⟩ := c.exists_push
  set φ := Φ 1
  have hφo : IsOrientationPreserving o o φ := IsCompactlyIsotopicToId.isOrientationPreserving
    ⟨Φ, hΦ, contMDiff_symm_family Φ hΦ, h0, rfl, K, hK, hout⟩
  have hout1 : ∀ z ∉ K, φ z = z := hout 1
  have hmem : ∀ {z}, φ z ∈ c.chart.source ↔ z ∈ c.chart.source :=
    c.apply_mem_source_iff φ.injective hKc hout1
  have hbeta := hf.beta_eq_image F F₀ φ.bijective φ.continuous hKc hout1 himg
  -- the frame
  let band' : Bool → Fin m → ℝ × ℝ → S := fun a l =>
    bif a then F.band true l else φ ∘ F.band false l
  let G : H'.CurveFrame o :=
    { isTransverse := hf.isTransverse F.isTransverse
      band := band'
      isOrientedBand := fun a l => by
        cases a
        · exact ⟨(F.isOrientedBand false l).1.comp_diffeomorphism (φ := φ.toHomeomorph)
            ⟨φ.contMDiff, φ.symm.contMDiff⟩, hφo.comp (F.isOrientedBand false l).2
            (φ.contMDiff.mdifferentiable (by simp))
            ((F.isOrientedBand false l).1.contMDiff.mdifferentiable (by simp))⟩
        · exact F.isOrientedBand true l
      range_core := fun a l => by
        cases a
        · show (range fun t => φ (F.band false l (t, 0))) = H'.beta l
          rw [hbeta l]
          exact (range_comp φ fun t => F.band false l (t, (0 : ℝ))).trans
            (congrArg (φ '' ·) (F.range_core false l))
        · show (range fun t => F.band true l (t, 0)) = H'.alpha l
          rw [hf.alpha_eq]
          exact F.range_core true l
      disjoint := F₀.disjoint }
  have hGeq : ∀ a l q, F.band a l q ∉ c.chart.source → G.band a l q = F.band a l q := by
    intro a l q hq
    cases a
    · exact hout1 _ fun h => hq (hKc h)
    · rfl
  have hGmem : ∀ a l t, G.core a l t ∈ c.chart.source ↔ F.core a l t ∈ c.chart.source := by
    intro a l t
    cases a
    · exact hmem
    · exact Iff.rfl
  have hnest : ∀ {t : ℝ} {P : ℝ × ℝ → Prop}, (∀ᶠ q in 𝓝 (t, (0 : ℝ)), P q) →
      ∀ᶠ u in 𝓝[≠] 0, ∀ᶠ w in 𝓝[≠] 0, P (t + u, w) := fun {t P} h => by
    rw [nhds_prod_eq] at h
    have ht : Tendsto (fun u : ℝ => t + u) (𝓝[≠] 0) (𝓝 t) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.add continuous_id).tendsto' 0 t
        (add_zero t))
    exact (ht.eventually h.curry).mono fun u hu => hu.filter_mono nhdsWithin_le_nhds
  -- old crossings
  have hcross : ∀ {z}, z ∈ H.crossings → z ∉ c.chart.source := fun {z} hz hs => by
    have h1 := (c.alpha_iff z hs).1 hz.1
    have h0 := (c.beta_iff z hs).1 hz.2
    linarith
  have holdmem : ∀ {z}, z ∈ H.crossings → z ∈ H'.crossings := fun hz =>
    hf.crossings_eq.symm ▸ Or.inl hz
  have htimes : ∀ a l t, F.core a l t ∈ H.crossings → G.core a l t = F.core a l t :=
    fun a l t h => hGeq a l _ (hcross h)
  have hquad : ∀ d : H.Dart, ∃ q', ∀ᶠ z in 𝓝 (d.1 : S),
      (dartChart F.isTransverse d.1).chart z ∈ openQuadrant d.2 →
        (dartChart G.isTransverse ⟨d.1, holdmem d.1.2⟩).chart z ∈ openQuadrant q' := by
    intro d
    set c₀ := dartChart F.isTransverse d.1
    set c₁ := dartChart G.isTransverse (⟨d.1, holdmem d.1.2⟩ : H'.crossings)
    refine exists_openQuadrant_eventually c₀.mem_source c₁.mem_source c₀.apply_eq_zero ?_ d.2
    filter_upwards [c₀.chart.open_source.mem_nhds c₀.mem_source,
      c₁.chart.open_source.mem_nhds c₁.mem_source,
      hf.eventually_betaUnion_iff (hcross d.1.2)] with z hz hz' hb
    constructor
    · intro h
      exact (c₀.beta_iff z hz).1 (hb.1 ((c₁.beta_iff z hz').2 h))
    · intro h
      exact (c₀.alpha_iff z hz).1 (hf.alphaUnion_eq ▸ (c₁.alpha_iff z hz').2 h)
  choose π hπ using hquad
  let old : H.Dart → H'.Dart := fun d => (⟨d.1, holdmem d.1.2⟩, π d)
  have hold : ∀ {a l t σ w d}, F.DartAt a l t σ w d → G.DartAt a l t σ w (old d) := by
    intro a l t σ w d hd
    have hd1 : (d.1 : S) = F.core a l t := hd.1
    have ht : F.core a l t ∈ H.crossings := hd1 ▸ d.1.2
    refine ⟨hd1.trans (htimes a l t ht).symm, ?_⟩
    have hband : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), G.band a l q = F.band a l q := by
      have hq : F.band a l (t, 0) ∉ K := fun h => hcross ht (hKc h)
      filter_upwards [(F.continuous_band a l).continuousAt.eventually_mem
        (hK.isClosed.isOpen_compl.mem_nhds hq)] with q hq
      cases a
      · exact hout1 _ hq
      · rfl
    have hcl : ∀ᶠ q in 𝓝 (t, (0 : ℝ)),
        (dartChart F.isTransverse d.1).chart (F.band a l q) ∈ openQuadrant d.2 →
          F.band a l q ∈ (dartChart G.isTransverse ⟨d.1, holdmem d.1.2⟩).chart.source ∧
          (dartChart G.isTransverse ⟨d.1, holdmem d.1.2⟩).chart (F.band a l q) ∈
            openQuadrant (π d) := by
      have e : F.band a l (t, 0) = (d.1 : S) := hd1.symm
      have hT := (F.continuous_band a l).tendsto' (t, (0 : ℝ)) _ e
      filter_upwards [hT.eventually (hπ d), hT.eventually
        ((dartChart G.isTransverse ⟨d.1, holdmem d.1.2⟩).chart.open_source.eventually_mem
          (dartChart G.isTransverse ⟨d.1, holdmem d.1.2⟩).mem_source)] with q h1 h2 h3
      exact ⟨h2, h1 h3⟩
    filter_upwards [hd.2, hnest hband, hnest hcl] with u hu hu' hu''
    filter_upwards [hu, hu', hu''] with w' hw hw' hw'' h1 h2
    rw [hw']
    exact hw'' (hw h1 h2).2
  have holdinj : Injective old := fun d d' h => by
    obtain ⟨l, t, σ, w, hd⟩ := F.exists_dartAt true d
    obtain ⟨l', t', σ', w', hd'⟩ := F.exists_dartAt true d'
    obtain ⟨rfl, rfl, rfl, n, rfl⟩ := (hold hd).rep_eq (h.symm ▸ hold hd')
    exact (hd.add_int n).eq hd'
  -- the times of the three graphs
  have hlineA : ∀ z ∈ c.chart.source,
      z ∈ H.circleUnion true ↔ c.chart z 1 = (fun _ => 1) (c.chart z 0) :=
    c.alpha_iff
  have hlineB : ∀ z ∈ c.chart.source,
      z ∈ H.circleUnion false ↔ c.chart z 1 = (fun _ => 0) (c.chart z 0) :=
    c.beta_iff
  have hlineG : ∀ z ∈ c.chart.source,
      z ∈ H'.circleUnion false ↔ c.chart z 1 = fingerProfile (c.chart z 0) := hf.beta_iff
  have hu₁ : F.core false i u₁ ∈ c.chart.source := h₁ ▸ c.symm_mem_source _
  have hu₂ : F.core true j u₂ ∈ c.chart.source := h₂ ▸ c.symm_mem_source _
  obtain ⟨σA, TA, hA, hA0⟩ := F.exists_graphTime c.target_eq continuous_const hlineA hu₂
  obtain ⟨σB, TB, hB, hB0⟩ := F.exists_graphTime c.target_eq continuous_const hlineB hu₁
  obtain ⟨σG, TG, hG, hG0⟩ := G.exists_graphTime c.target_eq contDiff_fingerProfile.continuous
    hlineG ((hGmem false i u₁).2 hu₁)
  rw [← h₂, c.apply_symm] at hA0
  rw [← h₁, c.apply_symm] at hB0
  simp only [Matrix.cons_val_zero] at hA0 hB0
  have hdir : ∀ {a : Bool} {l : Fin m} {σ s e : Bool} {φ₀ : ℝ → ℝ} {T : ℝ → ℝ} {x₀ : ℝ},
      F.GraphTime a l c.chart φ₀ σ T → ContDiff ℝ ∞ φ₀ →
      (∀ z ∈ c.chart.source, z ∈ H.circleUnion a ↔ c.chart z 1 = φ₀ (c.chart z 0)) →
      (∀ᶠ w in 𝓝[>] 0, 0 < sgn e * (c.chart (F.band a l (T x₀, sgn s * w)) 1 -
        φ₀ (c.chart (F.band a l (T x₀, sgn s * w)) 0))) → σ = (s == e) := by
    intro a l σ s e φ₀ T x₀ hT hφ₀ hline hside
    have ht : Tendsto (fun w : ℝ => (T x₀, sgn s * w)) (𝓝[>] 0) (𝓝 (T x₀, (0 : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.prodMk
        (continuous_const.mul continuous_id)).tendsto' 0 _ (by simp))
    obtain ⟨w, ⟨⟨-, hside'⟩, he⟩, hw⟩ := (((ht.eventually
      (hT.eventually_side c.isPositive c.target_eq hφ₀ hline x₀)).and hside).and
        self_mem_nhdsWithin).exists
    have hw' : (0 : ℝ) < w := hw
    have hne : sgn s * w ≠ 0 := mul_ne_zero (by cases s <;> simp) hw'.ne'
    have h1 := hside' hne
    cases σ <;> cases s <;> cases e <;> simp at h1 he ⊢ <;> nlinarith
  have hσA : σA = !v' := by
    have := hdir (s := v') (e := false) (x₀ := 0) hA contDiff_const hlineA
      (hv'.mono fun w hw => by rw [hA0]; simpa using hw.2)
    rw [this]
    cases v' <;> rfl
  have hσB : σB = v := by
    have := hdir (s := v) (e := true) (x₀ := 0) hB contDiff_const hlineB
      (hv.mono fun w hw => by rw [hB0]; simpa using hw.2)
    rw [this]
    cases v <;> rfl
  subst σA σB
  -- the finger runs along its circle as the old line did
  obtain ⟨t₀, ht₀⟩ := c.exists_core_notMem F i
  set b := t₀ + ⌊u₁ - t₀⌋
  set W := {t | F.core false i t ∈ c.chart.source}
  have hbW : ∀ n : ℤ, b + n ∉ W := fun n h => by
    refine ht₀ ?_
    have h' : F.band false i (t₀ + ⌊u₁ - t₀⌋ + n, 0) ∈ c.chart.source := h
    rwa [F.band_add_int, F.band_add_int] at h'
  have hb₁ : u₁ ∈ Ioo b (b + 1) := by
    refine ⟨lt_of_le_of_ne ?_ fun e => ?_, ?_⟩
    · have := Int.floor_le (u₁ - t₀); simp only [b]; linarith
    · exact hbW 0 (by simpa [W, e] using hu₁)
    · have := Int.lt_floor_add_one (u₁ - t₀); simp only [b]; linarith
  have hwin : ∀ {T : ℝ → ℝ} {x₀ : ℝ}, Continuous T → (∀ x, T x ∈ W) → T x₀ = u₁ →
      ∀ x, T x ∈ Ioo b (b + 1) := fun {T x₀} hT hW h x =>
    mem_Ioo_of_avoid hT hW (by simpa using hbW 0) (by simpa using hbW 1)
      (x₀ := x₀) (h.symm ▸ hb₁) x
  have hGW : ∀ x, TG x ∈ W := fun x => (hGmem false i _).1 (hG.core_eq x ▸ c.symm_mem_source _)
  have hBW : ∀ x, TB x ∈ W := fun x => show F.core false i (TB x) ∈ _ from
    hB.core_eq x ▸ c.symm_mem_source _
  have hσG : σG = v := by
    obtain ⟨R₀, hR₀⟩ := ((hK.image_of_continuousOn (c.chart.continuousOn.mono hKc)).image
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).bddAbove
    have hfar : ∀ x, max R₀ 2 < x → TG x = TB x := by
      intro x hx
      have hxK : c.chart.symm !₂[x, 0] ∉ K := fun h => by
        have := hR₀ (mem_image_of_mem _ (mem_image_of_mem _ h))
        simp [c.apply_symm] at this
        linarith [le_max_left R₀ 2]
      have hp : fingerProfile x = 0 :=
        fingerProfile_eq_zero (by nlinarith [le_max_right R₀ 2])
      have e : G.core false i (TG x) = G.core false i (TB x) := by
        rw [hG.core_eq, hp]
        show _ = φ (F.core false i (TB x))
        rw [hB.core_eq, hout1 _ hxK]
      obtain ⟨-, n, hn⟩ := G.eq_of_core_eq e
      have h1 := hwin hG.continuous hGW hG0 x
      have h2 := hwin hB.continuous hBW hB0 x
      have hlo : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2]
      have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2]
      rw [Int.cast_lt] at hlo hhi
      obtain rfl : n = 0 := by omega
      simpa using hn.symm
    have h1 := hG.sgn_mul_sub_pos (show max R₀ 2 + 1 < max R₀ 2 + 2 by linarith)
    have h2 := hB.sgn_mul_sub_pos (show max R₀ 2 + 1 < max R₀ 2 + 2 by linarith)
    rw [hfar _ (by linarith), hfar _ (by linarith)] at h1
    cases σG <;> cases v <;> simp at h1 h2 ⊢ <;> linarith
  subst σG
  -- the new crossings
  set P : Bool → S := fun r => c.chart.symm !₂[sgn r, 1]
  have hPs : ∀ r, P r ∈ c.chart.source := fun r => c.symm_mem_source _
  have hPc : ∀ r, c.chart (P r) = !₂[sgn r, 1] := fun r => c.apply_symm _
  have hcr : ∀ z, z ∈ H'.crossings ↔ z ∈ H.crossings ∨ ∃ r, z = P r := fun z => by
    rw [hf.crossings_eq, mem_union, mem_insert_iff, mem_singleton_iff]
    refine or_congr Iff.rfl ⟨fun h => h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩, ?_⟩
    rintro ⟨_ | _, rfl⟩
    exacts [Or.inr rfl, Or.inl rfl]
  have hP : ∀ r, P r ∈ H'.crossings := fun r => (hcr _).2 (Or.inr ⟨r, rfl⟩)
  have hTA : ∀ r, F.core true j (TA (sgn r)) = P r := fun r => hA.core_eq _
  have hTG : ∀ r, G.core false i (TG (sgn r)) = P r := fun r => by
    rw [hG.core_eq, fingerProfile_eq_one_iff.2 (by cases r <;> simp)]
  have hsA : ∀ r, ∃ s : Bool, ∀ᶠ z in 𝓝 (P r), ∀ e : Bool,
      0 < sgn e * (c.chart z 1 - (fun _ => (1 : ℝ)) (c.chart z 0)) →
        0 < sgn (s == e) * (dartChart G.isTransverse ⟨P r, hP r⟩).chart z 1 := fun r => by
    set c₁ := dartChart G.isTransverse (⟨P r, hP r⟩ : H'.crossings)
    refine exists_side_eventually (hPs r) c₁.mem_source c₁.apply_eq_zero continuous_const ?_
    filter_upwards [c₁.chart.open_source.mem_nhds c₁.mem_source,
      c.chart.open_source.mem_nhds (hPs r)] with z hz hz'
    rw [← c₁.alpha_iff z hz, hf.alphaUnion_eq]
    exact c.alpha_iff z hz'
  have hsB : ∀ r, ∃ s : Bool, ∀ᶠ z in 𝓝 (P r), ∀ e : Bool,
      0 < sgn e * (c.chart z 1 - fingerProfile (c.chart z 0)) →
        0 < sgn (s == e) * (dartChart G.isTransverse ⟨P r, hP r⟩).chart z 0 := fun r => by
    set c₁ := dartChart G.isTransverse (⟨P r, hP r⟩ : H'.crossings)
    refine exists_side_eventually (hPs r) c₁.mem_source c₁.apply_eq_zero
      contDiff_fingerProfile.continuous ?_
    filter_upwards [c₁.chart.open_source.mem_nhds c₁.mem_source,
      c.chart.open_source.mem_nhds (hPs r)] with z hz hz'
    rw [← c₁.beta_iff z hz]
    exact hf.beta_iff z hz'
  choose sA hsA using hsA
  choose sB hsB using hsB
  let new : Bool × Bool × Bool → H'.Dart := fun p =>
    (⟨P p.1, hP p.1⟩, quad true (sB p.1 == !p.2.2) (sA p.1 == p.2.1))
  have hnew : ∀ r f l, ∀ᶠ z in 𝓝 (P r), 0 < sgn f * (c.chart z 1 - 1) →
      0 < sgn (!l) * (c.chart z 1 - fingerProfile (c.chart z 0)) →
        z ∈ (dartChart G.isTransverse (new (r, f, l)).1).chart.source ∧
          (dartChart G.isTransverse (new (r, f, l)).1).chart z ∈
            openQuadrant (new (r, f, l)).2 := fun r f l => by
    filter_upwards [hsA r, hsB r,
      (dartChart G.isTransverse (⟨P r, hP r⟩ : H'.crossings)).chart.open_source.mem_nhds
        (dartChart G.isTransverse (⟨P r, hP r⟩ : H'.crossings)).mem_source] with z h1 h2 h3 hf' hl
    refine ⟨h3, mem_openQuadrant_quad ?_ ?_⟩
    · simpa [axisMap] using h2 _ hl
    · simpa [axisMap] using h1 _ hf'
  -- a dart at a new time from the signs on the two sides
  have hrep : ∀ {a : Bool} {l₀ : Fin m} {σ : Bool} {φ₀ ψ : ℝ → ℝ} {T : ℝ → ℝ}
      {r f l sd sw e₁ e₂ : Bool},
      G.GraphTime a l₀ c.chart φ₀ σ T → ContDiff ℝ ∞ φ₀ → Continuous ψ →
      (∀ z ∈ c.chart.source, z ∈ H'.circleUnion a ↔ c.chart z 1 = φ₀ (c.chart z 0)) →
      G.core a l₀ (T (sgn r)) = P r →
      (∀ z, 0 < sgn e₁ * (c.chart z 1 - φ₀ (c.chart z 0)) →
        0 < sgn e₂ * (c.chart z 1 - ψ (c.chart z 0)) →
        0 < sgn f * (c.chart z 1 - 1) ∧
          0 < sgn (!l) * (c.chart z 1 - fingerProfile (c.chart z 0))) →
      (∀ u w : ℝ, 0 < sgn sw * w → ∀ y : ℝ, 0 < sgn σ * w * y → 0 < sgn e₁ * y) →
      (∀ u x : ℝ, 0 < sgn sd * u → |x - sgn r| < 1 → 0 < sgn σ * u * (x - sgn r) →
        0 < sgn e₂ * (φ₀ x - ψ x)) →
      G.DartAt a l₀ (T (sgn r)) sd sw (new (r, f, l)) := by
    intro a l₀ σ φ₀ ψ T r f l sd sw e₁ e₂ hT hφ₀ hψ hline hTr hsigns hw₁ hu₂
    refine ⟨hTr.symm, ?_⟩
    have hband : G.band a l₀ (T (sgn r), 0) = P r := hTr
    have hloc : ∀ᶠ q in 𝓝 (T (sgn r), (0 : ℝ)),
        0 < sgn f * (c.chart (G.band a l₀ q) 1 - 1) →
        0 < sgn (!l) * (c.chart (G.band a l₀ q) 1 - fingerProfile (c.chart (G.band a l₀ q) 0)) →
        G.band a l₀ q ∈ (dartChart G.isTransverse (new (r, f, l)).1).chart.source ∧
          (dartChart G.isTransverse (new (r, f, l)).1).chart (G.band a l₀ q) ∈
            openQuadrant (new (r, f, l)).2 :=
      ((G.continuous_band a l₀).tendsto' _ _ hband).eventually (hnew r f l)
    have hx : ∀ᶠ x in 𝓝 (sgn r), |x - sgn r| < 1 := by
      filter_upwards [Metric.ball_mem_nhds (sgn r) one_pos] with x hx
      simpa [Real.dist_eq] using hx
    filter_upwards [hnest hloc,
      hnest (hT.eventually_side c.isPositive c.target_eq hφ₀ hline (sgn r)),
      hT.eventually_exists (x₀ := sgn r) hx] with u hu1 hu2 ⟨x, hx1, hxT, hxu⟩
    by_cases hpos : 0 < sgn sd * u
    swap
    · exact Eventually.of_forall fun w h => absurd h hpos
    have hval : 0 < sgn e₂ * (φ₀ x - ψ x) := hu₂ u x hpos hx1 hxu
    have hcont : ContinuousAt (fun w : ℝ => sgn e₂ * (c.chart (G.band a l₀ (T (sgn r) + u, w)) 1 -
        ψ (c.chart (G.band a l₀ (T (sgn r) + u, w)) 0))) 0 := by
      have hs : G.band a l₀ (T (sgn r) + u, 0) ∈ c.chart.source := by
        rw [← hxT, show G.band a l₀ (T x, 0) = c.chart.symm !₂[x, φ₀ x] from hT.core_eq x]
        exact c.symm_mem_source _
      have hc : ContinuousAt (fun w : ℝ => c.chart (G.band a l₀ (T (sgn r) + u, w))) 0 :=
        (c.chart.continuousAt hs).comp_of_eq
          ((G.continuous_band a l₀).comp (Continuous.prodMk_right (T (sgn r) + u))).continuousAt
          rfl
      exact continuousAt_const.mul (((PiLp.continuous_apply 2 _ 1).continuousAt.comp hc).sub
        (hψ.continuousAt.comp ((PiLp.continuous_apply 2 _ 0).continuousAt.comp hc)))
    have hzero : c.chart (G.band a l₀ (T (sgn r) + u, 0)) = !₂[x, φ₀ x] := by
      rw [← hxT, show G.band a l₀ (T x, 0) = c.chart.symm !₂[x, φ₀ x] from hT.core_eq x,
        c.apply_symm]
    filter_upwards [hu1, hu2,
      (hcont.eventually (lt_mem_nhds
        (show (0 : ℝ) < _ by simp only [hzero]; simpa using hval))).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw1 hw2 hw3 (hw0 : w ≠ 0) _ hwpos
    obtain ⟨h1, h2⟩ := hsigns _ (hw₁ u w hwpos _ (hw2.2 hw0)) hw3
    exact hw1 h1 h2
  have hAG : G.GraphTime true j c.chart (fun _ => 1) (!v') TA :=
    ⟨hA.continuous, hA.strictMono, hA.core_eq, hA.abs_sub_lt, hA.exists_eq⟩
  refine ⟨
    { frame := G
      old := old
      new := new
      timeA := fun r => TA (sgn r)
      timeB := fun r => TG (sgn r)
      coe_old := fun d => rfl
      old_flipDart := fun a d => ?_
      bijective := ?_
      frequently_region := fun d => ?_
      exists_mem_tip := fun r => ?_
      insertion_alpha := ⟨hold, fun l t => ?_, fun r x hx hxt => ?_, hA.abs_sub_lt _ _⟩
      insertion_beta := ⟨hold, fun l t => ?_, fun r x hx hxt => ?_, hG.abs_sub_lt _ _⟩
      ordered_alpha := ?_
      ordered_beta := ?_
      dartAt_alpha := fun r f l => ?_
      dartAt_beta := fun r f l => ?_ }⟩
  · obtain ⟨l, t, σ, w, hd⟩ := F.exists_dartAt a d
    exact (hold hd.flip_side).eq (hold hd).flip_side
  · refine ⟨?_, ?_⟩
    · refine Injective.sumElim holdinj (fun p p' h => ?_) fun d p h => ?_
      · obtain ⟨r, f, l⟩ := p
        obtain ⟨r', f', l'⟩ := p'
        have e := congrArg (fun z => c.chart ((z : H'.Dart).1 : S) 0) h
        simp [new, hPc] at e
        obtain rfl : r = r' := by cases r <;> cases r' <;> simp at e ⊢ <;> norm_num at e
        obtain ⟨e₁, e₂⟩ := quad_injective _ _ _ _ _ (congrArg Prod.snd h)
        have e₁' := CurveFrame.beq_cancel e₁
        obtain rfl := CurveFrame.beq_cancel e₂
        obtain rfl : l = l' := by simpa using e₁'
        rfl
      · refine hcross d.1.2 ?_
        rw [show (d.1 : S) = P p.1 from congrArg (fun z : H'.Dart => (z.1 : S)) h]
        exact hPs _
    · rintro ⟨⟨z, hz⟩, q⟩
      rcases (hcr z).1 hz with hz' | ⟨r, rfl⟩
      · have hinj : Injective fun q₀ => π (⟨z, hz'⟩, q₀) := fun q₁ q₂ h =>
          congrArg Prod.snd (holdinj (show old (⟨z, hz'⟩, q₁) = old (⟨z, hz'⟩, q₂) from
            Prod.ext rfl h))
        obtain ⟨q₀, hq⟩ := Finite.injective_iff_surjective.1 hinj q
        exact ⟨.inl (⟨z, hz'⟩, q₀), Prod.ext rfl hq⟩
      · obtain ⟨σ, w, hq⟩ := exists_quad_eq true q
        refine ⟨.inr (r, sA r == w, !(sB r == σ)), Prod.ext rfl ?_⟩
        show quad true _ _ = q
        rw [← hq]
        congr 1 <;> [cases sB r <;> cases σ <;> rfl; cases sA r <;> cases w <;> rfl]
  · set c₀ := dartChart F.isTransverse d.1
    set c₁ := dartChart G.isTransverse (⟨d.1, holdmem d.1.2⟩ : H'.crossings)
    have ht : Tendsto (fun w : ℝ => c₀.chart.symm (w • quadrant d.2)) (𝓝[>] 0) (𝓝 (d.1 : S)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((c₀.continuous_symm.comp
        (continuous_id.smul continuous_const)).tendsto' 0 _ (by simp [c₀.symm_zero]))
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin, ht.eventually (hπ d),
      ht.eventually (c₁.chart.open_source.mem_nhds c₁.mem_source)] with w (hw : 0 < w) h1 h2
    have hq : c₀.chart (c₀.chart.symm (w • quadrant d.2)) ∈ openQuadrant d.2 := by
      rw [c₀.chart.right_inv (c₀.mem_target _)]
      constructor <;> (generalize d.2 = q; fin_cases q <;> simp [quadrant, hw])
    exact ⟨mem_regionSet_dartRegion F.isTransverse d (c₀.symm_mem_source _) hq,
      mem_regionSet_dartRegion G.isTransverse (old d) h2 (h1 hq)⟩
  · have ht : Tendsto (fun e : ℝ => c.chart.symm !₂[sgn r * (1 - e), 1 + e]) (𝓝[>] 0) (𝓝 (P r)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((c.continuous_symm.comp (by fun_prop)).tendsto' 0 _ (by simp [P]))
    obtain ⟨e, he, he0, he1⟩ :=
      ((ht.eventually (hnew r true true)).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    have hp : fingerProfile (sgn r * (1 - e)) = 2 - (1 - e) ^ 2 := by
      rw [fingerProfile_eq (by cases r <;> simp <;> nlinarith)]
      cases r <;> simp only [sgn_true, sgn_false] <;> ring
    have hlt : 1 + e < fingerProfile (sgn r * (1 - e)) := by rw [hp]; nlinarith
    refine ⟨c.chart.symm !₂[sgn r * (1 - e), 1 + e],
      ⟨!₂[sgn r * (1 - e), 1 + e], ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · simpa using he0
    · simpa using hlt
    · obtain ⟨hs, hq⟩ := he (by rw [c.apply_symm]; simpa using he0)
        (by rw [c.apply_symm]; simpa using hlt)
      exact mem_regionSet_dartRegion G.isTransverse _ hs hq
  · show G.core true l t ∈ H'.crossings ↔ F.core true l t ∈ H.crossings ∨ _
    rw [hcr]
    refine or_congr Iff.rfl ⟨fun ⟨r, hr⟩ => ?_, ?_⟩
    · obtain ⟨e, n, hn⟩ := F.eq_of_core_eq ((hTA r).trans hr.symm)
      exact ⟨e.symm, r, n, hn⟩
    · rintro ⟨rfl, r, n, rfl⟩
      refine ⟨r, ?_⟩
      show F.band true _ (TA (sgn r) + n, 0) = _
      rw [F.band_add_int]
      exact hTA r
  · obtain ⟨y, -, rfl⟩ := intermediate_value_uIcc hA.continuous.continuousOn
      (show x ∈ uIcc (TA 0) (TA (sgn r)) by rwa [hA0])
    exact hcross hxt (hA.core_eq y ▸ c.symm_mem_source _)
  · show G.core false l t ∈ H'.crossings ↔ F.core false l t ∈ H.crossings ∨ _
    rw [hcr]
    refine or_congr ⟨fun h => ?_, fun h => (htimes false l t h).symm ▸ h⟩ ⟨fun ⟨r, hr⟩ => ?_, ?_⟩
    · have hs : F.core false l t ∉ c.chart.source := fun hs =>
        hcross h ((hGmem false l t).2 hs)
      rwa [show G.core false l t = F.core false l t from hGeq false l _ hs] at h
    · obtain ⟨e, n, hn⟩ := G.eq_of_core_eq ((hTG r).trans hr.symm)
      exact ⟨e.symm, r, n, hn⟩
    · rintro ⟨rfl, r, n, rfl⟩
      refine ⟨r, ?_⟩
      show G.band false _ (TG (sgn r) + n, 0) = _
      rw [G.band_add_int]
      exact hTG r
  · obtain ⟨y, -, rfl⟩ := intermediate_value_uIcc hG.continuous.continuousOn
      (show x ∈ uIcc (TG (c.chart (G.core false i u₁) 0)) (TG (sgn r)) by rwa [hG0])
    exact hcross hxt (hGW y)
  · have := hA.sgn_mul_sub_pos (show (-1 : ℝ) < 1 by norm_num)
    cases v' <;> simp at this ⊢ <;> linarith
  · simpa using hG.sgn_mul_sub_pos (show (-1 : ℝ) < 1 by norm_num)
  · refine hrep (e₁ := f) (e₂ := !l) hAG contDiff_const contDiff_fingerProfile.continuous
      (fun z hz => by rw [show H'.circleUnion true = H.circleUnion true by
        simp [circleUnion, circle, hf.alpha_eq]]; exact hlineA z hz)
      (hTA r) (fun z h1 h2 => ⟨h1, h2⟩) (fun u w hw y hy => ?_) fun u x hu hx hxu => ?_
    · cases f <;> cases v' <;> simp at hw hy ⊢ <;> nlinarith
    · have := sgn_mul_fingerProfile_sub_one (b := l) hx (by
        cases r <;> cases l <;> cases v' <;> simp at hu hxu ⊢ <;> nlinarith)
      cases l <;> simp at this ⊢ <;> linarith
  · refine hrep (e₁ := !l) (e₂ := f) hG contDiff_fingerProfile continuous_const hlineG (hTG r)
      (fun z h1 h2 => ⟨h2, h1⟩) (fun u w hw y hy => ?_) fun u x hu hx hxu => ?_
    · cases l <;> cases v <;> simp at hw hy ⊢ <;> nlinarith
    · exact sgn_mul_fingerProfile_sub_one hx (by
        cases r <;> cases f <;> cases v <;> simp at hu hxu ⊢ <;> nlinarith)

end Canon.Floer.Heegaard.CurveSystem.FingerChart

end
