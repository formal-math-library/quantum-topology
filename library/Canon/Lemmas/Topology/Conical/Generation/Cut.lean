/-
Cutting open sets of a singular manifold along product collars.
-/
import Canon.Lemmas.Topology.Conical.Generation.Tubes
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Cutting along collars

Let a function have a product collar over `(-1, 1)`. An open set is an increasing union of open
sets which are products over a small band about the zero level, and those are gluings of their
parts on the two sides.  So if all open parts of the two sides are glued from basics, then so is
every open set.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.IsGluedFromBasics.of_collar`: the gluing.
* `Topology.ConicallySmoothStratifiedSpace.IsGluedFromBasics.of_cut`.
-/

open Set Filter OpenPartialHomeomorph

noncomputable section

namespace Topology.ConicallySmoothStratifiedSpace

open Conical

variable {X : ConicallySmoothStratifiedSpace} [SecondCountableTopology X.carrier]

/-- A space embedded in a second countable singular manifold is paracompact. -/
theorem paracompactSpace_of_isEmbedding {H : Type} [TopologicalSpace H] {f : H → X.carrier}
    (hf : IsEmbedding f) : ParacompactSpace H := by
  have : TopologicalSpace.MetrizableSpace X.carrier :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X.carrier
  have : TopologicalSpace.MetrizableSpace H := hf.metrizableSpace
  let := TopologicalSpace.metrizableSpaceMetric H
  infer_instance

/-- An open set is glued from basics if, for a function with values in `[-1, 1]`, its part over
`(-1, 1)` is a cylinder with slice charts and the three pieces are glued from basics. -/
theorem IsGluedFromBasics.of_collar {U : Set X.carrier} (hU : IsOpen U) {f : X.carrier → ℝ}
    (hf : ContinuousOn f U) (hf' : MapsTo f U (Icc (-1) 1)) {H : Type} [TopologicalSpace H]
    {κ : ℝ × H → X.carrier} (hκ : IsOpenEmbedding κ) (hrange : range κ = U ∩ f ⁻¹' Ioo (-1) 1)
    (hval : ∀ t h, f (κ (t, h)) = univUnitBall t)
    (hcov : ∀ h : H, ∃ (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
      (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → H),
      X.IsSliceChart κ n L a σ ∧ h ∈ range σ)
    (h₁ : X.IsGluedFromBasics (U ∩ f ⁻¹' Ico (-1) 1))
    (h₂ : X.IsGluedFromBasics (U ∩ f ⁻¹' Ioc (-1) 1))
    (h₃ : X.IsGluedFromBasics (U ∩ f ⁻¹' Ioo (-1) 1)) : X.IsGluedFromBasics U := by
  have hs : IsEmbedding fun h : H => κ (0, h) :=
    hκ.isEmbedding.comp (isEmbedding_prodMkRight 0)
  have := hs.t2Space
  have := paracompactSpace_of_isEmbedding hs
  exact .glue hU f hf hf' (slice hcov hκ) κ (isOpenCylinderEmbedding_slice hcov hκ) hrange hval
    h₁ h₂ h₃

/-- The line as the part of it which `univUnitBall` takes into the interval of radius `c`. -/
def lineBand {c : ℝ} (hc : 0 < c) : OpenPartialHomeomorph ℝ ℝ :=
  ((univUnitBall (E := ℝ)).trans
    (Homeomorph.mulLeft₀ c hc.ne').toOpenPartialHomeomorph).trans (univUnitBall (E := ℝ)).symm

theorem lineBand_apply {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (t : ℝ) :
    t ∈ (lineBand hc).source ∧ univUnitBall (lineBand hc t) = c * univUnitBall t := by
  have h := univUnitBall_mem_Ioo t
  have hmem : c * univUnitBall t ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩
  have hball : c * univUnitBall t ∈ (univUnitBall (E := ℝ)).target := by
    rwa [show (univUnitBall (E := ℝ)).target = Metric.ball 0 1 from rfl, Real.ball_zero_eq_Ioo]
  exact ⟨⟨⟨mem_univ t, trivial⟩, hball⟩, univUnitBall_symm_apply_of_mem hmem⟩

theorem isSmoothPartialDiffeo_lineBand {c : ℝ} (hc : 0 < c) :
    IsSmoothPartialDiffeo (lineBand hc) := by
  have h : IsSmoothPartialDiffeo (univUnitBall (E := ℝ)) :=
    ⟨contDiff_univUnitBall.contDiffOn, contDiffOn_univUnitBall_symm⟩
  refine (h.trans ⟨?_, ?_⟩).trans h.symm
  · exact (contDiff_const.mul contDiff_id).contDiffOn
  · exact (contDiff_const.mul contDiff_id).contDiffOn

omit [SecondCountableTopology X.carrier] in
/-- A slice chart of a collar gives slice charts of a reparametrisation of the collar over an open
part of the slice that contains its image. -/
theorem IsSliceChart.reparam {H : Type} [TopologicalSpace H] {κ : ℝ × H → X.carrier} {n : ℕ}
    {L : StratifiedSpace.{0}} {a : ConicallySmoothStructure L}
    {σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → H} (h : X.IsSliceChart κ n L a σ)
    {s : Set H} (hs : IsOpen s) (hσ : range σ ⊆ s) (θ : OpenPartialHomeomorph ℝ ℝ)
    (hθ : θ.source = univ) (hθs : IsSmoothPartialDiffeo θ)
    (w : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier) :
    ∃ σ' : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → s,
      X.IsSliceChart (fun x : ℝ × s => κ (θ x.1, x.2.1)) n L a σ' ∧
        ∃ w', (σ' w').1 = σ w := by
  have := h.compactSpace
  let ε : ℝ := (OpenCone.radius w.2 : ℝ) + 1
  have hε : 0 < ε := by positivity
  let σ' : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → s :=
    fun z => ⟨σ (z.1, shrink ε z.2), hσ (mem_range_self _)⟩
  have hσ' : IsOpenEmbedding σ' :=
    IsOpenEmbedding.of_comp σ' hs.isOpenEmbedding_subtypeVal
      (h.1.comp (IsOpenEmbedding.id.prodMap (isOpenEmbedding_shrink hε)))
  refine ⟨σ', ⟨hσ', ?_⟩, (w.1, expand ε w.2), congrArg σ (Prod.ext rfl
    (shrink_expand (lt_add_one _)))⟩
  let ρ := ((headTail n).toHomeomorph.toOpenPartialHomeomorph.trans
    (θ.prod (OpenPartialHomeomorph.refl _))).trans
      (headTail n).symm.toHomeomorph.toOpenPartialHomeomorph
  have hρ : ρ.source = univ :=
    eq_univ_of_forall fun z => ⟨⟨trivial, hθ ▸ mem_univ _, trivial⟩, trivial⟩
  have key := base_shrink_mem_charts h.2 ρ hρ (((IsSmoothPartialDiffeo.ofEquiv _).trans
    (hθs.prod .refl)).trans (IsSmoothPartialDiffeo.ofEquiv _)) hε
  convert key using 1
  refine congrArg (fun m => (⟨n + 1, L, a, m⟩ : BasicChart ConicallySmoothStructure _))
    (funext fun z => ?_)
  simp only [σ', ρ, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply,
    Homeomorph.toOpenPartialHomeomorph_apply]
  exact (congrArg (fun q => κ (q.1, σ (q.2, shrink ε z.2)))
    ((headTail n).apply_symm_apply (θ ((headTail n) z.1).1, ((headTail n) z.1).2))).symm

/-- Every open part of a set is glued from basics, if the open parts of its two sides of a level
with a product collar are. -/
theorem IsGluedFromBasics.of_cut {H : Type} [TopologicalSpace H] {g : X.carrier → ℝ}
    (hg : Continuous g) {κ : ℝ × H → X.carrier} (hκ : IsOpenEmbedding κ)
    (hrange : range κ = g ⁻¹' Ioo (-1) 1) (hval : ∀ t h, g (κ (t, h)) = univUnitBall t)
    (hcov : ∀ h : H, ∃ (n : ℕ) (L : StratifiedSpace.{0}) (a : ConicallySmoothStructure L)
      (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → H),
      X.IsSliceChart κ n L a σ ∧ h ∈ range σ)
    {O : Set X.carrier}
    (hl : ∀ V, IsOpen V → V ⊆ O ∩ {x | g x < 1} → X.IsGluedFromBasics V)
    (hr : ∀ V, IsOpen V → V ⊆ O ∩ {x | -1 < g x} → X.IsGluedFromBasics V)
    {U : Set X.carrier} (hU : IsOpen U) (hUO : U ⊆ O) : X.IsGluedFromBasics U := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hδ : ∀ k, 0 < δ k := fun k => by positivity
  have hδ1 : ∀ k, δ k < 1 := fun k => by
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hδm : Antitone δ := fun i j hij => by
    have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  let T : ℕ → Set ℝ := fun k => {t | |(univUnitBall t : ℝ)| < δ k}
  let K : ℕ → Set ℝ := fun k => (univUnitBall (E := ℝ)).symm '' Icc (-δ k) (δ k)
  have hK : ∀ k, IsCompact (K k) := fun k =>
    isCompact_Icc.image_of_continuousOn ((univUnitBall (E := ℝ)).continuousOn_symm.mono
      fun u hu => by
        rw [show (univUnitBall (E := ℝ)).target = Metric.ball 0 1 from rfl, Real.ball_zero_eq_Ioo]
        exact ⟨by linarith [hu.1, hδ1 k], by linarith [hu.2, hδ1 k]⟩)
  have hTK : ∀ k, T k ⊆ K k := fun k t ht =>
    ⟨univUnitBall t, ⟨(abs_lt.1 ht).1.le, (abs_lt.1 ht).2.le⟩,
      (univUnitBall (E := ℝ)).left_inv (mem_univ t)⟩
  have hKm : ∀ {i j}, i ≤ j → K j ⊆ K i := fun hij =>
    image_mono (Icc_subset_Icc (neg_le_neg (hδm hij)) (hδm hij))
  let Hk : ℕ → Set H := fun k => {h | ∀ t ∈ K k, κ (t, h) ∈ U}
  have hHo : ∀ k, IsOpen (Hk k) := fun k => isOpen_iff_mem_nhds.2 fun h hh =>
    (hK k).eventually_forall_of_forall_eventually
      (P := fun h t => κ (t, h) ∈ U) fun t ht => by
        have hc : Continuous fun z : H × ℝ => κ (z.2, z.1) :=
          hκ.continuous.comp (continuous_snd.prodMk continuous_fst)
        exact (hU.preimage hc).mem_nhds (x := (h, t)) (hh t ht)
  have hTo : ∀ k, IsOpen (T k) := fun k => isOpen_lt
    ((contDiff_univUnitBall (E := ℝ) (n := 0)).continuous.abs) continuous_const
  let W : ℕ → Set X.carrier := fun k => (U ∩ {x | δ k / 2 < |g x|}) ∪ κ '' (T k ×ˢ Hk k)
  have hWo : ∀ k, IsOpen (W k) := fun k => (hU.inter (isOpen_lt continuous_const hg.abs)).union
    (hκ.isOpenMap _ ((hTo k).prod (hHo k)))
  have hWU : ∀ k, W k ⊆ U := fun k => union_subset inter_subset_left (by
    rintro _ ⟨⟨t, h⟩, ⟨ht, hh⟩, rfl⟩
    exact hh t (hTK k ht))
  have hpt : ∀ x, |g x| < 1 → ∃ t h, κ (t, h) = x := fun x hx => by
    have hx' : x ∈ range κ := by
      rw [hrange]
      exact abs_lt.1 hx
    obtain ⟨⟨t, h⟩, hz⟩ := hx'
    exact ⟨t, h, hz⟩
  -- near the level the sets are products
  have hprod : ∀ k t h, |(univUnitBall t : ℝ)| < δ k / 2 → (κ (t, h) ∈ W k ↔ h ∈ Hk k) := by
    intro k t h ht
    refine ⟨?_, fun hh => .inr ⟨(t, h), ⟨lt_trans ht (half_lt_self (hδ k)), hh⟩, rfl⟩⟩
    rintro (⟨-, hx⟩ | ⟨⟨t', h'⟩, ⟨-, hh⟩, he⟩)
    · rw [mem_ofPred_eq, hval] at hx
      linarith
    · obtain rfl : h' = h := (Prod.ext_iff.1 (hκ.injective he)).2
      exact hh
  have hmono : Monotone W := by
    intro i j hij x hx
    rcases hx with ⟨hxU, hx⟩ | ⟨⟨t, h⟩, ⟨ht, hh⟩, rfl⟩
    · exact .inl ⟨hxU, lt_of_le_of_lt (show δ j / 2 ≤ δ i / 2 by linarith [hδm hij]) hx⟩
    · by_cases hj : δ j / 2 < |(univUnitBall t : ℝ)|
      · exact .inl ⟨hh t (hTK i ht), by simpa [hval] using hj⟩
      · exact .inr ⟨(t, h), ⟨lt_of_le_of_lt (not_lt.1 hj) (half_lt_self (hδ j)),
          fun t' ht' => hh t' (hKm hij ht')⟩, rfl⟩
  have htend : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, δ]
    push_cast
    ring
  have hunion : U = ⋃ k, W k := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset hWU)
    by_cases h0 : g x = 0
    · obtain ⟨t, h, rfl⟩ := hpt x (by simp [h0])
      rw [hval] at h0
      obtain ⟨V, hV, hVU⟩ : ∃ V ∈ 𝓝 t, ∀ t' ∈ V, κ (t', h) ∈ U :=
        ⟨_, (hU.preimage (hκ.continuous.comp (continuous_id.prodMk continuous_const))).mem_nhds
          (x := t) hx, fun t' ht' => ht'⟩
      have hcont : ContinuousAt (univUnitBall (E := ℝ)).symm (univUnitBall t) :=
        (univUnitBall (E := ℝ)).continuousAt_symm ((univUnitBall (E := ℝ)).map_source (mem_univ t))
      have hev : ∀ᶠ u in 𝓝 (0 : ℝ), (univUnitBall (E := ℝ)).symm u ∈ V := by
        have hleft := (univUnitBall (E := ℝ)).left_inv (mem_univ t)
        rw [h0] at hcont hleft
        exact hcont.eventually (hleft.symm ▸ hV)
      obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff.1 hev
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hr)).exists
      refine mem_iUnion.2 ⟨k, .inr ⟨(t, h), ⟨by simp [T, h0, hδ k], ?_⟩, rfl⟩⟩
      rintro _ ⟨u, hu, rfl⟩
      refine hVU _ (hrV ?_)
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.2 hu) hk
    · obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (abs_pos.2 h0))).exists
      exact mem_iUnion.2 ⟨k, .inl ⟨hx, lt_trans (half_lt_self (hδ k)) hk⟩⟩
  rw [hunion]
  refine .sequential W hmono fun k => ?_
  -- the gluing of one of the sets
  have hc0 : 0 < δ k / 2 := half_pos (hδ k)
  have hc1 : δ k / 2 ≤ 1 := by linarith [hδ1 k]
  let f : X.carrier → ℝ := fun x => max (-1) (min 1 (g x / (δ k / 2)))
  have hfIoo : ∀ x, f x ∈ Ioo (-1 : ℝ) 1 ↔ |g x| < δ k / 2 := fun x => by
    simp only [f, mem_Ioo, abs_lt, max_lt_iff, lt_max_iff, min_lt_iff, lt_min_iff,
      lt_self_iff_false, false_or, div_lt_iff₀ hc0, lt_div_iff₀ hc0, neg_one_mul, one_mul]
    constructor
    · rintro ⟨⟨-, h⟩, -, h'⟩
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨by norm_num, h⟩, by norm_num, h'⟩
  have hfc : Continuous f := continuous_const.max (continuous_const.min (hg.div_const _))
  let θ := lineBand hc0
  have hθu : ∀ t, univUnitBall (θ t) = δ k / 2 * univUnitBall t :=
    fun t => (lineBand_apply hc0 hc1 t).2
  have hθs : θ.source = univ := eq_univ_of_forall fun t => (lineBand_apply hc0 hc1 t).1
  have hθlt : ∀ t, |(univUnitBall (θ t) : ℝ)| < δ k / 2 := fun t => by
    have h := univUnitBall_mem_Ioo t
    rw [hθu, abs_mul, abs_of_pos hc0]
    exact mul_lt_of_lt_one_right hc0 (abs_lt.2 ⟨h.1, h.2⟩)
  let κ' : ℝ × Hk k → X.carrier := fun x => κ (θ x.1, x.2.1)
  have hκ' : IsOpenEmbedding κ' :=
    hκ.comp ((θ.isOpenEmbedding hθs).prodMap (hHo k).isOpenEmbedding_subtypeVal)
  have hsub : ∀ (s : Set ℝ), W k ∩ f ⁻¹' s ⊆ O := fun s x hx => hUO (hWU k hx.1)
  have hside : ∀ {s : Set ℝ}, IsOpen s → IsOpen (W k ∩ f ⁻¹' s) :=
    fun hs => (hWo k).inter (hs.preimage hfc)
  refine .of_collar (hWo k) hfc.continuousOn
    (fun x _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩) hκ' ?_ ?_ ?_ ?_ ?_ ?_
  · ext x
    constructor
    · rintro ⟨⟨t, h⟩, rfl⟩
      refine ⟨(hprod k _ _ (hθlt t)).2 h.2, (hfIoo _).2 ?_⟩
      rw [hval]
      exact hθlt t
    · rintro ⟨hx, hfx⟩
      have hlt := (hfIoo x).1 hfx
      obtain ⟨t, h, rfl⟩ := hpt x (lt_of_lt_of_le hlt hc1)
      rw [hval] at hlt
      refine ⟨((univUnitBall (E := ℝ)).symm (univUnitBall t / (δ k / 2)),
        ⟨h, (hprod k t h hlt).1 hx⟩), congrArg κ (Prod.ext ?_ rfl)⟩
      refine (univUnitBall (E := ℝ)).injOn (mem_univ _) (mem_univ _) ?_
      rw [hθu, univUnitBall_symm_apply_of_mem, mul_div_cancel₀ _ hc0.ne']
      exact ⟨by rw [lt_div_iff₀ hc0]; linarith [(abs_lt.1 hlt).1],
        by rw [div_lt_iff₀ hc0]; linarith [(abs_lt.1 hlt).2]⟩
  · intro t h
    have hb := univUnitBall_mem_Ioo t
    show max _ (min _ (g (κ _) / _)) = _
    rw [hval, hθu, mul_div_cancel_left₀ _ hc0.ne', min_eq_right hb.2.le, max_eq_right hb.1.le]
  · rintro ⟨h, hh⟩
    obtain ⟨n, L, a, σ, hσ, w, rfl⟩ := hcov h
    obtain ⟨m, L', b, τ, hτ, ⟨w', hw'⟩, hsubτ⟩ := hσ.exists_subset w (hHo k) hh
    obtain ⟨τ', hτ', w'', hw''⟩ :=
      IsSliceChart.reparam hτ (hHo k) hsubτ θ hθs (isSmoothPartialDiffeo_lineBand hc0) w'
    exact ⟨m, L', b, τ', hτ', w'', Subtype.ext (hw''.trans hw')⟩
  all_goals have hI : ∀ x, g x < 1 ∨ 1 ≤ g x := fun x => lt_or_ge _ _
  · have h : W k ∩ f ⁻¹' Ico (-1) 1 = W k ∩ f ⁻¹' Iio 1 := by
      ext x
      simp [f]
    rw [h]
    refine hl _ (hside isOpen_Iio) fun x hx => ⟨hsub _ hx, ?_⟩
    by_contra hc
    simp only [mem_ofPred_eq, not_lt] at hc
    have hq : (1 : ℝ) ≤ g x / (δ k / 2) := by rw [le_div_iff₀ hc0]; linarith
    have := hx.2
    simp [f, min_eq_left hq] at this
  · have h : W k ∩ f ⁻¹' Ioc (-1) 1 = W k ∩ f ⁻¹' Ioi (-1) := by
      ext x
      simp [f]
    rw [h]
    refine hr _ (hside isOpen_Ioi) fun x hx => ⟨hsub _ hx, ?_⟩
    by_contra hc
    simp only [mem_ofPred_eq, not_lt] at hc
    have hq : g x / (δ k / 2) ≤ -1 := by rw [div_le_iff₀ hc0]; linarith
    have := hx.2
    simp [f, min_eq_right (hq.trans (by norm_num : (-1 : ℝ) ≤ 1)), max_eq_left hq] at this
  · refine hl _ (hside isOpen_Ioo) fun x hx => ⟨hsub _ hx, ?_⟩
    exact (abs_lt.1 (lt_of_lt_of_le ((hfIoo x).1 hx.2) hc1)).2

end Topology.ConicallySmoothStratifiedSpace
