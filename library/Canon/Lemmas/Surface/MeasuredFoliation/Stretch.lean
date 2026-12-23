/-
Homeomorphisms that carry a measured foliation to another.
-/
import Canon.Lemmas.Surface.LocallyAffine
import Canon.Lemmas.Surface.MeasuredFoliation.NaturalCharts
import Canon.Lemmas.Surface.MeasuredFoliation.ProngNumber

/-!
# Homeomorphisms in terms of heights

A homeomorphism that carries a measured foliation to another, with its measure multiplied by a
number, divides the heights by this number. Conversely it is enough that a homeomorphism does so
outside a finite set.

## Main results

* `Surface.MeasuredFoliation.IsCarriedTo.isHeight`: the heights of the image.
* `Surface.MeasuredFoliation.isCarriedTo_of_isHeight`: the converse.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval

noncomputable section

namespace unitInterval

/-- A part of the unit interval is the image of an injective path. -/
theorem exists_range_eq_Icc {a b : I} (h : a < b) :
    ∃ τ : C(I, I), Function.Injective τ ∧ range τ = Icc a b := by
  let e := iccHomeoI (a : ℝ) b h
  have he : ∀ s, ((e.symm s : Icc (a : ℝ) b) : ℝ) ∈ I := fun s =>
    ⟨a.2.1.trans (e.symm s).2.1, (e.symm s).2.2.trans b.2.2⟩
  refine ⟨⟨fun s => ⟨e.symm s, he s⟩, by fun_prop⟩, fun s t hst => e.symm.injective
    (Subtype.ext (congrArg (fun x : I => (x : ℝ)) hst)), Set.ext fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨s, rfl⟩
    exact (e.symm s).2
  · exact ⟨e ⟨t, ht⟩, Subtype.ext
      (congrArg (fun x : Icc (a : ℝ) b => (x : ℝ)) (e.symm_apply_apply _))⟩

/-- Measures on the unit interval without atoms agree if they agree on the intervals near each inner
point. -/
theorem measure_ext {μ ν : Measure I} [IsFiniteMeasure μ] (hμ : ∀ t, μ {t} = 0)
    (hν : ∀ t, ν {t} = 0) (h : ∀ t ∈ Ioo (0 : I) 1, ∃ U ∈ 𝓝 t, ∀ a b, a < b → Icc a b ⊆ U →
      μ (Icc a b) = ν (Icc a b)) : μ = ν := by
  have key : ∀ t ∈ Ioo (0 : I) 1, ∃ V ∈ 𝓝 t, μ.restrict V = ν.restrict V := fun t ht => by
    obtain ⟨U, hU, h⟩ := h t ht
    obtain ⟨a, b, -, hV, hVU⟩ := exists_Icc_mem_subset_of_mem_nhds hU
    refine ⟨_, hV, Measure.ext_of_Iic _ _ fun c => ?_⟩
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      inter_comm, ← Ici_inter_Iic, inter_assoc, Iic_inter_Iic, Ici_inter_Iic]
    rcases lt_trichotomy a (b ⊓ c) with hc | hc | hc
    · exact h _ _ hc ((Icc_subset_Icc_right inf_le_left).trans hVU)
    · rw [← hc, Icc_self, hμ, hν]
    · rw [Icc_eq_empty hc.not_ge, measure_empty, measure_empty]
  choose! V hV hVe using key
  obtain ⟨s, hs, hsc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun t ht => mem_nhdsWithin_of_mem_nhds (hV t ht)
  have h1 := Measure.restrict_congr_mono hcov
    ((Measure.restrict_biUnion_congr hsc).2 fun t ht => hVe t (hs ht))
  have h2 : ∀ ν : Measure I, (∀ t, ν {t} = 0) → ν.restrict (Ioo 0 1) = ν := fun ν hν => by
    refine Measure.restrict_eq_self_of_ae_mem (measure_mono_null (fun t ht => ?_)
      (measure_union_null (hν 0) (hν 1)))
    by_contra h
    rw [mem_union, not_or] at h
    exact ht ⟨unitInterval.nonneg'.lt_of_ne' h.1, unitInterval.le_one'.lt_of_ne h.2⟩
  rw [← h2 μ hμ, h1, h2 ν hν]

end unitInterval

namespace Surface

variable {S : Type*} [TopologicalSpace S] {P : Set S}

/-- A continuous function that differs from the imaginary part of a chart by signs and constants
near all points around `q` does so near `q`. -/
theorem exists_eq_im_of_punctured {N : OpenPartialHomeomorph S ℂ} {q : S} (hq : q ∈ N.source)
    {Z : S → ℝ} (hZ : ContinuousAt Z q) (h : ∀ᶠ w in 𝓝[≠] q, ∃ (ε : ℤˣ) (d : ℝ),
      ∀ᶠ z in 𝓝 w, Z z = (ε : ℤ) * (N z).im + d) :
    ∃ (ε : ℤˣ) (d : ℝ), ∀ᶠ z in 𝓝 q, Z z = (ε : ℤ) * (N z).im + d := by
  obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_ball.mem_iff.1
    (inter_mem (N.open_target.mem_nhds (N.map_source hq))
      ((N.tendsto_symm hq).eventually (eventually_nhdsWithin_iff.1 h)))
  have hv : ∀ v ∈ Metric.ball (0 : ℂ) r, N q + v ∈ Metric.ball (N q) r := fun v hv => by
    simpa using hv
  have hc : Tendsto (fun v => N.symm (N q + v)) (𝓝 0) (𝓝 q) :=
    (N.tendsto_symm hq).comp ((continuous_const_add (N q)).tendsto' 0 _ (add_zero _))
  obtain ⟨L, ⟨ε, hε⟩, hL⟩ := exists_forall_eq_of_locally_affine hr
    (k := fun v => (Z (N.symm (N q + v)) : ℂ)) (by
      have h0 : N.symm (N q + 0) = q := by rw [add_zero, N.left_inv hq]
      refine Complex.continuous_ofReal.continuousAt.comp ?_
      rw [ContinuousAt, h0]
      exact hZ.tendsto.comp hc) {L | ∃ ε : ℤˣ, ∀ v, L v = (((ε : ℤ) * v.im : ℝ) : ℂ)}
    fun v hv' => by
      obtain ⟨ht, hw⟩ := hrb (hv v hv'.1)
      obtain ⟨ε, d, hd⟩ := hw fun e => hv'.2 (by simpa [N.right_inv ht] using congrArg N e)
      refine ⟨(Complex.ofRealCLM.comp (((ε : ℤ) : ℝ) • Complex.imCLM)), ⟨ε, fun v => by simp⟩,
        ((ε : ℤ) * (N q).im + d : ℝ), ?_⟩
      have hc' : ContinuousAt (fun v => N.symm (N q + v)) v :=
        ContinuousAt.comp (N.continuousAt_symm ht) (continuous_const_add (N q)).continuousAt
      filter_upwards [hc'.eventually hd, (continuous_const_add (N q)).continuousAt.preimage_mem_nhds
        (N.open_target.mem_nhds ht)] with u hu hut
      rw [hu, N.right_inv hut]
      push_cast
      simp
      ring
  refine ⟨ε, Z q - (ε : ℤ) * (N q).im, ?_⟩
  filter_upwards [N.open_source.mem_nhds hq,
    (N.continuousAt hq).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with z hz hzr
  have h1 := hL (N z - N q) (by simpa [dist_eq_norm] using hzr)
  rw [hε] at h1
  simp only [add_sub_cancel, add_zero, N.left_inv hz, N.left_inv hq] at h1
  have h2 : Z z = (ε : ℤ) * (N z - N q).im + Z q := by exact_mod_cast h1
  rw [h2, Complex.sub_im]
  ring

namespace SingularFoliation

variable {F F' : SingularFoliation S} {φ : S ≃ₜ S} {x q : S}

/-- A homeomorphism that preserves the level sets of one function with the leaves as level sets
preserves those of all. -/
theorem HasLevels.map {Y Z : S → ℝ} (hY : F.HasLevels Y x) (hZ : F.HasLevels (Z ∘ φ) x)
    (hZ' : F'.HasLevels Z (φ x)) : F'.HasLevels (Y ∘ φ.symm) (φ x) := by
  refine ⟨hZ'.1, fun e he hx => (hZ'.2 e he hx).trans ?_⟩
  have h := SameLevels.comp (f := φ.symm) (z := φ x)
    ((φ.symm_apply_apply x).symm ▸ hZ.sameLevels hY) φ.symm.continuous.continuousAt
  simpa [Function.comp_assoc] using h

/-- A regular point has two prongs. -/
theorem hasProngs_two (hq : q ∉ F.singular) : F.HasProngs q 2 := by
  obtain ⟨e, he, hqe⟩ := F.exists_chart q hq
  refine ⟨e.transHomeomorph (Homeomorph.addRight (-e q)), hqe, add_neg_cancel _, fun x hx _ =>
    ⟨fun w => e w + -e q, ?_, hasLevels_of_sameLevels he hx (.of_forall fun p => ?_)⟩⟩
  · filter_upwards [e.open_source.mem_nhds hx] with w hw
    exact ⟨(e.continuousAt hw).add continuousAt_const, rfl⟩
  · dsimp only
    rw [Complex.add_im, Complex.add_im, add_left_inj]

/-- A homeomorphism that maps leaves to leaves around a point preserves the number of prongs. -/
theorem HasProngs.map {k : ℕ} (h : F.HasProngs q k) (hφ : ∀ᶠ x in 𝓝[≠] q, ∃ Z : S → ℝ,
    F.HasLevels (Z ∘ φ) x ∧ F'.HasLevels Z (φ x)) : F'.HasProngs (φ q) k := by
  obtain ⟨h, hq, h0, hh⟩ := h
  obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hφ)
  refine ⟨φ.symm.transOpenPartialHomeomorph (h.restrOpen W hWo), ?_, ?_, fun x hx hxq => ?_⟩
  · show φ.symm (φ q) ∈ h.source ∩ W
    rw [φ.symm_apply_apply]
    exact ⟨hq, hqW⟩
  · show h (φ.symm (φ q)) = 0
    rw [φ.symm_apply_apply, h0]
  · obtain ⟨x, rfl⟩ := φ.surjective x
    have hx' : x ∈ h.source ∩ W := φ.symm_apply_apply x ▸ hx
    have hne : x ≠ q := fun e => hxq (e ▸ rfl)
    obtain ⟨s, hs, hl⟩ := hh x hx'.1 hne
    obtain ⟨Z, hZ, hZ'⟩ := hW x hx'.2 hne
    refine ⟨s ∘ φ.symm, ?_, hl.map hZ hZ'⟩
    have hx'' : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) :=
      φ.symm.continuous.tendsto' _ _ (φ.symm_apply_apply x)
    filter_upwards [hx''.eventually hs] with w hw
    exact ⟨hw.1.comp φ.symm.continuous.continuousAt, hw.2⟩

end SingularFoliation

namespace MeasuredFoliation

variable {F F' : MeasuredFoliation P} {φ : S ≃ₜ S} {c : ℝ}

/-- A height after a homeomorphism that multiplies the measure by `c`, multiplied by `c`, is a
height. -/
theorem IsCarriedTo.isHeight (h : F.IsCarriedTo F' φ c) (hc : 0 < c) {Y : S → ℝ} {x : S}
    (hY : F'.IsHeight Y (φ x)) : F.IsHeight (fun w => c * Y (φ w)) x := by
  have hx : x ∉ F.singular := fun hx => hY.hasLevels.1 (h.image_singular ▸ mem_image_of_mem φ hx)
  obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
  obtain ⟨e', he', hxe'⟩ := F'.exists_chart _ hY.hasLevels.1
  refine ⟨SingularFoliation.hasLevels_of_sameLevels he hxe ?_, ?_, ?_⟩
  · refine (h.sameLevels e he e' he' x hxe hxe').trans
      (((hY.hasLevels.2 e' he' hxe').comp φ.continuous.continuousAt).mono fun p hp => hp.trans ?_)
    exact (mul_right_inj' hc.ne').symm
  · filter_upwards [φ.continuous.continuousAt.eventually hY.continuousAt] with w hw
    exact continuousAt_const.mul (hw.comp φ.continuous.continuousAt)
  · obtain ⟨U, hU, hm⟩ := hY.measure_eq
    refine ⟨φ ⁻¹' U, φ.continuous.continuousAt.preimage_mem_nhds hU, fun γ hγ hγU => ?_⟩
    rw [h.measure_eq γ hγ, Measure.smul_apply, hm _ (hγ.map h.image_singular h.sameLevels)
      (range_subset_iff.2 fun t => hγU (mem_range_self t)), smul_eq_mul, ← ENNReal.ofReal_mul hc.le,
      ← mul_sub, abs_mul, abs_of_pos hc]
    rfl

/-- A homeomorphism that divides heights by a number outside a finite set maps regular points to
regular points. -/
theorem notMem_singular_of_isHeight [T1Space S] (hc : 0 < c) {A : Set S} (hA : A.Finite)
    (h : ∀ x ∉ A, ∃ Y, F'.IsHeight Y (φ x) ∧ F.IsHeight (fun w => c * Y (φ w)) x) {q : S}
    (hq : q ∉ F.singular) : φ q ∉ F'.singular := by
  intro hs
  obtain ⟨k, hk, hk'⟩ := F'.prongs _ hs
  have h2 := (SingularFoliation.hasProngs_two hq).map (F' := F'.toSingularFoliation) (φ := φ) (by
    filter_upwards [nhdsNE_le_cofinite q hA.compl_mem_cofinite] with x hx
    obtain ⟨Y, hY, hY'⟩ := h x hx
    exact ⟨fun w => c * Y w, hY'.hasLevels, hY.hasLevels.1, fun e he hxe =>
      (hY.hasLevels.2 e he hxe).mono fun p hp => hp.trans (mul_right_inj' hc.ne').symm⟩)
  have := hk'.unique h2 (by omega) two_pos
  omega

/-- **Homeomorphisms in terms of heights.** A homeomorphism that divides the heights by `c` outside
a finite set carries the one measured foliation to the other, with its measure multiplied by
`c`. -/
theorem isCarriedTo_of_isHeight [T1Space S] (hc : 0 < c) {A : Set S} (hA : A.Finite)
    (h : ∀ x ∉ A, ∃ Y, F'.IsHeight Y (φ x) ∧ F.IsHeight (fun w => c * Y (φ w)) x) :
    F.IsCarriedTo F' φ c := by
  have hsing : ∀ q, φ q ∈ F'.singular ↔ q ∈ F.singular := fun q => by
    refine not_iff_not.1 ⟨fun hq => ?_, notMem_singular_of_isHeight hc hA h⟩
    rw [← φ.symm_apply_apply q]
    refine notMem_singular_of_isHeight (inv_pos.2 hc) (hA.image φ) (fun x hx => ?_) hq
    obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨Y, hY, hY'⟩ := h x fun hx' => hx (mem_image_of_mem φ hx')
    exact ⟨fun w => c * Y (φ w), by rwa [φ.symm_apply_apply], by simpa [hc.ne'] using hY⟩
  -- the heights at all regular points
  have key : ∀ q ∉ F.singular, ∃ Y, F'.IsHeight Y (φ q) ∧ F.IsHeight (fun w => c * Y (φ w)) q :=
    fun q hq => by
      obtain ⟨e, he, hqe⟩ := F.exists_chart q hq
      obtain ⟨a, ha⟩ := F.exists_isHeight hqe (SingularFoliation.hasLevels_im he hqe)
      obtain ⟨e', he', hqe'⟩ := F'.exists_chart (φ q) fun hs => hq ((hsing q).1 hs)
      obtain ⟨a', ha'⟩ := F'.exists_isHeight hqe' (SingularFoliation.hasLevels_im he' hqe')
      let N := e.transHomeomorph (Complex.equivRealProdCLM.toHomeomorph.trans
        (((Homeomorph.refl ℝ).prodCongr a.toHomeomorph).trans
          Complex.equivRealProdCLM.symm.toHomeomorph))
      have hN : ∀ w, (N w).im = a (e w).im := fun w => rfl
      obtain ⟨ε, d, hd⟩ := exists_eq_im_of_punctured (N := N) hqe
        (Z := fun w => c * a' (e' (φ w)).im)
        (continuousAt_const.mul (ha'.continuousAt.self_of_nhds.comp φ.continuous.continuousAt)) (by
          filter_upwards [nhdsNE_le_cofinite q hA.compl_mem_cofinite,
            ha.eventually.filter_mono nhdsWithin_le_nhds,
            (φ.continuous.continuousAt.eventually ha'.eventually).filter_mono nhdsWithin_le_nhds]
            with w hw h1 h2
          obtain ⟨Y, hY, hY'⟩ := h w hw
          obtain ⟨δ, d', hd'⟩ := hY.exists_eq h2
          refine h1.exists_eq (hY'.congr (ε := δ) (d := c * d') ?_)
          filter_upwards [φ.continuous.continuousAt.eventually hd'] with z hz
          rw [hz]
          ring)
      exact ⟨_, ha', ha.congr hd⟩
  have himage : φ '' F.singular = F'.singular := Set.ext fun y => by
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [φ.injective.mem_set_image, hsing]
  have hlevels : ∀ e ∈ F.charts, ∀ e' ∈ F'.charts, ∀ x ∈ e.source, φ x ∈ e'.source →
      SameLevels (fun w => (e w).im) (fun w => (e' (φ w)).im) x := fun e he e' he' x hx hx' => by
    obtain ⟨Y, hY, hY'⟩ := key x fun hs => disjoint_left.1 (F.disjoint_singular e he) hx hs
    exact (hY'.hasLevels.2 e he hx).trans (((hY.hasLevels.2 e' he' hx').symm.comp
      φ.continuous.continuousAt).mono fun p hp => (mul_right_inj' hc.ne').trans hp)
  refine ⟨himage, hlevels, fun γ hγ => ?_⟩
  have hγ' := hγ.map himage hlevels
  have : IsFiniteMeasure (F.measure γ) := ⟨F.measure_lt_top γ hγ⟩
  refine unitInterval.measure_ext (F.measure_singleton γ hγ) (fun t => ?_) fun t ht => ?_
  · rw [Measure.smul_apply, F'.measure_singleton _ hγ', smul_zero]
  obtain ⟨Y, hY, hY'⟩ := key (γ t) fun hs => (hγ.2 t).elim (fun h => h.2.elim ht.1.ne' ht.2.ne)
    fun ⟨e, he, hte, _⟩ => disjoint_left.1 (F.disjoint_singular e he) hte hs
  obtain ⟨U, hU, hm⟩ := hY'.measure_eq
  obtain ⟨U', hU', hm'⟩ := hY.measure_eq
  refine ⟨γ ⁻¹' (U ∩ φ ⁻¹' U'), γ.continuous.continuousAt.preimage_mem_nhds
    (inter_mem hU (φ.continuous.continuousAt.preimage_mem_nhds hU')), fun a b hab habU => ?_⟩
  obtain ⟨τ, hτ, hr⟩ := unitInterval.exists_range_eq_Icc hab
  have hτU : ∀ s, γ (τ s) ∈ U ∩ φ ⁻¹' U' := fun s => habU (hr ▸ mem_range_self s)
  have h1 := F.measure_comp γ hγ τ hτ univ .univ
  have h2 := F'.measure_comp _ hγ' τ hτ univ .univ
  rw [image_univ, hr] at h1 h2
  rw [Measure.smul_apply, ← h1, ← h2, hm _ (hγ.comp hτ) (range_subset_iff.2 fun s => (hτU s).1),
    hm' _ (hγ'.comp hτ) (range_subset_iff.2 fun s => (hτU s).2), smul_eq_mul,
    ← ENNReal.ofReal_mul hc.le, ← mul_sub, abs_mul, abs_of_pos hc]
  rfl

end MeasuredFoliation

end Surface
