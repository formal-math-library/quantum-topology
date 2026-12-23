/-
Torus ends with the same translations are matched by a homeomorphism of the space.
-/
import Canon.Bridge.Proofs.Hyperbolic.TorusEnd
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.Surface.TorusType
import Canon.ThreeDIndex.Invariance.Proofs.CoreUniqueness.ProductEnd

/-!
# Matching torus ends

Two torus ends of a space that lie at the same place, and whose coordinates on the torus are
homotopic, agree far out after a homeomorphism of the space.

Route: collars of the end of a torus times a line are straight; Baer's theorem for the torus.

## Main results

* `RefinedNotions.exists_homeomorph_comp_end`: moves along a torus end.
* `RefinedNotions.exists_homeomorph_of_ends`: the matching.
-/

noncomputable section

open Set Filter Function Topology Manifold3
open scoped unitInterval

namespace RefinedNotions

/-- A homeomorphism of the torus that is homotopic to the identity is isotopic to it. -/
theorem isotopicThrough_one_of_homotopic_torus (g : Circle × Circle ≃ₜ Circle × Circle)
    (hg : (g : C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _)) :
    Homeomorph.IsotopicThrough ⊤ g 1 := by
  obtain ⟨p, hp⟩ := Canon.exists_mulEquiv_of_homotopic hg (x := (1, 1)) rfl rfl
  refine Surface.isOfType_torus.isotopicThrough_one_of_conj le_rfl g p 1 fun r => ?_
  have hm : ∀ k : C(Circle × Circle, Circle × Circle),
      FundamentalGroup.mapOfEq k (rfl : k (1, 1) = k (1, 1)) r =
        FundamentalGroup.map k (1, 1) r := fun k =>
    (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  have h' := hp r
  rw [hm, hm] at h'
  simp only [map_one, MulAut.one_apply]
  exact h'.trans (Canon.fundamentalGroup_map_id r)

/-- An increasing function near infinity is the part near infinity of a homeomorphism of the line
that is the identity up to a given point. -/
theorem exists_homeomorph_line {c a : ℝ} {f : ℝ → ℝ} (hf : StrictMonoOn f (Ici a))
    (hfc : ContinuousOn f (Ici a)) (hlim : Tendsto f atTop atTop) :
    ∃ (β : ℝ ≃ₜ ℝ) (t₀ : ℝ), (∀ t ≤ c, β t = t) ∧ ∀ t, t₀ ≤ t → β t = f t := by
  obtain ⟨t₀, ht₀, hc, ha⟩ :=
    ((hlim.eventually_gt_atTop c).and ((eventually_gt_atTop c).and (eventually_ge_atTop a))).exists
  set k : ℝ := (f t₀ - c) / (t₀ - c) with hk
  have hk0 : 0 < k := div_pos (sub_pos.2 ht₀) (sub_pos.2 hc)
  have hkt : c + k * (t₀ - c) = f t₀ := by
    rw [hk, div_mul_cancel₀ _ (sub_pos.2 hc).ne']
    ring
  let β : ℝ → ℝ := fun t => if t ≤ c then t else if t ≤ t₀ then c + k * (t - c) else f t
  have h1 : ∀ t ≤ c, β t = t := fun t ht => if_pos ht
  have h2 : ∀ t, c ≤ t → t ≤ t₀ → β t = c + k * (t - c) := fun t h h' => by
    rcases eq_or_lt_of_le h with rfl | h
    · rw [h1 _ le_rfl]
      ring
    · simp only [β, if_neg (not_le.2 h), if_pos h']
  have h3 : ∀ t, t₀ ≤ t → β t = f t := fun t h => by
    rcases eq_or_lt_of_le h with rfl | h
    · rw [h2 _ hc.le le_rfl, hkt]
    · simp only [β, if_neg (not_le.2 (hc.trans h)), if_neg (not_le.2 h)]
  have hsub : Ici t₀ ⊆ Ici a := Ici_subset_Ici.2 ha
  have hmono : StrictMono β := by
    refine StrictMonoOn.Iic_union_Ici (a := c) ?_ (fun s hs t ht hst => ?_)
    · exact fun s hs t ht hst => by rwa [h1 s hs, h1 t ht]
    · have hs' : c ≤ s := hs
      rcases le_or_gt t t₀ with htt | htt
      · rw [h2 s hs (hst.le.trans htt), h2 t ht htt]
        have := mul_lt_mul_of_pos_left (show s - c < t - c by linarith) hk0
        linarith
      · rw [h3 t htt.le]
        rcases le_or_gt s t₀ with hss | hss
        · rw [h2 s hs hss]
          have h4 := hf (hsub (self_mem_Ici (a := t₀))) (hsub (show t₀ ≤ t from htt.le)) htt
          have := mul_le_mul_of_nonneg_left (show s - c ≤ t₀ - c by linarith) hk0.le
          linarith
        · rw [h3 s hss.le]
          exact hf (hsub (show t₀ ≤ s from hss.le)) (hsub (show t₀ ≤ t from htt.le)) hst
  have hcont : Continuous β := by
    have e1 : ContinuousOn β (Iic c) := continuousOn_id.congr fun t ht => h1 t ht
    have e2 : ContinuousOn β (Icc c t₀) :=
      (show ContinuousOn (fun t => c + k * (t - c)) (Icc c t₀) by fun_prop).congr
        fun t ht => h2 t ht.1 ht.2
    have e3 : ContinuousOn β (Ici t₀) := (hfc.mono hsub).congr fun t ht => h3 t ht
    rw [← continuousOn_univ]
    refine ((e1.union_of_isClosed e2 isClosed_Iic isClosed_Icc).union_of_isClosed e3
      (isClosed_Iic.union isClosed_Icc) isClosed_Ici).mono fun t _ => ?_
    rcases le_total t c with h | h
    · exact .inl (.inl h)
    · rcases le_total t t₀ with h' | h'
      · exact .inl (.inr ⟨h, h'⟩)
      · exact .inr h'
  have hsurj : Surjective β := by
    refine hcont.surjective ?_ ?_
    · exact hlim.congr' ((eventually_ge_atTop t₀).mono fun t ht => (h3 t ht).symm)
    · exact tendsto_id.congr' ((eventually_le_atBot c).mono fun t ht => (h1 t ht).symm)
  exact ⟨(hmono.orderIsoOfSurjective β hsurj).toHomeomorph, t₀, h1, h3⟩

variable {X : Type*} [TopologicalSpace X] {e E : (Circle × Circle) × ℝ → X}

/-- A homeomorphism of the torus times the line that is fixed up to a level moves the points of a
space along a torus end. -/
theorem exists_homeomorph_comp_end (hE : IsTorusEnd E)
    (ψ : (Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ) {c : ℝ} (hψ : ∀ p, p.2 ≤ c → ψ p = p) :
    ∃ Φ : X ≃ₜ X, ∀ p, Φ (E p) = E (ψ p) := by
  classical
  let A := hE.isOpenEmbedding.isEmbedding.toHomeomorph
  let push : ((Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ) → X → X := fun ψ x =>
    if h : x ∈ range E then E (ψ (A.symm ⟨x, h⟩)) else x
  have hpush : ∀ ψ p, push ψ (E p) = E (ψ p) := fun ψ p => by
    have h : A.symm ⟨E p, mem_range_self p⟩ = p := A.symm_apply_apply p
    simp only [push, dif_pos (mem_range_self p), h]
  have hoff : ∀ ψ x, x ∉ range E → push ψ x = x := fun ψ x hx => dif_neg hx
  have hcont : ∀ ψ : (Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ,
      (∀ p, p.2 ≤ c → ψ p = p) → Continuous (push ψ) := fun ψ hψ => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range E
    · obtain ⟨p, rfl⟩ := hx
      rw [← hE.isOpenEmbedding.continuousAt_iff]
      exact (hE.isOpenEmbedding.continuous.comp ψ.continuous).continuousAt.congr
        (Eventually.of_forall fun q => (hpush ψ q).symm)
    · refine continuousAt_id.congr ?_
      filter_upwards [(hE.isClosed_image_Ici c).isOpen_compl.mem_nhds
        fun h => hx (image_subset_range _ _ h)] with y hy
      by_cases hy' : y ∈ range E
      · obtain ⟨p, rfl⟩ := hy'
        rw [hpush, hψ p (not_lt.1 fun h => hy ⟨p, h.le, rfl⟩)]
        rfl
      · exact (hoff ψ y hy').symm
  have hinv : ∀ ψ x, push ψ.symm (push ψ x) = x := fun ψ x => by
    by_cases hx : x ∈ range E
    · obtain ⟨p, rfl⟩ := hx
      rw [hpush, hpush, ψ.symm_apply_apply]
    · rw [hoff ψ x hx, hoff _ x hx]
  exact ⟨{
    toFun := push ψ
    invFun := push ψ.symm
    left_inv := hinv ψ
    right_inv := fun x => hinv ψ.symm x
    continuous_toFun := hcont ψ hψ
    continuous_invFun := hcont ψ.symm fun p hp => by rw [ψ.symm_apply_eq, hψ p hp] }, hpush ψ⟩

/-- A continuous bijection of the torus times the line that keeps the levels is a
homeomorphism. -/
theorem exists_homeomorph_of_levels {f : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ}
    (hf : Continuous f) (hb : Bijective f) (h2 : ∀ p, (f p).2 = p.2) :
    ∃ ψ : (Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ, ∀ p, ψ p = f p := by
  have hp : IsProperMap (Prod.snd ∘ f) := by
    rw [show Prod.snd ∘ f = Prod.snd from funext h2]
    exact isProperMap_snd_of_compactSpace
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf
    (isProperMap_of_comp_of_t2 hf continuous_snd hp).isClosedMap, fun _ => rfl⟩

/-- **Torus ends at the same place with homotopic coordinates are matched by a homeomorphism.** -/
theorem exists_homeomorph_of_ends (he : IsTorusEnd e) (hE : IsTorusEnd E)
    (heE : ∀ t, ∃ s, e '' {q | s < q.2} ⊆ E '' {q | t < q.2})
    (hEe : ∀ s, ∃ t, E '' {q | t < q.2} ⊆ e '' {q | s < q.2})
    (hhom : ∃ s₀, ∀ s, s₀ ≤ s → ∃ f : C(Circle × Circle, (Circle × Circle) × ℝ),
      (∀ z, E (f z) = e (z, s)) ∧
        ((⟨Prod.fst, continuous_fst⟩ : C((Circle × Circle) × ℝ, Circle × Circle)).comp
          f).Homotopic (ContinuousMap.id _)) :
    ∃ (Φ : X ≃ₜ X) (t₀ : ℝ), ∀ z t, t₀ ≤ t → Φ (E (z, t)) = e (z, t) := by
  obtain ⟨a, ha⟩ := heE 0
  -- the first end in the coordinates of the second
  let A := hE.isOpenEmbedding.isEmbedding.toHomeomorph
  let e' : (Circle × Circle) × ℝ → X := fun q => e (q.1, a + Real.exp q.2)
  have he' : IsTorusEnd e' := he.tail a
  have hmem : ∀ q, e' q ∈ range E := fun q => image_subset_range _ _
    (ha ⟨(q.1, a + Real.exp q.2), lt_add_of_pos_right a (Real.exp_pos _), rfl⟩)
  let c : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ := fun q => A.symm ⟨e' q, hmem q⟩
  have hc : ∀ q, E (c q) = e' q := fun q => congrArg Subtype.val (A.apply_symm_apply ⟨e' q, _⟩)
  have hcoll : SpineCalculus.IsEndCollar c := by
    refine ⟨hE.isOpenEmbedding.of_comp _ ?_, fun s => ?_, fun s => ?_, fun R => ?_⟩
    · rw [show E ∘ c = e' from funext hc]
      exact he'.isOpenEmbedding
    · have : c '' {q | s ≤ q.2} = E ⁻¹' (e' '' {q | s ≤ q.2}) := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q, hq, (hc q).symm⟩
        · rintro ⟨q, hq, hqp⟩
          exact ⟨q, hq, hE.isOpenEmbedding.injective ((hc q).trans hqp)⟩
      rw [this]
      exact (he'.isClosed_image_Ici s).preimage hE.isOpenEmbedding.continuous
    · obtain ⟨t, ht⟩ := hEe (a + Real.exp s)
      refine ⟨t + 1, fun p hp => ?_⟩
      obtain ⟨q, hq, hqp⟩ := ht ⟨p, show t < p.2 by linarith, rfl⟩
      have hq' : a + Real.exp s < q.2 := hq
      have hpos : 0 < q.2 - a := by linarith [Real.exp_pos s]
      refine ⟨(q.1, Real.log (q.2 - a)), ?_, hE.isOpenEmbedding.injective ?_⟩
      · exact (Real.le_log_iff_exp_le hpos).2 (by linarith)
      · rw [hc, ← hqp]
        show e (q.1, a + Real.exp (Real.log (q.2 - a))) = e q
        rw [Real.exp_log hpos, add_sub_cancel]
    · obtain ⟨s, hs⟩ := heE R
      refine ⟨Real.log (max 1 (s - a + 1)), fun q hq => ?_⟩
      have h1 : max 1 (s - a + 1) ≤ Real.exp q.2 :=
        (Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)).1 hq
      obtain ⟨p, hp, hpq⟩ := hs ⟨(q.1, a + Real.exp q.2),
        show s < a + Real.exp q.2 by linarith [le_max_right 1 (s - a + 1)], rfl⟩
      rw [← hE.isOpenEmbedding.injective (hpq.trans (hc q).symm)]
      exact (show R < p.2 from hp).le
  obtain ⟨Ψ, g, s₁, hΨ0, hΨ1⟩ := hcoll.exists_homeomorph
  -- the homeomorphism of the torus is homotopic to the identity
  let pr : C((Circle × Circle) × ℝ, Circle × Circle) := ⟨Prod.fst, continuous_fst⟩
  let lev : ℝ → C(Circle × Circle, Circle × Circle) := fun s =>
    ⟨fun z => (c (z, s)).1, by
      have := hcoll.isOpenEmbedding.continuous
      fun_prop⟩
  have hlev : ∀ s s', (lev s).Homotopic (lev s') := fun s s' => ⟨{
    toFun := fun x => (c (x.2, (1 - (x.1 : ℝ)) * s + x.1 * s')).1
    continuous_toFun := by
      have := hcoll.isOpenEmbedding.continuous
      fun_prop
    map_zero_left := fun z => by simp [lev]
    map_one_left := fun z => by simp [lev] }⟩
  have hlev1 : (lev s₁).Homotopic (ContinuousMap.id _) := by
    obtain ⟨s₀, hs₀⟩ := hhom
    obtain ⟨f, hf, hfh⟩ := hs₀ (max s₀ (a + 1)) (le_max_left _ _)
    have hpos : 0 < max s₀ (a + 1) - a := by linarith [le_max_right s₀ (a + 1)]
    refine (hlev s₁ (Real.log (max s₀ (a + 1) - a))).trans ?_
    convert hfh using 1
    ext1 z
    refine congrArg Prod.fst (hE.isOpenEmbedding.injective ((hc _).trans (Eq.trans ?_ (hf z).symm)))
    show e (z, a + Real.exp (Real.log _)) = _
    rw [Real.exp_log hpos, add_sub_cancel]
  have hg : (g : C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _) := by
    have h1 : (ContinuousMap.id (Circle × Circle)).Homotopic
        ((lev s₁).comp (g : C(Circle × Circle, Circle × Circle))) := ⟨{
      toFun := fun x => (Ψ (x.2, x.1)).1
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by
        show (Ψ (z, 0)).1 = z
        rw [hΨ0 _ le_rfl]
      map_one_left := fun z => by
        show (Ψ (z, 1)).1 = (c (g z, s₁)).1
        rw [hΨ1 _ _ le_rfl, sub_self, add_zero] }⟩
    exact (h1.trans (hlev1.comp (ContinuousMap.Homotopic.refl _))).symm
  obtain ⟨Θ, hΘ0, hΘ1, hΘ⟩ :=
    Homeomorph.isotopicThrough_iff.1 (isotopicThrough_one_of_homotopic_torus g hg)
  -- the isotopy, spread over the levels from one to two
  obtain ⟨T, hT⟩ : ∃ T : (Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ, ∀ p,
      T p = (g.symm (Θ (projIcc 0 1 zero_le_one (p.2 - 1), p.1)), p.2) := by
    refine exists_homeomorph_of_levels (by fun_prop) ⟨fun p q hpq => ?_, fun p => ?_⟩ fun p => rfl
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
      have h2' : p.2 = q.2 := h2
      obtain ⟨k, -, hk⟩ := hΘ (projIcc 0 1 zero_le_one (p.2 - 1))
      have h1' := g.symm.injective h1
      rw [← h2', ← hk, ← hk] at h1'
      exact Prod.ext (k.injective h1') h2'
    · obtain ⟨k, -, hk⟩ := hΘ (projIcc 0 1 zero_le_one (p.2 - 1))
      exact ⟨(k.symm (g p.1), p.2), Prod.ext (by simp [← hk]) rfl⟩
  have hT0 : ∀ p : (Circle × Circle) × ℝ, p.2 ≤ 0 → T p = p := fun p hp => by
    rw [hT, projIcc_of_le_left _ (by linarith), show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0
      from rfl, hΘ0, g.symm_apply_apply]
  have hT2 : ∀ p : (Circle × Circle) × ℝ, 2 ≤ p.2 → T p = (g.symm p.1, p.2) := fun p hp => by
    rw [hT, projIcc_of_right_le _ (by linarith), show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1
      from rfl, hΘ1]
    rfl
  -- the heights
  have hlim : Tendsto (fun t => 1 - s₁ + Real.log (t - a)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id))
  obtain ⟨β, t₀, hβ0, hβ1⟩ := exists_homeomorph_line (c := 0) (a := a + 1)
    (f := fun t => 1 - s₁ + Real.log (t - a)) (fun s hs t _ hst => by
      have := Real.log_lt_log (show 0 < s - a by linarith [show a + 1 ≤ s from hs])
        (show s - a < t - a by linarith)
      show 1 - s₁ + Real.log (s - a) < 1 - s₁ + Real.log (t - a)
      linarith) (continuousOn_const.add (ContinuousOn.log (by fun_prop) fun t ht => by
        have : a + 1 ≤ t := ht
        linarith)) hlim
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_comp_end hE
    (((Homeomorph.refl _).prodCongr β).trans (T.trans Ψ)) (c := 0) fun p hp => by
      have h1 : ((Homeomorph.refl (Circle × Circle)).prodCongr β) p = p :=
        Prod.ext rfl (hβ0 _ hp)
      simp only [Homeomorph.trans_apply, h1, hT0 p hp, hΨ0 p hp]
  obtain ⟨t₁, ht₁⟩ := (hlim.eventually_ge_atTop 2).exists_forall_of_atTop
  refine ⟨Φ, max t₀ (max t₁ (a + 1)), fun z t ht => ?_⟩
  obtain ⟨h0, h1, h2⟩ : t₀ ≤ t ∧ t₁ ≤ t ∧ a + 1 ≤ t := by simpa using ht
  have h3 : β t = 1 - s₁ + Real.log (t - a) := hβ1 t h0
  have h4 : 2 ≤ β t := h3 ▸ ht₁ t h1
  have h5 : ((Homeomorph.refl (Circle × Circle)).prodCongr β) (z, t) = (z, β t) := rfl
  rw [hΦ, Homeomorph.trans_apply, Homeomorph.trans_apply, h5, hT2 _ h4, hΨ1 _ _ (by linarith), hc,
    g.apply_symm_apply]
  show e (z, a + Real.exp (s₁ + (β t - 1))) = _
  rw [h3, show s₁ + (1 - s₁ + Real.log (t - a) - 1) = Real.log (t - a) by ring,
    Real.exp_log (by linarith), add_sub_cancel]

end RefinedNotions
