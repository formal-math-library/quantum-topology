import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.HalfPlanes
import Canon.Lemmas.DefectTQFT.FRS.Net.LineFaces
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Jordan.FixedLineGerm
import Canon.Lemmas.Surface.ArcPlane
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.Curve

/-!
# Exchanging curves that cross a cut surface once

Let a closed subset `G` of a surface leave planes. Two simple closed curves that cross `G` once, in
the same point, are exchanged by a homeomorphism that fixes every point of `G`: near the crossing
they are made equal, and then they are closed lines of one plane that agree far out. So are two
families of disjoint curves, one curve after the other.

## Main results

* `Surface.CrossOnce.exists_homeomorph_leaf`: one pair of curves.
* `Surface.exists_homeomorph_leaves`: two families of disjoint curves.
-/

open Set Filter Topology Metric

namespace Surface

/-- A closed line of the plane that is the real line far out is carried onto it by a homeomorphism
that moves no point far out. -/
theorem exists_homeomorph_line {L : ℝ → ℂ} (hL : IsClosedEmbedding L) {R : ℝ}
    (h : ∀ z : ℂ, R ≤ ‖z‖ → (z ∈ range L ↔ z.im = 0)) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (r : ℝ), (∀ z, r ≤ ‖z‖ → Φ z = z) ∧ ∀ z, Φ z ∈ range L ↔ z.im = 0 := by
  set r := max R 1
  have hr : 0 < r := lt_max_of_lt_right one_pos
  have hreal : ∀ x : ℝ, r ≤ |x| → ∃ t, L t = x := fun x hx =>
    (h x (by simpa using (le_max_left _ _).trans hx)).2 (by simp)
  have hfar : ∀ t, r ≤ ‖L t‖ → ∃ x : ℝ, r ≤ |x| ∧ L t = x := fun t ht => by
    have := (h (L t) ((le_max_left _ _).trans ht)).1 (mem_range_self t)
    have e : L t = ((L t).re : ℂ) := Complex.ext rfl (by simp [this])
    exact ⟨(L t).re, by rwa [e, Complex.norm_real] at ht, e⟩
  obtain ⟨u, hu⟩ := hreal (-r) (by simp [abs_of_pos hr])
  obtain ⟨v, hv⟩ := hreal r (abs_of_pos hr).ge
  -- the parameters of a ray
  have hray : ∀ s : Set ℝ, s.OrdConnected → (∀ x ∈ s, r ≤ |x|) →
      (L ⁻¹' (Complex.ofReal '' s)).OrdConnected := fun s hs hsr => by
    have h1 : L '' (L ⁻¹' (Complex.ofReal '' s)) = Complex.ofReal '' s :=
      image_preimage_eq_of_subset (by rintro _ ⟨x, hx, rfl⟩; exact hreal x (hsr x hx))
    have h2 : IsPreconnected (Complex.ofReal '' s) :=
      hs.isPreconnected.image _ Complex.continuous_ofReal.continuousOn
    rw [← h1, hL.isInducing.isPreconnected_image] at h2
    exact h2.ordConnected
  have hK : ∀ s : Set ℝ, (∀ x ∈ s, r ≤ |x|) → ∀ x ∈ s, ∃ t ∈ L ⁻¹' (Complex.ofReal '' s), L t = x :=
    fun s hsr x hx => by
      obtain ⟨t, ht⟩ := hreal x (hsr x hx)
      exact ⟨t, ⟨x, hx, ht.symm⟩, ht⟩
  have hin : ∀ t ∈ uIcc u v, t ≠ u → t ≠ v → ‖L t‖ < r := by
    intro t ht htu htv
    by_contra! hn
    obtain ⟨x, hx, hLx⟩ := hfar t hn
    obtain ⟨s, hs, hxs, hsr, hun⟩ : ∃ s : Set ℝ, s.OrdConnected ∧ x ∈ s ∧ (∀ y ∈ s, r < |y|) ∧
        ¬ Bornology.IsBounded s := by
      rcases lt_or_ge r x with h1 | h1
      · refine ⟨Ioi r, ordConnected_Ioi, h1, fun y hy => hy.trans_le (le_abs_self y), fun hb => ?_⟩
        exact not_bddAbove_Ioi r hb.bddAbove
      · have hx' : x < -r := by
          rcases le_abs.1 hx with h2 | h2
          · exact absurd (hL.injective (hLx.trans (by rw [hv, le_antisymm h1 h2]))) htv
          · refine (le_neg_of_le_neg h2).lt_of_ne fun e => htu (hL.injective (hLx.trans ?_))
            rw [hu, e, Complex.ofReal_neg]
        refine ⟨Iio (-r), ordConnected_Iio, hx', fun y hy => ?_, fun hb => ?_⟩
        · exact (lt_neg_of_lt_neg hy).trans_le (neg_le_abs y)
        · exact not_bddBelow_Iio (-r) hb.bddBelow
    have hoc := hray s hs fun y hy => (hsr y hy).le
    have hnot : ∀ w, (L w = r ∨ L w = ((-r : ℝ) : ℂ)) → w ∉ L ⁻¹' (Complex.ofReal '' s) := by
      rintro w hw ⟨y, hy, e⟩
      have := hsr y hy
      rcases hw with hw | hw
      · rw [hw, Complex.ofReal_inj] at e
        rw [e, abs_of_pos hr] at this
        exact lt_irrefl _ this
      · rw [hw, Complex.ofReal_inj] at e
        rw [e, abs_neg, abs_of_pos hr] at this
        exact lt_irrefl _ this
    have hsub : L ⁻¹' (Complex.ofReal '' s) ⊆ uIcc u v := fun y hy => by
      have ht' : t ∈ L ⁻¹' (Complex.ofReal '' s) := ⟨x, hxs, hLx.symm⟩
      have hu' := hnot u (Or.inr hu)
      have hv' := hnot v (Or.inl hv)
      by_contra hyn
      rw [mem_uIcc, not_or, not_and_or, not_and_or] at hyn
      rcases mem_uIcc.1 ht with h1 | h1
      · rcases hyn.1 with h2 | h2
        · exact hu' (hoc.out hy ht' ⟨(not_le.1 h2).le, h1.1⟩)
        · exact hv' (hoc.out ht' hy ⟨h1.2, (not_le.1 h2).le⟩)
      · rcases hyn.2 with h2 | h2
        · exact hv' (hoc.out hy ht' ⟨(not_le.1 h2).le, h1.1⟩)
        · exact hu' (hoc.out ht' hy ⟨h1.2, (not_le.1 h2).le⟩)
    obtain ⟨C, hC⟩ := (isCompact_uIcc.image hL.continuous (s := uIcc u v)).isBounded.exists_norm_le
    refine hun (isBounded_iff_forall_norm_le.2 ⟨C, fun y hy => ?_⟩)
    obtain ⟨w, hw, hLw⟩ := hK s (fun y hy => (hsr y hy).le) y hy
    have := hC _ ⟨w, hsub hw, hLw⟩
    rwa [Complex.norm_real] at this
  have hout : ∀ t ∉ uIcc u v, r ≤ ‖L t‖ := by
    intro t ht
    by_contra! hn
    have hbig : ∀ t', r < ‖L t'‖ → (t ∈ uIcc u t' ∧ t ∈ uIcc v t') → False := by
      intro t' ht' htt
      obtain ⟨x, hx, hLx⟩ := hfar t' ht'.le
      obtain ⟨s, w, hs, hsr, hws, hxs, htw⟩ : ∃ (s : Set ℝ) (w : ℝ), s.OrdConnected ∧
          (∀ y ∈ s, r ≤ |y|) ∧ L w ∈ Complex.ofReal '' s ∧ x ∈ s ∧ t ∈ uIcc w t' := by
        rcases le_abs.1 hx with h1 | h1
        · exact ⟨Ici r, v, ordConnected_Ici, fun y hy => hy.trans (le_abs_self y),
            ⟨r, self_mem_Ici, hv.symm⟩, h1, htt.2⟩
        · exact ⟨Iic (-r), u, ordConnected_Iic,
            fun y hy => (le_neg_of_le_neg hy).trans (neg_le_abs y), ⟨-r, self_mem_Iic, hu.symm⟩,
            le_neg_of_le_neg h1, htt.1⟩
      obtain ⟨y, hy, e⟩ := (hray s hs hsr).uIcc_subset hws ⟨x, hxs, hLx.symm⟩ htw
      rw [← e, Complex.norm_real] at hn
      exact hn.not_ge (hsr y hy)
    have hcpt := (hL.isCompact_preimage (isCompact_closedBall (0 : ℂ) r)).isBounded
    have hbeyond : ∀ t', t' ∉ L ⁻¹' closedBall 0 r → r < ‖L t'‖ := fun t' h' => by
      simpa using h'
    rcases lt_or_ge t (min u v) with h1 | h1
    · obtain ⟨m, hm⟩ := hcpt.bddBelow
      refine hbig (min m t - 1) (hbeyond _ fun h' => ?_) ?_
      · linarith [hm h', min_le_left m t]
      · have h2 := lt_min_iff.1 h1
        have h3 := min_le_right m t
        exact ⟨mem_uIcc.2 (Or.inr ⟨by linarith, h2.1.le⟩),
          mem_uIcc.2 (Or.inr ⟨by linarith, h2.2.le⟩)⟩
    · have h2 : max u v < t := not_le.1 fun h2 => ht ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := hcpt.bddAbove
      refine hbig (max m t + 1) (hbeyond _ fun h' => ?_) ?_
      · linarith [hm h', le_max_left m t]
      · have h3 := max_lt_iff.1 h2
        have h4 := le_max_right m t
        exact ⟨mem_uIcc.2 (Or.inl ⟨h3.1.le, by linarith⟩),
          mem_uIcc.2 (Or.inl ⟨h3.2.le, by linarith⟩)⟩
  have huv : u ≠ v := fun e => by
    rw [e, hv, Complex.ofReal_inj] at hu
    linarith
  have harc : Jordan.IsArc (L '' uIcc u v) ((-r : ℝ) : ℂ) r := by
    rw [← hu, ← hv]
    rcases huv.lt_or_gt with h1 | h1
    · rw [uIcc_of_lt h1]
      exact Jordan.IsArc.of_Icc h1 hL.continuous.continuousOn hL.injective.injOn
    · rw [uIcc_of_gt h1]
      exact (Jordan.IsArc.of_Icc h1 hL.continuous.continuousOn hL.injective.injOn).symm
  have hseg : Jordan.IsArc (Complex.ofReal '' Icc (-r) r) ((-r : ℝ) : ℂ) r :=
    Jordan.IsArc.of_Icc (by linarith) Complex.continuous_ofReal.continuousOn
      Complex.ofReal_injective.injOn
  have hint : interior (closedBall (0 : ℂ) r) = ball 0 r := interior_closedBall _ hr.ne'
  have hfr : ∀ x : ℝ, |x| = r → (x : ℂ) ∈ frontier (closedBall (0 : ℂ) r) := fun x hx => by
    rw [frontier_closedBall _ hr.ne']
    simpa using hx
  obtain ⟨Φ, hΦ, hΦL⟩ := Jordan.exists_homeomorph_crosscut_of_convex (convex_closedBall (0 : ℂ) r)
    (isCompact_closedBall 0 r) hseg harc (hfr _ (by rw [abs_neg, abs_of_pos hr]))
    (hfr _ (abs_of_pos hr)) (by
      rintro _ ⟨x, hx, rfl⟩
      rcases (abs_le.2 hx).lt_or_eq with h1 | h1
      · exact Or.inl (by rw [hint]; simpa using h1)
      · rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
        exacts [Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)]) (by
      rintro _ ⟨t, ht, rfl⟩
      by_cases h1 : t = u
      · exact Or.inr (Or.inl (by rw [h1, hu]))
      by_cases h2 : t = v
      · exact Or.inr (Or.inr (by rw [h2, hv]; rfl))
      exact Or.inl (by rw [hint]; simpa using hin t ht h1 h2))
  rw [hint] at hΦ
  have hΦr : ∀ z, r ≤ ‖z‖ → Φ z = z := fun z hz => hΦ z (by simpa using hz)
  refine ⟨Φ, r, hΦr, fun z => ?_⟩
  rcases le_or_gt r ‖z‖ with hz | hz
  · rw [hΦr z hz, h z ((le_max_left _ _).trans hz)]
  · have hz' : ‖Φ z‖ < r := by
      by_contra! h1
      rw [Φ.injective (hΦr _ h1)] at h1
      exact hz.not_ge h1
    constructor
    · rintro ⟨t, ht⟩
      have h1 : t ∈ uIcc u v := by
        by_contra h1
        exact (ht ▸ hz').not_ge (hout t h1)
      have h2 : Φ z ∈ Φ '' (Complex.ofReal '' Icc (-r) r) := hΦL ▸ ⟨t, h1, ht⟩
      obtain ⟨x, -, rfl⟩ := (Φ.injective.mem_set_image).1 h2
      simp
    · intro hzi
      have h1 : z ∈ Complex.ofReal '' Icc (-r) r :=
        ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le), Complex.ext rfl (by simp [hzi])⟩
      have h2 := mem_image_of_mem Φ h1
      rw [hΦL] at h2
      exact image_subset_range _ _ h2

/-- A simple closed curve without one of its points is a line. -/
theorem IsSimpleClosedCurve.exists_isEmbedding_real {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsSimpleClosedCurve C) {p : X} (hp : p ∈ C) :
    ∃ g : ℝ → X, IsEmbedding g ∧ range g = C \ {p} := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  obtain ⟨u₀, rfl⟩ := hp
  let ρ : ℝ → {u : Circle // u ≠ 1} := fun t =>
    ⟨⟨BorderedFloer.CodeGluing.lineTurn t,
      mem_sphere_zero_iff_norm.2 (BorderedFloer.CodeGluing.lineTurn_spec t).1⟩, fun h =>
      (BorderedFloer.CodeGluing.lineTurn_spec t).2.1 (congrArg Subtype.val h)⟩
  have hρ : IsEmbedding ρ := by
    refine Function.LeftInverse.isEmbedding (f := fun u => BorderedFloer.CodeGluing.turnLine u.1)
      (fun t => (BorderedFloer.CodeGluing.lineTurn_spec t).2.2.1) ?_ ?_
    · have h : ∀ u : {u : Circle // u ≠ 1}, ((u.1 : Circle) : ℂ) - 1 ≠ 0 := fun u h =>
        u.2 (Circle.ext (sub_eq_zero.1 h))
      have hc : Continuous fun u : {u : Circle // u ≠ 1} => ((u.1 : Circle) : ℂ) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact Complex.continuous_re.comp
        ((continuous_const.mul (hc.add continuous_const)).div (hc.sub continuous_const) h)
    · refine ((Continuous.div ?_ ?_ fun t => ?_).subtype_mk _).subtype_mk _
      · fun_prop
      · fun_prop
      · exact fun h => by simpa using congrArg Complex.im h
  refine ⟨fun t => γ (u₀ * (ρ t).1),
    hγ.comp ((Homeomorph.mulLeft u₀).isEmbedding.comp (IsEmbedding.subtypeVal.comp hρ)), ?_⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨mem_range_self _, fun h => (ρ t).2 (by simpa using hγ.injective h)⟩
  · rintro ⟨⟨u, rfl⟩, hu⟩
    refine ⟨BorderedFloer.CodeGluing.turnLine (u₀⁻¹ * u : Circle),
      congrArg γ (eq_inv_mul_iff_mul_eq.1 (Circle.ext ?_))⟩
    exact BorderedFloer.CodeGluing.lineTurn_turnLine (Circle.norm_coe _) fun h =>
      hu (by rw [mem_singleton_iff, inv_mul_eq_one.1 (Circle.ext h)])

/-- A simple closed curve that lies in a plane up to one point is a closed line of the plane. -/
theorem IsSimpleClosedCurve.exists_line {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    (hC : IsSimpleClosedCurve C) {p : X} (hp : p ∈ C) {f : ℂ → X} (hf : IsOpenEmbedding f)
    (hpf : p ∉ range f) (hCf : C \ {p} ⊆ range f) :
    ∃ L : ℝ → ℂ, IsClosedEmbedding L ∧ range L = f ⁻¹' C := by
  obtain ⟨g, hg, hgr⟩ := hC.exists_isEmbedding_real hp
  choose L hL using fun t => hCf (hgr ▸ mem_range_self t : g t ∈ C \ {p})
  have hfL : f ∘ L = g := funext hL
  have hLc : Continuous L := hf.isInducing.continuous_iff.2 (hfL ▸ hg.continuous)
  have hr : range L = f ⁻¹' C := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      rw [mem_preimage, hL]
      exact (hgr ▸ mem_range_self t : g t ∈ C \ {p}).1
    · intro hz
      obtain ⟨t, ht⟩ : f z ∈ range g := hgr ▸ ⟨hz, fun h => hpf ⟨z, h⟩⟩
      exact ⟨t, hf.injective ((hL t).trans ht)⟩
  have hCc : IsClosed C := by
    obtain ⟨γ, hγ, rfl⟩ := hC
    exact (isCompact_range hγ.continuous).isClosed
  exact ⟨L, ⟨IsEmbedding.of_comp hLc hf.continuous (hfL ▸ hg),
    hr ▸ hCc.preimage hf.continuous⟩, hr⟩

/-- The chart of a crossing on the complex plane: the second set is the real line, the first the
imaginary one. -/
theorem CrossOnce.exists_plane {X : Type*} [TopologicalSpace X] {α G : Set X}
    (h : CrossOnce α G) : ∃ f : ℂ → X, IsOpenEmbedding f ∧ α ∩ G = {f 0} ∧
      (∀ z, f z ∈ α ↔ z.re = 0) ∧ ∀ z, f z ∈ G ↔ z.im = 0 := by
  obtain ⟨φ, hφ, hp, hα, hG⟩ := h
  exact ⟨fun z => φ (z.im, z.re), hφ.comp ((Complex.equivRealProdCLM.toHomeomorph.trans
    (Homeomorph.prodComm ℝ ℝ)).isOpenEmbedding), hp, fun z => Set.ext_iff.1 hα (z.im, z.re),
    fun z => Set.ext_iff.1 hG (z.im, z.re)⟩

/-- Two sets that cross a third one in one common point are made equal near it by a homeomorphism
that fixes the third set. -/
theorem CrossOnce.exists_homeomorph_germ {X : Type*} [TopologicalSpace X] [T2Space X]
    {α α' G : Set X} (h : CrossOnce α G) (h' : CrossOnce α' G) {p : X} (hp : α ∩ G = {p})
    (hp' : α' ∩ G = {p}) :
    ∃ g : X ≃ₜ X, (∀ x ∈ G, g x = x) ∧ ∀ᶠ x in 𝓝 p, x ∈ g '' α ↔ x ∈ α' := by
  obtain ⟨f, hf, hf₀, hfα, hfG⟩ := h.exists_plane
  obtain ⟨f', hf', hf'₀, hf'α, hf'G⟩ := h'.exists_plane
  obtain rfl : p = f 0 := singleton_injective (hp.symm.trans hf₀)
  have h00 : f' 0 = f 0 := singleton_injective (hf'₀.symm.trans hp')
  let E := hf.toOpenPartialHomeomorph f
  let E' := hf'.toOpenPartialHomeomorph f'
  have hEf : ∀ z, E.symm (f z) = z := fun z => hf.toOpenPartialHomeomorph_left_inv f
  have hE'f : ∀ z, E'.symm (f' z) = z := fun z => hf'.toOpenPartialHomeomorph_left_inv f'
  have hfE' : ∀ x ∈ range f', f' (E'.symm x) = x := fun x hx =>
    hf'.toOpenPartialHomeomorph_right_inv f' hx
  have hfE : ∀ x ∈ range f, f (E.symm x) = x := fun x hx =>
    hf.toOpenPartialHomeomorph_right_inv f hx
  have hEc : ContinuousOn E.symm (range f) := by
    simpa [E] using E.continuousOn_symm
  have hE'c : ContinuousOn E'.symm (range f') := by
    simpa [E'] using E'.continuousOn_symm
  -- the change of the real line
  let θ : ℝ → ℝ := fun x => (E'.symm (f x)).re
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.mem_nhds_iff.1 (hf.continuous.continuousAt.preimage_mem_nhds
    (hf'.isOpen_range.mem_nhds ⟨0, h00⟩))
  have h1' : ∀ x : ℝ, |x| < ρ₁ → f x ∈ range f' := fun x hx => h1 (by simpa using hx)
  have hθ : ∀ x : ℝ, |x| < ρ₁ → f' (θ x) = f x := fun x hx => by
    have h2 := hfE' _ (h1' x hx)
    have h3 : (E'.symm (f x)).im = 0 := (hf'G _).1 (by rw [h2, hfG]; simp)
    rw [← h2]
    exact congrArg f' (Complex.ext rfl (by simp [h3]))
  have hθ0 : θ 0 = 0 := by
    have h2 := hf'.injective ((hθ 0 (by simpa)).trans h00.symm)
    exact_mod_cast h2
  let Θ : ℂ → ℂ := fun z => θ z.re + z.im * Complex.I
  have hre : ∀ z ∈ ball (0 : ℂ) ρ₁, |z.re| < ρ₁ := fun z hz =>
    (Complex.abs_re_le_norm z).trans_lt (by simpa using hz)
  have hΘre : ∀ z, (Θ z).re = θ z.re := fun z => by simp [Θ]
  have hΘim : ∀ z, (Θ z).im = z.im := fun z => by simp [Θ]
  have hΘc : ContinuousOn Θ (ball 0 ρ₁) := by
    have h3 : ContinuousOn (fun z : ℂ => E'.symm (f z.re)) (ball 0 ρ₁) :=
      hE'c.comp (hf.continuous.comp (by fun_prop)).continuousOn fun z hz => h1' _ (hre z hz)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn h3)).add (by fun_prop)
  have hΘi : InjOn Θ (ball 0 ρ₁) := fun z hz w hw e => by
    have h3 : θ z.re = θ w.re := by rw [← hΘre, e, hΘre]
    have h4 := hf.injective ((hθ _ (hre z hz)).symm.trans ((congrArg (fun x : ℝ => f' x) h3).trans
      (hθ _ (hre w hw))))
    exact Complex.ext (by exact_mod_cast h4) (by rw [← hΘim, e, hΘim])
  have hΘ0 : Θ 0 = 0 := by simp [Θ, hθ0]
  obtain ⟨ρ, hρ, hρρ, h2⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ∀ z ∈ ball (0 : ℂ) ρ, f' (Θ z) ∈ range f := by
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1
      (((hf'.continuous.comp_continuousOn hΘc).continuousAt (ball_mem_nhds 0 hρ₁)).preimage_mem_nhds
        (hf.isOpen_range.mem_nhds ⟨0, by simp [hΘ0, h00]⟩))
    exact ⟨min ε ρ₁, lt_min hε hρ₁, min_le_right _ _, fun z hz =>
      h3 (ball_subset_ball (min_le_left _ _) hz)⟩
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 ρ₁ := ball_subset_ball hρρ
  obtain ⟨Φ, hΦ, hΦ1, hΦx⟩ := Jordan.exists_homeomorph_extend_fixedLine (R := 1)
    (G := fun z => E.symm (f' (Θ z))) hρ one_pos
    (hEc.comp (hf'.continuous.comp_continuousOn (hΘc.mono hsub)) h2)
    (fun z hz w hw e => hΘi (hsub hz) (hsub hw) (hf'.injective
      ((hfE _ (h2 z hz)).symm.trans ((congrArg f e).trans (hfE _ (h2 w hw))))))
    (fun x hx => by simp [Θ, hθ x (hx.trans_le hρρ), hEf])
  obtain ⟨g, hg, hgf⟩ := exists_homeomorph_extend_plane hf Φ (isCompact_closedBall 0 1)
    fun z hz => hΦ1 z (by simpa using (not_le.1 (fun h => hz (by simpa using h))).le)
  refine ⟨g, fun x hx => ?_, ?_⟩
  · by_cases hxf : x ∈ range f
    · obtain ⟨z, rfl⟩ := hxf
      rw [hg, show z = (z.re : ℂ) from Complex.ext rfl (by simp [(hfG z).1 hx]), hΦx]
    · exact hgf x fun h => hxf (image_subset_range _ _ h)
  · have hkey : ∀ z ∈ ball (0 : ℂ) ρ, f (E.symm (f' (Θ z))) ∈ α' ↔ z.re = 0 := fun z hz => by
      rw [hfE _ (h2 z hz), hf'α, hΘre]
      refine ⟨fun h3 => ?_, fun h3 => by rw [h3, hθ0]⟩
      have h4 := hθ _ (hre z (hsub hz))
      rw [h3, Complex.ofReal_zero, h00] at h4
      exact_mod_cast (hf.injective h4).symm
    have hΦ0 : Φ 0 = 0 := by simpa using hΦx 0
    rw [← hf.map_nhds_eq, eventually_map, ← hΦ0, ← Φ.map_nhds_eq, eventually_map]
    have hball := ball_mem_nhds (0 : ℂ) hρ
    rcases hΦ with h3 | h3
    · filter_upwards [h3, hball] with z hz hzb
      rw [← hg, g.injective.mem_set_image, hfα, hg, hz, hkey z hzb]
    · filter_upwards [h3, hball] with z hz hzb
      rw [← hg, g.injective.mem_set_image, hfα, hg, hz, hkey _ (by simpa using hzb),
        Complex.conj_re]

/-- **Leaves of a cut plane.** -/
theorem CrossOnce.exists_homeomorph_leaf {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyConnectedSpace X] {G α α' : Set X} (hG : IsClosed G)
    (hF : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) (hα : IsSimpleClosedCurve α)
    (hα' : IsSimpleClosedCurve α') (h : CrossOnce α G) (h' : CrossOnce α' G) {p : X}
    (hp : α ∩ G = {p}) (hp' : α' ∩ G = {p}) :
    ∃ g : X ≃ₜ X, (∀ x ∈ G, g x = x) ∧ g '' α = α' := by
  obtain ⟨g₁, hg₁, hev⟩ := h.exists_homeomorph_germ h' hp hp'
  have hpα' : p ∈ α' := (hp'.symm ▸ mem_singleton p : p ∈ α' ∩ G).1
  have hpG : p ∈ G := (hp'.symm ▸ mem_singleton p : p ∈ α' ∩ G).2
  have hpα : p ∈ α := (hp.symm ▸ mem_singleton p : p ∈ α ∩ G).1
  -- the first curve, equal to the second near the crossing
  set β := g₁ '' α with hβ_def
  have hβ : IsSimpleClosedCurve β := (isSimpleClosedCurve_image_homeomorph g₁ _).2 hα
  have hpβ : p ∈ β := ⟨p, hpα, hg₁ p hpG⟩
  have hβG : β ∩ G = {p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hpβ, hpG⟩)
    rintro _ ⟨⟨x, hx, rfl⟩, hxG⟩
    have h1 : x ∈ G := by rwa [g₁.injective (hg₁ _ hxG)] at hxG
    rw [hg₁ x h1]
    exact hp ▸ ⟨hx, h1⟩
  -- a common point off the crossing, and its face
  obtain ⟨x₀, hx₀β, hx₀α, hx₀G⟩ : ∃ x₀, x₀ ∈ β ∧ x₀ ∈ α' ∧ x₀ ∉ G := by
    obtain ⟨f', hf', hf'₀, hf'α, hf'G⟩ := h'.exists_plane
    obtain rfl : p = f' 0 := singleton_injective (hp'.symm.trans hf'₀)
    have h1 : Tendsto (fun t : ℝ => f' (t * Complex.I)) (𝓝[>] 0) (𝓝 (f' 0)) := by
      have h2 : Continuous fun t : ℝ => f' (t * Complex.I) := hf'.continuous.comp (by fun_prop)
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually hev).and self_mem_nhdsWithin).exists
    have h2 : f' (t * Complex.I) ∈ α' := (hf'α _).2 (by simp)
    exact ⟨_, ht.2 h2, h2, fun h3 => (ne_of_gt ht0) (by simpa using (hf'G _).1 h3)⟩
  have hsub : ∀ C : Set X, IsSimpleClosedCurve C → C ∩ G = {p} → x₀ ∈ C →
      C \ {p} ⊆ connectedComponentIn Gᶜ x₀ := fun C hC hCG hxC => by
    refine (hC.isConnected_diff_singleton
      (hCG.symm ▸ mem_singleton p : p ∈ C ∩ G).1).isPreconnected.subset_connectedComponentIn
      ⟨hxC, fun h1 => hx₀G (by rw [h1]; exact hpG)⟩ fun y hy hyG => hy.2 ?_
    exact hCG ▸ ⟨hy.1, hyG⟩
  obtain ⟨f₀, hf₀, hf₀r⟩ : ∃ f : ℂ → X, IsOpenEmbedding f ∧
      range f = connectedComponentIn Gᶜ x₀ := by
    obtain ⟨e⟩ := hF x₀ hx₀G
    let E := Complex.equivRealProdCLM.toHomeomorph.trans e.symm
    exact ⟨fun z => E z, hG.isOpen_compl.connectedComponentIn.isOpenEmbedding_subtypeVal.comp
      E.isOpenEmbedding, by
        rw [show (fun z => (E z : X)) = Subtype.val ∘ E from rfl, E.surjective.range_comp,
          Subtype.range_val]⟩
  have hFG : ∀ x ∈ connectedComponentIn Gᶜ x₀, x ∉ G := connectedComponentIn_subset _ _
  have hpf₀ : p ∉ range f₀ := fun h1 => hFG p (hf₀r ▸ h1) hpG
  obtain ⟨L, hL, hLβ⟩ := hβ.exists_line hpβ hf₀ hpf₀ (hf₀r ▸ hsub β hβ hβG hx₀β)
  obtain ⟨H, hH⟩ := BorderedFloer.CodeGluing.exists_homeomorph_straighten hL
  -- the face, with the first curve as the real line
  set f₁ := f₀ ∘ H.symm with hf₁_def
  have hf₁ : IsOpenEmbedding f₁ := hf₀.comp H.symm.isOpenEmbedding
  have hf₁r : range f₁ = connectedComponentIn Gᶜ x₀ := (H.symm.surjective.range_comp f₀).trans hf₀r
  have hf₁β : ∀ z, f₁ z ∈ β ↔ z.im = 0 := fun z => by
    rw [hf₁_def, Function.comp_apply, ← mem_preimage, ← hLβ]
    constructor
    · rintro ⟨t, ht⟩
      rw [← H.apply_symm_apply z, ← ht, hH, Complex.ofReal_im]
    · intro hz
      exact ⟨z.re, H.injective (by
        rw [hH, H.apply_symm_apply]; exact Complex.ext rfl (by simp [hz]))⟩
  obtain ⟨L', hL', hL'α⟩ := hα'.exists_line hpα' hf₁ (by rwa [hf₁r, ← hf₀r])
    (hf₁r ▸ hsub α' hα' hp' hx₀α)
  have hcpt : ∀ C : Set X, IsSimpleClosedCurve C → IsCompact C := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact isCompact_range hγ.continuous
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 hev
  have hK : IsCompact (f₁ ⁻¹' ((β ∪ α') \ V)) := by
    refine (hf₁.isInducing.isCompact_preimage_iff ?_).2
      (((hcpt _ hβ).union (hcpt _ hα')).diff hVo)
    rintro x ⟨hx | hx, hxV⟩
    · exact hf₁r ▸ hsub β hβ hβG hx₀β ⟨hx, fun h1 => hxV (by rwa [h1])⟩
    · exact hf₁r ▸ hsub α' hα' hp' hx₀α ⟨hx, fun h1 => hxV (by rwa [h1])⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨Φ, r, hΦ, hΦL⟩ := exists_homeomorph_line hL' (R := R + 1) fun z hz => by
    rw [hL'α, mem_preimage, ← hf₁β]
    by_cases h1 : f₁ z ∈ V
    · exact (hV _ h1).symm
    · have h2 : ¬ (f₁ z ∈ β ∪ α') := fun h2 => by linarith [hR z ⟨h2, h1⟩]
      exact ⟨fun h3 => (h2 (Or.inr h3)).elim, fun h3 => (h2 (Or.inl h3)).elim⟩
  obtain ⟨g₂, hg₂, hg₂f⟩ := exists_homeomorph_extend_plane hf₁ Φ (isCompact_closedBall 0 r)
    fun z hz => hΦ z (not_le.1 fun h1 => hz (by simpa using h1)).le
  have hoff : ∀ x ∉ range f₁, g₂ x = x := fun x hx =>
    hg₂f x fun h1 => hx (image_subset_range _ _ h1)
  have hkey : ∀ x, x ∈ β ↔ g₂ x ∈ α' := fun x => by
    by_cases hx : x ∈ range f₁
    · obtain ⟨z, rfl⟩ := hx
      rw [hg₂, hf₁β, ← hΦL, hL'α, mem_preimage]
    · rw [hoff x hx]
      have h1 : ∀ C : Set X, p ∈ C → C \ {p} ⊆ range f₁ → (x ∈ C ↔ x = p) := fun C hpC hC =>
        ⟨fun h2 => by_contra fun h3 => hx (hC ⟨h2, h3⟩), fun h2 => h2 ▸ hpC⟩
      rw [h1 β hpβ (hf₁r ▸ hsub β hβ hβG hx₀β), h1 α' hpα' (hf₁r ▸ hsub α' hα' hp' hx₀α)]
  refine ⟨g₁.trans g₂, fun x hx => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hg₁ x hx]
    exact hoff x fun h1 => hFG x (hf₁r ▸ h1) hx
  · rw [show ⇑(g₁.trans g₂) = g₂ ∘ g₁ from rfl, image_comp, ← hβ_def]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hkey y).1 hy
    · intro hx
      exact ⟨g₂.symm x, (hkey _).2 (by rwa [g₂.apply_symm_apply]), g₂.apply_symm_apply x⟩

/-- The faces of a set are still planes when a simple closed curve that meets it in one point is
added to it. -/
theorem planeFaces_union_curve {X : Type*} [TopologicalSpace X] [T2Space X] {G C : Set X}
    (hF : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) (hC : IsSimpleClosedCurve C)
    {p : X} (hp : C ∩ G = {p}) :
    ∀ x ∉ G ∪ C, Nonempty (connectedComponentIn (G ∪ C)ᶜ x ≃ₜ ℝ × ℝ) := by
  have hpC : p ∈ C ∩ G := hp.symm ▸ mem_singleton p
  obtain ⟨γ, hγ, rfl⟩ := hC
  obtain ⟨⟨u, rfl⟩, hpG⟩ := hpC
  have h1 : (fun t : ℝ => γ (u * Circle.exp (t + Real.pi))) '' Icc (-Real.pi) Real.pi =
      range γ := by
    refine Subset.antisymm (by rintro _ ⟨t, -, rfl⟩; exact mem_range_self _) ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨t, ht, e⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ (u⁻¹ * v * (Circle.exp Real.pi)⁻¹))
    exact ⟨t, Ioc_subset_Icc_self ht, by simp [Circle.exp_add, e, mul_assoc]⟩
  have hinj : ∀ s ∈ Ioc (-Real.pi) Real.pi, ∀ t ∈ Ioc (-Real.pi) Real.pi,
      γ (u * Circle.exp (s + Real.pi)) = γ (u * Circle.exp (t + Real.pi)) → s = t :=
    fun s hs t ht e => Circle.exp_injOn_Ioc (by linarith) hs ht
      (by simpa [Circle.exp_add] using hγ.injective e)
  have hend : γ (u * Circle.exp (Real.pi + Real.pi)) = γ u := by
    rw [← two_mul, Circle.exp_two_pi, mul_one]
  rw [← h1]
  refine DefectTQFT.Net.planeFaces_union_crosscut hF (by linarith [Real.pi_pos])
    (hγ.continuous.comp (by fun_prop)).continuousOn
    (fun s hs t ht => hinj s (Ioo_subset_Ioc_self hs) t (Ioo_subset_Ioc_self ht))
    (by simpa using hpG) (by rwa [hend]) fun t ht htG => ht.2.ne ?_
  refine hinj t (Ioo_subset_Ioc_self ht) _ ⟨by linarith [Real.pi_pos], le_rfl⟩ ?_
  rw [hend]
  exact hp.subset ⟨mem_range_self _, htG⟩

/-- A curve that crosses a set once crosses once every larger set whose further points are in a
closed set off the curve. -/
theorem CrossOnce.union_right {X : Type*} [TopologicalSpace X] {a G H : Set X}
    (h : CrossOnce a G) (hH : IsClosed H) (ha : Disjoint a H) : CrossOnce a (G ∪ H) := by
  have h1 : ∀ b : Set X, a ∩ b ⊆ Hᶜ := fun b x hx => disjoint_left.1 ha hx.1
  rw [← crossOnce_inter_open_iff hH.isOpen_compl (h1 _)] at h ⊢
  rwa [union_inter_distrib_right, inter_compl_self, union_empty]

/-- **Disjoint leaves of a cut plane.** -/
theorem exists_homeomorph_leaves {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyConnectedSpace X] {ι : Type*} [Finite ι] {G : Set X} {α α' : ι → Set X}
    (hG : IsClosed G) (hF : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ))
    (hα : ∀ i, IsSimpleClosedCurve (α i)) (hα' : ∀ i, IsSimpleClosedCurve (α' i))
    (hd : Pairwise fun i j => Disjoint (α i) (α j))
    (hd' : Pairwise fun i j => Disjoint (α' i) (α' j)) (h : ∀ i, CrossOnce (α i) G)
    (h' : ∀ i, CrossOnce (α' i) G) (hp : ∀ i, α i ∩ G = α' i ∩ G) :
    ∃ g : X ≃ₜ X, (∀ x ∈ G, g x = x) ∧ ∀ i, g '' α i = α' i := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∀ (G : Set X) (α : ι → Set X), IsClosed G →
      (∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) →
      (∀ i, IsSimpleClosedCurve (α i)) → (Pairwise fun i j => Disjoint (α i) (α j)) →
      (∀ i ∈ s, CrossOnce (α i) G) → (∀ i ∈ s, CrossOnce (α' i) G) →
      (∀ i ∈ s, α i ∩ G = α' i ∩ G) →
      ∃ g : X ≃ₜ X, (∀ x ∈ G, g x = x) ∧ ∀ i ∈ s, g '' α i = α' i by
    obtain ⟨g, hg, hgα⟩ := key Finset.univ G α hG hF hα hd (fun i _ => h i) (fun i _ => h' i)
      fun i _ => hp i
    exact ⟨g, hg, fun i => hgα i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun G α _ _ _ _ _ _ _ => ⟨Homeomorph.refl X, fun _ _ => rfl, by simp⟩
  | insert i s hi ih =>
    intro G α hG hF hα hd h h' hp
    obtain ⟨p, hpi⟩ := encard_eq_one.1 (h' i (Finset.mem_insert_self i s)).encard_inter
    have hpi' : α i ∩ G = {p} := (hp i (Finset.mem_insert_self i s)).trans hpi
    obtain ⟨g₁, hg₁, hg₁i⟩ := (h i (Finset.mem_insert_self i s)).exists_homeomorph_leaf hG hF
      (hα i) (hα' i) (h' i (Finset.mem_insert_self i s)) hpi' hpi
    have hg₁G : ∀ S : Set X, g₁ '' S ∩ G = S ∩ G := fun S => by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hyG⟩
        have h1 := g₁.injective (hg₁ _ hyG)
        exact h1.symm ▸ ⟨hy, h1 ▸ hyG⟩
      · rintro ⟨hx, hxG⟩
        exact ⟨⟨x, hx, hg₁ x hxG⟩, hxG⟩
    have hcl : IsClosed (α' i) := by
      obtain ⟨γ, hγ, h1⟩ := hα' i
      exact h1 ▸ (isCompact_range hγ.continuous).isClosed
    have hdi : ∀ j ∈ s, Disjoint (g₁ '' α j) (α' i) := fun j hj => by
      rw [← hg₁i, disjoint_image_iff g₁.injective]
      exact hd (ne_of_mem_of_not_mem hj hi)
    have hdi' : ∀ j ∈ s, Disjoint (α' j) (α' i) := fun j hj => hd' (ne_of_mem_of_not_mem hj hi)
    obtain ⟨g₂, hg₂, hg₂α⟩ := ih (G ∪ α' i) (fun j => g₁ '' α j) (hG.union hcl)
      (planeFaces_union_curve hF (hα' i) hpi)
      (fun j => (isSimpleClosedCurve_image_homeomorph g₁ _).2 (hα j))
      (fun j k hjk => (disjoint_image_iff g₁.injective).2 (hd hjk))
      (fun j hj => by
        have h1 := (h j (Finset.mem_insert_of_mem hj)).image g₁.isOpenEmbedding
        rw [show g₁ '' G = G from (image_congr hg₁).trans (image_id' G)] at h1
        exact h1.union_right hcl (hdi j hj))
      (fun j hj => (h' j (Finset.mem_insert_of_mem hj)).union_right hcl (hdi' j hj))
      fun j hj => by
        rw [inter_union_distrib_left, inter_union_distrib_left, (hdi j hj).inter_eq,
          (hdi' j hj).inter_eq, union_empty, union_empty, hg₁G,
          hp j (Finset.mem_insert_of_mem hj)]
    refine ⟨g₁.trans g₂, fun x hx => ?_, fun j hj => ?_⟩
    · rw [Homeomorph.trans_apply, hg₁ x hx, hg₂ x (Or.inl hx)]
    · rw [show ⇑(g₁.trans g₂) = g₂ ∘ g₁ from rfl, image_comp]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [hg₁i]
        exact (image_congr fun x hx => hg₂ x (Or.inr hx)).trans (image_id' _)
      · exact hg₂α j hj

end Surface
