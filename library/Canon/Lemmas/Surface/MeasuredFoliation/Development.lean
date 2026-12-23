/-
Heights along transverse arcs and their isotopies.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.Surface.MeasuredFoliation.Heights
import Mathlib.Analysis.Convex.Contractible

/-!
# Heights along transverse arcs

Let the imaginary parts of the charts of a singular foliation be determined up to signs and
constants. Then they continue to one function along an isotopy of transverse arcs whose ends stay in
their leaves.

## Main definitions and results

* `Surface.SingularFoliation.HasHeights`: the condition on the charts.
* `Surface.SingularFoliation.HasHeights.exists_continuousMap`: the function along an isotopy.
-/

open Filter Set Topology
open scoped unitInterval

namespace Surface

/-- An isometry of the line that fixes two points is the identity. -/
theorem isometryEquiv_eq_one {g : ℝ ≃ᵢ ℝ} {u v : ℝ} (huv : u ≠ v) (hu : g u = u) (hv : g v = v) :
    g = 1 := by
  refine IsometryEquiv.ext fun z => ?_
  have key : ∀ w, g w = w → (g z - z) * (g z + z - 2 * w) = 0 := fun w hw => by
    have h := g.isometry.dist_eq z w
    rw [hw, Real.dist_eq, Real.dist_eq, abs_eq_abs] at h
    rcases h with h | h
    · rw [sub_left_inj.1 h]
      simp
    · rw [show g z + z - 2 * w = 0 by linarith, mul_zero]
  by_contra hne
  have h0 : g z - z ≠ 0 := sub_ne_zero.2 hne
  have h1 := (mul_eq_zero.1 (key u hu)).resolve_left h0
  have h2 := (mul_eq_zero.1 (key v hv)).resolve_left h0
  exact huv (by linarith)

/-- Signs and translations are isometries of the line. -/
theorem exists_isometryEquiv_eq (ε : ℤˣ) (c : ℝ) : ∃ g : ℝ ≃ᵢ ℝ, ∀ y, g y = (ε : ℤ) * y + c := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨IsometryEquiv.addRight c, fun y => by simp⟩
  · exact ⟨(IsometryEquiv.neg ℝ).trans (IsometryEquiv.addRight c), fun y => by simp⟩

/-- The isometries of the line act on it. -/
abbrev lineAction : MulAction (ℝ ≃ᵢ ℝ) ℝ where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] lineAction

namespace SingularFoliation

variable {S : Type*} [TopologicalSpace S] {F : SingularFoliation S}

variable (F) in
/-- The imaginary parts of the charts are heights: any two differ by an isometry of the line, and
near a singular point all agree up to signs and constants with one function that vanishes there. -/
structure HasHeights : Prop where
  compatible : ∀ e ∈ F.charts, ∀ e' ∈ F.charts, ∀ x ∈ e.source ∩ e'.source,
    ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ w in 𝓝 x, (e' w).im = g (e w).im
  exists_abs_eq : ∀ q ∈ F.singular, ∃ A : S → ℝ, A q = 0 ∧ ∀ᶠ w in 𝓝 q, ContinuousAt A w ∧
    (w ∈ F.singular → w = q) ∧ ∀ e ∈ F.charts, w ∈ e.source → ∃ a, ∀ᶠ z in 𝓝 w, |(e z).im - a| = A z

/-- A function that agrees with the imaginary part of a chart up to signs and a constant does so up
to an isometry where it does not vanish. -/
theorem exists_isometryEquiv {v A : S → ℝ} {w : S} {a : ℝ} (hv : ContinuousAt v w)
    (h : ∀ᶠ z in 𝓝 w, |v z - a| = A z) (hA : A w ≠ 0) :
    ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ z in 𝓝 w, A z = g (v z) := by
  rw [← h.self_of_nhds, abs_ne_zero] at hA
  rcases hA.lt_or_gt with h0 | h0
  · obtain ⟨g, hg⟩ := exists_isometryEquiv_eq (-1) a
    refine ⟨g, ?_⟩
    filter_upwards [h, hv.eventually_lt_const (sub_neg.1 h0)] with z hz hz0
    rw [← hz, abs_of_neg (sub_neg.2 hz0), hg]
    push_cast
    ring
  · obtain ⟨g, hg⟩ := exists_isometryEquiv_eq 1 (-a)
    refine ⟨g, ?_⟩
    filter_upwards [h, hv.eventually_const_lt (sub_pos.1 h0)] with z hz hz0
    rw [← hz, abs_of_pos (sub_pos.2 hz0), hg]
    push_cast
    ring

/-- On a transverse arc that ends in a singular point the function that vanishes there is injective
near the end. -/
theorem IsTransverseArc.injOn_of_end {γ : C(I, S)} (hγ : F.IsTransverseArc γ) {s₀ : I}
    (h01 : s₀ = 0 ∨ s₀ = 1) {A : S → ℝ} (hA : A (γ s₀) = 0) {a b : I} (hs₀ : s₀ ∈ Icc a b)
    (hab : ∀ s ∈ Icc a b, ContinuousAt A (γ s) ∧ (γ s ∈ F.singular → γ s = γ s₀) ∧
      ∀ e ∈ F.charts, γ s ∈ e.source → ∃ c, ∀ᶠ z in 𝓝 (γ s), |(e z).im - c| = A z) :
    InjOn (A ∘ γ) (Icc a b) := by
  have hend : ∀ {x y t : I}, x < t → t < y → t ≠ s₀ := by
    rintro x y t h1 h2 rfl
    rcases h01 with rfl | rfl
    · exact h1.not_ge unitInterval.nonneg'
    · exact h2.not_ge unitInterval.le_one'
  have hcont : ContinuousOn (A ∘ γ) (Icc a b) := fun s hs =>
    ((hab s hs).1.comp γ.continuous.continuousAt).continuousWithinAt
  have hreg : ∀ s ∈ Icc a b, s ≠ s₀ → ∃ e ∈ F.charts, γ s ∈ e.source := fun s hs hss =>
    F.exists_chart _ fun h => hss (hγ.1 ((hab s hs).2.1 h))
  have hinj : ∀ s ∈ Icc a b, A (γ s) ≠ 0 → ∃ U ∈ 𝓝 s, InjOn (A ∘ γ) U := fun s hs h0 => by
    obtain ⟨e, he, hse⟩ := hreg s hs fun h => h0 (h ▸ hA)
    obtain ⟨c, hc⟩ := (hab s hs).2.2 e he hse
    obtain ⟨g, hg⟩ := exists_isometryEquiv
      (Complex.continuous_im.continuousAt.comp (e.continuousAt hse)) hc h0
    obtain ⟨U, hU, hi⟩ := hγ.exists_injOn (hasLevels_im he hse)
    exact ⟨U ∩ {t | A (γ t) = g (e (γ t)).im},
      inter_mem hU (γ.continuous.continuousAt.eventually hg), fun t ht t' ht' h =>
        hi ht.1 ht'.1 (g.injective (ht.2.symm.trans (h.trans ht'.2)))⟩
  have hne : ∀ s ∈ Icc a b, s ≠ s₀ → A (γ s) ≠ 0 := fun s hs hss h0 => by
    have hsub : uIcc s₀ s ⊆ Icc a b := uIcc_subset_Icc hs₀ hs
    obtain ⟨c, hc, hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc (hcont.mono hsub)
    by_cases hc0 : A (γ c) = 0
    · obtain ⟨t, ht⟩ := exists_between (inf_lt_sup.2 (Ne.symm hss))
      have ht' : uIcc s₀ s ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      obtain ⟨e, he, hte⟩ := hreg t (hsub (mem_of_mem_nhds ht')) (hend ht.1 ht.2)
      obtain ⟨d, hd⟩ := (hab t (hsub (mem_of_mem_nhds ht'))).2.2 e he hte
      obtain ⟨U, hU, hi⟩ := hγ.exists_injOn (hasLevels_im he hte)
      have hev : ∀ᶠ s' in 𝓝 t, s' ∈ U ∧ (e (γ s')).im = d := by
        filter_upwards [hU, ht', γ.continuous.continuousAt.eventually hd] with s' h1 h2 h3
        have h4 : A (γ s') ≤ A (γ c) := hmax h2
        have h5 : |(e (γ s')).im - d| ≤ 0 := by linarith
        exact ⟨h1, sub_eq_zero.1 (abs_nonpos_iff.1 h5)⟩
      obtain ⟨s', h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {t}ᶜ ∈ 𝓝[≠] t)).exists
      exact h2 (hi h1.1 hev.self_of_nhds.1 (h1.2.trans hev.self_of_nhds.2.symm))
    · have hc' : c ∈ Ioo (s₀ ⊓ s) (s₀ ⊔ s) := by
        refine ⟨hc.1.lt_of_ne fun h => hc0 ?_, hc.2.lt_of_ne fun h => hc0 ?_⟩
        · rcases min_choice s₀ s with h' | h' <;> simp [← h, h', hA, h0]
        · rcases max_choice s₀ s with h' | h' <;> simp [h, h', hA, h0]
      obtain ⟨U, hU, hi⟩ := hinj c (hsub hc) hc0
      have hcn : uIcc s₀ s ∈ 𝓝 c := Icc_mem_nhds hc'.1 hc'.2
      exact unitInterval.not_isLocalExtr_of_injOn (unitInterval.nonneg'.trans_lt hc'.1)
        (hc'.2.trans_le unitInterval.le_one') (inter_mem hU hcn)
        (hcont.mono (inter_subset_right.trans hsub)) (hi.mono inter_subset_left)
        (.inr (hmax.isLocalMax hcn))
  have key : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s < s' → A (γ s) ≠ A (γ s') := fun s hs s' hs' h =>
    unitInterval.ne_of_injOn_nhds h (hcont.mono (Icc_subset_Icc hs.1 hs'.2)) fun t ht =>
      hinj t ⟨hs.1.trans ht.1.le, ht.2.le.trans hs'.2⟩
        (hne t ⟨hs.1.trans ht.1.le, ht.2.le.trans hs'.2⟩ (hend ht.1 ht.2))
  intro s hs s' hs' h
  rcases lt_trichotomy s s' with h' | h' | h'
  · exact (key s hs s' hs' h' h).elim
  · exact h'
  · exact (key s' hs' s hs h' h.symm).elim

/-- **Heights along an isotopy.** Along an isotopy of transverse arcs with ends that stay in a leaf
or in a singular point the imaginary parts of the charts continue to one function. It is injective
on every arc and constant on the ends. -/
theorem HasHeights.exists_continuousMap (hF : F.HasHeights) (H : C(I × I, S))
    (hH : ∀ t, F.IsTransverseArc (H.curry t)) (h0 : F.IsInLeaf fun t => H (t, 0))
    (h1 : F.IsInLeaf fun t => H (t, 1)) :
    ∃ Θ : C(I × I, ℝ), (∀ t, Function.Injective fun s => Θ (t, s)) ∧
      (∀ t, Θ (t, 0) = Θ (0, 0)) ∧ (∀ t, Θ (t, 1) = Θ (0, 1)) ∧
      ∀ e ∈ F.charts, ∀ x, H x ∈ e.source →
        ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ y in 𝓝 x, Θ y = g (e (H y)).im := by
  have hdisj : ∀ {e : OpenPartialHomeomorph S ℂ} {x : S}, e ∈ F.charts → x ∈ e.source →
      x ∉ F.singular := fun he hx => disjoint_left.1 (F.disjoint_singular _ he) hx
  -- only ends lie in singular points, and they stay there
  have hend : ∀ b : I × I, H b ∈ F.singular → (b.2 = 0 ∨ b.2 = 1) ∧ ∀ t, H (t, b.2) = H b := by
    rintro ⟨t, s⟩ hb
    have hs : s = 0 ∨ s = 1 := ((hH t).2 s).elim And.right
      fun ⟨e, he, hs, _⟩ => (hdisj he hs hb).elim
    have hleaf : F.IsInLeaf fun t => H (t, s) := by rcases hs with rfl | rfl <;> assumption
    refine ⟨hs, ?_⟩
    rcases hleaf with ⟨q, -, hq⟩ | h
    · exact fun t' => (hq t').trans (hq t).symm
    · obtain ⟨e, he, hs, -⟩ := h t
      exact (hdisj he hs hb).elim
  choose A hA0 hA using hF.exists_abs_eq
  have hbox : ∀ b : {b : I × I // H b ∈ F.singular}, ∃ (T : Set I) (a c : I), IsOpen T ∧
      b.1.1 ∈ T ∧ b.1.2 ∈ Icc a c ∧ Icc a c ∈ 𝓝 b.1.2 ∧ ∀ t ∈ T, ∀ s ∈ Icc a c,
        ContinuousAt (A _ b.2) (H (t, s)) ∧ (H (t, s) ∈ F.singular → H (t, s) = H b.1) ∧
          ∀ e ∈ F.charts, H (t, s) ∈ e.source →
            ∃ c, ∀ᶠ z in 𝓝 (H (t, s)), |(e z).im - c| = A _ b.2 z := fun b => by
    obtain ⟨T, hT, J, hJ, hTJ⟩ := mem_nhds_prod_iff.1
      (H.continuous.continuousAt.preimage_mem_nhds (hA _ b.2))
    obtain ⟨T', hT', hTo, hbT⟩ := mem_nhds_iff.1 hT
    obtain ⟨a, c, hac, hJ', hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hJ
    exact ⟨T', a, c, hTo, hbT, hac, hJ', fun t ht s hs => hTJ (mk_mem_prod (hT' ht) (hsub hs))⟩
  choose T a c hTo hbT hac hJ hbox using hbox
  let U : F.charts ⊕ {b : I × I // H b ∈ F.singular} → Set (I × I) :=
    Sum.elim (fun e => H ⁻¹' e.1.source) fun b => T b ×ˢ interior (Icc (a b) (c b))
  let f : F.charts ⊕ {b : I × I // H b ∈ F.singular} → I × I → ℝ :=
    Sum.elim (fun e y => (e.1 (H y)).im) fun b y => A _ b.2 (H y)
  have hU : ∀ i, IsOpen (U i) := fun i => by
    rcases i with e | b
    · exact e.1.open_source.preimage H.continuous
    · exact (hTo b).prod isOpen_interior
  have hcov : ∀ x, ∃ i, x ∈ U i := fun x => by
    by_cases hx : H x ∈ F.singular
    · exact ⟨.inr ⟨x, hx⟩, hbT ⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hJ ⟨x, hx⟩)⟩
    · obtain ⟨e, he, hxe⟩ := F.exists_chart _ hx
      exact ⟨.inl ⟨e, he⟩, hxe⟩
  have hInj : ∀ b, ∀ t ∈ T b, InjOn (fun s => A _ b.2 (H (t, s))) (Icc (a b) (c b)) :=
    fun b t ht => (hH t).injOn_of_end (hend _ b.2).1 (A := A _ b.2)
      (by rw [ContinuousMap.curry_apply, (hend _ b.2).2 t, hA0]) (hac b) fun s hs =>
        ⟨(hbox b t ht s hs).1, fun h => ((hbox b t ht s hs).2.1 h).trans ((hend _ b.2).2 t).symm,
          (hbox b t ht s hs).2.2⟩
  have hinj : ∀ i, ∀ x ∈ U i, ∃ V ∈ 𝓝 x.2, InjOn (fun s => f i (x.1, s)) V := fun i x hx => by
    rcases i with e | b
    · exact (hH x.1).exists_injOn (hasLevels_im e.2 hx)
    · exact ⟨_, mem_interior_iff_mem_nhds.1 hx.2, hInj b x.1 hx.1⟩
  have hcont : ∀ i, ∀ x ∈ U i, ContinuousAt (f i) x := fun i x hx => by
    rcases i with e | b
    · exact Complex.continuous_im.continuousAt.comp
        ((e.1.continuousAt hx).comp H.continuous.continuousAt)
    · exact (hbox b x.1 hx.1 x.2 (interior_subset hx.2)).1.comp H.continuous.continuousAt
  have hloc : ∀ i, ∀ x ∈ U i, ∀ e ∈ F.charts, H x ∈ e.source →
      ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ y in 𝓝 x, f i y = g (e (H y)).im := fun i x hx e he hxe => by
    suffices h : ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ w in 𝓝 (H x), (Sum.elim (fun e w => (e.1 w).im)
        (fun b w => A _ b.2 w) i : S → ℝ) w = g (e w).im by
      obtain ⟨g, hg⟩ := h
      refine ⟨g, ?_⟩
      filter_upwards [H.continuous.continuousAt.eventually hg] with y hy
      rcases i with e | b <;> exact hy
    rcases i with e' | b
    · exact hF.compatible e he e' e'.2 _ ⟨hxe, hx⟩
    · obtain ⟨d, hd⟩ := (hbox b x.1 hx.1 x.2 (interior_subset hx.2)).2.2 e he hxe
      refine exists_isometryEquiv (Complex.continuous_im.continuousAt.comp (e.continuousAt hxe)) hd
        fun h => hdisj he hxe ?_
      have h' := hInj b x.1 hx.1 (interior_subset hx.2) (hac b)
        (h.trans (by simp only [(hend _ b.2).2 x.1, hA0]))
      rw [show x = (x.1, b.1.2) from Prod.ext rfl h', (hend _ b.2).2]
      exact b.2
  have hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ y in 𝓝 x, f j y = g • f i y := by
    rintro i j x ⟨hi, hj⟩
    by_cases hx : H x ∈ F.singular
    · obtain e | b := i
      · exact (hdisj e.2 hi hx).elim
      obtain e | b' := j
      · exact (hdisj e.2 hj hx).elim
      have hb := (hbox b x.1 hi.1 x.2 (interior_subset hi.2)).2.1 hx
      have hb' := (hbox b' x.1 hj.1 x.2 (interior_subset hj.2)).2.1 hx
      have key : ∀ q q' (hq : q ∈ F.singular) (hq' : q' ∈ F.singular), q = q' →
          A q hq = A q' hq' := by
        rintro q _ hq hq' rfl
        rfl
      exact ⟨1, .of_forall fun y => congrFun (key _ _ b'.2 b.2 (hb'.symm.trans hb)) (H y)⟩
    · obtain ⟨e, he, hxe⟩ := F.exists_chart _ hx
      obtain ⟨g, hg⟩ := hloc i x hi e he hxe
      obtain ⟨g', hg'⟩ := hloc j x hj e he hxe
      refine ⟨g' * g⁻¹, ?_⟩
      filter_upwards [hg, hg'] with y hy hy'
      rw [hy, hy', mul_smul]
      exact congrArg g' (g.symm_apply_apply _).symm
  have hrigid : ∀ i, ∀ x ∈ U i, ∀ g : ℝ ≃ᵢ ℝ, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1 :=
    fun i x hx g hg => by
      obtain ⟨V, hV, hi⟩ := hinj i x hx
      have hg' : ∀ᶠ s in 𝓝 x.2, s ∈ V ∧ g (f i (x.1, s)) = f i (x.1, s) :=
        .and hV ((Continuous.prodMk_right x.1).continuousAt.eventually hg)
      obtain ⟨s, h1, h2⟩ := ((hg'.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {x.2}ᶜ ∈ 𝓝[≠] x.2)).exists
      exact isometryEquiv_eq_one (fun h => h2 (hi h1.1 hg'.self_of_nhds.1 h)) h1.2
        hg'.self_of_nhds.2
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨Θ, hΘ⟩ := exists_forall_eventually_eq_smul hU hcov hcompat hrigid
  have hΘc : Continuous Θ := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨i, hi⟩ := hcov x
    obtain ⟨g, hg⟩ := hΘ i x hi
    exact (g.continuous.continuousAt.comp (hcont i x hi)).congr (hg.mono fun y hy => hy.symm)
  have hend' : ∀ s, F.IsInLeaf (fun t => H (t, s)) → ∀ t, Θ (t, s) = Θ (0, s) := fun s hs t => by
    have h : IsLocallyConstant fun t => Θ (t, s) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
        have hs' : Tendsto (fun t => (t, s)) (𝓝 t) (𝓝 (t, s)) :=
          (Continuous.prodMk_left s).continuousAt
        rcases hs with ⟨q, hq, h⟩ | h
        · have hb : H (t, s) ∈ F.singular := Set.mem_of_eq_of_mem (h t) hq
          obtain ⟨g, hg⟩ := hΘ (.inr ⟨(t, s), hb⟩) (t, s)
            ⟨hbT ⟨_, hb⟩, mem_interior_iff_mem_nhds.2 (hJ ⟨_, hb⟩)⟩
          filter_upwards [hs'.eventually hg] with t' ht'
          rw [ht', hg.self_of_nhds]
          exact congrArg (fun w => g (A _ hb w)) ((h t').trans (h t).symm)
        · obtain ⟨e, he, hte, hev⟩ := h t
          obtain ⟨g, hg⟩ := hΘ (.inl ⟨e, he⟩) (t, s) hte
          filter_upwards [hev, hs'.eventually hg] with t' h1 h2
          rw [h2, hg.self_of_nhds]
          exact congrArg g h1
    exact h.apply_eq_of_preconnectedSpace t 0
  refine ⟨⟨Θ, hΘc⟩, fun t => ?_, hend' 0 h0, hend' 1 h1, fun e he x hx => hΘ (.inl ⟨e, he⟩) x hx⟩
  refine unitInterval.injective_of_injOn_nhds (hΘc.comp (Continuous.prodMk_right t)) fun s => ?_
  obtain ⟨i, hi⟩ := hcov (t, s)
  obtain ⟨g, hg⟩ := hΘ i _ hi
  obtain ⟨V, hV, hVi⟩ := hinj i _ hi
  exact ⟨V ∩ {s | Θ (t, s) = g (f i (t, s))}, inter_mem hV
    ((Continuous.prodMk_right t).continuousAt.eventually hg), fun s hs s' hs' h =>
      hVi hs.1 hs'.1 (g.injective (hs.2.symm.trans (h.trans hs'.2)))⟩

end SingularFoliation

end Surface
