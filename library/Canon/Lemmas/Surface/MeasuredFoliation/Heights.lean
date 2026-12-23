/-
Measured foliations are given near a regular point by the height of a function.
-/
import Canon.Lemmas.Surface.MeasuredFoliation.Basic
import Canon.Lemmas.Surface.MeasuredFoliation.Interval
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Heights of a measured foliation

Near a regular point the leaves of a measured foliation are the level sets of a function, and the
measure of a transverse arc is the difference of the values of this function at its ends. The
function is unique up to its sign and a constant.

## Main results

* `Surface.MeasuredFoliation.IsHeight.exists_eq`: uniqueness.
* `Surface.MeasuredFoliation.exists_isHeight`: existence.
-/

open Set Filter MeasureTheory
open scoped Topology unitInterval

noncomputable section

/-- Injective continuous functions of an interval with the same distances between their values
differ by a sign and a constant. -/
theorem exists_eq_mul_add_of_abs_sub_eq {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hfi : InjOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hgi : InjOn g (Icc a b))
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → |f t - f s| = |g t - g s|) :
    ∃ (ε : ℤˣ) (d : ℝ), ∀ t ∈ Icc a b, g t = (ε : ℤ) * f t + d := by
  have key : ∃ ε : ℤˣ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → g t - g s = (ε : ℤ) * (f t - f s) := by
    rcases hf.strictMonoOn_of_injOn_Icc' hab hfi with hf | hf <;>
      rcases hg.strictMonoOn_of_injOn_Icc' hab hgi with hg | hg
    · refine ⟨1, fun s hs t ht hst => ?_⟩
      have e := h s hs t ht hst
      rw [abs_of_pos (sub_pos.2 (hf hs ht hst)), abs_of_pos (sub_pos.2 (hg hs ht hst))] at e
      simp [e]
    · refine ⟨-1, fun s hs t ht hst => ?_⟩
      have e := h s hs t ht hst
      rw [abs_of_pos (sub_pos.2 (hf hs ht hst)), abs_of_neg (sub_neg.2 (hg hs ht hst))] at e
      push_cast
      linarith
    · refine ⟨-1, fun s hs t ht hst => ?_⟩
      have e := h s hs t ht hst
      rw [abs_of_neg (sub_neg.2 (hf hs ht hst)), abs_of_pos (sub_pos.2 (hg hs ht hst))] at e
      push_cast
      linarith
    · refine ⟨1, fun s hs t ht hst => ?_⟩
      have e := h s hs t ht hst
      rw [abs_of_neg (sub_neg.2 (hf hs ht hst)), abs_of_neg (sub_neg.2 (hg hs ht hst))] at e
      push_cast
      linarith
  obtain ⟨ε, hε⟩ := key
  refine ⟨ε, g a - (ε : ℤ) * f a, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | hat
  · ring
  · linarith [hε a (left_mem_Icc.2 hab) t ht hat, mul_sub (((ε : ℤ) : ℝ)) (f t) (f a)]

namespace Surface

/-- The imaginary part of a square root. -/
theorem abs_im_eq_sqrt {z W : ℂ} (h : z ^ 2 = W) : |z.im| = √((‖W‖ - W.re) / 2) := by
  rw [← h, norm_pow, Complex.sq_norm, Complex.normSq_apply, pow_two, Complex.mul_re,
    ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

/-! ### Functions with the same level sets -/

namespace SameLevels

variable {X : Type*} [TopologicalSpace X] {u v w : X → ℝ} {x : X}

theorem symm (h : SameLevels u v x) : SameLevels v u x :=
  h.mono fun _ => Iff.symm

theorem trans (h : SameLevels u v x) (h' : SameLevels v w x) : SameLevels u w x := by
  filter_upwards [h, h'] with p hp hp' using hp.trans hp'

/-- Functions with the same level sets near a point have them near all points nearby. -/
theorem eventually (h : SameLevels u v x) : ∀ᶠ y in 𝓝 x, SameLevels u v y := by
  have h' : ∀ᶠ p in 𝓝 (x, x), ∀ᶠ q in 𝓝 p, u q.1 = u q.2 ↔ v q.1 = v q.2 :=
    eventually_eventually_nhds.2 (by rwa [nhds_prod_eq])
  have hd : Tendsto (fun y : X => (y, y)) (𝓝 x) (𝓝 (x, x)) :=
    (continuous_id.prodMk continuous_id).continuousAt
  filter_upwards [hd.eventually h'] with y hy
  rwa [nhds_prod_eq] at hy

/-- Functions with the same level sets, composed with a continuous map. -/
theorem comp {Z : Type*} [TopologicalSpace Z] {f : Z → X} {z : Z} (h : SameLevels u v (f z))
    (hf : ContinuousAt f z) : SameLevels (u ∘ f) (v ∘ f) z :=
  (hf.tendsto.prodMap hf.tendsto).eventually h

theorem exists_mem_nhds (h : SameLevels u v x) :
    ∃ U ∈ 𝓝 x, ∀ p ∈ U, ∀ q ∈ U, u p = u q ↔ v p = v q :=
  eventually_prod_self_iff.1 h

end SameLevels

variable {S : Type*} [TopologicalSpace S]

/-! ### Transverse arcs and functions with the leaves as level sets -/

namespace SingularFoliation

variable {F : SingularFoliation S} {Y : S → ℝ} {x : S}

/-- A function with the leaves as level sets near `x` has them near all points nearby. -/
theorem HasLevels.eventually (h : F.HasLevels Y x) : ∀ᶠ y in 𝓝 x, F.HasLevels Y y := by
  obtain ⟨e, he, hx⟩ := F.exists_chart x h.1
  filter_upwards [e.open_source.mem_nhds hx, (h.2 e he hx).eventually] with y hy hY
  exact ⟨fun hs => (F.disjoint_singular e he).le_bot ⟨hy, hs⟩, fun e' he' hy' =>
    (F.sameLevels e' he' e he y ⟨hy', hy⟩).trans hY⟩

/-- To have the leaves as level sets it is enough to have them in one chart. -/
theorem hasLevels_of_sameLevels {e : OpenPartialHomeomorph S ℂ} (he : e ∈ F.charts)
    (hx : x ∈ e.source) (h : SameLevels (fun w => (e w).im) Y x) : F.HasLevels Y x :=
  ⟨fun hs => (F.disjoint_singular e he).le_bot ⟨hx, hs⟩, fun e' he' hx' =>
    (F.sameLevels e' he' e he x ⟨hx', hx⟩).trans h⟩

/-- The leaves in a chart are the level sets of its imaginary part. -/
theorem hasLevels_im {e : OpenPartialHomeomorph S ℂ} (he : e ∈ F.charts) (hx : x ∈ e.source) :
    F.HasLevels (fun w => (e w).im) x :=
  hasLevels_of_sameLevels he hx (.of_forall fun _ => Iff.rfl)

/-- Two functions with the leaves as level sets have the same level sets. -/
theorem HasLevels.sameLevels {Y' : S → ℝ} (h : F.HasLevels Y x) (h' : F.HasLevels Y' x) :
    SameLevels Y Y' x := by
  obtain ⟨e, he, hx⟩ := F.exists_chart x h.1
  exact (h.2 e he hx).symm.trans (h'.2 e he hx)

/-- An arc on which a function with the leaves as level sets is injective is transverse. -/
theorem isTransverseArc_of_injective {γ : C(I, S)} (h : ∀ t, F.HasLevels Y (γ t))
    (hi : Function.Injective (Y ∘ γ)) : F.IsTransverseArc γ := by
  refine ⟨hi.of_comp, fun t => ?_⟩
  obtain ⟨e, he, hx⟩ := F.exists_chart (γ t) (h t).1
  obtain ⟨U, hU, hUi⟩ := ((h t).2 e he hx).exists_mem_nhds
  exact .inr ⟨e, he, hx, γ ⁻¹' U, γ.continuous.continuousAt.preimage_mem_nhds hU,
    fun s hs s' hs' hss => hi ((hUi _ hs _ hs').1 hss)⟩

/-- A function with the leaves as level sets is injective on a transverse arc near each point. -/
theorem IsTransverseArc.exists_injOn {γ : C(I, S)} (hγ : F.IsTransverseArc γ) {t : I}
    (h : F.HasLevels Y (γ t)) : ∃ U ∈ 𝓝 t, InjOn (Y ∘ γ) U := by
  obtain ⟨e, he, hx, U, hU, hUi⟩ := (hγ.2 t).resolve_left fun hs => h.1 hs.1
  obtain ⟨V, hV, hVi⟩ := (h.2 e he hx).exists_mem_nhds
  exact ⟨U ∩ γ ⁻¹' V, inter_mem hU (γ.continuous.continuousAt.preimage_mem_nhds hV),
    fun s hs s' hs' hss => hUi hs.1 hs'.1 ((hVi _ hs.2 _ hs'.2).2 hss)⟩

/-- A continuous function with the leaves as level sets is injective on transverse arcs. -/
theorem IsTransverseArc.injective_comp {γ : C(I, S)} (hγ : F.IsTransverseArc γ)
    (h : ∀ t, F.HasLevels Y (γ t)) (hY : Continuous (Y ∘ γ)) : Function.Injective (Y ∘ γ) :=
  unitInterval.injective_of_injOn_nhds hY fun t => hγ.exists_injOn (h t)

/-- A part of a transverse arc is transverse. -/
theorem IsTransverseArc.comp {γ : C(I, S)} (hγ : F.IsTransverseArc γ) {τ : C(I, I)}
    (hτ : Function.Injective τ) : F.IsTransverseArc (γ.comp τ) := by
  refine ⟨hγ.1.comp hτ, fun t => (hγ.2 (τ t)).imp (And.imp_right fun h => ?_) ?_⟩
  · by_contra ht
    rw [not_or] at ht
    have h0 : 0 < t := unitInterval.nonneg'.lt_of_ne' ht.1
    have h1 : t < 1 := unitInterval.le_one'.lt_of_ne ht.2
    rcases τ.continuous.strictMono_of_inj hτ with hm | hm <;> rcases h with h | h
    · exact (hm h0).not_ge (h.le.trans unitInterval.nonneg')
    · exact (hm h1).not_ge (unitInterval.le_one'.trans h.ge)
    · exact (hm h1).not_ge (h.le.trans unitInterval.nonneg')
    · exact (hm h0).not_ge (unitInterval.le_one'.trans h.ge)
  · rintro ⟨e, he, ht, U, hU, hi⟩
    exact ⟨e, he, ht, τ ⁻¹' U, τ.continuous.continuousAt.preimage_mem_nhds hU,
      fun s hs s' hs' h => hτ (hi hs hs' h)⟩

/-- A homeomorphism that maps leaves to leaves maps transverse arcs to transverse arcs. -/
theorem IsTransverseArc.map {F' : SingularFoliation S} {γ : C(I, S)} (hγ : F.IsTransverseArc γ)
    {φ : S ≃ₜ S} (hφ : φ '' F.singular = F'.singular) (h : ∀ e ∈ F.charts, ∀ e' ∈ F'.charts,
      ∀ x ∈ e.source, φ x ∈ e'.source → SameLevels (fun w => (e w).im) (fun w => (e' (φ w)).im) x) :
    F'.IsTransverseArc ((φ : C(S, S)).comp γ) := by
  have hsing : ∀ x, φ x ∈ F'.singular ↔ x ∈ F.singular := fun x => by
    rw [← hφ, φ.injective.mem_set_image]
  refine ⟨φ.injective.comp hγ.1, fun t => or_iff_not_imp_left.2 fun ht => ?_⟩
  have hs : γ t ∉ F.singular := fun hs => ht ⟨(hsing _).2 hs, ((hγ.2 t).resolve_right
    fun ⟨e, he, hte, _⟩ => disjoint_left.1 (F.disjoint_singular e he) hte hs).2⟩
  obtain ⟨e, he, hte⟩ := F.exists_chart _ hs
  obtain ⟨e', he', hte'⟩ := F'.exists_chart (φ (γ t)) fun hs' => hs ((hsing _).1 hs')
  exact ⟨e', he', hte', hγ.exists_injOn (hasLevels_of_sameLevels he hte (h e he e' he' _ hte hte'))⟩

end SingularFoliation

namespace MeasuredFoliation

variable {P : Set S} {F : MeasuredFoliation P}
  {Y Y' : S → ℝ} {x : S}

/-- The function `Y` is a height of the measured foliation near `x`: its level sets are the leaves,
and the measure of a transverse arc near `x` is the difference of its values at the ends. -/
structure IsHeight (F : MeasuredFoliation P) (Y : S → ℝ) (x : S) : Prop where
  hasLevels : F.HasLevels Y x
  continuousAt : ∀ᶠ w in 𝓝 x, ContinuousAt Y w
  measure_eq : ∃ U ∈ 𝓝 x, ∀ γ, F.IsTransverseArc γ → range γ ⊆ U →
    F.measure γ univ = ENNReal.ofReal |Y (γ 1) - Y (γ 0)|

/-- A height near `x` is a height near all points nearby. -/
theorem IsHeight.eventually (h : F.IsHeight Y x) : ∀ᶠ y in 𝓝 x, F.IsHeight Y y := by
  obtain ⟨U, hU, hγ⟩ := h.measure_eq
  filter_upwards [h.hasLevels.eventually, eventually_eventually_nhds.2 h.continuousAt,
    eventually_mem_nhds_iff.2 hU] with y h1 h2 h3
  exact ⟨h1, h2, U, h3, hγ⟩

/-- A function that differs from a height by a sign and a constant is a height. -/
theorem IsHeight.congr (h : F.IsHeight Y x) {ε : ℤˣ} {d : ℝ}
    (h' : ∀ᶠ w in 𝓝 x, Y' w = (ε : ℤ) * Y w + d) : F.IsHeight Y' x := by
  have hε : |((ε : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hε0 : ((ε : ℤ) : ℝ) ≠ 0 := fun h => by simp [h] at hε
  obtain ⟨U, hU, hγ⟩ := h.measure_eq
  refine ⟨⟨h.hasLevels.1, fun e he hx => (h.hasLevels.2 e he hx).trans ?_⟩, ?_, _, inter_mem hU h',
    fun γ h1 h2 => ?_⟩
  · filter_upwards [Eventually.prod_mk h' h'] with p hp
    rw [hp.1, hp.2, add_left_inj, mul_right_inj' hε0]
  · filter_upwards [h.continuousAt, eventually_eventually_nhds.2 h'] with w h1 h2
    exact ((continuousAt_const.mul h1).add continuousAt_const).congr (h2.mono fun _ => Eq.symm)
  · have h3 : ∀ t, γ t ∈ _ := fun t => h2 (mem_range_self t)
    rw [hγ γ h1 (h2.trans inter_subset_left), (h3 1).2, (h3 0).2, add_sub_add_right_eq_sub,
      ← mul_sub, abs_mul, hε, one_mul]

/-- **Heights are unique** up to the sign and a constant. -/
theorem IsHeight.exists_eq (h : F.IsHeight Y x) (h' : F.IsHeight Y' x) :
    ∃ (ε : ℤˣ) (d : ℝ), ∀ᶠ w in 𝓝 x, Y' w = (ε : ℤ) * Y w + d := by
  obtain ⟨e, he, hx⟩ := F.exists_chart x h.hasLevels.1
  obtain ⟨U, hU, hUm⟩ := h.measure_eq
  obtain ⟨U', hU', hUm'⟩ := h'.measure_eq
  obtain ⟨V, hV, hVi⟩ := (h.hasLevels.2 e he hx).exists_mem_nhds
  obtain ⟨V', hV', hVi'⟩ := (h'.hasLevels.2 e he hx).exists_mem_nhds
  -- a disc in the chart where everything holds
  have hN : ∀ᶠ w in 𝓝 x, (ContinuousAt Y w ∧ ContinuousAt Y' w) ∧ (w ∈ U ∧ w ∈ U') ∧
      w ∈ V ∧ w ∈ V' := by
    filter_upwards [h.continuousAt, h'.continuousAt, hU, hU', hV, hV'] with w h1 h2 h3 h4 h5 h6
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
  obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (e.open_target.mem_nhds (e.map_source hx)) ((e.tendsto_symm hx).eventually hN))
  let v : ℝ → S := fun t => e.symm (e x + t * Complex.I)
  have hz : ∀ t ∈ Icc (-r) r, e x + t * Complex.I ∈ Metric.closedBall (e x) r := fun t ht => by
    simpa [abs_le] using ht
  have hev : ∀ t ∈ Icc (-r) r, e (v t) = e x + t * Complex.I := fun t ht =>
    e.right_inv (hrb (hz t ht)).1
  have hvc : ∀ t ∈ Icc (-r) r, ContinuousAt v t := fun t ht =>
    ContinuousAt.comp (g := e.symm) (e.continuousAt_symm (hrb (hz t ht)).1)
      (f := fun t : ℝ => e x + t * Complex.I) (by fun_prop)
  have hvN : ∀ t ∈ Icc (-r) r, (ContinuousAt Y (v t) ∧ ContinuousAt Y' (v t)) ∧
      (v t ∈ U ∧ v t ∈ U') ∧ v t ∈ V ∧ v t ∈ V' := fun t ht => (hrb (hz t ht)).2
  have him : ∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r, (e (v s)).im = (e (v t)).im → s = t :=
    fun s hs t ht hst => by simpa [hev s hs, hev t ht] using hst
  obtain ⟨ε, d, hεd⟩ := exists_eq_mul_add_of_abs_sub_eq (f := Y ∘ v) (g := Y' ∘ v)
    (show -r ≤ r by linarith)
    (fun t ht => (ContinuousAt.comp (hvN t ht).1.1 (hvc t ht)).continuousWithinAt)
    (fun s hs t ht hst => him s hs t ht ((hVi _ (hvN s hs).2.2.1 _ (hvN t ht).2.2.1).2 hst))
    (fun t ht => (ContinuousAt.comp (hvN t ht).1.2 (hvc t ht)).continuousWithinAt)
    (fun s hs t ht hst => him s hs t ht ((hVi' _ (hvN s hs).2.2.2 _ (hvN t ht).2.2.2).2 hst))
    fun s hs t ht hst => by
      have hI : ∀ u : I, s + u * (t - s) ∈ Icc (-r) r := fun u => by
        constructor <;> nlinarith [u.2.1, u.2.2, hs.1, ht.2]
      let γ : C(I, S) := ⟨fun u => v (s + u * (t - s)), continuous_iff_continuousAt.2 fun u =>
        ContinuousAt.comp (g := v) (hvc _ (hI u)) (f := fun u : I => s + (u : ℝ) * (t - s))
          (by fun_prop)⟩
      have hγ : F.IsTransverseArc γ := by
        have hi : Function.Injective fun u => (e (γ u)).im := fun u u' huu => by
          have := him _ (hI u) _ (hI u') huu
          exact Subtype.ext (mul_right_cancel₀ (sub_pos.2 hst).ne' (add_left_cancel this))
        exact ⟨fun u u' huu => hi (congrArg (fun w => (e w).im) huu), fun u => .inr ⟨e, he,
          e.map_target (hrb (hz _ (hI u))).1, univ, univ_mem, hi.injOn⟩⟩
      have h1 := hUm γ hγ (range_subset_iff.2 fun u => (hvN _ (hI u)).2.1.1)
      rw [hUm' γ hγ (range_subset_iff.2 fun u => (hvN _ (hI u)).2.1.2)] at h1
      have h2 := (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)).1 h1
      simpa [γ] using h2.symm
  refine ⟨ε, d, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx,
    (e.continuousAt hx).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)] with w hw hwr
  have ht : (e w).im - (e x).im ∈ Icc (-r) r := by
    rw [mem_Icc, ← abs_le, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hwr)
  have hwV : e.symm (e w) ∈ V ∧ e.symm (e w) ∈ V' := (hrb hwr).2.2.2
  rw [e.left_inv hw] at hwV
  have hs : (e w).im = (e (v ((e w).im - (e x).im))).im := by simp [hev _ ht]
  have hvt := hvN _ ht
  rw [(hVi _ hwV.1 _ hvt.2.2.1).1 hs, (hVi' _ hwV.2 _ hvt.2.2.2).1 hs]
  exact hεd _ ht

/-- **Heights exist.** If near `x` the leaves are the horizontal lines of a chart `c`, then some
increasing function of the imaginary part of `c` is a height. -/
theorem exists_isHeight {c : OpenPartialHomeomorph S ℂ} (hx : x ∈ c.source)
    (hc : F.HasLevels (fun w => (c w).im) x) :
    ∃ a : ℝ ≃o ℝ, F.IsHeight (fun w => a (c w).im) x := by
  obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (c.open_target.mem_nhds (c.map_source hx))
      ((c.tendsto_symm hx).eventually hc.eventually))
  -- the measure of the heights on a vertical arc
  let A : I → ℝ := fun u => (c x).im - r + 2 * r * u
  have hA : Continuous A := by fun_prop
  have hAi : Function.Injective A := fun u u' h => Subtype.ext
    (mul_left_cancel₀ (by positivity : 2 * r ≠ 0) (add_left_cancel h))
  let p : ℝ → ℂ := fun t => ⟨(c x).re, t⟩
  have hp : Continuous p := by
    have : p = fun t : ℝ => ((c x).re : ℂ) + t * Complex.I := by
      funext t
      apply Complex.ext <;> simp [p]
    rw [this]
    fun_prop
  have hpb : ∀ t, |t - (c x).im| ≤ r → p t ∈ Metric.closedBall (c x) r := fun t ht => by
    rw [mem_closedBall_iff_norm]
    have : p t - c x = ((t - (c x).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [p]
    rwa [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  have hAr : ∀ u, |A u - (c x).im| ≤ r := fun u => by
    rw [abs_le]
    constructor <;> nlinarith [u.2.1, u.2.2]
  let V : C(I, S) := ⟨fun u => c.symm (p (A u)), continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (g := c.symm) (c.continuousAt_symm (hrb (hpb _ (hAr u))).1)
      (f := fun u => p (A u)) (hp.comp hA).continuousAt⟩
  have hcV : ∀ u, c (V u) = p (A u) := fun u => c.right_inv (hrb (hpb _ (hAr u))).1
  have hV : F.IsTransverseArc V := SingularFoliation.isTransverseArc_of_injective
    (Y := fun w => (c w).im) (fun u => (hrb (hpb _ (hAr u))).2) fun u u' h => hAi (by
      simpa [hcV, p] using h)
  let ν : Measure ℝ := (F.measure V).map A
  have hνA : ∀ B, MeasurableSet B → ν B = F.measure V (A ⁻¹' B) := fun B hB =>
    Measure.map_apply hA.measurable hB
  have hfin : IsFiniteMeasure ν := ⟨by
    rw [hνA _ .univ, preimage_univ]
    exact F.measure_lt_top V hV⟩
  have hatom : NullSingletonClass ν := ⟨fun t => by
    rw [hνA _ (measurableSet_singleton t)]
    by_cases ht : ∃ u, A u = t
    · obtain ⟨u, rfl⟩ := ht
      rw [show A ⁻¹' {A u} = {u} from Set.ext fun u' => hAi.eq_iff]
      exact F.measure_singleton V hV u
    · rw [show A ⁻¹' {t} = ∅ from eq_empty_of_forall_notMem fun u hu => ht ⟨u, hu⟩, measure_empty]⟩
  let b : ℝ → ℝ := fun t => ∫ _ in (c x).im..t, (1 : ℝ) ∂ν
  have hb : Continuous b := intervalIntegral.continuous_primitive (fun _ _ => by simp) _
  have hbs : ∀ s t, s ≤ t → ν (Icc s t) = ENNReal.ofReal (b t - b s) := fun s t hst => by
    rw [intervalIntegral.integral_interval_sub_left (by simp) (by simp),
      intervalIntegral.integral_const', Ioc_eq_empty hst.not_gt, measureReal_empty, sub_zero,
      smul_eq_mul, mul_one, ofReal_measureReal, measure_congr Ioc_ae_eq_Icc]
  have hbm : Monotone b := fun s t hst => by
    have : 0 ≤ b t - b s := by
      rw [intervalIntegral.integral_interval_sub_left (by simp) (by simp),
        intervalIntegral.integral_of_le hst]
      exact integral_nonneg fun _ => zero_le_one
    linarith
  have hbu : ∀ s t, ν (uIcc s t) = ENNReal.ofReal |b t - b s| := fun s t => by
    rcases le_total s t with h | h
    · rw [uIcc_of_le h, hbs s t h, abs_of_nonneg (sub_nonneg.2 (hbm h))]
    · rw [uIcc_of_ge h, hbs t s h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hbm h))]
  -- parts of the vertical arc
  have key : ∀ τ : C(I, I), Function.Injective τ → F.IsTransverseArc (V.comp τ) ∧
      F.measure (V.comp τ) univ = ENNReal.ofReal |b (A (τ 1)) - b (A (τ 0))| := fun τ hτ => by
    have hr : range (fun u => A (τ u)) = uIcc (A (τ 0)) (A (τ 1)) :=
      unitInterval.range_eq_uIcc (hA.comp τ.continuous) (hAi.comp hτ)
    refine ⟨SingularFoliation.isTransverseArc_of_injective (Y := fun w => (c w).im)
      (fun u => (hrb (hpb _ (hAr (τ u)))).2) fun u u' h => hτ (hAi (by simpa [hcV, p] using h)), ?_⟩
    rw [F.measure_comp V hV τ hτ univ .univ, image_univ, ← hbu, ← hr, hνA _ (by
      rw [hr]; exact measurableSet_uIcc)]
    congr 1
    ext u
    exact ⟨fun ⟨u', h⟩ => ⟨u', congrArg A h⟩, fun ⟨u', h⟩ => ⟨u', hAi h⟩⟩
  have hτ : ∀ (h : I → ℝ), Continuous h → Function.Injective h → (∀ t, |h t - (c x).im| ≤ r) →
      ∃ τ : C(I, I), Function.Injective τ ∧ ∀ t, A (τ t) = h t := fun h hh hi hr' => by
    have hmem : ∀ t, (h t - (c x).im + r) / (2 * r) ∈ I := fun t => by
      have := abs_le.1 (hr' t)
      exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
    have hAτ : ∀ t, A ⟨_, hmem t⟩ = h t := fun t => by
      simp only [A]
      field_simp
      ring
    exact ⟨⟨fun t => ⟨_, hmem t⟩, by fun_prop⟩, fun s t hst =>
      hi ((hAτ s).symm.trans ((congrArg A hst).trans (hAτ t))), hAτ⟩
  have hpos : ∀ s t, |s - (c x).im| ≤ r → |t - (c x).im| ≤ r → s < t → b s < b t :=
    fun s t hs ht hst => by
      obtain ⟨τ, hτi, hτA⟩ := hτ (fun u => s + u * (t - s)) (by fun_prop)
        (fun u u' h => Subtype.ext (mul_right_cancel₀ (sub_pos.2 hst).ne' (add_left_cancel h)))
        fun u => by
          rw [abs_le] at hs ht ⊢
          constructor <;> nlinarith [u.2.1, u.2.2]
      obtain ⟨h1, h2⟩ := key τ hτi
      have h3 := F.measure_pos _ h1
      rw [h2, hτA, hτA, ENNReal.ofReal_pos, abs_pos] at h3
      refine (hbm hst.le).lt_of_ne fun h => h3 ?_
      simp [h]
  -- the extension to an increasing bijection of the line
  let m : ℝ → ℝ := fun t => max ((c x).im - r) (min t ((c x).im + r))
  have hm : ∀ t, |t - (c x).im| ≤ r → m t = t := fun t ht => by
    rw [abs_le] at ht
    simp only [m]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hmono : StrictMono fun t => b t + (t - m t) := fun s t hst => by
    have h1 := hbm hst.le
    by_cases h : |s - (c x).im| ≤ r ∧ |t - (c x).im| ≤ r
    · simpa [hm _ h.1, hm _ h.2] using hpos s t h.1 h.2 hst
    · have : s - m s < t - m t := by
        simp only [m, max_def, min_def]
        rw [abs_le, abs_le] at h
        split_ifs <;> grind
      show b s + (s - m s) < b t + (t - m t)
      linarith
  have hcont : Continuous fun t => b t + (t - m t) := by fun_prop
  have hsurj : Function.Surjective fun t => b t + (t - m t) := by
    refine hcont.surjective (tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop
      (b ((c x).im) - ((c x).im + r)) tendsto_id)) (tendsto_atBot_mono' _ ?_
        (tendsto_atBot_add_const_right atBot (b ((c x).im) - ((c x).im - r)) tendsto_id))
    · filter_upwards [eventually_ge_atTop ((c x).im)] with t ht
      have h1 := hbm ht
      have h2 : m t ≤ (c x).im + r := max_le (by linarith) (min_le_right _ _)
      simp only [id]
      linarith
    · filter_upwards [eventually_le_atBot ((c x).im)] with t ht
      have h1 := hbm ht
      have h2 : (c x).im - r ≤ m t := le_max_left _ _
      simp only [id]
      linarith
  let a : ℝ ≃o ℝ := hmono.orderIsoOfSurjective _ hsurj
  have ha : ∀ s t, |s - (c x).im| ≤ r → |t - (c x).im| ≤ r → a t - a s = b t - b s :=
    fun s t hs ht => by
      show b t + (t - m t) - (b s + (s - m s)) = _
      rw [hm _ hs, hm _ ht]
      ring
  refine ⟨a, ⟨hc.1, fun e he hxe => (hc.2 e he hxe).mono fun q hq =>
    hq.trans a.injective.eq_iff.symm⟩, ?_, c.source ∩ c ⁻¹' Metric.closedBall (c x) r,
    inter_mem (c.open_source.mem_nhds hx)
      ((c.continuousAt hx).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)), fun γ hγ hγr => ?_⟩
  · filter_upwards [c.open_source.mem_nhds hx] with w hw
    exact a.continuous.continuousAt.comp
      (Complex.continuous_im.continuousAt.comp (c.continuousAt hw))
  -- an arc near `x` moves in the leaves to a part of the vertical arc
  have hγs : ∀ t, γ t ∈ c.source := fun t => (hγr (mem_range_self t)).1
  have hγb : ∀ t, c (γ t) ∈ Metric.closedBall (c x) r := fun t => (hγr (mem_range_self t)).2
  have hγc : Continuous fun t => c (γ t) :=
    c.continuousOn.comp_continuous γ.continuous hγs
  have hh : ∀ t, |(c (γ t)).im - (c x).im| ≤ r := fun t => by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 (hγb t))
  have hlev : ∀ z ∈ Metric.closedBall (c x) r, F.HasLevels (fun w => (c w).im) (c.symm z) :=
    fun z hz => (hrb hz).2
  have hi : Function.Injective fun t => (c (γ t)).im :=
    SingularFoliation.IsTransverseArc.injective_comp (Y := fun w => (c w).im) hγ
      (fun t => by simpa [c.left_inv (hγs t)] using hlev _ (hγb t))
      (Complex.continuous_im.comp hγc)
  obtain ⟨τ, hτi, hτA⟩ := hτ _ (Complex.continuous_im.comp hγc) hi hh
  let Q : I × I → ℂ := fun q => (1 - (q.1 : ℝ)) • c (γ q.2) + (q.1 : ℝ) • p (c (γ q.2)).im
  have hQb : ∀ q, Q q ∈ Metric.closedBall (c x) r := fun q =>
    convex_closedBall _ _ (hγb q.2) (hpb _ (hh q.2)) (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)
  have hQc : Continuous Q := by
    have h1 : Continuous fun q : I × I => c (γ q.2) := hγc.comp continuous_snd
    have h2 : Continuous fun q : I × I => p (c (γ q.2)).im :=
      hp.comp (Complex.continuous_im.comp h1)
    have h3 : Continuous fun q : I × I => (q.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
  have hQim : ∀ q, (Q q).im = (c (γ q.2)).im := fun q => by
    simp only [Q, p, Complex.add_im, Complex.smul_im, smul_eq_mul]
    ring
  let H : C(I × I, S) := ⟨fun q => c.symm (Q q), continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (g := c.symm) (c.continuousAt_symm (hrb (hQb q)).1) (f := Q)
      hQc.continuousAt⟩
  have hcH : ∀ q, c (H q) = Q q := fun q => c.right_inv (hrb (hQb q)).1
  have h0 : H.curry 0 = γ := ContinuousMap.ext fun t => by
    show c.symm (Q (0, t)) = γ t
    simp [Q, c.left_inv (hγs t)]
  have h1 : H.curry 1 = V.comp τ := ContinuousMap.ext fun t => by
    show c.symm (Q (1, t)) = c.symm (p (A (τ t)))
    simp [Q, hτA]
  have hleaf : ∀ t, F.IsInLeaf fun s => H (s, t) := fun t => .inr fun s => by
    have hl := hlev _ (hQb (s, t))
    obtain ⟨e, he, hxe⟩ := F.exists_chart _ hl.1
    obtain ⟨U, hU, hUi⟩ := (hl.2 e he hxe).exists_mem_nhds
    have hs : Tendsto (fun s' : I => H (s', t)) (𝓝 s) (𝓝 (H (s, t))) :=
      (H.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    refine ⟨e, he, hxe, ?_⟩
    filter_upwards [hs.eventually hU] with s' hs'
    refine (hUi _ hs' _ (mem_of_mem_nhds hU)).2 ?_
    show (c (H (s', t))).im = (c (H (s, t))).im
    rw [hcH, hcH, hQim, hQim]
  have hiso := F.measure_isotopy H (fun s => SingularFoliation.isTransverseArc_of_injective
    (Y := fun w => (c w).im) (fun t => hlev _ (hQb (s, t))) fun t t' htt => hi (by
      have h : (c (H (s, t))).im = (c (H (s, t'))).im := htt
      rwa [hcH, hcH, hQim, hQim] at h)) (hleaf 0) (hleaf 1)
  rw [h0, h1] at hiso
  rw [hiso, (key τ hτi).2, hτA, hτA, ha _ _ (hh 0) (hh 1)]
  rfl

end MeasuredFoliation

end Surface
