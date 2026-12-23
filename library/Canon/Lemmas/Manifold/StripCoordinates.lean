/-
Strip coordinates of a surface along a closed curve on its edge, from local coordinates.
-/
import Canon.Lemmas.Analysis.ThinTube
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Strip coordinates along a closed curve on the edge of a surface

Let `F` be a subset of a normed space and `k` a closed curve in `F`, to be thought of as a
surface and a component of its edge.  Let `h` be a smooth function which is nonnegative on `F`
and vanishes on the curve, and `τ` a function with values in the circle which is the circle
parameter along the curve.  Suppose that near every point of the curve the pair `(h, τ)` gives
coordinates of `F`: a real lift `lam` of `τ` and a smooth map `b` of an open set of the plane
with `h (b q) = q.1`, `lam (b q) = q.2`, whose points with `q.1 ≥ 0` lie in `F` and which
recovers the points of `F`.  Then a neighbourhood of the curve in `F` is a strip: the local
coordinates fit together to a smooth map `β` of a half-open strip `[0, ε) × ℝ`, periodic in the
second variable (`Manifold.exists_stripCoordinates`).

The pair `(h, τ)` is injective on the curve and locally injective on `F` near it, hence injective
on a neighbourhood of the compact curve in `F`; by the tube lemma the ranges of the local
coordinates contain a strip `[0, ε) × ℝ`.
-/

open scoped ContDiff Topology
open Set Real

namespace Manifold

/-- Two real numbers that differ by an integer multiple of `2π` and by less than `2` are
equal. -/
theorem eq_of_sub_eq_int_mul_two_pi {a b : ℝ} {k : ℤ} (h : a - b = k * (2 * π))
    (hab : |a - b| < 2) : a = b := by
  have hk : k = 0 := by
    by_contra hk0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h2 : |a - b| = |(k : ℝ)| * (2 * π) := by
      rw [h, abs_mul, abs_of_pos Real.two_pi_pos]
    have h3 := Real.pi_gt_three
    nlinarith
  rw [hk] at h
  simp only [Int.cast_zero, zero_mul] at h
  linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Strip coordinates along a closed curve, from local coordinates.**  Let `k` be a continuous
curve of period `2π` in the subset `F` of a normed space, `h` a smooth function, nonnegative on
`F` and zero on the curve, and `τ` a function with values in the circle with `τ (k t) = exp (i t)`.
Suppose that every point `k t₀` has an open neighbourhood `W` with a smooth real function `lam`
on it, with `τ = exp (i lam)`, `lam (k t₀) = t₀` and `|lam - t₀| < 1`, and a smooth map `b` of an
open set `O` of the plane into `W` such that `h (b q) = q.1` and `lam (b q) = q.2`, the point
`b q` lies in `F` when `0 ≤ q.1`, and every point `x` of `F ∩ W` is `b (h x, lam x)`.

Then there are `ε > 0`, an open set `U` and a map `β`, smooth on the half-open strip
`[0, ε) × ℝ` and `2π`-periodic in the second variable, such that `β (0, t) = k t`, `β` maps the
strip into `F ∩ U` with `h (β (s, t)) = s` and `τ (β (s, t)) = exp (i t)`, two points of the strip
on the same level have the same image only if they differ by a period, and near every point of
`F ∩ U` a smooth real function `θ` gives the second coordinate: `β (h y, θ y) = y`. -/
theorem exists_stripCoordinates {F : Set V} {k : ℝ → V} (hk : Continuous k)
    (hper : Function.Periodic k (2 * π)) (hkF : ∀ t, k t ∈ F) {h : V → ℝ}
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ x ∈ F, 0 ≤ h x) (hhk : ∀ t, h (k t) = 0) {τ : V → Circle}
    (hτK : ∀ t, τ (k t) = Circle.exp t)
    (hloc : ∀ t₀ : ℝ, ∃ (W : Set V) (lam : V → ℝ) (O : Set (ℝ × ℝ)) (b : ℝ × ℝ → V),
      IsOpen W ∧ k t₀ ∈ W ∧ lam (k t₀) = t₀ ∧ ContDiffOn ℝ ∞ lam W ∧
      (∀ x ∈ W, |lam x - t₀| < 1 ∧ τ x = Circle.exp (lam x)) ∧
      IsOpen O ∧ ContDiffOn ℝ ∞ b O ∧
      (∀ q ∈ O, b q ∈ W ∧ h (b q) = q.1 ∧ lam (b q) = q.2 ∧ (0 ≤ q.1 → b q ∈ F)) ∧
      ∀ x ∈ F ∩ W, (h x, lam x) ∈ O ∧ b (h x, lam x) = x) :
    ∃ (ε : ℝ) (β : ℝ × ℝ → V) (U : Set V), 0 < ε ∧ IsOpen U ∧
      ContDiffOn ℝ ∞ β (Ico 0 ε ×ˢ univ) ∧
      (∀ s t, β (s, t + 2 * π) = β (s, t)) ∧
      (∀ t, β (0, t) = k t) ∧
      (∀ s t, 0 ≤ s → s < ε →
        β (s, t) ∈ F ∩ U ∧ h (β (s, t)) = s ∧ τ (β (s, t)) = Circle.exp t) ∧
      (∀ s t t', 0 ≤ s → s < ε → β (s, t) = β (s, t') → ∃ m : ℤ, t - t' = m * (2 * π)) ∧
      ∀ x ∈ F ∩ U, 0 ≤ h x ∧ h x < ε ∧
        ∃ N ∈ 𝓝 x, ∃ θ : V → ℝ, ContDiffOn ℝ ∞ θ N ∧ ∀ y ∈ F ∩ N, β (h y, θ y) = y := by
  classical
  have hmem : ∀ t, k t ∈ range k := mem_range_self
  have hKF : range k ⊆ F := range_subset_iff.2 hkF
  have hKc : IsCompact (range k) := by
    have h1 : range k = k '' Icc 0 (2 * π) := by
      refine Subset.antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨t, rfl⟩
      obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
      exact ⟨t', ⟨ht'.1, ht'.2.le⟩, (hper.int_mul m t').symm⟩
    rw [h1]
    exact isCompact_Icc.image hk
  have hhC : ∀ x ∈ range k, h x = 0 := by
    rintro _ ⟨t, rfl⟩
    exact hhk t
  choose W lam O b hWo hpW hlamp hlamW hlamτ hOo hb hbO hFW using hloc
  set N : Set V := ⋃ t₀, W t₀ with hN
  have hNo : IsOpen N := isOpen_iUnion hWo
  have hτc : ∀ t₀, ∀ x ∈ W t₀, ContinuousAt τ x := by
    intro t₀ x hx
    have h1 : ContinuousAt (fun y => Circle.exp (lam t₀ y)) x :=
      Circle.exp.continuous.continuousAt.comp
        ((hlamW t₀).continuousOn.continuousAt ((hWo t₀).mem_nhds hx))
    refine h1.congr ?_
    filter_upwards [(hWo t₀).mem_nhds hx] with y hy
    exact ((hlamτ t₀ y hy).2).symm
  -- the pair `(h, τ)` is injective on a neighbourhood of the knot in the surface
  let f : F → ℝ × Circle := fun x => (h x, τ x)
  let s : Set F := {x | (x : V) ∈ range k}
  have hsc : IsCompact s := by
    rw [Subtype.isCompact_iff]
    have hs : (Subtype.val '' s : Set V) = range k := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hp
        exact ⟨⟨p, hKF hp⟩, hp, rfl⟩
    rw [hs]
    exact hKc
  have hsK : ∀ x ∈ s, ∃ t, k t = (x : V) := fun x hx => hx
  have hsinj : InjOn f s := by
    intro x hx y hy hxy
    obtain ⟨t, ht⟩ := hsK x hx
    obtain ⟨t', ht'⟩ := hsK y hy
    have h2 : τ x = τ y := (Prod.ext_iff.1 hxy).2
    rw [← ht, ← ht', hτK, hτK, Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    apply Subtype.ext
    rw [← ht, ← ht', hm]
    exact hper.int_mul m t'
  have hfc : ∀ x ∈ s, ContinuousAt f x := by
    intro x hx
    obtain ⟨t, ht⟩ := hsK x hx
    have hxW : (x : V) ∈ W t := by
      rw [← ht]
      exact hpW t
    exact ((hh.continuous.continuousAt).comp continuous_subtype_val.continuousAt).prodMk
      ((hτc t x hxW).comp continuous_subtype_val.continuousAt)
  have hfloc : ∀ x ∈ s, ∃ u ∈ 𝓝 x, InjOn f u := by
    intro x hx
    obtain ⟨t, ht⟩ := hsK x hx
    have hxW : (x : V) ∈ W t := by
      rw [← ht]
      exact hpW t
    refine ⟨Subtype.val ⁻¹' W t, ((hWo t).preimage continuous_subtype_val).mem_nhds hxW, ?_⟩
    intro y hy z hz hyz
    have h1 : h y = h z := (Prod.ext_iff.1 hyz).1
    have h2 : τ y = τ z := (Prod.ext_iff.1 hyz).2
    rw [(hlamτ t y hy).2, (hlamτ t z hz).2, Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    have h3 : lam t y = lam t z := by
      refine eq_of_sub_eq_int_mul_two_pi (k := m) (by linarith) ?_
      have e1 := abs_lt.1 (hlamτ t y hy).1
      have e2 := abs_lt.1 (hlamτ t z hz).1
      rw [abs_lt]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    apply Subtype.ext
    rw [← (hFW t y ⟨y.2, hy⟩).2, ← (hFW t z ⟨z.2, hz⟩).2, h1, h3]
  obtain ⟨tset, htopen, hst, htinj⟩ := hsinj.exists_isOpen_superset hsc hfc hfloc
  obtain ⟨N₁, hN₁o, hN₁⟩ := isOpen_induced_iff.1 htopen
  set N₂ : Set V := N₁ ∩ N with hN₂
  have hN₂o : IsOpen N₂ := hN₁o.inter hNo
  have hKN₂ : ∀ t, k t ∈ N₂ := by
    intro t
    refine ⟨?_, mem_iUnion.2 ⟨t, hpW t⟩⟩
    have h1 : (⟨k t, hKF (hmem t)⟩ : F) ∈ tset := hst (hmem t)
    rw [← hN₁] at h1
    exact h1
  have huniq : ∀ x ∈ F ∩ N₂, ∀ y ∈ F ∩ N₂, h x = h y → τ x = τ y → x = y := by
    intro x hx y hy h1 h2
    have hx' : (⟨x, hx.1⟩ : F) ∈ tset := by
      rw [← hN₁]
      exact hx.2.1
    have hy' : (⟨y, hy.1⟩ : F) ∈ tset := by
      rw [← hN₁]
      exact hy.2.1
    exact congrArg Subtype.val (htinj hx' hy' (Prod.ext h1 h2))
  -- the ranges of the local coordinates contain a strip
  set n : Set (ℝ × ℝ) := ⋃ t₀, O t₀ ∩ b t₀ ⁻¹' N₂ with hn
  have hno : IsOpen n :=
    isOpen_iUnion fun t₀ => (hb t₀).continuousOn.isOpen_inter_preimage (hOo t₀) hN₂o
  have h0n : ∀ t₀ : ℝ, ((0 : ℝ), t₀) ∈ n := by
    intro t₀
    refine mem_iUnion.2 ⟨t₀, ?_⟩
    have h1 := hFW t₀ (k t₀) ⟨hKF (hmem t₀), hpW t₀⟩
    rw [hhC _ (hmem t₀), hlamp t₀] at h1
    refine ⟨h1.1, ?_⟩
    show b t₀ (0, t₀) ∈ N₂
    rw [h1.2]
    exact hKN₂ t₀
  obtain ⟨u, v, huo, -, hu, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) hno
    (by
      rintro ⟨a, t⟩ ⟨ha, -⟩
      have ha' : a = 0 := ha
      rw [ha']
      exact h0n t)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 huo 0 (hu rfl)
  have hex : ∀ s t : ℝ, 0 ≤ s → s < ε →
      ∃ x, x ∈ F ∩ N₂ ∧ h x = s ∧ τ x = Circle.exp t := by
    intro s t hs0 hsε
    obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    have hsu : s ∈ u := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
      exact hsε)
    have hmem' : (s, t') ∈ n := huv ⟨hsu, hv ⟨ht'.1, ht'.2.le⟩⟩
    obtain ⟨t₀, hq, hqN⟩ := mem_iUnion.1 hmem'
    obtain ⟨hbW, hbh, hbl, hbF⟩ := hbO t₀ _ hq
    refine ⟨b t₀ (s, t'), ⟨hbF hs0, hqN⟩, hbh, ?_⟩
    rw [(hlamτ t₀ _ hbW).2, hbl, Circle.exp_eq_exp]
    exact ⟨-m, by push_cast; ring⟩
  let β : ℝ × ℝ → V := fun q =>
    if hq : 0 ≤ q.1 ∧ q.1 < ε then Classical.choose (hex q.1 q.2 hq.1 hq.2) else 0
  have hβ : ∀ s t : ℝ, 0 ≤ s → s < ε →
      β (s, t) ∈ F ∩ N₂ ∧ h (β (s, t)) = s ∧ τ (β (s, t)) = Circle.exp t := by
    intro s t hs0 hsε
    have hq : 0 ≤ (s, t).1 ∧ (s, t).1 < ε := ⟨hs0, hsε⟩
    have e : β (s, t) = Classical.choose (hex s t hs0 hsε) := dif_pos hq
    rw [e]
    exact Classical.choose_spec (hex s t hs0 hsε)
  set U : Set V := N₂ ∩ h ⁻¹' Iio ε with hU
  have hUo : IsOpen U := hN₂o.inter (isOpen_Iio.preimage hh.continuous)
  refine ⟨ε, β, U, hε, hUo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness on the strip
    rintro ⟨s₁, t₁⟩ ⟨⟨hs0, hsε⟩, -⟩
    obtain ⟨hx₁, hh₁, hτ₁⟩ := hβ s₁ t₁ hs0 hsε
    obtain ⟨t₀, hxW⟩ := mem_iUnion.1 hx₁.2.2
    obtain ⟨hO₁, hb₁⟩ := hFW t₀ _ ⟨hx₁.1, hxW⟩
    have hτ' := (hlamτ t₀ _ hxW).2
    rw [hτ₁, Circle.exp_eq_exp] at hτ'
    obtain ⟨m, hm⟩ := hτ'
    have hlam₁ : lam t₀ (β (s₁, t₁)) = t₁ - m * (2 * π) := by linarith
    rw [hh₁, hlam₁] at hO₁ hb₁
    set g : ℝ × ℝ → V :=
      fun q => b t₀ (q.1, q.2 - m * (2 * π)) with hg
    have hgs : ContDiffAt ℝ ∞ g (s₁, t₁) := by
      have h1 : ContDiffAt ℝ ∞ (b t₀) (s₁, t₁ - m * (2 * π)) :=
        (hb t₀).contDiffAt ((hOo t₀).mem_nhds hO₁)
      have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1, q.2 - m * (2 * π))) := by fun_prop
      exact h1.comp (s₁, t₁) h2.contDiffAt
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₁, t₁),
        (q.1, q.2 - m * (2 * π)) ∈ O t₀ ∧ g q ∈ N₂ := by
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₁, t₁), (q.1, q.2 - m * (2 * π)) ∈ O t₀ := by
        have hc : Continuous (fun q : ℝ × ℝ => (q.1, q.2 - m * (2 * π))) := by fun_prop
        exact hc.continuousAt ((hOo t₀).mem_nhds hO₁)
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s₁, t₁), g q ∈ N₂ :=
        hgs.continuousAt (hN₂o.mem_nhds (by
          show b t₀ (s₁, t₁ - m * (2 * π)) ∈ N₂
          rw [hb₁]
          exact hx₁.2))
      exact h1.and h2
    refine (hgs.contDiffWithinAt).congr_of_eventuallyEq ?_ hb₁.symm
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with q hq hqs
    obtain ⟨⟨hq0, hqε⟩, -⟩ := hqs
    obtain ⟨hbW, hbh, hbl, hbF⟩ := hbO t₀ _ hq.1
    obtain ⟨hβ1, hβ2, hβ3⟩ := hβ q.1 q.2 hq0 hqε
    refine huniq _ hβ1 _ ⟨hbF hq0, hq.2⟩ (by rw [hβ2, hbh]) ?_
    rw [hβ3, (hlamτ t₀ _ hbW).2, hbl, Circle.exp_eq_exp]
    exact ⟨m, by ring⟩
  · -- periodicity
    intro s t
    by_cases hq : 0 ≤ s ∧ s < ε
    · obtain ⟨h1, h2, h3⟩ := hβ s (t + 2 * π) hq.1 hq.2
      obtain ⟨h1', h2', h3'⟩ := hβ s t hq.1 hq.2
      refine huniq _ h1 _ h1' (by rw [h2, h2']) ?_
      rw [h3, h3', Circle.exp_eq_exp]
      exact ⟨1, by push_cast; ring⟩
    · have e1 : β (s, t + 2 * π) = 0 := dif_neg hq
      have e2 : β (s, t) = 0 := dif_neg hq
      rw [e1, e2]
  · -- the knot
    intro t
    obtain ⟨h1, h2, h3⟩ := hβ 0 t le_rfl hε
    exact huniq _ h1 _ ⟨hKF (hmem t), hKN₂ t⟩ (by rw [h2, hhC _ (hmem t)]) (by rw [h3, hτK])
  · -- the strip lies in the surface
    intro s t hs0 hsε
    obtain ⟨h1, h2, h3⟩ := hβ s t hs0 hsε
    refine ⟨⟨h1.1, h1.2, ?_⟩, h2, h3⟩
    show h (β (s, t)) < ε
    rw [h2]
    exact hsε
  · -- injectivity modulo the period
    intro s t t' hs0 hsε heq
    have h3 := (hβ s t hs0 hsε).2.2
    have h3' := (hβ s t' hs0 hsε).2.2
    rw [heq, h3', Circle.exp_eq_exp] at h3
    obtain ⟨m, hm⟩ := h3
    exact ⟨-m, by push_cast; linarith⟩
  · -- the inverse coordinates
    rintro x ⟨hxF, hxN, hxε⟩
    refine ⟨hh0 x hxF, hxε, ?_⟩
    obtain ⟨t₀, hxW⟩ := mem_iUnion.1 hxN.2
    refine ⟨W t₀ ∩ U, ((hWo t₀).inter hUo).mem_nhds ⟨hxW, hxN, hxε⟩, lam t₀,
      (hlamW t₀).mono inter_subset_left, ?_⟩
    rintro y ⟨hyF, hyW, hyN, hyε⟩
    obtain ⟨h1, h2, h3⟩ := hβ (h y) (lam t₀ y) (hh0 y hyF) hyε
    exact huniq _ h1 _ ⟨hyF, hyN⟩ h2 (by rw [h3, (hlamτ t₀ y hyW).2])

end Manifold
