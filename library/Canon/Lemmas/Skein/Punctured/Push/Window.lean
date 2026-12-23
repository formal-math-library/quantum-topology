/-
The window of two simple closed curves of the once-punctured torus which cross once.
-/
import Canon.Lemmas.Skein.Punctured.CrossPeriod
import Canon.Lemmas.Skein.Punctured.Push.Basic
import Canon.Lemmas.Skein.Punctured.Push.Reparam

/-!
# The window of two curves which cross once

Two lifted simple closed curves whose images in the punctured torus cross once can be
reparametrised, the second one possibly reversed, so that near the common point the second is a
graph over the first in a direction transverse to both, below it before the common point and
above it after.

The parameters are shifted, and the second curve is translated by a lattice vector, so that both
curves pass through one point at the parameter `0`.  A vector `e` is chosen transverse to both
velocities there, and the second curve is reversed if the two velocities lie on different sides
of `e`.  Near `0` each curve is then reparametrised by the linear form `v ↦ det (v, e)`, measured
from the common point: with this parameter the difference of the two curves is a multiple
`f s • e` of `e`.  The function `f` vanishes only at `0`, because the curves have one common
point, and it changes sign there, because the second curve has points on both local sides of the
first one.

## Main results

* `Skein.Punctured.exists_reparam_det`: a curve is reparametrised near a point by a linear form
  which is positive on its velocity.
* `Skein.Punctured.exists_isWindow`: the window of two curves which cross once.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-! ### Plane geometry -/

/-- Two non-zero vectors `v₁`, `v₂` of the plane are both transverse to some vector `e`, which
may be chosen with `det (v₁, e) > 0`. -/
theorem exists_pos_det_ne_zero {v₁ v₂ : ℝ × ℝ} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) :
    ∃ e : ℝ × ℝ, 0 < v₁.1 * e.2 - v₁.2 * e.1 ∧ v₂.1 * e.2 - v₂.2 * e.1 ≠ 0 := by
  have hn : ∀ v : ℝ × ℝ, v ≠ 0 → 0 < v.1 ^ 2 + v.2 ^ 2 := by
    intro v hv
    rcases eq_or_ne v.1 0 with h | h
    · have h' : v.2 ≠ 0 := fun h' => hv (Prod.ext h h')
      positivity
    · positivity
  obtain ⟨e, he₁, he₂⟩ : ∃ e : ℝ × ℝ, v₁.1 * e.2 - v₁.2 * e.1 ≠ 0 ∧
      v₂.1 * e.2 - v₂.2 * e.1 ≠ 0 := by
    by_cases hd : v₁.1 * v₂.2 - v₁.2 * v₂.1 = 0
    · refine ⟨(-v₁.2, v₁.1), ?_, ?_⟩
      · have h3 := hn v₁ h₁
        simp only
        nlinarith
      · intro h0
        simp only at h0
        have h3 := hn v₁ h₁
        have h4 := hn v₂ h₂
        have h5 : (v₁.1 ^ 2 + v₁.2 ^ 2) * (v₂.1 ^ 2 + v₂.2 ^ 2) = 0 := by
          linear_combination (v₁.1 * v₂.2 - v₁.2 * v₂.1) * hd +
            (v₂.1 * v₁.1 + v₂.2 * v₁.2) * h0
        exact (mul_pos h3 h4).ne' h5
    · refine ⟨v₂ - v₁, ?_, ?_⟩
      · intro h0
        apply hd
        simp only [Prod.fst_sub, Prod.snd_sub] at h0
        linarith
      · intro h0
        apply hd
        simp only [Prod.fst_sub, Prod.snd_sub] at h0
        linarith
  rcases lt_or_gt_of_ne he₁ with h | h
  · refine ⟨-e, ?_, ?_⟩
    · simp only [Prod.fst_neg, Prod.snd_neg]
      linarith
    · intro h0
      apply he₂
      simp only [Prod.fst_neg, Prod.snd_neg] at h0
      linarith
  · exact ⟨e, h, he₂⟩

/-- A vector `v` of the plane with `det (v, e) = 0` is a multiple of the non-zero vector `e`. -/
theorem eq_smul_of_det_eq_zero {v e : ℝ × ℝ} (he : 0 < e.1 ^ 2 + e.2 ^ 2)
    (h : v.1 * e.2 - v.2 * e.1 = 0) :
    v = ((v.1 * e.1 + v.2 * e.2) / (e.1 ^ 2 + e.2 ^ 2)) • e := by
  have hne := he.ne'
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    field_simp
    linear_combination e.2 * h
  · simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination (-e.1) * h

/-- A continuous function which does not vanish on an open interval is positive on the whole
interval or negative on the whole interval. -/
theorem forall_pos_or_forall_neg_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hne : ∀ x ∈ Ioo a b, f x ≠ 0) : (∀ x ∈ Ioo a b, 0 < f x) ∨ ∀ x ∈ Ioo a b, f x < 0 := by
  by_cases hpos : ∀ x ∈ Ioo a b, 0 < f x
  · exact Or.inl hpos
  · refine Or.inr fun y hy => ?_
    by_contra hfy
    obtain ⟨x, hx, hfx⟩ : ∃ x ∈ Ioo a b, f x ≤ 0 := by
      by_contra hcon
      exact hpos fun x hx => not_le.1 fun hle => hcon ⟨x, hx, hle⟩
    have h1 : (0 : ℝ) ∈ uIcc (f x) (f y) := mem_uIcc.2 (Or.inl ⟨hfx, not_lt.1 hfy⟩)
    obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc hf.continuousOn h1
    exact hne z (ordConnected_Ioo.uIcc_subset hx hy hz) hfz

/-- A strictly increasing function of the line which fixes `0` and commutes with the translation
by `1` takes integer values only at the integers. -/
theorem eq_intCast_of_reparam {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (h0 : ψ 0 = 0)
    (hper : ∀ s, ψ (s + 1) = ψ s + 1) {s : ℝ} {k : ℤ} (h : ψ s = k) : s = k := by
  have hp : Function.Periodic (fun t => ψ t - t) 1 := fun t => by
    change ψ (t + 1) - (t + 1) = ψ t - t
    rw [hper]
    ring
  have h1 := hp.int_mul_eq k
  simp only [mul_one, h0, sub_zero] at h1
  exact hψ.injective (by rw [h]; linarith)

/-- The linear form `v ↦ det (v, e)`, measured along a smooth curve from a point, has the value
of the form on the velocity as its derivative. -/
theorem hasDerivAt_det_sub {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) (x₀ e : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t => (c t - x₀).1 * e.2 - (c t - x₀).2 * e.1)
      ((deriv c t).1 * e.2 - (deriv c t).2 * e.1) t := by
  have h1 : HasDerivAt c (deriv c t) t := (hc.differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun t => (c t).1) (deriv c t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (fun t => (c t).2) (deriv c t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
  exact ((h2.sub_const x₀.1).mul_const e.2).sub ((h3.sub_const x₀.2).mul_const e.1)

/-! ### Reparametrising by a linear form -/

/-- **Reparametrising a curve by a linear form.**  Let `c` be a smooth curve of the plane and
`e` a vector with `det (c' 0, e) > 0`.  There is a change of parameter `ψ` of the line, smooth
with positive derivative, commuting with the translation by `1` and fixing `0`, such that near
`0` the parameter `s` of `c ∘ ψ` is the value `det (c (ψ s) - c 0, e)`. -/
theorem exists_reparam_det {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) {e : ℝ × ℝ}
    (he : 0 < (deriv c 0).1 * e.2 - (deriv c 0).2 * e.1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, 0 < deriv ψ s) ∧ (∀ s, ψ (s + 1) = ψ s + 1) ∧ ψ 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, (c (ψ s) - c 0).1 * e.2 - (c (ψ s) - c 0).2 * e.1 = s := by
  -- the linear form along the curve
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ t, g t = (c t - c 0).1 * e.2 - (c t - c 0).2 * e.1 :=
    ⟨_, fun t => rfl⟩
  have hgfun : g = fun t => (c t - c 0).1 * e.2 - (c t - c 0).2 * e.1 := funext hg
  have hgsm : ContDiff ℝ ∞ g := by
    rw [hgfun]
    have h1 : ContDiff ℝ ∞ fun t => c t - c 0 := hc.sub contDiff_const
    exact (h1.fst.mul contDiff_const).sub (h1.snd.mul contDiff_const)
  have hg0 : g 0 = 0 := by
    rw [hg]
    simp
  have hgd : ∀ t, HasDerivAt g ((deriv c t).1 * e.2 - (deriv c t).2 * e.1) t := by
    intro t
    rw [hgfun]
    exact hasDerivAt_det_sub hc (c 0) e t
  have hstrict : HasStrictDerivAt g ((deriv c 0).1 * e.2 - (deriv c 0).2 * e.1) 0 := by
    have h1 := hgsm.contDiffAt.hasStrictDerivAt (x := 0) (by simp)
    rwa [(hgd 0).deriv] at h1
  have hne := he.ne'
  -- its local inverse
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph ℝ ℝ,
      Φ = (hstrict.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph g := ⟨_, rfl⟩
  have hΦcoe : (Φ : ℝ → ℝ) = g := by
    rw [hΦ]
    exact HasStrictFDerivAt.toOpenPartialHomeomorph_coe _
  have h0src : (0 : ℝ) ∈ Φ.source := by
    rw [hΦ]
    exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have h0tgt : (0 : ℝ) ∈ Φ.target := by
    have h1 := Φ.map_source h0src
    rwa [hΦcoe, hg0] at h1
  have hsymm0 : Φ.symm 0 = 0 := by
    have h1 := Φ.left_inv h0src
    rwa [hΦcoe, hg0] at h1
  -- the inverse is smooth near `0`
  have hcont : Continuous fun t => (deriv c t).1 * e.2 - (deriv c t).2 * e.1 := by
    have h1 : Continuous (deriv c) := hc.continuous_deriv (by simp)
    exact (h1.fst.mul continuous_const).sub (h1.snd.mul continuous_const)
  have hopen : IsOpen (Φ.target ∩
      Φ.symm ⁻¹' {t | (deriv c t).1 * e.2 - (deriv c t).2 * e.1 ≠ 0}) :=
    Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target
      (isOpen_ne_fun hcont continuous_const)
  have hmem : (0 : ℝ) ∈ Φ.target ∩
      Φ.symm ⁻¹' {t | (deriv c t).1 * e.2 - (deriv c t).2 * e.1 ≠ 0} :=
    ⟨h0tgt, by rw [mem_preimage, hsymm0]; exact hne⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen 0 hmem
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hφ : ContDiffOn ℝ ∞ Φ.symm (Ioo (-r) r) := by
    intro a ha
    obtain ⟨hat, hane⟩ := hball ha
    refine (Φ.contDiffAt_symm_deriv hane hat ?_ ?_).contDiffWithinAt
    · rw [hΦcoe]
      exact hgd _
    · rw [hΦcoe]
      exact hgsm.contDiffAt
  have hφd : deriv Φ.symm 0 = ((deriv c 0).1 * e.2 - (deriv c 0).2 * e.1)⁻¹ := by
    have h1 := hstrict.to_localInverse hne
    rw [hg0] at h1
    rw [hΦ]
    exact h1.hasDerivAt.deriv
  obtain ⟨ψ, hψ, hψ', hψper, hψφ⟩ :=
    exists_reparam hr hφ hsymm0 (by rw [hφd]; exact inv_pos.2 he)
  refine ⟨ψ, hψ, hψ', hψper, by rw [hψφ.eq_of_nhds, hsymm0], ?_⟩
  filter_upwards [hψφ, Φ.open_target.mem_nhds h0tgt] with s hs hst
  rw [← hg, hs]
  have h1 := Φ.right_inv hst
  rwa [hΦcoe] at h1

/-! ### The common point -/

/-- **Two curves which cross once, through one point.**  If the images of the lifted simple
closed curves `c₁`, `c₂` cross once, there are lifted simple closed curves `b₁`, `b₂` with the
same images, advancing by `w₁` and by `σ • w₂` with `σ = ±1`, which pass through the same point
at the parameter `0`, differ by a lattice vector only at integer parameters, and whose velocities
at `0` lie on the same side of a vector `e`. -/
theorem exists_common_point {c₁ c₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ} (hc₁ : IsPLoop c₁ w₁)
    (hc₂ : IsPLoop c₂ w₂) (h : Surface.CrossOnce (pSet ![c₁]) (pSet ![c₂])) :
    ∃ (b₁ b₂ : ℝ → ℝ × ℝ) (σ : ℤ) (e : ℝ × ℝ), (σ = 1 ∨ σ = -1) ∧ IsPLoop b₁ w₁ ∧
      IsPLoop b₂ (σ • w₂) ∧ pSet ![b₁] = pSet ![c₁] ∧ pSet ![b₂] = pSet ![c₂] ∧ b₁ 0 = b₂ 0 ∧
      0 < (deriv b₁ 0).1 * e.2 - (deriv b₁ 0).2 * e.1 ∧
      0 < (deriv b₂ 0).1 * e.2 - (deriv b₂ 0).2 * e.1 ∧
      ∀ s t, b₁ s - b₂ t ∈ lattice → (∃ j : ℤ, s = j) ∧ ∃ k : ℤ, t = k := by
  obtain ⟨s₁, s₂, hm, huniq⟩ := exists_coincidence_of_crossOnce hc₁ hc₂ h
  -- the parameters are shifted and the second curve is translated
  have hshift : ∀ a : ℝ, ContDiff ℝ ∞ (fun s : ℝ => s + a) ∧
      (∀ s : ℝ, 0 < deriv (fun s : ℝ => s + a) s) ∧
      ∀ s : ℝ, (fun s : ℝ => s + a) (s + 1) = (fun s : ℝ => s + a) s + 1 := by
    intro a
    refine ⟨contDiff_id.add contDiff_const, fun s => ?_, fun s => ?_⟩
    · rw [deriv_add_const, deriv_id'']
      exact one_pos
    · change s + 1 + a = s + a + 1
      ring
  obtain ⟨ha₁, hp₁⟩ := hc₁.comp_reparam (hshift s₁).1 (hshift s₁).2.1 (hshift s₁).2.2
  obtain ⟨ha₂', hp₂'⟩ := hc₂.comp_reparam (hshift s₂).1 (hshift s₂).2.1 (hshift s₂).2.2
  have ha₂ := ha₂'.add_lattice hm
  have hp₂ := pSet_add_lattice ha₂'.2.2.2.1 hm
  obtain ⟨a₁, ha₁def⟩ : ∃ a₁ : ℝ → ℝ × ℝ, a₁ = c₁ ∘ fun s : ℝ => s + s₁ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂def⟩ : ∃ a₂ : ℝ → ℝ × ℝ,
      a₂ = fun s => (c₂ ∘ fun s : ℝ => s + s₂) s + (c₁ s₁ - c₂ s₂) := ⟨_, rfl⟩
  rw [← ha₁def] at ha₁ hp₁
  rw [← ha₂def] at ha₂ hp₂
  have h00 : a₁ 0 = a₂ 0 := by
    rw [ha₁def, ha₂def]
    simp
  have hun : ∀ s t, a₁ s - a₂ t ∈ lattice → (∃ j : ℤ, s = j) ∧ ∃ k : ℤ, t = k := by
    intro s t hst
    have h1 : c₁ (s + s₁) - c₂ (t + s₂) ∈ lattice := by
      have h2 : c₁ (s + s₁) - c₂ (t + s₂) = (a₁ s - a₂ t) + (c₁ s₁ - c₂ s₂) := by
        rw [ha₁def, ha₂def]
        simp only [Function.comp_apply]
        abel
      rw [h2]
      exact add_mem hst hm
    obtain ⟨⟨j, hj⟩, k, hk⟩ := huniq _ _ h1
    exact ⟨⟨j, by linarith⟩, k, by linarith⟩
  -- a vector transverse to both velocities
  obtain ⟨e, he₁, he₂⟩ := exists_pos_det_ne_zero (ha₁.2.2.1 0) (ha₂.2.2.1 0)
  rcases lt_or_gt_of_ne he₂ with hneg | hpos
  · -- the second curve is reversed
    refine ⟨a₁, fun s => a₂ (-s), -1, e, Or.inr rfl, ha₁, ?_, hp₁, ?_, ?_, he₁, ?_, ?_⟩
    · have h1 := ha₂.reverse
      rwa [← neg_one_zsmul] at h1
    · rw [pSet_reverse, hp₂, hp₂']
    · change a₁ 0 = a₂ (-0)
      rw [neg_zero]
      exact h00
    · rw [deriv_comp_neg, neg_zero]
      simp only [Prod.fst_neg, Prod.snd_neg]
      linarith
    · intro s t hst
      obtain ⟨hj, k, hk⟩ := hun s (-t) hst
      exact ⟨hj, -k, by push_cast; linarith⟩
  · exact ⟨a₁, a₂, 1, e, Or.inl rfl, ha₁, by rwa [one_smul], hp₁, by rw [hp₂, hp₂'], h00, he₁,
      hpos, hun⟩

/-! ### The window -/

/-- **The window of two curves parametrised by a linear form.**  Let two lifted simple closed
curves `d₁`, `d₂` whose images cross once pass through one point at the parameter `0`, differ by
a lattice vector only at integer parameters, and be parametrised near `0` by the linear form
`v ↦ det (v, e)` measured from the common point.  Then they have a window, in the direction of
`e` or of `-e`. -/
theorem exists_isWindow_of_det {d₁ d₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ} (hd₁ : IsPLoop d₁ w₁)
    (hd₂ : IsPLoop d₂ w₂) (h : Surface.CrossOnce (pSet ![d₁]) (pSet ![d₂])) (h0 : d₁ 0 = d₂ 0)
    {e : ℝ × ℝ}
    (he₁ : ∀ᶠ s in 𝓝 (0 : ℝ), (d₁ s - d₁ 0).1 * e.2 - (d₁ s - d₁ 0).2 * e.1 = s)
    (he₂ : ∀ᶠ s in 𝓝 (0 : ℝ), (d₂ s - d₁ 0).1 * e.2 - (d₂ s - d₁ 0).2 * e.1 = s)
    (hun : ∀ s t, d₁ s - d₂ t ∈ lattice → (∃ j : ℤ, s = j) ∧ ∃ k : ℤ, t = k) :
    ∃ (e' : ℝ × ℝ) (f : ℝ → ℝ) (δ : ℝ), IsWindow d₁ d₂ e' f δ := by
  -- the interval on which both curves are parametrised by the linear form
  obtain ⟨δ₁, hδ₁, hP₁⟩ := Metric.eventually_nhds_iff.1 (he₁.and he₂)
  obtain ⟨δ, hδ, hδle, hP⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ s, |s| < δ →
      (d₁ s - d₁ 0).1 * e.2 - (d₁ s - d₁ 0).2 * e.1 = s ∧
      (d₂ s - d₁ 0).1 * e.2 - (d₂ s - d₁ 0).2 * e.1 = s := by
    refine ⟨min δ₁ (1 / 2), lt_min hδ₁ (by norm_num), min_le_right _ _, fun s hs => ?_⟩
    exact hP₁ (by rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hs (min_le_left _ _))
  -- the vector `e` is not zero
  have hN : 0 < e.1 ^ 2 + e.2 ^ 2 := by
    have h1 := (hP (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)).1
    rcases eq_or_ne e.1 0 with h2 | h2
    · have h3 : e.2 ≠ 0 := by
        rintro h3
        rw [h2, h3] at h1
        simp at h1
        linarith
      positivity
    · positivity
  -- the window function
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ s, f s =
      ((d₂ s - d₁ s).1 * e.1 + (d₂ s - d₁ s).2 * e.2) / (e.1 ^ 2 + e.2 ^ 2) := ⟨_, fun s => rfl⟩
  have hfsm : ContDiff ℝ ∞ f := by
    have h1 : f = fun s =>
        ((d₂ s - d₁ s).1 * e.1 + (d₂ s - d₁ s).2 * e.2) / (e.1 ^ 2 + e.2 ^ 2) := funext hf
    rw [h1]
    have h2 : ContDiff ℝ ∞ fun s => d₂ s - d₁ s := hd₂.1.sub hd₁.1
    exact ((h2.fst.mul contDiff_const).add (h2.snd.mul contDiff_const)).div_const _
  have hgraph : ∀ s, |s| < δ → d₂ s = d₁ s + f s • e := by
    intro s hs
    obtain ⟨h1, h2⟩ := hP s hs
    have h3 : (d₂ s - d₁ s).1 * e.2 - (d₂ s - d₁ s).2 * e.1 = 0 := by
      simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
      linarith
    have h4 := eq_smul_of_det_eq_zero hN h3
    rw [← hf] at h4
    rw [← h4]
    abel
  have hf0 : f 0 = 0 := by
    rw [hf, h0]
    simp
  -- the velocities are transverse to `e` in the window
  have hev : ∀ s, |s| < δ → ∀ᶠ t in 𝓝 s, |t| < δ :=
    fun s hs => (isOpen_lt continuous_abs continuous_const).mem_nhds hs
  have hdet₁ : ∀ s, |s| < δ → (deriv d₁ s).1 * e.2 - (deriv d₁ s).2 * e.1 = 1 := by
    intro s hs
    have h1 := hasDerivAt_det_sub hd₁.1 (d₁ 0) e s
    have h2 : HasDerivAt (fun t => (d₁ t - d₁ 0).1 * e.2 - (d₁ t - d₁ 0).2 * e.1) 1 s :=
      (hasDerivAt_id s).congr_of_eventuallyEq ((hev s hs).mono fun t ht => (hP t ht).1)
    exact h1.unique h2
  have hdet₂ : ∀ s, |s| < δ → (deriv d₂ s).1 * e.2 - (deriv d₂ s).2 * e.1 = 1 := by
    intro s hs
    have h1 := hasDerivAt_det_sub hd₂.1 (d₁ 0) e s
    have h2 : HasDerivAt (fun t => (d₂ t - d₁ 0).1 * e.2 - (d₂ t - d₁ 0).2 * e.1) 1 s :=
      (hasDerivAt_id s).congr_of_eventuallyEq ((hev s hs).mono fun t ht => (hP t ht).2)
    exact h1.unique h2
  -- the window function vanishes only at `0`
  have hfne : ∀ s, |s| < δ → s ≠ 0 → f s ≠ 0 := by
    intro s hs hs0 hfs
    have h1 : d₁ s - d₂ s ∈ lattice := by
      rw [hgraph s hs, hfs, zero_smul, add_zero, sub_self]
      exact zero_mem _
    obtain ⟨⟨j, hj⟩, -⟩ := hun s s h1
    have h2 : |(j : ℝ)| < 1 := by
      rw [← hj]
      linarith
    have h3 : |j| < 1 := by exact_mod_cast h2
    rw [Int.abs_lt_one_iff] at h3
    rw [h3, Int.cast_zero] at hj
    exact hs0 hj
  have hright := forall_pos_or_forall_neg_of_ne_zero hfsm.continuous (a := 0) (b := δ)
    fun s hs => hfne s (by rw [abs_of_pos hs.1]; exact hs.2) hs.1.ne'
  have hleft := forall_pos_or_forall_neg_of_ne_zero hfsm.continuous (a := -δ) (b := 0)
    fun s hs => hfne s (by rw [abs_of_neg hs.2]; linarith [hs.1]) hs.2.ne
  -- the height of a point of the plane over the first curve
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ × ℝ → ℝ, ∀ q, Y q =
      ((q - d₁ ((q - d₁ 0).1 * e.2 - (q - d₁ 0).2 * e.1)).1 * e.1 +
        (q - d₁ ((q - d₁ 0).1 * e.2 - (q - d₁ 0).2 * e.1)).2 * e.2) / (e.1 ^ 2 + e.2 ^ 2) :=
    ⟨_, fun q => rfl⟩
  have hLc : Continuous fun q : ℝ × ℝ => (q - d₁ 0).1 * e.2 - (q - d₁ 0).2 * e.1 := by
    fun_prop
  have hYc : Continuous Y := by
    have h1 : Y = fun q =>
        ((q - d₁ ((q - d₁ 0).1 * e.2 - (q - d₁ 0).2 * e.1)).1 * e.1 +
          (q - d₁ ((q - d₁ 0).1 * e.2 - (q - d₁ 0).2 * e.1)).2 * e.2) / (e.1 ^ 2 + e.2 ^ 2) :=
      funext hY
    rw [h1]
    have h2 : Continuous fun q : ℝ × ℝ =>
        q - d₁ ((q - d₁ 0).1 * e.2 - (q - d₁ 0).2 * e.1) :=
      continuous_id.sub (hd₁.1.continuous.comp hLc)
    exact ((h2.fst.mul continuous_const).add (h2.snd.mul continuous_const)).div_const _
  have hYline : ∀ y : ℝ, Y (d₁ 0 + y • e) = y := by
    intro y
    have h1 : (d₁ 0 + y • e - d₁ 0).1 * e.2 - (d₁ 0 + y • e - d₁ 0).2 * e.1 = 0 := by
      simp only [add_sub_cancel_left, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hY, h1]
    simp only [add_sub_cancel_left, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  have hYd₂ : ∀ t, |t| < δ → Y (d₂ t) = f t := by
    intro t ht
    rw [hY, (hP t ht).2, hf]
  -- the two sides of the first curve near the common point
  obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1
    (isOpen_lt (continuous_abs.comp hLc) continuous_const) (d₁ 0)
    (show |(d₁ 0 - d₁ 0).1 * e.2 - (d₁ 0 - d₁ 0).2 * e.1| < δ by simpa using hδ)
  have hcov : ∀ q ∈ Metric.ball (d₁ 0) ρ, q ∉ range d₁ → q ∈ {q | 0 < Y q} ∪ {q | Y q < 0} := by
    intro q hq hqr
    have hs : |(q - d₁ 0).1 * e.2 - (q - d₁ 0).2 * e.1| < δ := hρball hq
    have h1 := (hP _ hs).1
    have h3 : (q - d₁ ((q - d₁ 0).1 * e.2 - (q - d₁ 0).2 * e.1)).1 * e.2 -
        (q - d₁ ((q - d₁ 0).1 * e.2 - (q - d₁ 0).2 * e.1)).2 * e.1 = 0 := by
      simp only [Prod.fst_sub, Prod.snd_sub] at h1 ⊢
      linarith
    have h4 := eq_smul_of_det_eq_zero hN h3
    rw [← hY] at h4
    rcases lt_trichotomy (Y q) 0 with h5 | h5 | h5
    · exact Or.inr h5
    · exfalso
      rw [h5, zero_smul, sub_eq_zero] at h4
      exact hqr ⟨_, h4.symm⟩
    · exact Or.inl h5
  have hcl : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → d₁ 0 ∈ closure {q | 0 < τ * Y q} := by
    intro τ hτ
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hden : 0 < 2 * (‖e‖ + 1) := by positivity
    have hy : 0 < ε / (2 * (‖e‖ + 1)) := div_pos hε hden
    refine ⟨d₁ 0 + (τ * (ε / (2 * (‖e‖ + 1)))) • e, ?_, ?_⟩
    · change 0 < τ * Y _
      rw [hYline]
      rcases hτ with rfl | rfl
      · linarith
      · linarith
    · rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hy]
      have h1 : |τ| = 1 := by
        rcases hτ with rfl | rfl
        · simp
        · simp
      rw [h1, one_mul, div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [norm_nonneg e]
  have hclU : d₁ 0 ∈ closure {q | 0 < Y q} := by
    have h1 := hcl 1 (Or.inl rfl)
    simpa using h1
  have hclV : d₁ 0 ∈ closure {q | Y q < 0} := by
    have h1 := hcl (-1) (Or.inr rfl)
    simpa using h1
  obtain ⟨⟨t, ht, htU⟩, t', ht', htV⟩ := exists_mem_of_crossOnce_of_sides hd₁ hd₂ h h0
    (isOpen_lt continuous_const hYc) (isOpen_lt hYc continuous_const)
    (Set.disjoint_left.2 fun q (hq : 0 < Y q) (hq' : Y q < 0) => lt_asymm hq hq') hρ hcov
    hclU hclV hδ
  rw [sub_zero] at ht ht'
  have hft : 0 < f t := by
    rw [← hYd₂ t ht]
    exact htU
  have hft' : f t' < 0 := by
    rw [← hYd₂ t' ht']
    exact htV
  -- a point of the window at which `f` has a given sign lies on the side of that sign
  have hside : ∀ s, |s| < δ → (0 < s → s ∈ Ioo 0 δ) ∧ (s < 0 → s ∈ Ioo (-δ) 0) := by
    intro s hs
    rw [abs_lt] at hs
    exact ⟨fun h1 => ⟨h1, hs.2⟩, fun h1 => ⟨hs.1, h1⟩⟩
  rcases hright with hR | hR <;> rcases hleft with hL | hL
  · -- positive on both sides: impossible
    exfalso
    rcases lt_trichotomy t' 0 with h1 | h1 | h1
    · exact lt_asymm hft' (hL t' ((hside t' ht').2 h1))
    · rw [h1, hf0] at hft'
      exact lt_irrefl _ hft'
    · exact lt_asymm hft' (hR t' ((hside t' ht').1 h1))
  · -- the window in the direction of `e`
    exact ⟨e, f, δ, hfsm, hδ, hgraph, fun s hs => by rw [hdet₁ s hs]; exact one_ne_zero,
      fun s hs => by rw [hdet₂ s hs]; exact one_ne_zero, hf0, fun s h1 h2 => hL s ⟨h1, h2⟩,
      fun s h1 h2 => hR s ⟨h1, h2⟩, hun⟩
  · -- the window in the direction of `-e`
    refine ⟨-e, fun s => -f s, δ, hfsm.neg, hδ, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
      by rw [hf0, neg_zero], fun s h1 h2 => ?_, fun s h1 h2 => ?_, hun⟩
    · rw [hgraph s hs, neg_smul_neg]
    · have h1 := hdet₁ s hs
      simp only [Prod.fst_neg, Prod.snd_neg]
      intro h2
      linarith
    · have h1 := hdet₂ s hs
      simp only [Prod.fst_neg, Prod.snd_neg]
      intro h2
      linarith
    · have h3 := hL s ⟨h1, h2⟩
      linarith
    · have h3 := hR s ⟨h1, h2⟩
      linarith
  · -- negative on both sides: impossible
    exfalso
    rcases lt_trichotomy t 0 with h1 | h1 | h1
    · exact lt_asymm hft (hL t ((hside t ht).2 h1))
    · rw [h1, hf0] at hft
      exact lt_irrefl _ hft
    · exact lt_asymm hft (hR t ((hside t ht).1 h1))

/-- **The window of two curves which cross once.**  If the images of the lifted simple closed
curves `c₁`, `c₂` cross once, there are lifted simple closed curves `d₁`, `d₂` with the same
images, advancing by `w₁` and by `σ • w₂` with `σ = ±1`, which have a window. -/
theorem exists_isWindow {c₁ c₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ} (hc₁ : IsPLoop c₁ w₁)
    (hc₂ : IsPLoop c₂ w₂) (h : Surface.CrossOnce (pSet ![c₁]) (pSet ![c₂])) :
    ∃ (d₁ d₂ : ℝ → ℝ × ℝ) (σ : ℤ) (e : ℝ × ℝ) (f : ℝ → ℝ) (δ : ℝ), (σ = 1 ∨ σ = -1) ∧
      IsPLoop d₁ w₁ ∧ IsPLoop d₂ (σ • w₂) ∧ pSet ![d₁] = pSet ![c₁] ∧ pSet ![d₂] = pSet ![c₂] ∧
      IsWindow d₁ d₂ e f δ := by
  obtain ⟨b₁, b₂, σ, e, hσ, hb₁, hb₂, hp₁, hp₂, h00, he₁, he₂, hun⟩ :=
    exists_common_point hc₁ hc₂ h
  obtain ⟨ψ₁, hψ₁, hψ₁', hψ₁per, hψ₁0, hψ₁e⟩ := exists_reparam_det hb₁.1 he₁
  obtain ⟨ψ₂, hψ₂, hψ₂', hψ₂per, hψ₂0, hψ₂e⟩ := exists_reparam_det hb₂.1 he₂
  obtain ⟨hd₁, hq₁⟩ := hb₁.comp_reparam hψ₁ hψ₁' hψ₁per
  obtain ⟨hd₂, hq₂⟩ := hb₂.comp_reparam hψ₂ hψ₂' hψ₂per
  have hcross : Surface.CrossOnce (pSet ![b₁ ∘ ψ₁]) (pSet ![b₂ ∘ ψ₂]) := by
    rw [hq₁, hq₂, hp₁, hp₂]
    exact h
  have h0 : (b₁ ∘ ψ₁) 0 = (b₂ ∘ ψ₂) 0 := by
    rw [Function.comp_apply, Function.comp_apply, hψ₁0, hψ₂0, h00]
  have hun' : ∀ s t, (b₁ ∘ ψ₁) s - (b₂ ∘ ψ₂) t ∈ lattice →
      (∃ j : ℤ, s = j) ∧ ∃ k : ℤ, t = k := by
    intro s t hst
    obtain ⟨⟨j, hj⟩, k, hk⟩ := hun _ _ hst
    exact ⟨⟨j, eq_intCast_of_reparam (strictMono_of_deriv_pos hψ₁') hψ₁0 hψ₁per hj⟩,
      k, eq_intCast_of_reparam (strictMono_of_deriv_pos hψ₂') hψ₂0 hψ₂per hk⟩
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ((b₁ ∘ ψ₁) s - (b₁ ∘ ψ₁) 0).1 * e.2 -
      ((b₁ ∘ ψ₁) s - (b₁ ∘ ψ₁) 0).2 * e.1 = s := by
    simp only [Function.comp_apply, hψ₁0]
    exact hψ₁e
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), ((b₂ ∘ ψ₂) s - (b₁ ∘ ψ₁) 0).1 * e.2 -
      ((b₂ ∘ ψ₂) s - (b₁ ∘ ψ₁) 0).2 * e.1 = s := by
    simp only [Function.comp_apply, hψ₁0, h00]
    exact hψ₂e
  obtain ⟨e', f, δ, hW⟩ := exists_isWindow_of_det hd₁ hd₂ hcross h0 h1 h2 hun'
  exact ⟨b₁ ∘ ψ₁, b₂ ∘ ψ₂, σ, e', f, δ, hσ, hd₁, hd₂, hq₁.trans hp₁, hq₂.trans hp₂, hW⟩

end Skein.Punctured
