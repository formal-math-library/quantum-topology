import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Bowl
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereCritical
import Mathlib.Topology.Order.IntermediateValue

/-!
# Descents off the placed sphere

From a point off the placed sphere one descends towards the origin, the distance from it falling,
either to the origin or to just above a non-degenerate minimum of the height on the sphere: any
other obstacle can be followed downwards at a constant distance in its thickened chart.

## Main definitions

* `Canon.BridgeSphere.Descends`: a path off a set along which the norm falls.

## Main statements

* `Canon.BridgeSphere.exists_descends_zero_or_bowl`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace BridgeSphere

/-- A path off `X` from `y` down to `z`, parametrised by the norm. -/
def Descends (X : Set E) (y z : E) : Prop :=
  ‖z‖ ≤ ‖y‖ ∧ ∃ c : ℝ → E, ContinuousOn c (Icc ‖z‖ ‖y‖) ∧ c ‖z‖ = z ∧ c ‖y‖ = y ∧
    ∀ r ∈ Icc ‖z‖ ‖y‖, ‖c r‖ = r ∧ c r ∉ X

namespace Descends

variable {X X' : Set E} {y z w : E}

/-- A point off the set descends to itself. -/
protected lemma refl (h : y ∉ X) : Descends X y y :=
  ⟨le_rfl, fun _ => y, continuousOn_const, rfl, rfl, fun r hr => by
    rw [Icc_self, mem_singleton_iff] at hr
    exact ⟨hr.symm, h⟩⟩

/-- Both ends are off the set. -/
lemma notMem_right (h : Descends X y z) : z ∉ X :=
  let ⟨hle, _, _, hz, _, hr⟩ := h
  hz ▸ (hr _ (left_mem_Icc.2 hle)).2

/-- Descents follow each other. -/
protected lemma trans (h : Descends X y z) (h' : Descends X z w) : Descends X y w := by
  classical
  obtain ⟨hzy, c, hc, hcz, hcy, hr⟩ := h
  obtain ⟨hwz, d, hd, hdw, hdz, hs⟩ := h'
  refine ⟨hwz.trans hzy, fun r => if r ≤ ‖z‖ then d r else c r, ?_, by simp [hwz, hdw], ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hwz hzy]
    refine ContinuousOn.union_of_isClosed (hd.congr fun r hr => by simp [hr.2])
      (hc.congr fun r hr => ?_) isClosed_Icc isClosed_Icc
    rcases hr.1.eq_or_lt with he | hlt
    · simp [← he, hcz, hdz]
    · simp [hlt.not_ge]
  · rcases hzy.eq_or_lt with he | hlt
    · simp only [← he, le_refl, if_true, hdz]
      rw [← hcy, ← he, hcz]
    · simp [hlt.not_ge, hcy]
  · intro r hr'
    by_cases h : r ≤ ‖z‖
    · simpa [h] using hs r ⟨hr'.1, h⟩
    · simpa [h] using hr r ⟨(not_le.1 h).le, hr'.2⟩

/-- A descent between points at the same distance does not move. -/
lemma eq_of_norm_eq (h : Descends X y z) (he : ‖z‖ = ‖y‖) : z = y :=
  let ⟨_, _, _, hz, hy, _⟩ := h
  by rw [← hz, he, hy]

/-- A descent avoids a set that meets the shell between its ends only inside the first set. -/
protected lemma congr (h : Descends X y z)
    (hX : ∀ p ∈ X', ‖p‖ ∈ Icc ‖z‖ ‖y‖ → p ∈ X) : Descends X' y z :=
  let ⟨hle, c, hc, hz, hy, hr⟩ := h
  ⟨hle, c, hc, hz, hy, fun r hr' => ⟨(hr r hr').1, fun hm =>
    (hr r hr').2 (hX _ hm (by rw [(hr r hr').1]; exact hr'))⟩⟩

/-- A descent to the centre lies in one component of any set that holds what it passes. -/
lemma isPreconnected_image (h : Descends X y z) :
    ∃ S : Set E, IsPreconnected S ∧ y ∈ S ∧ z ∈ S ∧
      ∀ p ∈ S, ‖p‖ ∈ Icc ‖z‖ ‖y‖ ∧ p ∉ X := by
  obtain ⟨hle, c, hc, hz, hy, hr⟩ := h
  refine ⟨c '' Icc ‖z‖ ‖y‖, isPreconnected_Icc.image c hc, ⟨_, right_mem_Icc.2 hle, hy⟩,
    ⟨_, left_mem_Icc.2 hle, hz⟩, ?_⟩
  rintro _ ⟨r, hr', rfl⟩
  exact ⟨by rw [(hr r hr').1]; exact hr', (hr r hr').2⟩

/-- A path off the set along which the norm falls gives a descent. -/
lemma of_strictAntiOn {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hanti : StrictAntiOn (fun t => ‖γ t‖) (Icc a b)) (hX : ∀ t ∈ Icc a b, γ t ∉ X) :
    Descends X (γ a) (γ b) := by
  set f : ℝ → ℝ := fun t => ‖γ t‖ with hf
  have hfc : ContinuousOn f (Icc a b) := hγ.norm
  have hmem : ∀ r ∈ Icc (f b) (f a), r ∈ f '' Icc a b :=
    fun r hr => intermediate_value_Icc' hab hfc hr
  set g : ℝ → ℝ := invFunOn f (Icc a b)
  have hg : ∀ r ∈ Icc (f b) (f a), g r ∈ Icc a b ∧ f (g r) = r := fun r hr =>
    ⟨invFunOn_mem (hmem r hr), invFunOn_eq (hmem r hr)⟩
  have hgf : ∀ t ∈ Icc a b, g (f t) = t := hanti.injOn.leftInvOn_invFunOn
  have hmap : ∀ t ∈ Icc a b, f t ∈ Icc (f b) (f a) := fun t ht =>
    ⟨hanti.antitoneOn ht (right_mem_Icc.2 hab) ht.2,
      hanti.antitoneOn (left_mem_Icc.2 hab) ht ht.1⟩
  refine ⟨hanti.antitoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab, fun r => γ (g r), ?_,
    congrArg γ (hgf b (right_mem_Icc.2 hab)), congrArg γ (hgf a (left_mem_Icc.2 hab)),
    fun r hr => ⟨(hg r hr).2, hX _ (hg r hr).1⟩⟩
  refine hγ.comp ?_ fun r hr => (hg r hr).1
  refine continuousOn_iff_isClosed.2 fun C hC =>
    ⟨f '' (Icc a b ∩ C),
      ((isCompact_Icc.inter_right hC).image_of_continuousOn (hfc.mono inter_subset_left)).isClosed,
      ?_⟩
  ext r
  constructor
  · rintro ⟨hrC, hr⟩
    exact ⟨⟨g r, ⟨(hg r hr).1, hrC⟩, (hg r hr).2⟩, hr⟩
  · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, hr⟩
    exact ⟨show g (f t) ∈ C from (hgf t ht).symm ▸ htC, hr⟩

/-- A radial segment off the set gives a descent. -/
lemma smul {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hX : ∀ t ∈ Icc s 1, t • y ∉ X) :
    Descends X y (s • y) := by
  have hn : ‖s • y‖ = s * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using Descends.refl (X := X) (y := (0 : E)) (by simpa using hX 1 ⟨hs.2, le_rfl⟩)
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine ⟨hn ▸ mul_le_of_le_one_left (norm_nonneg y) hs.2, fun r => (r / ‖y‖) • y,
    ((continuous_id.div_const _).smul continuous_const).continuousOn, ?_, by simp [hy'.ne'], ?_⟩
  · simp [hn, hy'.ne']
  · intro r hr
    rw [hn] at hr
    have hr0 : 0 ≤ r := le_trans (mul_nonneg hs.1 hy'.le) hr.1
    refine ⟨?_, hX _ ⟨(le_div_iff₀ hy').2 hr.1, (div_le_one hy').2 hr.2⟩⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 hy'.le)]
    field_simp

end Descends

/-- Just above the graph of a bowl, the path over a ray that keeps the height over the graph
descends to the axis. -/
theorem IsBowl.descends_axis {φ : AmbientIsotopy} {x : E} {e : E ≃ₗᵢ[ℝ] E} {a δ η μ C : ℝ}
    {P : ℝ × ℝ → ℝ} (h : IsBowl φ x e a δ η μ C P) {u : ℝ × ℝ} (hu : footSq u < δ ^ 2)
    {k : ℝ} (hk : 0 < k) (hkC : k * C < μ) (hkη : ∀ v, footSq v < δ ^ 2 → |P v + k - a| < η) :
    Descends (φ.toFun 1 '' Metric.sphere 0 1) (e.symm !₂[u.1, u.2, P u + k])
      (e.symm !₂[0, 0, a + k]) := by
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, footSq ((1 - t) • u) < δ ^ 2 := fun t ht => by
    rw [footSq_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (footSq_nonneg u)
      (pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1]))) hu
  rcases eq_or_ne u 0 with rfl | hu0
  · simpa [h.apply_zero] using Descends.refl (X := φ.toFun 1 '' Metric.sphere 0 1)
      (y := e.symm !₂[0, 0, a + k]) fun hm => by
        have e0 : foot (e (e.symm !₂[0, 0, a + k])) = 0 := by simp [foot]
        have h' := (h.graph _ (e0 ▸ hu) (by simpa [h.apply_zero] using hkη 0 hu)).1 hm
        rw [e0, h.apply_zero] at h'
        simp at h'
        exact hk.ne' h'
  set γ : ℝ → E := fun t =>
    e.symm !₂[((1 - t) • u).1, ((1 - t) • u).2, P ((1 - t) • u) + k]
  have hPd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ P ((1 - t) • u) := fun t ht =>
    (h.smooth.contDiffAt ((isOpen_disc δ).mem_nhds (hline t ht))).differentiableAt (by simp)
  have hnorm : ∀ t, ‖γ t‖ ^ 2 = footSq ((1 - t) • u) + (P ((1 - t) • u) + k) ^ 2 := fun t => by
    simp only [γ, LinearIsometryEquiv.norm_map, norm_vec_sq]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => footSq ((1 - t) • u) +
      (P ((1 - t) • u) + k) ^ 2)
      (-2 * (1 - t) * footSq u - 2 * (P ((1 - t) • u) + k) * fderiv ℝ P ((1 - t) • u) u) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => (1 - t) • u) (-u) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).smul_const u
    have h1 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 * footSq u) (-2 * (1 - t) * footSq u) t := by
      refine ((((hasDerivAt_id t).const_sub 1).pow 2).mul_const (footSq u)).congr_deriv ?_
      simp
    refine ((h1.congr_of_eventuallyEq (Eventually.of_forall fun s => footSq_smul _ _)).add
      ((((hPd t ht).hasFDerivAt.comp_hasDerivAt t hl).add_const k).pow 2)).congr_deriv ?_
    simp
    ring
  have hanti : StrictAntiOn (fun t => footSq ((1 - t) • u) + (P ((1 - t) • u) + k) ^ 2)
      (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    have hs : 0 < 1 - t := by linarith [ht.2]
    set v := (1 - t) • u with hv
    have hv0 : 0 < footSq v := footSq_pos (smul_ne_zero hs.ne' hu0)
    have hvd := hline t (Ioo_subset_Icc_self ht)
    have h1 := h.rises v hvd
    have h2 : -(C * footSq v) ≤ fderiv ℝ P v v := (abs_le.1 (h.bound v hvd)).1
    have hfs : footSq v = (1 - t) ^ 2 * footSq u := footSq_smul _ _
    have hDv : fderiv ℝ P v v = (1 - t) * fderiv ℝ P v u := by
      rw [hv, map_smul, smul_eq_mul]
    have hkC' : 0 < (μ - k * C) * footSq v := mul_pos (by linarith) hv0
    have hpos : 0 < footSq v + (P v + k) * fderiv ℝ P v v := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hk.le]
    have : 0 < (1 - t) * ((1 - t) * footSq u + (P v + k) * fderiv ℝ P v u) := by
      rw [hfs, hDv] at hpos
      linarith
    have := pos_of_mul_pos_right this hs.le
    linarith
  have hγn : StrictAntiOn (fun t => ‖γ t‖) (Icc (0 : ℝ) 1) := fun s hs t ht hst => by
    have := hanti hs ht hst
    simp only [← hnorm] at this
    exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 this
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    refine e.symm.continuous.comp_continuousOn ?_
    have hl : Continuous fun t : ℝ => (1 - t) • u := by fun_prop
    have hP : ContinuousOn (fun t : ℝ => P ((1 - t) • u) + k) (Icc (0 : ℝ) 1) :=
      (h.smooth.continuousOn.comp hl.continuousOn hline).add continuousOn_const
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j => ?_)
    fin_cases j
    exacts [hl.fst.continuousOn, hl.snd.continuousOn, hP]
  have key := Descends.of_strictAntiOn zero_le_one hγc hγn
    (X := φ.toFun 1 '' Metric.sphere 0 1) fun t ht hm => by
      have e1 : e (γ t) = !₂[((1 - t) • u).1, ((1 - t) • u).2, P ((1 - t) • u) + k] :=
        e.apply_symm_apply _
      have := (h.graph (γ t) (by rw [e1, foot_vec]; exact hline t ht)
        (by simpa [e1] using hkη _ (hline t ht))).1 hm
      rw [e1, foot_vec] at this
      simp at this
      exact hk.ne' this
  simpa [γ, h.apply_zero] using key

/-- In a chart, a point where the height has a negative first derivative or a vanishing one and a
negative second one is passed by points near it off the placed sphere, which descend below it. -/
theorem eventually_descends_below {φ : AmbientIsotopy} {s : Bool} {y₀ v : ℝ × ℝ}
    (hv : fderiv ℝ (radialHeight φ ∘ sphereChart s) y₀ v < 0 ∨
      fderiv ℝ (radialHeight φ ∘ sphereChart s) y₀ v = 0 ∧
        fderiv ℝ (fderiv ℝ (radialHeight φ ∘ sphereChart s)) y₀ v v < 0) :
    ∀ᶠ p in 𝓝 (φ.toFun 1 (sphereChart s y₀)), p ∉ φ.toFun 1 '' Metric.sphere 0 1 →
      ∃ z, Descends (φ.toFun 1 '' Metric.sphere 0 1) p z ∧
        ‖z‖ < ‖φ.toFun 1 (sphereChart s y₀)‖ := by
  set T := thickChart φ s
  set g : (ℝ × ℝ) × ℝ → ℝ := fun z => ‖T z‖ ^ 2
  have hg : ContDiff ℝ ∞ g := (contDiff_thickChart φ s).norm_sq ℝ
  set ι : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ := ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ
  have hgι : radialHeight φ ∘ sphereChart s = g ∘ ι := funext fun y => by
    simp [g, T, ι, radialHeight, thickChart_zero]
  have h1 : ∀ y, fderiv ℝ (g ∘ ι) y = (fderiv ℝ g (ι y)).comp ι := fun y =>
    ((hg.differentiable (by simp) _).hasFDerivAt.comp y ι.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (g ∘ ι)) y₀ v v =
      fderiv ℝ (fderiv ℝ g) (ι y₀) (ι v) (ι v) := by
    rw [show fderiv ℝ (g ∘ ι) = fun y => (fderiv ℝ g (ι y)).comp ι from funext h1]
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ g (ι y)) y₀ :=
      (((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable (by simp)).comp
        ι.differentiable) y₀
    rw [fderiv_clm_comp hd (differentiableAt_const ι)]
    have h3 : fderiv ℝ (fun y => fderiv ℝ g (ι y)) y₀ =
        (fderiv ℝ (fderiv ℝ g) (ι y₀)).comp ι :=
      (((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
        (by simp) _).hasFDerivAt.comp y₀ ι.hasFDerivAt).fderiv
    simp [h3]
  rw [hgι, h1, h2, ContinuousLinearMap.comp_apply] at hv
  obtain ⟨r, hr, hr'⟩ := exists_descending_direction isOpen_univ
    (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn (mem_univ (ι y₀)) hv
  obtain ⟨c, hc, hev⟩ := hr' r ⟨hr, le_rfl⟩
  have hy₀ : T (ι y₀) = φ.toFun 1 (sphereChart s y₀) := thickChart_zero φ s y₀
  have hz : (-1 : ℝ) < (ι y₀).2 := by simp [ι]
  have hw : ∀ᶠ w in 𝓝 (ι y₀), (-1 : ℝ) < w.2 :=
    continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz)
  rw [← hy₀, ← map_thickChart_nhds φ hz]
  filter_upwards [image_mem_map (inter_mem hev hw)] with p hp hX
  obtain ⟨w, ⟨⟨σ, -, hanti, hlow⟩, hw1⟩, hp⟩ := hp
  subst hp
  have hw2 : w.2 ≠ 0 := fun h => hX ((thickChart_mem_sphere_iff hw1).2 h)
  have hsnd : ∀ t : ℝ, (w + (t * σ) • ι v).2 = w.2 := fun t => by simp [ι]
  have hn : StrictAntiOn (fun t : ℝ => ‖T (w + (t * σ) • ι v)‖) (Icc 0 r) := fun a ha b hb hab =>
    pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (hanti ha hb hab)
  have key := Descends.of_strictAntiOn (X := φ.toFun 1 '' Metric.sphere 0 1)
    (γ := fun t : ℝ => T (w + (t * σ) • ι v)) hr.le
    (((contDiff_thickChart φ s).continuous.comp (by fun_prop)).continuousOn) hn
    fun t _ hm => hw2 (hsnd t ▸ (thickChart_mem_sphere_iff (by rw [hsnd]; exact hw1)).1 hm)
  refine ⟨_, by simpa using key, ?_⟩
  refine pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
  show g (w + (r * σ) • ι v) < g (ι y₀)
  linarith

/-- From a point off the placed sphere one descends to the origin or to just above a bowl of
smaller height. -/
theorem exists_descends_zero_or_bowl {φ : AmbientIsotopy}
    (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0) (hM : IsSphereMorse (radialHeight φ)) {y : E}
    (hy : y ∉ φ.toFun 1 '' Metric.sphere 0 1) :
    Descends (φ.toFun 1 '' Metric.sphere 0 1) y 0 ∨
      ∃ x e a δ η μ C P, IsBowl φ x e a δ η μ C P ∧ x ∈ sphereCritical (radialHeight φ) ∧
        a < ‖y‖ ∧ ∀ ζ > 0, ∃ k ∈ Ioo 0 ζ,
          Descends (φ.toFun 1 '' Metric.sphere 0 1) y (e.symm !₂[0, 0, a + k]) := by
  set X := φ.toFun 1 '' Metric.sphere 0 1
  have hXc : IsClosed X :=
    ((isCompact_sphere 0 1).image (φ.smooth_at 1).continuous).isClosed
  set R := {r | ∃ z, Descends X y z ∧ ‖z‖ = r}
  have hR : R.Nonempty := ⟨_, y, Descends.refl hy, rfl⟩
  have hRb : BddBelow R := ⟨0, fun r ⟨z, _, hz⟩ => hz ▸ norm_nonneg z⟩
  set r₀ := sInf R
  have hge : ∀ z, Descends X y z → r₀ ≤ ‖z‖ := fun z hz => csInf_le hRb ⟨z, hz, rfl⟩
  -- a point at which the descents stop
  obtain ⟨x₁, hx₁, hfreq⟩ : ∃ x₁, ‖x₁‖ = r₀ ∧
      ∀ U ∈ 𝓝 x₁, ∃ z ∈ U, Descends X y z := by
    have hsel : ∀ n : ℕ, ∃ z, Descends X y z ∧ ‖z‖ < r₀ + 1 / (n + 1) := fun n => by
      obtain ⟨r, ⟨z, hz, rfl⟩, hr⟩ :=
        exists_lt_of_csInf_lt hR (lt_add_of_pos_right r₀ (Nat.one_div_pos_of_nat (α := ℝ)))
      exact ⟨z, hz, hr⟩
    choose z hz hzn using hsel
    obtain ⟨x₁, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : E) ‖y‖).tendsto_subseq
      fun n => mem_closedBall_zero_iff.2 (hz n).1
    refine ⟨x₁, tendsto_nhds_unique hlim.norm ?_, fun U hU => ?_⟩
    · have h0 : Tendsto (fun n => r₀ + 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 r₀) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop).const_add r₀
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun n => hge _ (hz _)) (fun n => (hzn _).le)
    · obtain ⟨n, hn⟩ := (hlim.eventually hU).exists
      exact ⟨_, hn, hz _⟩
  by_cases hx₁X : x₁ ∈ X
  · -- the point is a minimum with a bowl
    right
    obtain ⟨x, hx, rfl⟩ := hx₁X
    obtain ⟨s, y₀, -, rfl⟩ := exists_mem_closedBall_sphereChart_eq (mem_sphere_zero_iff_norm.1 hx)
    have hno : ∀ v, ¬ (fderiv ℝ (radialHeight φ ∘ sphereChart s) y₀ v < 0 ∨
        fderiv ℝ (radialHeight φ ∘ sphereChart s) y₀ v = 0 ∧
          fderiv ℝ (fderiv ℝ (radialHeight φ ∘ sphereChart s)) y₀ v v < 0) := fun v hv => by
      obtain ⟨z, hzU, hz⟩ := hfreq _ (eventually_descends_below hv)
      obtain ⟨w, hw, hwn⟩ := hzU hz.notMem_right
      have := hge _ (hz.trans hw)
      linarith
    have hcrit : fderiv ℝ (radialHeight φ ∘ sphereChart s) y₀ = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h₁ := not_or.1 (hno v)
      have h₂ := not_or.1 (hno (-v))
      simp only [map_neg, not_lt] at h₁ h₂
      simp only [zero_apply]
      linarith [h₁.1, h₂.1]
    have hpos : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (radialHeight φ ∘ sphereChart s)) y₀ v v := fun v => by
      by_contra h
      exact hno v (.inr ⟨by rw [hcrit]; rfl, not_le.1 h⟩)
    obtain ⟨e, a, δ, η, μ, C, P, hb⟩ :=
      exists_isBowl hM (hne _ (norm_sphereChart s y₀)) hcrit hpos
    set x₀ := φ.toFun 1 (sphereChart s y₀)
    have ha0 : 0 < a := hb.height_pos.trans hb.height_lt
    have ha : a = r₀ := by
      refine (pow_left_inj₀ ha0.le (hx₁ ▸ norm_nonneg _) two_ne_zero).1 ?_
      rw [← hx₁, ← e.norm_map x₀, hb.apply_eq, norm_vec_sq (0, 0)]
      simp [footSq]
    refine ⟨sphereChart s y₀, e, a, δ, η, μ, C, P, hb, mem_iUnion.2 ⟨s, y₀, hcrit, rfl⟩, ?_, ?_⟩
    · refine lt_of_le_of_ne (ha ▸ hge y (Descends.refl hy)) fun he => hy ?_
      have hxy : x₀ = y := by
        by_contra hne'
        obtain ⟨w, hw, hwd⟩ := hfreq _ (isOpen_compl_singleton.mem_nhds hne')
        exact hw (hwd.eq_of_norm_eq (le_antisymm hwd.1 (he ▸ ha ▸ hge w hwd)))
      exact hxy ▸ mem_image_of_mem _ hx
    intro ζ hζ
    set η' := η / 4 with hη'def
    have hη' : 0 < η' := div_pos hb.height_pos (by norm_num)
    obtain ⟨K, hK, hKC, hKζ, hKη⟩ : ∃ K > 0, K * C < μ ∧ K ≤ ζ ∧ K ≤ η' := by
      refine ⟨min (μ / (C + 1)) (min ζ η'), lt_min (div_pos hb.slope_pos (by
        linarith [hb.const_nonneg])) (lt_min hζ hη'), ?_, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
      calc min (μ / (C + 1)) (min ζ η') * C ≤ μ / (C + 1) * C :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hb.const_nonneg
        _ < μ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [hb.const_nonneg])]
            linarith [hb.slope_pos]
    -- the box in which the graph stays near the minimum
    have hP : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), footSq u < δ ^ 2 ∧ |P u - a| < η' := by
      have h0 : footSq (0 : ℝ × ℝ) < δ ^ 2 := by simp [footSq, hb.radius_pos.ne', sq_pos_iff]
      refine Filter.inter_mem ((isOpen_disc δ).mem_nhds h0)
        (((hb.smooth.continuousOn.continuousAt ((isOpen_disc δ).mem_nhds h0)).sub
          continuousAt_const).abs.preimage_mem_nhds (Iio_mem_nhds ?_))
      simp [hb.apply_zero, hη']
    obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1 hP
    have hbig : ∀ u, footSq u < ρ ^ 2 → footSq u < δ ^ 2 ∧ |P u - a| < η' := fun u hu =>
      hρP (by
        rw [dist_zero_right]
        exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1
          ((sq_norm_le_footSq u).trans_lt hu))
    -- the approaching points
    have h0 : footSq (0 : ℝ × ℝ) < δ ^ 2 := by simpa [footSq] using pow_pos hb.radius_pos 2
    have hbox : ∀ᶠ p in 𝓝 x₀, footSq (foot (e p)) < ρ ^ 2 ∧ footSq (foot (e p)) < η' ^ 2 ∧
        |e p 2 - a| < η' ∧ |e p 2 - P (foot (e p))| < K := by
      have hf : Tendsto (fun p => foot (e p)) (𝓝 x₀) (𝓝 (0 : ℝ × ℝ)) := by
        have := (foot.continuous.comp e.continuous).tendsto x₀
        rwa [comp_apply, show foot (e x₀) = 0 by simp [x₀, hb.apply_eq, foot]] at this
      have hsq : Tendsto (fun p => footSq (foot (e p))) (𝓝 x₀) (𝓝 0) := by
        have := (contDiff_footSq.continuous.tendsto _).comp hf
        rwa [show footSq (0 : ℝ × ℝ) = 0 by simp [footSq]] at this
      have h2 : Tendsto (fun p => e p 2) (𝓝 x₀) (𝓝 a) := by
        have := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp e.continuous).tendsto x₀
        simpa [x₀, hb.apply_eq, Function.comp_def] using this
      have h3 : Tendsto (fun p => P (foot (e p))) (𝓝 x₀) (𝓝 a) := by
        have := (hb.smooth.continuousOn.continuousAt ((isOpen_disc δ).mem_nhds h0)).tendsto.comp hf
        simpa [hb.apply_zero, Function.comp_def] using this
      exact (hsq.eventually (gt_mem_nhds (pow_pos hρ 2))).and
        ((hsq.eventually (gt_mem_nhds (pow_pos hη' 2))).and
          (((h2.sub_const a).abs.eventually (gt_mem_nhds (by simpa using hη'))).and
            ((h2.sub h3).abs.eventually (gt_mem_nhds (by simpa using hK)))))
    obtain ⟨z, ⟨hzρ, hzη, hz2, hzK⟩, hzd⟩ := hfreq _ hbox
    obtain ⟨hzδ, hzP⟩ := hbig _ hzρ
    set u := foot (e z) with hu
    have hzu : e z = !₂[u.1, u.2, e z 2] := by
      ext j; fin_cases j <;> simp [hu, foot]
    -- vertical motion inside the box
    have hvert : ∀ z₁ z₂ : ℝ, z₂ ≤ z₁ → (∀ w ∈ Icc z₂ z₁, |w - a| < η ∧ w ≠ P u) →
        Descends X (e.symm !₂[u.1, u.2, z₁]) (e.symm !₂[u.1, u.2, z₂]) := by
      intro z₁ z₂ h12 hw
      have hn : ∀ w, ‖e.symm !₂[u.1, u.2, w]‖ ^ 2 = footSq u + w ^ 2 := fun w => by
        simp [norm_sq_eq_foot, foot]
      have key := Descends.of_strictAntiOn (X := X) (a := -z₁) (b := -z₂)
        (γ := fun w => e.symm !₂[u.1, u.2, -w]) (by linarith)
        (e.symm.continuous.comp (by fun_prop)).continuousOn (fun p hp q hq hpq => by
          refine pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
          rw [hn, hn]
          have := (abs_lt.1 (hw (-q) ⟨by linarith [hq.2], by linarith [hq.1]⟩).1).1
          nlinarith [hb.height_lt])
        fun w hwI hm => by
          have hw' := hw (-w) ⟨by linarith [hwI.2], by linarith [hwI.1]⟩
          refine hw'.2 ?_
          simpa [foot] using (hb.graph _ (by simpa [foot] using hzδ) (by simpa using hw'.1)).1 hm
      simpa using key
    have hze : e.symm !₂[u.1, u.2, e z 2] = z := by rw [← hzu, e.symm_apply_apply]
    rcases lt_trichotomy (e z 2) (P u) with hlt | heq | hgt
    · exfalso
      have hd := hvert (e z 2) (e z 2 - 2 * η') (by linarith) fun w hw =>
        ⟨abs_lt.2 ⟨by linarith [hw.1, (abs_lt.1 hz2).1], by
          linarith [hw.2, (abs_lt.1 hz2).2, hb.height_pos]⟩, by linarith [hw.2]⟩
      rw [hze] at hd
      have h1 := pow_le_pow_left₀ ha0.le (ha ▸ hge _ (hzd.trans hd)) 2
      rw [LinearIsometryEquiv.norm_map, norm_vec_sq] at h1
      have hlow := (abs_lt.1 hz2).1
      have hhigh := (abs_lt.1 hz2).2
      have hηa : η' < a := by linarith [hb.height_lt, hb.height_pos]
      have hb2 : (e z 2 - 2 * η') ^ 2 ≤ (a - η') ^ 2 :=
        pow_le_pow_left₀ (by linarith [hb.height_lt, hb.height_pos]) (by linarith) 2
      nlinarith
    · exact absurd ((hb.graph z hzδ (by linarith [abs_nonneg (e z 2 - a)])).2 heq)
        hzd.notMem_right
    · set k := e z 2 - P u with hk
      have hk0 : 0 < k := sub_pos.2 hgt
      have hkK : k < K := (le_abs_self _).trans_lt hzK
      have hbox' : IsBowl φ (sphereChart s y₀) e a (min ρ δ) η μ C P := by
        have hsub : ∀ w, footSq w < min ρ δ ^ 2 → footSq w < δ ^ 2 := fun w hw =>
          hw.trans_le (pow_le_pow_left₀ (le_min hρ.le hb.radius_pos.le) (min_le_right _ _) 2)
        exact { hb with
          radius_pos := lt_min hρ hb.radius_pos
          smooth := hb.smooth.mono hsub
          window := fun w hw => hb.window w (hsub w hw)
          graph := fun p hp => hb.graph p (hsub _ hp)
          rises := fun w hw => hb.rises w (hsub w hw)
          bound := fun w hw => hb.bound w (hsub w hw) }
      have hd := hbox'.descends_axis (u := u)
        (by rcases min_choice ρ δ with h | h <;> rw [h] <;> assumption) hk0
        ((mul_le_mul_of_nonneg_right hkK.le hb.const_nonneg).trans_lt hKC) fun w hw => by
          have := (hbig w (hw.trans_le (pow_le_pow_left₀ (le_min hρ.le hb.radius_pos.le)
            (min_le_left _ _) 2))).2
          exact abs_lt.2 ⟨by linarith [(abs_lt.1 this).1, hb.height_pos],
            by linarith [(abs_lt.1 this).2]⟩
      rw [show P u + k = e z 2 by rw [hk]; ring, hze] at hd
      exact ⟨k, ⟨hk0, hkK.trans_le hKζ⟩, hzd.trans hd⟩
  · -- otherwise the descents reach the origin
    left
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hXc.isOpen_compl.mem_nhds hx₁X)
    obtain ⟨z, hz, hzd⟩ := hfreq _ (Metric.ball_mem_nhds x₁ (half_pos hε))
    have hnear : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * ‖z‖ ≤ ε / 2 → t • z ∉ X := fun t ht htz => by
      refine hball ?_
      rw [Metric.mem_ball] at hz ⊢
      calc dist (t • z) x₁ ≤ dist (t • z) z + dist z x₁ := dist_triangle _ _ _
        _ < ε := by
          rw [dist_eq_norm, show t • z - z = -((1 - t) • z) by simp [sub_smul], norm_neg,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
          linarith
    by_cases hsmall : ‖z‖ ≤ ε / 2
    · have hd := Descends.smul (X := X) (y := z) (left_mem_Icc.2 zero_le_one) fun t ht =>
        hnear t ht ((mul_le_of_le_one_left (norm_nonneg z) (by linarith [ht.1])).trans hsmall)
      rw [zero_smul] at hd
      exact hzd.trans hd
    · exfalso
      set t₀ := 1 - ε / 2 / ‖z‖ with ht₀
      have hz0 : 0 < ‖z‖ := by linarith [not_le.1 hsmall]
      have ht : t₀ ∈ Icc (0 : ℝ) 1 := by
        constructor
        · rw [ht₀, sub_nonneg, div_le_one hz0]; linarith [not_le.1 hsmall]
        · rw [ht₀, sub_le_self_iff]; positivity
      have hd := Descends.smul (X := X) (y := z) ht fun t ht' => hnear t ⟨ht.1.trans ht'.1, ht'.2⟩ (by
        calc (1 - t) * ‖z‖ ≤ (1 - t₀) * ‖z‖ :=
              mul_le_mul_of_nonneg_right (by linarith [ht'.1]) hz0.le
          _ = ε / 2 := by rw [ht₀]; field_simp; ring)
      have := hge _ (hzd.trans hd)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, ht₀, sub_mul, one_mul,
        div_mul_cancel₀ _ hz0.ne'] at this
      have hh := norm_sub_norm_le z x₁
      rw [← dist_eq_norm, hx₁] at hh
      linarith [Metric.mem_ball.1 hz]

end BridgeSphere

end Canon
