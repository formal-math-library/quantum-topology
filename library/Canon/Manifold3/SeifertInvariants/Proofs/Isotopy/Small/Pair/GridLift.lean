/-
A circle on an unrolled level, lifted and cut at its crossings with the level lines.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.Returns
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.StripArcs
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.GridCover
import Canon.MarkedSurface.Skein

/-!
# The lift of a circle

A circle of the level off the curve that crosses the unrolled circle at two points or more, each
time from one side to the other, lifts to a cut line with as many crossings in a period. Read
backwards, its crossings go the other way.

## Main results

* `Manifold3.SeifertIsotopy.UnrolledPosition.exists_cutLine`
* `Manifold3.SeifertIsotopy.CutLine.reverse`
-/

open Set Function Topology Filter

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {L F c c₂ : Set M} {Ψ : ℝ × ℝ → M}

/-- A transverse circle crosses the level lines from one side to the other. -/
theorem UnrolledPosition.im_changes_sign (hΨ : UnrolledPosition L F c₂ cutData Ψ) (hFL : F ⊆ L)
    (htr : MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' c₂ : Set F) (Subtype.val ⁻¹' c))
    {lift : C(ℝ, CutPlane)} (hmem : ∀ t, (hΨ.cover (lift t) : M) ∈ c)
    (hinj : ∀ t u, hΨ.cover (lift t) = hΨ.cover (lift u) → ∃ n : ℤ, t = u + n)
    {t₀ : ℝ} {k : ℤ} (hk : (lift t₀).1.im = k) :
    ∃ δ > 0, ∀ t₁ ∈ Ioo (t₀ - δ) t₀, ∀ t₂ ∈ Ioo t₀ (t₀ + δ),
      ((lift t₁).1.im - k) * ((lift t₂).1.im - k) < 0 := by
  set z₀ := (lift t₀).1
  have hcov := hΨ.isCoveringMap_cover hFL
  have hlev : ∀ z : CutPlane, (hΨ.cover z : M) ∈ c₂ ↔ ∃ n : ℤ, z.1.im = n := fun z =>
    hΨ.preimage_level _ fun h => z.2 (mem_holes_cutData_iff.1 h)
  obtain ⟨e, hpe, he0, heK, heL⟩ :=
    htr.1 (hΨ.cover (lift t₀)) ⟨(hlev _).2 ⟨k, hk⟩, hmem t₀⟩ (notMem_empty _)
  -- a ball on which the chart is defined
  have hnear : ∀ᶠ z in 𝓝 (lift t₀), hΨ.cover z ∈ e.source :=
    hcov.continuous.continuousAt (e.open_source.mem_nhds hpe)
  obtain ⟨V, hVsub, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hnear
  obtain ⟨W, hWo, hWV⟩ := isOpen_induced_iff.1 hVo
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hWo z₀ (by rw [← hWV] at hzV; exact hzV)
  set r := min ρ (1 / 4)
  have hr : 0 < r := lt_min hρ (by norm_num)
  have hzim : ∀ {z : ℂ}, z ∈ Metric.ball z₀ r → |z.im - k| < 1 / 4 := fun {z} hz => by
    have h2 := (Complex.abs_im_le_norm (z - z₀)).trans_lt
      ((mem_ball_iff_norm.1 hz).trans_le (min_le_right _ _))
    rwa [Complex.sub_im, hk] at h2
  have hncentre : ∀ {z : ℂ}, z ∈ Metric.ball z₀ r → ¬ IsCentre z := fun {z} hz ⟨_, m, hm⟩ => by
    have h2 := hzim hz
    rw [hm, abs_lt] at h2
    have a : ((2 * m : ℤ) : ℝ) < (2 * k : ℤ) := by push_cast; linarith
    have b : ((2 * k - 2 : ℤ) : ℝ) < (2 * m : ℤ) := by push_cast; linarith
    rw [Int.cast_lt] at a b
    omega
  set B : Set CutPlane := Subtype.val ⁻¹' Metric.ball z₀ r
  have hBsrc : ∀ z ∈ B, hΨ.cover z ∈ e.source := fun z hz => hVsub <| by
    rw [← hWV]
    exact hball (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hBo : IsOpen B := Metric.isOpen_ball.preimage continuous_subtype_val
  set g : CutPlane → ℂ := fun z => e (hΨ.cover z)
  have hg : ContinuousOn g B := e.continuousOn.comp hcov.continuous.continuousOn hBsrc
  have hzero : ∀ z ∈ B, (g z).im = 0 ↔ z.1.im = k := fun z hz => by
    constructor
    · intro h0
      obtain ⟨q, ⟨hq, hqs⟩, hqe⟩ := heK.ge (show g z ∈ {w : ℂ | w.im = 0} ∩ e.target from
        ⟨h0, e.map_source (hBsrc z hz)⟩)
      obtain ⟨n, hn⟩ := (hlev z).1 (e.injOn hqs (hBsrc z hz) hqe ▸ hq)
      have h2 := hzim hz
      rw [hn, abs_lt] at h2
      have a : ((n : ℤ) : ℝ) < (k + 1 : ℤ) := by push_cast; linarith
      have b : ((k - 1 : ℤ) : ℝ) < (n : ℤ) := by push_cast; linarith
      rw [Int.cast_lt] at a b
      rw [hn, show n = k by omega]
    · intro h
      exact (heK.le ⟨_, ⟨(hlev z).2 ⟨k, h⟩, hBsrc z hz⟩, rfl⟩).1
  -- each half of the ball has one sign
  have hhalf : ∀ S : Set ℂ, Convex ℝ S → (∀ z ∈ S, z.im ≠ k) →
      (∀ z ∈ B, z.1 ∈ S → 0 < (g z).im) ∨ ∀ z ∈ B, z.1 ∈ S → (g z).im < 0 := by
    intro S hS hSk
    by_contra hne
    push Not at hne
    obtain ⟨⟨x, hx, hxS, hx'⟩, y, hy, hyS, hy'⟩ := hne
    set T : Set CutPlane := Subtype.val ⁻¹' (Metric.ball z₀ r ∩ S)
    have hpre : IsPreconnected T := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      have himg : ((↑) : CutPlane → ℂ) '' T = Metric.ball z₀ r ∩ S := subset_antisymm
        (image_subset_iff.2 fun _ h => h) fun z hz => ⟨⟨z, hncentre hz.1⟩, hz, rfl⟩
      exact (congrArg IsPreconnected himg).mpr ((convex_ball _ _).inter hS).isPreconnected
    obtain ⟨w, hw, hw0⟩ := hpre.intermediate_value (a := x) (b := y) ⟨hx, hxS⟩ ⟨hy, hyS⟩
      (Complex.continuous_im.comp_continuousOn (hg.mono fun z hz => hz.1)) ⟨hx', hy'⟩
    exact hSk _ hw.2 ((hzero w hw.1).1 hw0)
  -- the two halves have opposite signs
  have hkey : ∀ z ∈ B, ∀ z' ∈ B, z.1.im < k → (k : ℝ) < z'.1.im → (g z).im * (g z').im < 0 := by
    intro z hz z' hz' hzk hzk'
    rcases hhalf {w | w.im < k} (convex_halfSpace_im_lt _) (fun w hw => ne_of_lt hw) with
      hlo | hlo <;>
      rcases hhalf {w | (k : ℝ) < w.im} (convex_halfSpace_im_gt _) (fun w hw => ne_of_gt hw) with
        hhi | hhi
    rotate_left
    · exact mul_neg_of_pos_of_neg (hlo z hz hzk) (hhi z' hz' hzk')
    · exact mul_neg_of_neg_of_pos (hlo z hz hzk) (hhi z' hz' hzk')
    all_goals
      exfalso
      have hopen : IsOpen (g '' B) := by
        rw [show g '' B = e '' (hΨ.cover '' B) from image_comp e hΨ.cover B]
        exact e.isOpen_image_of_subset_source (hΨ.isOpenMap_cover hFL _ hBo)
          (image_subset_iff.2 hBsrc)
      have h0 : (0 : ℂ) ∈ g '' B := ⟨lift t₀, Metric.mem_ball_self hr, he0⟩
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hopen 0 h0
    · obtain ⟨w, hw, hwe⟩ := hεsub (show (⟨0, ε / 2⟩ : ℂ) ∈ Metric.ball 0 ε by
        rw [mem_ball_zero_iff]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        simp [abs_of_pos (half_pos hε)]; linarith)
      have hwim : 0 < (g w).im := by rw [hwe]; exact half_pos hε
      rcases lt_trichotomy w.1.im (k : ℝ) with h | h | h
      · exact lt_asymm hwim (hlo w hw h)
      · exact hwim.ne' ((hzero w hw).2 h)
      · exact lt_asymm hwim (hhi w hw h)
    · obtain ⟨w, hw, hwe⟩ := hεsub (show (⟨0, -(ε / 2)⟩ : ℂ) ∈ Metric.ball 0 ε by
        rw [mem_ball_zero_iff]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        simp [abs_of_pos (half_pos hε)]; linarith)
      have hwim : (g w).im < 0 := by rw [hwe]; exact neg_lt_zero.2 (half_pos hε)
      rcases lt_trichotomy w.1.im (k : ℝ) with h | h | h
      · exact lt_asymm hwim (hlo w hw h)
      · exact hwim.ne ((hzero w hw).2 h)
      · exact lt_asymm hwim (hhi w hw h)
  -- along the circle
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1
    (lift.continuous.continuousAt (hBo.mem_nhds (Metric.mem_ball_self hr)) :
      lift ⁻¹' B ∈ 𝓝 t₀)
  refine ⟨min δ (1 / 3), lt_min hδ (by norm_num), fun t₁ h1 t₂ h2 => ?_⟩
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  have hmδ := min_le_left δ (1 / 3)
  have hm3 := min_le_right δ (1 / 3)
  have hI : ∀ t ∈ Icc t₁ t₂, lift t ∈ B := fun t ht => hδB <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hre : ∀ t ∈ Icc t₁ t₂, (g (lift t)).re = 0 := fun t ht =>
    (heL.le ⟨_, ⟨hmem t, hBsrc _ (hI t ht)⟩, rfl⟩).1
  set φ : ℝ → ℝ := fun t => (g (lift t)).im
  have hφi : InjOn φ (Icc t₁ t₂) := fun t ht u hu h => by
    have e' : g (lift t) = g (lift u) := Complex.ext ((hre t ht).trans (hre u hu).symm) h
    obtain ⟨n, hn⟩ := hinj t u (e.injOn (hBsrc _ (hI t ht)) (hBsrc _ (hI u hu)) e')
    have a : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [ht.1, hu.2]
    have b : (n : ℝ) < (1 : ℤ) := by push_cast; linarith [ht.2, hu.1]
    rw [Int.cast_lt] at a b
    rw [hn, show n = 0 by omega, Int.cast_zero, add_zero]
  have hφc : ContinuousOn φ (Icc t₁ t₂) :=
    Complex.continuous_im.comp_continuousOn (hg.comp lift.continuous.continuousOn hI)
  have hφ0 : φ t₀ = 0 := by simp only [φ, g, he0, Complex.zero_im]
  have hle : t₁ ≤ t₂ := by linarith
  have hm1 : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.2 hle
  have hm2 : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 hle
  have hm0 : t₀ ∈ Icc t₁ t₂ := ⟨h1b.le, h2a.le⟩
  have hopp : φ t₁ * φ t₂ < 0 := by
    rcases hφc.strictMonoOn_of_injOn_Icc' hle hφi with hm | hm
    · exact mul_neg_of_neg_of_pos (hφ0 ▸ hm hm1 hm0 h1b) (hφ0 ▸ hm hm0 hm2 h2a)
    · exact mul_neg_of_pos_of_neg (hφ0 ▸ hm hm1 hm0 h1b) (hφ0 ▸ hm hm0 hm2 h2a)
  have hne : ∀ t ∈ Icc t₁ t₂, φ t ≠ 0 → (lift t).1.im ≠ k := fun t ht h0 hk' =>
    h0 ((hzero _ (hI t ht)).2 hk')
  have hne1 := hne t₁ hm1 (left_ne_zero_of_mul hopp.ne)
  have hne2 := hne t₂ hm2 (right_ne_zero_of_mul hopp.ne)
  rcases hne1.lt_or_gt with a | a <;> rcases hne2.lt_or_gt with b | b
  · exfalso
    rcases hhalf {w | w.im < k} (convex_halfSpace_im_lt _) (fun w hw => ne_of_lt hw) with h | h
    · exact absurd hopp (not_lt.2 (mul_pos (h _ (hI _ hm1) a) (h _ (hI _ hm2) b)).le)
    · exact absurd hopp (not_lt.2 (mul_pos_of_neg_of_neg (h _ (hI _ hm1) a) (h _ (hI _ hm2) b)).le)
  · exact mul_neg_of_neg_of_pos (sub_neg.2 a) (sub_pos.2 b)
  · exact mul_neg_of_pos_of_neg (sub_pos.2 a) (sub_neg.2 b)
  · exfalso
    rcases hhalf {w | (k : ℝ) < w.im} (convex_halfSpace_im_gt _) (fun w hw => ne_of_gt hw) with
      h | h
    · exact absurd hopp (not_lt.2 (mul_pos (h _ (hI _ hm1) a) (h _ (hI _ hm2) b)).le)
    · exact absurd hopp (not_lt.2 (mul_pos_of_neg_of_neg (h _ (hI _ hm1) a) (h _ (hI _ hm2) b)).le)

/-- **The lift of a transverse circle as a cut line.** -/
theorem UnrolledPosition.exists_cutLine (hΨ : UnrolledPosition L F c₂ cutData Ψ) (hFL : F ⊆ L)
    (hc : ∃ e : C(Circle, M), Injective e ∧ range e = c) (hcF : c ⊆ F) (hfin : (c ∩ c₂).Finite)
    (htwo : (c ∩ c₂).Nontrivial)
    (htr : MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' c₂ : Set F) (Subtype.val ⁻¹' c)) :
    ∃ ℓ s row N v, CutLine ℓ s row N v ∧ 2 ≤ N ∧
      ∀ z, ¬ IsCentre z → (IsLinePoint ℓ z ↔ Ψ (z.re, z.im) ∈ c) := by
  obtain ⟨e, he, rfl⟩ := hc
  let f : C(ℝ, F) := ⟨fun t => ⟨e (Circle.exp (2 * Real.pi * t)), hcF (mem_range_self _)⟩,
    by fun_prop⟩
  have hcov := hΨ.isCoveringMap_cover hFL
  have : SimplyConnectedSpace ℝ := inferInstance
  obtain ⟨z0, hz0⟩ := hΨ.surjective_cover (f 0)
  obtain ⟨lift, ⟨-, hl⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f 0 z0 hz0
  have hlt : ∀ t, hΨ.cover (lift t) = f t := fun t => congrFun hl t
  have hf : ∀ t u, f t = f u ↔ ∃ n : ℤ, t = u + n := fun t u => by
    simp only [f, ContinuousMap.coe_mk, Subtype.mk.injEq, he.eq_iff, Circle.exp_eq_exp]
    have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by
        refine mul_left_cancel₀ hπ.ne' ?_
        rw [hn]; ring⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, by ring⟩
  obtain ⟨v, hv⟩ := hΨ.cover_eq_iff.1 ((hlt 0).trans (((hf 0 1).2 ⟨-1, by norm_num⟩).trans
    (hlt 1).symm))
  set ℓ : ℝ → ℂ := fun t => (lift t).1
  have hℓc : Continuous ℓ := continuous_subtype_val.comp lift.continuous
  have hadd : ∀ t, ℓ (t + 1) = ℓ t + gridShift v := by
    let A : C(ℝ, CutPlane) := ⟨fun t => lift (t + 1), by fun_prop⟩
    let B : C(ℝ, CutPlane) := ⟨fun t => ⟨ℓ t + gridShift v, fun h =>
      (lift t).2 (isCentre_add_gridShift.1 h)⟩, (hℓc.add continuous_const).subtype_mk _⟩
    have key := hcov.eq_of_comp_eq A.continuous B.continuous (funext fun t => by
      show hΨ.cover (lift (t + 1)) = hΨ.cover _
      rw [hlt, (hf (t + 1) t).2 ⟨1, by norm_num⟩, ← hlt, hΨ.cover_eq_iff]
      exact ⟨v, rfl⟩) 0 (Subtype.ext (by
      show (lift (0 + 1)).1 = _
      rw [zero_add]
      exact hv))
    exact fun t => congrArg Subtype.val (congrFun key t)
  have hlev : ∀ t, (f t : M) ∈ c₂ ↔ ∃ n : ℤ, (ℓ t).im = n := fun t => by
    rw [← hlt]
    exact hΨ.preimage_level _ fun h => (lift t).2 (mem_holes_cutData_iff.1 h)
  -- the crossing times
  set X : Set ℝ := {x | ∃ n : ℤ, (ℓ (x / 2)).im = n}
  have hsur : ∀ p ∈ range e, ∃ t, (f t : M) = p := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = w := ⟨_, Circle.exp_arg w⟩
    exact ⟨a / (2 * Real.pi), by simp only [f, ContinuousMap.coe_mk]; congr 2; field_simp⟩
  have hXfin : (X ∩ Ico 0 2).Finite := by
    refine Set.Finite.of_finite_image (f := fun x => (f (x / 2) : M))
      (hfin.subset ?_) fun a ha b hb hab => ?_
    · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
      exact ⟨mem_range_self _, (hlev _).2 hx⟩
    · obtain ⟨n, hn⟩ := (hf _ _).1 (Subtype.ext hab)
      have a1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [ha.2.1, hb.2.2]
      have a2 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith [ha.2.2, hb.2.1]
      rw [Int.cast_lt] at a1 a2
      rw [show n = 0 by omega, Int.cast_zero, add_zero] at hn
      linarith
  have hXper : ∀ x (q : ℤ), x ∈ X → x + 2 * q ∈ X := by
    rintro x q ⟨n, hn⟩
    have h2 := (hlev (x / 2 + q)).1 (by
      rw [(hf (x / 2 + q) (x / 2)).2 ⟨q, rfl⟩]; exact (hlev _).2 ⟨n, hn⟩)
    show ∃ m : ℤ, (ℓ ((x + 2 * q) / 2)).im = m
    rwa [show (x + 2 * (q : ℝ)) / 2 = x / 2 + q by ring]
  obtain ⟨p, hp, q, hq, hpq⟩ := htwo
  obtain ⟨tp, htp⟩ := hsur p hp.1
  obtain ⟨tq, htq⟩ := hsur q hq.1
  have hpX : 2 * tp ∈ X := by
    have h2 := (hlev tp).1 (htp ▸ hp.2)
    rwa [← mul_div_cancel_left₀ tp (two_ne_zero (α := ℝ))] at h2
  have hqX : 2 * tq ∈ X := by
    have h2 := (hlev tq).1 (htq ▸ hq.2)
    rwa [← mul_div_cancel_left₀ tq (two_ne_zero (α := ℝ))] at h2
  obtain ⟨N, x, hN, hx, hrange, hxadd⟩ := exists_periodic_enum hXfin hXper ⟨_, hpX⟩
  set s : ℤ → ℝ := fun i => x i / 2
  have hs : StrictMono s := fun a b h => div_lt_div_of_pos_right (hx h) two_pos
  have hsmem : ∀ i, ∃ n : ℤ, (ℓ (s i)).im = n := fun i => hrange.le (mem_range_self i)
  have hsall : ∀ t, (∃ n : ℤ, (ℓ t).im = n) → ∃ i, t = s i := fun t ht => by
    obtain ⟨i, hi⟩ := hrange.ge (show 2 * t ∈ X by
      show ∃ n : ℤ, (ℓ (2 * t / 2)).im = n
      rwa [mul_div_cancel_left₀ t two_ne_zero])
    exact ⟨i, by simp only [s, hi]; ring⟩
  have hfree : ∀ i, ∀ t ∈ Ioo (s i) (s (i + 1)), ∀ n : ℤ, (ℓ t).im ≠ n := fun i t ht n hn => by
    obtain ⟨j, rfl⟩ := hsall t ⟨n, hn⟩
    have a := hs.lt_iff_lt.1 ht.1
    have b := hs.lt_iff_lt.1 ht.2
    omega
  set row : ℤ → ℤ := fun i => ⌊(ℓ ((s i + s (i + 1)) / 2)).im⌋
  have hbetween : ∀ i, ∀ t ∈ Ioo (s i) (s (i + 1)),
      (row i : ℝ) < (ℓ t).im ∧ (ℓ t).im < row i + 1 := by
    intro i t ht
    set m := (s i + s (i + 1)) / 2
    have hlti := hs (lt_add_one i)
    have hm : m ∈ Ioo (s i) (s (i + 1)) := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    have hc : ContinuousOn (fun u => (ℓ u).im) (Ioo (s i) (s (i + 1))) :=
      (Complex.continuous_im.comp hℓc).continuousOn
    have hlo : (row i : ℝ) < (ℓ m).im :=
      lt_of_le_of_ne (Int.floor_le _) fun e' => hfree i m hm _ e'.symm
    have hhi : (ℓ m).im < row i + 1 := Int.lt_floor_add_one _
    constructor
    · by_contra hle
      obtain ⟨u, hu, hu'⟩ := isPreconnected_Ioo.intermediate_value ht hm hc
        ⟨not_lt.1 hle, hlo.le⟩
      exact hfree i u hu _ hu'
    · by_contra hle
      obtain ⟨u, hu, hu'⟩ := isPreconnected_Ioo.intermediate_value hm ht hc
        ⟨hhi.le, not_lt.1 hle⟩
      exact hfree i u hu (row i + 1) (hu'.trans (by push_cast; ring))
  have hrowne : ∀ i, row i ≠ row (i + 1) := by
    intro i hrow
    obtain ⟨k, hk⟩ := hsmem (i + 1)
    obtain ⟨δ, hδ, hsign⟩ := hΨ.im_changes_sign hFL htr (lift := lift)
      (fun t => by rw [hlt]; exact mem_range_self _)
      (fun t u h => (hf t u).1 (by rw [← hlt, ← hlt, h])) hk
    have a := hs (lt_add_one i)
    have b := hs (lt_add_one (i + 1))
    set d := min (δ / 2) (min (s (i + 1) - s i) (s (i + 1 + 1) - s (i + 1)) / 2)
    have hd : 0 < d := lt_min (half_pos hδ) (half_pos (lt_min (sub_pos.2 a) (sub_pos.2 b)))
    have d1 : d ≤ δ / 2 := min_le_left _ _
    have d2 : d ≤ (s (i + 1) - s i) / 2 := (min_le_right _ _).trans
      (by linarith [min_le_left (s (i + 1) - s i) (s (i + 1 + 1) - s (i + 1))])
    have d3 : d ≤ (s (i + 1 + 1) - s (i + 1)) / 2 := (min_le_right _ _).trans
      (by linarith [min_le_right (s (i + 1) - s i) (s (i + 1 + 1) - s (i + 1))])
    have key := hsign (s (i + 1) - d) ⟨by linarith, by linarith⟩ (s (i + 1) + d)
      ⟨by linarith, by linarith⟩
    obtain ⟨l1, u1⟩ := hbetween i (s (i + 1) - d) ⟨by linarith, by linarith⟩
    obtain ⟨l2, u2⟩ := hbetween (i + 1) (s (i + 1) + d) ⟨by linarith, by linarith⟩
    rw [← hrow] at l2 u2
    change ((ℓ (s (i + 1) - d)).im - k) * ((ℓ (s (i + 1) + d)).im - k) < 0 at key
    rcases le_or_gt k (row i) with hle | hlt'
    · have hle' : (k : ℝ) ≤ row i := by exact_mod_cast hle
      exact lt_asymm key (mul_pos (by linarith) (by linarith))
    · have hle' : (row i : ℝ) + 1 ≤ k := by exact_mod_cast hlt'
      exact lt_asymm key (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  refine ⟨ℓ, s, row, N, v, ⟨hℓc, fun t => (lift t).2, hadd, fun t u w h => ?_, hN, hs,
    fun i => by simp only [s, hxadd]; ring, hsmem, hbetween, hrowne⟩, ?_, fun z hz => ?_⟩
  · refine (hf t u).1 ?_
    rw [← hlt, ← hlt]
    exact (hΨ.cover_eq_iff.2 ⟨w, h⟩).symm
  · by_contra hlt2
    obtain rfl : N = 1 := by omega
    obtain ⟨i, hi⟩ := hrange.ge hpX
    obtain ⟨j, hj⟩ := hrange.ge hqX
    have hall : ∀ m : ℤ, x m = x 0 + 2 * m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [show x ((m : ℤ) + 1) = x m + 2 from hxadd m, ih]; push_cast; ring
      | pred m ih =>
        have := hxadd (-(m : ℤ) - 1)
        push_cast at this
        rw [sub_add_cancel, ih] at this
        push_cast at this ⊢
        linarith
    rw [hall] at hi hj
    exact hpq (htp ▸ htq ▸ congrArg Subtype.val
      ((hf tp tq).2 ⟨i - j, by push_cast; linarith⟩))
  · constructor
    · rintro ⟨t, w, rfl⟩
      show (hΨ.cover ⟨_, hz⟩ : M) ∈ _
      rw [← (hΨ.cover_eq_iff (z := lift t) (w := ⟨_, hz⟩)).2 ⟨w, rfl⟩, hlt]
      exact mem_range_self _
    · intro hzc
      obtain ⟨t, ht⟩ := hsur _ hzc
      obtain ⟨w, hw⟩ := (hΨ.cover_eq_iff (z := lift t) (w := ⟨z, hz⟩)).1
        ((hlt t).trans (Subtype.ext ht))
      exact ⟨t, w, hw⟩

/-- **The line read backwards.** -/
theorem CutLine.reverse {ℓ : ℝ → ℂ} {s : ℤ → ℝ} {row : ℤ → ℤ} {N : ℕ} {v : ℤ × ℤ}
    (h : CutLine ℓ s row N v) :
    CutLine (fun t => ℓ (-t)) (fun i => -s (-i)) (fun i => row (-i - 1)) N (-v) ∧
      (∀ z, IsLinePoint (fun t => ℓ (-t)) z ↔ IsLinePoint ℓ z) ∧
      ((∀ i, rowRises row i = false) → ∀ i, rowRises (fun i => row (-i - 1)) i = true) := by
  refine ⟨⟨h.continuous.comp continuous_neg, fun t => h.off _, fun t => ?_, fun t u w e => ?_,
    h.pos, fun a b hab => neg_lt_neg (h.strictMono (by omega)), fun i => ?_, fun i => ?_,
    fun i t ht => ?_, fun i e => ?_⟩, fun z => ?_, fun hd i => ?_⟩
  · have := h.apply_add_one (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at this
    show ℓ (-(t + 1)) = ℓ (-t) + gridShift (-v)
    rw [this, add_assoc, ← gridShift_add, add_neg_cancel, gridShift_zero, add_zero]
  · obtain ⟨n, hn⟩ := h.eq_add_shift (-t) (-u) w e
    exact ⟨-n, by push_cast; linarith⟩
  · have := h.time_add (-(i + N))
    rw [show -(i + (N : ℤ)) + N = -i by ring] at this
    linarith
  · simpa using h.time_mem (-i)
  · have := h.between (-i - 1) (-t) ⟨by
      rw [show -i - 1 = -(i + 1) by ring]; linarith [ht.2], by
      rw [sub_add_cancel]; linarith [ht.1]⟩
    exact this
  · refine h.row_ne (-i - 1 - 1) ?_
    rw [sub_add_cancel]
    rw [show -(i + 1) - 1 = -i - 1 - 1 by ring] at e
    exact e.symm
  · constructor
    · rintro ⟨t, w, rfl⟩; exact ⟨-t, w, rfl⟩
    · rintro ⟨t, w, rfl⟩; exact ⟨-t, w, by simp⟩
  · have h1 := hd (-i - 1 - 1)
    simp only [rowRises, decide_eq_false_iff_not, not_lt, sub_add_cancel] at h1
    simp only [rowRises, decide_eq_true_eq]
    rw [show -(i + 1) - 1 = -i - 1 - 1 by ring]
    refine lt_of_le_of_ne h1 fun e => h.row_ne (-i - 1 - 1) ?_
    rw [sub_add_cancel]
    exact e.symm

end Manifold3.SeifertIsotopy

end
