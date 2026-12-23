import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Bands on a strip

A band on the strip `|s| < w` is an embedding of the annulus over that strip, read on the plane.
Such bands are cut out of any smooth periodic map which embeds the middle line and is an immersion
along it, they may be narrowed into any neighbourhood of the core, and squeezing the second
variable turns them into bands of the plane.

## Main results

* `Canon.exists_isBandOn_of_core`: a thin band exists about an embedded core.
* `Canon.IsBandOn.exists_image_subset`: a band fits, when narrowed, into any open set with the core.
* `Canon.IsBandOn.isBand_squeezeLine`: squeezing gives a band.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The open strip of half-width `w` about the first axis. -/
def strip (w : ℝ) : Set (ℝ × ℝ) := {q | |q.2| < w}

/-- The strip is open. -/
lemma isOpen_strip (w : ℝ) : IsOpen (strip w) :=
  isOpen_lt (continuous_abs.comp continuous_snd) continuous_const

/-- The points of the axis lie in every strip of positive width. -/
lemma mk_zero_mem_strip {w : ℝ} (hw : 0 < w) (x : ℝ) : ((x, 0) : ℝ × ℝ) ∈ strip w := by
  simpa [strip] using hw

variable (E) in
/-- A map of the plane of period one in the first variable which on the strip of half-width `w` is
smooth, injective modulo the period and has bijective differentials. -/
structure IsBandOn (e : ℝ × ℝ → M) (w : ℝ) : Prop where
  pos : 0 < w
  contMDiffAt : ∀ q ∈ strip w, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ e q
  periodic : ∀ x s, e (x + 1, s) = e (x, s)
  injective_mod : ∀ p ∈ strip w, ∀ q ∈ strip w, e p = e q → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m
  bijective_mfderiv : ∀ q ∈ strip w, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) e q)

/-- Shifting the first variable by an integer does not move the values of a periodic map. -/
lemma apply_add_int_of_periodic {α : Type*} {e : ℝ × ℝ → α}
    (h : ∀ x s, e (x + 1, s) = e (x, s)) (x s : ℝ) (m : ℤ) : e (x + m, s) = e (x, s) := by
  have hp : Periodic (fun u => e (u, s)) 1 := fun u => h u s
  simpa using hp.int_mul m x

/-- An integer of absolute value less than one vanishes. -/
lemma int_eq_zero_of_abs_lt {m : ℤ} (h : |(m : ℝ)| < 1) : m = 0 := by
  have : |m| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 this

namespace IsBandOn

variable {e : ℝ × ℝ → M} {w : ℝ}

/-- A band restricts to narrower strips. -/
lemma mono (he : IsBandOn E e w) {w' : ℝ} (h0 : 0 < w') (h : w' ≤ w) : IsBandOn E e w' where
  pos := h0
  contMDiffAt q hq := he.contMDiffAt q (lt_of_lt_of_le hq h)
  periodic := he.periodic
  injective_mod p hp q hq := he.injective_mod p (lt_of_lt_of_le hp h) q (lt_of_lt_of_le hq h)
  bijective_mfderiv q hq := he.bijective_mfderiv q (lt_of_lt_of_le hq h)

/-- A band of the plane is a band on every strip. -/
lemma _root_.Canon.IsAnnularBand.isBandOn {e : ℝ × ℝ → M} (he : IsAnnularBand 𝓘(ℝ, E) e) {w : ℝ}
    (hw : 0 < w) :
    IsBandOn E e w where
  pos := hw
  contMDiffAt q _ := he.contMDiff q
  periodic := he.periodic
  injective_mod p _ q _ h := he.injective_mod p q h
  bijective_mfderiv q _ := he.bijective_mfderiv q

/-- Shifting the first variable by an integer does not move the points of a band. -/
lemma apply_add_int (he : IsBandOn E e w) (x s : ℝ) (m : ℤ) : e (x + m, s) = e (x, s) :=
  apply_add_int_of_periodic he.periodic x s m

/-- On a window of width one a band is injective. -/
lemma injOn_window (he : IsBandOn E e w) (a : ℝ) :
    InjOn e (strip w ∩ {q | |q.1 - a| < 1 / 2}) := fun p hp q hq h => by
  obtain ⟨h₂, m, h₁⟩ := he.injective_mod p hp.1 q hq.1 h
  obtain ⟨hp₁, hp₂⟩ := abs_lt.1 (show |p.1 - a| < 1 / 2 from hp.2)
  obtain ⟨hq₁, hq₂⟩ := abs_lt.1 (show |q.1 - a| < 1 / 2 from hq.2)
  obtain rfl : m = 0 := int_eq_zero_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
  exact Prod.ext (by simpa using h₁.symm) h₂

/-- A point with first variable in `[0, 1]` has the same image as the given point. -/
lemma exists_fract (he : IsBandOn E e w) (q : ℝ × ℝ) :
    ∃ x ∈ Icc (0 : ℝ) 1, e (x, q.2) = e q :=
  ⟨Int.fract q.1, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
    rw [← he.apply_add_int (Int.fract q.1) q.2 ⌊q.1⌋, Int.fract_add_floor]⟩

/-- Inside an open set containing the core a band contains a whole narrower band. -/
lemma exists_image_subset (he : IsBandOn E e w) {U : Set M} (hU : IsOpen U)
    (hcore : ∀ x, e (x, 0) ∈ U) : ∃ w', 0 < w' ∧ w' ≤ w ∧ e '' strip w' ⊆ U := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, e (x, s) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : ContinuousAt (fun p : ℝ × ℝ => e (p.2, p.1)) (0, x) :=
      ContinuousAt.comp (x := ((0, x) : ℝ × ℝ)) (f := fun p : ℝ × ℝ => (p.2, p.1))
        (he.contMDiffAt (x, 0) (mk_zero_mem_strip he.pos x)).continuousAt
        (continuous_snd.prodMk continuous_fst).continuousAt
    exact hc.eventually (hU.mem_nhds (hcore x))
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ w, lt_min hδ he.pos, min_le_right _ _, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨x, hx, hxe⟩ := he.exists_fract q
  rw [← hxe]
  exact hδU (by simpa [Real.dist_eq] using lt_of_lt_of_le hq (min_le_left _ _)) x hx

/-- A band is a local diffeomorphism on its strip. -/
lemma isLocalDiffeomorphAt (he : IsBandOn E e w) {q : ℝ × ℝ}
    (hq : q ∈ strip w) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ e q :=
  isLocalDiffeomorphAt_of_injOn
    ((isOpen_strip w).inter
      (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const))
    (fun p hp => (he.contMDiffAt p hp.1).contMDiffWithinAt) (he.injOn_window q.1)
    (fun p hp => he.bijective_mfderiv p hp.1) ⟨hq, by simp⟩

/-- The image of a band is open. -/
lemma isOpen_image (he : IsBandOn E e w) {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hVw : V ⊆ strip w) :
    IsOpen (e '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  have hl := he.isLocalDiffeomorphAt (hVw hq)
  have hi : hl.localInverse (e q) = q := hl.localInverse_left_inv hl.localInverse_mem_target
  have hm : ∀ᶠ y in 𝓝 (e q), hl.localInverse y ∈ V :=
    hl.localInverse_contMDiffAt.continuousAt.eventually (by rw [hi]; exact hV.mem_nhds hq)
  filter_upwards [hm, hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source]
    with y hy hys
  exact ⟨_, hy, hl.localInverse_right_inv hys⟩

/-- A smooth map into the band near a point has a smooth lift near it. -/
lemma exists_lift {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (he : IsBandOn E e w)
    {g : E' → M} {z : E'} {q : ℝ × ℝ} (hq : q ∈ strip w) (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ g)
    (hz : e q = g z) :
    ∃ L : E' → ℝ × ℝ, ContDiffAt ℝ ∞ L z ∧ L z = q ∧
      ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ L y ∧ e (L y) = g y := by
  have hl := he.isLocalDiffeomorphAt hq
  refine ⟨hl.localInverse ∘ g, ?_, ?_, ?_⟩
  · exact contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp z (hz ▸ hl.localInverse_contMDiffAt) (hg z))
  · change hl.localInverse (g z) = q
    rw [← hz]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  · filter_upwards [(hg z).continuousAt.eventually
      (hl.localInverse.open_source.mem_nhds (hz ▸ hl.localInverse_mem_source))] with y hy
    exact ⟨contMDiffAt_iff_contDiffAt.1 ((hl.localInverse_contMDiffOn.contMDiffAt
      (hl.localInverse.open_source.mem_nhds hy)).comp y (hg y)), hl.localInverse_right_inv hy⟩

end IsBandOn

section Thin

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Near a point with bijective differential a smooth map is injective with bijective
differentials. -/
lemma exists_isOpen_injOn_bijective {f : ℝ × ℝ → M} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hf : ∀ y ∈ W, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f y) {x : ℝ × ℝ} (hx : x ∈ W)
    (hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f x)) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ InjOn f U ∧
      ∀ y ∈ U, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f y) := by
  set e' := extChartAt 𝓘(ℝ, E) (f x)
  set h := e' ∘ f with hhdef
  have hsrc : ∀ᶠ y in 𝓝 x, f y ∈ e'.source :=
    (hf x hx).continuousAt.eventually (extChartAt_source_mem_nhds (f x))
  have hh : ∀ y ∈ W, f y ∈ e'.source → ContDiffAt ℝ ∞ h y := fun y hy hys => by
    refine contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' ?_).comp y (hf y hy))
    simpa [e', extChartAt_source] using hys
  have hd : ∀ y ∈ W, f y ∈ e'.source → fderiv ℝ h y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' (f y)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f y) :=
    fun y hy hys => by
      rw [← mfderiv_eq_fderiv, hhdef]
      refine mfderiv_comp y ?_ ((hf y hy).mdifferentiableAt (by simp))
      exact (contMDiffAt_extChartAt' (n := ∞) (by simpa [e', extChartAt_source] using hys)
        ).mdifferentiableAt (by simp)
  have hxs : f x ∈ e'.source := mem_extChartAt_source (f x)
  have hhx := hh x hx hxs
  have hbx : Bijective (fderiv ℝ h x) := by
    rw [hd x hx hxs]
    exact (isInvertible_mfderiv_extChartAt hxs).bijective.comp hb
  let L : (ℝ × ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ h x).toLinearMap hbx).toContinuousLinearEquiv
  have hL : (L : ℝ × ℝ →L[ℝ] E) = fderiv ℝ h x := ContinuousLinearMap.ext fun _ => rfl
  have hs : HasStrictFDerivAt h (L : ℝ × ℝ →L[ℝ] E) x :=
    hL ▸ hhx.hasStrictFDerivAt (by simp)
  obtain ⟨V, hV, hVinj⟩ := hs.eventually_left_inverse.exists_mem
  have hiso : ∀ᶠ y in 𝓝 x, fderiv ℝ h y ∈ range ((↑) : ((ℝ × ℝ) ≃L[ℝ] E) → (ℝ × ℝ →L[ℝ] E)) :=
    ((hhx.fderiv_right (m := ∞) (by simp)).continuousAt).eventually
      (hL ▸ ContinuousLinearEquiv.nhds L)
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.1
    (inter_mem (inter_mem hV (hW.mem_nhds hx)) (inter_mem hsrc hiso))
  refine ⟨U, hU, hxU, fun y hy => (hUsub hy).1.2, fun a ha b hb' hab => ?_, fun y hy => ?_⟩
  · rw [← hVinj a (hUsub ha).1.1, ← hVinj b (hUsub hb').1.1, show h a = h b from congrArg e' hab]
  · obtain ⟨⟨-, hyW⟩, hys, L', hL'⟩ := hUsub hy
    have : Bijective ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e' (f y)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f y)) := by
      rw [← hd y hyW hys, ← hL']
      exact L'.bijective
    exact ((isInvertible_mfderiv_extChartAt hys).bijective.of_comp_iff' _).1 this

/-- A smooth periodic map of a strip which embeds the core and has bijective differentials along
it is a band on some narrower strip. -/
theorem exists_isBandOn_of_core [T2Space M] {e : ℝ × ℝ → M} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hper : ∀ x s, e (x + 1, s) = e (x, s))
    (hs : ∀ q ∈ strip w₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ e q)
    (hinj : ∀ a b, e (a, 0) = e (b, 0) → ∃ m : ℤ, b = a + m)
    (hbij : ∀ a, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) e (a, 0))) :
    ∃ w, 0 < w ∧ w ≤ w₀ ∧ IsBandOn E e w := by
  let P : (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun p q =>
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) e p) ∧
      (e p = e q → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m)
  have hev : ∀ᶠ r in 𝓝 (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ),
      ∀ ab ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, P (ab.1, r.1) (ab.2, r.2) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
    rintro ⟨a, b⟩ -
    obtain ⟨U, hU, haU, hUW, hUinj, hUbij⟩ :=
      exists_isOpen_injOn_bijective (isOpen_strip w₀) hs (mk_zero_mem_strip hw₀ a) (hbij a)
    have hp : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.2.1, z.1.1))
        (𝓝 ((0, 0), (a, b))) (𝓝 (a, 0)) := by
      exact ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_fst)).tendsto _
    have hq : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.2.2, z.1.2))
        (𝓝 ((0, 0), (a, b))) (𝓝 (b, 0)) := by
      exact ((continuous_snd.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)).tendsto _
    by_cases hab : e (a, 0) = e (b, 0)
    · obtain ⟨m, rfl⟩ := hinj a b hab
      have hq' : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.2.2 - m, z.1.2))
          (𝓝 ((0, 0), (a, a + m))) (𝓝 (a, 0)) := by
        simpa [Function.comp_def] using
          ((continuous_fst.sub continuous_const).prodMk continuous_snd).tendsto
            ((a + m, 0) : ℝ × ℝ) |>.comp hq (g := fun w : ℝ × ℝ => (w.1 - (m : ℝ), w.2))
      filter_upwards [hp.eventually (hU.mem_nhds haU), hq'.eventually (hU.mem_nhds haU)]
        with z hz hz'
      refine ⟨hUbij _ hz, fun he => ?_⟩
      have h := hUinj hz hz' (by
        rw [← apply_add_int_of_periodic hper (z.2.2 - m) z.1.2 m, sub_add_cancel]
        exact he)
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact ⟨h₂, m, by simp [h₁]⟩
    · have hcont : ∀ x, ContinuousAt e ((x, 0) : ℝ × ℝ) := fun x =>
        (hs _ (mk_zero_mem_strip hw₀ x)).continuousAt
      filter_upwards [hp.eventually (hU.mem_nhds haU),
        ((hcont a).tendsto.comp hp).prodMk_nhds ((hcont b).tendsto.comp hq) |>.eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds
            (show (e (a, 0), e (b, 0)) ∉ diagonal M from hab))]
        with z hz hz'
      exact ⟨hUbij _ hz, fun he => absurd he hz'⟩
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ w₀, lt_min hδ hw₀, min_le_right _ _, ?_⟩
  have hdist : ∀ r : ℝ × ℝ, |r.1| < min δ w₀ → |r.2| < min δ w₀ → dist r (0, 0) < δ :=
    fun r h₁ h₂ => by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (h₁.trans_le (min_le_left _ _)) (h₂.trans_le (min_le_left _ _))
  have hsub : ∀ q ∈ strip (min δ w₀), q ∈ strip w₀ := fun q hq =>
    show |q.2| < w₀ from lt_of_lt_of_le hq (min_le_right _ _)
  refine ⟨lt_min hδ hw₀, fun q hq => hs q (hsub q hq), hper, fun p hp q hq he => ?_, fun q hq => ?_⟩
  · have hmem : (Int.fract p.1, Int.fract q.1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
    obtain ⟨-, h⟩ := hgood (hdist (p.2, q.2) hp hq) _ hmem
    have hfr : ∀ z : ℝ × ℝ, e (Int.fract z.1, z.2) = e z := fun z => by
      rw [← apply_add_int_of_periodic hper (Int.fract z.1) z.2 ⌊z.1⌋, Int.fract_add_floor]
    obtain ⟨h₂, m, hm⟩ := h (by rw [hfr, hfr]; exact he)
    refine ⟨h₂, m + ⌊q.1⌋ - ⌊p.1⌋, ?_⟩
    push_cast
    simp only [Int.fract] at hm
    linarith
  · have hmem : (Int.fract q.1, Int.fract q.1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
    obtain ⟨h, -⟩ := hgood (hdist (q.2, q.2) hq hq) _ hmem
    have htr : (fun z : ℝ × ℝ => e (z + ((⌊q.1⌋ : ℝ), 0))) = e := funext fun z => by
      simpa [Prod.add_def] using apply_add_int_of_periodic hper z.1 z.2 ⌊q.1⌋
    have hd : HasFDerivAt (fun z : ℝ × ℝ => z + ((⌊q.1⌋ : ℝ), 0))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (Int.fract q.1, q.2) := (hasFDerivAt_id _).add_const _
    have hqe : ((Int.fract q.1, q.2) : ℝ × ℝ) + ((⌊q.1⌋ : ℝ), 0) = q :=
      Prod.ext (Int.fract_add_floor q.1) (add_zero _)
    have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) (Int.fract q.1, q.2)
      (g := e) (f := fun z : ℝ × ℝ => z + ((⌊q.1⌋ : ℝ), 0))
      ((hs _ (by rw [hqe]; exact hsub q hq)).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv, hqe,
      show (e ∘ fun z : ℝ × ℝ => z + ((⌊q.1⌋ : ℝ), 0)) = e from htr] at hc
    rw [hc] at h
    exact h

end Thin

/-- The squeeze of the line onto the interval `(-w, w)`. -/
def squeezeLine (w : ℝ) (s : ℝ) : ℝ := w * (2 / Real.pi) * Real.arctan s

/-- The squeeze of the line is strictly increasing. -/
lemma strictMono_squeezeLine {w : ℝ} (hw : 0 < w) : StrictMono (squeezeLine w) := fun s t h =>
  mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (by positivity)

/-- The squeeze of the line fixes the origin. -/
lemma squeezeLine_zero (w : ℝ) : squeezeLine w 0 = 0 := by simp [squeezeLine]

/-- The squeeze of the line is odd. -/
lemma squeezeLine_neg (w s : ℝ) : squeezeLine w (-s) = -squeezeLine w s := by
  simp [squeezeLine, Real.arctan_neg]

/-- The squeeze lands in the interval. -/
lemma abs_squeezeLine_lt {w : ℝ} (hw : 0 < w) (s : ℝ) : |squeezeLine w s| < w := by
  have hpi := Real.pi_pos
  have h : |Real.arctan s| < Real.pi / 2 :=
    abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩
  calc |squeezeLine w s| = w * (2 / Real.pi) * |Real.arctan s| := by
        rw [squeezeLine, abs_mul, abs_of_pos (by positivity)]
    _ < w * (2 / Real.pi) * (Real.pi / 2) := by gcongr
    _ = w := by field_simp

/-- The squeeze is smooth. -/
lemma contDiff_squeezeLine (w : ℝ) : ContDiff ℝ ∞ (squeezeLine w) :=
  contDiff_const.mul Real.contDiff_arctan

/-- Every point of the interval is a squeezed point. -/
lemma squeezeLine_tan {w : ℝ} (hw : 0 < w) {r : ℝ} (hr : |r| < w) :
    squeezeLine w (Real.tan (r * Real.pi / (2 * w))) = r := by
  have hpi := Real.pi_pos
  have h : |r * Real.pi / (2 * w)| < Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by positivity : (0 : ℝ) < 2 * w),
      div_lt_iff₀ (by positivity)]
    nlinarith
  rw [squeezeLine, Real.arctan_tan (abs_lt.1 h).1 (abs_lt.1 h).2]
  field_simp

/-- Squeezing a band on a strip gives a band of the plane with the same image. -/
theorem IsBandOn.isBand_squeezeLine {e : ℝ × ℝ → M} {w : ℝ} (he : IsBandOn E e w) :
    IsAnnularBand 𝓘(ℝ, E) (fun q : ℝ × ℝ => e (q.1, squeezeLine w q.2)) ∧
      range (fun q : ℝ × ℝ => e (q.1, squeezeLine w q.2)) = e '' strip w := by
  have hm : ∀ q : ℝ × ℝ, ((q.1, squeezeLine w q.2) : ℝ × ℝ) ∈ strip w := fun q =>
    abs_squeezeLine_lt he.pos q.2
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, squeezeLine w q.2) : ℝ × ℝ) :=
    contDiff_fst.prodMk ((contDiff_squeezeLine w).comp contDiff_snd)
  refine ⟨⟨fun q => (he.contMDiffAt _ (hm q)).comp q hc.contMDiff.contMDiffAt,
    fun x s => he.periodic x _, fun p q h => ?_, fun q => ?_⟩, ?_⟩
  · obtain ⟨h₂, h₁⟩ := he.injective_mod _ (hm p) _ (hm q) h
    refine ⟨Real.arctan_injective (mul_left_cancel₀ ?_ h₂), h₁⟩
    have := he.pos
    have := Real.pi_pos
    positivity
  · have hd : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, squeezeLine w q.2) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((w * (2 / Real.pi) * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hasFDerivAt_fst.prodMk
        (((Real.hasDerivAt_arctan q.2).const_mul (w * (2 / Real.pi))).comp_hasFDerivAt q
          hasFDerivAt_snd)
    change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E)
      (e ∘ fun q : ℝ × ℝ => ((q.1, squeezeLine w q.2) : ℝ × ℝ)) q)
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q ((he.contMDiffAt _ (hm q)).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    refine (he.bijective_mfderiv _ (hm q)).comp ?_
    have hk : w * (2 / Real.pi) * (1 / (1 + q.2 ^ 2)) ≠ 0 := by
      have := he.pos
      have := Real.pi_pos
      positivity
    refine ⟨fun a b hab => ?_, fun b =>
      ⟨(b.1, (w * (2 / Real.pi) * (1 / (1 + q.2 ^ 2)))⁻¹ * b.2), ?_⟩⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
      exact Prod.ext h₁ (mul_left_cancel₀ hk h₂)
    · refine Prod.ext rfl ?_
      change w * (2 / Real.pi) * (1 / (1 + q.2 ^ 2)) *
        ((w * (2 / Real.pi) * (1 / (1 + q.2 ^ 2)))⁻¹ * b.2) = b.2
      rw [mul_inv_cancel_left₀ hk]
  · refine subset_antisymm (range_subset_iff.2 fun q => mem_image_of_mem e (hm q)) ?_
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨(q.1, Real.tan (q.2 * Real.pi / (2 * w))), ?_⟩
    exact congrArg e (Prod.ext rfl (squeezeLine_tan he.pos hq))

end Canon

end
