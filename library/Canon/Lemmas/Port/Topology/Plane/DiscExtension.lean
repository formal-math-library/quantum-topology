import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Canon.Lemmas.Port.Topology.InverseOn
import Canon.Lemmas.Port.Topology.Plane.JordanSchoenflies
import Canon.Lemmas.Port.Topology.RadialExtension
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Extending maps from the frontier of a convex region, and straightening crosscuts

By the Jordan–Schoenflies theorem an embedding of the frontier of a plane convex body extends to
an embedding of the body. Consequently a crosscut of the closed disc can be carried onto the chord
through its ends by a homeomorphism of the disc that fixes the circle.
-/

noncomputable section

open Complex Set Metric Function Bornology
open scoped Topology ComplexConjugate

namespace Port

/-- An embedding of the frontier of a plane convex body extends to an embedding of the body, the
interior going onto the bounded domain of the image curve. -/
theorem exists_extension_of_frontier {C : Set ℂ} (hc : Convex ℝ C) (hC : IsCompact C)
    (hne : (interior C).Nonempty) {b : ℂ → ℂ} (hb : ContinuousOn b (frontier C))
    (hi : InjOn b (frontier C)) :
    ∃ G : ℂ → ℂ, ContinuousOn G C ∧ InjOn G C ∧ EqOn G b (frontier C) ∧
      IsOpen (G '' interior C) ∧ IsPreconnected (G '' interior C) ∧
      IsBounded (G '' interior C) ∧ IsPreconnected (G '' interior C)ᶜ ∧
      frontier (G '' interior C) = b '' frontier C := by
  obtain ⟨φ, hφi, hφc, hφf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hC.isBounded
  rw [hC.isClosed.closure_eq] at hφc
  have hmem : ∀ {w : ℂ}, w ∈ sphere (0 : ℂ) 1 → φ.symm w ∈ frontier C := fun {w} hw ↦ by
    rw [← hφf] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    simpa using hx
  have hmap : ∀ {x : ℂ}, x ∈ frontier C → φ x ∈ sphere (0 : ℂ) 1 := fun hx ↦
    hφf ▸ mem_image_of_mem _ hx
  set γ : Circle → ℂ := fun u ↦ b (φ.symm u) with hγdef
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u ↦
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  have hγ : Continuous γ :=
    hb.comp_continuous (φ.symm.continuous.comp continuous_subtype_val) fun u ↦ hmem (hcirc u)
  have hγi : Injective γ := fun u v h ↦
    Subtype.ext (φ.symm.injective (hi (hmem (hcirc u)) (hmem (hcirc v)) h))
  obtain ⟨F, hFc, hFi, hFS, hFo, hFb, hFcc, hFfr⟩ := exists_jordan_disc hγ hγi
  have hrange : range γ = b '' frontier C := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact mem_image_of_mem _ (hmem (hcirc u))
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨φ x, hmap hx⟩, by
        simp [hγdef]⟩
  set Finv : ℂ → ℂ := invFunOn F (sphere 0 1) with hFinv
  have hsub : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hbmem : ∀ y : sphere (0 : ℂ) 1, b (φ.symm y) ∈ F '' sphere 0 1 := fun y ↦
    hFS.symm ▸ hrange.symm ▸ mem_image_of_mem _ (hmem y.2)
  let κ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun y ↦
    ⟨Finv (b (φ.symm y)), invFunOn_mem (hbmem y)⟩
  have hκF : ∀ y : sphere (0 : ℂ) 1, F (κ y) = b (φ.symm y) := fun y ↦ invFunOn_eq (hbmem y)
  have hκc : Continuous κ := Continuous.subtype_mk
    ((continuousOn_invFunOn (isCompact_sphere _ _) (hFc.mono hsub) (hFi.mono hsub)).comp_continuous
      (hb.comp_continuous (φ.symm.continuous.comp continuous_subtype_val) fun y ↦ hmem y.2)
      hbmem) _
  have hκb : Bijective κ := by
    refine ⟨fun y z h ↦ Subtype.ext (φ.symm.injective (hi (hmem y.2) (hmem z.2) ?_)), fun z ↦ ?_⟩
    · rw [← hκF, ← hκF, h]
    · obtain ⟨x, hx, hxz⟩ : F z ∈ b '' frontier C := hrange ▸ hFS ▸ mem_image_of_mem _ z.2
      refine ⟨⟨φ x, hmap hx⟩, Subtype.ext (hFi (hsub (κ _).2) (hsub z.2) ?_)⟩
      rw [hκF, φ.symm_apply_apply, hxz]
  let κh : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    hκc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ hκb)
  let R := radialHomeomorph κh
  have hmaps : MapsTo (R ∘ φ) C (closedBall 0 1) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff, comp_apply, norm_radialHomeomorph, ← mem_closedBall_zero_iff,
      ← hφc]
    exact mem_image_of_mem _ hx
  have hint : (R ∘ φ) '' interior C = ball 0 1 := by
    rw [image_comp, hφi]
    refine Subset.antisymm ?_ fun z hz ↦ ⟨R.symm z, ?_, R.apply_symm_apply z⟩
    · rintro _ ⟨z, hz, rfl⟩
      simpa [R] using hz
    · rw [mem_ball_zero_iff] at hz ⊢
      rwa [← norm_radialHomeomorph κh (R.symm z), R.apply_symm_apply]
  refine ⟨F ∘ R ∘ φ, hFc.comp (R.continuous.comp φ.continuous).continuousOn hmaps,
    hFi.comp (R.injective.comp φ.injective).injOn hmaps, fun x hx ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : R (φ x) = κ ⟨φ x, hmap hx⟩ := radialHomeomorph_coe κh ⟨φ x, hmap hx⟩
    rw [comp_apply, comp_apply, this, hκF]
    simp
  all_goals rw [image_comp, hint]
  · exact hFo
  · exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (hFc.mono ball_subset_closedBall)
  · exact hFb
  · exact hFcc
  · exact hFfr.trans hrange

/-- A crosscut of the closed unit disc: an arc which meets the circle exactly at its ends. -/
structure IsCrosscut (e : ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn e (Icc 0 1)
  injOn : InjOn e (Icc 0 1)
  norm_zero : ‖e 0‖ = 1
  norm_one : ‖e 1‖ = 1
  norm_lt : ∀ t ∈ Ioo (0 : ℝ) 1, ‖e t‖ < 1

/-- The two ends of a crosscut differ. -/
lemma IsCrosscut.ne {e : ℝ → ℂ} (he : IsCrosscut e) : e 0 ≠ e 1 := fun h ↦
  zero_ne_one (he.injOn (by simp) (by simp) h)

variable {e : ℝ → ℂ}

/-- The reverse of a crosscut is a crosscut. -/
lemma IsCrosscut.reverse (he : IsCrosscut e) : IsCrosscut (fun t ↦ e (1 - t)) where
  continuousOn := he.continuousOn.comp (by fun_prop) fun t ht ↦ by
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  injOn s hs t ht h := by
    have := he.injOn ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ h
    linarith
  norm_zero := by simpa using he.norm_one
  norm_one := by simpa using he.norm_zero
  norm_lt t ht := he.norm_lt _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- A signed measure of the side of the line through `u` and `v` on which `z` lies, positive on
the right of the direction from `u` to `v`. -/
def sideLine (u v z : ℂ) : ℝ := (conj (z - u) * (v - u)).im

/-- Exchanging the ends changes the sign of the line function. -/
lemma sideLine_swap (u v z : ℂ) : sideLine v u z = -sideLine u v z := by
  simp [sideLine, mul_im]
  ring

/-- The line function is continuous. -/
@[fun_prop]
lemma continuous_sideLine (u v : ℂ) : Continuous (sideLine u v) := by
  unfold sideLine
  fun_prop

/-- The line function is affine. -/
lemma sideLine_combo {a b : ℝ} (hab : a + b = 1) (u v x y : ℂ) :
    sideLine u v (a • x + b • y) = a * sideLine u v x + b * sideLine u v y := by
  obtain rfl : b = 1 - a := by linarith
  simp [sideLine, mul_im, Complex.real_smul]
  ring

/-- The line function vanishes on the segment. -/
lemma sideLine_eq_zero_of_mem_segment {u v z : ℂ} (hz : z ∈ segment ℝ u v) :
    sideLine u v z = 0 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hz
  rw [sideLine_combo hab]
  simp [sideLine, mul_im]
  ring_nf
  simp

/-- The position along the line through `u` and `v`. -/
def lineParam (u v z : ℂ) : ℝ := (conj (v - u) * (z - u)).re / normSq (v - u)

/-- A zero of the line function is an affine combination of the two ends. -/
lemma eq_combo_of_sideLine_eq_zero {u v z : ℂ} (huv : u ≠ v) (hz : sideLine u v z = 0) :
    z = (1 - lineParam u v z) • u + lineParam u v z • v := by
  have hn : normSq (v - u) ≠ 0 := by simpa [sub_eq_zero] using huv.symm
  have hw : conj (v - u) * (z - u) = ((conj (v - u) * (z - u)).re : ℂ) := by
    refine (conj_eq_iff_re.1 (conj_eq_iff_im.2 ?_)).symm
    simp [sideLine, mul_im] at hz ⊢
    linarith
  have : z - u = (lineParam u v z : ℂ) * (v - u) := by
    rw [lineParam, ofReal_div, div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hn),
      normSq_eq_conj_mul_self, ← hw]
    ring
  rw [Complex.real_smul, Complex.real_smul, ofReal_sub, ofReal_one]
  linear_combination this

/-- The squared norm of an affine combination of two points of the circle. -/
lemma norm_combo_sq {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (t : ℝ) :
    ‖(1 - t) • u + t • v‖ ^ 2 = 1 - t * (1 - t) * ‖v - u‖ ^ 2 := by
  have hu' : u.re * u.re + u.im * u.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hu, one_pow]
  have hv' : v.re * v.re + v.im * v.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hv, one_pow]
  simp only [← normSq_eq_norm_sq, normSq_apply, Complex.real_smul]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im]
  linear_combination (1 - t) * hu' + t * hv'

/-- In the closed disc the line through two points of the circle is their segment. -/
lemma mem_segment_of_sideLine_eq_zero {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (hz : sideLine u v z = 0) (hz1 : ‖z‖ ≤ 1) :
    lineParam u v z ∈ Icc (0 : ℝ) 1 ∧ z ∈ segment ℝ u v := by
  set t := lineParam u v z
  have he := eq_combo_of_sideLine_eq_zero huv hz
  have hd : 0 < ‖v - u‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 huv.symm)) 2
  have hsq : 1 - t * (1 - t) * ‖v - u‖ ^ 2 ≤ 1 := by
    rw [← norm_combo_sq hu hv, ← he]
    nlinarith [norm_nonneg z]
  have ht : 0 ≤ t * (1 - t) := by nlinarith
  have ht' : t ∈ Icc (0 : ℝ) 1 := by constructor <;> nlinarith
  exact ⟨ht', 1 - t, t, by linarith [ht'.2], ht'.1, by ring, he.symm⟩

/-- An inner point of a chord lies in the open disc. -/
lemma norm_combo_lt_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : ‖(1 - t) • u + t • v‖ < 1 := by
  have hd : 0 < ‖v - u‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 huv.symm)) 2
  have := norm_combo_sq hu hv t
  have : 0 < t * (1 - t) * ‖v - u‖ ^ 2 := mul_pos (mul_pos ht.1 (by linarith [ht.2])) hd
  nlinarith [norm_nonneg ((1 - t) • u + t • v)]

/-- The part of the closed disc on one side of a line. -/
def chordHalfDisc (u v : ℂ) : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ sideLine u v z}

/-- A half plane of the line function is convex. -/
lemma convex_sideLine_nonneg (u v : ℂ) : Convex ℝ {z | 0 ≤ sideLine u v z} := by
  intro x hx y hy a b ha hb hab
  rw [mem_ofPred_eq] at *
  rw [sideLine_combo hab]
  positivity

/-- A half disc cut by a chord is convex. -/
lemma convex_chordHalfDisc (u v : ℂ) : Convex ℝ (chordHalfDisc u v) :=
  (convex_closedBall _ _).inter (convex_sideLine_nonneg u v)

/-- A half disc cut by a chord is compact. -/
lemma isCompact_chordHalfDisc (u v : ℂ) : IsCompact (chordHalfDisc u v) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_sideLine u v))

/-- An open half disc cut by a chord is open. -/
lemma isOpen_openHalfDisc (u v : ℂ) : IsOpen (ball (0 : ℂ) 1 ∩ {z | 0 < sideLine u v z}) :=
  isOpen_ball.inter (isOpen_lt continuous_const (continuous_sideLine u v))

/-- The interior of a half disc is the open half disc. -/
lemma interior_chordHalfDisc {u v : ℂ} (huv : u ≠ v) :
    interior (chordHalfDisc u v) = ball 0 1 ∩ {z | 0 < sideLine u v z} := by
  refine Subset.antisymm (fun z hz ↦ ?_) (interior_maximal
    (fun z hz ↦ ⟨ball_subset_closedBall hz.1, le_of_lt (show (0 : ℝ) < _ from hz.2)⟩)
      (isOpen_openHalfDisc u v))
  rw [chordHalfDisc, interior_inter, interior_closedBall _ one_ne_zero] at hz
  have hz2 : 0 ≤ sideLine u v z :=
    (interior_subset hz.2 : z ∈ {z | 0 ≤ sideLine u v z})
  refine ⟨hz.1, show 0 < sideLine u v z from lt_of_le_of_ne hz2 fun h ↦ ?_⟩
  have hc : Continuous fun s : ℝ ↦ z + (s : ℂ) * (I * (v - u)) := by fun_prop
  have h0 : ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ sideLine u v (z + (s : ℂ) * (I * (v - u))) :=
    (hc.tendsto' 0 z (by simp)).eventually (mem_interior_iff_mem_nhds.1 hz.2)
  obtain ⟨s, hs, hs'⟩ := ((h0.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  have hval : sideLine u v (z + (s : ℂ) * (I * (v - u)))
      = sideLine u v z - s * normSq (v - u) := by
    simp [sideLine, mul_im, normSq_apply]
    ring
  rw [hval, ← h] at hs
  have : 0 < normSq (v - u) := normSq_pos.2 (sub_ne_zero.2 huv.symm)
  nlinarith [mul_pos (mem_Ioi.1 hs') this]

/-- An open half disc cut by a chord is not empty. -/
lemma nonempty_openHalfDisc {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    (ball (0 : ℂ) 1 ∩ {z | 0 < sideLine u v z}).Nonempty := by
  set m := (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v with hm
  have hmlt : ‖m‖ < 1 := norm_combo_lt_one hu hv huv (by norm_num)
  have hc : Continuous fun s : ℝ ↦ m - (s : ℂ) * (I * (v - u)) := by fun_prop
  have h0 : ∀ᶠ s : ℝ in 𝓝 0, m - (s : ℂ) * (I * (v - u)) ∈ ball (0 : ℂ) 1 :=
    (hc.tendsto' 0 m (by simp)).eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hmlt))
  obtain ⟨s, hs, hs'⟩ := ((h0.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  refine ⟨_, hs, ?_⟩
  have hval : sideLine u v (m - (s : ℂ) * (I * (v - u)))
      = sideLine u v m + s * normSq (v - u) := by
    simp [sideLine, mul_im, normSq_apply]
    ring
  have hm0 : sideLine u v m = 0 := sideLine_eq_zero_of_mem_segment
    ⟨1 - 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hm.symm⟩
  rw [mem_ofPred_eq, hval, hm0, zero_add]
  exact mul_pos (mem_Ioi.1 hs') (normSq_pos.2 (sub_ne_zero.2 huv.symm))

/-- The frontier of a half disc is the chord and the arc. -/
lemma mem_frontier_chordHalfDisc_iff {u v z : ℂ} (huv : u ≠ v) :
    z ∈ frontier (chordHalfDisc u v) ↔
      (‖z‖ ≤ 1 ∧ sideLine u v z = 0) ∨ (‖z‖ = 1 ∧ 0 ≤ sideLine u v z) := by
  rw [(isCompact_chordHalfDisc u v).isClosed.frontier_eq, interior_chordHalfDisc huv, Set.mem_sdiff]
  simp only [chordHalfDisc, mem_inter_iff, mem_closedBall_zero_iff, mem_ball_zero_iff,
    mem_ofPred_eq,
    not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases lt_or_eq_of_le h1 with h | h
    · exact Or.inl ⟨h1, le_antisymm (h3 h) h2⟩
    · exact Or.inr ⟨h, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1, h2.ge⟩, fun _ ↦ h2.le⟩
    · exact ⟨⟨h1.le, h2⟩, fun h ↦ absurd h1 h.ne⟩

/-- The half disc can be embedded in the disc with its chord on a given crosscut and its arc
fixed. -/
lemma IsCrosscut.exists_halfMap (he : IsCrosscut e) :
    ∃ G : ℂ → ℂ, ContinuousOn G (chordHalfDisc (e 0) (e 1)) ∧ InjOn G (chordHalfDisc (e 0) (e 1)) ∧
      (∀ z ∈ chordHalfDisc (e 0) (e 1), ‖z‖ = 1 → G z = z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G ((1 - t) • e 0 + t • e 1) = e t) ∧
      MapsTo G (chordHalfDisc (e 0) (e 1)) (closedBall 0 1) ∧
      IsPreconnected (G '' interior (chordHalfDisc (e 0) (e 1))) ∧
      IsOpen (G '' interior (chordHalfDisc (e 0) (e 1))) ∧
      frontier (G '' interior (chordHalfDisc (e 0) (e 1))) = e '' Icc 0 1 ∪
        {z | ‖z‖ = 1 ∧ 0 ≤ sideLine (e 0) (e 1) z} := by
  classical
  set u := e 0
  set v := e 1
  have huv : u ≠ v := he.ne
  set H := chordHalfDisc u v
  set Z := {z : ℂ | ‖z‖ ≤ 1 ∧ sideLine u v z = 0}
  set A := {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ sideLine u v z}
  have hfr : frontier H = Z ∪ A := ext fun z ↦ mem_frontier_chordHalfDisc_iff huv
  have hseg : ∀ {z}, z ∈ Z → lineParam u v z ∈ Icc (0 : ℝ) 1 := fun {z} hz ↦
    (mem_segment_of_sideLine_eq_zero he.norm_zero he.norm_one huv hz.2 hz.1).1
  set b : ℂ → ℂ := fun z ↦ if sideLine u v z = 0 then e (lineParam u v z) else z
  have hpar : ∀ t : ℝ, lineParam u v ((1 - t) • u + t • v) = t := fun t ↦ by
    have hn : normSq (v - u) ≠ 0 := by simpa [sub_eq_zero] using huv.symm
    have : (1 - t) • u + t • v - u = (t : ℂ) * (v - u) := by
      simp [Complex.real_smul]; ring
    rw [lineParam, this, div_eq_iff hn]
    simp [normSq_apply, mul_re]
    ring
  have hend : ∀ {z}, z ∈ Z ∩ A → e (lineParam u v z) = z := fun {z} hz ↦ by
    have h := eq_combo_of_sideLine_eq_zero huv hz.1.2
    have ht := hseg hz.1
    by_cases h0 : lineParam u v z = 0
    · rw [h0] at h ⊢
      simpa using h.symm
    by_cases h1 : lineParam u v z = 1
    · rw [h1] at h ⊢
      simpa using h.symm
    have := norm_combo_lt_one he.norm_zero he.norm_one huv
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
    rw [← h] at this
    exact absurd hz.2.1 this.ne
  have hbA : EqOn b id A := fun z hz ↦ by
    by_cases h : sideLine u v z = 0
    · simp only [b, if_pos h, id]
      exact hend ⟨⟨hz.1.le, h⟩, hz⟩
    · simp [b, h]
  have hbZ : EqOn b (fun z ↦ e (lineParam u v z)) Z := fun z hz ↦ if_pos hz.2
  have hZc : IsClosed Z := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_eq (continuous_sideLine u v) continuous_const)
  have hAc : IsClosed A := (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le continuous_const (continuous_sideLine u v))
  have hbc : ContinuousOn b (frontier H) := by
    rw [hfr]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hbA) hZc hAc
    refine (he.continuousOn.comp ?_ fun z hz ↦ hseg hz).congr hbZ
    unfold lineParam
    fun_prop
  have key : ∀ z ∈ Z, ∀ w ∈ A, b z = b w → z = w := fun z hz w hw h ↦ by
    rw [hbA hw, hbZ hz, id] at h
    simp only at h
    rcases eq_or_lt_of_le (hseg hz).1 with h0 | h0
    · rw [eq_combo_of_sideLine_eq_zero huv hz.2, ← h, ← h0]
      simp [u]
    rcases eq_or_lt_of_le (hseg hz).2 with h1 | h1
    · rw [eq_combo_of_sideLine_eq_zero huv hz.2, ← h, h1]
      simp [v]
    have := he.norm_lt _ ⟨h0, h1⟩
    rw [h] at this
    exact absurd hw.1 this.ne
  have hbi : InjOn b (frontier H) := by
    rw [hfr]
    rintro z (hz | hz) w (hw | hw) h
    · rw [hbZ hz, hbZ hw] at h
      rw [eq_combo_of_sideLine_eq_zero huv hz.2, eq_combo_of_sideLine_eq_zero huv hw.2,
        he.injOn (hseg hz) (hseg hw) h]
    · exact key z hz w hw h
    · exact (key w hw z hz h.symm).symm
    · rwa [hbA hz, hbA hw] at h
  obtain ⟨G, hGc, hGi, hGb, hGo, hGp, hGbd, -, hGfr⟩ := exists_extension_of_frontier
    (convex_chordHalfDisc u v) (isCompact_chordHalfDisc u v)
    (interior_chordHalfDisc huv ▸ nonempty_openHalfDisc he.norm_zero he.norm_one huv) hbc hbi
  have himage : b '' frontier H = e '' Icc 0 1 ∪ A := by
    rw [hfr, image_union, hbA.image_eq, image_id, hbZ.image_eq]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_image_of_mem _ (hseg hz)
    · rintro _ ⟨t, ht, rfl⟩
      have hm : (1 - t) • u + t • v ∈ segment ℝ u v :=
        ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
      refine ⟨_, ⟨mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).segment_subset
        (by simp [u, he.norm_zero]) (by simp [v, he.norm_one]) hm),
        sideLine_eq_zero_of_mem_segment hm⟩, ?_⟩
      simp only [hpar]
  refine ⟨G, hGc, hGi, fun z hz h1 ↦ ?_, fun t ht ↦ ?_, ?_, hGp, hGo, hGfr.trans himage⟩
  · have hzA : z ∈ A := ⟨h1, hz.2⟩
    rw [hGb (hfr ▸ Or.inr hzA), hbA hzA, id]
  · have hm : (1 - t) • u + t • v ∈ segment ℝ u v :=
      ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
    have hz : (1 - t) • u + t • v ∈ Z :=
      ⟨mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).segment_subset
        (by simp [u, he.norm_zero]) (by simp [v, he.norm_one]) hm),
        sideLine_eq_zero_of_mem_segment hm⟩
    rw [hGb (hfr ▸ Or.inl hz), hbZ hz]
    simp only [hpar]
  · intro z hz
    by_cases hzi : z ∈ interior H
    · have hsub : closure (G '' interior H) ⊆ closedBall 0 1 := by
        refine closure_subset_of_frontier_subset isBounded_closedBall
          (isPreconnected_compl_closedBall 0 1) hGo hGbd ?_
        rw [hGfr, himage]
        rintro _ (⟨t, ht, rfl⟩ | ⟨h1, -⟩) <;> rw [mem_closedBall_zero_iff]
        · rcases eq_or_lt_of_le ht.1 with rfl | h0
          · exact he.norm_zero.le
          rcases eq_or_lt_of_le ht.2 with rfl | h1
          · exact he.norm_one.le
          · exact (he.norm_lt t ⟨h0, h1⟩).le
        · exact h1.le
      exact hsub (subset_closure (mem_image_of_mem _ hzi))
    · have hzf : z ∈ frontier H := ⟨subset_closure hz, hzi⟩
      rw [hGb hzf]
      rcases hfr ▸ hzf with hz' | hz'
      · rw [hbZ hz', mem_closedBall_zero_iff]
        have ht := hseg hz'
        rcases eq_or_lt_of_le ht.1 with h0 | h0
        · simp [← h0, he.norm_zero]
        rcases eq_or_lt_of_le ht.2 with h1 | h1
        · simp [h1, he.norm_one]
        · exact (he.norm_lt _ ⟨h0, h1⟩).le
      · simp [hbA hz', hz'.1]

/-- Some point of the circle lies strictly on a given side of a chord. -/
lemma exists_sphere_sideLine_pos {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ 0 < sideLine u v w := by
  set d := ‖v - u‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 huv.symm)
  refine ⟨-I * (v - u) * ((d⁻¹ : ℝ) : ℂ), ?_, ?_⟩
  · simp only [norm_mul, norm_neg, norm_I, norm_real, Real.norm_eq_abs, ← hd, one_mul]
    rw [abs_of_pos (inv_pos.2 hd0)]
    exact mul_inv_cancel₀ hd0.ne'
  have hsq : normSq (v - u) = d ^ 2 := normSq_eq_norm_sq _
  have hval : sideLine u v (-I * (v - u) * ((d⁻¹ : ℝ) : ℂ))
      = (v.re - u.re) * u.im - u.re * (v.im - u.im) + d := by
    have h2 : ∀ k : ℝ, sideLine u v (-I * (v - u) * (k : ℂ))
        = (v.re - u.re) * u.im - u.re * (v.im - u.im) + k * normSq (v - u) := fun k ↦ by
      simp [sideLine, mul_im, normSq_apply]
      ring
    rw [h2, hsq]
    field_simp
  rw [hval]
  have hu' : u.re * u.re + u.im * u.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hu, one_pow]
  have hv' : v.re * v.re + v.im * v.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hv, one_pow]
  have hd' : (v.re - u.re) ^ 2 + (v.im - u.im) ^ 2 = d ^ 2 := by
    rw [← hsq, normSq_apply, sub_re, sub_im]
    ring
  set c := (v.re - u.re) * u.im - u.re * (v.im - u.im)
  have hr : (u.re * v.re + u.im * v.im - 1) ^ 2 + c ^ 2 = d ^ 2 := by
    rw [← hd']
    simp only [c]
    linear_combination ((v.re - u.re) ^ 2 + (v.im - u.im) ^ 2
      + 2 * (u.re * (v.re - u.re) + u.im * (v.im - u.im))
      + (u.re * u.re + u.im * u.im - 1)) * hu'
  have hne : u.re * v.re + u.im * v.im - 1 < 0 := by nlinarith
  nlinarith

/-- **Straightening a crosscut**: a homeomorphism of the closed disc that fixes the circle
carries the chord through the ends of a crosscut onto the crosscut. -/
theorem IsCrosscut.exists_straighten (he : IsCrosscut e) :
    ∃ G : ℂ → ℂ, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' closedBall 0 1 = closedBall 0 1 ∧ (∀ z, ‖z‖ = 1 → G z = z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G ((1 - t) • e 0 + t • e 1) = e t := by
  classical
  obtain ⟨P, hPc, hPi, hPA, hPe, hPm, hPp, hPo, hPf⟩ := he.exists_halfMap
  obtain ⟨N, hNc, hNi, hNA, hNe, hNm, hNp, hNo, hNf⟩ := he.reverse.exists_halfMap
  simp only [sub_zero, sub_self] at hNc hNi hNA hNe hNm hNp hNo hNf
  set u := e 0 with hu
  set v := e 1 with hv
  have huv : u ≠ v := he.ne
  have hrev : (fun t ↦ e (1 - t)) '' Icc (0 : ℝ) 1 = e '' Icc 0 1 := by
    rw [← image_image e (fun t ↦ 1 - t)]
    simp
  rw [hrev] at hNf
  have hN : ∀ z, z ∈ chordHalfDisc v u ↔ ‖z‖ ≤ 1 ∧ sideLine u v z ≤ 0 := fun z ↦ by
    simp [chordHalfDisc, sideLine_swap u v]
  have hP : ∀ z, z ∈ chordHalfDisc u v ↔ ‖z‖ ≤ 1 ∧ 0 ≤ sideLine u v z := fun z ↦ by
    simp [chordHalfDisc]
  have hagree : ∀ z, ‖z‖ ≤ 1 → sideLine u v z = 0 →
      P z = e (lineParam u v z) ∧ N z = e (lineParam u v z) := fun z h1 h0 ↦ by
    obtain ⟨ht, -⟩ := mem_segment_of_sideLine_eq_zero he.norm_zero he.norm_one huv h0 h1
    have heq := eq_combo_of_sideLine_eq_zero huv h0
    have h := hPe _ ht
    have h' := hNe (1 - lineParam u v z) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [sub_sub_cancel] at h'
    rw [add_comm, ← heq] at h'
    rw [← heq] at h
    exact ⟨h, h'⟩
  set OP := P '' interior (chordHalfDisc u v)
  set ON := N '' interior (chordHalfDisc v u)
  have hball : ∀ O : Set ℂ, IsOpen O → O ⊆ closedBall 0 1 → O ⊆ ball 0 1 := fun O ho h ↦ by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_maximal h ho
  have hOP : OP ⊆ ball 0 1 := hball _ hPo (hPm.mono_left interior_subset).image_subset
  have hON : ON ⊆ ball 0 1 := hball _ hNo (hNm.mono_left interior_subset).image_subset
  have hPd : ∀ z ∈ OP, z ∉ e '' Icc 0 1 := fun z hz h ↦ by
    have : z ∈ frontier OP := hPf ▸ Or.inl h
    rw [hPo.frontier_eq] at this
    exact this.2 hz
  have hNd : ∀ z ∈ ON, z ∉ e '' Icc 0 1 := fun z hz h ↦ by
    have : z ∈ frontier ON := hNf ▸ Or.inl h
    rw [hNo.frontier_eq] at this
    exact this.2 hz
  have hdisj : Disjoint OP ON := by
    have hsub : ON ⊆ OP ∪ (closure OP)ᶜ := fun z hz ↦ by
      by_contra h
      simp only [mem_union, mem_compl_iff, not_or, not_not] at h
      have hf : z ∈ frontier OP := by rw [hPo.frontier_eq]; exact ⟨h.2, h.1⟩
      rcases hPf ▸ hf with h' | h'
      · exact hNd z hz h'
      · exact (mem_ball_zero_iff.1 (hON hz)).ne h'.1
    refine disjoint_left.2 fun z hzP hzN ↦ ?_
    have hall : ON ⊆ OP := hNp.subset_left_of_subset_union hPo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hsub ⟨z, hzN, hzP⟩
    obtain ⟨w, hw1, hw⟩ := exists_sphere_sideLine_pos he.norm_one he.norm_zero huv.symm
    have hwN : w ∈ closure ON := frontier_subset_closure (hNf ▸ Or.inr ⟨hw1, hw.le⟩)
    have hwf : w ∈ frontier OP := by
      rw [hPo.frontier_eq]
      exact ⟨closure_mono hall hwN, fun h ↦ (mem_ball_zero_iff.1 (hOP h)).ne hw1⟩
    rw [← hu, ← hv, sideLine_swap u v] at hw
    rcases hPf ▸ hwf with ⟨t, ht, rfl⟩ | h'
    · rcases eq_or_lt_of_le ht.1 with rfl | h0
      · simp [u, sideLine] at hw
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · simp [u, v, sideLine, mul_im] at hw
        linarith
      · exact (he.norm_lt t ⟨h0, h1⟩).ne hw1
    · linarith [h'.2]
  set G : ℂ → ℂ := fun z ↦ if 0 ≤ sideLine u v z then P z else N z
  have hGP : EqOn G P (chordHalfDisc u v) := fun z hz ↦ if_pos ((hP z).1 hz).2
  have hGN : EqOn G N (chordHalfDisc v u) := fun z hz ↦ by
    obtain ⟨h1, h2⟩ := (hN z).1 hz
    by_cases h : 0 ≤ sideLine u v z
    · obtain ⟨a, b⟩ := hagree z h1 (le_antisymm h2 h)
      simp only [G, if_pos h, a, b]
    · exact if_neg h
  have hcover : closedBall (0 : ℂ) 1 = chordHalfDisc u v ∪ chordHalfDisc v u := ext fun z ↦ by
    rw [mem_union, hP, hN, mem_closedBall_zero_iff, ← and_or_left]
    exact (and_iff_left (le_total _ _)).symm
  have hGc : ContinuousOn G (closedBall 0 1) := by
    rw [hcover]
    exact (hPc.congr hGP).union_of_isClosed (hNc.congr hGN)
      (isCompact_chordHalfDisc u v).isClosed (isCompact_chordHalfDisc v u).isClosed
  have hfix : ∀ z, ‖z‖ = 1 → G z = z := fun z h1 ↦ by
    rcases le_total 0 (sideLine u v z) with h | h
    · rw [hGP ((hP z).2 ⟨h1.le, h⟩)]
      exact hPA z ((hP z).2 ⟨h1.le, h⟩) h1
    · rw [hGN ((hN z).2 ⟨h1.le, h⟩)]
      exact hNA z ((hN z).2 ⟨h1.le, h⟩) h1
  have hPint : ∀ {z}, ‖z‖ < 1 → 0 < sideLine u v z → G z ∈ OP := fun {z} h1 h ↦ by
    rw [hGP ((hP z).2 ⟨h1.le, h.le⟩)]
    exact mem_image_of_mem _ (interior_chordHalfDisc huv ▸ ⟨mem_ball_zero_iff.2 h1, h⟩)
  have hNint : ∀ {z}, ‖z‖ < 1 → sideLine u v z < 0 → G z ∈ ON := fun {z} h1 h ↦ by
    rw [hGN ((hN z).2 ⟨h1.le, h.le⟩)]
    refine mem_image_of_mem _ (interior_chordHalfDisc huv.symm ▸ ⟨mem_ball_zero_iff.2 h1, ?_⟩)
    rw [mem_ofPred_eq, sideLine_swap u v]
    linarith
  have hGline : ∀ {z}, ‖z‖ ≤ 1 → sideLine u v z = 0 → G z ∈ e '' Icc 0 1 := fun {z} h1 h ↦ by
    rw [hGP ((hP z).2 ⟨h1, h.ge⟩), (hagree z h1 h).1]
    exact mem_image_of_mem _ (mem_segment_of_sideLine_eq_zero he.norm_zero he.norm_one huv h h1).1
  have hGi : InjOn G (closedBall 0 1) := by
    have aux : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → 0 < sideLine u v z → sideLine u v w < 0 →
        G z ≠ G w := by
      intro z w hz hw h1 h2 h
      rcases lt_or_eq_of_le hz with hz' | hz'
      · have hzO := hPint hz' h1
        rcases lt_or_eq_of_le hw with hw' | hw'
        · exact disjoint_left.1 hdisj hzO (h ▸ hNint hw' h2)
        · rw [h, hfix w hw'] at hzO
          exact (mem_ball_zero_iff.1 (hOP hzO)).ne hw'
      · rcases lt_or_eq_of_le hw with hw' | hw'
        · have hwO := hNint hw' h2
          rw [← h, hfix z hz'] at hwO
          exact (mem_ball_zero_iff.1 (hON hwO)).ne hz'
        · rw [hfix z hz', hfix w hw'] at h
          subst h
          linarith
    intro z hz w hw h
    rw [mem_closedBall_zero_iff] at hz hw
    rcases le_or_gt 0 (sideLine u v z) with h1 | h1 <;>
      rcases le_or_gt 0 (sideLine u v w) with h2 | h2
    · rw [hGP ((hP z).2 ⟨hz, h1⟩), hGP ((hP w).2 ⟨hw, h2⟩)] at h
      exact hPi ((hP z).2 ⟨hz, h1⟩) ((hP w).2 ⟨hw, h2⟩) h
    · rcases eq_or_lt_of_le h1 with h0 | h0
      · rw [hGN ((hN z).2 ⟨hz, h0.ge⟩), hGN ((hN w).2 ⟨hw, h2.le⟩)] at h
        exact hNi ((hN z).2 ⟨hz, h0.ge⟩) ((hN w).2 ⟨hw, h2.le⟩) h
      · exact absurd h (aux z w hz hw h0 h2)
    · rcases eq_or_lt_of_le h2 with h0 | h0
      · rw [hGN ((hN z).2 ⟨hz, h1.le⟩), hGN ((hN w).2 ⟨hw, h0.ge⟩)] at h
        exact hNi ((hN z).2 ⟨hz, h1.le⟩) ((hN w).2 ⟨hw, h0.ge⟩) h
      · exact absurd h.symm (aux w z hw hz h0 h1)
    · rw [hGN ((hN z).2 ⟨hz, h1.le⟩), hGN ((hN w).2 ⟨hw, h2.le⟩)] at h
      exact hNi ((hN z).2 ⟨hz, h1.le⟩) ((hN w).2 ⟨hw, h2.le⟩) h
  have hmaps : MapsTo G (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    rcases hcover ▸ hz with h | h
    · exact hGP h ▸ hPm h
    · exact hGN h ▸ hNm h
  refine ⟨G, hGc, hGi, hmaps.image_subset.antisymm ?_, hfix, fun t ht ↦ ?_⟩
  · have hopen : IsOpen (G '' ball 0 1) := isOpen_image_of_continuousOn_injOn isOpen_ball
      (hGc.mono ball_subset_closedBall) (hGi.mono ball_subset_closedBall)
    have hsub : G '' ball 0 1 ⊆ ball 0 1 :=
      hball _ hopen ((hmaps.mono_left ball_subset_closedBall).image_subset)
    have hKc : IsClosed (G '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn hGc).isClosed
    have hsplit : ball (0 : ℂ) 1 ⊆ G '' ball 0 1 ∪ (G '' closedBall 0 1)ᶜ := fun y hy ↦ by
      by_cases hyK : y ∈ G '' closedBall 0 1
      · obtain ⟨x, hx, rfl⟩ := hyK
        refine Or.inl ⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).lt_of_ne fun h ↦ ?_),
          rfl⟩
        rw [hfix x h] at hy
        exact (mem_ball_zero_iff.1 hy).ne h
      · exact Or.inr hyK
    have hb : ball (0 : ℂ) 1 ⊆ G '' ball 0 1 :=
      (convex_ball (0 : ℂ) 1).isPreconnected.subset_left_of_subset_union hopen hKc.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hsplit
        ⟨G 0, hsub ⟨0, mem_ball_self one_pos, rfl⟩, 0, mem_ball_self one_pos, rfl⟩
    have := closure_minimal (hb.trans (image_mono ball_subset_closedBall)) hKc
    rwa [closure_ball (0 : ℂ) one_ne_zero] at this
  · have hm : (1 - t) • u + t • v ∈ segment ℝ u v :=
      ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
    have h0 := sideLine_eq_zero_of_mem_segment hm
    have h1 : ‖(1 - t) • u + t • v‖ ≤ 1 := mem_closedBall_zero_iff.1
      ((convex_closedBall (0 : ℂ) 1).segment_subset (by simp [u, he.norm_zero])
        (by simp [v, he.norm_one]) hm)
    rw [hGP ((hP _).2 ⟨h1, h0.ge⟩)]
    exact hPe t ht

end Port

end
