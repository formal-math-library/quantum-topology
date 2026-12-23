/-
Proper arcs in the disc are chords.
-/
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Topology.ConvexCuts
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Proper arcs in the disc are chords

A proper arc of the closed disc is carried onto the segment between its ends by a homeomorphism
of the disc that fixes the rim.  So it is a squeezable cut, and finitely many disjoint proper arcs
are carried onto disjoint segments at once, still fixing the rim.

## Main definitions

* `SkeinStructure.Guts.chordMap`: the affine function that vanishes on a chord.

## Main results

* `SkeinStructure.Guts.setOf_chordMap_eq_zero`: in the disc it vanishes on the segment only.
* `SkeinStructure.Guts.exists_homeomorph_chord`: one arc is straightened.
* `SkeinStructure.Guts.isGoodCut_arc`: a proper arc is a squeezable cut of the disc.
* `SkeinStructure.Guts.exists_homeomorph_chords`: disjoint arcs are straightened at once.
-/

open Set Metric Topology
open scoped unitInterval ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts

/-- The affine function that vanishes on the line through `p` and `q`. -/
def chordMap (p q : ℂ) : ℂ →ᵃ[ℝ] ℝ :=
  (Complex.imLm.comp (LinearMap.mulRight ℝ (conj (q - p)))).toAffineMap.comp
    (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ p)

/-- The value of the function of a chord. -/
theorem chordMap_apply (p q z : ℂ) : chordMap p q z = ((z - p) * conj (q - p)).im := rfl

/-- The function of a chord is continuous. -/
theorem continuous_chordMap (p q : ℂ) : Continuous (chordMap p q) :=
  (chordMap p q).continuous_of_finiteDimensional

/-- In the disc the function of a chord vanishes on the segment only. -/
theorem setOf_chordMap_eq_zero {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    closedBall (0 : ℂ) 1 ∩ {z | chordMap p q z = 0} = segment ℝ p q := by
  have hd : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hpq)
  have hd2 : 0 < Complex.normSq (q - p) := Complex.normSq_pos.2 hd
  have hp2 : Complex.normSq p = 1 := by rw [Complex.normSq_eq_norm_sq, hp, one_pow]
  have hq2 : Complex.normSq q = 1 := by rw [Complex.normSq_eq_norm_sq, hq, one_pow]
  have key : ∀ t : ℝ, Complex.normSq (p + t • (q - p)) = 1 + (t ^ 2 - t) * Complex.normSq (q - p) :=
      fun t => by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul] at *
    linear_combination (1 - t) * hp2 + t * hq2
  rw [segment_eq_image']
  ext z
  simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred, mem_image]
  constructor
  · rintro ⟨hz, h0⟩
    rw [chordMap_apply] at h0
    have hw : (z - p) / (q - p) =
        (((z - p) * conj (q - p)).re / Complex.normSq (q - p) : ℝ) := by
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re, Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      · rw [Complex.ofReal_im, Complex.div_im, ← sub_div,
          div_eq_zero_iff]
        rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0
        exact Or.inl (by linarith)
    set t := ((z - p) * conj (q - p)).re / Complex.normSq (q - p)
    have hz' : z = p + t • (q - p) := by
      rw [Complex.real_smul, ← hw, div_mul_cancel₀ _ hd]
      ring
    refine ⟨t, ?_, hz'.symm⟩
    have hle : Complex.normSq z ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    rw [hz', key] at hle
    constructor <;> by_contra! hc <;> nlinarith [mul_pos hd2 (show 0 < t ^ 2 - t by nlinarith)]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have h := key t
      rw [Complex.normSq_eq_norm_sq] at h
      have hle : (t ^ 2 - t) * Complex.normSq (q - p) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hd2.le
      nlinarith [norm_nonneg (p + t • (q - p))]
    · rw [chordMap_apply, add_sub_cancel_left, smul_mul_assoc, Complex.smul_im,
        Complex.mul_conj, Complex.ofReal_im, smul_zero]

/-- The rim point on neither end of a chord is off its line. -/
theorem chordMap_ne_zero {p q z : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q)
    (hz : ‖z‖ = 1) (hzp : z ≠ p) (hzq : z ≠ q) : chordMap p q z ≠ 0 := fun h => by
  have hs : z ∈ segment ℝ p q := setOf_chordMap_eq_zero hp hq hpq ▸
    ⟨mem_closedBall_zero_iff.2 hz.le, h⟩
  have hin : z ∈ openSegment ℝ p q := mem_openSegment_of_ne_left_right hzp.symm hzq.symm hs
  exact (mem_ball_zero_iff.1 ((interior_closedBall (0 : ℂ) one_ne_zero).subset
    (((strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
      (mem_closedBall_zero_iff.2 hp.le) (mem_closedBall_zero_iff.2 hq.le) hpq) hin))).ne hz

/-- A proper arc of the disc is carried onto the segment between its ends by a homeomorphism of
the disc that fixes the rim. -/
theorem exists_homeomorph_chord (α : C(I, closedBall (0 : ℂ) 1)) (hα : IsEmbedding α)
    (hrim : ∀ s, ‖(α s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) :
    ∃ Φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ z = z) ∧
      Φ '' range α = {z : closedBall (0 : ℂ) 1 | chordMap (α 0) (α 1) z = 0} := by
  have hp : ‖(α 0 : ℂ)‖ = 1 := (hrim 0).2 (Or.inl rfl)
  have hq : ‖(α 1 : ℂ)‖ = 1 := (hrim 1).2 (Or.inr rfl)
  have hpq : (α 0 : ℂ) ≠ α 1 := fun h =>
    zero_ne_one (α := I) (hα.injective (Subtype.ext h))
  have hL : Jordan.IsArc ((fun s => (α s : ℂ)) '' univ) (α 0 : ℂ) (α 1) := by
    refine ⟨fun t => (α (projIcc 0 1 zero_le_one t) : ℂ), ?_, ?_, ?_, by simp, by simp⟩
    · exact (continuous_subtype_val.comp (α.continuous.comp continuous_projIcc)).continuousOn
    · intro s hs t ht h
      have := congrArg Subtype.val (hα.injective (Subtype.ext h))
      rwa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at this
    · ext z
      constructor
      · rintro ⟨t, -, rfl⟩
        exact ⟨projIcc 0 1 zero_le_one t, trivial, rfl⟩
      · rintro ⟨s, -, rfl⟩
        exact ⟨s, s.2, by simp⟩
  have hL' : Jordan.IsArc (segment ℝ (α 0 : ℂ) (α 1)) (α 0 : ℂ) (α 1) := by
    refine ⟨AffineMap.lineMap (α 0 : ℂ) (α 1 : ℂ), by fun_prop, ?_, ?_, by simp, by simp⟩
    · exact (AffineMap.lineMap_injective ℝ hpq).injOn
    · rw [segment_eq_image_lineMap]
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ interior (closedBall (0 : ℂ) 1) ∨ ‖z‖ = 1 :=
    fun z hz => (mem_closedBall_zero_iff.1 hz).lt_or_eq.imp_left fun h => by
      rw [interior_closedBall _ one_ne_zero]; exact mem_ball_zero_iff.2 h
  have hfr : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ frontier (closedBall (0 : ℂ) 1) := fun h => by
    rw [frontier_closedBall _ one_ne_zero]; exact mem_sphere_zero_iff_norm.2 h
  obtain ⟨Ψ, hΨ, hΨL⟩ := Jordan.exists_homeomorph_crosscut_of_convex (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) hL hL' (hfr hp) (hfr hq)
    (by
      rintro _ ⟨s, -, rfl⟩
      refine (hmem _ (α s).2).imp_right fun h => ?_
      rcases (hrim s).1 h with rfl | rfl <;> simp)
    (fun z hz => by
      rw [← setOf_chordMap_eq_zero hp hq hpq] at hz
      refine (hmem _ hz.1).imp_right fun h => ?_
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact chordMap_ne_zero hp hq hpq h hne.1 hne.2 hz.2)
  rw [interior_closedBall _ one_ne_zero] at hΨ
  have hball : ∀ z, z ∈ closedBall (0 : ℂ) 1 ↔ Ψ z ∈ closedBall (0 : ℂ) 1 := fun z => by
    constructor
    · intro hz
      by_contra h
      have := Ψ.injective (hΨ (Ψ z) fun h' => h (ball_subset_closedBall h'))
      exact h (this.symm ▸ hz)
    · intro hz
      by_contra h
      rw [hΨ z fun h' => h (ball_subset_closedBall h')] at hz
      exact h hz
  refine ⟨Ψ.subtype hball, fun z hz => Subtype.ext (hΨ _ fun h =>
    (mem_ball_zero_iff.1 h).ne hz), ?_⟩
  refine Subtype.val_injective.image_injective ?_
  have h1 : (Subtype.val '' (Ψ.subtype hball '' range α) : Set ℂ) =
      Ψ '' ((fun s => (α s : ℂ)) '' univ) := by
    rw [image_image, image_univ, ← range_comp, ← range_comp]
    rfl
  rw [h1, hΨL, ← setOf_chordMap_eq_zero hp hq hpq, ← Subtype.image_preimage_coe]
  rfl

/-- A chord cuts the disc into squeezable halves. -/
theorem isGoodCut_chordMap {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    BallCut.IsGoodCut ℂ ℝ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}
      {z : closedBall (0 : ℂ) 1 | chordMap p q z = 0} := by
  have hd : 0 < Complex.normSq (q - p) := Complex.normSq_pos.2 (sub_ne_zero.2 hpq.symm)
  have hm : ‖p + (1 / 2 : ℝ) • (q - p)‖ < 1 := mem_ball_zero_iff.1 <|
    (interior_closedBall (0 : ℂ) one_ne_zero).subset <|
      (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
        (mem_closedBall_zero_iff.2 hp.le) (mem_closedBall_zero_iff.2 hq.le) hpq <| by
      rw [openSegment_eq_image']
      exact ⟨1 / 2, by norm_num, rfl⟩
  set m := p + (1 / 2 : ℝ) • (q - p) with hmdef
  set δ := (1 - ‖m‖) / (1 + ‖q - p‖)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hside : ∀ s : ℝ, |s| ≤ δ → m + s • (Complex.I * (q - p)) ∈ closedBall (0 : ℂ) 1 ∧
      chordMap p q (m + s • (Complex.I * (q - p))) = s * Complex.normSq (q - p) := fun s hs => by
    refine ⟨mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_), ?_⟩
    · rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs]
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖q - p‖)).1 hs
      nlinarith [abs_nonneg s, norm_nonneg (q - p)]
    · rw [hmdef, chordMap_apply]
      simp [Complex.normSq_apply]
      ring
  obtain ⟨hx, hneg⟩ := hside (-δ) (by rw [abs_neg, abs_of_pos hδ])
  obtain ⟨hy, hpos⟩ := hside δ (by rw [abs_of_pos hδ])
  have key := BallCut.isGoodCut_hyperplane (E := ℂ) (F := ℝ) (f := chordMap p q)
    rfl (by simp [Complex.finrank_real_complex]) (convex_closedBall (0 : ℂ) 1)
    (isCompact_closedBall _ _) (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    ⟨_, hx, by rw [hneg]; nlinarith⟩ ⟨_, hy, by rw [hpos]; positivity⟩
  convert key using 1
  ext z
  simp [frontier_closedBall (0 : ℂ) one_ne_zero]

/-- **A proper arc is a squeezable cut of the disc.** -/
theorem isGoodCut_arc (α : C(I, closedBall (0 : ℂ) 1)) (hα : IsEmbedding α)
    (hrim : ∀ s, ‖(α s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) :
    BallCut.IsGoodCut ℂ ℝ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} (range α) := by
  obtain ⟨Φ, hΦ, hΦα⟩ := exists_homeomorph_chord α hα hrim
  have h := (isGoodCut_chordMap ((hrim 0).2 (Or.inl rfl)) ((hrim 1).2 (Or.inr rfl))
    fun h => zero_ne_one (α := I) (hα.injective (Subtype.ext h))).image Φ.symm
      (S' := {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) ?_
  · rwa [← hΦα, image_image, show (fun z => Φ.symm (Φ z)) = id from funext Φ.symm_apply_apply,
      image_id] at h
  · rw [Φ.image_symm]
    ext z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : ‖(Φ z : ℂ)‖ = 1 := h
      rw [← Φ.injective (hΦ _ h')]
      exact h'
    · show ‖(Φ z : ℂ)‖ = 1
      rw [hΦ z h]
      exact h

/-- A preconnected set off a chord is on one side of it. -/
theorem chordMap_mul_pos {p q : ℂ} {S : Set (closedBall (0 : ℂ) 1)} (hS : IsPreconnected S)
    (h0 : ∀ z ∈ S, chordMap p q z ≠ 0) {x y : closedBall (0 : ℂ) 1} (hx : x ∈ S) (hy : y ∈ S) :
    0 < chordMap p q x * chordMap p q y := by
  have hc := (continuous_chordMap p q).comp (continuous_subtype_val (p := (· ∈ closedBall (0 : ℂ) 1)))
  by_contra! h
  rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨z, hz, hz0⟩ := hS.intermediate_value₂ hy hx hc.continuousOn continuousOn_const h2 h1
    exact h0 z hz hz0
  · obtain ⟨z, hz, hz0⟩ := hS.intermediate_value₂ hx hy hc.continuousOn continuousOn_const h1 h2
    exact h0 z hz hz0

/-- The segments of the ends of two disjoint proper arcs are disjoint. -/
theorem disjoint_chordMap {α β : C(I, closedBall (0 : ℂ) 1)} (hα : IsEmbedding α)
    (hαr : ∀ s, ‖(α s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) (hβr : ∀ s, ‖(β s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1)
    (hβ : IsEmbedding β) (hd : Disjoint (range α) (range β)) :
    Disjoint {z : closedBall (0 : ℂ) 1 | chordMap (α 0) (α 1) z = 0}
      {z : closedBall (0 : ℂ) 1 | chordMap (β 0) (β 1) z = 0} := by
  obtain ⟨Φ, hΦ, hΦα⟩ := exists_homeomorph_chord α hα hαr
  have hne : ∀ z ∈ Φ '' range β, chordMap (α 0) (α 1) (z : closedBall (0 : ℂ) 1) ≠ 0 := by
    rintro _ ⟨w, hw, rfl⟩ h0
    obtain ⟨v, hv, hvw⟩ := hΦα.symm.subset (show Φ w ∈ {z : closedBall (0 : ℂ) 1 | chordMap (α 0) (α 1) z = 0} from h0)
    exact disjoint_left.1 hd hv (Φ.injective hvw ▸ hw)
  have hend : ∀ s, s = 0 ∨ s = 1 → β s ∈ Φ '' range β := fun s hs =>
    ⟨β s, mem_range_self s, hΦ _ ((hβr s).2 hs)⟩
  have hpos := chordMap_mul_pos ((isPreconnected_range β.continuous).image _ Φ.continuous.continuousOn)
    hne (hend 0 (Or.inl rfl)) (hend 1 (Or.inr rfl))
  refine disjoint_left.2 fun z (hz : chordMap (α 0) (α 1) z = 0) (hz' : chordMap (β 0) (β 1) z = 0) => ?_
  have hs : (z : ℂ) ∈ segment ℝ (β 0 : ℂ) (β 1) :=
    setOf_chordMap_eq_zero ((hβr 0).2 (Or.inl rfl)) ((hβr 1).2 (Or.inr rfl))
      (fun h => zero_ne_one (α := I) (hβ.injective (Subtype.ext h))) ▸
        (show (z : ℂ) ∈ closedBall (0 : ℂ) 1 ∩ {w : ℂ | chordMap (β 0) (β 1) w = 0} from ⟨z.2, hz'⟩)
  rw [segment_eq_image_lineMap] at hs
  obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := hs
  rw [← htz, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul,
    smul_eq_mul] at hz
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases eq_or_lt_of_le ht0 with rfl | ht <;> nlinarith

/-- **Disjoint proper arcs are chords.**  A homeomorphism of the disc fixing the rim carries
each onto the segment between its ends. -/
theorem exists_homeomorph_chords {n : ℕ} (α : Fin n → C(I, closedBall (0 : ℂ) 1))
    (hα : ∀ j, IsEmbedding (α j)) (hrim : ∀ j s, ‖(α j s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1)
    (hd : Pairwise fun i j => Disjoint (range (α i)) (range (α j))) :
    ∃ Φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ z = z) ∧
      ∀ j, Φ '' range (α j) = {z : closedBall (0 : ℂ) 1 | chordMap (α j 0) (α j 1) z = 0} := by
  have hp : ∀ j, ‖(α j 0 : ℂ)‖ = 1 := fun j => (hrim j 0).2 (Or.inl rfl)
  have hq : ∀ j, ‖(α j 1 : ℂ)‖ = 1 := fun j => (hrim j 1).2 (Or.inr rfl)
  have hpq : ∀ j, (α j 0 : ℂ) ≠ α j 1 := fun j h =>
    zero_ne_one (α := I) ((hα j).injective (Subtype.ext h))
  let S : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1}
  have hX : BallCut.IsBallPair ℂ (univ : Set (closedBall (0 : ℂ) 1)) S :=
    ⟨Homeomorph.Set.univ _, fun _ => Iff.rfl⟩
  have hgood : ∀ j, BallCut.IsGoodCut ℂ ℝ S (range (α j)) ∧
      BallCut.IsGoodCut ℂ ℝ S {z : closedBall (0 : ℂ) 1 | chordMap (α j 0) (α j 1) z = 0} :=
    fun j => ⟨isGoodCut_arc (α j) (hα j) (hrim j), isGoodCut_chordMap (hp j) (hq j) (hpq j)⟩
  have hsub : ∀ j, range (α j) ∩ S =
      {z : closedBall (0 : ℂ) 1 | chordMap (α j 0) (α j 1) z = 0} ∩ S := fun j => by
    ext z
    refine and_congr_left fun hz => ⟨?_, fun h0 => ?_⟩
    · rintro ⟨s, rfl⟩
      rcases (hrim j s).1 hz with rfl | rfl <;> simp [chordMap_apply]; ring
    · by_contra h
      exact chordMap_ne_zero (hp j) (hq j) (hpq j) hz
        (fun e => h ⟨0, (Subtype.ext e).symm⟩) (fun e => h ⟨1, (Subtype.ext e).symm⟩) h0
  obtain ⟨Φ, hΦ, hΦα⟩ := BallCut.exists_homeomorph_image_eq hX hd
    (fun i j hij => disjoint_chordMap (hα i) (hrim i) (hrim j) (hα j) (hd hij))
    (fun j => by obtain ⟨A, B, h, -⟩ := (hgood j).1; exact ⟨A, B, h⟩)
    (fun j => by obtain ⟨A, B, h, -⟩ := (hgood j).2; exact ⟨A, B, h⟩)
    (fun i _ _ => Or.inl (hgood i)) (g := id) continuousOn_id (bijOn_id S)
    (fun j => by rw [image_id, hsub])
  exact ⟨Φ, fun z hz => hΦ hz, hΦα⟩

end SkeinStructure.Guts

end
