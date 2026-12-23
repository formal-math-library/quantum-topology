/-
Maps of the 3-sphere given by positively homogeneous maps of ℝ⁴, and the crushing of a lens.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FinCases

/-!
# Homogeneous maps of the 3-sphere

A continuous map of `ℝ⁴` which is positively homogeneous and vanishes only at the origin induces a
map of the unit sphere by normalisation. The family `crush r` presses the half `u 2 ≤ 0` in the
direction of `u 3` flat as `r` tends to `1`. It is used in the examples of H-moves.
-/

noncomputable section

open Set
open scoped unitInterval

namespace SpineCalculus.MoveModels

/-- Four-dimensional space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
abbrev Sphere : Type := Metric.sphere (0 : Space) 1

/-- The direction of a vector. -/
def direction (v : Space) (hv : v ≠ 0) : Sphere :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

/-- A point of the sphere is not zero. -/
theorem coe_ne_zero (p : Sphere) : (p : Space) ≠ 0 := by
  intro h
  have := mem_sphere_zero_iff_norm.1 p.2
  simp [h] at this

/-- A point is its own direction. -/
theorem direction_coe (p : Sphere) : direction p (coe_ne_zero p) = p :=
  Subtype.ext (by simp [direction, mem_sphere_zero_iff_norm.1 p.2])

/-- Vectors on one ray have one direction. -/
theorem direction_eq_of_smul {v w : Space} (hv : v ≠ 0) (hw : w ≠ 0) {c : ℝ} (hc : 0 < c)
    (h : w = c • v) : direction w hw = direction v hv := by
  subst h
  refine Subtype.ext ?_
  simp only [direction, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  field_simp

/-- Vectors with one direction lie on one ray. -/
theorem exists_smul_of_direction_eq {v w : Space} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : direction w hw = direction v hv) : ∃ c : ℝ, 0 < c ∧ w = c • v := by
  refine ⟨‖w‖ / ‖v‖, div_pos (norm_pos_iff.2 hw) (norm_pos_iff.2 hv), ?_⟩
  have := congrArg (fun p : Sphere => ‖w‖ • (p : Space)) h
  simp only [direction] at this
  rwa [smul_inv_smul₀ (norm_ne_zero_iff.2 hw), smul_smul, ← div_eq_mul_inv] at this

/-- The direction depends continuously on a vector that does not vanish. -/
theorem continuous_direction {X : Type*} [TopologicalSpace X] {f : X → Space} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => direction (f x) (h x) :=
  ((hf.norm.inv₀ fun x => norm_ne_zero_iff.2 (h x)).smul hf).subtype_mk _

/-- A positively homogeneous bijection of `ℝ⁴` gives a bijection of the sphere. -/
theorem isHomeomorph_of_homogeneous (g : Space → Space) (hg : Continuous g)
    (hsmul : ∀ (c : ℝ) v, 0 ≤ c → g (c • v) = c • g v) (hbij : Function.Bijective g)
    (h0 : ∀ p : Sphere, g p ≠ 0) :
    IsHomeomorph fun p : Sphere => direction (g p) (h0 p) := by
  have : CompactSpace Sphere := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  refine isHomeomorph_iff_continuous_bijective.2
    ⟨continuous_direction (hg.comp continuous_subtype_val) h0, fun p q h => ?_, fun q => ?_⟩
  · obtain ⟨c, hc, he⟩ := exists_smul_of_direction_eq (h0 q) (h0 p) h
    rw [← hsmul c _ hc.le] at he
    have he := hbij.1 he
    have hn := congrArg (fun v : Space => ‖v‖) he
    simp only [norm_smul, Real.norm_of_nonneg hc.le, mem_sphere_zero_iff_norm.1 p.2,
      mem_sphere_zero_iff_norm.1 q.2, mul_one] at hn
    exact Subtype.ext (by rw [he, ← hn, one_smul])
  · obtain ⟨v, hv⟩ := hbij.2 q
    have hv0 : v ≠ 0 := fun h => coe_ne_zero q (by
      have := hsmul 0 0 le_rfl
      rw [zero_smul, zero_smul] at this
      rw [← hv, h, this])
    refine ⟨direction v hv0, ?_⟩
    refine (direction_eq_of_smul (coe_ne_zero q) _ (inv_pos.2 (norm_pos_iff.2 hv0)) ?_).trans
      (direction_coe q)
    show g (‖v‖⁻¹ • v) = _
    rw [hsmul _ _ (inv_nonneg.2 (norm_nonneg _)), hv]

/-! ### The crushing -/

/-- The value clamped between `-(max b 0)` and `max b 0`. -/
def clamp (b z : ℝ) : ℝ := max (-(max b 0)) (min (max b 0) z)

/-- The map that presses the half `u 2 ≤ 0` flat in the direction of `u 3`, at the stage `r`. -/
def crush (r : ℝ) (u : Space) : Space :=
  !₂[u 0, u 1, u 2 - r * |u 3|, (1 - r) * u 3 + r * clamp (u 2) (u 3)]

/-- The crushing is continuous in the stage and the vector. -/
theorem continuous_crush : Continuous fun p : ℝ × Space => crush p.1 p.2 := by
  have h : ∀ i, Continuous fun p : ℝ × Space => p.2 i := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hb : Continuous fun p : ℝ × Space => max (p.2 2) (0 : ℝ) := (h 2).max continuous_const
  fin_cases i
  exacts [h 0, h 1, (h 2).sub (continuous_fst.mul (h 3).abs),
    ((continuous_const.sub continuous_fst).mul (h 3)).add
      (continuous_fst.mul (hb.neg.max (hb.min (h 3))))]

/-- At the stage `0` nothing moves. -/
theorem crush_zero (u : Space) : crush 0 u = u := by
  ext i; fin_cases i <;> simp [crush]

/-- Clamping commutes with scaling. -/
theorem clamp_mul {c : ℝ} (hc : 0 ≤ c) (b z : ℝ) : clamp (c * b) (c * z) = c * clamp b z := by
  rw [clamp, clamp, mul_max_of_nonneg _ _ hc, mul_min_of_nonneg _ _ hc,
    mul_neg, mul_max_of_nonneg _ _ hc, mul_zero]

/-- The crushing is positively homogeneous. -/
theorem crush_smul (r : ℝ) (c : ℝ) (u : Space) (hc : 0 ≤ c) :
    crush r (c • u) = c • crush r u := by
  ext i
  fin_cases i <;> simp [crush, abs_mul, abs_of_nonneg hc, clamp_mul hc] <;> ring

/-- The crushing kills no vector. -/
theorem crush_ne_zero {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {u : Space} (hu : u ≠ 0) :
    crush r u ≠ 0 := by
  intro h
  refine hu ?_
  have e := fun i => congrArg (fun v : Space => v i) h
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [crush] at e0 e1 e2 e3
  have hb : max (u 2) 0 = r * |u 3| := by
    rw [max_eq_left (by nlinarith [abs_nonneg (u 3)])]; linarith
  have hz : u 3 = 0 := by
    have hq : 0 < 1 - r + r * r := by nlinarith [mul_self_nonneg (r - 1)]
    rcases le_total (u 3) 0 with hz | hz
    · rw [abs_of_nonpos hz] at hb
      rw [clamp, hb, min_eq_right (by nlinarith), max_eq_left (by nlinarith)] at e3
      nlinarith
    · rw [abs_of_nonneg hz] at hb
      rw [clamp, hb, min_eq_left (by nlinarith), max_eq_right (by nlinarith)] at e3
      nlinarith
  ext i
  fin_cases i
  · simpa using e0
  · simpa using e1
  · simp [hz] at e2; simpa using e2
  · simpa using hz

/-- Clamping to a bound that grows with the distance from `0` is monotone. -/
theorem monotone_clamp {r : ℝ} (h0 : 0 ≤ r) (a : ℝ) :
    Monotone fun z => clamp (a + r * |z|) z := by
  intro z w h
  have hz : ∀ b, 0 ≤ z → clamp b z = min (max b 0) z := fun b hz => max_eq_right
    ((neg_nonpos.2 (le_max_right b 0)).trans (le_min (le_max_right b 0) hz))
  have hw : ∀ b, 0 ≤ w → clamp b w = min (max b 0) w := fun b hw => max_eq_right
    ((neg_nonpos.2 (le_max_right b 0)).trans (le_min (le_max_right b 0) hw))
  have hz' : ∀ b, z ≤ 0 → clamp b z = max (-(max b 0)) z := fun b hz => by
    rw [clamp, min_eq_right (hz.trans (le_max_right b 0))]
  have hw' : ∀ b, w ≤ 0 → clamp b w = max (-(max b 0)) w := fun b hw => by
    rw [clamp, min_eq_right (hw.trans (le_max_right b 0))]
  show clamp _ z ≤ clamp _ w
  rcases le_total 0 z with h' | h'
  · rw [hz _ h', hw _ (h'.trans h), abs_of_nonneg h', abs_of_nonneg (h'.trans h)]
    exact min_le_min (max_le_max (by nlinarith) le_rfl) h
  rcases le_total 0 w with h'' | h''
  · rw [hz' _ h', hw _ h'']
    exact (max_le (neg_nonpos.2 (le_max_right _ 0)) h').trans (le_min (le_max_right _ 0) h'')
  · rw [hz' _ h', hw' _ h'', abs_of_nonpos h', abs_of_nonpos h'']
    exact max_le_max (neg_le_neg (max_le_max (by nlinarith) le_rfl)) h

/-- Before the end the crushing is injective. -/
theorem crush_injective {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Function.Injective (crush r) := by
  intro u v h
  have e := fun i => congrArg (fun v : Space => v i) h
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [crush] at e0 e1 e2 e3
  have hmono : StrictMono fun z => (1 - r) * z + r * clamp (u 2 - r * |u 3| + r * |z|) z :=
    fun z w h => add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (by linarith))
      (mul_le_mul_of_nonneg_left (monotone_clamp h0 _ h.le) h0)
  have key : u 3 = v 3 := by
    refine hmono.injective ?_
    show _ + r * clamp _ (u 3) = _ + r * clamp (u 2 - r * |u 3| + r * |v 3|) (v 3)
    rw [show u 2 - r * |u 3| + r * |v 3| = v 2 by linarith, sub_add_cancel]
    exact e3
  ext i
  fin_cases i
  · simpa using e0
  · simpa using e1
  · rw [key] at e2; simpa using e2
  · simpa using key

/-- Before the end the crushing is onto. -/
theorem crush_surjective {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Function.Surjective (crush r) := by
  intro w
  let f : ℝ → ℝ := fun z => (1 - r) * z + r * clamp (w 2 + r * |z|) z
  have hf : Continuous f :=
    (continuous_const.mul continuous_id).add (continuous_const.mul
      ((((continuous_const.add (continuous_const.mul continuous_abs)).max continuous_const).neg).max
        (((continuous_const.add (continuous_const.mul continuous_abs)).max continuous_const).min
          continuous_id)))
  obtain ⟨z, hz⟩ : ∃ z, f z = w 3 := by
    set B := |w 3| / (1 - r) with hB
    have hB0 : 0 ≤ B := div_nonneg (abs_nonneg _) (by linarith)
    have hB1 : (1 - r) * B = |w 3| := by rw [hB, mul_div_cancel₀]; linarith
    have hcl : ∀ b z, 0 ≤ z → 0 ≤ clamp b z := fun b z hz =>
      le_max_of_le_right (le_min (le_max_right b 0) hz)
    have hcl' : ∀ b z, z ≤ 0 → clamp b z ≤ 0 := fun b z hz =>
      max_le (neg_nonpos.2 (le_max_right b 0)) ((min_le_right _ _).trans hz)
    have hlo : f (-B) ≤ w 3 := by
      have := hcl' (w 2 + r * |-B|) (-B) (by linarith)
      simp only [f]
      nlinarith [neg_abs_le (w 3)]
    have hhi : w 3 ≤ f B := by
      have := hcl (w 2 + r * |B|) B hB0
      simp only [f]
      nlinarith [le_abs_self (w 3)]
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc (by linarith : -B ≤ B) hf.continuousOn
      (Set.mem_Icc.2 ⟨hlo, hhi⟩)
    exact ⟨z, hz⟩
  refine ⟨!₂[w 0, w 1, w 2 + r * |z|, z], ?_⟩
  ext i
  fin_cases i <;> simp [crush]
  exact hz

/-- The stages of the crushing as maps of the sphere. -/
def crushFamily : C(I × Sphere, Sphere) :=
  ⟨fun p => direction (crush p.1 p.2) (crush_ne_zero p.1.2.1 p.1.2.2 (coe_ne_zero p.2)),
    continuous_direction (continuous_crush.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _⟩

/-- The crushing starts at the identity. -/
theorem crushFamily_zero (p : Sphere) : crushFamily (0, p) = p :=
  (direction_eq_of_smul (w := crush ((0 : I) : ℝ) p) (coe_ne_zero p)
    (crush_ne_zero le_rfl zero_le_one (coe_ne_zero p)) one_pos
    (by rw [one_smul]; exact crush_zero _)).trans (direction_coe p)

/-- Before the end each stage is a homeomorphism. -/
theorem isHomeomorph_crushFamily (r : I) (hr : r < 1) :
    IsHomeomorph fun p => crushFamily (r, p) :=
  isHomeomorph_of_homogeneous (crush r) (continuous_crush.comp (Continuous.prodMk_right _))
    (crush_smul r) ⟨crush_injective r.2.1 hr, crush_surjective r.2.1 hr⟩
    fun p => crush_ne_zero r.2.1 hr.le (coe_ne_zero p)

end SpineCalculus.MoveModels
