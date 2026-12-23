/-
Homeomorphisms of the solid cylinder from homeomorphisms of its side.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval

/-!
# Homeomorphisms of the solid cylinder

The closed unit ball of `ℂ × ℝ` is the solid cylinder `{|w| ≤ 1, |z| ≤ 1}`.  A point of its
surface has a height in `[-2, 2]`: `z` on the side, continued to `±(2 - |w|)` on the two caps, so
that the surface is the image of `Circle × [-2, 2]` with each end circle collapsed to a point.

* `exists_homeomorph_of_apply_eq_iff`: two continuous surjections of a compact space with the same
  fibres differ by a homeomorphism.
* `CylinderBall.exists_homeomorph`: a homeomorphism of `Circle × [-2, 2]` which keeps both ends
  extends, by coning, to the solid cylinder.
* `CylinderBall.exists_level`: for a function `c` on the circle with values in `[-1, 1]` there is
  such a homeomorphism which sends the height `z ∈ [-1, 1]` over `u` to `c u + z / 2`.
* `CylinderBall.exists_shear`: the turn by a fixed angle of the heights `≥ 1/2`, none of those
  `≤ -1/2`.

This file contains lemmas and auxiliary maps only.
-/

open Set Metric Function

noncomputable section

/-- Two continuous surjections of a compact space onto Hausdorff spaces with the same fibres
differ by a homeomorphism. -/
theorem exists_homeomorph_of_apply_eq_iff {Y A B : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B] {q : Y → A} {r : Y → B}
    (hq : Continuous q) (hr : Continuous r) (hqs : Surjective q) (hrs : Surjective r)
    (h : ∀ x y, q x = q y ↔ r x = r y) : ∃ e : A ≃ₜ B, ∀ y, e (q y) = r y := by
  have hQ : Topology.IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqs
  let f : A → B := fun a => r (surjInv hqs a)
  have hf : ∀ y, f (q y) = r y := fun y => (h _ _).1 (surjInv_eq hqs (q y))
  have hfc : Continuous f := hQ.continuous_iff.2 (by simpa only [comp_def, hf] using hr)
  have hfi : Injective f := fun a a' ha => by
    rw [← surjInv_eq hqs a, ← surjInv_eq hqs a']
    exact (h _ _).2 ha
  have hfs : Surjective f := fun b => by
    obtain ⟨y, rfl⟩ := hrs b
    exact ⟨q y, hf y⟩
  have : CompactSpace A := hqs.compactSpace hq
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc, hf⟩

namespace CylinderBall

/-- The point of the surface of the cylinder of a given angle and height. -/
def point (x : Circle × Icc (-2 : ℝ) 2) : ℂ × ℝ :=
  (min 1 (2 - |(x.2 : ℝ)|) • (x.1 : ℂ), max (-1) (min 1 (x.2 : ℝ)))

/-- The points of the surface depend continuously on angle and height. -/
theorem continuous_point : Continuous point := by
  unfold point
  fun_prop

/-- On the side of the cylinder the height is the last coordinate. -/
theorem point_of_abs_le {x : Circle × Icc (-2 : ℝ) 2} (h : |(x.2 : ℝ)| ≤ 1) :
    point x = ((x.1 : ℂ), (x.2 : ℝ)) := by
  have h' := abs_le.1 h
  rw [point, min_eq_left (by linarith), one_smul, min_eq_right h'.2, max_eq_right h'.1]

/-- The distance from the axis of a point of the surface. -/
theorem norm_point_fst (x : Circle × Icc (-2 : ℝ) 2) :
    ‖(point x).1‖ = min 1 (2 - |(x.2 : ℝ)|) := by
  have h : |(x.2 : ℝ)| ≤ 2 := abs_le.2 x.2.2
  simp [point, Circle.norm_coe,
    abs_of_nonneg (le_min zero_le_one (by linarith : 0 ≤ 2 - |(x.2 : ℝ)|))]

/-- The points of the surface have norm one. -/
theorem norm_point (x : Circle × Icc (-2 : ℝ) 2) : ‖point x‖ = 1 := by
  rw [Prod.norm_def, norm_point_fst, Real.norm_eq_abs]
  rcases le_total |(x.2 : ℝ)| 1 with h | h
  · rw [point_of_abs_le h, min_eq_left (by linarith), max_eq_left h]
  · have h1 : |max (-1 : ℝ) (min 1 (x.2 : ℝ))| = 1 := by
      rcases le_total 0 (x.2 : ℝ) with h0 | h0
      · rw [abs_of_nonneg h0] at h
        rw [min_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), abs_one]
      · rw [abs_of_nonpos h0] at h
        rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_one]
    rw [show (point x).2 = max (-1 : ℝ) (min 1 (x.2 : ℝ)) from rfl, h1,
      max_eq_right (min_le_left _ _)]

/-- The height is read off a point of the surface. -/
theorem height_eq (x : Circle × Icc (-2 : ℝ) 2) :
    (x.2 : ℝ) = (point x).2 * (2 - ‖(point x).1‖) := by
  rw [norm_point_fst]
  show (x.2 : ℝ) = max (-1) (min 1 (x.2 : ℝ)) * (2 - min 1 (2 - |(x.2 : ℝ)|))
  rcases le_total (x.2 : ℝ) (-1) with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_left h]
    ring
  rcases le_total (x.2 : ℝ) 1 with h' | h'
  · rw [min_eq_right h', max_eq_right h, min_eq_left (by linarith [abs_le.2 ⟨h, h'⟩])]
    ring
  · rw [abs_of_nonneg (by linarith), min_eq_left h', min_eq_right (by linarith),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    ring

/-- Two points of the surface agree exactly when the heights agree and the angles agree off the
poles. -/
theorem point_eq_point_iff {x y : Circle × Icc (-2 : ℝ) 2} :
    point x = point y ↔ x.2 = y.2 ∧ (|(x.2 : ℝ)| = 2 ∨ x.1 = y.1) := by
  constructor
  · intro h
    have h2 : x.2 = y.2 := Subtype.ext (by rw [height_eq x, height_eq y, h])
    refine ⟨h2, or_iff_not_imp_left.2 fun hne => ?_⟩
    have hpos : 0 < min 1 (2 - |(x.2 : ℝ)|) :=
      lt_min one_pos (sub_pos.2 (lt_of_le_of_ne (abs_le.2 x.2.2) hne))
    have h1 : min 1 (2 - |(x.2 : ℝ)|) • (x.1 : ℂ) = min 1 (2 - |(y.2 : ℝ)|) • (y.1 : ℂ) :=
      congrArg Prod.fst h
    rw [← h2] at h1
    exact Subtype.ext (smul_right_injective ℂ hpos.ne' h1)
  · rintro ⟨h2, h | h⟩
    · simp [point, ← h2, h]
    · rw [Prod.ext h h2]

/-- Every point of norm one is a point of the surface. -/
theorem exists_point_eq {p : ℂ × ℝ} (hp : ‖p‖ = 1) : ∃ x, point x = p := by
  have h1 : ‖p.1‖ ≤ 1 := hp ▸ norm_fst_le p
  have h2 : |p.2| ≤ 1 := hp ▸ norm_snd_le p
  obtain ⟨u, hu⟩ : ∃ u : Circle, ‖p.1‖ • (u : ℂ) = p.1 := by
    by_cases h0 : p.1 = 0
    · exact ⟨1, by simp [h0]⟩
    · refine ⟨⟨(‖p.1‖⁻¹ : ℝ) • p.1, ?_⟩, ?_⟩
      · exact mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)])
      · simp [h0]
  have h3 : p.2 * (2 - ‖p.1‖) ∈ Icc (-2 : ℝ) 2 := by
    obtain ⟨ha, hb⟩ := abs_le.1 h2
    constructor <;> nlinarith [norm_nonneg p.1]
  refine ⟨(u, ⟨_, h3⟩), ?_⟩
  rw [Prod.norm_def, Real.norm_eq_abs] at hp
  show (min 1 (2 - |p.2 * (2 - ‖p.1‖)|) • (u : ℂ), max (-1) (min 1 (p.2 * (2 - ‖p.1‖)))) = p
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 - ‖p.1‖ by linarith)]
  rcases le_or_gt 1 ‖p.1‖ with h | h
  · have he : ‖p.1‖ = 1 := le_antisymm h1 h
    obtain ⟨ha, hb⟩ := abs_le.1 h2
    rw [he, min_eq_left (by linarith), one_smul]
    refine Prod.ext ?_ (by norm_num [min_eq_right hb, max_eq_right ha])
    rw [he, one_smul] at hu
    exact hu
  · have he : |p.2| = 1 := le_antisymm h2 (by
      rcases max_choice ‖p.1‖ |p.2| with hm | hm <;> rw [hm] at hp <;> linarith)
    rw [he, one_mul, min_eq_right (by linarith), show 2 - (2 - ‖p.1‖) = ‖p.1‖ by ring, hu]
    refine Prod.ext rfl ?_
    rcases (abs_eq zero_le_one).1 he with hs | hs <;> rw [hs]
    · rw [one_mul, min_eq_left (by linarith), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The point of the solid cylinder of a given radius, angle and height. -/
def cone (a : unitInterval × Circle × Icc (-2 : ℝ) 2) : closedBall (0 : ℂ × ℝ) 1 :=
  ⟨(a.1 : ℝ) • point a.2, mem_closedBall_zero_iff.2 (by
    rw [norm_smul, norm_point, mul_one, Real.norm_eq_abs, abs_of_nonneg a.1.2.1]
    exact a.1.2.2)⟩

/-- A homeomorphism of `Circle × [-2, 2]` which keeps the two end circles extends to the solid
cylinder: it acts on the side as prescribed. -/
theorem exists_homeomorph (ψ : Circle × Icc (-2 : ℝ) 2 ≃ₜ Circle × Icc (-2 : ℝ) 2)
    (h₀ : ∀ x, ((ψ x).2 : ℝ) = -2 ↔ (x.2 : ℝ) = -2)
    (h₁ : ∀ x, ((ψ x).2 : ℝ) = 2 ↔ (x.2 : ℝ) = 2) :
    ∃ Φ : closedBall (0 : ℂ × ℝ) 1 ≃ₜ closedBall (0 : ℂ × ℝ) 1,
      ∀ x, ∀ p : closedBall (0 : ℂ × ℝ) 1, (p : ℂ × ℝ) = point x →
        (Φ p : ℂ × ℝ) = point (ψ x) := by
  have hab : ∀ x, |((ψ x).2 : ℝ)| = 2 ↔ |(x.2 : ℝ)| = 2 := fun x => by
    simp only [abs_eq (show (0 : ℝ) ≤ 2 by norm_num), h₀, h₁]
  have hfib : ∀ x y, point x = point y ↔ point (ψ x) = point (ψ y) := fun x y => by
    rw [point_eq_point_iff, point_eq_point_iff, hab]
    constructor
    · rintro ⟨h2, h | h⟩
      · refine ⟨Subtype.ext ?_, Or.inl h⟩
        rcases (abs_eq (show (0 : ℝ) ≤ 2 by norm_num)).1 h with e | e
        · rw [(h₁ x).2 e, (h₁ y).2 (h2 ▸ e)]
        · rw [(h₀ x).2 e, (h₀ y).2 (h2 ▸ e)]
      · rw [Prod.ext h h2]
        exact ⟨rfl, Or.inr rfl⟩
    · rintro ⟨h2, h | h⟩
      · refine ⟨Subtype.ext ?_, Or.inl h⟩
        rcases (abs_eq (show (0 : ℝ) ≤ 2 by norm_num)).1 h with e | e
        · have e' := (h₁ x).2 e
          rw [e, (h₁ y).1 (h2 ▸ e')]
        · have e' := (h₀ x).2 e
          rw [e, (h₀ y).1 (h2 ▸ e')]
      · obtain rfl := ψ.injective (Prod.ext h h2)
        exact ⟨rfl, Or.inr rfl⟩
  have hcone : Continuous cone :=
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_point.comp continuous_snd)).subtype_mk _
  have hsurj : Surjective cone := by
    rintro ⟨p, hp⟩
    rw [mem_closedBall_zero_iff] at hp
    by_cases h0 : p = 0
    · exact ⟨(0, 1, ⟨0, by norm_num⟩), Subtype.ext (by simp [cone, h0])⟩
    obtain ⟨x, hx⟩ := exists_point_eq (p := ‖p‖⁻¹ • p) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)])
    exact ⟨(⟨‖p‖, norm_nonneg p, hp⟩, x), Subtype.ext (by
      simp [cone, hx, smul_smul, norm_ne_zero_iff.2 h0])⟩
  have key : ∀ a b : unitInterval × Circle × Icc (-2 : ℝ) 2,
      cone a = cone b ↔ a.1 = b.1 ∧ (a.1 = 0 ∨ point a.2 = point b.2) := by
    intro a b
    rw [cone, cone, Subtype.mk.injEq]
    constructor
    · intro h
      have hn : (a.1 : ℝ) = b.1 := by
        simpa [norm_smul, norm_point, abs_of_nonneg a.1.2.1, abs_of_nonneg b.1.2.1]
          using congrArg norm h
      refine ⟨Subtype.ext hn, or_iff_not_imp_left.2 fun h0 => ?_⟩
      rw [← hn] at h
      exact smul_right_injective (ℂ × ℝ) (fun e => h0 (Subtype.ext e)) h
    · rintro ⟨h, h' | h'⟩
      · simp [← h, h']
      · rw [h, h']
  let ψ' := (Homeomorph.refl unitInterval).prodCongr ψ
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_apply_eq_iff hcone (hcone.comp ψ'.continuous) hsurj
    (hsurj.comp ψ'.surjective) fun a b => by
      simp only [comp_apply, key]
      show _ ↔ a.1 = b.1 ∧ (a.1 = 0 ∨ point (ψ a.2) = point (ψ b.2))
      rw [hfib]
  refine ⟨Φ, fun x p hp => ?_⟩
  have he : p = cone (1, x) := Subtype.ext (by rw [hp]; simp [cone])
  rw [he, hΦ]
  show (1 : ℝ) • point (ψ x) = _
  rw [one_smul]

/-- The piecewise linear change of height: `z ↦ z / 2 + c` on `[-1, 1]`, fixing `±2`. -/
def levelMap (c z : ℝ) : ℝ :=
  z / 2 + max (z - 1) 0 + min (z + 1) 0 + c * min 1 (2 - |z|)

/-- The change of height is strictly increasing. -/
theorem levelMap_lt {c : ℝ} (hc : |c| ≤ 1) {a b : ℝ} (h : a < b) :
    levelMap c a < levelMap c b := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  have hl : ∀ z : ℝ, z ≤ -1 → levelMap c z = z / 2 + (z + 1) + c * (2 + z) := fun z hz => by
    rw [levelMap, max_eq_right (by linarith), min_eq_left (by linarith),
      abs_of_nonpos (by linarith), min_eq_right (by linarith)]
    ring
  have hm : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → levelMap c z = z / 2 + c := fun z hz hz' => by
    rw [levelMap, max_eq_right (by linarith), min_eq_right (by linarith),
      min_eq_left (by linarith [abs_le.2 ⟨hz, hz'⟩])]
    ring
  have hr : ∀ z : ℝ, 1 ≤ z → levelMap c z = z / 2 + (z - 1) + c * (2 - z) := fun z hz => by
    rw [levelMap, max_eq_left (by linarith), min_eq_right (by linarith),
      abs_of_nonneg (by linarith), min_eq_right (by linarith)]
    ring
  rcases le_total a (-1) with ha | ha <;> rcases le_total b (-1) with hb | hb
  · rw [hl a ha, hl b hb]
    nlinarith
  · rcases le_total b 1 with hb' | hb'
    · rw [hl a ha, hm b hb hb']
      nlinarith
    · rw [hl a ha, hr b hb']
      nlinarith
  · linarith
  · rcases le_total a 1 with ha' | ha' <;> rcases le_total b 1 with hb' | hb'
    · rw [hm a ha ha', hm b hb hb']
      linarith
    · rw [hm a ha ha', hr b hb']
      nlinarith
    · linarith
    · rw [hr a ha', hr b hb']
      nlinarith

/-- The change of height fixes `-2`. -/
theorem levelMap_neg_two (c : ℝ) : levelMap c (-2) = -2 := by norm_num [levelMap]

/-- The change of height fixes `2`. -/
theorem levelMap_two (c : ℝ) : levelMap c 2 = 2 := by norm_num [levelMap]

/-- For a continuous `c : Circle → [-1, 1]` the change of height over each point by `c` is a
homeomorphism of `Circle × [-2, 2]` which keeps the ends. -/
theorem exists_level {c : Circle → ℝ} (hc : Continuous c) (hb : ∀ u, |c u| ≤ 1) :
    ∃ e : Circle × Icc (-2 : ℝ) 2 ≃ₜ Circle × Icc (-2 : ℝ) 2,
      (∀ x, ((e x).2 : ℝ) = -2 ↔ (x.2 : ℝ) = -2) ∧
      (∀ x, ((e x).2 : ℝ) = 2 ↔ (x.2 : ℝ) = 2) ∧
      ∀ x, |(x.2 : ℝ)| ≤ 1 → (e x).1 = x.1 ∧ ((e x).2 : ℝ) = c x.1 + (x.2 : ℝ) / 2 := by
  have hmono : ∀ u, StrictMono (levelMap (c u)) := fun u a b => levelMap_lt (hb u)
  have hmem : ∀ u (z : Icc (-2 : ℝ) 2), levelMap (c u) z ∈ Icc (-2 : ℝ) 2 := fun u z => by
    have h1 := (hmono u).monotone z.2.1
    have h2 := (hmono u).monotone z.2.2
    rw [levelMap_neg_two] at h1
    rw [levelMap_two] at h2
    exact ⟨h1, h2⟩
  let f : Circle × Icc (-2 : ℝ) 2 → Circle × Icc (-2 : ℝ) 2 :=
    fun x => (x.1, ⟨levelMap (c x.1) x.2, hmem x.1 x.2⟩)
  have hcl : Continuous fun q : ℝ × ℝ => levelMap q.1 q.2 := by
    unfold levelMap
    fun_prop
  have hf : Continuous f := continuous_fst.prodMk
    ((hcl.comp ((hc.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  have hbij : Bijective f := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have h1 : x.1 = y.1 := (congrArg Prod.fst h :)
      have h2 : levelMap (c x.1) x.2 = levelMap (c y.1) y.2 :=
        (congrArg (fun z => ((z.2 : Icc (-2 : ℝ) 2) : ℝ)) h :)
      rw [← h1] at h2
      exact Prod.ext h1 (Subtype.ext ((hmono x.1).injective h2))
    · obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
        (hcl.comp (continuous_const.prodMk continuous_id)).continuousOn
        (show (y.2 : ℝ) ∈ Icc (levelMap (c y.1) (-2)) (levelMap (c y.1) 2) by
          rw [levelMap_neg_two, levelMap_two]
          exact y.2.2)
      exact ⟨(y.1, ⟨z, hz⟩), Prod.ext rfl (Subtype.ext hz')⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf, fun x => ?_,
    fun x => ?_, fun x hx => ⟨rfl, ?_⟩⟩
  · show levelMap (c x.1) x.2 = -2 ↔ _
    exact (hmono x.1).injective.eq_iff' (levelMap_neg_two _)
  · show levelMap (c x.1) x.2 = 2 ↔ _
    exact (hmono x.1).injective.eq_iff' (levelMap_two _)
  · show levelMap (c x.1) x.2 = _
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    rw [levelMap, max_eq_right (by linarith), min_eq_right (by linarith),
      min_eq_left (by linarith)]
    ring

/-- The turn by the angle `δ` of the heights `≥ 1/2`, tapering to none at the heights `≤ -1/2`,
is a homeomorphism of `Circle × [-2, 2]`. -/
theorem exists_shear (δ : ℝ) :
    ∃ e : Circle × Icc (-2 : ℝ) 2 ≃ₜ Circle × Icc (-2 : ℝ) 2,
      (∀ x, (e x).2 = x.2) ∧ (∀ x, (x.2 : ℝ) ≤ -1 / 2 → (e x).1 = x.1) ∧
      ∀ x, 1 / 2 ≤ (x.2 : ℝ) → (e x).1 = x.1 * Circle.exp δ := by
  let τ : ℝ → ℝ := fun z => max 0 (min 1 (z + 1 / 2))
  have hτ : Continuous fun x : Circle × Icc (-2 : ℝ) 2 => Circle.exp (δ * τ x.2) := by
    fun_prop
  refine ⟨⟨⟨fun x => (x.1 * Circle.exp (δ * τ x.2), x.2),
    fun x => (x.1 * (Circle.exp (δ * τ x.2))⁻¹, x.2), fun x => ?_, fun x => ?_⟩, ?_, ?_⟩,
    fun _ => rfl, fun x hx => ?_, fun x hx => ?_⟩
  · simp
  · simp
  · exact (continuous_fst.mul hτ).prodMk continuous_snd
  · exact (continuous_fst.mul hτ.inv).prodMk continuous_snd
  · show x.1 * Circle.exp (δ * τ x.2) = x.1
    have : τ x.2 = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [this]
  · show x.1 * Circle.exp (δ * τ x.2) = _
    have : τ x.2 = 1 := by
      simp only [τ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp [this]

end CylinderBall
