import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyModel.Planar
import Canon.Other.Proofs.Lemmas.Topology.StarBody
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard handlebody without its slots is a ball

The body of the cut open disc with holes is stretched vertically onto the round disc, so its
product with the interval is a solid cylinder and hence, radially, a ball. The walls of the slots
go to the directions of flat bands on the side of the cylinder.

## Main definitions

* `HandlebodyModel.sidePoint`: the bands.

## Main results

* `HandlebodyModel.exists_homeomorph_body`.
-/

noncomputable section

open Set Metric Real Filter
open scoped Topology

namespace Canon.HandlebodyModel

variable {g : ℕ}

/-- The upper half circle. -/
def topEdge (g : ℕ) (x : ℝ) : ℝ := √(radius g ^ 2 - x ^ 2)

/-- The upper limit of the body. -/
def upperEdge (g : ℕ) (x : ℝ) : ℝ :=
  topEdge g x + ∑ j : Fin g, min 0 (wall j x - topEdge g x)

theorem continuous_topEdge : Continuous (topEdge g) := by unfold topEdge; fun_prop

theorem topEdge_le_radius (x : ℝ) : topEdge g x ≤ radius g :=
  sqrt_le_iff.2 ⟨radius_pos.le, by nlinarith [sq_nonneg x]⟩

theorem abs_lt_of_wall_lt {j : Fin g} {x : ℝ} (h : wall j x < topEdge g x) :
    |x - centre j| < 5 / 4 := by
  by_contra hu
  have hu' := not_lt.1 hu
  rw [wall, if_neg (by linarith), div_lt_iff₀ lean_pos] at h
  nlinarith [topEdge_le_radius (g := g) x, lean_mul_radius (g := g), lean_pos (g := g)]

theorem upperEdge_eq_wall {j : Fin g} {x : ℝ} (h : wall j x < topEdge g x) :
    upperEdge g x = wall j x := by
  rw [upperEdge, Finset.sum_eq_single j (fun i _ hi => min_eq_left (sub_nonneg.2 (le_of_not_gt
    fun h' => by
      linarith [three_le_abs_centre_sub hi, abs_sub_le (centre i) x (centre j),
        abs_sub_comm (centre i) x, abs_lt_of_wall_lt h, abs_lt_of_wall_lt h']))) (by simp),
    min_eq_right (by linarith)]
  ring

theorem upperEdge_eq_topEdge {x : ℝ} (h : ∀ j : Fin g, topEdge g x ≤ wall j x) :
    upperEdge g x = topEdge g x := by
  simp [upperEdge, min_eq_left (sub_nonneg.2 (h _))]

theorem le_upperEdge_iff {x y : ℝ} :
    y ≤ upperEdge g x ↔ y ≤ topEdge g x ∧ ∀ j : Fin g, y ≤ wall j x := by
  by_cases h : ∃ j : Fin g, wall j x < topEdge g x
  · obtain ⟨j, hj⟩ := h
    rw [upperEdge_eq_wall hj]
    refine ⟨fun hy => ⟨hy.trans hj.le, fun i => ?_⟩, fun hy => hy.2 j⟩
    rcases eq_or_ne i j with rfl | hi
    · exact hy
    · refine hy.trans (hj.le.trans (le_of_not_gt fun h' => ?_))
      linarith [three_le_abs_centre_sub hi, abs_sub_le (centre i) x (centre j),
        abs_sub_comm (centre i) x, abs_lt_of_wall_lt hj, abs_lt_of_wall_lt h']
  · simp only [not_exists, not_lt] at h
    rw [upperEdge_eq_topEdge h]
    exact ⟨fun hy => ⟨hy, fun i => hy.trans (h i)⟩, fun hy => hy.1⟩

theorem continuous_upperEdge : Continuous (upperEdge g) :=
  continuous_topEdge.add (continuous_finsetSum _ fun j _ =>
    continuous_const.min ((continuous_wall j).sub continuous_topEdge))

theorem upperEdge_le_topEdge (x : ℝ) : upperEdge g x ≤ topEdge g x :=
  (le_upperEdge_iff.1 le_rfl).1

theorem upperEdge_eq_topEdge_of_far {x : ℝ} (h : radius g - 1 / 2 ≤ |x|) :
    upperEdge g x = topEdge g x := by
  refine upperEdge_eq_topEdge fun j => le_of_not_gt fun hj => ?_
  have := abs_lt.1 (abs_lt_of_wall_lt hj)
  obtain ⟨h3, hR⟩ := centre_bounds j
  rcases le_abs.1 h with h | h <;> linarith

theorem neg_topEdge_lt_upperEdge {x : ℝ} (hx : |x| < radius g) :
    -topEdge g x < upperEdge g x := by
  have ht : 0 < topEdge g x := sqrt_pos.2 (by nlinarith [sq_abs x, abs_nonneg x])
  by_cases h : ∃ j : Fin g, wall j x < topEdge g x
  · obtain ⟨j, hj⟩ := h
    rw [upperEdge_eq_wall hj, wall]
    split_ifs with hu
    · obtain ⟨h3, hR⟩ := centre_bounds j
      obtain ⟨u1, u2⟩ := abs_le.1 hu
      refine neg_lt_neg (sqrt_lt_sqrt (by nlinarith) ?_)
      nlinarith
    · exact (neg_lt_zero.2 ht).trans_le
        (div_nonneg (by linarith [not_le.1 hu]) lean_pos.le)
  · rw [upperEdge_eq_topEdge fun j => le_of_not_gt fun hj => h ⟨j, hj⟩]
    linarith

theorem mem_body_iff {z : ℂ} :
    z ∈ body g ↔ |z.re| ≤ radius g ∧ -topEdge g z.re ≤ z.im ∧ z.im ≤ upperEdge g z.re := by
  rw [le_upperEdge_iff, body, mem_ofPred_eq, topEdge]
  constructor
  · rintro ⟨h, hw⟩
    have h' : z.im ^ 2 ≤ radius g ^ 2 - z.re ^ 2 := by linarith
    exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.im]) radius_pos.le,
      (abs_le.1 (abs_le_sqrt h')).1, (abs_le.1 (abs_le_sqrt h')).2, hw⟩
  · rintro ⟨hx, h1, h2, hw⟩
    have hx2 : z.re ^ 2 ≤ radius g ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    exact ⟨by nlinarith [sq_sqrt (sub_nonneg.2 hx2)], hw⟩

/-- A height of the body, stretched onto the round disc. -/
def stretch (g : ℕ) (x y : ℝ) : ℝ :=
  y + (topEdge g x - upperEdge g x) * ((y + topEdge g x) / (upperEdge g x + topEdge g x))

theorem stretch_bounds {z : ℂ} (hz : z ∈ body g) :
    -topEdge g z.re ≤ stretch g z.re z.im ∧ stretch g z.re z.im ≤ topEdge g z.re := by
  obtain ⟨hx, h1, h2⟩ := mem_body_iff.1 hz
  have hu := upperEdge_le_topEdge (g := g) z.re
  rcases hx.eq_or_lt with h | h
  · rw [stretch, upperEdge_eq_topEdge_of_far (by linarith), sub_self, zero_mul, add_zero]
    exact ⟨h1, h2.trans hu⟩
  · have hd : 0 < upperEdge g z.re + topEdge g z.re := by linarith [neg_topEdge_lt_upperEdge h]
    have hq : (z.im + topEdge g z.re) / (upperEdge g z.re + topEdge g z.re) ≤ 1 := by
      rw [div_le_one hd]; linarith
    have hq0 : 0 ≤ (z.im + topEdge g z.re) / (upperEdge g z.re + topEdge g z.re) :=
      div_nonneg (by linarith) hd.le
    constructor <;> simp only [stretch] <;> nlinarith

theorem continuousOn_stretch :
    ContinuousOn (fun z : ℂ => stretch g z.re z.im) {z | |z.re| ≤ radius g} := by
  intro z hz
  rw [mem_ofPred_eq] at hz
  rcases hz.eq_or_lt with h | h
  · have hev : ∀ᶠ w : ℂ in 𝓝 z, radius g - 1 / 2 ≤ |w.re| :=
      ((Complex.continuous_re.abs).tendsto z).eventually_const_le (by rw [h]; linarith)
    refine (Complex.continuous_im.continuousAt.congr (hev.mono fun w hw => ?_)).continuousWithinAt
    simp [stretch, upperEdge_eq_topEdge_of_far hw]
  · refine ContinuousAt.continuousWithinAt ?_
    have hd := neg_topEdge_lt_upperEdge h
    have hT := (continuous_topEdge (g := g)).comp Complex.continuous_re
    have hU := (continuous_upperEdge (g := g)).comp Complex.continuous_re
    exact Complex.continuous_im.continuousAt.add ((hT.sub hU).continuousAt.mul
      ((Complex.continuous_im.add hT).continuousAt.div (hU.add hT).continuousAt
        (show upperEdge g z.re + topEdge g z.re ≠ 0 by linarith)))

/-- The solid cylinder over the disc of the radius of the disc with holes. -/
def cylinder (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 ^ 2 + v 1 ^ 2 ≤ radius g ^ 2 ∧ |v 2| ≤ 1}

/-- The stretched point of the product of the body and the interval. -/
def cylinderPoint (g : ℕ) (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1.re, stretch g p.1.re p.1.im, 2 * p.2 - 1]

/-- The point at the place `u` of the band of a wall. -/
def sidePoint (j : Fin g) (s : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[centre j + s * (1 + lean g * (highEnd j s / 2 * (1 + u 0))),
    topEdge g (centre j + s * (1 + lean g * (highEnd j s / 2 * (1 + u 0)))), u 1]

theorem cylinderPoint_slot (j : Fin g) {s τ : ℝ} (hs : |s| = 1) (hτ : |τ| ≤ 1) (t : ℝ) :
    cylinderPoint g (slot j s τ, t) = sidePoint j s !₂[τ, 2 * t - 1] := by
  have hb := (slot_mem_body_iff j hs.le hτ).2 hs
  obtain ⟨hx, -, hy⟩ := mem_body_iff.1 hb
  have hh : slotHeight j s τ = highEnd j s / 2 * (1 + τ) := by
    rw [slotHeight, lowEnd_of_abs_eq hs]; ring
  have e : (slot j s τ).re = centre j + s * (1 + lean g * (highEnd j s / 2 * (1 + τ))) := by
    simp [slot, lineX, hh]
  have htop : (slot j s τ).im = upperEdge g (slot j s τ).re := by
    refine le_antisymm hy ?_
    have hu : |(slot j s τ).re - centre j| = 1 + lean g * slotHeight j s τ := by
      simp only [slot, lineX, add_sub_cancel_left, abs_mul, hs, one_mul]
      exact abs_of_nonneg (by
        linarith [mul_nonneg (lean_pos (g := g)).le (slotHeight_mem j hs.le hτ).2.2])
    refine ((le_upperEdge_iff.1 le_rfl).2 j).trans ?_
    rw [wall, hu]
    have h0 := (slotHeight_mem j hs.le hτ).2.2
    split_ifs with h
    · exact (neg_nonpos.2 (sqrt_nonneg _)).trans h0
    · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ lean_pos.ne']
      exact le_rfl
  ext l
  fin_cases l
  · simpa [cylinderPoint, sidePoint] using e
  · simp only [cylinderPoint, sidePoint]
    simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← e, stretch, htop]
    rcases hx.eq_or_lt with h | h
    · rw [upperEdge_eq_topEdge_of_far (by linarith)]; simp
    · rw [div_self (by linarith [neg_topEdge_lt_upperEdge h])]; ring
  · simp [cylinderPoint, sidePoint]

theorem cylinderPoint_injOn : InjOn (cylinderPoint g) (body g ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨z, t⟩ ⟨hz, -⟩ ⟨z', t'⟩ ⟨hz', -⟩ h
  have hx : z.re = z'.re := by
    simpa [cylinderPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have hy : stretch g z.re z.im = stretch g z'.re z'.im := by
    simpa [cylinderPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have ht : t = t' := by
    simpa [cylinderPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  refine Prod.ext (Complex.ext hx ?_) ht
  rw [← hx] at hy
  rcases (mem_body_iff.1 hz).1.eq_or_lt with h | h
  · simpa [stretch, upperEdge_eq_topEdge_of_far (show radius g - 1 / 2 ≤ |z.re| by linarith)]
      using hy
  · have hd : 0 < upperEdge g z.re + topEdge g z.re := by linarith [neg_topEdge_lt_upperEdge h]
    have hpos : 0 < 1 + (topEdge g z.re - upperEdge g z.re) /
        (upperEdge g z.re + topEdge g z.re) :=
      add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (sub_nonneg.2 (upperEdge_le_topEdge _)) hd.le)
    have hy' : (z.im - z'.im) * (1 + (topEdge g z.re - upperEdge g z.re) /
        (upperEdge g z.re + topEdge g z.re)) = 0 := by
      simp only [stretch] at hy
      linear_combination hy
    exact sub_eq_zero.1 ((mul_eq_zero.1 hy').resolve_right hpos.ne')

theorem image_cylinderPoint : cylinderPoint g '' (body g ×ˢ Icc (0 : ℝ) 1) = cylinder g := by
  ext v
  constructor
  · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    obtain ⟨h1, h2⟩ := stretch_bounds hz
    obtain ⟨hx, -, -⟩ := mem_body_iff.1 hz
    have hx2 : z.re ^ 2 ≤ radius g ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h3 : topEdge g z.re ^ 2 = radius g ^ 2 - z.re ^ 2 := sq_sqrt (sub_nonneg.2 hx2)
    refine ⟨?_, ?_⟩
    · simp [cylinderPoint]
      nlinarith
    · simp [cylinderPoint, abs_le]
      constructor <;> linarith [ht.1, ht.2]
  · rintro ⟨h1, h2⟩
    have hx : |v 0| ≤ radius g :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v 1)]) radius_pos.le
    have hT : |v 1| ≤ topEdge g (v 0) := abs_le_sqrt (by linarith)
    obtain ⟨hT1, hT2⟩ := abs_le.1 hT
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    have hU := upperEdge_le_topEdge (g := g) (v 0)
    obtain ⟨y, hy1, hy2, hy⟩ : ∃ y, -topEdge g (v 0) ≤ y ∧ y ≤ upperEdge g (v 0) ∧
        stretch g (v 0) y = v 1 := by
      rcases hx.eq_or_lt with h | h
      · refine ⟨v 1, hT1, ?_, ?_⟩ <;>
          simp [stretch, upperEdge_eq_topEdge_of_far (show radius g - 1 / 2 ≤ |v 0| by linarith),
            hT2]
      · have hd : 0 < upperEdge g (v 0) + topEdge g (v 0) := by
          linarith [neg_topEdge_lt_upperEdge h]
        have ht : 0 < topEdge g (v 0) := by linarith
        refine ⟨-topEdge g (v 0) + (v 1 + topEdge g (v 0)) *
          ((upperEdge g (v 0) + topEdge g (v 0)) / (2 * topEdge g (v 0))), ?_, ?_, ?_⟩
        · linarith [mul_nonneg (show 0 ≤ v 1 + topEdge g (v 0) by linarith)
            (div_nonneg hd.le (show 0 ≤ 2 * topEdge g (v 0) by linarith))]
        · have : (v 1 + topEdge g (v 0)) *
              ((upperEdge g (v 0) + topEdge g (v 0)) / (2 * topEdge g (v 0))) ≤
              upperEdge g (v 0) + topEdge g (v 0) := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
          linarith
        · simp only [stretch]
          field_simp [hd.ne', ht.ne']
          ring
    refine ⟨(⟨v 0, y⟩, (v 2 + 1) / 2), ⟨mem_body_iff.2 ⟨hx, hy1, hy2⟩, ?_⟩, ?_⟩
    · constructor <;> linarith
    · ext l
      fin_cases l <;> simp [cylinderPoint, hy]
      ring

theorem isCompact_body : IsCompact (body g) :=
  (isCompact_closedBall (0 : ℂ) (radius g)).of_isClosed_subset isClosed_body fun z hz => by
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) radius_pos.le, Complex.sq_norm,
      Complex.normSq_apply]
    nlinarith [hz.1]

/-- The body times the interval is a ball; the walls go to the directions of their bands. -/
theorem exists_homeomorph_body :
    ∃ ρ : ↥(body g ×ˢ Icc (0 : ℝ) 1) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ (j : Fin g) (s τ : ℝ) (p : ↥(body g ×ˢ Icc (0 : ℝ) 1)), |s| = 1 → |τ| ≤ 1 →
        p.1.1 = slot j s τ → (ρ p : EuclideanSpace ℝ (Fin 3)) =
          ‖sidePoint j s !₂[τ, 2 * p.1.2 - 1]‖⁻¹ • sidePoint j s !₂[τ, 2 * p.1.2 - 1] := by
  have hR := radius_pos (g := g)
  have hcont : ContinuousOn (cylinderPoint g) (body g ×ˢ Icc (0 : ℝ) 1) := by
    unfold cylinderPoint
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun l => ?_)
    fin_cases l
    · exact (Complex.continuous_re.comp continuous_fst).continuousOn
    · exact continuousOn_stretch.comp continuous_fst.continuousOn
        fun p hp => (mem_body_iff.1 hp.1).1
    · exact ((continuous_const.mul continuous_snd).sub continuous_const).continuousOn
  have hK : IsCompact (cylinder g) :=
    image_cylinderPoint (g := g) ▸ (isCompact_body.prod isCompact_Icc).image_of_continuousOn hcont
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) |
      v 0 ^ 2 + v 1 ^ 2 < radius g ^ 2 ∧ |v 2| < 1} :=
    (isOpen_lt (f := fun v : EuclideanSpace ℝ (Fin 3) => v 0 ^ 2 + v 1 ^ 2) (by fun_prop)
      continuous_const).inter
      (isOpen_lt (f := fun v : EuclideanSpace ℝ (Fin 3) => |v 2|) (by fun_prop) continuous_const)
  have hint : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 ^ 2 + v 1 ^ 2 < radius g ^ 2 → |v 2| < 1 →
      v ∈ interior (cylinder g) := fun v h1 h2 =>
    interior_maximal (fun (w : EuclideanSpace ℝ (Fin 3)) hw =>
      (⟨hw.1.le, hw.2.le⟩ : w 0 ^ 2 + w 1 ^ 2 ≤ radius g ^ 2 ∧ |w 2| ≤ 1)) hopen ⟨h1, h2⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (cylinder g) :=
    hint 0 (by simpa using pow_pos hR 2) (by simp)
  obtain ⟨ψ, hfr, hray⟩ := exists_homeomorph_closedBall_of_strictStar hK h0 fun x hx a ha ha1 => by
    refine hint _ ?_ ?_
    · simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
      calc a ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ a ^ 2 * radius g ^ 2 := by
            gcongr; exact hx.1
        _ < 1 * radius g ^ 2 := mul_lt_mul_of_pos_right (by nlinarith) (pow_pos hR 2)
        _ = _ := one_mul _
    · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha]
      nlinarith [hx.2, abs_nonneg (x 2)]
  let f : ↥(body g ×ˢ Icc (0 : ℝ) 1) → cylinder g := fun p =>
    ⟨cylinderPoint g p, image_cylinderPoint.le ⟨p, p.2, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun p q h => Subtype.ext (cylinderPoint_injOn p.2 q.2 (congrArg Subtype.val h)),
      fun v => by
        obtain ⟨p, hp, e⟩ := image_cylinderPoint.ge v.2
        exact ⟨⟨p, hp⟩, Subtype.ext e⟩⟩
  have : CompactSpace ↥(body g ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_body.prod isCompact_Icc)
  let F := (hcont.domRestrict.subtype_mk _ : Continuous f).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hf)
  refine ⟨F.trans ψ.symm, fun j s τ p hs hτ hp => ?_⟩
  set v := sidePoint j s !₂[τ, 2 * p.1.2 - 1]
  have hv : (F p : EuclideanSpace ℝ (Fin 3)) = v := by
    change cylinderPoint g p.1 = v
    rw [show p.1 = (slot j s τ, p.1.2) from Prod.ext hp rfl, cylinderPoint_slot j hs hτ]
  -- a point of the band lies on the side, so on the frontier
  have hx : (slot j s τ).re ^ 2 ≤ radius g ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (mem_body_iff.1 ((slot_mem_body_iff j hs.le hτ).2 hs)).1 2
  have hside : v 0 ^ 2 + v 1 ^ 2 = radius g ^ 2 := by
    have e0 : v 0 = (slot j s τ).re := by
      rw [← hv]
      change cylinderPoint g p.1 0 = _
      simp [cylinderPoint, hp]
    have e1 : v 1 = topEdge g (v 0) := by simp [v, sidePoint]
    rw [e1, topEdge, sq_sqrt (by rw [e0]; linarith)]
    ring
  have hfro : v ∈ frontier (cylinder g) := by
    rw [hK.isClosed.frontier_eq]
    refine ⟨hv ▸ (F p).2, fun hi => ?_⟩
    have hev : ∀ᶠ a in 𝓝 (1 : ℝ), a • v ∈ cylinder g :=
      ((continuous_id.smul continuous_const).tendsto' 1 v (one_smul ℝ v)).eventually
        (mem_interior_iff_mem_nhds.1 hi)
    obtain ⟨a, ⟨ha, -⟩, ha1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add, hside] at ha
    have ha1' : (1 : ℝ) < a := ha1
    nlinarith [pow_pos hR 2, mul_pos (show (0 : ℝ) < a ^ 2 - 1 by nlinarith) (pow_pos hR 2)]
  obtain ⟨a, ha, e⟩ := hray (ψ.symm (F p))
  rw [ψ.apply_symm_apply, hv] at e
  have hn : ‖(ψ.symm (F p) : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    (hfr _).1 (by rw [ψ.apply_symm_apply, hv]; exact hfro)
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hn, mul_one, inv_smul_smul₀ ha.ne']
  rfl

end Canon.HandlebodyModel
