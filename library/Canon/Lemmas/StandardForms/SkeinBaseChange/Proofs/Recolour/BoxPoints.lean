/-
The coloured points of standard data in the boxes at the coupons.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Bend
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.StandardPoints
import Canon.Lemmas.RibbonGraph.Straighten

/-!
# Standard data in the boxes

In a box at a coupon the coloured points of standard data are the images of the standard points
of the coupon, with their directions and framings.

## Main results

* `StandardForms.SkeinBaseChange.StandardBoxes.exists_height_eq`: the ribbons reach every
  controlled height.
* `StandardForms.SkeinBaseChange.StandardBoxes.points_eq`: the coloured points in a box.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

/-- The direction of a ribbon at a leg, in terms of the side of the leg. -/
theorem outward_dir_mul (Γ : RibbonGraphB) (b : Fin Γ.ribbons × Bool) (top : Bool) :
    outward (Γ.dir b.1) * (-outward b.2 * outward top) = outward (Γ.upward b !top) := by
  obtain ⟨r, e⟩ := b
  cases e <;> cases top <;> cases hd : Γ.dir r <;> simp [RibbonGraphB.upward, outward, hd]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Shape C} {N : Set (ℝ × ℝ × ℝ)}

namespace StandardBoxes

variable (B : StandardBoxes S N)

/-- The point of the standard leg of an end at a height, in the coordinates of the box. -/
def legPoint (b : Fin S.graph.ribbons × Bool) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, standardLeg (B.leg b).top (column (B.leg b)) t, t)

/-- The end at a leg has that leg. -/
theorem leg_legEnd (ℓ : S.graph.Leg) : B.leg (S.graph.legEnd ℓ) = ℓ :=
  S.graph.legEnd_injective (B.legEnd_leg _)

/-- Along its stretch the height of a ribbon changes monotonically. -/
theorem strictMonoOn_height (b : Fin S.graph.ribbons × Bool) :
    StrictMonoOn (fun s => -outward b.2 * outward (B.leg b).top * B.height b s)
      (uIcc (level b.2) (B.last b)) := by
  refine strictMonoOn_of_deriv_pos (convex_uIcc _ _)
    (continuous_const.mul (B.height_contDiff b).continuous).continuousOn fun s hs => ?_
  rw [deriv_const_mul _ ((B.height_contDiff b).differentiable (by simp) s)]
  exact B.deriv_pos b s (interior_subset hs)

/-- The stretch of a ribbon is not degenerate. -/
theorem level_ne_last (b : Fin S.graph.ribbons × Bool) : level b.2 ≠ B.last b := fun h => by
  have h1 := B.height_last b
  rw [← h, B.height_end] at h1
  cases hb : (B.leg b).top <;> simp [hb, legStart, outward] at h1 <;> norm_num at h1

/-- The heights on a stretch are the controlled heights on the side of the base. -/
theorem height_mem {b : Fin S.graph.ribbons × Bool} {s : ℝ}
    (hs : s ∈ uIcc (level b.2) (B.last b)) :
    0 ≤ outward (B.leg b).top * (B.height b s - legStart (B.leg b).top) ∧
      B.height b s ∈ Icc (-1 : ℝ) 2 := by
  have hm := B.strictMonoOn_height b
  have h0 := B.height_end b
  have h1 := B.height_last b
  have hlast := B.last_mem b
  set c := -outward b.2 * outward (B.leg b).top with hc
  obtain ⟨r, e⟩ := b
  cases e
  · have hle : level false ≤ B.last (r, false) := by simpa [level] using hlast.1
    rw [uIcc_of_le hle] at hs hm
    have e1 := hm.monotoneOn ⟨le_rfl, hle⟩ hs hs.1
    have e2 := hm.monotoneOn hs ⟨hle, le_rfl⟩ hs.2
    dsimp only at e1 e2 h0 h1
    rw [h0] at e1
    rw [h1] at e2
    simp only [hc] at e1 e2
    cases hb : (B.leg (r, false)).top <;> simp [hb, legStart, outward] at e1 e2 ⊢ <;>
      norm_num at e1 e2 ⊢ <;> exact ⟨by linarith, by linarith, by linarith⟩
  · have hle : B.last (r, true) ≤ level true := by simpa [level] using hlast.2
    rw [uIcc_of_ge hle] at hs hm
    have e1 := hm.monotoneOn hs ⟨hle, le_rfl⟩ hs.2
    have e2 := hm.monotoneOn ⟨le_rfl, hle⟩ hs hs.1
    dsimp only at e1 e2 h0 h1
    rw [h0] at e1
    rw [h1] at e2
    simp only [hc] at e1 e2
    cases hb : (B.leg (r, true)).top <;> simp [hb, legStart, outward] at e1 e2 ⊢ <;>
      norm_num at e1 e2 ⊢ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- **Every controlled height on the side of the base is reached.** -/
theorem exists_height_eq (b : Fin S.graph.ribbons × Bool) {t : ℝ}
    (h0 : 0 ≤ outward (B.leg b).top * (t - legStart (B.leg b).top)) (ht : t ∈ Icc (-1 : ℝ) 2) :
    ∃ s ∈ uIcc (level b.2) (B.last b), B.height b s = t := by
  refine intermediate_value_uIcc (B.height_contDiff b).continuous.continuousOn ?_
  rw [B.height_end, B.height_last, mem_uIcc]
  cases hb : (B.leg b).top <;> simp [hb, legStart, outward] at h0 ⊢ <;> norm_num at h0 ⊢
  · exact .inr ⟨by linarith [ht.1], by linarith⟩
  · exact .inl ⟨by linarith, by linarith [ht.2]⟩

/-- The velocity of a ribbon on its stretch. -/
theorem deriv_strand (hS : S.IsLoose) {b : Fin S.graph.ribbons × Bool} {s : ℝ}
    (hs : s ∈ uIcc (level b.2) (B.last b)) :
    deriv (S.strand b.1) s = deriv (B.height b) s •
      fderiv ℝ (B.box (B.leg b).coupon) (B.legPoint b (B.height b s))
        (legTangent (B.leg b).top (column (B.leg b)) (B.height b s)) := by
  have hh := ((B.height_contDiff b).differentiable (by simp) s).hasDerivAt
  have hy := ((contDiff_standardLeg (B.leg b).top (column (B.leg b))).differentiable (by simp)
    (B.height b s)).hasDerivAt.comp s hh
  have hd : HasDerivAt (fun u => B.box (B.leg b).coupon (B.legPoint b (B.height b u)))
      (fderiv ℝ (B.box (B.leg b).coupon) (B.legPoint b (B.height b s))
        ((0 : ℝ), deriv (standardLeg (B.leg b).top (column (B.leg b))) (B.height b s) *
          deriv (B.height b) s, deriv (B.height b) s)) s :=
    ((B.isBoxes.differentiable _ _).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (hy.prodMk hh))
  have hlt : min (level b.2) (B.last b) < max (level b.2) (B.last b) :=
    min_lt_max.2 (B.level_ne_last b)
  rw [deriv_eq_of_eqOn_Icc hlt ((hS.strand_contDiff b.1).differentiable (by simp) s)
    hd.differentiableAt (fun u hu => B.strand_eq b u hu) hs, hd.deriv, ← map_smul]
  simp [legTangent, mul_comm]

/-- The ribbons near the boxes, in the boxes. -/
theorem exists_height_of_mem {c : Fin S.graph.coupons} {r : Fin S.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ collaredCube 1)
    (h : S.strand r s = B.box c p) :
    ∃ e, (B.leg (r, e)).coupon = c ∧ s ∈ uIcc (level e) (B.last (r, e)) ∧
      p = B.legPoint (r, e) (B.height (r, e) s) := by
  obtain ⟨e, hc, hse⟩ := B.only_leg c r s hs p hp h
  refine ⟨e, hc, hse, B.injective c ?_⟩
  rw [← h, B.strand_eq (r, e) s hse, hc]
  rfl

/-- A point of a stretch of a ribbon with its direction and framing is a standard point, and
every standard point comes from one. -/
theorem exists_mapPoint_eq (hS : S.IsLoose) {b : Fin S.graph.ribbons × Bool} {s : ℝ}
    (hs : s ∈ uIcc (level b.2) (B.last b))
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (∃ a > (0 : ℝ), ∃ β > (0 : ℝ), ∃ k : ℝ, z = (S.strand b.1 s,
      (a * outward (S.graph.dir b.1)) • deriv (S.strand b.1) s,
      β • S.framing b.1 s + k • deriv (S.strand b.1) s, S.colouring.ribbon b.1)) ↔
    ∃ w ∈ legLine (B.leg b).top (column (B.leg b)) (legLetter S (B.leg b).top b) (B.height b s),
      z = (B.box (B.leg b).coupon w.1, fderiv ℝ (B.box (B.leg b).coupon) w.1 w.2.1,
        fderiv ℝ (B.box (B.leg b).coupon) w.1 w.2.2.1, w.2.2.2) := by
  set d := deriv (B.height b) s with hd
  set σ := -outward b.2 * outward (B.leg b).top with hσ
  have hpos : 0 < σ * d := B.deriv_pos b s hs
  have hσσ : σ * σ = 1 := by
    rw [hσ]; cases b.2 <;> cases (B.leg b).top <;> simp [outward]
  have hdir : outward (S.graph.dir b.1) * d =
      σ * d * outward (S.graph.upward b !(B.leg b).top) := by
    rw [← outward_dir_mul S.graph b (B.leg b).top, ← hσ]
    linear_combination (-(outward (S.graph.dir b.1) * d)) * hσσ
  have hd0 : d ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  rw [B.deriv_strand hS hs, B.strand_eq b s hs, B.framing_eq b s hs]
  simp only [legLine, mem_ofPred_eq, legLetter, ← hd]
  constructor
  · rintro ⟨a, ha, β, hβ, k, rfl⟩
    refine ⟨_, ⟨a * (σ * d), mul_pos ha hpos, β, hβ, k * d, rfl⟩, ?_⟩
    simp only [map_add, map_smul, smul_smul, legPoint]
    rw [show a * outward (S.graph.dir b.1) * d =
      a * (σ * d) * outward (S.graph.upward b !(B.leg b).top) by rw [mul_assoc, hdir]; ring]
  · rintro ⟨w, ⟨a, ha, β, hβ, k, rfl⟩, rfl⟩
    refine ⟨a / (σ * d), div_pos ha hpos, β, hβ, k / d, ?_⟩
    simp only [map_add, map_smul, smul_smul, legPoint, div_mul_cancel₀ k hd0]
    rw [mul_assoc (a / (σ * d)), hdir, ← mul_assoc, div_mul_cancel₀ a hpos.ne']

/-- **The coloured points of standard data in a box.** -/
theorem points_eq (hS : S.IsLoose) (c : Fin S.graph.coupons) {η : ℝ} (hη : η ≤ 1) :
    {z ∈ (shapeFigure S).1 | z.1 ∈ B.box c '' collaredCube η} =
      (fun z => (B.box c z.1, fderiv ℝ (B.box c) z.1 z.2.1, fderiv ℝ (B.box c) z.1 z.2.2.1,
        z.2.2.2)) '' {z ∈ standardPoints S c | z.1 ∈ collaredCube η} := by
  have hsub : collaredCube η ⊆ collaredCube 1 := fun p hp =>
    ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  ext z
  constructor
  · rintro ⟨⟨r, s, hs, a, ha, β, hβ, k, rfl⟩, p, hp, hbox⟩
    obtain ⟨e, hc, hse, hpe⟩ := B.exists_height_of_mem hs (hsub hp) hbox.symm
    obtain ⟨w, hw, hz⟩ := (B.exists_mapPoint_eq hS (b := (r, e)) hse _).1 ⟨a, ha, β, hβ, k, rfl⟩
    have hw0 := hw
    obtain ⟨x, hx, b, hb, q, rfl⟩ := hw0
    refine ⟨_, ⟨(mem_standardPoints_iff S c _).2 ?_, hpe ▸ hp⟩, hc ▸ hz.symm⟩
    subst hc
    refine ⟨(B.leg (r, e)).top, (B.leg (r, e)).idx, ?_, (B.height_mem hse).1⟩
    have hget : (S.graph.legs (B.leg (r, e)).coupon (B.leg (r, e)).top).get (B.leg (r, e)).idx =
        (r, e) := B.legEnd_leg (r, e)
    rw [hget]
    exact hw
  · rintro ⟨w, ⟨hw, hwη⟩, rfl⟩
    refine ⟨?_, ⟨w.1, hwη, rfl⟩⟩
    obtain ⟨top, i, hline, hside⟩ := (mem_standardPoints_iff S c w).1 hw
    set ℓ : S.graph.Leg := ⟨c, top, i⟩ with hℓ
    have hleg := B.leg_legEnd ℓ
    obtain ⟨s, hs, hst⟩ := B.exists_height_eq (S.graph.legEnd ℓ) (t := w.1.2.2)
      (by rw [hleg]; exact hside) ⟨by linarith [hwη.2.2.1], by linarith [hwη.2.2.2]⟩
    obtain ⟨a, ha, β, hβ, k, hz⟩ := (B.exists_mapPoint_eq hS hs _).2 ⟨w, by
      rw [hleg, hst]; exact hline, rfl⟩
    refine ⟨(S.graph.legEnd ℓ).1, s, uIcc_subset_Icc (level_mem_Icc _) (B.last_mem _) hs,
      a, ha, β, hβ, k, ?_⟩
    simpa only [hleg] using hz

end StandardBoxes

end StandardForms.SkeinBaseChange

end
