/-
The framed middle lines of the pictures of an exchange of states, with one strand lifted.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.CapCores
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Lift
import Canon.Lemmas.Links5.Proofs.StatedBoundary.LiftedCurves
import Canon.Lemmas.Links5.Proofs.StatedBoundary.RibbonSlot

/-!
# The lifted pictures of an exchange of states

In a slot over the chart of the pictures the two strands are graphs and the cap is a turnback, also
after one of the strands is lifted near the far side of the slot.

## Main results

* `Links5.image_strandTransversals_lift`: the two strands.
* `Links5.image_capTransversals_lift`: the cap.
-/

open Set Skein Skein.KRel
open Canon.Skein (FramedPoint IsPositiveHalfPlaneChart scalePoint)
open Canon.Skein.Bigon (coordSet graphCurve lateRamp uCurve)
open Canon.Skein.Splitting (Slot)
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}
  {κ₀ κ₁ : ℝ → ℝ}

/-- The framed point of an upright ribbon in a slot. -/
theorem scalePoint_coreFrame (W : Slot o.toOther) {b : ℝ × ℝ → F × ℝ} {t x y z : ℝ}
    (hb : ∀ s, b (t, s) = W.point (x, y, z + s / 12)) :
    scalePoint 3 (coreFrame b t) = W.frame (x, y, z) := by
  have hd : HasDerivAt (fun s => (b (t, s)).2) (W.size / 12) 0 := by
    have : (fun s => (b (t, s)).2) = fun s => W.center + W.size * (z + s / 12 - 1 / 2) :=
      funext fun s => by
        rw [hb]
        rfl
    rw [this]
    exact (((((hasDerivAt_id (0 : ℝ)).div_const 12).const_add z).sub_const (1 / 2)).const_mul
      W.size |>.const_add W.center).congr_deriv (by ring)
  have hw : bandWidth b t = ((0 : EuclideanSpace ℝ (Fin 2)), (W.size / 12 : ℝ)) := by
    rw [bandWidth_of_vertical (fun s => by rw [hb, hb]; rfl) hd.differentiableAt, hd.deriv]
  refine Canon.Skein.framedPoint_ext ?_ ?_
  · show b (t, 0) = W.point (x, y, z)
    rw [hb, zero_div, add_zero]
  · show (3 : ℝ) • bandWidth b t = ((0 : EuclideanSpace ℝ (Fin 2)), W.size / 4)
    rw [hw, Prod.smul_mk, smul_zero, smul_eq_mul]
    congr 1
    ring

variable (hchart : IsPositiveHalfPlaneChart o.toOther
    fun p => ψ (halfPlanePt (κ₀ (p.1 0)) (κ₁ (p.1 1)))) {φ : F → ℝ → ℝ}

/-- The framed points of lifted upright ribbons. -/
theorem scalePoint_transversalFrame
    (hφ : ∀ x, 0 ≤ x → ∀ y z, heightMap φ ((ribbonSlot hchart).point (x, y, z)) =
      (ribbonSlot hchart).point (x, y, z + exitLift x y)) {g : ℝ → F × ℝ} {x y h : ℝ} (hx : 0 ≤ x)
    (hg : EqOn g (fun s => (ψ (halfPlanePt (κ₀ x) (κ₁ y)), slotHeight (h + s / 4))) (Icc (-1) 1)) :
    scalePoint 3 (transversalFrame fun s => heightMap φ (g s)) =
      (ribbonSlot hchart).frame (x, y, 1 / 3 + h / 3 + exitLift x y) := by
  rw [transversalFrame_eq (t := 0) (b := fun p : ℝ × ℝ => (ribbonSlot hchart).point
    (x, y, 1 / 3 + h / 3 + exitLift x y + p.2 / 12)) fun s hs => ?_]
  · exact scalePoint_coreFrame _ fun s => rfl
  · have e : g s = (ribbonSlot hchart).point (x, y, 1 / 3 + h / 3 + s / 12) := by
      rw [hg hs, point_ribbonSlot hchart hx]
      refine Prod.ext rfl ?_
      show slotHeight _ = slotHeight _
      congr 1
      ring
    show heightMap φ (g s) = _
    rw [e, hφ x hx]
    congr 3
    ring

theorem exitLift_upper {x : ℝ} (hx : x ≤ 1) : exitLift x (-(1 / 4)) = lateRamp x / 6 := by
  have h1 := fun {x : ℝ} (hx : 1 ≤ x) => Real.smoothTransition.one_of_one_le hx
  rw [exitLift, h1 (x := 2 - x) (by linarith), h1 (x := -4 * -(1 / 4)) (by norm_num),
    h1 (x := -(1 / 4) + 2) (by norm_num)]
  ring

/-- **The framed points of the two strands**, one of them lifted. -/
theorem image_strandTransversals_lift
    (hφ : ∀ x, 0 ≤ x → ∀ y z, heightMap φ ((ribbonSlot hchart).point (x, y, z)) =
      (ribbonSlot hchart).point (x, y, z + exitLift x y)) (hκ : StrictMono κ₀)
    (hc : Continuous κ₀) (h0 : κ₀ 0 = 0) (h1 : κ₀ 1 = 19 / 8)
    (hκ₁ : ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), κ₁ y = 4 * y) :
    (fun g => scalePoint 3 (transversalFrame fun s => heightMap φ (g s))) ''
        strandTransversals ψ slotHeight =
      (ribbonSlot hchart).frame '' coordSet (fun i : Fin 0 => i.elim0)
        fun i => graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i) (strandHeight κ₀ i) := by
  have up : ∀ x ∈ Icc (0 : ℝ) 1, ∀ g : ℝ → F × ℝ,
      EqOn g (fun s => upperStrand ψ slotHeight (κ₀ x, s)) (Icc (-1) 1) →
      scalePoint 3 (transversalFrame fun s => heightMap φ (g s)) =
        (ribbonSlot hchart).frame (x, -(1 / 4), strandHeight κ₀ 0 x) := fun x hx g hg => by
    have e : κ₁ (-(1 / 4)) = -1 := (hκ₁ _ (by norm_num)).trans (by norm_num)
    rw [scalePoint_transversalFrame hchart hφ hx.1 (y := -(1 / 4))
      (h := Real.smoothTransition (1 - κ₀ x)) (by rw [e]; exact hg), exitLift_upper hx.2]
    rfl
  have low : ∀ x ∈ Icc (0 : ℝ) 1, ∀ g : ℝ → F × ℝ,
      EqOn g (fun s => lowerStrand ψ slotHeight (κ₀ x, s)) (Icc (-1) 1) →
      scalePoint 3 (transversalFrame fun s => heightMap φ (g s)) =
        (ribbonSlot hchart).frame (x, 1 / 4, strandHeight κ₀ 1 x) := fun x hx g hg => by
    have e : κ₁ (1 / 4) = 1 := (hκ₁ _ (by norm_num)).trans (by norm_num)
    rw [scalePoint_transversalFrame hchart hφ hx.1 (y := 1 / 4) (h := 0) (by
      rw [e]
      exact fun r hr => (hg hr).trans (by dsimp only; rw [lowerStrand_apply, zero_add])),
      exitLift_eq_zero (by norm_num), zero_div, add_zero, add_zero]
    rfl
  have hsurj : ∀ x ∈ Icc (0 : ℝ) (19 / 8), ∃ t ∈ Icc (0 : ℝ) 1, κ₀ t = x := fun x hx =>
    intermediate_value_Icc zero_le_one hc.continuousOn (by rwa [h0, h1])
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, κ₀ t ∈ Icc (0 : ℝ) (19 / 8) := fun t ht =>
    ⟨h0 ▸ hκ.monotone ht.1, h1 ▸ hκ.monotone ht.2⟩
  ext v
  simp only [mem_image, Canon.Skein.Bigon.mem_coordSet_arcs, Fin.exists_fin_two]
  constructor
  · rintro ⟨g, ⟨x, hx, hg⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hsurj x hx
    rcases hg with hg | hg
    · exact ⟨_, .inl ⟨t, ht, rfl⟩, (up t ht g hg).symm⟩
    · exact ⟨_, .inr ⟨t, ht, rfl⟩, (low t ht g hg).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩, rfl⟩
    · exact ⟨_, ⟨_, hmem t ht, .inl fun _ _ => rfl⟩, up t ht _ fun _ _ => rfl⟩
    · exact ⟨_, ⟨_, hmem t ht, .inr fun _ _ => rfl⟩, low t ht _ fun _ _ => rfl⟩

/-- **The framed points of the cap**, lifted on one side. -/
theorem image_capTransversals_lift
    (hφ : ∀ x, 0 ≤ x → ∀ y z, heightMap φ ((ribbonSlot hchart).point (x, y, z)) =
      (ribbonSlot hchart).point (x, y, z + exitLift x y))
    (hκ₀ : ∀ x ∈ Icc (1 / 256 : ℝ) 1, κ₀ x = 3 / 2 + 7 / 8 * ((256 * x - 1) / 255))
    (hκ₁ : ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), κ₁ y = 4 * y) :
    (fun g => scalePoint 3 (transversalFrame fun s => heightMap φ (g s))) ''
        capTransversals ψ slotHeight =
      (ribbonSlot hchart).frame '' coordSet (fun i : Fin 0 => i.elim0) fun _ : Fin 1 =>
        uCurve (fun s => (1 + 255 * s ^ 2) / 256) (fun s => capCoord (√(7 / 8) * s) / 4)
          capHeight := by
  have key : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ g : ℝ → F × ℝ,
      EqOn g (fun r => capRibbon ψ slotHeight (√(7 / 8) * s, r)) (Icc (-1) 1) →
      scalePoint 3 (transversalFrame fun r => heightMap φ (g r)) =
        (ribbonSlot hchart).frame
          ((1 + 255 * s ^ 2) / 256, capCoord (√(7 / 8) * s) / 4, capHeight s) := fun s hs g hg => by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hx : (1 + 255 * s ^ 2) / 256 ∈ Icc (1 / 256 : ℝ) 1 :=
      ⟨by nlinarith [sq_nonneg s], by linarith⟩
    have hc : |capCoord (√(7 / 8) * s)| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, capCoord_sq]
      exact capProfile_le_one _
    have hy : capCoord (√(7 / 8) * s) / 4 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) :=
      ⟨by linarith [(abs_le.1 hc).1], by linarith [(abs_le.1 hc).2]⟩
    rw [scalePoint_transversalFrame hchart hφ (x := (1 + 255 * s ^ 2) / 256)
      (y := capCoord (√(7 / 8) * s) / 4) (h := 0) (by linarith [hx.1]) (by
        rw [hκ₀ _ hx, hκ₁ _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]
        intro r hr
        refine (hg hr).trans ?_
        dsimp only
        rw [capRibbon_apply, mul_pow, Real.sq_sqrt (by norm_num), zero_add]
        congr 3 <;> ring)]
    have e : exitLift ((1 + 255 * s ^ 2) / 256) (capCoord (√(7 / 8) * s) / 4) =
        lateRamp ((1 + 255 * s ^ 2) / 256) *
          Real.smoothTransition (-capCoord (√(7 / 8) * s)) / 6 := by
      have h1 := fun {x : ℝ} (hx : 1 ≤ x) => Real.smoothTransition.one_of_one_le hx
      rw [exitLift, h1 (x := 2 - _) (by linarith [hx.2]), h1 (x := _ + 2) (by linarith [hy.1]),
        mul_one, mul_one]
      congr 3
      ring
    rw [e, capHeight, zero_div, add_zero]
  have h78 : 0 < √(7 / 8 : ℝ) := by positivity
  ext v
  simp only [mem_image, Canon.Skein.Bigon.mem_coordSet_arcs, Fin.exists_fin_one]
  constructor
  · rintro ⟨g, ⟨q, hq, hg⟩, rfl⟩
    have hs : q / √(7 / 8) ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_div, abs_of_pos h78, div_le_one h78]
      exact Real.abs_le_sqrt hq
    have e : 2 * ((q / √(7 / 8) + 1) / 2) - 1 = q / √(7 / 8) := by ring
    refine ⟨_, ⟨(q / √(7 / 8) + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩,
      Eq.symm ((key _ hs g ?_).trans ?_)⟩
    · rwa [mul_div_cancel₀ q h78.ne']
    · simp only [Canon.Skein.Bigon.StripCurve.coord, uCurve, e]
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have hs := Canon.Skein.Bigon.two_mul_sub_one_mem ht
    refine ⟨_, ⟨√(7 / 8) * (2 * t - 1), ?_, fun _ _ => rfl⟩, key _ hs _ fun _ _ => rfl⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [hs.1, hs.2]

end Links5
