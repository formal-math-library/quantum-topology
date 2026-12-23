import Canon.Lemmas.Links3.Proofs.Skein.Tangles.EndShift
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Ribbons

/-!
# Ribbons in a slanted plane over a half-disc

The models of the state exchange relation lie in the plane `x₂ = -x₁` of a column over a half-disc.
After the shift of the ends, the upright ribbons along them are the standard pictures in the
half-ball of the rescaled chart.

## Main definitions and results

* `Published3.Links.Tangles.slanted ψ c ρ w D`: the upright ribbons in the slanted plane over `D`.
* `Published3.Links.Tangles.IsFlowOut.ribbon_slanted`: the ribbon along a model in the plane.
* `Published3.Links.Tangles.IsEndShift.image_inter_box`, `IsEndShift.image_sdiff_box`: the shifted
  ribbons in the half-ball and outside it.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein
open Skein (halfPlanePt standardHalfBall)

variable {F : Type*}

/-- The upright ribbons of half width `w` over the set `D` of the half-plane, whose middle lines lie
in the slanted plane of the points of height `c - ρ b` over `(a, b)`. -/
def slanted (ψ : EuclideanHalfSpace 2 → F) (c ρ w : ℝ) (D : Set (ℝ × ℝ)) : Set (F × ℝ) :=
  {y | ∃ q ∈ D, ∃ s ∈ Icc (-1 : ℝ) 1, (ψ (halfPlanePt q.1 q.2), c - ρ * q.2 + w * s) = y}

/-- The points of the half-plane under a model. -/
def shadow (M : Set (EuclideanSpace ℝ (Fin 3))) : Set (ℝ × ℝ) :=
  (fun p => (p 0, p 1)) '' M

section Ribbon

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {v : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F}

/-- **The ribbon along a model in the slanted plane.** -/
theorem IsFlowOut.ribbon_slanted (hE : IsFlowOut v E) (ψ : EuclideanHalfSpace 2 → F) (c ρ r : ℝ)
    {M : Set (EuclideanSpace ℝ (Fin 3))} (hM : ∀ p ∈ M, p 2 = -(p 1)) :
    ribbon E r (columnPiece (ψ ∘ halfPlanePoint) c ρ M) = slanted ψ c ρ (r * ρ) (shadow M) := by
  have key : ∀ p ∈ M, ∀ s : ℝ, follow E (scale (r * s) (⟨column (ψ ∘ halfPlanePoint) c ρ p,
      ((0 : EuclideanSpace ℝ (Fin 2)), ρ)⟩ : FramedPoint F)) =
        (ψ (halfPlanePt (p 0) (p 1)), c - ρ * p 1 + r * ρ * s) := fun p hp s => by
    rw [hE.follow_vertical]
    refine Prod.ext rfl ?_
    simp only [column, hM p hp]
    ring
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, s, hs, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, s, hs, (key p hp s).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, s, hs, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, s, hs, key p hp s⟩

end Ribbon

/-- The height of the standard pictures in the window around `c`. -/
def pictureHeight (c w t : ℝ) : ℝ :=
  c - 2 * w + 4 * w * t

theorem isHeightChange_pictureHeight (c : ℝ) {w : ℝ} (hw : 0 < w) :
    Skein.IsHeightChange (pictureHeight c w) :=
  ⟨by unfold pictureHeight; fun_prop, fun t => by
    have h := ((hasDerivAt_id t).const_mul (4 * w)).const_add (c - 2 * w)
    rw [show deriv (pictureHeight c w) t = _ from h.deriv]
    positivity⟩

/-- The upright ribbons over `D` with the middle line of the standard strands. -/
def standing (D : Set (ℝ × ℝ)) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | (p.1.1 0 / 4, p.1.1 1 / 4) ∈ D ∧
    |p.2 - Real.smoothTransition (1 - p.1.1 0) * (1 - p.1.1 1) / 2| ≤ 1 / 4}

variable {ψ φ : EuclideanHalfSpace 2 → F} {c ρ w : ℝ}

/-- The half-ball in the coordinates of the larger chart. -/
theorem mem_box_iff (hψ : Injective ψ)
    (hφ : ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (x / 4) (y / 4))) (hw : 0 < w)
    {a b z : ℝ} (ha : 0 ≤ a) :
    (ψ (halfPlanePt a b), z) ∈ Prod.map φ (pictureHeight c w) '' standardHalfBall ↔
      a ≤ 3 / 4 ∧ |b| ≤ 3 / 4 ∧ z ∈ Icc (c - 14 * w) (c + 10 * w) := by
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, e⟩
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    rw [← Export.halfPlanePt_coords x, hφ _ _ x.2] at e1
    have e2 := hψ e1
    have h0 : x.1 0 / 4 = a := by
      have := congrArg (fun p => p.1 0) e2
      simpa [Skein.halfPlanePt_val_zero, ha, div_nonneg x.2 (by norm_num : (0 : ℝ) ≤ 4)] using this
    have h1 : x.1 1 / 4 = b := congrArg (fun p => p.1 1) e2
    have hx0 := abs_le.1 (hx 0)
    have hx1 := abs_le.1 (hx 1)
    refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> unfold pictureHeight <;>
      nlinarith [ht.1, ht.2]
  · rintro ⟨h0, h1, hz⟩
    have h1' := abs_le.1 h1
    refine ⟨(halfPlanePt (4 * a) (4 * b), (z - c + 2 * w) / (4 * w)), ⟨fun k => ?_, ?_, ?_⟩,
      Prod.ext ?_ ?_⟩
    · fin_cases k
      · show |max (4 * a) 0| ≤ 3
        rw [max_eq_left (by linarith), abs_le]
        constructor <;> linarith
      · show |4 * b| ≤ 3
        rw [abs_le]
        constructor <;> linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith [hz.1]
    · rw [div_le_iff₀ (by positivity)]
      linarith [hz.2]
    · show φ (halfPlanePt (4 * a) (4 * b)) = ψ (halfPlanePt a b)
      rw [hφ _ _ (by linarith)]
      congr 2 <;> ring
    · simp only [Prod.map_snd, pictureHeight]
      field_simp
      ring

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {f : F × ℝ → ℝ}
  {B : Set (F × ℝ)} {D : Set (ℝ × ℝ)}

/-- The shifted points far from the window stay outside the half-ball. -/
theorem IsEndShift.notMem_box (hf : IsEndShift ψ c ρ w f) (hψ : Injective ψ)
    (hφ : ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (x / 4) (y / 4))) (hw : 0 < w)
    (hwρ : 128 * w ≤ ρ)
    (hB : ∀ y ∈ B, ∀ a b, 0 ≤ a → a ≤ 3 / 4 → |b| ≤ 3 / 4 → y.1 = ψ (halfPlanePt a b) →
      7 / 8 * ρ ≤ |y.2 - c|) {y : F × ℝ} (hy : y ∈ B) :
    (y.1, f y) ∉ Prod.map φ (pictureHeight c w) '' standardHalfBall := by
  intro h
  obtain ⟨⟨x, t⟩, ⟨hx, -⟩, e⟩ := id h
  have e1 : φ x = y.1 := (Prod.mk.inj e).1
  rw [← Export.halfPlanePt_coords x, hφ _ _ x.2] at e1
  have hx0 := abs_le.1 (hx 0)
  have hx1 := abs_le.1 (hx 1)
  have ha : 0 ≤ x.1 0 / 4 := div_nonneg x.2 (by norm_num)
  have hfar := hB y hy _ _ ha (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) e1.symm
  rw [show f y = y.2 from hf.apply_far y.1 y.2 hfar, ← e1, mem_box_iff hψ hφ hw ha] at h
  rcases le_abs.1 hfar with h1 | h1 <;> linarith [h.2.2.1, h.2.2.2]

/-- **The shifted ribbons in the half-ball** are the standing ribbons of the chart. -/
theorem IsEndShift.image_inter_box (hf : IsEndShift ψ c ρ w f) (hψ : Injective ψ)
    (hφ : ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (x / 4) (y / 4))) (hw : 0 < w)
    (hwρ : 128 * w ≤ ρ)
    (hB : ∀ y ∈ B, ∀ a b, 0 ≤ a → a ≤ 3 / 4 → |b| ≤ 3 / 4 → y.1 = ψ (halfPlanePt a b) →
      7 / 8 * ρ ≤ |y.2 - c|)
    (hD : ∀ q ∈ D, 0 ≤ q.1 ∧ |q.2| ≤ 1 / 4) :
    (fun y => (y.1, f y)) '' (B ∪ slanted ψ c ρ w D) ∩
        Prod.map φ (pictureHeight c w) '' standardHalfBall =
      Prod.map φ (pictureHeight c w) '' (standing D ∩ standardHalfBall) := by
  ext y
  constructor
  · rintro ⟨⟨y, hy | ⟨⟨a, b⟩, hq, s, hs, rfl⟩, rfl⟩, hbox⟩
    · exact absurd hbox (hf.notMem_box hψ hφ hw hwρ hB hy)
    · obtain ⟨ha, hb⟩ := hD _ hq
      have ha3 := ((mem_box_iff hψ hφ hw ha).1 hbox).1
      have e : f (ψ (halfPlanePt a b), c - ρ * b + w * s) = _ :=
        hf.apply_chart a b s ha ha3 hb (abs_le.2 hs)
      have hb' := abs_le.1 hb
      have ht0 := Real.smoothTransition.nonneg (1 - 4 * a)
      have ht1 := Real.smoothTransition.le_one (1 - 4 * a)
      have h6 : 0 ≤ Real.smoothTransition (1 - 4 * a) * (1 - 4 * b) :=
        mul_nonneg ht0 (by linarith)
      have h7 : Real.smoothTransition (1 - 4 * a) * (1 - 4 * b) ≤ 2 := by nlinarith
      have e0 : (halfPlanePt (4 * a) (4 * b)).1 0 = 4 * a := max_eq_left (by linarith)
      have e1 : (halfPlanePt (4 * a) (4 * b)).1 1 = 4 * b := rfl
      refine ⟨(halfPlanePt (4 * a) (4 * b),
        Real.smoothTransition (1 - 4 * a) * (1 - 4 * b) / 2 + s / 4),
        ⟨⟨?_, ?_⟩, fun k => ?_, ?_, ?_⟩, Prod.ext ?_ ?_⟩
      · show ((halfPlanePt (4 * a) (4 * b)).1 0 / 4, (halfPlanePt (4 * a) (4 * b)).1 1 / 4) ∈ D
        rw [e0, e1]
        simpa using hq
      · show |_ - Real.smoothTransition (1 - (halfPlanePt (4 * a) (4 * b)).1 0) *
          (1 - (halfPlanePt (4 * a) (4 * b)).1 1) / 2| ≤ 1 / 4
        rw [e0, e1, add_sub_cancel_left, abs_le]
        constructor <;> linarith [hs.1, hs.2]
      · fin_cases k
        · show |(halfPlanePt (4 * a) (4 * b)).1 0| ≤ 3
          rw [e0, abs_le]
          constructor <;> linarith
        · show |4 * b| ≤ 3
          rw [abs_le]
          constructor <;> linarith
      · linarith [hs.1]
      · linarith [hs.2]
      · show φ (halfPlanePt (4 * a) (4 * b)) = ψ (halfPlanePt a b)
        rw [hφ _ _ (by linarith)]
        congr 2 <;> ring
      · show pictureHeight c w _ = f (ψ (halfPlanePt a b), c - ρ * b + w * s)
        rw [e, pictureHeight]
        ring
  · rintro ⟨⟨x, t⟩, ⟨⟨hq, ht⟩, hx⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem _ hx⟩
    have ha : 0 ≤ x.1 0 / 4 := div_nonneg x.2 (by norm_num)
    have hx0 := abs_le.1 (hx.1 0)
    have hs := abs_le.1 ht
    set s := 4 * (t - Real.smoothTransition (1 - x.1 0) * (1 - x.1 1) / 2) with hsdef
    have hs' : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have e := hf.apply_chart (x.1 0 / 4) (x.1 1 / 4) s ha (by linarith) (hD _ hq).2 (abs_le.2 hs')
    refine ⟨_, .inr ⟨_, hq, s, hs', rfl⟩, Prod.ext ?_ ?_⟩
    · show ψ (halfPlanePt (x.1 0 / 4) (x.1 1 / 4)) = φ x
      rw [← hφ _ _ x.2, Export.halfPlanePt_coords]
    · show f (ψ (halfPlanePt (x.1 0 / 4) (x.1 1 / 4)), _) = pictureHeight c w t
      rw [e, pictureHeight, mul_div_cancel₀ _ (four_ne_zero' ℝ),
        mul_div_cancel₀ _ (four_ne_zero' ℝ), hsdef]
      ring

/-- **The shifted ribbons outside the half-ball** depend only on the deeper part of `D`. -/
theorem IsEndShift.image_sdiff_box (hf : IsEndShift ψ c ρ w f) (hψ : Injective ψ)
    (hφ : ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (x / 4) (y / 4))) (hw : 0 < w)
    (hwρ : 128 * w ≤ ρ)
    (hB : ∀ y ∈ B, ∀ a b, 0 ≤ a → a ≤ 3 / 4 → |b| ≤ 3 / 4 → y.1 = ψ (halfPlanePt a b) →
      7 / 8 * ρ ≤ |y.2 - c|)
    (hD : ∀ q ∈ D, 0 ≤ q.1 ∧ |q.2| ≤ 1 / 4) :
    (fun y => (y.1, f y)) '' (B ∪ slanted ψ c ρ w D) \
        Prod.map φ (pictureHeight c w) '' standardHalfBall =
      (fun y => (y.1, f y)) '' (B ∪ slanted ψ c ρ w {q ∈ D | 3 / 4 < q.1}) := by
  ext y
  constructor
  · rintro ⟨⟨y, hy | ⟨⟨a, b⟩, hq, s, hs, rfl⟩, rfl⟩, hbox⟩
    · exact ⟨y, .inl hy, rfl⟩
    · refine ⟨_, .inr ⟨(a, b), ⟨hq, ?_⟩, s, hs, rfl⟩, rfl⟩
      by_contra! ha3
      obtain ⟨ha, hb⟩ := hD _ hq
      have e : f (ψ (halfPlanePt a b), c - ρ * b + w * s) = _ :=
        hf.apply_chart a b s ha ha3 hb (abs_le.2 hs)
      have hb' := abs_le.1 hb
      have ht0 := Real.smoothTransition.nonneg (1 - 4 * a)
      have ht1 := Real.smoothTransition.le_one (1 - 4 * a)
      have h6 : 0 ≤ Real.smoothTransition (1 - 4 * a) * (1 - 4 * b) :=
        mul_nonneg ht0 (by linarith)
      have h7 : Real.smoothTransition (1 - 4 * a) * (1 - 4 * b) ≤ 2 := by nlinarith
      refine hbox ((mem_box_iff hψ hφ hw ha).2 ⟨ha3, hb.trans (by norm_num), ?_⟩)
      show f (ψ (halfPlanePt a b), c - ρ * b + w * s) ∈ _
      rw [e]
      constructor <;> nlinarith [hs.1, hs.2]
  · rintro ⟨y, hy | ⟨⟨a, b⟩, ⟨hq, ha3⟩, s, hs, rfl⟩, rfl⟩
    · exact ⟨⟨y, .inl hy, rfl⟩, hf.notMem_box hψ hφ hw hwρ hB hy⟩
    · exact ⟨⟨_, .inr ⟨_, hq, s, hs, rfl⟩, rfl⟩, fun h =>
        absurd ((mem_box_iff hψ hφ hw (hD _ hq).1).1 h).1 (not_le.2 ha3)⟩

end Published3.Links.Tangles
