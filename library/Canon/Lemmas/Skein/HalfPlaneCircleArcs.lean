/-
Circular arcs of the half-plane between two boundary points: the ribbon over a graph has the
isotopy class of the vertical band over a circular arc.
-/
import Canon.Lemmas.Skein.HalfPlaneArcsCommute

/-!
# Circular arcs of the half-plane

The arcs of `Canon.Lemmas.Skein.HalfPlaneArcsCommute` are graphs over the boundary line.  A
Möbius transformation carries circles to circles and lines, so the arcs of the half-plane that
go to straight chords of a disc are circular arcs.  This file shows that the ribbon over a graph
from the boundary point `(0, p)` to the boundary point `(0, q)` and the vertical band over a
circular arc between the same points, with the same heights, are isotopic tangles.

The circular arcs from `a = p i` to `b = q i` through the right half-plane are the curves
`t ↦ (a (1 - t) + b t e) / ((1 - t) + t e)`, `0 ≤ t ≤ 1`, for a complex parameter `e` of negative
imaginary part; here the plane is read as the complex line by `(x₀, x₁) ↦ x₀ + x₁ i`.  The
isotopy has two stages: the graph moves along straight lines to the arc with `e = 1 - i`, whose
second coordinate increases, and then the parameter `e` moves along a straight line in the
lower half-plane.

## Main definitions and statements

* `Skein.arcTangle_reverse`: reversing the rectangle of a tangle with one rectangle.
* `Skein.isotopic_arcTangle_verticalBand_family`: vertical bands over a smooth family of arcs
  are isotopic.
* `Skein.HalfPlaneCrossing.isTangleParam_verticalBand_pt`: a criterion for the vertical band over
  a curve of the half-plane to be a boundary tangle.
* `Skein.HalfPlaneCrossing.isotopic_arcTangle_of_deriv_pos`: two curves with increasing second
  coordinate and the same ends have isotopic bands.
* `Skein.HalfPlaneCrossing.circX`, `Skein.HalfPlaneCrossing.circY`: the coordinates of the
  circular arcs.
* `Skein.HalfPlaneCrossing.isTangleParam_circArc`: the band over a circular arc is a boundary
  tangle.
* `Skein.HalfPlaneCrossing.isotopic_arcTangle_circArc`: the bands over two circular arcs with
  the same ends are isotopic.
* `Skein.HalfPlaneCrossing.class_arcTangle_graphRibbon_eq_circArc`: the ribbon over a graph and
  the band over a circular arc with the same ends and heights have the same isotopy class.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Tangles with one rectangle -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- Running through the rectangle of a tangle with one rectangle in the reverse direction, and
exchanging the labels of its two ends, gives the same stated tangle. -/
theorem arcTangle_reverse {a : ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) (ε₁ ε₂ : L) :
    arcTangle (isTangleParam_reverse h) ε₂ ε₁ = arcTangle h ε₁ ε₂ := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · rw [arcTangle_bands, arcTangle_bands]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, bandRect_reverse_mem hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(1 - p.1, p.2), bandRect_reverse_mem hp, by simp⟩
  · have e : (fun (_ : Fin 1) (b : Bool) => bif !b then ε₁ else ε₂) =
        fun _ b => bif b then ε₂ else ε₁ := by
      funext _ b
      cases b <;> rfl
    change bandEnds (fun (_ : Fin 1) p => a (1 - p.1, p.2)) (fun _ b => bif b then ε₁ else ε₂) l =
      bandEnds (fun _ : Fin 1 => a) (fun _ b => bif b then ε₂ else ε₁) l
    rw [bandEnds_reverse (fun _ : Fin 1 => a), e]

/-- **Vertical bands over a smooth family of arcs are isotopic.**  Let `γ u`, `u ∈ [0, 1]`, be a
family of curves of `S`, jointly smooth in `u` and the parameter of the curve, such that the
vertical band over each `γ u`, with a fixed height function and a fixed half-width, is a boundary
tangle with one rectangle.  Then the tangles of the bands over `γ 0` and `γ 1`, with the same
labels, are isotopic. -/
theorem isotopic_arcTangle_verticalBand_family {γ : ℝ → ℝ → S} {η : ℝ → ℝ} {r : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => γ p.1 p.2) (univ ×ˢ Icc 0 1))
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1))
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (γ u) η r)) {γ₀ γ₁ : ℝ → S} (e₀ : γ 0 = γ₀) (e₁ : γ 1 = γ₁)
    (h₀ : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ₀ η r))
    (h₁ : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ₁ η r))
    (ε₁ ε₂ : L) : (arcTangle h₀ ε₁ ε₂).IsotopicB (arcTangle h₁ ε₁ ε₂) := by
  subst e₀ e₁
  refine ⟨0, 1, fun _ i => i.elim0, fun u _ => verticalBand (γ u) η r,
    fun _ b => bif b then ε₂ else ε₁, ⟨fun i => i.elim0, fun _ => ?_⟩, hpar, rfl, rfl⟩
  have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff
  have hsub : (univ : Set ℝ) ×ˢ bandRect ⊆
      (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1) :=
    fun p hp => ⟨mem_univ _, hp.2.1⟩
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun p : ℝ × ℝ × ℝ => γ p.1 p.2.1)
      (univ ×ˢ bandRect) := hγ.comp hmap.contMDiffOn hsub
  have hsub' : (univ : Set ℝ) ×ˢ bandRect ⊆ (fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Icc (0 : ℝ) 1 :=
    fun p hp => hp.2.1
  have hη' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η p.2.1) (univ ×ˢ bandRect) :=
    hη.comp (contDiff_fst.comp contDiff_snd).contDiffOn hsub'
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => r * p.2.2) := by fun_prop
  have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η p.2.1 + r * p.2.2) (univ ×ˢ bandRect) :=
    hη'.add hr.contDiffOn
  exact hfst.prodMk hsnd.contMDiffOn

end Family

namespace HalfPlaneCrossing

open HalfPlaneBand

variable {Z : Set (EuclideanHalfSpace 2)} {L : Type*}

/-- **A vertical band over a curve of the half-plane given by its two coordinates.**  Let the
curve `t ↦ (x t, y t)`, `0 ≤ t ≤ 1`, be smooth, with `x ≥ 0` vanishing exactly at `t = 0` and
`t = 1`, and let `π` be a function of the plane, differentiable along the curve, such that
`π (x t, y t)` is injective on `[0, 1]` with nonzero derivative.  Then the vertical band over the
curve is a boundary tangle with one rectangle, for every end locus containing the two end points
and every height function whose values at the two ends differ by more than the width of the
band. -/
theorem isTangleParam_verticalBand_pt {x y η : ℝ → ℝ} {r : ℝ}
    (hx : ContDiffOn ℝ ∞ x (Icc 0 1)) (hy : ContDiffOn ℝ ∞ y (Icc 0 1))
    (hx0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t) (hxb : ∀ t ∈ Icc (0 : ℝ) 1, (x t = 0 ↔ t = 0 ∨ t = 1))
    {π : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hπ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ π !₂[x t, y t])
    (hπ' : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, c ≠ 0 ∧
      HasDerivWithinAt (fun s => π !₂[x s, y s]) c (Icc 0 1) t)
    (hinj : InjOn (fun s => π !₂[x s, y s]) (Icc 0 1))
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hr : 0 < r)
    (hZ0 : pt 0 (y 0) ∈ Z) (hZ1 : pt 0 (y 1) ∈ Z) (hht : 2 * r < |η 0 - η 1|) :
    IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => pt (x t) (y t)) η r) := by
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, (pt (x t) (y t)).val = !₂[x t, y t] := fun t ht => by
    rw [pt_val, max_eq_left (hx0 t ht)]
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => pt (x t) (y t)) (Icc 0 1) :=
    contMDiffOn_pt hx hy hx0
  refine isTangleParam_verticalArc _ hsm (fun t ht => ?_) hη hr (fun t ht t' ht' h => ?_)
    (fun t ht => ?_) ?_ ?_ (fun _ => hht)
  · obtain ⟨c, hc, hd⟩ := hπ' t ht
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := c)
      (π := fun z : EuclideanHalfSpace 2 => π z.val) ?_
      ((hsm t ht).mdifferentiableWithinAt (by simp)) (uniqueDiffOn_Icc zero_lt_one t ht) ?_ hc
    · have h1 : DifferentiableAt ℝ π ((𝓡∂ 2) (pt (x t) (y t))) := by
        change DifferentiableAt ℝ π (pt (x t) (y t)).val
        rw [hval t ht]
        exact hπ t ht
      exact h1.mdifferentiableAt.comp _
        ((ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := ∞) _).mdifferentiableAt (by simp))
    · refine hd.congr (fun s hs => ?_) ?_
      · change π (pt (x s) (y s)).val = _
        rw [hval s hs]
      · change π (pt (x t) (y t)).val = _
        rw [hval t ht]
  · refine hinj ht ht' ?_
    change π !₂[x t, y t] = π !₂[x t', y t']
    rw [← hval t ht, ← hval t' ht', h]
  · rw [pt_mem_boundary_iff, ← hxb t ht]
    exact ⟨fun h => le_antisymm h (hx0 t ht), fun h => h.le⟩
  · have h0 : x 0 = 0 := (hxb 0 ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl)
    change pt (x 0) (y 0) ∈ Z
    rw [h0]
    exact hZ0
  · have h1 : x 1 = 0 := (hxb 1 ⟨zero_le_one, le_rfl⟩).2 (Or.inr rfl)
    change pt (x 1) (y 1) ∈ Z
    rw [h1]
    exact hZ1

/-- **Moving an arc whose second coordinate increases.**  Let two curves of the half-plane,
`t ↦ (x₀ t, y₀ t)` and `t ↦ (x₁ t, y₁ t)`, run from the boundary point `(0, p)` to the boundary
point `(0, q)` through the open half-plane, with second coordinates of positive derivative on
`[0, 1]`.  Then the vertical bands over them, with the same height function and half-width, are
isotopic tangles: the curve moves along the straight line from the first to the second. -/
theorem isotopic_arcTangle_of_deriv_pos {x₀ x₁ y₀ y₁ η : ℝ → ℝ} {r p q : ℝ}
    (hx₀ : ContDiff ℝ ∞ x₀) (hx₁ : ContDiff ℝ ∞ x₁) (hy₀ : ContDiff ℝ ∞ y₀)
    (hy₁ : ContDiff ℝ ∞ y₁)
    (hn₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x₀ t) (hn₁ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x₁ t)
    (hb₀ : ∀ t ∈ Icc (0 : ℝ) 1, (x₀ t = 0 ↔ t = 0 ∨ t = 1))
    (hb₁ : ∀ t ∈ Icc (0 : ℝ) 1, (x₁ t = 0 ↔ t = 0 ∨ t = 1))
    (hd₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv y₀ t) (hd₁ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv y₁ t)
    (hp₀ : y₀ 0 = p) (hq₀ : y₀ 1 = q) (hp₁ : y₁ 0 = p) (hq₁ : y₁ 1 = q)
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hr : 0 < r) (hZ : pt 0 p ∈ Z ∧ pt 0 q ∈ Z)
    (hht : 2 * r < |η 0 - η 1|)
    (h₀ : IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => pt (x₀ t) (y₀ t)) η r))
    (h₁ : IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => pt (x₁ t) (y₁ t)) η r)) (ε₁ ε₂ : L) :
    (arcTangle h₀ ε₁ ε₂).IsotopicB (arcTangle h₁ ε₁ ε₂) := by
  have hσ0 := Real.smoothTransition.nonneg
  have hσ1 := Real.smoothTransition.le_one
  have hnn : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Height.mix x₀ x₁ u t := fun u t ht =>
    add_nonneg (mul_nonneg (by linarith [hσ1 u]) (hn₀ t ht)) (mul_nonneg (hσ0 u) (hn₁ t ht))
  refine isotopic_arcTangle_verticalBand_family
    (γ := fun u t => pt (Height.mix x₀ x₁ u t) (Height.mix y₀ y₁ u t)) ?_ hη (fun u _ => ?_)
    ?_ ?_ h₀ h₁ ε₁ ε₂
  · exact contMDiffOn_pt (Height.contDiff_mix hx₀ hx₁).contDiffOn
      (Height.contDiff_mix hy₀ hy₁).contDiffOn fun P hP => hnn P.1 P.2 hP.2
  · have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (Height.mix y₀ y₁ u)
        ((1 - Real.smoothTransition u) * deriv y₀ t + Real.smoothTransition u * deriv y₁ t) t :=
      fun t _ => Height.hasDerivAt_mix ((hy₀.differentiable (by simp)) t).hasDerivAt
        ((hy₁.differentiable (by simp)) t).hasDerivAt u
    have hmono : StrictMonoOn (Height.mix y₀ y₁ u) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (Height.contDiff_mix_apply hy₀ hy₁ u).continuous.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact Height.mix_weights_pos (hd₀ t ⟨ht.1.le, ht.2.le⟩) (hd₁ t ⟨ht.1.le, ht.2.le⟩) u
    refine isTangleParam_verticalBand_pt (π := fun z => z 1)
      (Height.contDiff_mix_apply hx₀ hx₁ u).contDiffOn
      (Height.contDiff_mix_apply hy₀ hy₁ u).contDiffOn (hnn u) (fun t ht => ⟨fun h => ?_, ?_⟩)
      (fun t _ => by fun_prop)
      (fun t ht => ⟨_, (Height.mix_weights_pos (hd₀ t ht) (hd₁ t ht) u).ne',
        (hderiv t ht).hasDerivWithinAt⟩) hmono.injOn hη hr ?_ ?_ hht
    · by_contra hne
      have h0 : 0 < x₀ t := lt_of_le_of_ne (hn₀ t ht) fun e => hne ((hb₀ t ht).1 e.symm)
      have h1 : 0 < x₁ t := lt_of_le_of_ne (hn₁ t ht) fun e => hne ((hb₁ t ht).1 e.symm)
      have := Height.lt_mix h0 h1 u
      simp only [mul_zero, add_zero] at this
      exact this.ne' h
    · intro h
      simp only [Height.mix, (hb₀ t ht).2 h, (hb₁ t ht).2 h, mul_zero, add_zero]
    · have e : Height.mix y₀ y₁ u 0 = p := by
        simp only [Height.mix, hp₀, hp₁]
        ring
      rw [e]
      exact hZ.1
    · have e : Height.mix y₀ y₁ u 1 = q := by
        simp only [Height.mix, hq₀, hq₁]
        ring
      rw [e]
      exact hZ.2
  · funext t
    rw [Height.mix_zero, Height.mix_zero]
  · funext t
    rw [Height.mix_one, Height.mix_one]

/-! ### Circular arcs between two boundary points -/

/-- The denominator of the circular arc with the complex parameter `e = e₁ + e₂ i`: the square
of the modulus of `(1 - t) + t e`. -/
def circDen (e₁ e₂ t : ℝ) : ℝ := (1 - t + t * e₁) ^ 2 + (t * e₂) ^ 2

/-- The first coordinate of the point `(a (1 - t) + b t e) / ((1 - t) + t e)` of the circular arc
from `a = p i` to `b = q i` with the complex parameter `e = e₁ + e₂ i`. -/
def circX (e₁ e₂ p q t : ℝ) : ℝ := (q - p) * (-e₂) * (t * (1 - t)) / circDen e₁ e₂ t

/-- The second coordinate of the point `(a (1 - t) + b t e) / ((1 - t) + t e)` of the circular
arc from `a = p i` to `b = q i` with the complex parameter `e = e₁ + e₂ i`. -/
def circY (e₁ e₂ p q t : ℝ) : ℝ :=
  (p * (1 - t) ^ 2 + (p + q) * e₁ * (t * (1 - t)) + q * (e₁ ^ 2 + e₂ ^ 2) * t ^ 2) /
    circDen e₁ e₂ t

/-- The function of the plane that recovers the parameter of a point of the circular arc: the
real part of `(z - a) / ((z - a) - e (z - b))`. -/
def circInv (e₁ e₂ p q : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z 0 * (z 0 - e₁ * z 0 + e₂ * (z 1 - q)) + (z 1 - p) * (z 1 - p - e₂ * z 0 - e₁ * (z 1 - q))) /
    ((z 0 - e₁ * z 0 + e₂ * (z 1 - q)) ^ 2 + (z 1 - p - e₂ * z 0 - e₁ * (z 1 - q)) ^ 2)

/-- The denominator of a circular arc is positive. -/
theorem circDen_pos {e₂ : ℝ} (he : e₂ ≠ 0) (e₁ t : ℝ) : 0 < circDen e₁ e₂ t := by
  unfold circDen
  rcases eq_or_ne t 0 with rfl | ht
  · norm_num
  · have h1 : 0 < (t * e₂) ^ 2 := by positivity
    have h2 := sq_nonneg (1 - t + t * e₁)
    linarith

/-- The first coordinate of a circular arc with `e₂ < 0` from `p i` to `q i`, `p < q`, is not
negative on `[0, 1]`. -/
theorem circX_nonneg {e₂ p q : ℝ} (he : e₂ < 0) (hpq : p < q) (e₁ : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ circX e₁ e₂ p q t := by
  unfold circX
  have h1 : 0 ≤ (q - p) * (-e₂) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  exact div_nonneg (mul_nonneg h1 h2) (circDen_pos he.ne e₁ t).le

/-- The first coordinate of a circular arc vanishes exactly at its two ends. -/
theorem circX_eq_zero_iff {e₂ p q : ℝ} (he : e₂ < 0) (hpq : p < q) (e₁ t : ℝ) :
    circX e₁ e₂ p q t = 0 ↔ t = 0 ∨ t = 1 := by
  unfold circX
  rw [div_eq_zero_iff, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro (((h | h) | h | h) | h)
    · linarith
    · linarith
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact absurd h (circDen_pos he.ne e₁ t).ne'
  · rintro (h | h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (by linarith)))

/-- A circular arc starts at the height `p`. -/
theorem circY_zero (e₁ e₂ p q : ℝ) : circY e₁ e₂ p q 0 = p := by
  simp [circY, circDen]

/-- A circular arc ends at the height `q`. -/
theorem circY_one {e₂ : ℝ} (he : e₂ ≠ 0) (e₁ p q : ℝ) : circY e₁ e₂ p q 1 = q := by
  have h : e₁ ^ 2 + e₂ ^ 2 ≠ 0 := by positivity
  simp only [circY, circDen]
  field_simp
  ring

/-- The function `circInv` recovers the parameter of a point of the circular arc, and its
denominator does not vanish there. -/
theorem circInv_circ {e₂ p q : ℝ} (he : e₂ ≠ 0) (hpq : p ≠ q) (e₁ t : ℝ) :
    (circX e₁ e₂ p q t - e₁ * circX e₁ e₂ p q t + e₂ * (circY e₁ e₂ p q t - q)) ^ 2 +
        (circY e₁ e₂ p q t - p - e₂ * circX e₁ e₂ p q t - e₁ * (circY e₁ e₂ p q t - q)) ^ 2 ≠
      0 ∧ circInv e₁ e₂ p q !₂[circX e₁ e₂ p q t, circY e₁ e₂ p q t] = t := by
  have hN := (circDen_pos he e₁ t).ne'
  have hqp : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have he2 : e₁ ^ 2 + e₂ ^ 2 ≠ 0 := by positivity
  have h1 : circX e₁ e₂ p q t - e₁ * circX e₁ e₂ p q t + e₂ * (circY e₁ e₂ p q t - q) =
      -(q - p) * e₂ * (1 - t) / circDen e₁ e₂ t := by
    simp only [circX, circY]
    field_simp
    simp only [circDen]
    ring
  have h2 : circY e₁ e₂ p q t - p - e₂ * circX e₁ e₂ p q t - e₁ * (circY e₁ e₂ p q t - q) =
      (q - p) * (e₁ * (1 - t) + t * (e₁ ^ 2 + e₂ ^ 2)) / circDen e₁ e₂ t := by
    simp only [circX, circY]
    field_simp
    simp only [circDen]
    ring
  have h3 : (-(q - p) * e₂ * (1 - t) / circDen e₁ e₂ t) ^ 2 +
      ((q - p) * (e₁ * (1 - t) + t * (e₁ ^ 2 + e₂ ^ 2)) / circDen e₁ e₂ t) ^ 2 =
      (q - p) ^ 2 * (e₁ ^ 2 + e₂ ^ 2) / circDen e₁ e₂ t := by
    field_simp
    simp only [circDen]
    ring
  have h4 : (q - p) ^ 2 * (e₁ ^ 2 + e₂ ^ 2) / circDen e₁ e₂ t ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hqp) he2) hN
  refine ⟨by rw [h1, h2, h3]; exact h4, ?_⟩
  have hz0 : (!₂[circX e₁ e₂ p q t, circY e₁ e₂ p q t] : EuclideanSpace ℝ (Fin 2)) 0 =
      circX e₁ e₂ p q t := rfl
  have hz1 : (!₂[circX e₁ e₂ p q t, circY e₁ e₂ p q t] : EuclideanSpace ℝ (Fin 2)) 1 =
      circY e₁ e₂ p q t := rfl
  rw [circInv, hz0, hz1, h1, h2, h3, div_eq_iff h4]
  simp only [circX, circY]
  field_simp
  simp only [circDen]
  ring

/-- The first coordinate of a circular arc is smooth in the parameter of the arc and in the
point of the arc, as long as `e₂` does not vanish. -/
theorem contDiff_circX {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e₁ e₂ t : F → ℝ}
    (h₁ : ContDiff ℝ ∞ e₁) (h₂ : ContDiff ℝ ∞ e₂) (ht : ContDiff ℝ ∞ t) (he : ∀ P, e₂ P ≠ 0)
    (p q : ℝ) : ContDiff ℝ ∞ fun P => circX (e₁ P) (e₂ P) p q (t P) := by
  simp only [circX, circDen]
  exact ContDiff.div (by fun_prop) (by fun_prop) fun P => (circDen_pos (he P) _ _).ne'

/-- The second coordinate of a circular arc is smooth in the parameter of the arc and in the
point of the arc, as long as `e₂` does not vanish. -/
theorem contDiff_circY {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e₁ e₂ t : F → ℝ}
    (h₁ : ContDiff ℝ ∞ e₁) (h₂ : ContDiff ℝ ∞ e₂) (ht : ContDiff ℝ ∞ t) (he : ∀ P, e₂ P ≠ 0)
    (p q : ℝ) : ContDiff ℝ ∞ fun P => circY (e₁ P) (e₂ P) p q (t P) := by
  simp only [circY, circDen]
  exact ContDiff.div (by fun_prop) (by fun_prop) fun P => (circDen_pos (he P) _ _).ne'

/-- **The vertical band over a circular arc is a boundary tangle.**  The circular arc from the
boundary point `(0, p)` to the boundary point `(0, q)`, `p < q`, with a parameter `e` of negative
imaginary part, runs through the open half-plane, and the vertical band over it is a boundary
tangle with one rectangle, for every end locus containing the two end points and every height
function whose values at the two ends differ by more than the width of the band. -/
theorem isTangleParam_circArc {e₁ e₂ p q : ℝ} (he : e₂ < 0) (hpq : p < q) {η : ℝ → ℝ} {r : ℝ}
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hr : 0 < r) (hZ : pt 0 p ∈ Z ∧ pt 0 q ∈ Z)
    (hht : 2 * r < |η 0 - η 1|) :
    IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 =>
        verticalBand (fun t => pt (circX e₁ e₂ p q t) (circY e₁ e₂ p q t)) η r) := by
  have hc := fun t => circInv_circ he.ne hpq.ne e₁ t
  refine isTangleParam_verticalBand_pt (π := circInv e₁ e₂ p q)
    (contDiff_circX contDiff_const contDiff_const contDiff_id (fun _ => he.ne) p q).contDiffOn
    (contDiff_circY contDiff_const contDiff_const contDiff_id (fun _ => he.ne) p q).contDiffOn
    (fun t ht => circX_nonneg he hpq e₁ ht) (fun t _ => circX_eq_zero_iff he hpq e₁ t)
    (fun t _ => ?_) (fun t _ => ⟨1, one_ne_zero, ?_⟩) (fun t _ t' _ h => ?_) hη hr ?_ ?_ hht
  · have h1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) =>
        z 0 * (z 0 - e₁ * z 0 + e₂ * (z 1 - q)) +
          (z 1 - p) * (z 1 - p - e₂ * z 0 - e₁ * (z 1 - q)))
        !₂[circX e₁ e₂ p q t, circY e₁ e₂ p q t] := by fun_prop
    have h2 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) =>
        (z 0 - e₁ * z 0 + e₂ * (z 1 - q)) ^ 2 + (z 1 - p - e₂ * z 0 - e₁ * (z 1 - q)) ^ 2)
        !₂[circX e₁ e₂ p q t, circY e₁ e₂ p q t] := by fun_prop
    exact (h1.fun_mul (h2.fun_inv (hc t).1)).congr_of_eventuallyEq
      (.of_forall fun z => div_eq_mul_inv _ _)
  · exact (hasDerivWithinAt_id t _).congr (fun s _ => (hc s).2) (hc t).2
  · have h' : circInv e₁ e₂ p q !₂[circX e₁ e₂ p q t, circY e₁ e₂ p q t] =
        circInv e₁ e₂ p q !₂[circX e₁ e₂ p q t', circY e₁ e₂ p q t'] := h
    rwa [(hc t).2, (hc t').2] at h'
  · rw [circY_zero]
    exact hZ.1
  · rw [circY_one he.ne]
    exact hZ.2

/-- **Circular arcs with the same ends are isotopic.**  The vertical bands over two circular
arcs from `(0, p)` to `(0, q)`, with parameters of negative imaginary part, with the same height
function and half-width, are isotopic tangles: the parameter moves along the straight line. -/
theorem isotopic_arcTangle_circArc {a₁ a₂ b₁ b₂ p q : ℝ} (ha : a₂ < 0) (hb : b₂ < 0)
    (hpq : p < q) {η : ℝ → ℝ} {r : ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hr : 0 < r)
    (hZ : pt 0 p ∈ Z ∧ pt 0 q ∈ Z) (hht : 2 * r < |η 0 - η 1|) (ε₁ ε₂ : L) :
    (arcTangle (isTangleParam_circArc (e₁ := a₁) ha hpq hη hr hZ hht) ε₁ ε₂).IsotopicB
      (arcTangle (isTangleParam_circArc (e₁ := b₁) hb hpq hη hr hZ hht) ε₁ ε₂) := by
  have hσ : ContDiff ℝ ∞ fun P : ℝ × ℝ => Real.smoothTransition P.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hE₂ : ∀ u, (1 - Real.smoothTransition u) * a₂ + Real.smoothTransition u * b₂ < 0 := by
    intro u
    have := Height.mix_weights_pos (neg_pos.2 ha) (neg_pos.2 hb) u
    linarith
  have hs₁ : ContDiff ℝ ∞ fun P : ℝ × ℝ =>
      (1 - Real.smoothTransition P.1) * a₁ + Real.smoothTransition P.1 * b₁ := by fun_prop
  have hs₂ : ContDiff ℝ ∞ fun P : ℝ × ℝ =>
      (1 - Real.smoothTransition P.1) * a₂ + Real.smoothTransition P.1 * b₂ := by fun_prop
  refine isotopic_arcTangle_verticalBand_family
    (γ := fun u t => pt
      (circX ((1 - Real.smoothTransition u) * a₁ + Real.smoothTransition u * b₁)
        ((1 - Real.smoothTransition u) * a₂ + Real.smoothTransition u * b₂) p q t)
      (circY ((1 - Real.smoothTransition u) * a₁ + Real.smoothTransition u * b₁)
        ((1 - Real.smoothTransition u) * a₂ + Real.smoothTransition u * b₂) p q t)) ?_ hη
    (fun u _ => isTangleParam_circArc (hE₂ u) hpq hη hr hZ hht) ?_ ?_ _ _ ε₁ ε₂
  · exact contMDiffOn_pt
      (contDiff_circX hs₁ hs₂ contDiff_snd (fun P => (hE₂ P.1).ne) p q).contDiffOn
      (contDiff_circY hs₁ hs₂ contDiff_snd (fun P => (hE₂ P.1).ne) p q).contDiffOn
      fun P hP => circX_nonneg (hE₂ P.1) hpq _ hP.2
  · funext t
    simp [Real.smoothTransition.zero]
  · funext t
    simp [Real.smoothTransition.one]

/-- The second coordinate of the circular arc with the parameter `1 - i` increases on
`[0, 1]`. -/
theorem deriv_circY_pos {p q : ℝ} (hpq : p < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < deriv (circY 1 (-1) p q) t := by
  have e : circY 1 (-1) p q = fun s => p + (q - p) * ((s + s ^ 2) / (1 + s ^ 2)) := by
    funext s
    have hs : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
    have hd : circDen 1 (-1) s = 1 + s ^ 2 := by
      unfold circDen
      ring
    rw [circY, hd]
    field_simp
    ring
  have h1 : HasDerivAt (fun s : ℝ => s + s ^ 2) (1 + 2 * t) t := by
    have h := (hasDerivAt_id' t).fun_add (hasDerivAt_pow 2 t)
    simpa using h
  have h2 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    have h := (hasDerivAt_pow 2 t).const_add 1
    simpa using h
  have h3 : HasDerivAt (fun s : ℝ => p + (q - p) * ((s + s ^ 2) / (1 + s ^ 2)))
      ((q - p) * (((1 + 2 * t) * (1 + t ^ 2) - (t + t ^ 2) * (2 * t)) / (1 + t ^ 2) ^ 2)) t :=
    ((h1.fun_div h2 (by positivity)).const_mul (q - p)).const_add p
  rw [e, h3.deriv]
  have h4 : 0 < (1 + 2 * t) * (1 + t ^ 2) - (t + t ^ 2) * (2 * t) := by
    nlinarith [ht.1, ht.2]
  exact mul_pos (by linarith) (div_pos h4 (by positivity))

/-- **A ribbon over a graph has the class of the band over a circular arc.**  The ribbon over the
graph `x₀ = X x₁ * cut p q x₁`, `p ≤ x₁ ≤ q`, with `X > 0`, and the vertical band over a circular
arc from `(0, p)` to `(0, q)` with a parameter of negative imaginary part, with the same heights,
have the same isotopy class: the graph moves to the arc with the parameter `1 - i`, whose second
coordinate increases, and the parameter then moves along a straight line. -/
theorem class_arcTangle_graphRibbon_eq_circArc {X H : ℝ → ℝ} {p q : ℝ} (hX : ContDiff ℝ ∞ X)
    (hX0 : ∀ w, 0 < X w) (hH : ContDiff ℝ ∞ H) (hpq : p < q) (hend : 1 / 2 < |H p - H q|)
    (hZ : pt 0 p ∈ Z ∧ pt 0 q ∈ Z) {e₁ e₂ : ℝ} (he : e₂ < 0)
    (h : IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => pt (circX e₁ e₂ p q t) (circY e₁ e₂ p q t))
        (fun t => H (param p q t)) (1 / 4))) (ε₁ ε₂ : L) :
    (Quot.mk _ (arcTangle (isTangleParam_graphRibbon hX hX0 hH hpq hend hZ) ε₁ ε₂) :
        StatedTangle.Class (𝓡∂ 2) Z L) = Quot.mk _ (arcTangle h ε₁ ε₂) := by
  have hη : ContDiffOn ℝ ∞ (fun t => H (param p q t)) (Icc 0 1) :=
    (hH.comp (contDiff_param p q)).contDiffOn
  have hht : 2 * (1 / 4 : ℝ) <
      |(fun t => H (param p q t)) 0 - (fun t => H (param p q t)) 1| := by
    simp only [param_zero, param_one]
    linarith
  have hm : (-1 : ℝ) < 0 := by norm_num
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hcut : ∀ t ∈ Icc (0 : ℝ) 1,
      (X (param p q t) * cut p q (param p q t) = 0 ↔ t = 0 ∨ t = 1) := by
    intro t ht
    have h1 := curve_mem_boundary_iff (Y := fun w => w) hX0 hpq ht
    rw [curve, pt_mem_boundary_iff] at h1
    rw [← h1]
    exact ⟨fun h => h.le, fun h => le_antisymm h (mul_nonneg (hX0 _).le (cut_nonneg _ _ _))⟩
  have hA := isotopic_arcTangle_of_deriv_pos (Z := Z)
    (x₀ := fun t => X (param p q t) * cut p q (param p q t)) (y₀ := param p q)
    (x₁ := circX 1 (-1) p q) (y₁ := circY 1 (-1) p q)
    ((hX.comp (contDiff_param p q)).mul ((contDiff_cut p q).comp (contDiff_param p q)))
    (contDiff_circX contDiff_const contDiff_const contDiff_id (fun _ => hm.ne) p q)
    (contDiff_param p q)
    (contDiff_circY contDiff_const contDiff_const contDiff_id (fun _ => hm.ne) p q)
    (fun t _ => mul_nonneg (hX0 _).le (cut_nonneg _ _ _)) (fun t ht => circX_nonneg hm hpq 1 ht)
    hcut (fun t _ => circX_eq_zero_iff hm hpq 1 t)
    (fun t _ => by rw [(hasDerivAt_param p q t).deriv]; linarith)
    (fun t ht => deriv_circY_pos hpq ht) (param_zero p q) (param_one p q) (circY_zero _ _ p q)
    (circY_one hm.ne 1 p q) hη hr hZ hht (isTangleParam_graphRibbon hX hX0 hH hpq hend hZ)
    (isTangleParam_circArc hm hpq hη hr hZ hht) ε₁ ε₂
  have hB := isotopic_arcTangle_circArc (a₁ := 1) (b₁ := e₁) hm he hpq hη hr hZ hht ε₁ ε₂
  exact (Quot.sound hA).trans (Quot.sound hB)

end HalfPlaneCrossing

end Skein
