/-
The exchange arc and the standard trivial arc of the half-plane are isotopic diagrams.
-/
import Canon.Lemmas.Skein.ExchangeIsotopy
import Canon.Lemmas.Skein.HalfPlaneDiagrams
import Canon.Skein.DiagramRewriting

/-!
# The exchange arc is a trivial arc, as a diagram

The exchange arc of the half-plane (`Skein.exchangeArc`) reaches out to the point `(4, 0)` and
the standard trivial arc (`Skein.returnTangle`) to the point `(1/4, 0)`; they have the same
ends.  The arches `t ↦ (s t (1 - t), (1 - u) exchangeCoord t + u (2 t - 1))`, with the scale `s`
going from `16` to `1`, carry vertical ribbons whose ends stay at the heights `1` and `0` over
the boundary points `(0, -1)` and `(0, 1)`.  Each of these ribbons stands in diagram position,
since it is vertical over an embedded arc, and is positively ordered.  So the two arcs are
isotopic as positively ordered stated diagrams, not only as stated tangles.

## Main statements

* `Skein.isotopic_exchangeDiagram_returnDiagram`, `Skein.mk_exchangeDiagram`: the exchange arc
  and the standard trivial arc with the same states are isotopic diagrams, so they have the
  same class.

They are different sets of points (`Skein.exchangeArc_bands_ne_returnTangle_bands`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open HalfPlaneBoundary

/-- The scale of the arch at the time `u` of the deformation of the exchange arc onto the
standard trivial arc. -/
def arcMorphScale (u : ℝ) : ℝ :=
  1 + 15 * (1 - u) ^ 2

/-- The second coordinate of the arch at the time `p.1` of the deformation, at the parameter
`p.2`. -/
def arcMorphCoord (p : ℝ × ℝ) : ℝ :=
  (1 - p.1) * exchangeCoord p.2 + p.1 * (2 * p.2 - 1)

/-- The height of the middle line of the ribbon at the time `p.1` of the deformation, at the
parameter `p.2`. -/
def arcMorphHeight (p : ℝ × ℝ) : ℝ :=
  (1 - p.1) * exchangeHeight p.2 + p.1 * (1 + (0 - 1) * p.2)

/-- The ribbon at the time `u` of the deformation of the exchange arc onto the standard trivial
arc. -/
def arcMorphBand (u : ℝ) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  verticalBand (scaledArch (arcMorphScale u) fun t => arcMorphCoord (u, t))
    (fun t => arcMorphHeight (u, t)) (1 / 4)

theorem arcMorphScale_pos (u : ℝ) : 0 < arcMorphScale u := by
  unfold arcMorphScale
  positivity

theorem contDiff_arcMorphScale : ContDiff ℝ ∞ arcMorphScale := by
  unfold arcMorphScale
  fun_prop

theorem contDiff_arcMorphCoord : ContDiff ℝ ∞ arcMorphCoord := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => exchangeCoord p.2) :=
    contDiff_exchangeCoord.comp contDiff_snd
  unfold arcMorphCoord
  fun_prop

theorem contDiff_arcMorphHeight : ContDiff ℝ ∞ arcMorphHeight := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => exchangeHeight p.2) :=
    contDiff_exchangeHeight.comp contDiff_snd
  unfold arcMorphHeight
  fun_prop

theorem exchangeCoord_zero : exchangeCoord 0 = -1 := by
  unfold exchangeCoord
  exact capCoord_eq_neg_one (by norm_num) (by norm_num)

theorem exchangeCoord_one : exchangeCoord 1 = 1 := by
  unfold exchangeCoord
  exact capCoord_eq_one (by norm_num) (by norm_num)

theorem arcMorphCoord_zero (u : ℝ) : arcMorphCoord (u, 0) = -1 := by
  simp only [arcMorphCoord, exchangeCoord_zero]
  ring

theorem arcMorphCoord_one (u : ℝ) : arcMorphCoord (u, 1) = 1 := by
  simp only [arcMorphCoord, exchangeCoord_one]
  ring

theorem arcMorphHeight_zero (u : ℝ) : arcMorphHeight (u, 0) = 1 := by
  simp only [arcMorphHeight, exchangeHeight_zero]
  ring

theorem arcMorphHeight_one (u : ℝ) : arcMorphHeight (u, 1) = 0 := by
  simp only [arcMorphHeight, exchangeHeight_one]
  ring

/-- The second coordinate of an arch of the deformation vanishes at the middle only. -/
theorem eq_half_of_arcMorphCoord_eq_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (h0 : arcMorphCoord (u, t) = 0) : t = 1 / 2 := by
  simp only [arcMorphCoord] at h0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : exchangeCoord t < 0 := capCoord_neg_of_neg (by linarith)
    have h2 : (1 - u) * exchangeCoord t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2]) h1.le
    have h3 : u * (2 * t - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.1 (by linarith)
    rcases hu.1.eq_or_lt with rfl | hpos
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at h0
      linarith
    · have h4 : u * (2 * t - 1) < 0 := mul_neg_of_pos_of_neg hpos (by linarith)
      linarith
  · have h1 : 0 < exchangeCoord t := capCoord_pos (by linarith)
    have h2 : 0 ≤ (1 - u) * exchangeCoord t := mul_nonneg (by linarith [hu.2]) h1.le
    have h3 : 0 ≤ u * (2 * t - 1) := mul_nonneg hu.1 (by linarith)
    rcases hu.1.eq_or_lt with rfl | hpos
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at h0
      linarith
    · have h4 : 0 < u * (2 * t - 1) := mul_pos hpos (by linarith)
      linarith

/-- The second coordinate of an arch of the deformation is odd about the middle. -/
theorem arcMorphCoord_one_sub (u t : ℝ) : arcMorphCoord (u, 1 - t) = -arcMorphCoord (u, t) := by
  have e : exchangeCoord (1 - t) = -exchangeCoord t := by
    rw [exchangeCoord, exchangeCoord, ← capCoord_neg]
    congr 1
    ring
  simp only [arcMorphCoord, e]
  ring

theorem deriv_arcMorphCoord_half_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    deriv (fun t => arcMorphCoord (u, t)) (1 / 2) ≠ 0 := by
  have h1 : HasDerivAt exchangeCoord 8 (1 / 2) := by
    have := ((contDiff_exchangeCoord.differentiable (by simp)) (1 / 2)).hasDerivAt
    rwa [deriv_exchangeCoord_half] at this
  have h2 : HasDerivAt (fun t : ℝ => 2 * t - 1) (2 * 1) (1 / 2) :=
    ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1
  have h3 : HasDerivAt (fun t => arcMorphCoord (u, t)) ((1 - u) * 8 + u * (2 * 1)) (1 / 2) :=
    (h1.const_mul (1 - u)).add (h2.const_mul u)
  rw [h3.deriv]
  have := hu.1
  have := hu.2
  intro h
  linarith

/-- The arches of the deformation are embedded. -/
theorem injOn_arcMorph {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (scaledArch (arcMorphScale u) fun t => arcMorphCoord (u, t)) (Icc 0 1) := by
  intro t ht t' ht' e
  have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
  have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [scaledArch_val_zero_of_mem (arcMorphScale_pos u).le _ ht,
    scaledArch_val_zero_of_mem (arcMorphScale_pos u).le _ ht', scaledArch_val_one] at e0 e1
  have e0' := mul_left_cancel₀ (arcMorphScale_pos u).ne' e0
  have h1 : (t - t') * (1 - t - t') = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h | h
  · linarith
  · have h2 : t' = 1 - t := by linarith
    rw [h2, arcMorphCoord_one_sub] at e1
    have h3 : t = 1 / 2 := eq_half_of_arcMorphCoord_eq_zero hu (by linarith)
    linarith

theorem contDiff_arcMorphCoord_right (u : ℝ) : ContDiff ℝ ∞ fun t => arcMorphCoord (u, t) :=
  contDiff_arcMorphCoord.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_arcMorphHeight_right (u : ℝ) : ContDiff ℝ ∞ fun t => arcMorphHeight (u, t) :=
  contDiff_arcMorphHeight.comp (contDiff_const.prodMk contDiff_id)

/-- The velocity of an arch of the deformation does not vanish. -/
theorem mfderivWithin_arcMorph_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (scaledArch (arcMorphScale u) fun t => arcMorphCoord (u, t))
      (Icc 0 1) t ≠ 0 := by
  refine mfderivWithin_scaledArch_ne_zero (arcMorphScale_pos u) (contDiff_arcMorphCoord_right u)
    ht ?_
  by_cases e : t = 1 / 2
  · right
    rw [e]
    exact deriv_arcMorphCoord_half_ne_zero hu
  · exact Or.inl e

/-- Each ribbon of the deformation parametrises a boundary tangle. -/
theorem isTangleParam_arcMorphBand {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => arcMorphBand u) := by
  refine isTangleParam_verticalArc _
    (contMDiffOn_scaledArch (arcMorphScale_pos u).le (contDiff_arcMorphCoord_right u))
    (fun t ht => mfderivWithin_arcMorph_ne_zero hu ht)
    (contDiff_arcMorphHeight_right u).contDiffOn (by norm_num) (injOn_arcMorph hu)
    (fun t ht => scaledArch_mem_boundary_iff (arcMorphScale_pos u) _ ht)
    ((scaledArch_mem_boundary_iff (arcMorphScale_pos u) _ (left_mem_Icc.2 zero_le_one)).2
      (Or.inl rfl))
    ((scaledArch_mem_boundary_iff (arcMorphScale_pos u) _ (right_mem_Icc.2 zero_le_one)).2
      (Or.inr rfl)) ?_
  intro _
  rw [arcMorphHeight_zero, arcMorphHeight_one]
  norm_num

/-- Each ribbon of the deformation stands in diagram position: it is vertical over an embedded
arc. -/
theorem isDiagramPosition_arcMorphBand {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => arcMorphBand u) := by
  refine isDiagramPosition_verticalArcs
    (γ := fun _ => scaledArch (arcMorphScale u) fun t => arcMorphCoord (u, t))
    (η := fun _ t => arcMorphHeight (u, t)) (r := fun _ => 1 / 4) _
    (isTangleParam_arcMorphBand hu) ?_ ?_ ?_
  · intro j t ht
    exact mfderivWithin_arcMorph_ne_zero hu ht
  · refine finite_empty.subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (Prod.ext (Subsingleton.elim _ _) (injOn_arcMorph hu ht ht' (hz.trans hz'.symm)))
  · intro j j' t ht t' ht' hne heq
    exact absurd (Prod.ext (Subsingleton.elim _ _) (injOn_arcMorph hu ht ht' heq)) hne

/-- The points of a ribbon of the deformation over the boundary of the half-plane: they lie
over `(0, -1)` at a height near `1`, or over `(0, 1)` at a height near `0`. -/
theorem arcMorphBand_boundary {u : ℝ} {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ arcMorphBand u '' bandRect) (h0 : p.1.1 0 = 0) :
    (p.1.1 1 = -1 ∧ |p.2 - 1| ≤ 1 / 4) ∨ (p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4) := by
  rw [arcMorphBand, image_verticalBand_bandRect _ _ (by norm_num)] at hp
  obtain ⟨t, ht, e, hh⟩ := hp
  rw [e, scaledArch_val_zero_of_mem (arcMorphScale_pos u).le _ ht] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (arcMorphScale_pos u).ne'
  · rcases mul_eq_zero.1 h with h | h
    · left
      rw [h] at e hh
      rw [e, scaledArch_val_one, arcMorphCoord_zero]
      rw [arcMorphHeight_zero] at hh
      exact ⟨rfl, hh⟩
    · right
      have h1 : t = 1 := by linarith
      rw [h1] at e hh
      rw [e, scaledArch_val_one, arcMorphCoord_one]
      rw [arcMorphHeight_one, sub_zero] at hh
      exact ⟨rfl, hh⟩

/-- Each ribbon of the deformation, with any states on its ends, is positively ordered. -/
theorem isPositivelyOrdered_arcMorph {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (μ ν : ℤˣ) :
    (arcTangle (isTangleParam_arcMorphBand hu) μ ν).IsPositivelyOrdered halfPlaneOrientation := by
  rintro p hp q hq hpq
  obtain ⟨hp0, hq0⟩ := val_zero_eq_zero_of_boundaryPrecedes hpq
  have hlt := val_one_lt_of_boundaryPrecedes hpq
  rw [arcTangle_bands] at hp hq
  rcases arcMorphBand_boundary hp hp0 with ⟨ep, -⟩ | ⟨ep, hp2⟩
  · rcases arcMorphBand_boundary hq hq0 with ⟨eq, -⟩ | ⟨eq, -⟩ <;> linarith
  · rcases arcMorphBand_boundary hq hq0 with ⟨eq, hq2⟩ | ⟨eq, -⟩
    · rw [abs_le] at hp2 hq2
      linarith [hp2.2, hq2.1]
    · linarith

theorem arcMorphBand_zero :
    arcMorphBand 0 = verticalBand (scaledArch 16 exchangeCoord) exchangeHeight (1 / 4) := by
  have a : arcMorphScale 0 = 16 := by
    unfold arcMorphScale
    norm_num
  have b : (fun t => arcMorphCoord (0, t)) = exchangeCoord := by
    funext t
    simp [arcMorphCoord]
  have c : (fun t => arcMorphHeight (0, t)) = exchangeHeight := by
    funext t
    simp [arcMorphHeight]
  rw [arcMorphBand, a, b, c]

theorem arcMorphBand_one :
    arcMorphBand 1 =
      verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4) := by
  have a : arcMorphScale 1 = 1 := by
    unfold arcMorphScale
    norm_num
  have b : (fun t => arcMorphCoord (1, t)) = fun t => 2 * t - 1 := by
    funext t
    simp [arcMorphCoord]
  have c : (fun t => arcMorphHeight (1, t)) = fun t => 1 + (0 - 1) * t := by
    funext t
    simp [arcMorphHeight]
  rw [arcMorphBand, a, b, c, scaledArch_one]

/-- **The exchange arc and the standard trivial arc are isotopic diagrams.**  The exchange arc
of the half-plane is deformed into the standard trivial arc with the same states through
positively ordered stated diagrams: vertical ribbons over embedded arches with the same ends. -/
theorem isotopic_exchangeDiagram_returnDiagram (μ ν : ℤˣ) :
    PositiveDiagram.Isotopic (exchangeDiagram μ ν) (returnDiagram μ ν) := by
  let T : ℝ → PositiveDiagram halfPlaneOrientation := fun u =>
    if hu : u ∈ Icc (0 : ℝ) 1 then
      ⟨arcTangle (isTangleParam_arcMorphBand hu) μ ν,
        ⟨0, 1, _, _, _, isDiagramPosition_arcMorphBand hu, rfl⟩,
        isPositivelyOrdered_arcMorph hu μ ν⟩
    else returnDiagram μ ν
  have hT : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), (T u).1.1 =
      (bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => arcMorphBand u),
        bandEnds (fun _ : Fin 1 => arcMorphBand u) (fun _ b => bif b then ν else μ)) := by
    intro u hu
    have e : T u = ⟨arcTangle (isTangleParam_arcMorphBand hu) μ ν,
        ⟨0, 1, _, _, _, isDiagramPosition_arcMorphBand hu, rfl⟩,
        isPositivelyOrdered_arcMorph hu μ ν⟩ := dif_pos hu
    rw [e]
    rfl
  refine ⟨0, 1, fun _ i => i.elim0, fun u _ => arcMorphBand u, fun _ b => bif b then ν else μ, T,
    ⟨fun i => i.elim0, fun _ => contMDiffOn_verticalBand_scaledArch contDiff_arcMorphScale
      (fun u => (arcMorphScale_pos u).le) contDiff_arcMorphCoord contDiff_arcMorphHeight _⟩,
    fun u hu => ⟨isDiagramPosition_arcMorphBand hu, hT u hu⟩, ?_, ?_⟩
  · refine Subtype.ext (Subtype.ext ?_)
    rw [hT 0 (left_mem_Icc.2 zero_le_one), arcMorphBand_zero]
    rfl
  · refine Subtype.ext (Subtype.ext ?_)
    rw [hT 1 (right_mem_Icc.2 zero_le_one), arcMorphBand_one]
    rfl

/-- The exchange arc and the standard trivial arc with the same states have the same class. -/
theorem mk_exchangeDiagram (μ ν : ℤˣ) :
    PositiveDiagram.Class.mk (exchangeDiagram μ ν) =
      PositiveDiagram.Class.mk (returnDiagram μ ν) :=
  Quot.sound (isotopic_exchangeDiagram_returnDiagram μ ν)

end Skein
