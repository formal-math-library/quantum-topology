/-
A closed band of the thickened strip that is vertically transverse to each of two vertical lines
and has no lift to the three strips cut by them.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.BigonCollarBasic
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.RectEdges
import Canon.Lemmas.Skein.StripThirds
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Topology.AnnulusEdges
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A closed band turned over between two cuts

The strip `[0, 1] × ℝ` is cut into three strips along the vertical lines `x = 1 / 3` and
`x = 2 / 3` (`Skein.Bigon.isCutFamily_stripThird`).  This file gives a closed band in the
thickened strip that crosses both lines, twice each, and is turned over between them: where it
crosses the first line its own parametrisation runs upwards through its vertical segments, and
where it crosses the second line the parametrisation runs downwards.  Turning the band over gives
a parametrisation that runs upwards at the second line, so the band is vertically transverse to
each of the two cuts (`Skein.StatedTangle.IsVerticallyTransverse`).  It is not vertically
transverse to both at once (`Skein.StatedTangle.IsJointlyVerticallyTransverse`): two
parametrisations of an embedded annulus have the same two edges.

And the band has no lift to the three strips (`Skein.IsTriangularDecomposition.lifts`): the part
of the band over the middle strip consists of two rectangles, each with one end run through
upwards and one end run through downwards, and such a rectangle is not a band of a tangle, whose
two ends are run through upwards by one parametrisation
(`Skein.false_of_edge_of_opposite_corners`).  So the sum over the lifts of this band is empty.

## Main definitions and results

* `Skein.IsTangleParam.exists_corner_of_mem_boundary`,
  `Skein.IsTangleParam.subset_image_bandRect_of_isPreconnected`: the rectangles of a
  parametrisation of a tangle, found from the points of the tangle.
* `Skein.TurnedBand.band`: the band and the band turned over.
* `Skein.TurnedBand.tangle`: the band as a stated tangle of the strip.
* `Skein.TurnedBand.isVerticallyTransverse_vLine`, `Skein.TurnedBand.isVerticallyTransverse_cut`:
  the tangle is vertically transverse to each of the two lines.
* `Skein.TurnedBand.not_isJointlyVerticallyTransverse`,
  `Skein.TurnedBand.not_isJointlyVerticallyTransverse_cut`: it is not vertically transverse to
  both lines at once.
* `Skein.TurnedBand.lifts_eq_empty`: the tangle has no lift to the three strips.
* `Skein.TurnedBand.exists_forall_cut_isVerticallyTransverse_and_lifts_eq_empty`: the three
  statements together.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

/-! ### The rectangles of a parametrisation of a tangle -/

section TangleParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A boundary point of a boundary tangle that is the highest point of the tangle over its point
of the surface is the upper corner `s = 1` of an end of one of the rectangles of any
parametrisation of the tangle: the ends are vertical segments run through upwards. -/
theorem IsTangleParam.exists_corner_of_mem_boundary (hpar : IsTangleParam I X cl a) {e : S × ℝ}
    (he : e ∈ bandSystemSet cl a) (hb : e ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (htop : ∀ q ∈ bandSystemSet cl a, q.1 = e.1 → q.2 ≤ e.2) :
    ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, a j (t, 1) = e := by
  rcases he with he | he
  · obtain ⟨i, s, t, ht, rfl⟩ := he
    exact absurd hb (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hpar.1.1.2.2.2.2 i s t ht))
  · obtain ⟨j, ⟨t, s⟩, hp, rfl⟩ := mem_iUnion.1 he
    have ht : t ∈ ({0, 1} : Set ℝ) := (hpar.1.2.2.2.2.1 j (t, s) hp).1 hb
    have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hmem : ((t, 1) : ℝ × ℝ) ∈ bandRect := ⟨hp.1, h1⟩
    have hfst : (a j (t, 1)).1 = (a j (t, s)).1 :=
      (hpar.2.1 j t ht 1 h1).2.trans (hpar.2.1 j t ht s hp.2).2.symm
    have hle := htop (a j (t, 1)) (Or.inr (mem_iUnion.2 ⟨j, _, hmem, rfl⟩)) hfst
    have hs : s = 1 := by
      by_contra hne
      exact absurd hle (not_le.2 (hpar.2.2.1 j t ht hp.2 h1 (lt_of_le_of_ne hp.2.2 hne)))
    subst hs
    exact ⟨j, t, hp.1, rfl⟩

/-- A connected subset of a boundary tangle that meets one of the rectangles of a
parametrisation of the tangle lies in this rectangle: the bands are closed and pairwise
disjoint. -/
theorem IsTangleParam.subset_image_bandRect_of_isPreconnected [T2Space S]
    (hpar : IsTangleParam I X cl a) {U : Set (S × ℝ)} (hU : IsPreconnected U)
    (hsub : U ⊆ bandSystemSet cl a) {j : Fin m} (hj : (U ∩ a j '' bandRect).Nonempty) :
    U ⊆ a j '' bandRect := by
  have hcpt : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hrect : ∀ j', IsClosed (a j' '' bandRect) := fun j' =>
    (hcpt.image_of_continuousOn (hpar.1.2.1 j').continuousOn).isClosed
  have hcl : IsClosed (bandSet cl) := by
    rw [bandSet_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => (hpar.1.1.isCompact_band i).isClosed
  set B : Set (S × ℝ) := bandSet cl ∪ ⋃ j' ∈ {j' : Fin m | j' ≠ j}, a j' '' bandRect with hB
  have hBc : IsClosed B :=
    hcl.union ((Set.toFinite _).isClosed_biUnion fun j' _ => hrect j')
  have hAB : ∀ x, x ∈ a j '' bandRect → x ∈ B → False := by
    rintro _ ⟨p, hp, rfl⟩ (hx | hx)
    · exact Set.disjoint_left.1 hpar.1.2.2.2.2.2 hx (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
    · obtain ⟨j', hj', p', hp', h⟩ := mem_iUnion₂.1 hx
      exact hj' (hpar.1.2.2.2.1 j' j p' hp' p hp h).1
  have hcover : U ⊆ a j '' bandRect ∪ B := by
    intro u hu
    rcases hsub hu with h | h
    · exact Or.inr (Or.inl h)
    · obtain ⟨j', hj'⟩ := mem_iUnion.1 h
      by_cases hjj : j' = j
      · exact Or.inl (hjj ▸ hj')
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j', hjj, hj'⟩))
  intro u hu
  rcases hcover hu with h | h
  · exact h
  · obtain ⟨x, -, hxA, hxB⟩ :=
      isPreconnected_closed_iff.1 hU _ _ (hrect j) hBc hcover hj ⟨u, hu, h⟩
    exact (hAB x hxA hxB).elim

end TangleParam

end Skein

namespace Skein.TurnedBand

/-! ### The band in coordinates -/

/-- The core of the band, in the coordinates `(x, y, h)` of the thickened strip: a circle over
the circle of radius `1 / 3` about the point `(1 / 2, 0)` of the strip, with the height
`sin θ`. -/
def core (θ : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + cos θ / 3, sin θ / 3, sin θ)

/-- The field along the core: it has no component in the direction of `x`, it is vertical and
points upwards where `cos θ = -1 / 2`, over the line `x = 1 / 3`, and it is vertical and points
downwards where `cos θ = 1 / 2`, over the line `x = 2 / 3`. -/
def field (θ : ℝ) : ℝ × ℝ × ℝ :=
  (0, cos θ ^ 2 - 1 / 4, -cos θ)

/-- The core is a smooth curve. -/
theorem contDiff_core : ContDiff ℝ ∞ core := by
  unfold core
  fun_prop

/-- The field is smooth. -/
theorem contDiff_field : ContDiff ℝ ∞ field := by
  unfold field
  fun_prop

/-- The core has period `2π`. -/
theorem periodic_core : Function.Periodic core (2 * π) := fun θ => by
  simp [core]

/-- The field has period `2π`. -/
theorem periodic_field : Function.Periodic field (2 * π) := fun θ => by
  simp [field]

/-- The velocity of the core. -/
theorem hasDerivAt_core (θ : ℝ) : HasDerivAt core (-sin θ / 3, cos θ / 3, cos θ) θ :=
  (((hasDerivAt_cos θ).div_const 3).const_add (1 / 2)).prodMk
    (((hasDerivAt_sin θ).div_const 3).prodMk (hasDerivAt_sin θ))

/-- The derivative of the field. -/
theorem hasDerivAt_field (θ : ℝ) : HasDerivAt field (0, -(2 * cos θ * sin θ), sin θ) θ := by
  have h1 : HasDerivAt (fun x : ℝ => cos x ^ 2 - 1 / 4) (-(2 * cos θ * sin θ)) θ := by
    have h := ((hasDerivAt_cos θ).pow 2).sub_const (1 / 4)
    refine h.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun x : ℝ => -cos x) (sin θ) θ := by
    have h := (hasDerivAt_cos θ).neg
    rw [neg_neg] at h
    exact h
  exact (hasDerivAt_const θ (0 : ℝ)).prodMk (h1.prodMk h2)

/-- The points of the band along the core in the direction of the field are distinct as long as
the distance to the core is at most `1 / 2`. -/
theorem eq_of_core_add_smul_field {s t a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2)
    (h : core s + a • field s = core t + b • field t) :
    a = b ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  simp only [core, field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hc : cos s = cos t := by linarith
  rw [hc] at h2 h3
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  rw [hc] at hs
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hct := abs_le.1 (abs_cos_le_one t)
  have hsn : sin s = sin t := by
    by_contra hne
    have hsum : sin s + sin t = 0 := by
      have h0 : (sin s - sin t) * (sin s + sin t) = 0 := by linear_combination hs - ht
      exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
    have hτ : sin t = -sin s := by linarith
    rw [hτ] at h2 h3
    have hσ : sin s ≠ 0 := fun h0 => hne (by rw [hτ, h0, neg_zero])
    have hd : a - b ≠ 0 := by
      intro h0
      have hab : a = b := by linarith
      rw [hab] at h3
      exact hσ (by linarith)
    have hq : cos t ^ 2 + cos t / 3 - 1 / 4 = 0 := by
      have h0 : (a - b) * (cos t ^ 2 + cos t / 3 - 1 / 4) = 0 := by
        linear_combination h2 - (1 / 3) * h3
      exact (mul_eq_zero.1 h0).resolve_left hd
    have hc2 : cos t ^ 2 ≤ 7 / 12 := by linarith [hct.1]
    have hd2 : (a - b) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (a - b))
        (by linarith : (0 : ℝ) ≤ 1 + (a - b))]
    have h5 : 2 * sin s = (a - b) * cos t := by linarith
    have h4 : 4 * sin s ^ 2 = (a - b) ^ 2 * cos t ^ 2 := by
      linear_combination (2 * sin s + (a - b) * cos t) * h5
    nlinarith [mul_nonneg (sub_nonneg.2 hd2) (sq_nonneg (cos t))]
  rw [hsn] at h2 h3
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hd : a - b ≠ 0 := sub_ne_zero.2 hne
    have e1 : (a - b) * cos t = 0 := by linarith
    have e2 : (a - b) * (cos t ^ 2 - 1 / 4) = 0 := by linarith
    have hc0 : cos t = 0 := (mul_eq_zero.1 e1).resolve_left hd
    rw [hc0] at e2
    norm_num at e2
    exact hd e2
  · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hsn)
    exact ⟨k, by rw [hk]; ring⟩

/-- The two partial derivatives of the map `(θ, a) ↦ core θ + a • field θ` are linearly
independent. -/
theorem eq_zero_of_smul_add_smul_eq_zero {θ a x y : ℝ}
    (h : x • (((-sin θ / 3, cos θ / 3, cos θ) : ℝ × ℝ × ℝ) +
        a • (0, -(2 * cos θ * sin θ), sin θ)) + y • field θ = 0) : x = 0 ∧ y = 0 := by
  simp only [field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hs := sin_sq_add_cos_sq θ
  have hct := abs_le.1 (abs_cos_le_one θ)
  by_cases h0 : sin θ = 0
  · rw [h0] at h1 h2 h3 hs
    have hc0 : cos θ ≠ 0 := fun hc => by rw [hc] at hs; norm_num at hs
    have hxy : x = y := by
      have : (x - y) * cos θ = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_right hc0
      linarith
    subst hxy
    have hx : x * (cos θ / 3 + 3 / 4) = 0 := by linear_combination h2 - x * hs
    have hx0 : x = 0 := (mul_eq_zero.1 hx).resolve_right (by linarith)
    exact ⟨hx0, hx0⟩
  · have hx : x = 0 := by
      have : x * sin θ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right h0
    subst hx
    refine ⟨rfl, ?_⟩
    by_contra hy
    have e1 : y * cos θ = 0 := by linarith
    have hc0 : cos θ = 0 := (mul_eq_zero.1 e1).resolve_left hy
    rw [hc0] at h2
    norm_num at h2
    exact hy h2

/-- The band of half-width `1 / 2` along the core in the direction of `ε` times the field, in
coordinates. -/
def ribbon (ε : ℝ) : Fin 1 → ℝ × ℝ → ℝ × ℝ × ℝ :=
  curveBand (fun _ => core) (fun _ => ε • field) (1 / 2)

/-- The coordinates of a point of the band. -/
theorem ribbon_apply (ε : ℝ) (i : Fin 1) (t s : ℝ) :
    ribbon ε i (t, s) =
      (1 / 2 + cos (2 * π * t) / 3,
        sin (2 * π * t) / 3 + ε * s / 2 * (cos (2 * π * t) ^ 2 - 1 / 4),
        sin (2 * π * t) - ε * s / 2 * cos (2 * π * t)) := by
  simp only [ribbon, curveBand_apply, core, field, Pi.smul_apply, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The first coordinate of a point of the band lies strictly between `0` and `1`. -/
theorem ribbon_fst_mem (ε : ℝ) (i : Fin 1) (p : ℝ × ℝ) : (ribbon ε i p).1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨t, s⟩ := p
  rw [ribbon_apply]
  have hc := abs_le.1 (abs_cos_le_one (2 * π * t))
  constructor <;> simp only <;> linarith

/-- The band along the core in the direction of the field, or of its opposite, is an embedded
annulus of the normed space `ℝ × ℝ × ℝ`. -/
theorem isBandFamily_ribbon {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsBandFamily 𝓘(ℝ, ℝ × ℝ × ℝ) (ribbon ε) := by
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have habs : ∀ a : ℝ, |a| ≤ 1 / 2 → |a * ε| ≤ 1 / 2 := fun a ha => by
    rwa [abs_mul, hε1, mul_one]
  refine isBandFamily_curveBand (ε := 1 / 2) (fun _ => contDiff_core)
    (fun _ => contDiff_field.const_smul ε) (fun _ => periodic_core)
    (fun _ θ => by simp only [periodic_field θ])
    (by norm_num) le_rfl (fun i j s t a b ha hb h => ?_) (fun i t a _ => ?_)
  · have h' : core s + (a * ε) • field s = core t + (b * ε) • field t := by
      rw [mul_smul, mul_smul]
      exact h
    obtain ⟨hab, hk⟩ := eq_of_core_add_smul_field (habs a ha) (habs b hb) h'
    exact ⟨Subsingleton.elim i j, mul_right_cancel₀ hε0 hab, hk⟩
  · have hd : deriv (fun y => ε • field y) t =
        ε • ((0, -(2 * cos t * sin t), sin t) : ℝ × ℝ × ℝ) :=
      ((hasDerivAt_field t).const_smul ε).deriv
    rw [(hasDerivAt_core t).deriv, hd, LinearIndependent.pair_iff]
    intro x y hxy
    have h2 : x • (((-sin t / 3, cos t / 3, cos t) : ℝ × ℝ × ℝ) +
        (a * ε) • (0, -(2 * cos t * sin t), sin t)) + (y * ε) • field t = 0 := by
      rw [mul_smul, mul_smul]
      exact hxy
    obtain ⟨hx, hy⟩ := eq_zero_of_smul_add_smul_eq_zero h2
    exact ⟨hx, (mul_eq_zero.1 hy).resolve_right hε0⟩

/-- The set swept out by the band in coordinates: the points at distance at most `1 / 2` from
the core along the field.  The band in the direction of the opposite field sweeps out the same
set. -/
theorem bandSet_ribbon {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    bandSet (ribbon ε) = {x | ∃ θ a : ℝ, |a| ≤ 1 / 2 ∧ core θ + a • field θ = x} := by
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [ribbon, bandSet_curveBand _ _ (by norm_num)]
  ext x
  constructor
  · rintro ⟨-, θ, a, ha, rfl⟩
    exact ⟨θ, a * ε, by rwa [abs_mul, hε1, mul_one], by rw [mul_smul]; rfl⟩
  · rintro ⟨θ, a, ha, rfl⟩
    refine ⟨0, θ, a * ε, by rwa [abs_mul, hε1, mul_one], ?_⟩
    simp only [Pi.smul_apply, smul_smul, mul_assoc, hεε, mul_one]

/-! ### The band in the thickened strip -/

open Bigon

/-- A family of bands of `ℝ × ℝ × ℝ` whose first coordinate stays strictly between `0` and `1`
is, read in the coordinates of the thickened strip, a family of bands of the thickened strip. -/
theorem isBandFamily_stripPt {n : ℕ} {g : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : IsBandFamily 𝓘(ℝ, ℝ × ℝ × ℝ) g) (hmem : ∀ i p, (g i p).1 ∈ Ioo (0 : ℝ) 1) :
    IsBandFamily (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (fun i p => stripPt (g i p).1 (g i p).2.1 (g i p).2.2) := by
  obtain ⟨hsm, hper, hder, hemb, -⟩ := hg
  have hco : ∀ i p, coords (stripPt (g i p).1 (g i p).2.1 (g i p).2.2) = g i p := fun i p =>
    coords_stripPt (Ioo_subset_Icc_self (hmem i p)) _ _
  have hsmooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => stripPt (g i p).1 (g i p).2.1 (g i p).2.2) := fun i => by
    have hc : ContDiff ℝ ∞ (g i) := contMDiff_iff_contDiff.1 (hsm i)
    rw [← contMDiffOn_univ]
    exact contMDiffOn_stripPt (contDiff_fst.comp hc).contDiffOn
      (contDiff_fst.comp (contDiff_snd.comp hc)).contDiffOn
      (contDiff_snd.comp (contDiff_snd.comp hc)).contDiffOn
      fun q _ => Ioo_subset_Icc_self (hmem i q)
  refine ⟨hsmooth, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun i s t _ => ?_⟩
  · simp only [hper i s t]
  · have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (fun p => stripPt (g i p).1 (g i p).2.1 (g i p).2.2) (s, t) :=
      (hsmooth i).mdifferentiableAt (by simp)
    rw [← mfderivWithin_univ, injective_mfderivWithin_iff_coords hmd.mdifferentiableWithinAt
      (uniqueMDiffWithinAt_univ _), funext (hco i), fderivWithin_univ]
    have := hder i s t ht
    rwa [mfderiv_eq_fderiv] at this
  · exact hemb i j s t s' t' ht ht' (by rw [← hco i, ← hco j]; exact congrArg coords h)
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have h := (mem_boundary_iff_coords_fst _).1 hb
    rw [hco] at h
    rcases h with h | h
    · exact (hmem i (s, t)).1.ne' h
    · exact (hmem i (s, t)).2.ne h

/-- The band in the thickened strip `([0, 1] × ℝ) × ℝ` along the core in the direction of `ε`
times the field. -/
def band (ε : ℝ) : Fin 1 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ := fun i p =>
  stripPt (ribbon ε i p).1 (ribbon ε i p).2.1 (ribbon ε i p).2.2

/-- The coordinates of a point of the band in the thickened strip. -/
theorem coords_band (ε : ℝ) (i : Fin 1) (p : ℝ × ℝ) : coords (band ε i p) = ribbon ε i p :=
  coords_stripPt (Ioo_subset_Icc_self (ribbon_fst_mem ε i p)) _ _

/-- The first coordinate of a point of the band. -/
theorem band_fst_fst (ε : ℝ) (i : Fin 1) (t s : ℝ) :
    ((band ε i (t, s)).1.1 : ℝ) = 1 / 2 + cos (2 * π * t) / 3 := by
  have h := congrArg Prod.fst (coords_band ε i (t, s))
  rw [ribbon_apply] at h
  exact h

/-- The second coordinate of a point of the band. -/
theorem band_fst_snd (ε : ℝ) (i : Fin 1) (t s : ℝ) :
    (band ε i (t, s)).1.2 =
      sin (2 * π * t) / 3 + ε * s / 2 * (cos (2 * π * t) ^ 2 - 1 / 4) := by
  have h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (coords_band ε i (t, s))
  rw [ribbon_apply] at h
  exact h

/-- The height of a point of the band. -/
theorem band_snd (ε : ℝ) (i : Fin 1) (t s : ℝ) :
    (band ε i (t, s)).2 = sin (2 * π * t) - ε * s / 2 * cos (2 * π * t) := by
  have h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (coords_band ε i (t, s))
  rw [ribbon_apply] at h
  exact h

/-- The band along the core in the direction of the field, or of its opposite, is an embedded
annulus of the thickened strip. -/
theorem isBandFamily_band {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsBandFamily (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (band ε) :=
  isBandFamily_stripPt (isBandFamily_ribbon hε) (ribbon_fst_mem ε)

/-- The points of the band in the thickened strip: those whose coordinates are at distance at
most `1 / 2` from the core along the field.  The band in the direction of the opposite field has
the same points. -/
theorem mem_bandSet_band {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ bandSet (band ε) ↔ ∃ θ a : ℝ, |a| ≤ 1 / 2 ∧ core θ + a • field θ = coords q := by
  have h : q ∈ bandSet (band ε) ↔ coords q ∈ bandSet (ribbon ε) := by
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (coords_band ε i (s, t)).symm⟩
    · rintro ⟨i, s, t, ht, h⟩
      exact ⟨i, s, t, ht, coords_injective ((coords_band ε i (s, t)).trans h)⟩
  rw [h, bandSet_ribbon hε]
  rfl

/-- The band turned over has the same points. -/
theorem bandSet_band {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : bandSet (band ε) = bandSet (band 1) := by
  ext q
  rw [mem_bandSet_band hε, mem_bandSet_band (Or.inl rfl)]

/-- The band as a stated tangle of the strip; it has no ends. -/
def tangle : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
  linkTangle (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ
    (isBandFamily_band (Or.inl rfl))

/-- The points of the tangle are those of the band. -/
theorem tangle_fst : tangle.1.1 = bandSet (band 1) :=
  rfl

/-! ### The band is vertically transverse to each of the two lines

The line of the sign `δ` is the vertical line `x = 1 / 2 - δ / 6`: the line `x = 1 / 3` for
`δ = 1` and the line `x = 2 / 3` for `δ = -1`. -/

/-- A point of the band over the line of the sign `δ` has `cos θ = -δ / 2`. -/
theorem cos_of_band_mem_vLine {ε δ : ℝ} {i : Fin 1} {t s : ℝ}
    (h : (band ε i (t, s)).1 ∈ vLine (1 / 2 - δ / 6)) : cos (2 * π * t) = -δ / 2 := by
  have h1 : ((band ε i (t, s)).1.1 : ℝ) = 1 / 2 - δ / 6 := h
  rw [band_fst_fst] at h1
  linarith

/-- The band in the direction of `δ` times the field crosses the line of the sign `δ` vertically
and transversally, upwards. -/
theorem isVerticalCrossing_band {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {i : Fin 1} {p : ℝ × ℝ}
    (h : (band δ i p).1 ∈ vLine (1 / 2 - δ / 6)) :
    IsVerticalCrossing ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (vLine (1 / 2 - δ / 6)) (band δ i) p := by
  obtain ⟨t, s⟩ := p
  have hc := cos_of_band_mem_vLine h
  have hδδ : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hc2 : cos (2 * π * t) ^ 2 - 1 / 4 = 0 := by
    rw [hc]
    linear_combination (1 / 4) * hδδ
  refine ⟨fun s' _ => ?_, fun s₁ _ s₂ _ h12 => ?_, ?_⟩
  · refine Prod.ext (Subtype.ext ?_) ?_
    · rw [band_fst_fst, band_fst_fst]
    · rw [band_fst_snd, band_fst_snd, hc2, mul_zero, mul_zero]
  · have e : ∀ x : ℝ, δ * x / 2 * (-δ / 2) = -(x / 4) := fun x => by
      linear_combination (-x / 4) * hδδ
    show (band δ i (t, s₁)).2 < (band δ i (t, s₂)).2
    rw [band_snd, band_snd, hc, e, e]
    linarith
  · have hu : HasDerivAt (fun t' : ℝ => 2 * π * t') (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hd : HasDerivAt (fun t' : ℝ => 1 / 2 + cos (2 * π * t') / 3)
        (-sin (2 * π * t) * (2 * π) / 3) t := (hu.cos.div_const 3).const_add (1 / 2)
    have hfun : (fun t' : ℝ => ((band δ i (t', s)).1.1 : ℝ)) =
        fun t' => 1 / 2 + cos (2 * π * t') / 3 := funext fun t' => band_fst_fst δ i t' s
    have hsin : sin (2 * π * t) ≠ 0 := by
      intro h0
      have hs := sin_sq_add_cos_sq (2 * π * t)
      rw [h0] at hs
      linarith
    refine isTransverseAtB_vLine (γ := fun t' => (band δ i (t', s)).1) _ ?_ (hfun ▸ hd)
    have hpi : (0 : ℝ) < 2 * π := by positivity
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hsin) hpi.ne') (by norm_num)

/-- Two points of the band over the line of the sign `δ` with the same height are equal: the band
crosses the line in two vertical segments, one above the other. -/
theorem eq_of_mem_bandSet_of_mem_vLine {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    {p q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hp : p ∈ bandSet (band 1)) (hq : q ∈ bandSet (band 1))
    (hpc : p.1 ∈ vLine (1 / 2 - δ / 6)) (hqc : q.1 ∈ vLine (1 / 2 - δ / 6)) (h : p.2 = q.2) :
    p = q := by
  have hδδ : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  obtain ⟨θ, a, ha, hθ⟩ := (mem_bandSet_band (Or.inl rfl) p).1 hp
  obtain ⟨θ', a', ha', hθ'⟩ := (mem_bandSet_band (Or.inl rfl) q).1 hq
  simp only [core, field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, coords, Prod.mk.injEq]
    at hθ hθ'
  obtain ⟨h1, h2, h3⟩ := hθ
  obtain ⟨h1', h2', h3'⟩ := hθ'
  have hpx : (p.1.1 : ℝ) = 1 / 2 - δ / 6 := hpc
  have hqx : (q.1.1 : ℝ) = 1 / 2 - δ / 6 := hqc
  have hc : cos θ = -δ / 2 := by linarith
  have hc' : cos θ' = -δ / 2 := by linarith
  have hs := sin_sq_add_cos_sq θ
  have hs' := sin_sq_add_cos_sq θ'
  rw [hc] at hs h2 h3
  rw [hc'] at hs' h2' h3'
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 ha'
  have hsq : sin θ ^ 2 = 3 / 4 := by linear_combination hs - (1 / 4) * hδδ
  have hsq' : sin θ' ^ 2 = 3 / 4 := by linear_combination hs' - (1 / 4) * hδδ
  have hsn : sin θ = sin θ' := by
    by_contra hne
    have hsum : sin θ + sin θ' = 0 := by
      have h0 : (sin θ - sin θ') * (sin θ + sin θ') = 0 := by linear_combination hsq - hsq'
      exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
    have h5 : 2 * sin θ = (a' - a) * δ / 2 := by linarith
    have h6 : 4 * sin θ ^ 2 = (a' - a) ^ 2 / 4 := by
      linear_combination (2 * sin θ + (a' - a) * δ / 2) * h5 + ((a' - a) ^ 2 / 4) * hδδ
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (a' - a))
      (by linarith : (0 : ℝ) ≤ 1 + (a' - a))]
  have hq0 : (-δ / 2) ^ 2 - 1 / 4 = 0 := by linear_combination (1 / 4) * hδδ
  rw [hq0, mul_zero, add_zero] at h2 h2'
  refine Prod.ext (Prod.ext (Subtype.ext (hpx.trans hqx.symm)) ?_) h
  rw [← h2, ← h2', hsn]

/-- **The band is vertically transverse to each of the two lines.**  Over the line `x = 1 / 3`,
of the sign `1`, its own parametrisation runs upwards through the two vertical segments; over the
line `x = 2 / 3`, of the sign `-1`, the parametrisation with the opposite field does. -/
theorem isVerticallyTransverse_vLine {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    tangle.IsVerticallyTransverse (vLine (1 / 2 - δ / 6)) := by
  refine ⟨1, 0, band δ, fun j => j.elim0, fun j => j.elim0,
    isTangleParam_of_isBandFamily (isBandFamily_band hδ) _, ?_, fun i p _ h => ?_,
    fun j => j.elim0, fun p hp q hq hpc hqc hpq => ?_⟩
  · refine Prod.ext ?_ (funext fun l => (bandEnds_fin_zero _ _ l).symm)
    rw [bandSystemSet_fin_zero_right, bandSet_band hδ]
    rfl
  · exact isVerticalCrossing_band hδ h
  · exact eq_of_mem_bandSet_of_mem_vLine hδ hp hq hpc hqc hpq

/-- **The band is vertically transverse to each cut of the three strips.** -/
theorem isVerticallyTransverse_cut (f : Fin 3) {x : Icc (0 : ℝ) 1 × ℝ}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hf : stripThird f x ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    tangle.IsVerticallyTransverse (stripThird f ''
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x) := by
  rcases stripThird_image_connectedComponentIn f hx hf with h | h
  · rw [h]
    have h1 := isVerticallyTransverse_vLine (δ := 1) (Or.inl rfl)
    rwa [show (1 / 2 - 1 / 6 : ℝ) = 1 / 3 by norm_num] at h1
  · rw [h]
    have h1 := isVerticallyTransverse_vLine (δ := -1) (Or.inr rfl)
    rwa [show (1 / 2 - -1 / 6 : ℝ) = 2 / 3 by norm_num] at h1

/-! ### The band is not vertically transverse to the two lines at once -/

/-- The point of the edge `s = δ` of the band over the line of the sign `δ` is the highest point
of the band over its point of the strip. -/
theorem snd_le_of_mem_bandSet {δ t : ℝ} (hδ : δ = 1 ∨ δ = -1) (ht : cos (2 * π * t) = -δ / 2)
    {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : q ∈ bandSet (band 1))
    (h : q.1 = (band 1 0 (t, δ)).1) : q.2 ≤ (band 1 0 (t, δ)).2 := by
  have hδδ : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  obtain ⟨θ, a, ha, hθ⟩ := (mem_bandSet_band (Or.inl rfl) q).1 hq
  simp only [core, field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, coords, Prod.mk.injEq]
    at hθ
  obtain ⟨h1, h2, h3⟩ := hθ
  have hx : (q.1.1 : ℝ) = 1 / 2 + cos (2 * π * t) / 3 :=
    (congrArg (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) h).trans (band_fst_fst 1 0 t δ)
  have hy : q.1.2 = sin (2 * π * t) / 3 + 1 * δ / 2 * (cos (2 * π * t) ^ 2 - 1 / 4) :=
    (congrArg Prod.snd h).trans (band_fst_snd 1 0 t δ)
  have hc : cos θ = -δ / 2 := by linarith
  have hq0 : (-δ / 2) ^ 2 - 1 / 4 = 0 := by linear_combination (1 / 4) * hδδ
  rw [hc, hq0] at h2
  rw [ht, hq0] at hy
  have hsin : sin θ = sin (2 * π * t) := by linarith
  rw [band_snd, ht, ← h3, hc, hsin]
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  rcases hδ with rfl | rfl <;> linarith

/-- No parametrisation of the band runs upwards through a vertical segment over the line of the
sign `δ` that starts at the highest point of the band over its point of the strip. -/
theorem false_of_isVerticalCrossing_top {n : ℕ}
    {cl : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hset : bandSet cl = bandSet (band 1))
    {δ t : ℝ} (hδ : δ = 1 ∨ δ = -1) (ht : cos (2 * π * t) = -δ / 2) {j : Fin n} {u : ℝ}
    (hpt : cl j (u, -1) = band 1 0 (t, δ))
    (hcross : IsVerticalCrossing ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (vLine (1 / 2 - δ / 6)) (cl j)
      (u, -1)) : False := by
  obtain ⟨hv, hmono, -⟩ := hcross
  have h1 : (cl j (u, 1)).1 = (band 1 0 (t, δ)).1 := by
    rw [hv 1 (by norm_num), hpt]
  have h2 : (cl j (u, -1)).2 < (cl j (u, 1)).2 :=
    hmono (by norm_num) (by norm_num) (by norm_num)
  have hq : cl j (u, 1) ∈ bandSet (band 1) := by
    rw [← hset]
    exact ⟨j, u, 1, by norm_num, rfl⟩
  have h3 := snd_le_of_mem_bandSet hδ ht hq h1
  rw [hpt] at h2
  exact absurd h3 (not_le.2 h2)

/-- **The band is not vertically transverse to the two lines at once.**  A parametrisation of
the band has the same two edges as its own parametrisation, and the highest point of a vertical
segment over the line `x = 1 / 3` and that of a vertical segment over the line `x = 2 / 3` lie
on different edges. -/
theorem not_isJointlyVerticallyTransverse :
    ¬ tangle.IsJointlyVerticallyTransverse ![vLine (1 / 3), vLine (2 / 3)] := by
  rintro ⟨n, m, cl, a, σ, hpar, hT, hk⟩
  have hb := isBandFamily_band (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  have hT1 : bandSet (band 1) = bandSystemSet cl a := congrArg Prod.fst hT
  obtain rfl : m = 0 := by
    by_contra hm
    have j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
    have hmem : a j (0, 0) ∈ bandSet (band 1) := by
      rw [hT1]
      exact Or.inr (mem_iUnion.2 ⟨j, (0, 0), h00, rfl⟩)
    obtain ⟨i, s, t, ht, hst⟩ := hmem
    have hint := hb.2.2.2.2 i s t ht
    rw [hst] at hint
    exact ((((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      hint ((hpar.1.2.2.2.2.1 j (0, 0) h00).2 (Or.inl rfl))
  have hset : bandSet cl = bandSet (band 1) := by
    rw [hT1, bandSystemSet_fin_zero_right]
  have hcl : IsBandFamily (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) cl := hpar.1.1
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv (C := Skein.band (band 1)) (D := Skein.band cl)
    hb.isConnected_band (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band
    hcl.isConnected_band (fun i => (hcl.isCompact_band i).isClosed) hcl.pairwise_disjoint_band
    (by rw [← bandSet_eq_iUnion, ← bandSet_eq_iUnion, hset])
  have hr : range (hb.annulus 0) = range (hcl.annulus (e 0)) := by
    rw [hb.range_annulus, hcl.range_annulus]
    exact he 0
  obtain ⟨h, hh⟩ := AnnulusCore.exists_transition (hb.annulus 0) (hcl.annulus (e 0))
    (hcl.annulus_injective (e 0)) hr.le
  obtain ⟨h', hh'⟩ := AnnulusCore.exists_transition (hcl.annulus (e 0)) (hb.annulus 0)
    (hb.annulus_injective 0) hr.ge
  have h₁ : ∀ x, h' (h x) = x := fun x => hb.annulus_injective 0 (by rw [hh', hh])
  have h₂ : ∀ x, h (h' x) = x := fun x => hcl.annulus_injective (e 0) (by rw [hh, hh'])
  obtain ⟨τ, d, θp, θm, hτ, -, -, -, -, -, hp, hm⟩ := AnnulusCore.exists_boundary_lifts h₁ h₂
  have h1mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm1mem : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hcos₁ : cos (2 * π * (1 / 3)) = -1 / 2 := by
    rw [show 2 * π * (1 / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hcos₂ : cos (2 * π * (1 / 6)) = -(-1) / 2 := by
    rw [show 2 * π * (1 / 6) = π / 3 by ring, Real.cos_pi_div_three]
    norm_num
  rcases hτ with rfl | rfl
  · have hpt : cl (e 0) (θm (1 / 6), -1) = band 1 0 (1 / 6, -1) := by
      have := hh (AnnulusCore.point (1 / 6, -1))
      rw [hm, AnnulusCore.point_of_mem _ hm1mem, AnnulusCore.point_of_mem _ hm1mem,
        hcl.annulus_exp, hb.annulus_exp] at this
      exact this
    have hmem : (cl (e 0) (θm (1 / 6), -1)).1 ∈ vLine (2 / 3) := by
      rw [hpt]
      show ((band 1 0 (1 / 6, -1)).1.1 : ℝ) = 2 / 3
      rw [band_fst_fst, hcos₂]
      norm_num
    have hcross := (hk 1).1 (e 0) (θm (1 / 6), -1) hm1mem hmem
    refine false_of_isVerticalCrossing_top hset (Or.inr rfl) hcos₂ hpt ?_
    rw [show (1 / 2 - -1 / 6 : ℝ) = 2 / 3 by norm_num]
    exact hcross
  · have hpt : cl (e 0) (θp (1 / 3), -1) = band 1 0 (1 / 3, 1) := by
      have := hh (AnnulusCore.point (1 / 3, 1))
      rw [hp, AnnulusCore.point_of_mem _ hm1mem, AnnulusCore.point_of_mem _ h1mem,
        hcl.annulus_exp, hb.annulus_exp] at this
      exact this
    have hmem : (cl (e 0) (θp (1 / 3), -1)).1 ∈ vLine (1 / 3) := by
      rw [hpt]
      show ((band 1 0 (1 / 3, 1)).1.1 : ℝ) = 1 / 3
      rw [band_fst_fst, hcos₁]
      norm_num
    have hcross := (hk 0).1 (e 0) (θp (1 / 3), -1) hm1mem hmem
    refine false_of_isVerticalCrossing_top hset (Or.inl rfl) hcos₁ hpt ?_
    rw [show (1 / 2 - 1 / 6 : ℝ) = 1 / 3 by norm_num]
    exact hcross

/-- **The band is not vertically transverse to all the cuts of the three strips at once.** -/
theorem not_isJointlyVerticallyTransverse_cut :
    ¬ tangle.IsJointlyVerticallyTransverse
      (fun e : {e : Fin 3 × (Icc (0 : ℝ) 1 × ℝ) //
          e.2 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
            stripThird e.1 e.2 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)} =>
        stripThird e.1.1 '' connectedComponentIn
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) e.1.2) := by
  intro h
  refine not_isJointlyVerticallyTransverse (h.of_range_subset ?_)
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · obtain ⟨x, hx, hx', himg⟩ := exists_stripThird_image_eq_vLine (i := 0) (by simp)
    refine ⟨⟨(0, x), hx, hx'⟩, himg.trans ?_⟩
    norm_num
  · obtain ⟨x, hx, hx', himg⟩ := exists_stripThird_image_eq_vLine (i := 1) (by simp)
    refine ⟨⟨(1, x), hx, hx'⟩, himg.trans ?_⟩
    norm_num

/-! ### The part of the band over the middle strip -/

/-- The part of the band over the middle strip `[1 / 3, 2 / 3] × ℝ`, read in the strip by the
map onto the middle third: the set of the points of the middle piece of a lift of the band. -/
def midPiece : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  Prod.map (stripThird 1) id ⁻¹' bandSet (band 1)

/-- The points of the part of the band over the middle strip. -/
theorem mem_midPiece_iff (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ midPiece ↔ ∃ θ a : ℝ, |a| ≤ 1 / 2 ∧ cos θ = (q.1.1 : ℝ) - 1 / 2 ∧
      q.1.2 = sin θ / 3 + a * (cos θ ^ 2 - 1 / 4) ∧ q.2 = sin θ - a * cos θ := by
  have hco : coords (Prod.map (stripThird 1) id q) = (((q.1.1 : ℝ) + 1) / 3, q.1.2, q.2) := by
    simp [coords, stripThird]
  show Prod.map (stripThird 1) id q ∈ bandSet (band 1) ↔ _
  rw [mem_bandSet_band (Or.inl rfl), hco]
  simp only [core, field, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rintro ⟨θ, a, ha, h1, h2, h3⟩
    exact ⟨θ, a, ha, by linarith, by linarith, by linarith⟩
  · rintro ⟨θ, a, ha, h1, h2, h3⟩
    exact ⟨θ, a, ha, by linarith, by linarith, by linarith⟩

/-- The sine of the angle of the point of the upper half of the core over the point `t` of the
middle strip. -/
def rad (t : ℝ) : ℝ :=
  √(1 - (t - 1 / 2) ^ 2)

/-- The square of the sine. -/
theorem rad_sq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : rad t ^ 2 = 1 - (t - 1 / 2) ^ 2 :=
  Real.sq_sqrt (by nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2)])

/-- The sine is larger than `3 / 8`. -/
theorem three_eighths_lt_rad {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 3 / 8 < rad t := by
  have h := rad_sq ht
  have h0 : 0 ≤ rad t := Real.sqrt_nonneg _
  by_contra hle
  rw [not_lt] at hle
  nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2), mul_nonneg h0 (sub_nonneg.2 hle)]

/-- A point of the band over the middle strip with positive second coordinate lies on the upper
half of the band: the sine of its angle is positive. -/
theorem sin_eq_rad {x θ a y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ha : |a| ≤ 1 / 2)
    (hc : cos θ = x - 1 / 2) (hy : y = sin θ / 3 + a * (cos θ ^ 2 - 1 / 4)) (hpos : 0 < y) :
    sin θ = rad x := by
  have hs := sin_sq_add_cos_sq θ
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have hx' := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  have hc2 : cos θ ^ 2 ≤ 1 / 4 := by
    rw [hc]
    nlinarith
  have hsmall : a * (cos θ ^ 2 - 1 / 4) ≤ 1 / 8 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a + 1 / 2)
      (by linarith : (0 : ℝ) ≤ 1 / 4 - cos θ ^ 2), sq_nonneg (cos θ)]
  have hpos' : 0 < sin θ := by
    by_contra hle
    rw [not_lt] at hle
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ sin θ + 3 / 8)
      (by linarith : (0 : ℝ) ≤ -sin θ)]
  rw [rad, ← hc, show 1 - cos θ ^ 2 = sin θ ^ 2 by linarith, Real.sqrt_sq hpos'.le]

/-- The second coordinate of a point of the band over the middle strip is not zero: the two
halves of the band lie on the two sides of the first axis. -/
theorem snd_ne_zero_of_mem_midPiece {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : q ∈ midPiece) :
    q.1.2 ≠ 0 := by
  obtain ⟨θ, a, ha, hc, hy, -⟩ := (mem_midPiece_iff q).1 hq
  intro h0
  have hx := q.1.1.2
  have hs := sin_sq_add_cos_sq θ
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have hx' := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  have hc2 : cos θ ^ 2 ≤ 1 / 4 := by
    rw [hc]
    nlinarith
  have h1 : a * (cos θ ^ 2 - 1 / 4) ≤ 1 / 8 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a + 1 / 2)
      (by linarith : (0 : ℝ) ≤ 1 / 4 - cos θ ^ 2), sq_nonneg (cos θ)]
  have h2 : -(1 / 8) ≤ a * (cos θ ^ 2 - 1 / 4) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - a)
      (by linarith : (0 : ℝ) ≤ 1 / 4 - cos θ ^ 2), sq_nonneg (cos θ)]
  rw [h0] at hy
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 8 - sin θ)
    (by linarith : (0 : ℝ) ≤ sin θ + 3 / 8)]

/-- The upper half of the part of the band over the middle strip, as a rectangle: the first
variable is the first coordinate of the middle strip and the second variable runs across the
band.  Its end `t = 0` is run through upwards and its end `t = 1` downwards. -/
def upper (p : ℝ × ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  stripPt p.1 (rad p.1 / 3 + p.2 / 2 * ((p.1 - 1 / 2) ^ 2 - 1 / 4))
    (rad p.1 - p.2 / 2 * (p.1 - 1 / 2))

/-- The coordinates of a point of the rectangle. -/
theorem coords_upper {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    coords (upper p) = (p.1, rad p.1 / 3 + p.2 / 2 * ((p.1 - 1 / 2) ^ 2 - 1 / 4),
      rad p.1 - p.2 / 2 * (p.1 - 1 / 2)) :=
  coords_stripPt hp _ _

/-- The rectangle lies in the part of the band over the middle strip. -/
theorem upper_mem_midPiece {p : ℝ × ℝ} (hp : p ∈ bandRect) : upper p ∈ midPiece := by
  have hx : p.1 ∈ Icc (0 : ℝ) 1 := hp.1
  have h1 : ((upper p).1.1 : ℝ) = p.1 := congrArg Prod.fst (coords_upper hx)
  have hcos : cos (arccos (p.1 - 1 / 2)) = p.1 - 1 / 2 :=
    Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])
  have hsin : sin (arccos (p.1 - 1 / 2)) = rad p.1 := Real.sin_arccos _
  refine (mem_midPiece_iff _).2 ⟨arccos (p.1 - 1 / 2), p.2 / 2, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [hp.2.1, hp.2.2]
  · rw [hcos, h1]
  · rw [hcos, hsin]
    rfl
  · rw [hcos, hsin]
    rfl

/-- The points of the band over the middle strip with positive second coordinate are those of
the rectangle. -/
theorem mem_image_upper_of_mem_midPiece {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : q ∈ midPiece)
    (hy : 0 < q.1.2) : q ∈ upper '' bandRect := by
  obtain ⟨θ, a, ha, hc, hy', hh⟩ := (mem_midPiece_iff q).1 hq
  have hx := q.1.1.2
  have hsin := sin_eq_rad hx ha hc hy' hy
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  refine ⟨((q.1.1 : ℝ), 2 * a), ⟨hx, by constructor <;> linarith⟩, coords_injective ?_⟩
  rw [coords_upper hx]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show rad (q.1.1 : ℝ) / 3 + 2 * a / 2 * (((q.1.1 : ℝ) - 1 / 2) ^ 2 - 1 / 4) = q.1.2
    rw [hy', hsin, hc]
    ring
  · show rad (q.1.1 : ℝ) - 2 * a / 2 * ((q.1.1 : ℝ) - 1 / 2) = q.2
    rw [hh, hsin, hc]
    ring

/-- The rectangle is smooth on the strip `[0, 1] × ℝ`. -/
theorem contMDiffOn_upper :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ upper
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hrad : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => rad p.1) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    show ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => √(1 - (p.1 - 1 / 2) ^ 2)) _
    refine ContDiffOn.sqrt (ContDiff.contDiffOn (by fun_prop)) fun p hp => ?_
    have := mul_nonneg hp.1.1 (sub_nonneg.2 hp.1.2)
    nlinarith
  refine contMDiffOn_stripPt contDiff_fst.contDiffOn ?_ ?_ fun q hq => hq.1
  · exact (hrad.div_const 3).add (ContDiff.contDiffOn (by fun_prop))
  · exact hrad.sub (ContDiff.contDiffOn (by fun_prop))

/-- The rectangle is embedded. -/
theorem injOn_upper : InjOn upper bandRect := by
  intro p hp p' hp' h
  have h1 := congrArg coords h
  rw [coords_upper hp.1, coords_upper hp'.1] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨e1, e2, e3⟩ := h1
  refine Prod.ext e1 ?_
  rw [← e1] at e2 e3
  by_contra hne
  have hd : p.2 - p'.2 ≠ 0 := sub_ne_zero.2 hne
  have e4 : (p.2 - p'.2) * (p.1 - 1 / 2) = 0 := by linarith
  have e5 : (p.2 - p'.2) * ((p.1 - 1 / 2) ^ 2 - 1 / 4) = 0 := by linarith
  have hc0 : p.1 - 1 / 2 = 0 := (mul_eq_zero.1 e4).resolve_left hd
  rw [hc0] at e5
  norm_num at e5
  exact hd e5

/-- The rectangle meets the boundary of the thickened strip in its two ends. -/
theorem upper_mem_boundary_iff {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    upper p ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ↔
      p.1 = 0 ∨ p.1 = 1 := by
  rw [mem_boundary_iff_coords_fst, coords_upper hp]

/-- The differential of the rectangle is injective. -/
theorem injective_mfderivWithin_upper {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) upper bandRect p) := by
  obtain ⟨t₀, s₀⟩ := p
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := hp.1
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) upper
      (Icc (0 : ℝ) 1 ×ˢ univ) (t₀, s₀) :=
    (contMDiffOn_upper (t₀, s₀) ⟨ht₀, mem_univ _⟩).mdifferentiableWithinAt (by simp)
  rw [mfderivWithin_subset
    (show bandRect ⊆ Icc (0 : ℝ) 1 ×ˢ univ from fun q hq => ⟨hq.1, mem_univ _⟩)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_bandRect _ hp)) hmd]
  have hne : 1 - (t₀ - 1 / 2) ^ 2 ≠ 0 := by
    nlinarith [mul_nonneg ht₀.1 (sub_nonneg.2 ht₀.2)]
  have hrad : DifferentiableAt ℝ rad t₀ := DifferentiableAt.sqrt (by fun_prop) hne
  have hYd : DifferentiableAt ℝ
      (fun t : ℝ => rad t / 3 + s₀ / 2 * ((t - 1 / 2) ^ 2 - 1 / 4)) t₀ :=
    (hrad.div_const 3).add (by fun_prop)
  have hZd : DifferentiableAt ℝ (fun t : ℝ => rad t - s₀ / 2 * (t - 1 / 2)) t₀ :=
    hrad.sub (by fun_prop)
  have hv : HasDerivWithinAt (fun t => coords (upper (t, s₀)))
      ((1 : ℝ), deriv (fun t : ℝ => rad t / 3 + s₀ / 2 * ((t - 1 / 2) ^ 2 - 1 / 4)) t₀,
        deriv (fun t : ℝ => rad t - s₀ / 2 * (t - 1 / 2)) t₀) (Icc (0 : ℝ) 1) t₀ := by
    have h := ((hasDerivAt_id' t₀).prodMk
      (hYd.hasDerivAt.prodMk hZd.hasDerivAt)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    exact h.congr (fun t ht => coords_upper (p := (t, s₀)) ht) (coords_upper (p := (t₀, s₀)) ht₀)
  have hw : HasDerivAt (fun s => coords (upper (t₀, s)))
      ((0 : ℝ), 1 / 2 * ((t₀ - 1 / 2) ^ 2 - 1 / 4), -(1 / 2 * (t₀ - 1 / 2))) s₀ := by
    have hfun : (fun s => coords (upper (t₀, s))) = fun s : ℝ =>
        (t₀, rad t₀ / 3 + s / 2 * ((t₀ - 1 / 2) ^ 2 - 1 / 4), rad t₀ - s / 2 * (t₀ - 1 / 2)) :=
      funext fun s => coords_upper (p := (t₀, s)) ht₀
    rw [hfun]
    have hs : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) s₀ := (hasDerivAt_id' s₀).div_const 2
    exact (hasDerivAt_const s₀ t₀).prodMk
      (((hs.mul_const _).const_add _).prodMk ((hs.mul_const _).const_sub _))
  rw [injective_mfderivWithin_iff_of_hasDerivWithinAt ht₀ hmd hv hw]
  intro x y hxy
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero] at hxy
  obtain ⟨h1, h2, h3⟩ := hxy
  have hx : x = 0 := by linarith
  subst hx
  refine ⟨rfl, ?_⟩
  by_contra hy
  have e4 : y * (t₀ - 1 / 2) = 0 := by linarith
  have e5 : y * ((t₀ - 1 / 2) ^ 2 - 1 / 4) = 0 := by linarith
  have hc0 : t₀ - 1 / 2 = 0 := (mul_eq_zero.1 e4).resolve_left hy
  rw [hc0] at e5
  norm_num at e5
  exact hy e5

/-- The corners `(0, 1)` and `(1, -1)` of the rectangle, which lie on different long edges, are
the highest points of the band over their points of the middle strip: the end `t = 0` of the
rectangle is run through upwards and the end `t = 1` downwards. -/
theorem snd_le_of_mem_midPiece {x₀ : ℝ} (hx₀ : x₀ = 0 ∨ x₀ = 1)
    {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : q ∈ midPiece)
    (h : q.1 = (upper (x₀, 1 - 2 * x₀)).1) : q.2 ≤ (upper (x₀, 1 - 2 * x₀)).2 := by
  have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 := by rcases hx₀ with rfl | rfl <;> simp
  obtain ⟨θ, a, ha, hc, hy, hh⟩ := (mem_midPiece_iff q).1 hq
  have hco := coords_upper (p := (x₀, 1 - 2 * x₀)) hx₀'
  have hqx : (q.1.1 : ℝ) = x₀ :=
    (congrArg (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) h).trans (congrArg Prod.fst hco)
  have hqy : q.1.2 = rad x₀ / 3 + (1 - 2 * x₀) / 2 * ((x₀ - 1 / 2) ^ 2 - 1 / 4) :=
    congrArg Prod.snd h
  have hK : (x₀ - 1 / 2) ^ 2 - 1 / 4 = 0 := by rcases hx₀ with rfl | rfl <;> norm_num
  rw [hK, mul_zero, add_zero] at hqy
  have hpos : 0 < q.1.2 := by
    rw [hqy]
    linarith [three_eighths_lt_rad hx₀']
  have hsin := sin_eq_rad q.1.1.2 ha hc hy hpos
  rw [hqx] at hsin hc
  show q.2 ≤ rad x₀ - (1 - 2 * x₀) / 2 * (x₀ - 1 / 2)
  rw [hh, hsin, hc]
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  rcases hx₀ with rfl | rfl <;> linarith

/-! ### The band has no lift -/

/-- **The band has no lift to the three strips.**  The middle piece of a lift would be a stated
tangle whose points are those of the band over the middle strip.  The upper half of this set is
a rectangle whose end over the line `x = 1 / 3` is run through upwards and whose end over the
line `x = 2 / 3` is run through downwards, so the highest points of its two ends lie on different
long edges.  In a parametrisation of a tangle both ends of a rectangle are run through upwards,
so the highest points of the two ends lie on one long edge; and two parametrisations of one
embedded rectangle have the same long edges. -/
theorem lifts_eq_empty : IsTriangularDecomposition.lifts stripThird tangle = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro T₀ hT₀
  obtain ⟨n, m, cl, a, σ, hpar, hB, -⟩ := (T₀ 1).2
  have hset : bandSystemSet cl a = midPiece := by
    rw [← hB, hT₀.1 1, tangle_fst]
    rfl
  have hmemR : ∀ x₀ : ℝ, x₀ = 0 ∨ x₀ = 1 → ((x₀, 1 - 2 * x₀) : ℝ × ℝ) ∈ bandRect := by
    rintro x₀ (rfl | rfl) <;> exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hcorner : ∀ x₀ : ℝ, x₀ = 0 ∨ x₀ = 1 →
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, a j (t, 1) = upper (x₀, 1 - 2 * x₀) := by
    intro x₀ hx₀
    refine hpar.exists_corner_of_mem_boundary ?_
      ((upper_mem_boundary_iff (hmemR x₀ hx₀).1).2 hx₀) fun q hq h => ?_
    · rw [hset]
      exact upper_mem_midPiece (hmemR x₀ hx₀)
    · rw [hset] at hq
      exact snd_le_of_mem_midPiece hx₀ hq h
  obtain ⟨j, t₀, ht₀, e₀⟩ := hcorner 0 (Or.inl rfl)
  obtain ⟨j', t₁, ht₁, e₁⟩ := hcorner 1 (Or.inr rfl)
  rw [show (1 - 2 * 0 : ℝ) = 1 by norm_num] at e₀
  rw [show (1 - 2 * 1 : ℝ) = -1 by norm_num] at e₁
  have h01 : ((0, 1) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, le_rfl⟩
  have h1m : ((1, -1) : ℝ × ℝ) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, le_rfl, by norm_num⟩
  have hmem1 : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 1) : ℝ × ℝ) ∈ bandRect := fun t ht =>
    ⟨ht, by norm_num, le_rfl⟩
  have hUs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ upper bandRect :=
    contMDiffOn_upper.mono fun q hq => ⟨hq.1, mem_univ _⟩
  have hU : IsPreconnected (upper '' bandRect) :=
    convex_bandRect.isPreconnected.image _ hUs.continuousOn
  -- the upper half of the band over the middle strip is one rectangle of the lift
  have hsubU : upper '' bandRect ⊆ a j '' bandRect := by
    refine hpar.subset_image_bandRect_of_isPreconnected hU ?_
      ⟨upper (0, 1), ⟨_, h01, rfl⟩, ⟨(t₀, 1), hmem1 t₀ ht₀, e₀⟩⟩
    rw [hset]
    rintro _ ⟨p, hp, rfl⟩
    exact upper_mem_midPiece hp
  obtain ⟨p₁, hp₁, hpe⟩ := hsubU ⟨(1, -1), h1m, rfl⟩
  obtain rfl : j' = j :=
    (hpar.1.2.2.2.1 j' j (t₁, 1) (hmem1 t₁ ht₁) p₁ hp₁ (e₁.trans hpe.symm)).1
  have hpiece : ∀ p ∈ bandRect, a j' p ∈ midPiece := fun p hp => by
    rw [← hset]
    exact Or.inr (mem_iUnion.2 ⟨j', p, hp, rfl⟩)
  have hφ : ContinuousOn (fun p => (a j' p).1.2) bandRect :=
    (continuous_snd.comp continuous_fst).comp_continuousOn (hpar.1.2.1 j').continuousOn
  have hpos : ∀ p ∈ bandRect, 0 < (a j' p).1.2 := by
    intro p hp
    by_contra hle
    rw [not_lt] at hle
    have h0 : 0 < (a j' (t₀, 1)).1.2 := by
      rw [e₀]
      have hr := three_eighths_lt_rad (t := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
      have he : (upper (0, 1)).1.2 = rad 0 / 3 := by
        show rad 0 / 3 + 1 / 2 * (((0 : ℝ) - 1 / 2) ^ 2 - 1 / 4) = rad 0 / 3
        norm_num
      rw [he]
      linarith
    obtain ⟨p₀, hp₀, hz⟩ := convex_bandRect.isPreconnected.intermediate_value hp
      (hmem1 t₀ ht₀) hφ ⟨hle, h0.le⟩
    exact snd_ne_zero_of_mem_midPiece (hpiece p₀ hp₀) hz
  have hsub' : a j' '' bandRect ⊆ upper '' bandRect := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_upper_of_mem_midPiece (hpiece p hp) (hpos p hp)
  exact false_of_edge_of_opposite_corners (f := upper) (f' := a j')
    (B := (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ))
    hUs (hpar.1.2.1 j') injOn_upper
    (fun p hp p' hp' h => (hpar.1.2.2.2.1 j' j' p hp p' hp' h).2)
    (Subset.antisymm hsubU hsub') (fun p hp => injective_mfderivWithin_upper hp)
    (hpar.1.2.2.1 j') (fun p hp => upper_mem_boundary_iff hp.1) (hpar.1.2.2.2.2.1 j')
    ht₀ ht₁ e₀ e₁

/-- **Vertical transversality to each cut does not give a lift.**  There are a family of maps
that cut the strip into three strips and a stated tangle of the strip, a closed band, such that
the tangle is vertically transverse to each cut of the family, is not vertically transverse to
all the cuts at once, and has no lift to the pieces. -/
theorem exists_forall_cut_isVerticallyTransverse_and_lifts_eq_empty :
    ∃ (χ : Fin 3 → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ)
      (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)),
      IsCutFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) χ ∧
      (∀ f, ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
        χ f x ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
        T.IsVerticallyTransverse (χ f ''
          connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x)) ∧
      ¬ T.IsJointlyVerticallyTransverse
        (fun e : {e : Fin 3 × (Icc (0 : ℝ) 1 × ℝ) //
            e.2 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
              χ e.1 e.2 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)} =>
          χ e.1.1 '' connectedComponentIn
            (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) e.1.2) ∧
      IsTriangularDecomposition.lifts χ T = ∅ :=
  ⟨stripThird, tangle, isCutFamily_stripThird,
    fun f _ hx hf => isVerticallyTransverse_cut f hx hf, not_isJointlyVerticallyTransverse_cut,
    lifts_eq_empty⟩

end Skein.TurnedBand
