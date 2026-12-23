/-
A box model of the collar of a germ whose transversals through a ball stand over a picture.
-/
import Canon.Lemmas.Skein.BigonRules.CollarPt
import Canon.Lemmas.Skein.BigonRules.Picture

/-!
# Pictures in the box of a germ of a tangle of the strip

Let `φ` be a chart of the thickened strip, and let the transversals through the ball of `φ` of
a germ of a tangle of the strip be the segments `t ↦ φ (x + (l e t) • ν x)` over the points `x`
of a set `P` of the standard cube (standing segments for the ribbons of a crossing, radial ones
for a flat annulus).  The collar of the germ at the time `1` moves the
ends of the arcs, which stay near the walls, and squeezes the rest of the germ onto the middle
third of the strip (`Skein.Bigon.collarPt`), where the map to the box is a diffeomorphism.  So
a box model of the collar is, inside the image of the cube under the chart
`Skein.Bigon.boxChart φ` of the box, the image of `P`, and its framing vectors are the images
of the vectors `(l e) • ν x`.

## Main results

* `Skein.Bigon.exists_end_margin`: near their ends the cores of the arcs of a germ stay near
  the walls.
* `Skein.Bigon.exists_core_of_mem_framing`: the framed points of a box model of the collar in
  the middle slab of the box are the images of the squeezed points of the cores of the germ.
* `Skein.Bigon.mem_framing_iff_of_isBoxModel`: inside the image of the cube, the framed set of
  a box model of the collar of such a germ is exactly the image of `P` with the images of the
  vectors `(l e) • ν x`.
-/

open scoped Manifold ContDiff Topology
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m : ℕ}

/-- **The ends of the arcs stay near the walls.**  Near their ends the cores of the arcs of a
germ of a tangle of the strip stay near the walls. -/
theorem exists_end_margin {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (j : Fin m) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) δ,
      |((a j (endAt e' τ, 0)).1.1 : ℝ) - ((a j (endAt e' 0, 0)).1.1 : ℝ)| < ξ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have key : ∀ q : Fin m × Bool, ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Icc (0 : ℝ) 1, τ < δ →
      |((a q.1 (endAt q.2 τ, 0)).1.1 : ℝ) - ((a q.1 (endAt q.2 0, 0)).1.1 : ℝ)| < ξ := by
    rintro ⟨j, e'⟩
    have hc : ContinuousOn (fun τ : ℝ => (coords (a j (endAt e' τ, 0))).1) (Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun τ : ℝ => a j (endAt e' τ, 0)) (Icc (0 : ℝ) 1) := by
        refine (hg.contMDiffOn j).continuousOn.comp (f := fun τ : ℝ => ((endAt e' τ, 0) : ℝ × ℝ))
          ?_ fun τ hτ => ⟨?_, mem_univ _⟩
        · cases e' <;> simp only [endAt, cond_true, cond_false] <;> fun_prop
        · cases e'
          · exact hτ
          · exact ⟨by simp only [endAt, cond_true]; linarith [hτ.2],
              by simp only [endAt, cond_true]; linarith [hτ.1]⟩
      exact continuous_fst.comp_continuousOn (contMDiff_coords.continuous.comp_continuousOn h1)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hc 0 h0) ξ hξ
    refine ⟨δ, hδ, fun τ hτ hτδ => ?_⟩
    have h2 := hδ' hτ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; exact hτδ)
    rwa [Real.dist_eq] at h2
  choose δ hδ hδ' using key
  obtain ⟨ε, hε, hle⟩ := exists_pos_forall_le_of_finite hδ
  refine ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, fun j e' τ hτ => ?_⟩
  exact hδ' (j, e') τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
    (lt_of_le_of_lt (hτ.2.trans (min_le_left _ _)) (by linarith [hle (j, e')]))

/-- The point of the standard ball with the coordinates of a point of the cube. -/
private theorem pt3_mem_standardBall {x : ℝ × ℝ × ℝ} (hx : x ∈ FramedTangleB.pictureCube) :
    pt3 x ∈ standardBall := by
  intro k
  fin_cases k
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

/-- **The framing vector of a band along a segment of a chart.**  If the transversal of a band
at a parameter `t₀` is the squeeze of the segment `s ↦ φ (x + (l e s) • ν)`, then the band has
in the box the point `boxChart φ x`, with the framing vector `(l e) • d(boxChart φ) ν`. -/
private theorem boxFrame_of_segment {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ)
    {b : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {t₀ e l : ℝ} {x ν : ℝ × ℝ × ℝ}
    (hb : ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      b (t₀, s) = collarPt (φ (pt3 (x + (l * e * s) • ν)))) :
    boxMap (b (t₀, 0)) = boxChart φ x ∧
      boxFrame b t₀ = (l * e) • fderiv ℝ (boxChart φ) x ν := by
  have h0 : b (t₀, 0) = collarPt (φ (pt3 x)) := by
    have := hb 0 ⟨by norm_num, by norm_num⟩
    simpa using this
  refine ⟨by rw [h0]; rfl, ?_⟩
  have hcut : boxCut ((b (t₀, 0)).1.1 : ℝ) = 0 := by rw [h0]; exact boxCut_collarPt _
  have hev : (fun s => boxStd (b (t₀, s))) =ᶠ[𝓝 0]
      fun s => boxChart φ (x + (l * e * s) • ν) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-(1 / 2) : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    rw [hb s hs, boxStd_collarPt]
    rfl
  have hγ : HasDerivAt (fun s : ℝ => x + (l * e * s) • ν) ((l * e) • ν) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (l * e)).smul_const ν).const_add x
    simpa using h1
  have hd : HasFDerivAt (boxChart φ) (fderiv ℝ (boxChart φ) x) (x + (l * e * 0) • ν) := by
    have h1 : x + (l * e * 0) • ν = x := by simp
    rw [h1]
    exact ((contDiff_boxChart hφ).differentiable (by simp) x).hasFDerivAt
  have hcomp : HasDerivAt (fun s => boxChart φ (x + (l * e * s) • ν))
      (fderiv ℝ (boxChart φ) x ((l * e) • ν)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => x + (l * e * s) • ν) (0 : ℝ) hd hγ
  rw [boxFrame, hcut, sub_zero, one_smul, zero_smul, add_zero, hev.deriv_eq, hcomp.deriv,
    map_smul]

section Collar

variable {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **The middle slab of the collar.**  If the cores of the arcs of a germ stay within `ξ` of
the walls up to the distance `δ` from their ends, then a point of the collar of width `δ` of
an arc whose first coordinate lies in `[1/3 + ξ/3, 2/3 - ξ/3]` has its parameter in
`[1/4, 3/4]`, where the collar is the squeeze of the germ. -/
private theorem mem_Icc_of_collarArc_fst_mem
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {ξ δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hends : ∀ (j : Fin m) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) δ,
      |((a j (endAt e' τ, 0)).1.1 : ℝ) - ((a j (endAt e' 0, 0)).1.1 : ℝ)| < ξ)
    {j : Fin m} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : 1 / 3 + ξ / 3 ≤ ((collarArc δ 1 (a j) (t, 0)).1.1 : ℝ) ∧
      ((collarArc δ 1 (a j) (t, 0)).1.1 : ℝ) ≤ 2 / 3 - ξ / 3) :
    t ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hϑ : Real.smoothTransition (2 * 1 - 1) = 1 := by norm_num [Real.smoothTransition.one]
  have hwall : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 →
      ((a j (t, 0)).1.1 : ℝ) = 0 ∨ ((a j (t, 0)).1.1 : ℝ) = 1 := fun t ht ht' =>
    (mem_boundary_iff_coords_fst _).1 ((hg.mem_boundary_iff j t ht 0).2 ht')
  -- the first coordinate before the squeeze
  have hfst : ((collarArc δ 1 (a j) (t, 0)).1.1 : ℝ) =
      (((a j (collarParam δ 1 t, 0)).1.1 : ℝ) - collarSlide (a j) t + 1) / 3 := by
    have h2 := congrArg Prod.fst (coords_collarArc δ 1 (a j) ht 0)
    rw [hϑ] at h2
    simp only [squeezeMap, squeeze, collarPre, hϑ, one_mul] at h2
    rw [show ((collarArc δ 1 (a j) (t, 0)).1.1 : ℝ) = (coords (collarArc δ 1 (a j) (t, 0))).1
      from rfl, h2]
    simp only [coords, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one]
    norm_num
  rw [hfst] at hz
  have hκt := collarParam_mem hδI 1 ht
  constructor
  · by_contra hcon
    have hlt := not_le.1 hcon
    have hsl : collarSlide (a j) t = collarShift t * (1 - 2 * ((a j (0, 0)).1.1 : ℝ)) := by
      simp [collarSlide, collarShift_of_ge (by linarith : (1 : ℝ) / 4 ≤ 1 - t)]
    rw [hsl] at hz
    have h4 : |((a j (collarParam δ 1 t, 0)).1.1 : ℝ) - ((a j (0, 0)).1.1 : ℝ)| < ξ :=
      hends j false _ ⟨hκt.1, collarParam_le_of_le hδI (by norm_num) ht.1 hlt.le⟩
    rw [abs_lt] at h4
    have h5 := (collarShift_mem ht.1).1
    rcases hwall 0 h0 (Or.inl rfl) with h6 | h6 <;> rw [h6] at hz h4 <;> nlinarith [hz.1, hz.2]
  · by_contra hcon
    have hlt := not_le.1 hcon
    have hsl : collarSlide (a j) t =
        collarShift (1 - t) * (1 - 2 * ((a j (1, 0)).1.1 : ℝ)) := by
      simp [collarSlide, collarShift_of_ge (by linarith : (1 : ℝ) / 4 ≤ t)]
    rw [hsl] at hz
    have h7 : 1 - δ ≤ collarParam δ 1 t := le_collarParam_of_ge hδI (by norm_num) hlt.le ht.2
    have h4 := hends j true (1 - collarParam δ 1 t) ⟨by linarith [hκt.2], by linarith⟩
    simp only [endAt, cond_true, sub_sub_cancel, sub_zero] at h4
    rw [abs_lt] at h4
    have h5 := (collarShift_mem (t := 1 - t) (by linarith [ht.2])).1
    rcases hwall 1 h1 (Or.inr rfl) with h6 | h6 <;> rw [h6] at hz h4 <;> nlinarith [hz.1, hz.2]

/-- **The middle zone.**  If the cores of the arcs of a germ stay within `ξ` of the walls up to
the distance `δ` from their ends, then a framed point of a box model of the collar of width `δ`
whose third coordinate lies in `[1/3 + ξ/3, 2/3 - ξ/3]` is the image of the squeeze of a point
of a core of the germ. -/
theorem exists_core_of_mem_framing
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {ξ δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hends : ∀ (j : Fin m) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) δ,
      |((a j (endAt e' τ, 0)).1.1 : ℝ) - ((a j (endAt e' 0, 0)).1.1 : ℝ)| < ξ)
    {B : FramedTangleB m n}
    (hB : IsBoxModel (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) B)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ B.framing) (hz : 1 / 3 + ξ / 3 ≤ q.1.2.2)
    (hz' : q.1.2.2 ≤ 2 / 3 - ξ / 3) :
    ∃ k, ∃ s ∈ coreDom (n := n) (m := m) k, q.1 = boxMap (collarPt (core c a k s)) := by
  rw [hB.framing_eq] at hq
  rcases hq with ⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩
  · have hmid := mem_Icc_of_collarArc_fst_mem hg hδ hends ht ⟨hz, hz'⟩
    refine ⟨Sum.inr j, collarParam δ 1 t, collarParam_mem ⟨hδ.1.le, hδ.2⟩ 1 ht, ?_⟩
    show boxMap (collarArc δ 1 (a j) (t, 0)) = _
    rw [collarArc_one_of_mem δ (a j) hmid 0]
    rfl
  · refine ⟨Sum.inl i, t, mem_univ _, ?_⟩
    show boxMap (collarClosed 1 (c i) (t, 0)) = _
    rw [collarClosed_one]
    rfl

/-- **The exact picture of a box model of the collar.**  Let the transversals of a germ of a
tangle of the strip through the points of the ball of a chart `φ` be exactly the segments
`t ↦ φ (x + (l e t) • ν x)` over the points `x` of a set `P` in the cube, and let the arcs stay
out of the slab of the ball up to the distance `δ` from their ends.  Then inside the image of
the cube under the chart `boxChart φ` of the box, the framed set of every box model of the
collar of width `δ` is exactly the set of the points `boxChart φ x`, `x ∈ P`, with the vectors
`(l e) • d(boxChart φ) (ν x)`. -/
theorem mem_framing_iff_of_isBoxModel
    {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ)
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {P : Set (ℝ × ℝ × ℝ)} {ν : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {e l ξ δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hball : ∀ p ∈ φ '' standardBall, ξ ≤ (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) ≤ 1 - ξ)
    (hends : ∀ (j : Fin m) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) δ,
      |((a j (endAt e' τ, 0)).1.1 : ℝ) - ((a j (endAt e' 0, 0)).1.1 : ℝ)| < ξ)
    (hcore : ∀ x ∈ P ∩ FramedTangleB.pictureCube,
      IsTransversal c a fun t => φ (pt3 (x + (l * e * t) • ν x)))
    (hstand : ∀ f, IsTransversal c a f → f 0 ∈ φ '' standardBall →
      ∃ x ∈ P ∩ FramedTangleB.pictureCube,
        ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), f t = φ (pt3 (x + (l * e * t) • ν x)))
    {B : FramedTangleB m n}
    (hB : IsBoxModel (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) B)
    (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (hq : q.1 ∈ boxChart φ '' FramedTangleB.pictureCube) :
    q ∈ B.framing ↔ ∃ x ∈ P ∩ FramedTangleB.pictureCube,
      q = (boxChart φ x, (l * e) • fderiv ℝ (boxChart φ) x (ν x)) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hwall : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 →
      ((a j (t, 0)).1.1 : ℝ) = 0 ∨ ((a j (t, 0)).1.1 : ℝ) = 1 := fun j t ht ht' =>
    (mem_boundary_iff_coords_fst _).1 ((hg.mem_boundary_iff j t ht 0).2 ht')
  have hκ : Continuous (collarParam δ 1) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_collarParam δ 1 t).continuousAt
  constructor
  · -- the points of the box model in the image of the cube are points of the picture
    intro hqB
    obtain ⟨y, hy, hqy⟩ := hq
    have hyball : φ (pt3 y) ∈ φ '' standardBall :=
      mem_image_of_mem _ (pt3_mem_standardBall hy)
    have hyx := hball _ hyball
    -- a band which is, along a transversal through the point, the squeeze of the germ
    have key : ∀ (b : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (t₀ : ℝ)
        (g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ), IsTransversal c a g →
        (∀ s, b (t₀, s) = collarPt (g s)) → g 0 = φ (pt3 y) →
        ∃ x ∈ P ∩ FramedTangleB.pictureCube, boxMap (b (t₀, 0)) = boxChart φ x ∧
          boxFrame b t₀ = (l * e) • fderiv ℝ (boxChart φ) x (ν x) := by
      intro b t₀ g hgT hbg hg0
      obtain ⟨x, hx, hgx⟩ := hstand g hgT (hg0.symm ▸ hyball)
      exact ⟨x, hx, boxFrame_of_segment hφ.1 (b := b) (t₀ := t₀) (e := e) (l := l)
        (x := x) (ν := ν x) fun s hs => by rw [hbg s, hgx s hs]⟩
    rcases hqB with ⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩
    · obtain ⟨harc, hfr⟩ := hB.2.2.1 j t ht
      have hqy' : boxChart φ y = boxMap (collarArc δ 1 (a j) (t, 0)) := hqy.trans harc
      have hpt : collarArc δ 1 (a j) (t, 0) = collarPt (φ (pt3 y)) :=
        eq_collarPt_of_boxMap_eq hqy'.symm
      have hfst : ((collarArc δ 1 (a j) (t, 0)).1.1 : ℝ) =
          (((φ (pt3 y)).1.1 : ℝ) + 1) / 3 := by
        rw [hpt]; exact coords_collarPt_fst _
      have hmid := mem_Icc_of_collarArc_fst_mem hg hδ hends ht
        (by rw [hfst]; exact ⟨by linarith [hyx.1], by linarith [hyx.2]⟩)
      obtain ⟨x, hx, e1, e2⟩ := key (collarArc δ 1 (a j)) t
        (fun s => a j (collarParam δ 1 t, s))
        ⟨Sum.inr j, _, collarParam_mem hδI 1 ht, fun s _ => rfl⟩
        (fun s => collarArc_one_of_mem δ (a j) hmid s)
        (collarPt_injective (by rw [← collarArc_one_of_mem δ (a j) hmid 0, hpt]))
      exact ⟨x, hx, Prod.ext (harc.trans e1) (hfr.trans e2)⟩
    · obtain ⟨hcirc, hfr⟩ := hB.2.2.2 i t
      have hqy' : boxChart φ y = boxMap (collarClosed 1 (c i) (t, 0)) := hqy.trans hcirc
      have hpt : collarClosed 1 (c i) (t, 0) = collarPt (φ (pt3 y)) :=
        eq_collarPt_of_boxMap_eq hqy'.symm
      rw [collarClosed_one] at hpt
      obtain ⟨x, hx, e1, e2⟩ := key (collarClosed 1 (c i)) t (fun s => c i (t, s))
        ⟨Sum.inl i, t, mem_univ _, fun s _ => rfl⟩ (fun s => collarClosed_one (c i) (t, s))
        (collarPt_injective hpt)
      exact ⟨x, hx, Prod.ext (hcirc.trans e1) (hfr.trans e2)⟩
  · -- the points of the picture are points of the box model, with these vectors
    rintro ⟨x, hx, rfl⟩
    obtain ⟨k, s, hs, hk⟩ := hcore x hx
    have hk0 : Sum.elim c a k (s, 0) = φ (pt3 x) := by
      have := hk 0 ⟨by norm_num, by norm_num⟩
      simpa using this
    have hmem : φ (pt3 x) ∈ φ '' standardBall :=
      mem_image_of_mem _ (pt3_mem_standardBall hx.2)
    rcases k with i | j
    · obtain ⟨hcirc, hfr⟩ := hB.2.2.2 i s
      obtain ⟨e1, e2⟩ := boxFrame_of_segment hφ.1 (b := collarClosed 1 (c i)) (t₀ := s)
        (e := e) (l := l) (x := x) (ν := ν x) fun t ht => by
          rw [collarClosed_one]
          exact congrArg collarPt (hk t ht)
      exact Or.inr ⟨i, s, Prod.ext (e1.symm.trans hcirc.symm) (e2.symm.trans hfr.symm)⟩
    · have hs' : s ∈ Icc (0 : ℝ) 1 := hs
      have hk0' : a j (s, 0) = φ (pt3 x) := hk0
      have hxs := hball _ (hk0'.symm ▸ hmem)
      have hlo : collarParam δ 1 (1 / 4) ≤ s := by
        by_contra hcon
        have hle : s ≤ δ := (not_le.1 hcon).le.trans
          (collarParam_le_of_le hδI (by norm_num) (by norm_num) le_rfl)
        have h4 : |((a j (s, 0)).1.1 : ℝ) - ((a j (0, 0)).1.1 : ℝ)| < ξ :=
          hends j false s ⟨hs'.1, hle⟩
        rw [abs_lt] at h4
        rcases hwall j 0 h0 (Or.inl rfl) with h5 | h5 <;> rw [h5] at h4 <;>
          linarith [hxs.1, hxs.2]
      have hhi : s ≤ collarParam δ 1 (3 / 4) := by
        by_contra hcon
        have hle : 1 - δ ≤ s := (le_collarParam_of_ge hδI (by norm_num) le_rfl
          (by norm_num)).trans (not_le.1 hcon).le
        have h4 := hends j true (1 - s) ⟨by linarith [hs'.2], by linarith⟩
        simp only [endAt, cond_true, sub_sub_cancel, sub_zero] at h4
        rw [abs_lt] at h4
        rcases hwall j 1 h1 (Or.inr rfl) with h5 | h5 <;> rw [h5] at h4 <;>
          linarith [hxs.1, hxs.2]
      obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
        hκ.continuousOn ⟨hlo, hhi⟩
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨harc, hfr⟩ := hB.2.2.1 j t ht01
      obtain ⟨e1, e2⟩ := boxFrame_of_segment hφ.1 (b := collarArc δ 1 (a j)) (t₀ := t)
        (e := e) (l := l) (x := x) (ν := ν x) fun t' ht' => by
          rw [collarArc_one_of_mem δ (a j) ht t', hts]
          exact congrArg collarPt (hk t' ht')
      exact Or.inl ⟨j, t, ht01, Prod.ext (e1.symm.trans harc.symm) (e2.symm.trans hfr.symm)⟩

end Collar

end Bigon

end Skein
