/-
A strand of a tangle in a thickened surface is laid along a strip.
-/
import Canon.Lemmas.BareCurves.LinkMoves
import Canon.Lemmas.RefinedNotions.CrossingCurl.AxisCubes
import Canon.Lemmas.RefinedNotions.CrossingCurl.Circles

/-!
# Strips in the cube round a strand

In a cube in which a tangle is a straight strand, the strand may be laid along the core of any
strip that is flat near the faces, with the normal of the strip as field. A family of strips gives
an isotopy.

## Main definitions

* `RefinedNotions.CrossingCurl.stripMap S`: the map of the cube that lays the axis along `S`.
* `RefinedNotions.CrossingCurl.layStrip J ψ S L`: the tangle with its strand in `ψ` laid along `S`;
  `layLoop J ψ S b L` has the core of the closed strip `b` beside it.

## Main results

* `RefinedNotions.CrossingCurl.IsAxisCube.isSurfaceTangle_layStrip`, `showsPicture_layStrip`,
  `agreeOff_layStrip`: it is a tangle, shows the strip in the cube and is the old one outside.
* `RefinedNotions.CrossingCurl.IsAxisCube.mk_layStrip_eq`: isotopic strips give one class.
-/

noncomputable section

namespace RefinedNotions.CrossingCurl

open BareCurves Function Homfly Set
open FurtherTheory.CrossingCurl (acrossVel contDiff_coreField contDiff_coreField_uncurry coreFibre
  coreField coreField_ne_smul coreVel core_flat fst_of_mem_fibre mem_points_ofStrips ofStrips)
open Homfly.Writhe (axisStrand)
open Skein (standardBall)
open Skein.StripSurgery (IsStripOn StripIsotopic)
open SkeinStructure.BandBridge (IsCubeChart)
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F Qin Qout : Set ℂ} {L : FramedCurves} {ψ J g : R3 → R3} {P : Set (R3 × R3 × R3)}

/-! ### Moves in a cube -/

/-- Vectors of a frame are independent. -/
theorem linearIndependent_frame {v f : R3} (h : v ≠ 0 ∧ ∀ r : ℝ, f ≠ r • v) {a e : ℝ} (b : ℝ)
    (ha : 0 < a) (he : 0 < e) : LinearIndependent ℝ ![a • v, e • f + b • v] := by
  refine (LinearIndependent.pair_iff' (smul_ne_zero ha.ne' h.1)).2 fun r h' =>
    h.2 (e⁻¹ * (r * a - b)) ?_
  rw [mul_smul, sub_smul, mul_smul, h', add_sub_cancel_right, inv_smul_smul₀ he.ne']

/-- The velocity and the field of a tangle are independent. -/
theorem linearIndependent_of_mem_points (hL : IsSurfaceTangle F Qin Qout L) {q : R3 × R3 × R3}
    (hq : q ∈ L.points) : LinearIndependent ℝ ![q.2.1, q.2.2] := by
  rcases hq with hq | hq <;> obtain ⟨i, t, ht, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
  exacts [linearIndependent_frame ((hL.1 i).2.2 t ht) b ha he,
    linearIndependent_frame ((hL.2.1 i).2.2.2.2 t) b ha he]

/-- A framed point of a tangle lies outside a cube or in the picture there. -/
theorem notMem_or_exists_of_showsPicture (hs : ShowsPicture ψ P L) {q : R3 × R3 × R3}
    (hq : q ∈ L.points) :
    q.1 ∉ ψ '' standardBall ∨ ∃ q' ∈ P, q'.1 ∈ standardBall ∧ pushPoints ψ q' = q := by
  by_cases h : q.1 ∈ ψ '' standardBall
  · have h' : q ∈ L.points ∩ Prod.fst ⁻¹' (ψ '' standardBall) := ⟨hq, h⟩
    rw [show L.points ∩ _ = _ from hs] at h'
    obtain ⟨q', ⟨h1, h2⟩, h3⟩ := h'
    exact Or.inr ⟨q', h1, h2, h3⟩
  · exact Or.inl h

/-- The points of a picture are framed points of the tangle. -/
theorem pushPoints_mem_points (hs : ShowsPicture ψ P L) {q : R3 × R3 × R3} (hq : q ∈ P)
    (hb : q.1 ∈ standardBall) : pushPoints ψ q ∈ L.points := by
  have : pushPoints ψ q ∈ L.points ∩ Prod.fst ⁻¹' (ψ '' standardBall) := by
    rw [show L.points ∩ _ = _ from hs]
    exact ⟨q, ⟨hq, hb⟩, rfl⟩
  exact this.1

/-- The map `g` of the cube moves the picture `P`: it is the identity near the faces and embeds
the picture in the cube, with its velocities and fields. -/
structure IsMove (P : Set (R3 × R3 × R3)) (g : R3 → R3) : Prop where
  contDiff : ContDiff ℝ ∞ g
  eq_self : ∀ x k, 5 / 2 ≤ |x k| → g x = x
  mem : ∀ q ∈ P, q.1 ∈ standardBall → g q.1 ∈ standardBall
  inj : ∀ q ∈ P, ∀ q' ∈ P, q.1 ∈ standardBall → q'.1 ∈ standardBall → g q.1 = g q'.1 → q.1 = q'.1
  indep : ∀ q ∈ P, q.1 ∈ standardBall →
    LinearIndependent ℝ ![fderiv ℝ g q.1 q.2.1, fderiv ℝ g q.1 q.2.2]

namespace IsMove

variable (h : IsMove P g) (hC : IsCubeChart J ψ) (hL : IsSurfaceTangle F Qin Qout L)
  (hs : ShowsPicture ψ P L)
include h hC

theorem contDiff_cubeMove : ContDiff ℝ ∞ (cubeMove J ψ g) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × R3 => g q.2 := h.contDiff.comp contDiff_snd
  exact (BareCurves.contDiff_cubeMove hC (G := fun _ => g) h1).comp
    (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)

include hL hs

/-- A tangle moved in a cube. -/
theorem isSurfaceTangle (hQ : Disjoint (Qin ∪ Qout) (interior F))
    (hψ : IsChartIn (thickening F) ψ) :
    IsSurfaceTangle F Qin Qout (pushCurves (cubeMove J ψ g) L) := by
  have hgd : Differentiable ℝ g := h.contDiff.differentiable (by simp)
  have hin : ∀ {q}, q ∈ P → q.1 ∈ standardBall →
      pushPoints (cubeMove J ψ g) (pushPoints ψ q) = pushPoints ψ (pushPoints g q) :=
    fun _ hb => pushPoints_cubeMove hC hgd hb
  have hin' : ∀ {q}, q ∈ P → q.1 ∈ standardBall →
      cubeMove J ψ g (pushPoints ψ q).1 = ψ (g q.1) := fun hq hb => congrArg Prod.fst (hin hq hb)
  have hout : ∀ {q : R3 × R3 × R3}, q.1 ∉ ψ '' standardBall →
      pushPoints (cubeMove J ψ g) q = q := fun hq => pushPoints_cubeMove_of_notMem hC h.eq_self hq
  have hout' : ∀ {q : R3 × R3 × R3}, q.1 ∉ ψ '' standardBall → cubeMove J ψ g q.1 = q.1 :=
    fun hq => congrArg Prod.fst (hout hq)
  refine isSurfaceTangle_pushCurves hL (h.contDiff_cubeMove hC) ?_ (fun q hq => ?_) ?_
    fun w hw => ?_
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e
    rcases notMem_or_exists_of_showsPicture hs hq with h1 | ⟨p, hp, hpb, rfl⟩ <;>
      rcases notMem_or_exists_of_showsPicture hs hq' with h1' | ⟨p', hp', hpb', rfl⟩
    · rwa [hout' h1, hout' h1'] at e
    · rw [hout' h1, hin' hp' hpb'] at e
      exact absurd (e ▸ mem_image_of_mem ψ (h.mem p' hp' hpb')) h1
    · rw [hout' h1', hin' hp hpb] at e
      exact absurd (e ▸ mem_image_of_mem ψ (h.mem p hp hpb)) h1'
    · rw [hin' hp hpb, hin' hp' hpb'] at e
      exact congrArg ψ (h.inj p hp p' hp' hpb hpb'
        (hC.injOn (h.mem p hp hpb) (h.mem p' hp' hpb') e))
  · show LinearIndependent ℝ ![(pushPoints (cubeMove J ψ g) q).2.1,
      (pushPoints (cubeMove J ψ g) q).2.2]
    rcases notMem_or_exists_of_showsPicture hs hq with h1 | ⟨p, hp, hpb, rfl⟩
    · rw [hout h1]
      exact linearIndependent_of_mem_points hL hq
    · rw [hin hp hpb, LinearIndependent.pair_iff]
      intro a b e
      refine LinearIndependent.pair_iff.1 (h.indep p hp hpb) a b ?_
      have e' : fderiv ℝ ψ (g p.1) (a • fderiv ℝ g p.1 p.2.1 + b • fderiv ℝ g p.1 p.2.2) = 0 := by
        rw [map_add, map_smul, map_smul]
        exact e
      rw [← hC.fderiv_left_inv _ (h.mem p hp hpb) (_ + _), e', map_zero]
  · rintro _ ⟨q, hq, rfl⟩ hqF
    rcases notMem_or_exists_of_showsPicture hs hq with h1 | ⟨p, hp, hpb, rfl⟩
    · rwa [hout' h1]
    · rw [hin' hp hpb]
      exact hψ.2 (mem_image_of_mem _ (h.mem p hp hpb))
  · have hw' : onPlane w ∉ ψ '' standardBall := fun h1 => disjoint_left.1 hQ hw (by
      simpa [thickening, shadow, onPlane] using hψ.2 h1)
    filter_upwards [hC.isClosed_cube.isOpen_compl.mem_nhds hw'] with p hp
    exact hout' (q := (p, 0, 0)) hp

/-- In the cube the tangle shows the moved picture. -/
theorem showsPicture :
    ShowsPicture ψ (pushPoints g '' (P ∩ Prod.fst ⁻¹' standardBall))
      (pushCurves (cubeMove J ψ g) L) := by
  have hgd : Differentiable ℝ g := h.contDiff.differentiable (by simp)
  rw [ShowsPicture, points_pushCurves hL ((h.contDiff_cubeMove hC).differentiable (by simp))]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨q, hq, rfl⟩, hqb⟩
    rcases notMem_or_exists_of_showsPicture hs hq with h1 | ⟨p, hp, hpb, rfl⟩
    · rw [pushPoints_cubeMove_of_notMem hC h.eq_self h1] at hqb
      exact absurd hqb h1
    · rw [pushPoints_cubeMove hC hgd hpb]
      exact ⟨_, ⟨⟨p, ⟨hp, hpb⟩, rfl⟩, h.mem p hp hpb⟩, rfl⟩
  · rintro _ ⟨_, ⟨⟨p, ⟨hp, hpb⟩, rfl⟩, hb'⟩, rfl⟩
    exact ⟨⟨_, pushPoints_mem_points hs hp hpb, pushPoints_cubeMove hC hgd hpb⟩,
      mem_image_of_mem ψ hb'⟩

/-- Outside the cube the tangle stays. -/
theorem agreeOff : AgreeOff ψ L (pushCurves (cubeMove J ψ g) L) := by
  have hgd : Differentiable ℝ g := h.contDiff.differentiable (by simp)
  rw [AgreeOff, points_pushCurves hL ((h.contDiff_cubeMove hC).differentiable (by simp))]
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨hq, hqb⟩
    exact ⟨⟨q, hq, pushPoints_cubeMove_of_notMem hC h.eq_self hqb⟩, hqb⟩
  · rintro _ ⟨⟨q, hq, rfl⟩, hqb⟩
    rcases notMem_or_exists_of_showsPicture hs hq with h1 | ⟨p, hp, hpb, rfl⟩
    · rw [pushPoints_cubeMove_of_notMem hC h.eq_self h1]
      exact ⟨hq, h1⟩
    · refine absurd ?_ hqb
      rw [pushPoints_cubeMove hC hgd hpb]
      exact mem_image_of_mem ψ (h.mem p hp hpb)

end IsMove

/-! ### The map of a strip -/

/-- The map of the cube that lays the neighbourhood of the axis along the strip `S`. -/
def stripMap (S : ℝ × ℝ → R3) (x : R3) : R3 :=
  x + Real.smoothTransition ((6 - (x 1 ^ 2 + x 2 ^ 2)) / 4) •
    (S (x 0, 4 * x 1) + x 2 • coreField S (x 0) - x)

theorem contDiff_stripMap_uncurry {S : ℝ → ℝ × ℝ → R3}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2) :
    ContDiff ℝ ∞ fun q : ℝ × R3 => stripMap (S q.1) q.2 := by
  have hx : ∀ k, ContDiff ℝ ∞ fun q : ℝ × R3 => q.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun q : ℝ × R3 => S q.1 (q.2 0, 4 * q.2 1) :=
    hS.comp (contDiff_fst.prodMk ((hx 0).prodMk (contDiff_const.mul (hx 1))))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × R3 => coreField (S q.1) (q.2 0) := by
    have h3 : ContDiff ℝ ∞ fun q : ℝ × R3 => (q.1, q.2 0) := contDiff_fst.prodMk (hx 0)
    have h4 := (contDiff_coreField_uncurry hS).comp h3
    simp only [comp_def] at h4
    exact h4
  have h4 : ContDiff ℝ ∞ fun q : ℝ × R3 => (6 - (q.2 1 ^ 2 + q.2 2 ^ 2)) / 4 :=
    (contDiff_const.sub (((hx 1).pow 2).add ((hx 2).pow 2))).div_const 4
  have h5 : ContDiff ℝ ∞ fun q : ℝ × R3 =>
      Real.smoothTransition ((6 - (q.2 1 ^ 2 + q.2 2 ^ 2)) / 4) :=
    Real.smoothTransition.contDiff.comp h4
  exact contDiff_snd.add (h5.smul ((h1.add ((hx 2).smul h2)).sub contDiff_snd))

theorem contDiff_stripMap {S : ℝ × ℝ → R3} (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (stripMap S) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.2 := hS.comp contDiff_snd
  exact (contDiff_stripMap_uncurry (S := fun _ => S) h1).comp
    (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)

/-- Near the faces of the cube the map is the identity. -/
theorem stripMap_of_le {S : ℝ × ℝ → R3} (hS : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0])
    (x : R3) (k : Fin 3) (h : 5 / 2 ≤ |x k|) : stripMap S x = x := by
  have h2 : 6 < x k ^ 2 := by
    rw [← sq_abs]
    nlinarith
  fin_cases k
  · have h1 : S (x 0, 4 * x 1) + x 2 • coreField S (x 0) = x := by
      rw [hS _ _ (by simp at h; linarith), (core_flat hS (by simp at h; linarith)).2]
      ext k
      fin_cases k <;> simp [vertical]
    rw [stripMap, h1, sub_self, smul_zero, add_zero]
  · rw [stripMap, Real.smoothTransition.zero_of_nonpos, zero_smul, add_zero]
    have h3 : 6 < x 1 ^ 2 := h2
    linarith [sq_nonneg (x 2)]
  · rw [stripMap, Real.smoothTransition.zero_of_nonpos, zero_smul, add_zero]
    have h3 : 6 < x 2 ^ 2 := h2
    linarith [sq_nonneg (x 1)]

/-- The axis is laid along the core of the strip, and the vertical along the normal. -/
theorem pushPoints_stripMap {S : ℝ × ℝ → R3} (hS : ContDiff ℝ ∞ S) (t a e b : ℝ) :
    pushPoints (stripMap S) (axisStrand t, a • deriv axisStrand t,
      e • vertical + b • deriv axisStrand t) =
        (S (t, 0), a • coreVel S t, e • coreField S t + b • coreVel S t) := by
  let T : R3 → R3 := fun x => S (x 0, 4 * x 1) + x 2 • coreField S (x 0)
  have hx : ∀ (k : Fin 3) (x : R3), HasFDerivAt (fun x : R3 => x k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) x := fun k x => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hev : stripMap S =ᶠ[𝓝 (axisStrand t)] T := by
    have hc : Continuous fun x : R3 => x 1 ^ 2 + x 2 ^ 2 := by fun_prop
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
      (show axisStrand t 1 ^ 2 + axisStrand t 2 ^ 2 < 2 by simp [axisStrand])] with x hx
    rw [stripMap, Real.smoothTransition.one_of_one_le (by
      have : x 1 ^ 2 + x 2 ^ 2 < 2 := hx
      linarith), one_smul, add_sub_cancel]
  have hcf : HasFDerivAt (fun x : R3 => coreField S (x 0))
      ((fderiv ℝ (coreField S) (axisStrand t 0)).comp (EuclideanSpace.proj (𝕜 := ℝ) 0))
      (axisStrand t) :=
    ((contDiff_coreField hS).differentiable (by simp) _).hasFDerivAt.comp (axisStrand t) (hx 0 _)
  have hd : HasFDerivAt T (((fderiv ℝ S (axisStrand t 0, 4 * axisStrand t 1)).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).prod ((4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1))) +
        (axisStrand t 2 • (fderiv ℝ (coreField S) (axisStrand t 0)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) 0) +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (coreField S (axisStrand t 0))))
      (axisStrand t) :=
    ((hS.differentiable (by simp) _).hasFDerivAt.comp (axisStrand t)
      ((hx 0 _).prodMk ((hx 1 _).const_mul 4))).add ((hx 2 (axisStrand t)).smul hcf)
  have h0 : stripMap S (axisStrand t) = S (t, 0) := by
    rw [hev.eq_of_nhds]
    simp [T, axisStrand]
  have h1 : fderiv ℝ (stripMap S) (axisStrand t) (deriv axisStrand t) = coreVel S t := by
    rw [hev.fderiv_eq, hd.fderiv]
    simp [Writhe.deriv_axisStrand, coreVel, axisStrand]
  have h2 : fderiv ℝ (stripMap S) (axisStrand t) vertical = coreField S t := by
    rw [hev.fderiv_eq, hd.fderiv]
    simp [vertical, axisStrand]
    exact map_zero (fderiv ℝ S (t, 0))
  simp only [pushPoints, map_add, map_smul, h0, h1, h2]

/-- The framed points of the core of a strip in the cube. -/
def coreSet (S : ℝ × ℝ → R3) : Set (R3 × R3 × R3) :=
  {q | ∃ t ∈ Icc (-3 : ℝ) 3, q ∈ coreFibre S t}

variable {m : ℕ} {S : ℝ × ℝ → R3} {ℓ : Fin m → ℝ × ℝ → R3}

/-- In the cube the map of a strip carries the axis to the core. -/
theorem image_stripMap (hS : ContDiff ℝ ∞ S) :
    pushPoints (stripMap S) '' (twistedStrand 0 ∩ Prod.fst ⁻¹' standardBall) = coreSet S := by
  rw [twistedStrand_zero]
  ext q
  constructor
  · rintro ⟨_, ⟨⟨t, -, a, e, b, ha, he, rfl⟩, hb⟩, rfl⟩
    exact ⟨t, (Writhe.axisStrand_mem_iff t).1 hb, a, e, b, ha, he, pushPoints_stripMap hS t a e b⟩
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨⟨t, mem_univ _, a, e, b, ha, he, rfl⟩, (Writhe.axisStrand_mem_iff t).2 ht⟩,
      pushPoints_stripMap hS t a e b⟩

/-- The framed points of a strip in the cube are those over its part in the cube. -/
theorem inter_eq_coreSet (h : IsStripOn 0 S ℓ) :
    {q | ∃ t ∈ Icc (-6 : ℝ) 6, q ∈ coreFibre S t} ∩ Prod.fst ⁻¹' standardBall =
      coreSet S ∩ Prod.fst ⁻¹' standardBall := by
  refine Subset.antisymm ?_ (inter_subset_inter_left _ ?_)
  · rintro q ⟨⟨t, -, hq⟩, hb⟩
    refine ⟨⟨t, abs_le.1 (not_lt.1 fun h3 => ?_), hq⟩, hb⟩
    have h1 : S (t, 0) ∈ standardBall := fst_of_mem_fibre hq ▸ hb
    rw [h.flat t 0 (by linarith)] at h1
    exact h3.not_ge (by simpa using h1 0)
  · rintro q ⟨t, ht, hq⟩
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hq⟩

/-- The normal of the flat strip is vertical. -/
theorem coreField_flat (t : ℝ) :
    coreField (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : R3)) t = vertical := by
  set S : ℝ × ℝ → R3 := fun q => !₂[q.1, q.2 / 4, 0] with hS
  have h1 : fderiv ℝ S (t, 0) = fderiv ℝ S (t + (3 + |t|), 0) := by
    have e : (fun q : ℝ × ℝ => S (q + (3 + |t|, 0))) = fun q => S q + !₂[3 + |t|, 0, 0] := by
      funext q
      ext k
      fin_cases k <;> simp [S]
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := S) (x := (t, (0 : ℝ))) (3 + |t|, 0)
    rw [e, fderiv_add_const] at h2
    simpa using h2
  have h2 : coreField S t = coreField S (t + (3 + |t|)) := by
    simp only [coreField, coreVel, acrossVel, h1]
  rw [h2]
  refine (core_flat (fun t s _ => rfl) (lt_abs.2 (Or.inl ?_))).2
  linarith [neg_abs_le t]

/-- The flat strip lays the axis along itself. -/
theorem stripMap_flat : (stripMap fun q => !₂[q.1, q.2 / 4, 0]) = id := by
  funext x
  have h : (!₂[x 0, 4 * x 1 / 4, 0] : R3) + x 2 • vertical = x := by
    ext k
    fin_cases k <;> simp [vertical]
  simp only [stripMap, coreField_flat, h, sub_self, smul_zero, add_zero, id]

/-- The map of a strip moves the straight strand. -/
theorem isMove_stripMap (h : IsStripOn 0 S ℓ) : IsMove (twistedStrand 0) (stripMap S) := by
  have key : ∀ q ∈ twistedStrand 0, q.1 ∈ standardBall → ∃ t ∈ Icc (-3 : ℝ) 3,
      q.1 = axisStrand t ∧ stripMap S q.1 = S (t, 0) ∧ LinearIndependent ℝ
        ![fderiv ℝ (stripMap S) q.1 q.2.1, fderiv ℝ (stripMap S) q.1 q.2.2] := by
    intro q hq hb
    rw [twistedStrand_zero] at hq
    obtain ⟨t, -, a, e, b, ha, he, rfl⟩ := hq
    have ht := (Writhe.axisStrand_mem_iff t).1 hb
    have h1 := pushPoints_stripMap h.contDiff t a e b
    have h2 := coreField_ne_smul (h.injective_fderiv t ht 0 (by simp))
    refine ⟨t, ht, rfl, congrArg Prod.fst h1, ?_⟩
    show LinearIndependent ℝ ![(pushPoints (stripMap S) _).2.1, (pushPoints (stripMap S) _).2.2]
    rw [h1]
    exact linearIndependent_frame ⟨(h2 0).1, fun r => (h2 r).2⟩ b ha he
  refine ⟨contDiff_stripMap h.contDiff, stripMap_of_le h.flat, fun q hq hb => ?_,
    fun q hq q' hq' hb hb' e => ?_, fun q hq hb => ?_⟩
  · obtain ⟨t, ht, -, h1, -⟩ := key q hq hb
    exact h1 ▸ h.mem t ht 0 (by simp)
  · obtain ⟨t, ht, h0, h1, -⟩ := key q hq hb
    obtain ⟨t', ht', h0', h1', -⟩ := key q' hq' hb'
    rw [h1, h1'] at e
    rw [h0, h0', (h.inj t ht t' ht' 0 0 (by simp) (by simp) e).1]
  · obtain ⟨t, -, -, -, h2⟩ := key q hq hb
    exact h2

/-! ### A strand laid along a strip -/

/-- A cube with the inverse `J` in which the tangle `L` is the axis. -/
structure IsAxisCube (F Qin Qout : Set ℂ) (L : FramedCurves) (J ψ : R3 → R3) : Prop where
  isSurfaceTangle : IsSurfaceTangle F Qin Qout L
  disjoint : Disjoint (Qin ∪ Qout) (interior F)
  isChartIn : IsChartIn (thickening F) ψ
  isCubeChart : IsCubeChart J ψ
  showsPicture : ShowsPicture ψ (twistedStrand 0) L

/-- The tangle with its strand in the cube laid along the strip `S`. -/
def layStrip (J ψ : R3 → R3) (S : ℝ × ℝ → R3) (L : FramedCurves) : FramedCurves :=
  pushCurves (cubeMove J ψ (stripMap S)) L

/-- The tangle with its strand laid along `S` and the core of the closed strip `b` beside it. -/
def layLoop (J ψ : R3 → R3) (S b : ℝ × ℝ → R3) (L : FramedCurves) : FramedCurves :=
  addCurve (layStrip J ψ S L) (ψ ∘ fun t => b (t, 0)) fun t => fderiv ℝ ψ (b (t, 0)) (coreField b t)

/-- The flat strip gives back the tangle. -/
theorem layStrip_flat : layStrip J ψ (fun q => !₂[q.1, q.2 / 4, 0]) L = L := by
  have h : cubeMove J ψ (stripMap fun q => !₂[q.1, q.2 / 4, 0]) = id := funext fun p => by
    simp [cubeMove, stripMap_flat]
  rw [layStrip, h]
  simp only [pushCurves, fderiv_id, ContinuousLinearMap.id_apply, id_comp, Prod.mk.eta]

namespace IsAxisCube

variable (hA : IsAxisCube F Qin Qout L J ψ)
include hA

theorem isSurfaceTangle_layStrip (h : IsStripOn 0 S ℓ) :
    IsSurfaceTangle F Qin Qout (layStrip J ψ S L) :=
  (isMove_stripMap h).isSurfaceTangle hA.isCubeChart hA.isSurfaceTangle hA.showsPicture hA.disjoint
    hA.isChartIn

theorem showsPicture_layStrip (h : IsStripOn 0 S ℓ) :
    ShowsPicture ψ (coreSet S) (layStrip J ψ S L) :=
  image_stripMap h.contDiff ▸
    (isMove_stripMap h).showsPicture hA.isCubeChart hA.isSurfaceTangle hA.showsPicture

/-- In the cube the tangle shows the framed curve of the strip. -/
theorem showsPicture_ofStrips {ℓ : Fin 0 → ℝ × ℝ → R3} (h : IsStripOn 0 S ℓ) :
    ShowsPicture ψ (ofStrips S ℓ).points (layStrip J ψ S L) := by
  have e : (ofStrips S ℓ).points = {q | ∃ t ∈ Icc (-6 : ℝ) 6, q ∈ coreFibre S t} := by
    ext q
    simp [mem_points_ofStrips h.contDiff h.contDiff_loop]
  rw [ShowsPicture, e, inter_eq_coreSet h]
  exact hA.showsPicture_layStrip h

theorem agreeOff_layStrip (h : IsStripOn 0 S ℓ) : AgreeOff ψ L (layStrip J ψ S L) :=
  (isMove_stripMap h).agreeOff hA.isCubeChart hA.isSurfaceTangle hA.showsPicture

/-- Isotopic strips give one class. -/
theorem mk_layStrip_eq {S₀ S₁ : ℝ × ℝ → R3} {ℓ₀ ℓ₁ : Fin m → ℝ × ℝ → R3}
    (h : StripIsotopic S₀ ℓ₀ S₁ ℓ₁) (h0 : IsSurfaceTangle F Qin Qout (layStrip J ψ S₀ L))
    (h1 : IsSurfaceTangle F Qin Qout (layStrip J ψ S₁ L)) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h0⟩ = Quot.mk _ ⟨_, h1⟩ := by
  obtain ⟨S, ℓ, hS, -, -, hu, rfl, -, rfl, -⟩ := h
  exact mk_pushCurves_eq (G := fun u => cubeMove J ψ (stripMap (S u))) hA.isSurfaceTangle
    (contDiff_cubeMove hA.isCubeChart (G := fun u => stripMap (S u)) (contDiff_stripMap_uncurry hS))
    (fun u hu' => hA.isSurfaceTangle_layStrip (hu u hu')) h0 h1

/-- In the cube the points of the tangle are those of the core. -/
theorem exists_of_mem_curveSet (h : IsStripOn 0 S ℓ) {x : R3} (hx : x ∈ standardBall)
    (h' : ψ x ∈ curveSet (layStrip J ψ S L)) : ∃ t ∈ Icc (-3 : ℝ) 3, x = S (t, 0) := by
  obtain ⟨q, hq, e⟩ := h'
  rcases notMem_or_exists_of_showsPicture (hA.showsPicture_layStrip h) hq with
    h1 | ⟨p, ⟨t, ht, hp⟩, hpb, rfl⟩
  · exact absurd (e ▸ mem_image_of_mem _ hx) h1
  · exact ⟨t, ht, (hA.isCubeChart.injOn hpb hx e).symm.trans (fst_of_mem_fibre hp)⟩

variable {b : ℝ × ℝ → R3}

/-- The core of a closed strip beside `S` is a closed curve beside the tangle. -/
theorem isBeside_loop (h : IsStripOn 0 S fun _ : Fin 1 => b) :
    IsBeside F (layStrip J ψ S L) (ψ ∘ fun t => b (t, 0))
      fun t => fderiv ℝ ψ (b (t, 0)) (coreField b t) := by
  have hC := hA.isCubeChart
  have hb := h.contDiff_loop 0
  have hm : ∀ t, b (t, 0) ∈ standardBall := fun t => h.loop_mem 0 t 0 (by simp)
  refine isBeside_comp hC.contDiff hC.injOn (fun x hx => (injective_iff_map_eq_zero _).2
    fun v hv => ?_) (hb.comp (contDiff_id.prodMk contDiff_const)) (contDiff_coreField hb)
    (fun t => h.loop_add_one 0 t 0) (fun t => ?_) (fun t ht t' ht' e => ?_) (fun t => ?_) hm
    fun t => ⟨hA.isChartIn.2 (mem_image_of_mem _ (hm t)), ?_⟩
  · rw [← hC.fderiv_left_inv x hx v, hv, map_zero]
  · obtain ⟨h1, h2⟩ := FurtherTheory.CrossingCurl.coreVel_add_one (h.loop_add_one 0) t
    simp only [coreField, h1, h2]
  · obtain ⟨-, -, k, hk⟩ := h.loop_inj 0 0 t 0 t' 0 (by simp) (by simp) e
    have h1 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
    have h2 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
    norm_cast at h1 h2
    obtain rfl : k = 0 := by omega
    simpa using hk.symm
  · have h1 := coreField_ne_smul (h.loop_injective_fderiv 0 t 0 (by simp))
    have h2 := linearIndependent_frame ⟨(h1 0).1, fun r => (h1 r).2⟩ 0 one_pos one_pos
    rw [show deriv (fun t => b (t, 0)) t = coreVel b t from
      (FurtherTheory.CrossingCurl.hasDerivAt_core hb t).deriv]
    simpa using h2
  · intro h1
    obtain ⟨s, hs, e⟩ := hA.exists_of_mem_curveSet h (hm t) h1
    exact h.loop_ne 0 t 0 s hs 0 (by simp) (by simp) e

theorem isSurfaceTangle_layLoop (h : IsStripOn 0 S fun _ : Fin 1 => b) :
    IsSurfaceTangle F Qin Qout (layLoop J ψ S b L) :=
  isSurfaceTangle_addCurve (hA.isSurfaceTangle_layStrip h) (hA.isBeside_loop h)

/-- In the cube the tangle shows the cores of the strip and of the loop. -/
theorem showsPicture_layLoop (h : IsStripOn 0 S fun _ : Fin 1 => b) :
    ShowsPicture ψ (coreSet S ∪ {q | ∃ t, q ∈ coreFibre b t}) (layLoop J ψ S b L) := by
  have hb := h.contDiff_loop 0
  have e : framedPointsOn (fun t => b (t, 0)) (coreField b) univ =
      {q | ∃ t, q ∈ coreFibre b t} := by
    ext q
    simp only [FurtherTheory.CrossingCurl.mem_framedPointsOn, mem_univ, true_and,
      (FurtherTheory.CrossingCurl.hasDerivAt_core hb _).deriv]
    rfl
  have e' := AnnulusLoop.image_pushPoints_framedPointsOn (h := ψ) (f := coreField b) (s := univ)
    ((hb.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
    fun t _ => hA.isCubeChart.contDiff.differentiable (by simp) (b (t, 0))
  have h0 : ∀ q : R3 × R3 × R3, (∃ t, q ∈ coreFibre b t) → q.1 ∈ standardBall := fun q ⟨t, hq⟩ =>
    fst_of_mem_fibre hq ▸ h.loop_mem 0 t 0 (by simp)
  have h1 := hA.showsPicture_layStrip h
  rw [ShowsPicture] at h1 ⊢
  rw [layLoop, points_addCurve, union_inter_distrib_right, h1, union_inter_distrib_right,
    image_union]
  refine congrArg _ ?_
  rw [inter_eq_left.2 (show {q | ∃ t, q ∈ coreFibre b t} ⊆ Prod.fst ⁻¹' standardBall from h0), ← e]
  refine Eq.trans (inter_eq_left.2 ?_) e'.symm
  refine e'.symm.subset.trans ?_
  rintro _ ⟨q, hq, rfl⟩
  exact mem_image_of_mem ψ (h0 q (e.subset hq))

/-- In the cube the tangle shows the framed curves of the strip and of the loop. -/
theorem showsPicture_ofStrips_loop (h : IsStripOn 0 S fun _ : Fin 1 => b) :
    ShowsPicture ψ (ofStrips S fun _ : Fin 1 => b).points (layLoop J ψ S b L) := by
  have e : (ofStrips S fun _ : Fin 1 => b).points =
      {q | ∃ t ∈ Icc (-6 : ℝ) 6, q ∈ coreFibre S t} ∪ {q | ∃ t, q ∈ coreFibre b t} := by
    ext q
    simp [mem_points_ofStrips h.contDiff h.contDiff_loop]
  rw [ShowsPicture, e, union_inter_distrib_right, inter_eq_coreSet h, ← union_inter_distrib_right]
  exact hA.showsPicture_layLoop h

theorem agreeOff_layLoop (h : IsStripOn 0 S fun _ : Fin 1 => b) :
    AgreeOff ψ L (layLoop J ψ S b L) := by
  rw [AgreeOff, layLoop, points_addCurve, union_sdiff_distrib, hA.agreeOff_layStrip h]
  refine (union_eq_left.2 ?_).symm
  rintro _ ⟨⟨t, -, a, e, c, -, -, rfl⟩, hq⟩
  exact absurd (mem_image_of_mem ψ (h.loop_mem 0 t 0 (by simp))) hq

/-- A moving loop gives one class. -/
theorem mk_layLoop_eq {b : ℝ → ℝ × ℝ → R3} (hb : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => b p.1 p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsStripOn 0 S fun _ : Fin 1 => b u)
    (h0 : IsSurfaceTangle F Qin Qout (layLoop J ψ S (b 0) L))
    (h1 : IsSurfaceTangle F Qin Qout (layLoop J ψ S (b 1) L)) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h0⟩ = Quot.mk _ ⟨_, h1⟩ := by
  have hψ := hA.isCubeChart.contDiff
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 (p.2, 0) :=
    hb.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  exact mk_addCurve_eq (C := fun u => ψ ∘ fun t => b u (t, 0))
    (W := fun u t => fderiv ℝ ψ (b u (t, 0)) (coreField (b u) t))
    (hA.isSurfaceTangle_layStrip (h 0 ⟨le_rfl, zero_le_one⟩)) (hψ.comp hc)
    (((hψ.fderiv_right (by simp)).comp hc).clm_apply (contDiff_coreField_uncurry hb))
    (fun u hu => hA.isBeside_loop (h u hu)) h0 h1

end IsAxisCube

end RefinedNotions.CrossingCurl
