/-
The velocities and heights of bands at a crossing in a cube.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Follows
import Canon.Lemmas.Homfly.Writhe.CrossingPictures
import Canon.Lemmas.Skein.Fibred.SkeinPosition
import Canon.Lemmas.Skein.BallStandard

/-!
# A crossing of bands in a cube

Where bands are the standard crossing in a cube inverted by `J`, with the same side up on both
strands, their centre lines are the two arcs of the crossing run forward and the bands are
upright.  The same holds after exchanging the heights of the strands.

## Main definitions and results

* `SkeinStructure.BandBridge.IsCubeCrossing`: the data of the crossing.
* `SkeinStructure.BandBridge.IsCubeCrossing.core_data`: the centre lines in the cube.
* `SkeinStructure.BandBridge.IsCubeCrossing.core_data_mirror`: the same for the opposite crossing.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein Filter Topology
open Knot.BallCurve (vec)
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {F : Set ℂ} {J φ : R3 → R3}

/-- The strip `σ` in the cube is a piece of the band `j` run with speed `c` and the sign `e`. -/
def IsPiece (φ : R3 → R3) (σ : ℝ × ℝ → R3) (b : Fin n → ℝ × ℝ → R3) (j : Fin n) (t c e : ℝ) :
    Prop :=
  ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b j (t + c * x, e * s) = φ (σ (x, s))

/-- A chart of a cube with a left inverse which preserves the orientation everywhere. -/
structure IsCubeChart (J φ : R3 → R3) : Prop where
  /-- The chart is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- The chart is injective on the cube. -/
  injOn : InjOn φ standardBall
  /-- The inverse is smooth. -/
  contDiff_inv : ContDiff ℝ ∞ J
  /-- The inverse is injective. -/
  injective_inv : Injective J
  /-- The inverse preserves the orientation. -/
  det_pos : ∀ x, 0 < (fderiv ℝ J x).det
  /-- The inverse undoes the chart on the cube. -/
  left_inv : ∀ x ∈ standardBall, J (φ x) = x
  /-- The inverse undoes the differential on the cube. -/
  fderiv_left_inv : ∀ x ∈ standardBall, ∀ w, fderiv ℝ J (φ x) (fderiv ℝ φ x w) = w

/-- Every oriented cube of space has such an inverse. -/
theorem exists_isCubeChart {φ : R3 → R3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) : ∃ J, IsCubeChart J φ := by
  obtain ⟨J, hJ, he, hd⟩ := exists_slide_chart hφ
  exact ⟨J, contMDiff_iff_contDiff.1 hφ.1, hφ.2.2, hJ.1, hJ.2.1, hJ.2.2.1, he, hd⟩

namespace IsCubeChart

variable (hC : IsCubeChart J φ)
include hC

/-- A point is in the cube exactly if its image under the inverse is in the standard cube. -/
theorem mem_iff (p : R3) : J p ∈ standardBall ↔ p ∈ φ '' standardBall := by
  refine ⟨fun hp => ⟨J p, hp, hC.injective_inv (hC.left_inv _ hp)⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  rwa [hC.left_inv x hx]

/-- The cube is closed. -/
theorem isClosed_cube : IsClosed (φ '' standardBall) := by
  rw [show φ '' standardBall = J ⁻¹' standardBall from Set.ext fun p => (hC.mem_iff p).symm]
  exact (show IsClosed standardBall by
    simp only [standardBall, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const).preimage
      hC.contDiff_inv.continuous

/-- The differential of the inverse is injective. -/
theorem injective_fderiv (p : R3) : Injective (fderiv ℝ J p) :=
  (LinearMap.equivOfDetNeZero _ (hC.det_pos p).ne').injective

/-- A band which is a strip in the cube: the velocity and the side through the slices of the
strip. -/
theorem piece_data {b : Fin n → ℝ × ℝ → R3} (hb : IsBandsIn F b) {σ : ℝ × ℝ → R3}
    (hσ : ContDiff ℝ ∞ σ) (hσb : ∀ x ∈ Icc (-3 : ℝ) 3, σ (x, 0) ∈ standardBall) {j : Fin n}
    {t c e : ℝ} (hc : c ≠ 0) (he : e ≠ 0) (h : IsPiece φ σ b j t c e) {x : ℝ}
    (hx : x ∈ Icc (-3 : ℝ) 3) {u : ℝ} {k : ℤ} (hu : u = t + c * x + k) :
    b j (u, 0) = φ (σ (x, 0)) ∧
      deriv (level b 0 j) u = c⁻¹ • fderiv ℝ φ (σ (x, 0)) (deriv (fun y => σ (y, 0)) x) ∧
      fderiv ℝ J (b j (u, 0)) (deriv (level b 0 j) u) = c⁻¹ • deriv (fun y => σ (y, 0)) x ∧
      fderiv ℝ J (b j (u, 0)) (side b 0 j u) = e⁻¹ • deriv (fun s => σ (x, s)) 0 := by
  have h0 := hb.isCurvesIn_level (t := (0 : ℝ)) abs_zero_le_one
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp : b j (t + c * x, 0) = φ (σ (x, 0)) := by simpa using h x hx 0 hz
  have hpu : b j (u, 0) = b j (t + c * x, 0) := by rw [hu, hb.1.apply_add_int]
  have hdφ := hC.contDiff.differentiable (by simp) (σ (x, 0))
  have hdσ := hσ.differentiable (by simp) (x, 0)
  -- along the strip
  have h1 : HasDerivWithinAt (fun y => b j (t + c * y, 0))
      (fderiv ℝ φ (σ (x, 0)) (deriv (fun y => σ (y, 0)) x)) (Icc (-3) 3) x := by
    have hs : HasDerivAt (fun y => σ (y, 0)) (deriv (fun y => σ (y, 0)) x) x :=
      (hdσ.comp x (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))).hasDerivAt
    refine (hdφ.hasFDerivAt.comp_hasDerivAt x hs).hasDerivWithinAt.congr
      (fun y hy => by simpa using h y hy 0 hz) hp
  have h2 : HasDerivWithinAt (fun y => b j (t + c * y, 0))
      (c • deriv (level b 0 j) (t + c * x)) (Icc (-3) 3) x := by
    have := (((h0.1.contDiff j).differentiable (by simp)) (t + c * x)).hasDerivAt.scomp x
      (((hasDerivAt_id x).const_mul c).const_add t)
    simpa [comp_def, level] using this.hasDerivWithinAt
  have e1 := (uniqueDiffOn_Icc (show (-3 : ℝ) < 3 by norm_num) x hx).eq_deriv _ h2 h1
  -- across the strip
  have h3 : HasDerivWithinAt (fun s => b j (t + c * x, e * s))
      (fderiv ℝ φ (σ (x, 0)) (deriv (fun s => σ (x, s)) 0)) (Icc (-1) 1) 0 := by
    have hs : HasDerivAt (fun s => σ (x, s)) (deriv (fun s => σ (x, s)) 0) 0 :=
      (hdσ.comp 0 ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
    refine (hdφ.hasFDerivAt.comp_hasDerivAt 0 hs).hasDerivWithinAt.congr
      (fun s hs => h x hx s hs) (by simpa using hp)
  have h4 : HasDerivWithinAt (fun s => b j (t + c * x, e * s))
      (e • side b 0 j (t + c * x)) (Icc (-1) 1) 0 := by
    have hg : HasDerivAt (fun s : ℝ => ((t + c * x, e * s) : ℝ × ℝ)) (0, e) 0 :=
      (hasDerivAt_const (0 : ℝ) _).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul e)
    have h' := (((hb.contDiff j).differentiable (by simp))
        (t + c * x, e * 0)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hg
    rw [mul_zero, show ((0, e) : ℝ × ℝ) = e • (0, 1) by simp, map_smul] at h'
    exact h'.hasDerivWithinAt
  have e2 := (uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) 0 hz).eq_deriv _ h4 h3
  have eT : deriv (level b 0 j) u =
      c⁻¹ • fderiv ℝ φ (σ (x, 0)) (deriv (fun y => σ (y, 0)) x) := by
    rw [← e1, smul_smul, inv_mul_cancel₀ hc, one_smul, hu]
    simpa using (h0.1.periodic_deriv j).int_mul k (t + c * x)
  have eS : side b 0 j u = e⁻¹ • fderiv ℝ φ (σ (x, 0)) (deriv (fun s => σ (x, s)) 0) := by
    rw [← e2, smul_smul, inv_mul_cancel₀ he, one_smul, hu]
    simpa using (h0.1.periodic_field j).int_mul k (t + c * x)
  have hball := hσb x hx
  refine ⟨hpu.trans hp, eT, ?_, ?_⟩
  · rw [eT, hpu, hp, map_smul, hC.fderiv_left_inv _ hball]
  · rw [eS, hpu, hp, map_smul, hC.fderiv_left_inv _ hball]

end IsCubeChart

/-- The strips of the opposite crossing are smooth. -/
theorem contDiff_oppositeStrips :
    ContDiff ℝ ∞ oppositeUnderStrip ∧ ContDiff ℝ ∞ oppositeOverStrip := by
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => hill p.1 := contDiff_hill.comp contDiff_fst
  constructor <;> refine contDiff_euclidean.2 fun k => ?_
  · fin_cases k <;> simp [oppositeUnderStrip] <;>
      first
      | exact contDiff_fst
      | exact contDiff_snd.div_const 4
      | exact hh.neg
  · fin_cases k <;> simp [oppositeOverStrip] <;>
      first
      | exact contDiff_snd.div_const 4
      | exact contDiff_fst
      | exact hh

/-- The slices of a strip `(x, s) ↦ (f x, g s, h x)` or with the first two exchanged. -/
theorem deriv_strip_slices (ε x : ℝ) :
    deriv (fun y => overStrip (y, 0)) x = vec 1 0 (deriv hill x) ∧
      deriv (fun y => underStrip (y, 0)) x = vec 0 1 (-deriv hill x) ∧
      deriv (fun y => oppositeUnderStrip (y, 0)) x = vec 1 0 (-deriv hill x) ∧
      deriv (fun y => oppositeOverStrip (y, 0)) x = vec 0 1 (deriv hill x) ∧
      deriv (fun s => overStrip (x, s)) ε = vec 0 (1 / 4) 0 ∧
      deriv (fun s => underStrip (x, s)) ε = vec (1 / 4) 0 0 ∧
      deriv (fun s => oppositeUnderStrip (x, s)) ε = vec 0 (1 / 4) 0 ∧
      deriv (fun s => oppositeOverStrip (x, s)) ε = vec (1 / 4) 0 0 := by
  have hh : HasDerivAt hill (deriv hill x) x :=
    (contDiff_hill.differentiable (by simp) x).hasDerivAt
  have hq : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) ε := (hasDerivAt_id' ε).div_const 4
  have hid := hasDerivAt_id' x
  have h0 := hasDerivAt_const x (0 : ℝ)
  have k := hasDerivAt_const ε x
  have k0 := hasDerivAt_const ε (hill x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun y => overStrip (y, 0)) = fun y => vec y 0 (hill y) from
      funext fun y => by simp [overStrip, Homfly.AxisStrands.toLp_eq_vec]]
    exact (Knot.BallCurve.hasDerivAt_vec hid h0 hh).deriv
  · rw [show (fun y => underStrip (y, 0)) = fun y => vec 0 y (-hill y) from
      funext fun y => by simp [underStrip, Homfly.AxisStrands.toLp_eq_vec]]
    exact (Knot.BallCurve.hasDerivAt_vec h0 hid hh.neg).deriv
  · rw [show (fun y => oppositeUnderStrip (y, 0)) = fun y => vec y 0 (-hill y) from
      funext fun y => by simp [oppositeUnderStrip, Homfly.AxisStrands.toLp_eq_vec]]
    exact (Knot.BallCurve.hasDerivAt_vec hid h0 hh.neg).deriv
  · rw [show (fun y => oppositeOverStrip (y, 0)) = fun y => vec 0 y (hill y) from
      funext fun y => by simp [oppositeOverStrip, Homfly.AxisStrands.toLp_eq_vec]]
    exact (Knot.BallCurve.hasDerivAt_vec h0 hid hh).deriv
  · rw [show (fun s => overStrip (x, s)) = fun s => vec x (s / 4) (hill x) from
      funext fun s => by simp [overStrip, Homfly.AxisStrands.toLp_eq_vec]]
    exact (Knot.BallCurve.hasDerivAt_vec k hq k0).deriv
  · rw [show (fun s => underStrip (x, s)) = fun s => vec (s / 4) x (-hill x) from
      funext fun s => by simp [underStrip, Homfly.AxisStrands.toLp_eq_vec]]
    exact (Knot.BallCurve.hasDerivAt_vec hq k k0.neg).deriv.trans (by simp)
  · rw [show (fun s => oppositeUnderStrip (x, s)) = fun s => vec x (s / 4) (-hill x) from
      funext fun s => by simp [oppositeUnderStrip, Homfly.AxisStrands.toLp_eq_vec]]
    exact (Knot.BallCurve.hasDerivAt_vec k hq k0.neg).deriv.trans (by simp)
  · rw [show (fun s => oppositeOverStrip (x, s)) = fun s => vec (s / 4) x (hill x) from
      funext fun s => by simp [oppositeOverStrip, Homfly.AxisStrands.toLp_eq_vec]]
    exact (Knot.BallCurve.hasDerivAt_vec hq k k0).deriv

/-- The standard crossing of bands in a cube, with the same side up on both strands. -/
structure IsCubeCrossing (J φ : R3 → R3) (b : Fin n → ℝ × ℝ → R3) (i₁ i₂ : Fin n)
    (t₁ c₁ t₂ c₂ : ℝ) : Prop where
  /-- The cube and its inverse. -/
  chart : IsCubeChart J φ
  /-- The upper strand runs forward. -/
  pos₁ : 0 < c₁
  /-- The lower strand runs forward. -/
  pos₂ : 0 < c₂
  /-- The upper strand. -/
  overPiece : IsPiece φ overStrip b i₁ t₁ c₁ 1
  /-- The lower strand. -/
  underPiece : IsPiece φ underStrip b i₂ t₂ c₂ (-1)
  /-- There is nothing else in the cube. -/
  inter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)

namespace IsCubeCrossing

variable {bp bm : Fin n → ℝ × ℝ → R3} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
  (h : IsCubeCrossing J φ bp i₁ i₂ t₁ c₁ t₂ c₂)
include h

/-- A centre line in the cube is on one of the two strands. -/
theorem core_cases (hp : IsBandsIn F bp) {i : Fin n} {s : ℝ}
    (hs : bp i (s, 0) ∈ φ '' standardBall) :
    ∃ x ∈ Icc (-3 : ℝ) 3,
      (i = i₁ ∧ bp i (s, 0) = φ (overStrip (x, 0)) ∧ ∃ k : ℤ, s = t₁ + c₁ * x + k) ∨
        (i = i₂ ∧ bp i (s, 0) = φ (underStrip (x, 0)) ∧ ∃ k : ℤ, s = t₂ + c₂ * x + k) := by
  obtain ⟨y, hy, hye⟩ := hs
  rcases Fibred.exists_strand_of_core_eq hp.1 h.chart.injOn abs_one (show |(-1 : ℝ)| = 1 by simp)
    h.overPiece h.underPiece h.inter hy hye.symm with ⟨x, hx, rfl, rfl, k, hk⟩ |
        ⟨x, hx, rfl, rfl, k, hk⟩
  · exact ⟨x, hx, Or.inl ⟨rfl, hye.symm, -k, by push_cast; linarith⟩⟩
  · exact ⟨x, hx, Or.inr ⟨rfl, hye.symm, -k, by push_cast; linarith⟩⟩

/-- **The centre lines in the cube** are the arcs of the crossing run forward, and the bands are
upright there. -/
theorem core_data (hp : IsBandsIn F bp) {i : Fin n} {s : ℝ}
    (hs : bp i (s, 0) ∈ φ '' standardBall) :
    ∃ r x, crossArcs r x ∈ standardBall ∧ bp i (s, 0) = φ (crossArcs r x) ∧
      (∃ l : ℝ, 0 < l ∧
        deriv (level bp 0 i) s = l • fderiv ℝ φ (crossArcs r x) (deriv (crossArcs r) x)) ∧
      0 < area J bp i s ∧
      0 < fderiv ℝ J (bp i (s, 0)) (deriv (level bp 0 i) s) 0 +
        fderiv ℝ J (bp i (s, 0)) (deriv (level bp 0 i) s) 1 := by
  obtain ⟨x, hx, ⟨rfl, hpt, k, hk⟩ | ⟨rfl, hpt, k, hk⟩⟩ := h.core_cases hp hs
  · obtain ⟨d1, -, -, -, d5, -, -, -⟩ := deriv_strip_slices 0 x
    have hb := overStrip_mem_standardBall (p := (x, 0)) ⟨hx, by norm_num⟩
    obtain ⟨-, eT, eA, eS⟩ := h.chart.piece_data hp contDiff_overStrip
      (fun y hy => overStrip_mem_standardBall ⟨hy, by norm_num⟩) h.pos₁.ne' one_ne_zero h.overPiece
          hx hk
    rw [d1] at eT eA
    rw [d5] at eS
    have e0 : overStrip (x, 0) = crossArcs 0 x := by
      simp [crossArcs, Knot.overArc, overStrip]
    have e1 : deriv (crossArcs 0) x = vec 1 0 (deriv hill x) := (hasDerivAt_crossArcs x).1.deriv
    refine ⟨0, x, e0 ▸ hb, e0 ▸ hpt, ⟨_, inv_pos.2 h.pos₁, by rw [eT, e0, e1]⟩, ?_, ?_⟩
    · rw [area, flatArea, eA, eS]
      simp [h.pos₁]
    · rw [eA]
      simp [h.pos₁]
  · obtain ⟨-, d2, -, -, -, d6, -, -⟩ := deriv_strip_slices 0 x
    have hb := underStrip_mem_standardBall (p := (x, 0)) ⟨hx, by norm_num⟩
    obtain ⟨-, eT, eA, eS⟩ := h.chart.piece_data hp contDiff_underStrip
      (fun y hy => underStrip_mem_standardBall ⟨hy, by norm_num⟩) h.pos₂.ne' (by norm_num)
          h.underPiece
      hx hk
    rw [d2] at eT eA
    rw [d6] at eS
    have e0 : underStrip (x, 0) = crossArcs 1 x := by
      simp [crossArcs, Knot.underArc, underStrip]
    have e1 : deriv (crossArcs 1) x = vec 0 1 (-deriv hill x) :=
      (hasDerivAt_crossArcs x).2.deriv
    refine ⟨1, x, e0 ▸ hb, e0 ▸ hpt, ⟨_, inv_pos.2 h.pos₂, by rw [eT, e0, e1]⟩, ?_, ?_⟩
    · rw [area, flatArea, eA, eS]
      simp [h.pos₂]
    · rw [eA]
      simp [h.pos₂]

/-- The crossing is upright. -/
theorem standsUp (hp : IsBandsIn F bp) : StandsUp J (φ '' standardBall) bp := fun _ _ hs => by
  obtain ⟨_, _, _, _, _, ha, _⟩ := h.core_data hp hs
  exact ha

/-- A band of the crossing which meets the cube has its middle there. -/
theorem mid_mem (hp : IsBandsIn F bp) {j : Fin n} {x t : ℝ} (ht : |t| ≤ 1)
    (hm : bp j (x, t) ∈ φ '' standardBall) : bp j (x, 0) ∈ φ '' standardBall := by
  have hmem : bp j (x, t) ∈ bandSet bp ∩ φ '' standardBall := ⟨⟨j, x, t, ht, rfl⟩, hm⟩
  rw [h.inter] at hmem
  obtain ⟨p, ⟨hp', hpb⟩, hpe⟩ := hmem
  rcases hp' with ⟨hy, hz⟩ | ⟨hy, hz⟩
  · have hr : 4 * p 1 ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hy; constructor <;> linarith [hy.1, hy.2]
    have e := h.overPiece _ (abs_le.1 (hpb 0)) _ hr
    have eq : overStrip (p 0, 4 * p 1) = p := by ext k; fin_cases k <;> simp [hz]
    rw [eq, hpe] at e
    obtain ⟨rfl, -, k, hk⟩ := hp.1.2.2.2.1 _ j _ _ _ _
      (by rw [abs_mul, abs_one, one_mul]; exact abs_le.2 hr) ht e
    rw [hk, hp.1.apply_add_int]
    have := h.overPiece _ (abs_le.1 (hpb 0)) 0 (by norm_num)
    rw [mul_zero] at this
    exact ⟨_, overStrip_mem_standardBall ⟨abs_le.1 (hpb 0), by norm_num⟩, this.symm⟩
  · have hr : 4 * p 0 ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hy; constructor <;> linarith [hy.1, hy.2]
    have e := h.underPiece _ (abs_le.1 (hpb 1)) _ hr
    have eq : underStrip (p 1, 4 * p 0) = p := by ext k; fin_cases k <;> simp [hz]
    rw [eq, hpe] at e
    obtain ⟨rfl, -, k, hk⟩ := hp.1.2.2.2.1 _ j _ _ _ _
      (by rw [abs_mul]; simpa using abs_le.2 hr) ht e
    rw [hk, hp.1.apply_add_int]
    have := h.underPiece _ (abs_le.1 (hpb 1)) 0 (by norm_num)
    rw [mul_zero] at this
    exact ⟨_, underStrip_mem_standardBall ⟨abs_le.1 (hpb 1), by norm_num⟩, this.symm⟩

/-- **The opposite crossing**: its centre lines in the cube are the mirrored arcs run forward,
and it follows the crossing. -/
theorem core_data_mirror (hp : IsBandsIn F bp) (hm : IsBandsIn F bm)
    (hover : IsPiece φ oppositeUnderStrip bm i₁ t₁ c₁ 1)
    (hunder : IsPiece φ oppositeOverStrip bm i₂ t₂ c₂ (-1))
    (hout : ∀ i s t, |t| ≤ 1 → bp i (s, t) ∉ φ '' standardBall → bm i (s, t) = bp i (s, t)) :
    Follows J (φ '' standardBall) bp bm ∧
      (∀ i s, bm i (s, 0) ∈ φ '' standardBall →
        ∃ r x, Knot.mirrorMap (crossArcs r x) ∈ standardBall ∧
          bm i (s, 0) = φ (Knot.mirrorMap (crossArcs r x)) ∧ ∃ l : ℝ, 0 < l ∧
            deriv (level bm 0 i) s = l • fderiv ℝ φ (Knot.mirrorMap (crossArcs r x))
              (deriv (fun y => Knot.mirrorMap (crossArcs r y)) x)) ∧
      (∀ j s, bp j (s, 0) ∉ φ '' standardBall → bm j (s, 0) = bp j (s, 0)) := by
  have hcore : ∀ j s, bp j (s, 0) ∉ φ '' standardBall → bm j (s, 0) = bp j (s, 0) :=
    fun j s => hout j s 0 abs_zero_le_one
  have ho : ∀ x ∈ Icc (-3 : ℝ) 3, oppositeUnderStrip (x, 0) ∈ standardBall := fun x hx => by
    rw [Skein.mem_standardBall_iff]
    simp [oppositeUnderStrip, abs_le, hx.1, hx.2]
    constructor <;> linarith [hill_le_one x, hill_nonneg x]
  have hu : ∀ x ∈ Icc (-3 : ℝ) 3, oppositeOverStrip (x, 0) ∈ standardBall := fun x hx => by
    rw [Skein.mem_standardBall_iff]
    simp [oppositeOverStrip, abs_le, hx.1, hx.2]
    constructor <;> linarith [hill_le_one x, hill_nonneg x]
  have key : ∀ i s, bp i (s, 0) ∈ φ '' standardBall →
      bm i (s, 0) ∈ φ '' standardBall ∧ 0 < area J bm i s ∧
        ∃ r x, Knot.mirrorMap (crossArcs r x) ∈ standardBall ∧
          bm i (s, 0) = φ (Knot.mirrorMap (crossArcs r x)) ∧ ∃ l : ℝ, 0 < l ∧
            deriv (level bm 0 i) s = l • fderiv ℝ φ (Knot.mirrorMap (crossArcs r x))
              (deriv (fun y => Knot.mirrorMap (crossArcs r y)) x) := by
    intro i s hs
    obtain ⟨x, hx, ⟨rfl, -, k, hk⟩ | ⟨rfl, -, k, hk⟩⟩ := h.core_cases hp hs
    · obtain ⟨-, -, d3, -, -, -, d7, -⟩ := deriv_strip_slices 0 x
      obtain ⟨ep, eT, eA, eS⟩ := h.chart.piece_data hm contDiff_oppositeStrips.1 ho h.pos₁.ne'
        one_ne_zero hover hx hk
      rw [d3] at eT eA
      rw [d7] at eS
      have e0 : (fun y => Knot.mirrorMap (crossArcs 0 y)) = fun y => oppositeUnderStrip (y, 0) :=
        funext fun y => by
          ext m; fin_cases m <;>
            simp [Knot.mirrorMap_apply, crossArcs, Knot.overArc, oppositeUnderStrip]
      refine ⟨ep ▸ mem_image_of_mem φ (ho x hx), ?_, 0, x, ?_, ?_, c₁⁻¹, inv_pos.2 h.pos₁, ?_⟩
      · rw [area, flatArea, eA, eS]
        simp [h.pos₁]
      · rw [congrFun e0 x]; exact ho x hx
      · rw [congrFun e0 x]; exact ep
      · rw [congrFun e0 x, e0, d3]; exact eT
    · obtain ⟨-, -, -, d4, -, -, -, d8⟩ := deriv_strip_slices 0 x
      obtain ⟨ep, eT, eA, eS⟩ := h.chart.piece_data hm contDiff_oppositeStrips.2 hu h.pos₂.ne'
        (by norm_num) hunder hx hk
      rw [d4] at eT eA
      rw [d8] at eS
      have e0 : (fun y => Knot.mirrorMap (crossArcs 1 y)) = fun y => oppositeOverStrip (y, 0) :=
        funext fun y => by
          ext m; fin_cases m <;>
            simp [Knot.mirrorMap_apply, crossArcs, Knot.underArc, oppositeOverStrip]
      refine ⟨ep ▸ mem_image_of_mem φ (hu x hx), ?_, 1, x, ?_, ?_, c₂⁻¹, inv_pos.2 h.pos₂, ?_⟩
      · rw [area, flatArea, eA, eS]
        simp [h.pos₂]
      · rw [congrFun e0 x]; exact hu x hx
      · rw [congrFun e0 x]; exact ep
      · rw [congrFun e0 x, e0, d4]; exact eT
  refine ⟨fun i s => ?_, fun i s hs => ?_, hcore⟩
  · by_cases hs : bp i (s, 0) ∈ φ '' standardBall
    · exact Or.inl ⟨(key i s hs).1, (key i s hs).2.1⟩
    refine Or.inr ⟨i, 0, 1, one_pos, ?_⟩
    filter_upwards [(hp.contDiff i).continuous.continuousAt.eventually
        (h.chart.isClosed_cube.isOpen_compl.mem_nhds hs),
      continuous_snd.abs.continuousAt.eventually
        (Iio_mem_nhds (show |((s, (0 : ℝ)) : ℝ × ℝ).2| < 1 by simp))] with q hq hq2
    simpa using hout i q.1 q.2 hq2.le hq
  · exact (key i s (by_contra fun hn => hn (hcore i s hn ▸ hs))).2.2

end IsCubeCrossing

end SkeinStructure.BandBridge
