/-
A monopole of a datum with injective linearisation persists to nearby data.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndPersistence.Pulled
import Canon.Lemmas.SeibergWitten.Cylinder.EndPersistence.SmallZero
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.DecayingNeighbour
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.PieceSign
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.ReadResidual

/-!
# Monopoles persist to nearby data

Let the data move to nearby classes, the weights tending uniformly to zero with their derivatives
and the perturbations to that of the datum.  An adapted monopole of the datum with injective
linearisation, read in the moved frames, has residual tending to zero and linearisations tending
to a bijective one.  So the equations completed by the gauge condition have small zeros there,
which are monopoles; near them are monopoles tending to the reference along the ends.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_persisted_monopoles`: the monopoles.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- A small zero of the completed equations gives a monopole tending to the reference within
twice its norm. -/
private theorem exists_monopole_of_small_zero (hE : P.numEnds ≠ 0) {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    {c : P.carrier → C₇} (hcs : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ c)
    (hclim : Tendsto (fun x => c x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hcR : MemLp (fun x => c x - d.reference x) 2 (frameVolume d.frame))
    (hcR' : ∀ i, MemLp (fun x => frameDeriv d.frame i c x - frameDeriv d.frame i d.reference x) 2
      (frameVolume d.frame))
    {S₄ : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ d.isFrame),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume d.frame) ≤ S₄ * ENNReal.ofReal ‖J‖)
    {B : ℝ≥0} (hB : ∀ x v w, ‖tripleCross d.isFrame u x v w‖ ≤ B * ‖v‖ * ‖w‖)
    (hc : MemLp (linearizationField d.isFrame u c) ∞ (frameVolume d.frame)) {C : ℝ}
    (hCb : ∀ J, ‖J‖ ≤ C * ‖boundedLinearization d.isFrame u c hc J‖)
    (y : ↥(frameSobolevJets V₈ d.isFrame)) (hsmall : C * (B * S₄ * S₄) * ‖y‖ < 1)
    (heq : ∀ᵐ x ∂frameVolume d.frame,
      pairToTripleSpace (seibergWittenAt d.isFrame u (d.form u) x
          (c x, fun i => frameDeriv d.frame i c x)) +
        boundedLinearization d.isFrame u c hc y x +
        endQuadratic (direction d.isFrame u x) (y.1 x).1 (y.1 x).1 = 0) :
    ∃ g : P.carrier → C₇, IsEndMonopole d.isFrame u (d.form u) d.reference g ∧
      Tendsto (fun x => g x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) ∧
      ∃ z : ↥(frameSobolevJets V₈ d.isFrame), ‖z‖ ≤ 2 * ‖y‖ ∧
        ∀ᵐ x ∂frameVolume d.frame, g x - c x = tripleToPair (z.1 x).1 := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have := isOpenPosMeasure_frameVolume d.isFrame
  have hlim : Tendsto c (comap (fun x => d.exhaustion x - max 1 0) atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
    rw [d.comap_exhaustion_sub]
    exact tendsto_sub_nhds_zero_iff.1 (hclim.congr' (((eventually_gt_atTop (0 : ℝ)).comap
      d.exhaustion).mono fun x hx => by rw [d.reference_eq hx]))
  obtain ⟨g, hg, hgy⟩ := exists_isEndMonopole_of_small_zero (he := d.isFrame) (η := d.form u)
    (R := d.reference) ⟨hu.contMDiff, hu.ne_zero⟩ (d.isCylindricalEnd hdu)
    (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne' hlim hc finrank_euclideanSpace_fin
    (fun i j => (d.isSmoothForm_form u).contMDiff_apply_vectorFields
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame i)
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame j))
    (d.integral_form u) hcs hcR hcR' hsob hB hCb y hsmall heq
  rcases eq_or_ne y 0 with rfl | hy
  · have hgc : g = c := Measure.eq_of_ae_eq (by
      filter_upwards [hgy, Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume d.frame)] with x h h0
      rw [h.1, ZeroMemClass.coe_zero, h0]
      simp [Prod.ext_iff]) hg.contMDiff.continuous hcs.continuous
    refine ⟨g, hg, hgc ▸ hclim, 0, by simp, ?_⟩
    filter_upwards [Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume d.frame)] with x h0
    rw [hgc, ZeroMemClass.coe_zero, h0]
    simp [Prod.ext_iff]
  obtain ⟨g', hg', hlim', J, hJ, hJg⟩ :=
    d.exists_decaying_monopole_near hE hu hdu hg (norm_pos_iff.2 hy)
  refine ⟨g', hg', hlim', J + y, (norm_add_le _ _).trans (by linarith), ?_⟩
  filter_upwards [hgy, hJg, Lp.coeFn_add J.1 y.1] with x h1 h2 h3
  rw [Submodule.coe_add, h3, Pi.add_apply, Prod.fst_add, h2, map_add, h1.1]
  simp [Prod.ext_iff]
  constructor <;> abel

variable {α : Type*} {l : Filter α} {S : α → d.Shift}

/-- Configurations which differ by small jets are near in square mean and in `L⁴`. -/
private theorem eLpNorm_le_of_ae_eq {e : Fin 3 → P.Field}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {S₄ : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S₄ * ENNReal.ofReal ‖J‖)
    {h : P.carrier → C₇} {z : ↥(frameSobolevJets V₈ he)}
    (hz : ∀ᵐ x ∂frameVolume e, h x = tripleToPair (z.1 x).1) :
    eLpNorm h 2 (frameVolume e) ≤ ENNReal.ofReal ‖z‖ ∧
      eLpNorm h 4 (frameVolume e) ≤ S₄ * ENNReal.ofReal ‖z‖ := by
  have hle : ∀ᵐ x ∂frameVolume e, ‖h x‖ ≤ ‖(z.1 x).1‖ := hz.mono fun x hx => by
    rw [hx]
    exact max_le (norm_fst_le (z.1 x).1)
      ((norm_fst_le (z.1 x).1.2).trans (norm_snd_le (z.1 x).1))
  refine ⟨(eLpNorm_mono_ae (hle.mono fun x hx => hx.trans (norm_fst_le _))).trans_eq ?_,
    (eLpNorm_mono_ae hle).trans (hsob z)⟩
  rw [show ‖z‖ = ‖z.1‖ from rfl, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

variable {u : P.Field} {f : P.carrier → C₇}

/-- A configuration of the datum read in the moved frames is near it uniformly. -/
private theorem eventually_norm_read_sub_le
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε)
    {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) :
    ∀ ε > 0, ∀ᶠ s in l, ∀ x,
      ‖((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2) - f x‖ ≤ ε := fun ε hε => by
  set δ := ε / (3 * (|K| + 1))
  have hδ : δ * (3 * (|K| + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hδ0 : 0 < δ := by positivity
  filter_upwards [d.eventually_abs_frameMatrix_sub_le hw δ hδ0] with s hs x
  refine max_le (by simp [hε.le]) ((norm_mulVec_sub_le (hs x) _).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left (((norm_snd_le (f x)).trans (hK x)).trans
    (le_abs_self K)) hδ0.le]

/-- A configuration tending to the reference does so in a moved frame. -/
private theorem tendsto_read_sub {T : d.Shift} (hT : ∀ x i, |T.weight x i| ≤ 1 / 12)
    (hflim : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) :
    Tendsto (fun x => ((f x).1, frameMatrix d.isFrame T.frame x *ᵥ (f x).2) - d.reference x)
      (comap d.exhaustion atTop) (𝓝 0) := by
  refine squeeze_zero_norm' (((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono fun x hx => ?_)
    (by simpa using hflim.norm.const_mul 6)
  rw [d.reference_eq hx]
  set v := f x - (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ))
  refine max_le ?_ ?_
  · exact (norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg v) (by norm_num))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    simp only [Prod.snd_sub, sub_zero, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
      (le_of_eq (by simp; ring : ∑ _k : Fin 3, 2 * ‖v‖ = 6 * ‖v‖)))
    rw [norm_mul]
    refine mul_le_mul ((shiftFrame_bounds T.isFrame (hT x)).1 j k) ?_ (norm_nonneg _) zero_le_two
    have hv : ‖v.2 k‖ ≤ ‖v‖ := (norm_le_pi_norm _ k).trans (norm_snd_le v)
    simpa [v] using hv

/-- Functions tending to zero in square mean are eventually members of a family of square
integrable ones, also after a linear map. -/
private theorem exists_memLp_family {ι X V W : Type*} {m : Filter ι} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {μ : ι → Measure X} {a : ι → X → V}
    (hm : ∀ s, AEStronglyMeasurable (a s) (μ s))
    (h : Tendsto (fun s => eLpNorm (a s) 2 (μ s)) m (𝓝 0)) :
    ∃ a' : ι → X → W, (∀ s, MemLp (a' s) 2 (μ s)) ∧
      Tendsto (fun s => eLpNorm (a' s) 2 (μ s)) m (𝓝 0) ∧
      ∀ᶠ s in m, a' s = fun x => L (a s x) := by
  classical
  refine ⟨fun s => if eLpNorm (a s) 2 (μ s) < ⊤ then fun x => L (a s x) else 0, fun s => ?_, ?_,
    (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono fun s hs => if_pos hs⟩
  · dsimp only
    split_ifs with hs
    exacts [L.comp_memLp' ⟨hm s, hs⟩, MemLp.zero]
  · have h' := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := ‖L‖)))
    rw [mul_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
      fun s => ?_
    dsimp only
    split_ifs with hs
    exacts [eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => L.le_opNorm (a s x)) 2,
      by simp]

/-- What exists eventually is chosen at once. -/
private theorem exists_eventually_choice {ι β : Type*} [Nonempty β] {m : Filter ι}
    {p : ι → β → Prop} (h : ∀ᶠ s in m, ∃ b, p s b) : ∃ g : ι → β, ∀ᶠ s in m, p s (g s) :=
  ⟨fun s => Classical.epsilon (p s), h.mono fun _ hs => Classical.epsilon_spec hs⟩

/-- Small solutions unique in one ball form one family tending to zero. -/
private theorem exists_small_family {ι : Type*} {X : ι → Type*} [∀ s, NormedAddCommGroup (X s)]
    {m : Filter ι} {r : ℝ} (hr : 0 < r) {p : ∀ s, X s → Prop}
    (h : ∀ r' > 0, r' ≤ r → ∀ᶠ s in m, ∃ z, ‖z‖ ≤ r' ∧ p s z ∧
      ∀ w, ‖w‖ ≤ r → p s w → w = z) :
    ∃ y : ∀ s, X s, ∀ r' > 0, ∀ᶠ s in m, ‖y s‖ ≤ r' ∧ p s (y s) := by
  refine ⟨fun s => Classical.epsilon fun z => ‖z‖ ≤ r ∧ p s z, fun r' hr' => ?_⟩
  filter_upwards [h (min r r') (lt_min hr hr') (min_le_left _ _)] with s ⟨z, hz, hp, huniq⟩
  obtain ⟨h1, h2⟩ := Classical.epsilon_spec
    (p := fun z => ‖z‖ ≤ r ∧ p s z) ⟨z, hz.trans (min_le_left _ _), hp⟩
  exact ⟨(huniq _ h1 h2) ▸ hz.trans (min_le_right _ _), h2⟩

/-- A vanishing sum in `L²` vanishes almost everywhere. -/
private theorem ae_add_add_eq_zero {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {a : X → V} (ha : MemLp a 2 μ) {T B : Lp V 2 μ}
    (h : ha.toLp a + T + B = 0) : ∀ᵐ x ∂μ, a x + T x + B x = 0 := by
  filter_upwards [ha.coeFn_toLp, Lp.coeFn_add (ha.toLp a + T) B, Lp.coeFn_add (ha.toLp a) T,
    Lp.coeFn_zero V 2 μ] with x h1 h2 h3 h4
  rw [h, h4, Pi.add_apply, h3, Pi.add_apply, h1] at h2
  exact h2.symm

set_option maxHeartbeats 800000 in
/-- The small zeros of the completed equations at the monopole read in the moved frames. -/
private theorem exists_small_zeros (hE : P.numEnds ≠ 0)
    (h12 : ∀ s x i, |(S s).weight x i| ≤ 1 / 12)
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε)
    (hη : ∀ ε > 0, ∀ᶠ s in l, ∀ x (k : Fin 3),
      |(S s).form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
        d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ ε)
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f)
    (hflim : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hfm : MemLp (linearizationField d.isFrame u f) ∞ (frameVolume d.frame))
    (hinj : Function.Injective (boundedLinearization d.isFrame u f hfm))
    {u' : α → P.Field} (hu' : ∀ s, IsEndField (S s).isFrame d.endField (u' s))
    (hdir : ∀ s, direction (S s).isFrame (u' s) = direction d.isFrame u)
    {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K)
    (hcm : ∀ s, MemLp (linearizationField (S s).isFrame (u' s)
      fun x => ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) ∞
      (frameVolume (S s).frame)) :
    ∃ y : ∀ s, ↥(frameSobolevJets V₈ (S s).isFrame), ∀ r' > 0, ∀ᶠ s in l, ‖y s‖ ≤ r' ∧
      ∀ᵐ x ∂frameVolume (S s).frame,
        pairToTripleSpace (seibergWittenAt (S s).isFrame (u' s) (S s).form x
          (((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2),
            fun i => frameDeriv (S s).frame i
              (fun z => ((f z).1, frameMatrix d.isFrame (S s).frame z *ᵥ (f z).2)) x)) +
          boundedLinearization (S s).isFrame (u' s) _ (hcm s) (y s) x +
          endQuadratic (direction (S s).isFrame (u' s) x) ((y s).1 x).1 ((y s).1 x).1 = 0 := by
  classical
  set c : α → P.carrier → C₇ :=
    fun s x => ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)
  have hcs : ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ (c s) := fun s =>
    contMDiff_read (S s).isFrame d.isFrame hf.contMDiff
  have hclose := eventually_linearizationField_le hw hu hdu hu' hdir (c := c) hK
    (d.eventually_norm_read_sub_le hw hK)
  have hbij := bijective_boundedLinearization_of_injective hu hdu
    (Classical.choice (nonempty_outwardField d.isFrame)) hflim hfm hinj
  have hres := d.tendsto_residual_read hE hw hη hu hdu hf hdir
  obtain ⟨S₀, hS₀⟩ := d.exists_eLpNorm_four_le_jet (V := V₈)
  have hb := fun s x => shiftFrame_bounds (S s).isFrame (x := x) (h12 s x)
  obtain ⟨Kq, hKq⟩ := exists_norm_endQuadratic_le
  -- the residuals
  set a : α → P.carrier → TripleSpace := fun s x => pairToTripleSpace
    (seibergWittenAt (S s).isFrame (u' s) (S s).form x
      (c s x, fun i => frameDeriv (S s).frame i (c s) x))
  have hac : ∀ s, Continuous fun x => seibergWittenAt (S s).isFrame (u' s) (S s).form x
      (c s x, fun i => frameDeriv (S s).frame i (c s) x) := fun s =>
    (contMDiff_seibergWittenAt_jet ⟨(hu' s).contMDiff, (hu' s).ne_zero⟩
      (fun i j => (S s).isSmoothForm_form.contMDiff_apply_vectorFields
        (contMDiff_totalSpace_of_isLocalFrameOn (S s).isFrame i)
        (contMDiff_totalSpace_of_isLocalFrameOn (S s).isFrame j))
      (hcs s)).continuous
  obtain ⟨a', ha', ha0, haev⟩ := exists_memLp_family pairToTripleSpace
    (μ := fun s => frameVolume (S s).frame) (fun s => (hac s).aestronglyMeasurable) hres
  -- the zeros
  obtain ⟨Q, r, hQ, hr, hzero⟩ := exists_pulledEndZero_persists (he := d.isFrame) (u := u)
    (u' := u') (fun s => (S s).isFrame) zero_le_two (fun s x => (hb s x).1)
    (fun s x => (hb s x).2.1) (fun s x => (hb s x).2.2.1) (fun s x => (hb s x).2.2.2) hcm hfm
    (fun ε hε => (d.eventually_abs_frameMatrix_sub_le hw ε hε).mono fun s hs => ae_of_all _ hs)
    (fun ε hε => (hclose ε hε).mono fun s hs => ae_of_all _ hs) hbij ha' ha0
    (fun J => (hS₀ J).1)
    (q := fun s x => endQuadratic (direction (S s).isFrame (u' s) x))
    (fun s => (contMDiff_endQuadratic ⟨(hu' s).contMDiff, (hu' s).ne_zero⟩).continuous.aestronglyMeasurable)
    (b := Kq.toNNReal) (fun s x v w => (hKq _ (norm_direction_le_one _ _ x) v w).trans (by
      gcongr
      exact Real.le_coe_toNNReal Kq))
  obtain ⟨y, hy⟩ := exists_small_family hr (p := fun s y => (ha' s).toLp +
      boundedLinearization (S s).isFrame (u' s) (c s) (hcm s) y + Q s y y = 0)
    fun r' h0 hle => (hzero r' h0 hle).mono fun s hs => by
      obtain ⟨z, hz, hp, -, huniq⟩ := hs
      exact ⟨z, hz, hp, huniq⟩
  refine ⟨y, fun r' hr' => ?_⟩
  filter_upwards [haev, hy r' hr'] with s has ⟨hys, heq⟩
  refine ⟨hys, ?_⟩
  filter_upwards [ae_add_add_eq_zero (ha' s) heq, hQ s (y s) (y s)] with x h1 h2
  rw [h2, has] at h1
  exact h1

/-- The monopoles, for data with small weights. -/
private theorem exists_persisted_aux (hE : P.numEnds ≠ 0)
    (h12 : ∀ s x i, |(S s).weight x i| ≤ 1 / 12)
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε)
    (hη : ∀ ε > 0, ∀ᶠ s in l, ∀ x (k : Fin 3),
      |(S s).form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
        d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ ε)
    (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f)
    (hflim : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hfm : MemLp (linearizationField d.isFrame u f) ∞ (frameVolume d.frame))
    (hinj : Function.Injective (boundedLinearization d.isFrame u f hfm)) :
    ∃ (u' : α → P.Field) (g : α → P.carrier → C₇),
      (∀ᶠ s in l, IsEndField (S s).isFrame d.endField (u' s) ∧
        direction (S s).isFrame (u' s) = direction d.isFrame u ∧
        IsEndMonopole (S s).isFrame (u' s) (S s).form d.reference (g s) ∧
        Tendsto (fun x => g s x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) ∧
      Tendsto (fun s => eLpNorm (fun x => g s x -
        ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 2 (frameVolume (S s).frame))
        l (𝓝 0) ∧
      Tendsto (fun s => eLpNorm (fun x => g s x -
        ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 4 (frameVolume (S s).frame))
        l (𝓝 0) := by
  classical
  -- the fields
  choose u' hu's hu'0 hdir using fun s => exists_field_direction
    (contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero)
    (fun x => dotProduct_direction_self d.isFrame u (hu.ne_zero x)) (S s).isFrame
  have hu' : ∀ s, IsEndField (S s).isFrame d.endField (u' s) := fun s => by
    obtain ⟨K, hK, hKu⟩ := hu.exists_compact
    exact ⟨hu's s, hu'0 s, K, hK, fun x hx => by rw [hdir s, (S s).direction_eq]; exact hKu x hx⟩
  have hdu' : ∀ s x, 1 < d.exhaustion x →
      direction (S s).isFrame (u' s) x = direction (S s).isFrame d.endField x := fun s x hx => by
    rw [hdir s, (S s).direction_eq]
    exact hdu x hx
  -- the monopole read in the moved frames
  set c : α → P.carrier → C₇ :=
    fun s x => ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)
  have hcs : ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ (c s) := fun s =>
    contMDiff_read (S s).isFrame d.isFrame hf.contMDiff
  have hclim := fun s => d.tendsto_read_sub (f := f) (T := S s) (h12 s) hflim
  have hconst : ∀ {h : P.carrier → C₇},
      Tendsto (fun x => h x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) →
      Tendsto h (comap d.exhaustion atTop) (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) :=
    fun hh => tendsto_sub_nhds_zero_iff.1 (hh.congr' (((eventually_gt_atTop (0 : ℝ)).comap
      d.exhaustion).mono fun x hx => by rw [d.reference_eq hx]))
  have hcm : ∀ s, MemLp (linearizationField (S s).isFrame (u' s) (c s)) ∞
      (frameVolume (S s).frame) := fun s =>
    ((S s).preData hE).memLp_top_linearizationField_of_tendsto (hdu' s) (hu' s)
      (hcs s).continuous (hconst (hclim s))
  obtain ⟨K, hK⟩ := d.exists_bound_of_tendsto hf.contMDiff.continuous (hconst hflim)
  -- constants
  obtain ⟨S₀, hS₀⟩ := d.exists_eLpNorm_four_le_jet (V := V₈)
  have hb := fun s x => shiftFrame_bounds (S s).isFrame (x := x) (h12 s x)
  obtain ⟨S₄, hsob⟩ : ∃ S₄ : ℝ≥0, ∀ s (J : ↥(frameSobolevJets V₈ (S s).isFrame)),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume (S s).frame) ≤ S₄ * ENNReal.ofReal ‖J‖ :=
    ⟨_, fun s J => eLpNorm_le_of_frames (he := d.isFrame) (S s).isFrame zero_le_two
      (fun x => (hb s x).2.1) (fun x => (hb s x).2.2.1) (fun x => (hb s x).2.2.2) (p := 4)
      (by norm_num) (fun J => (hS₀ J).1) J⟩
  obtain ⟨Kp, hKp0, hKp⟩ := exists_norm_potentialAt_le
  have hcross : ∀ s x v w, ‖tripleCross (S s).isFrame (u' s) x v w‖ ≤
      Kp.toNNReal * ‖v‖ * ‖w‖ := fun s x v w => by
    rw [tripleCross_apply, ← potentialAt_apply, Real.coe_toNNReal _ hKp0]
    exact (hKp _ (norm_direction_le_one _ _ x) _ w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le (norm_fst_le v) ((norm_fst_le v.2).trans (norm_snd_le v)))
        hKp0) (norm_nonneg w))
  -- the zeros
  obtain ⟨y, hy⟩ := d.exists_small_zeros hE h12 hw hη hu hdu hf hflim hfm hinj hu' hdir hK hcm
  -- the bound below
  obtain ⟨C, hC, δ, hδ, hbound⟩ := d.exists_norm_le_of_near hw hu hdu hE hf.contMDiff.continuous
    hflim hfm hinj
  set M := C * ((Kp.toNNReal : ℝ) * S₄ * S₄)
  have hM : 0 ≤ M := by positivity
  have hr' : 0 < 1 / (M + 1) := by positivity
  have key : ∀ᶠ s in l, ∃ g : P.carrier → C₇,
      IsEndMonopole (S s).isFrame (u' s) (S s).form d.reference g ∧
      Tendsto (fun x => g x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) ∧
      eLpNorm (fun x => g x - c s x) 2 (frameVolume (S s).frame) ≤ ENNReal.ofReal (2 * ‖y s‖) ∧
      eLpNorm (fun x => g x - c s x) 4 (frameVolume (S s).frame) ≤
        S₄ * ENNReal.ofReal (2 * ‖y s‖) := by
    filter_upwards [hbound, hy _ hr', d.eventually_read_back_le hw 1 one_pos]
      with s hbd ⟨hys, heq⟩ hback
    obtain ⟨⟨hcR, hcR'⟩, -⟩ := hback f hf.contMDiff hf.memLp_sub hf.memLp_frameDeriv_sub
    have hCb := (hbd (u' s) (c s) (hu' s) (hdir s) (hcs s).continuous (hclim s) (by simp [c])
      (hcm s)).1
    have hsmall : C * ((Kp.toNNReal : ℝ) * S₄ * S₄) * ‖y s‖ < 1 := by
      have h := mul_le_mul_of_nonneg_left hys hM
      refine h.trans_lt ?_
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    obtain ⟨g, hg, hgl, z, hz, hgz⟩ := ((S s).preData hE).exists_monopole_of_small_zero hE (hu' s)
      (hdu' s) (hcs s) (hclim s) hcR hcR' (hsob s) (hcross s) (hcm s) hCb (y s) hsmall heq
    obtain ⟨e2, e4⟩ := eLpNorm_le_of_ae_eq (hsob s) hgz
    exact ⟨g, hg, hgl, e2.trans (ENNReal.ofReal_le_ofReal hz),
      e4.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hz))⟩
  obtain ⟨g, hgs⟩ := exists_eventually_choice key
  have hyn : Tendsto (fun s => ENNReal.ofReal (2 * ‖y s‖)) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero, ← mul_zero (2 : ℝ)]
    refine ENNReal.tendsto_ofReal (Tendsto.const_mul 2 (Metric.tendsto_nhds.2 fun ε hε => ?_))
    filter_upwards [hy (ε / 2) (half_pos hε)] with s hs
    rw [Real.dist_eq, sub_zero, abs_norm]
    exact hs.1.trans_lt (half_lt_self hε)
  refine ⟨u', g, hgs.mono fun s hs => ⟨hu' s, hdir s, hs.1, hs.2.1⟩, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hyn
      (Eventually.of_forall fun _ => zero_le) (hgs.mono fun s hs => hs.2.2.1)
  · have h := ENNReal.Tendsto.const_mul hyn (Or.inr (ENNReal.coe_ne_top (r := S₄)))
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le) (hgs.mono fun s hs => hs.2.2.2)

/-- **Monopoles persist to nearby data.**  An adapted monopole `f` of a field `u` whose
linearisation is injective gives, from some stage on, monopoles of the moved data with the
direction of `u` which tend to the reference along the ends and tend to `f` read in the moved
frames in square mean and in `L⁴`. -/
theorem exists_persisted_monopoles (hE : P.numEnds ≠ 0)
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε)
    (hη : ∀ ε > 0, ∀ᶠ s in l, ∀ x (k : Fin 3),
      |(S s).form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
        d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ ε)
    {u : P.Field} (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f)
    (hflim : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hfm : MemLp (linearizationField d.isFrame u f) ∞ (frameVolume d.frame))
    (hinj : Function.Injective (boundedLinearization d.isFrame u f hfm)) :
    ∃ (u' : α → P.Field) (g : α → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
      (∀ᶠ s in l, IsEndField (S s).isFrame d.endField (u' s) ∧
        direction (S s).isFrame (u' s) = direction d.isFrame u ∧
        IsEndMonopole (S s).isFrame (u' s) (S s).form d.reference (g s) ∧
        Tendsto (fun x => g s x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) ∧
      Tendsto (fun s => eLpNorm (fun x => g s x -
        ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 2 (frameVolume (S s).frame))
        l (𝓝 0) ∧
      Tendsto (fun s => eLpNorm (fun x => g s x -
        ((f x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (f x).2)) 4 (frameVolume (S s).frame))
        l (𝓝 0) := by
  let β := {s : α // ∀ x i, |(S s).weight x i| ≤ 1 / 12}
  have hl : map (Subtype.val : β → α) (comap Subtype.val l) = l :=
    map_comap_of_mem (by
      show range (Subtype.val : {s : α // ∀ x i, |(S s).weight x i| ≤ 1 / 12} → α) ∈ l
      rw [Subtype.range_coe_subtype]
      exact (hw (1 / 12) (by norm_num)).mono fun s hs x i => (hs x i).1)
  obtain ⟨v, k, hev, h2, h4⟩ := d.exists_persisted_aux (l := comap (Subtype.val : β → α) l)
    (S := fun s : β => S s.1) hE (fun s => s.2) (fun ε hε => (hw ε hε).comap _)
    (fun ε hε => (hη ε hε).comap _) hu hdu hf hflim hfm hinj
  refine ⟨Function.extend Subtype.val v fun _ => u, Function.extend Subtype.val k fun _ => f, ?_⟩
  rw [← hl]
  simp only [eventually_map, tendsto_map'_iff, Function.comp_def,
    Subtype.val_injective.extend_apply]
  exact ⟨hev, h2, h4⟩

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
