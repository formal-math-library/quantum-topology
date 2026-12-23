/-
Smooth families of framed links and isotopies of framed links given by bands.
-/
import Canon.Bridge.Proofs.Skein.LinkImage
import Canon.Lemmas.Skein.BandCoreKnot
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Skein.ThreadUnion
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smooth families of framed links and isotopies of bands

`Canon.FramedLink.IsSmoothFamily` describes a framed link moving in time by curves with a vector
field along each of them; `Skein.IsFramedLinkIsotopy` describes it by embedded bands in the
interior of the manifold.  The isotopies are the smooth families in the interior: a family of
curves with vector fields is smooth in the first sense and stays in the interior exactly when,
over every compact interval of times, it consists of the cores of an isotopy in the second sense,
each with a fixed positive multiple of the derivative across the band.  A smooth family that meets
the boundary therefore has no counterpart among the isotopies of bands, and in a manifold without
boundary the two notions agree.

## Main results

* `Published3.Links.SmoothFamily.isSmoothFamily_and_isInteriorPoint_iff`: the isotopies of bands
  are the smooth families in the interior.
* `Published3.Links.SmoothFamily.isSmoothFamily_iff`: the two notions agree in a manifold without
  boundary.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Published3.Links.SmoothFamily

/-- The smooth transition function has a smooth right inverse over the interval from `1 / 3` to
`2 / 3`, written with a time running from `1` to `2`. -/
theorem exists_smoothTransition_eq :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ t ∈ Icc (1 : ℝ) 2, Real.smoothTransition (θ t) = t / 3 := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ρ : ℝ → ℝ := fun t => 1 / 2 + (t / 3 - 1 / 2) * f t
  have hρ : ContDiff ℝ ∞ ρ := by
    have hf : ContDiff ℝ ∞ f := f.contDiff
    exact contDiff_const.add (((contDiff_id.div_const 3).sub contDiff_const).mul hf)
  have hb : ∀ t, 0 < ρ t ∧ 0 < 1 - ρ t := by
    intro t
    have hle : |(t / 3 - 1 / 2) * f t| ≤ 1 / 3 := by
      by_cases ht : t ∈ Metric.ball (3 / 2 : ℝ) 1
      · rw [Metric.mem_ball, Real.dist_eq] at ht
        rw [abs_mul, abs_of_nonneg (f.nonneg' t)]
        have h1 : |t / 3 - 1 / 2| ≤ 1 / 3 := by
          rw [show t / 3 - 1 / 2 = (t - 3 / 2) / 3 by ring, abs_div]
          norm_num
          linarith
        calc _ ≤ 1 / 3 * 1 := mul_le_mul h1 f.le_one (f.nonneg' t) (by norm_num)
          _ = 1 / 3 := mul_one _
      · rw [f.zero_of_le_dist (by simpa [Metric.mem_ball] using ht), mul_zero, abs_zero]
        norm_num
    obtain ⟨h1, h2⟩ := abs_le.1 hle
    simp only [ρ]
    constructor <;> linarith
  let L : ℝ → ℝ := fun t => Real.log (ρ t / (1 - ρ t))
  have hL : ContDiff ℝ ∞ L :=
    (hρ.div (contDiff_const.sub hρ) fun t => (hb t).2.ne').log
      fun t => (div_pos (hb t).1 (hb t).2).ne'
  have hS : ∀ x : ℝ, |x| < √(x ^ 2 + 4) := fun x =>
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  have hSq : ∀ x : ℝ, √(x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := fun x => Real.sq_sqrt (by positivity)
  have hpos : ∀ x : ℝ, 0 < √(x ^ 2 + 4) + 2 - x := fun x => by
    linarith [hS x, le_abs_self x]
  refine ⟨fun t => 2 / (√(L t ^ 2 + 4) + 2 - L t), ?_, fun t ht => ?_⟩
  · refine contDiff_const.div (((((hL.pow 2).add contDiff_const).sqrt fun t => ?_).add
      contDiff_const).sub hL) fun t => (hpos _).ne'
    positivity
  · have hρt : ρ t = t / 3 := by
      have : f t = 1 := f.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [ht.1, ht.2])
      simp only [ρ, this]
      ring
    set x := L t with hx
    set S := √(x ^ 2 + 4) with hSdef
    have h1 : 0 < S - x := by linarith [hS x, le_abs_self x]
    have h2 : 0 < S + 2 - x := hpos x
    have hθ : 0 < 2 / (S + 2 - x) := by positivity
    have hθ' : 1 - 2 / (S + 2 - x) = (S - x) / (S + 2 - x) := by
      field_simp
      ring
    have hθ1 : 0 < 1 - 2 / (S + 2 - x) := hθ' ▸ div_pos h1 h2
    have hinv : (1 - 2 / (S + 2 - x))⁻¹ - (2 / (S + 2 - x))⁻¹ = x := by
      rw [hθ', inv_div, inv_div]
      field_simp
      nlinarith [hSq x]
    have hexp : Real.exp x = ρ t / (1 - ρ t) := Real.exp_log (div_pos (hb t).1 (hb t).2)
    rw [← hρt, Real.smoothTransition, expNegInvGlue, expNegInvGlue, if_neg hθ.not_ge,
      if_neg hθ1.not_ge]
    have hq : Real.exp (-(2 / (S + 2 - x))⁻¹) =
        Real.exp (-(1 - 2 / (S + 2 - x))⁻¹) * (ρ t / (1 - ρ t)) := by
      rw [← hexp, ← Real.exp_add]
      congr 1
      linarith
    have h3 := (Real.exp_pos (-(1 - 2 / (S + 2 - x))⁻¹)).ne'
    have h4 := (hb t).2.ne'
    rw [hq]
    generalize Real.exp (-(1 - 2 / (S + 2 - x))⁻¹) = e at h3
    generalize ρ t = r at h4
    have h5 : e * (r / (1 - r)) + e = e / (1 - r) := by
      field_simp
      ring
    rw [h5]
    field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative across a thinner band. -/
theorem tangentMap_thinBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i : Fin n}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) (w c x : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) I (Skein.thinBand w b i) ⟨(x, 0), ((0 : ℝ), c)⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(x, 0), ((0 : ℝ), w * c)⟩ := by
  have hd := Skein.hasFDerivAt_widthAffine 0 w (x, 0)
  have h := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
    (f := Skein.widthAffine 0 w) (g := b i) ⟨(x, 0), ((0 : ℝ), c)⟩
    (hb.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  refine h.trans (congrArg (tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i)) ?_)
  refine Bundle.TotalSpace.ext (by simp [tangentMap]) (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Skein.widthAffine 0 w) (x, 0) ((0 : ℝ), c) = (0, w * c)
  rw [mfderiv_eq_fderiv, hd.fderiv]
  rfl

/-- The cores of a smooth family of maps of the strip, with a multiple of the derivative across
them, depend smoothly on time and parameter. -/
theorem contMDiff_tangentMap_core [IsManifold I ∞ M] {g : ℝ → ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => g p.1 p.2) (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ =>
      tangentMap 𝓘(ℝ, ℝ × ℝ) I (g p.1) ⟨(p.2, 0), ((0 : ℝ), c)⟩ := by
  let Ψ : ℝ × ℝ × ℝ → M := fun p => g p.1 p.2
  have hd : ∀ v (q : ℝ × ℝ), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Ψ (v, q) ((0 : ℝ), (0 : ℝ), c) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (g v) q ((0 : ℝ), c) := by
    intro v q
    have hι : HasFDerivAt (fun z : ℝ × ℝ => (v, z)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) q :=
      (hasFDerivAt_const v q).prodMk (hasFDerivAt_id q)
    have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I Ψ (v, q) from
      hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp q hι.hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun h ((0 : ℝ), c)).symm
  have hsec : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ fun p : ℝ × ℝ =>
      (⟨(p.1, p.2, 0), ((0 : ℝ), (0 : ℝ), c)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
    Skein.OtherBridge.contMDiff_tangentBundle_mk
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)) contDiff_const
  refine ((hg.contMDiff_tangentMap (by simp)).comp hsec).congr fun p => ?_
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (hd _ _).symm)

/-- A smooth family of bands is an isotopy of framed links. -/
theorem isFramedLinkIsotopy_of_isBandFamily [IsManifold I ∞ M] [T2Space M] {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2)
    (hband : ∀ t ∈ Icc (1 : ℝ) 2, Skein.IsBandFamily I (G t)) : Skein.IsFramedLinkIsotopy I G := by
  refine ⟨hG, hband, fun j => ⟨_, _, ?_, fun t ht => ?_, rfl, rfl⟩⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2, q.1 / (2 * Real.pi), (0 : ℝ)) :=
      contDiff_snd.prodMk ((contDiff_fst.div_const _).prodMk contDiff_const)
    exact ((hG j).comp hf.contMDiff).contMDiffOn
  · obtain ⟨K, hK⟩ := (hband t ht).exists_coreKnot j
    exact ⟨K, funext hK⟩

/-- **Isotopies of bands are smooth families in the interior.**  A family `Φ` of closed curves with
vector fields is a smooth family of framed links and stays in the interior of the manifold if and
only if, over every interval of times `[a, b]`, it consists of the cores of the bands of an isotopy
of framed links `G`, with a constant positive multiple of the derivatives across the bands; the
time `t` of `G`, which runs from `1` to `2`, is the time `a + (t - 1) * (b - a)` of `Φ`. -/
theorem isSmoothFamily_and_isInteriorPoint_iff [IsManifold I ∞ M] [T2Space M]
    [FiniteDimensional ℝ E] {n : ℕ} (Φ : Fin n → ℝ × ℝ → TangentBundle I M) :
    (Canon.FramedLink.IsSmoothFamily Φ ∧ ∀ i p, I.IsInteriorPoint (Φ i p).proj) ↔
      ∀ a b : ℝ, a < b →
        ∃ (G : ℝ → Fin n → ℝ × ℝ → M) (c : ℝ), 0 < c ∧ Skein.IsFramedLinkIsotopy I G ∧
          ∀ t ∈ Icc (1 : ℝ) 2, ∀ i x,
            tangentMap 𝓘(ℝ, ℝ × ℝ) I (G t i) ⟨(x, 0), ((0 : ℝ), c)⟩ =
              Φ i (a + (t - 1) * (b - a), x) := by
  constructor
  · rintro ⟨h, hint⟩ a b _
    obtain ⟨θ, hθ, hθt⟩ := exists_smoothTransition_eq
    have hα : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((a + (3 * p.1 - 1) * (b - a), p.2) : ℝ × ℝ) := by
      fun_prop
    obtain ⟨B, hB, hBg⟩ := Skein.OtherBridge.exists_germ_family
      (fun i (p : ℝ × ℝ) => Φ i (a + (3 * p.1 - 1) * (b - a), p.2))
      (fun i => (h.1 i).comp hα.contMDiff) (fun v _ => h.2 (a + (3 * v - 1) * (b - a)))
      (fun i _ _ _ => hint i _)
    have hθ' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((θ p.1, p.2) : ℝ × ℝ × ℝ) :=
      (hθ.comp contDiff_fst).prodMk contDiff_snd
    have hθ1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((θ (1 + p.1), p.2) : ℝ × ℝ × ℝ) :=
      (hθ.comp (contDiff_const.add contDiff_fst)).prodMk contDiff_snd
    obtain ⟨w, hw, hband⟩ := Skein.exists_pos_forall_isBandFamily_thinBand
      (Φ := fun u => B (θ (1 + u))) (fun i => (hB i).comp hθ1.contMDiff) fun u _ => (hBg _).1
    refine ⟨fun t => Skein.thinBand w (B (θ t)), w⁻¹, inv_pos.2 hw,
      isFramedLinkIsotopy_of_isBandFamily (fun i => ?_) (fun t ht => ?_), fun t ht i x => ?_⟩
    · have hw' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((θ p.1, p.2.1, 0 + w * p.2.2) : ℝ × ℝ × ℝ) := by
        fun_prop
      exact (hB i).comp hw'.contMDiff
    · simpa using hband (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ w hw le_rfl
    · rw [tangentMap_thinBand ((hBg _).1.1 i), mul_inv_cancel₀ hw.ne', (hBg _).2, hθt t ht]
      congr 3
      ring
  · intro h
    have hloc : ∀ s : ℝ, ∃ (G : ℝ → Fin n → ℝ × ℝ → M) (c : ℝ), 0 < c ∧
        Skein.IsFramedLinkIsotopy I G ∧ ∀ t ∈ Icc (s - 1) (s + 1), ∀ i x,
          tangentMap 𝓘(ℝ, ℝ × ℝ) I (G (1 + (t - (s - 1)) / 2) i) ⟨(x, 0), ((0 : ℝ), c)⟩ =
            Φ i (t, x) := fun s => by
      obtain ⟨G, c, hc, hG, hΦ⟩ := h (s - 1) (s + 1) (by linarith)
      refine ⟨G, c, hc, hG, fun t ht i x => ?_⟩
      rw [hΦ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      congr 2
      ring
    refine ⟨⟨fun i p => ?_, fun s => ?_⟩, fun i p => ?_⟩
    · obtain ⟨G, c, hc, hG, hΦ⟩ := hloc p.1
      have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((1 + (q.1 - (p.1 - 1)) / 2, q.2) : ℝ × ℝ) := by
        fun_prop
      refine ((contMDiff_tangentMap_core (g := fun t => G t i) (hG.1 i) c).comp
        hsm.contMDiff p).congr_of_eventuallyEq ?_
      have hn : Icc (p.1 - 1) (p.1 + 1) ∈ 𝓝 p.1 := Icc_mem_nhds (by linarith) (by linarith)
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hn] with q hq
      exact (hΦ q.1 hq i q.2).symm
    · obtain ⟨G, c, hc, hG, hΦ⟩ := hloc s
      have hs : s ∈ Icc (s - 1) (s + 1) := ⟨by linarith, by linarith⟩
      have hb := (hG.2.1 (1 + (s - (s - 1)) / 2) ⟨by linarith, by linarith⟩).isBandGerm
      obtain ⟨hband, -⟩ :=
        Skein.OtherBridge.exists_isGermOf_of_isBandGerm (Skein.IsBandGerm.thinBand hb hc.ne')
      convert hband using 3 with i x
      rw [tangentMap_thinBand (hb.1 i), mul_one]
      exact (hΦ s hs i x).symm
    · obtain ⟨G, c, hc, hG, hΦ⟩ := hloc p.1
      rw [← hΦ p.1 ⟨by linarith, by linarith⟩ i p.2]
      exact (hG.2.1 _ ⟨by linarith, by linarith⟩).2.2.2.2 i p.2 0 (by simp)

/-- **Smooth families of framed links and isotopies of bands.**  In a manifold without boundary,
the smooth families of framed links are exactly the families that consist, over every interval of
times `[a, b]`, of the cores of an isotopy of bands as in
`isSmoothFamily_and_isInteriorPoint_iff`. -/
theorem isSmoothFamily_iff [IsManifold I ∞ M] [T2Space M]
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] {n : ℕ}
    (Φ : Fin n → ℝ × ℝ → TangentBundle I M) :
    Canon.FramedLink.IsSmoothFamily Φ ↔ ∀ a b : ℝ, a < b →
      ∃ (G : ℝ → Fin n → ℝ × ℝ → M) (c : ℝ), 0 < c ∧ Skein.IsFramedLinkIsotopy I G ∧
        ∀ t ∈ Icc (1 : ℝ) 2, ∀ i x,
          tangentMap 𝓘(ℝ, ℝ × ℝ) I (G t i) ⟨(x, 0), ((0 : ℝ), c)⟩ =
            Φ i (a + (t - 1) * (b - a), x) :=
  ⟨fun h => (isSmoothFamily_and_isInteriorPoint_iff Φ).1
    ⟨h, fun _ _ => BoundarylessManifold.isInteriorPoint⟩,
    fun h => ((isSmoothFamily_and_isInteriorPoint_iff Φ).2 h).1⟩

end Published3.Links.SmoothFamily
