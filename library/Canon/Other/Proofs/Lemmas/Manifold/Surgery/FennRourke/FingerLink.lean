import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveSegment
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BandPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.ExchangeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.FingerMotion

/-!
# Pushing a finger of a banded component into the tube

The component that is banded to a copy of another one is pushed, in the plane of the band, into a
finger that ends in the nearer arc in coordinates about the other component.

## Main results

* `Canon.SpatialFramedLink.IsBandedAlong.exists_fingerLink`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

open UnknotTube (point horiz)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The finger lies in the square of the band. -/
lemma fingerArc_mem_square {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4) {y : ℝ} (h : |y| ≤ 13 / 2) :
    |(fingerArc d y).re| ≤ 2 ∧ |(fingerArc d y).im| ≤ 2 := by
  obtain ⟨h1, h2⟩ := fingerArc_re_mem hd hd' y
  refine ⟨abs_le.2 ⟨by linarith, h2⟩, ?_⟩
  have key : ∀ z : ℝ, 5 / 2 < z → z ≤ 13 / 2 → |(fingerArc d z).im| ≤ 2 := fun z h₁ h₂ => by
    rcases h₂.eq_or_lt with rfl | h₂
    · rw [fingerArc_of_ge d (by norm_num)]
      norm_num
    · have hf : tailFoot < z := by nlinarith [two_mul_sq_tailFoot_lt, tailFoot_pos]
      have := tailArc_im_mem (d := d) ⟨hf, h₂⟩
      rw [tailArc_eq_fingerArc d (by linarith)] at this
      exact abs_le.2 ⟨by linarith [this.1], this.2.le⟩
  rcases le_or_gt |y| (5 / 2) with h5 | h5
  · rw [fingerArc_of_abs_le d h5]
    have := abs_le.1 (abs_arcTurn_le y)
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  · rcases lt_abs.1 h5 with h' | h'
    · exact key y h' (abs_le.1 h).2
    · simpa [fingerArc_im_neg] using key (-y) h' (by linarith [(abs_le.1 h).1])

/-- A function of period one that is `8 u - 2` up to a period for `-1/16 ≤ u ≤ 9/16`. -/
private lemma exists_arcHeight :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Periodic f 1 ∧
      ∀ u ∈ Icc (-(1 / 16) : ℝ) (9 / 16), f u = 8 * u - 2 := by
  set ψ : ℝ → ℝ := fun t => 8 * t - 2 - 8 * Real.smoothTransition ((t - 5 / 8) * 4)
  have hψ : ContDiff ℝ ∞ ψ := ((contDiff_const.mul contDiff_id).sub contDiff_const).sub
    (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)))
  have hlow : ∀ t ≤ (5 / 8 : ℝ), ψ t = 8 * t - 2 := fun t ht => by
    simp [ψ, Real.smoothTransition.zero_of_nonpos (show (t - 5 / 8) * 4 ≤ 0 by linarith)]
  have hhigh : ∀ t ≥ (7 / 8 : ℝ), ψ t = 8 * t - 10 := fun t ht => by
    simp only [ψ, Real.smoothTransition.one_of_one_le (show 1 ≤ (t - 5 / 8) * 4 by linarith)]
    ring
  have hjoin : ∀ᶠ t in 𝓝 (0 : ℝ), ψ (t + 1) = ψ t := by
    filter_upwards [Ioo_mem_nhds (show (-(1 / 8) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 8 by norm_num)] with t ht
    rw [hlow t (by linarith [ht.2]), hhigh _ (by linarith [ht.1])]
    ring
  refine ⟨periodicContinuation one_pos ψ, contDiff_periodicContinuation one_pos hψ hjoin,
    periodicContinuation_periodic one_pos ψ, fun u hu => ?_⟩
  rcases le_or_gt 0 u with h | h
  · rw [periodicContinuation_eq one_pos ψ ⟨h, by linarith [hu.2]⟩, hlow u (by linarith [hu.2])]
  · rw [← periodicContinuation_periodic one_pos ψ u,
      periodicContinuation_eq one_pos ψ ⟨by linarith [hu.1], by linarith⟩,
      hhigh _ (by linarith [hu.1])]
    ring

/-- A periodic cutoff that is one for `-1/32 ≤ u ≤ 17/32` and positive only for
`-1/16 < u < 9/16`, up to periods. -/
private lemma exists_arcCutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Periodic χ 1 ∧ (∀ u, χ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (-(1 / 32) : ℝ) (17 / 32), χ u = 1) ∧
      ∀ u, 0 < χ u → ∃ k : ℤ, u + k ∈ Ioo (-(1 / 16) : ℝ) (9 / 16) := by
  set a := Real.cos (5 * Real.pi / 8)
  set b := Real.cos (9 * Real.pi / 16)
  have hab : 0 < b - a := sub_pos.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  refine ⟨fun u => Real.smoothTransition ((Real.cos (2 * Real.pi * (u - 1 / 4)) - a) / (b - a)),
    Real.smoothTransition.contDiff.comp (((Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub contDiff_const).div_const _),
    fun u => by simp only [show 2 * Real.pi * (u + 1 - 1 / 4) = 2 * Real.pi * (u - 1 / 4) +
      2 * Real.pi by ring, Real.cos_add_two_pi],
    fun u => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun u hu => ?_,
    fun u hu => ?_⟩
  · refine Real.smoothTransition.one_of_one_le ((one_le_div hab).2 (sub_le_sub_right ?_ _))
    rw [← Real.cos_abs (2 * Real.pi * _), abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hd : |u - 1 / 4| ≤ 9 / 32 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) (abs_nonneg _))
      (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  · refine ⟨-round (u - 1 / 4), ?_⟩
    have hd := abs_sub_round (u - 1 / 4)
    set w := u - 1 / 4 - round (u - 1 / 4) with hw
    have hcos : Real.cos (2 * Real.pi * (u - 1 / 4)) = Real.cos (2 * Real.pi * |w|) := by
      rw [show 2 * Real.pi * (u - 1 / 4) = 2 * Real.pi * w + round (u - 1 / 4) * (2 * Real.pi) by
          rw [hw]; ring, Real.cos_add_int_mul_two_pi, ← Real.cos_abs (2 * Real.pi * w), abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hlt : |w| < 5 / 16 := by
      by_contra h
      push Not at h
      have : Real.cos (2 * Real.pi * |w|) ≤ a := Real.cos_le_cos_of_nonneg_of_le_pi
        (by positivity) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      simp only at hu
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by rw [hcos]; linarith) hab.le)] at hu
      exact lt_irrefl _ hu
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    push_cast
    constructor <;> linarith

namespace SpatialFramedLink

variable {A B : SpatialFramedLink} {e : Fin A.numComponents ≃ Fin B.numComponents}
  {i j : Fin A.numComponents} {ε : ℝ} {φ : E → E}

/-- The banded component pushed into a finger: a link isotopic to the first one, ready to be
exchanged in the coordinates `G`, that outside the tube runs along the banded component outside
the cube and along the two ends of the finger. -/
theorem IsBandedAlong.exists_fingerLink (h : A.IsBandedAlong B e i j ε φ) (g : CircleReparam)
    {G : ℝ → ℂ → E} {d σ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 4) (hσ : σ = 1 ∨ σ = -1)
    (hG : IsFrameMap G) (hemb : IsEmbeddedNear G {p | ‖p.2‖ < 3})
    (haxis : ∀ x, G x 0 = A.curve j (g.toFun x))
    (hhom : AreFramingsHomotopic (fun x => A.curve j (g.toFun x))
      (fun x => A.framing j (g.toFun x)) (frameField G))
    (hclear : ∀ x w, ‖w‖ < 2 → (∀ k, k ≠ j → ∀ t, G x w ≠ A.curve k t) ∧
      ∀ z : ℂ, -2 ≤ z.re → z.re ≤ 1 - d → |z.im| ≤ 2 → G x w ≠ bandPlane φ z)
    (hnear : ∀ y, |y| ≤ 5 / 2 → uncurry G (nearArc y) = bandPlane φ (fingerArc d y) ∧
      IsRaised φ (fingerArc d y) (σ • tubeNormal G (nearArc y))) :
    ∃ (L L' : SpatialFramedLink) (E₁ : Fin A.numComponents ≃ Fin L.numComponents)
      (E₂ : Fin L.numComponents ≃ Fin L'.numComponents),
      A.IsIsotopicUnoriented L ∧ IsTubeExchangeVia G L L' E₂ (E₁ i) (E₁ j) σ ∧
      (∀ k, k ≠ i → k ≠ j →
        L.curve (E₁ k) = A.curve k ∧ L.framing (E₁ k) = A.framing k) ∧
      (L.curve (E₁ j) = fun x => A.curve j (g.toFun x)) ∧
      (L.framing (E₁ j) = fun x => A.framing j (g.toFun x)) ∧
      ∀ u ∈ Icc (1 / 2 : ℝ) 1,
        (∃ y, 2 ≤ |y| ∧ |y| ≤ 13 / 2 ∧ L.curve (E₁ i) u = bandPlane φ (fingerArc d y) ∧
          IsRaised φ (fingerArc d y) (L.framing (E₁ i) u)) ∨
        ∃ t, L.curve (E₁ i) u = A.curve i t ∧ A.curve i t ∉ φ '' bandCube ∧
          L.framing (E₁ i) u = A.framing i t := by
  obtain ⟨hij, -, hs, hi, hd, -, havoid, h1, -, -, -, -, v1, -, -, -, -⟩ := h
  have hφ : IsBandChart φ := ⟨hs, hi, hd⟩
  -- the finger motion
  obtain ⟨T, K, hK, hKb, hT, hTside⟩ := exists_motion_fingerArc hd0 hd1
  obtain ⟨θ, hθ, hθr, hθfix⟩ := hφ.exists_bandMotion T hK hT (show (0 : ℝ) < 1 from one_pos)
  have hfix : ∀ x ∉ φ '' bandCube,
      θ.toFun 1 x = x ∧ fderiv ℝ (θ.toFun 1) x = ContinuousLinearMap.id ℝ E := fun x hx =>
    hθfix x fun ⟨q, ⟨hqK, hq2⟩, e'⟩ => hx ⟨q, fun k => by
      have hn : ‖horiz q‖ < 2 := mem_ball_zero_iff.1 (hKb hqK)
      fin_cases k
      · exact (Complex.abs_re_le_norm (horiz q)).trans hn.le
      · exact (Complex.abs_im_le_norm (horiz q)).trans hn.le
      · exact hq2.trans one_le_two, e'⟩
  set A₁ := A.stage θ 1
  have hkeep : ∀ k, k ≠ i → A₁.curve k = A.curve k ∧ A₁.framing k = A.framing k := fun k hk => by
    have hn : ∀ t, A.curve k t ∉ φ '' bandCube := fun t =>
      disjoint_left.1 (havoid k hk) (mem_range_self t)
    exact ⟨funext fun t => (hfix _ (hn t)).1, funext fun t => by
      show fderiv ℝ (θ.toFun 1) (A.curve k t) (A.framing k t) = _
      rw [(hfix _ (hn t)).2, ContinuousLinearMap.id_apply]⟩
  have hcase : ∀ t, (∃ y, |y| ≤ 13 / 2 ∧ A₁.curve i t = bandPlane φ (fingerArc d y) ∧
      IsRaised φ (fingerArc d y) (A₁.framing i t)) ∨
      A.curve i t ∉ φ '' bandCube ∧ A₁.curve i t = A.curve i t ∧
        A₁.framing i t = A.framing i t := fun t => by
    by_cases ht : A.curve i t ∈ φ '' bandCube
    · obtain ⟨q, hq, e'⟩ := ht
      obtain ⟨hq0, hq1, hq2⟩ : q ∈ bandSide (-1) := h1 ▸ ⟨⟨t, e'.symm⟩, hq⟩
      have hz : (⟨-1, q 1⟩ : ℂ) ∈ bandLeftSide := ⟨q 1, abs_le.1 hq1, rfl⟩
      have hqz : point ⟨-1, q 1⟩ 0 = q := by ext k; fin_cases k <;> simp [point, hq0, hq2]
      have hPz : bandPlane φ ⟨-1, q 1⟩ = A.curve i t := by rw [bandPlane, hqz, e']
      obtain ⟨y, hy, hyT⟩ := (hTside ▸ mem_image_of_mem _ hz : _ ∈ fingerArc d '' _)
      refine Or.inl ⟨y, abs_le.2 hy, ?_, ?_⟩
      · show θ.toFun 1 (A.curve i t) = _
        rw [← hPz, hθ, hyT]
      · show IsRaised φ _ (fderiv ℝ (θ.toFun 1) (A.curve i t) (A.framing i t))
        rw [← hPz, hyT]
        exact hθr _ _ (v1.isRaised (by rw [hqz]; exact ⟨hq, hq2⟩) hPz)
    · obtain ⟨ha, hb⟩ := hfix _ ht
      exact Or.inr ⟨ht, ha, by
        show fderiv ℝ (θ.toFun 1) (A.curve i t) (A.framing i t) = _
        rw [hb, ContinuousLinearMap.id_apply]⟩
  have honto₀ : ∀ y, |y| ≤ 13 / 2 → bandPlane φ (fingerArc d y) ∈ range (A₁.curve i) :=
      fun y hy => by
    obtain ⟨_, ⟨Y, hY, rfl⟩, e'⟩ :=
      (hTside.symm ▸ mem_image_of_mem _ (abs_le.1 hy) : fingerArc d y ∈ T.toFun 1 '' bandLeftSide)
    obtain ⟨⟨t, ht⟩, -⟩ := (h1.symm ▸
      (by simp [bandSideEnd, bandSide, abs_le.2 hY] : bandSideEnd (-1) Y ∈ bandSide (-1)) :
      bandSideEnd (-1) Y ∈ φ ⁻¹' range (A.curve i) ∩ bandCube)
    refine ⟨t, ?_⟩
    show θ.toFun 1 (A.curve i t) = _
    rw [ht, bandSideEnd_eq_point, show φ (point ⟨-1, Y⟩ 0) = bandPlane φ ⟨-1, Y⟩ from rfl, hθ, e']
  -- a parameter that follows the finger
  set ν : ℝ → E := fun u => bandPlane φ (fingerArc d (8 * u - 2))
  have hνd : ∀ u, HasDerivAt ν (fderiv ℝ φ (point (fingerArc d (8 * u - 2)) 0)
      (point ((8 : ℝ) • deriv (fingerArc d) (8 * u - 2)) 0)) u := fun u =>
    hφ.hasDerivAt_bandPlane (((contDiff_fingerArc d).differentiable (by simp) _).hasDerivAt.scomp u
      ((((hasDerivAt_id' u).const_mul (8 : ℝ)).sub_const 2).congr_deriv (mul_one _)))
  have habs : ∀ u ∈ Icc (-(1 / 16) : ℝ) (9 / 16), |8 * u - 2| ≤ 5 / 2 := fun u hu =>
    abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨τ, hτ, hτd, hτν, hτlen⟩ := exists_param_of_mem_range (A₁.smooth i) (A₁.periodic i)
    (A₁.deriv_ne_zero i) (fun s t e' => (A₁.eq_imp i i s t e').2)
    (hφ.contDiff_bandPlane.comp
      ((contDiff_fingerArc d).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    (show (-(1 / 16) : ℝ) < 9 / 16 by norm_num)
    (fun u _ => by
      show deriv ν u ≠ 0
      rw [(hνd u).deriv]
      intro e'
      have h0 := congrArg horiz (hφ.deriv_injective _ (e'.trans (map_zero _).symm))
      rw [UnknotTube.horiz_point] at h0
      exact smul_ne_zero (by norm_num) (deriv_fingerArc_ne_zero hd0 _)
        (h0.trans (Complex.ext (by simp [horiz]) (by simp [horiz]))))
    (fun u _ u' _ e' => by
      have h' : 8 * u - 2 = 8 * u' - 2 := injective_fingerArc hd0 (hφ.injective_bandPlane e')
      linarith)
    (fun u hu => honto₀ _ ((habs u hu).trans (by norm_num)))
  have hfd : ∀ t, deriv (fun t => τ (t - 1 / 16)) t = deriv τ (t - 1 / 16) := fun t =>
    (((hτ.differentiable (by simp) _).hasDerivAt).comp_sub_const t (1 / 16)).deriv
  obtain ⟨η, hη, hηd, hηs, hηiff, hηeq⟩ := exists_degreeOne_eqOn
    (f := fun t => τ (t - 1 / 16)) (hτ.comp (contDiff_id.sub contDiff_const))
    (hτd.imp (fun hp t => (hfd t).symm ▸ hp _) fun hn t => (hfd t).symm ▸ hn _)
    (show (0 : ℝ) < 5 / 8 by norm_num) (by norm_num) (by norm_num; norm_num at hτlen; exact hτlen)
  -- the parameters of the new link
  classical
  let H : Fin A.numComponents → ℝ → ℝ := fun k =>
    if k = i then fun u => η (u + 1 / 16) else if k = j then g.toFun else id
  have hHi : H i = fun u => η (u + 1 / 16) := by simp [H]
  have hHj : H j = g.toFun := by simp [H, hij.symm]
  have hHk : ∀ k, k ≠ i → k ≠ j → H k = id := fun k hk hk' => by simp [H, hk, hk']
  have hH : ∀ k, ContDiff ℝ ∞ (H k) ∧ (∀ t, deriv (H k) t ≠ 0) ∧ Surjective (H k) ∧
      ∀ s t, (∃ n : ℤ, H k t = H k s + n) ↔ ∃ n : ℤ, t = s + n := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · rw [hHi]
      refine ⟨hη.comp (contDiff_id.add contDiff_const), fun t => by
          rw [deriv_comp_add_const]; exact hηd _, fun y => ?_, fun s t => ?_⟩
      · obtain ⟨x, hx⟩ := hηs y
        exact ⟨x - 1 / 16, by simp [hx]⟩
      · refine (hηiff _ _).trans ⟨fun ⟨n, hn⟩ => ⟨n, by linarith⟩, fun ⟨n, hn⟩ => ⟨n, by linarith⟩⟩
    rcases eq_or_ne k j with rfl | hk'
    · rw [hHj]
      refine ⟨g.smooth, fun t => (g.deriv_pos t).ne', g.surjective, fun s t =>
        ⟨fun ⟨n, hn⟩ => ⟨n, g.strictMono.injective (hn.trans (g.map_add_int s n).symm)⟩, ?_⟩⟩
      rintro ⟨n, rfl⟩
      exact ⟨n, g.map_add_int s n⟩
    · rw [hHk k hk hk']
      exact ⟨contDiff_id, fun t => by simp, surjective_id, fun s t => Iff.rfl⟩
  have hstep : ∀ k t, ∃ n : ℤ, H k (t + 1) = H k t + n := fun k t =>
    ((hH k).2.2.2 t (t + 1)).2 ⟨1, by simp⟩
  set c := fun u => A₁.curve i (H i u) with hc
  set w₀ := fun u => A₁.framing i (H i u) with hw₀
  have hcν : ∀ u ∈ Icc (-(1 / 16) : ℝ) (9 / 16), c u = ν u := fun u hu => by
    show A₁.curve i (H i u) = _
    rw [hHi]
    show A₁.curve i (η (u + 1 / 16)) = _
    rw [hηeq ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    simp only [add_sub_cancel_right]
    exact hτν u hu
  have hw₀f : IsFraming c w₀ := (A₁.isFraming i).comp (hH i).1 (hstep i) (A₁.smooth i)
  have hcp : Periodic c 1 := fun t => by
    obtain ⟨n, hn⟩ := hstep i t
    show A₁.curve i (H i (t + 1)) = A₁.curve i (H i t)
    rw [hn]
    simpa using (A₁.periodic i).int_mul n (H i t)
  have hcinj : ∀ s t, c s = c t → ∃ n : ℤ, t = s + n := fun s t e' =>
    ((hH i).2.2.2 s t).1 (A₁.eq_imp i i _ _ e').2
  -- a point of the finger met by the new component
  have hspot : ∀ u y, |y| ≤ 13 / 2 → c u = bandPlane φ (fingerArc d y) →
      IsRaised φ (fingerArc d y) (w₀ u) := fun u y hy e' => by
    rcases hcase (H i u) with ⟨y', -, ha, hb⟩ | ⟨hn, ha, -⟩
    · rw [injective_fingerArc hd0 (hφ.injective_bandPlane (e'.symm.trans ha))]
      exact hb
    · refine absurd ⟨_, (point_mem_bandSquare.2 (fingerArc_mem_square hd0 hd1 hy)).1, ?_⟩ hn
      exact e'.symm.trans ha
  obtain ⟨yh, hyh, hyhp, hyhe⟩ := exists_arcHeight
  obtain ⟨χ, hχ, hχp, hχI, hχ1, hχpos⟩ := exists_arcCutoff
  set N : ℝ → E := fun u => σ • tubeNormal G (nearArc (yh u))
  have hN : ContDiff ℝ ∞ N := (((hG.contDiff.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_nearArc.comp hyh)).clm_apply contDiff_const).const_smul σ
  set w : ℝ → E := fun u => (1 - χ u) • w₀ u + χ u • N u
  -- where the fields are mixed the curve runs in the band and both point above it
  have hmix : ∀ u, 0 < χ u → ∃ (y : ℝ) (v : ℂ), |y| ≤ 13 / 2 ∧
      c u = bandPlane φ (fingerArc d y) ∧
      deriv c u = fderiv ℝ φ (point (fingerArc d y) 0) (point v 0) ∧
      IsRaised φ (fingerArc d y) (w₀ u) ∧ IsRaised φ (fingerArc d y) (N u) := fun u hu => by
    obtain ⟨k, hk⟩ := hχpos u hu
    have hku : c (u + k) = c u := by simpa using hcp.int_mul k u
    have hev : c =ᶠ[𝓝 (u + k)] ν := by
      filter_upwards [Ioo_mem_nhds hk.1 hk.2] with x hx using hcν x (Ioo_subset_Icc_self hx)
    have hder : deriv c u = deriv c (u + k) := by
      rw [← deriv_comp_add_const]
      congr 1
      funext x
      simpa using (hcp.int_mul k x).symm
    have hy := habs (u + k) (Ioo_subset_Icc_self hk)
    have hcu := hku.symm.trans (hcν _ (Ioo_subset_Icc_self hk))
    refine ⟨8 * (u + k) - 2, _, hy.trans (by norm_num), hcu,
      by rw [hder, hev.deriv_eq, (hνd (u + k)).deriv],
      hspot u _ (hy.trans (by norm_num)) hcu, ?_⟩
    have hyu : yh u = 8 * (u + k) - 2 := by
      rw [← hyhe _ (Ioo_subset_Icc_self hk)]
      simpa using (hyhp.int_mul k u).symm
    simp only [N, hyu]
    exact (hnear _ hy).2
  have hmixed : ∀ u r, r ∈ Icc (0 : ℝ) 1 → ∀ D : ℝ, (1 - r) • w₀ u + r • w u ≠ D • deriv c u := by
    intro u r hr D
    refine hφ.combination_ne_smul (hw₀f.ne_smul_deriv u) ?_ hr D
    rcases (hχI u).1.eq_or_lt with h0 | h0
    · exact Or.inl ⟨1, one_pos, by simp [w, ← h0]⟩
    · obtain ⟨y, v, -, -, hd', ha, hb⟩ := hmix u h0
      exact Or.inr ⟨_, v, hd', ha, ha.combination hb (hχI u)⟩
  have hwf : IsFraming c w := by
    refine ⟨((contDiff_const.sub hχ).smul hw₀f.smooth).add (hχ.smul hN), fun u => ?_, fun u D => ?_⟩
    · simp only [w, N, hχp u, hw₀f.periodic u, hyhp u]
    · simpa using hmixed u 1 (by simp) D
  let Fw : Fin A.numComponents → ℝ → E := update (fun k u => A₁.framing k (H k u)) i w
  have hFi : Fw i = w := update_self i w (fun k u => A₁.framing k (H k u))
  have hFk : ∀ k, k ≠ i → Fw k = fun u => A₁.framing k (H k u) := fun k hk =>
    update_of_ne hk w (fun k u => A₁.framing k (H k u))
  let L : SpatialFramedLink :=
    { numComponents := A.numComponents
      curve := fun k u => A₁.curve k (H k u)
      smooth := fun k => (A₁.smooth k).comp (hH k).1
      periodic := fun k t => by
        obtain ⟨n, hn⟩ := hstep k t
        show A₁.curve k (H k (t + 1)) = A₁.curve k (H k t)
        rw [hn]
        simpa using (A₁.periodic k).int_mul n (H k t)
      deriv_ne_zero := fun k t e' => by
        have hd' : HasDerivAt (fun u => A₁.curve k (H k u))
            (deriv (H k) t • deriv (A₁.curve k) (H k t)) t :=
          ((A₁.smooth k).differentiable (by simp) _).hasDerivAt.scomp t
            ((hH k).1.differentiable (by simp) t).hasDerivAt
        rw [hd'.deriv] at e'
        exact smul_ne_zero ((hH k).2.1 t) (A₁.deriv_ne_zero k _) e'
      eq_imp := fun a b s t e' => by
        obtain ⟨rfl, hn⟩ := A₁.eq_imp a b _ _ e'
        exact ⟨rfl, ((hH a).2.2.2 s t).1 hn⟩
      framing := Fw
      isFraming := fun k => by
        rcases eq_or_ne k i with rfl | hk
        · rw [hFi]; exact hwf
        · rw [hFk k hk]
          exact (A₁.isFraming k).comp (hH k).1 (hstep k) (A₁.smooth k) }
  have hLk : ∀ k : Fin A.numComponents, k ≠ i → k ≠ j →
      L.curve k = A.curve k ∧ L.framing k = A.framing k := fun k hk hk' => by
    refine ⟨funext fun u => ?_, funext fun u => ?_⟩
    · show A₁.curve k (H k u) = _
      rw [hHk k hk hk', id, (hkeep k hk).1]
    · show Fw k u = _
      rw [hFk k hk, hHk k hk hk']
      exact congrFun (hkeep k hk).2 u
  have hLj : (L.curve j = fun x => A.curve j (g.toFun x)) ∧
      L.framing j = fun x => A.framing j (g.toFun x) := by
    refine ⟨funext fun u => ?_, funext fun u => ?_⟩
    · show A₁.curve j (H j u) = _
      rw [hHj, (hkeep j hij.symm).1]
    · show Fw j u = _
      rw [hFk j hij.symm, hHj]
      exact congrFun (hkeep j hij.symm).2 _
  have hLi : L.framing i = w := hFi
  have hiso : A.IsIsotopicUnoriented L := by
    refine (isIsotopic_stage A θ).isIsotopicUnoriented.trans
      (isIsotopicUnoriented_of_range_eq_of_ne_smul (F := A.stage θ 1) (G := L) (Equiv.refl _)
        (fun k => ?_) fun k s t e' r hr D => ?_)
    · rintro _ ⟨s, rfl⟩
      obtain ⟨u, hu⟩ := (hH k).2.2.1 s
      exact ⟨u, congrArg (A₁.curve k) hu⟩
    · obtain ⟨-, n, hn⟩ := A₁.eq_imp k k s (H k t) e'
      have hfr : A₁.framing k s = A₁.framing k (H k t) := by
        rw [hn]
        simpa using ((A₁.isFraming k).periodic.int_mul n s).symm
      show (1 - r) • A₁.framing k s + r • L.framing k t ≠ D • deriv (L.curve k) t
      rcases eq_or_ne k i with rfl | hk
      · rw [hfr, hLi]
        exact hmixed t r hr D
      · rw [hfr, show L.framing k t = A₁.framing k (H k t) from
          congrFun (hFk k hk) t, ← add_smul, sub_add_cancel, one_smul]
        exact ((A₁.isFraming k).comp (hH k).1 (hstep k) (A₁.smooth k)).ne_smul_deriv t D
  have hin : ∀ u ∈ Icc (-(1 / 32) : ℝ) (17 / 32), L.curve i u = uncurry G (nearArc (8 * u - 2)) ∧
      L.framing i u = σ • tubeNormal G (nearArc (8 * u - 2)) := fun u hu => by
    have hu' : u ∈ Icc (-(1 / 16) : ℝ) (9 / 16) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨?_, ?_⟩
    · rw [(hnear _ (habs u hu')).1]
      exact hcν u hu'
    · rw [hLi]
      simp only [w, N, hχ1 u hu, sub_self, zero_smul, zero_add, one_smul, hyhe u hu']
  -- outside the nearer arc
  have hfar : ∀ u ∈ Icc (1 / 2 : ℝ) 1, ∀ y, |y| ≤ 13 / 2 → c u = bandPlane φ (fingerArc d y) →
      2 ≤ |y| := fun u hu y hy e' => by
    by_contra h2
    obtain ⟨h2, h2'⟩ := abs_lt.1 (not_le.1 h2)
    have e2 := hcν ((y + 2) / 8) ⟨by linarith, by linarith⟩
    simp only [ν, show 8 * ((y + 2) / 8) - 2 = y by ring] at e2
    obtain ⟨n, hn⟩ := hcinj _ _ (e2.trans e'.symm)
    have h1' : (0 : ℝ) < n := by linarith [hu.1]
    have h2'' : (n : ℝ) < 1 := by linarith [hu.2]
    have : 0 < n := by exact_mod_cast h1'
    have : n < 1 := by exact_mod_cast h2''
    omega
  have hout : ∀ u ∈ Icc (1 / 2 : ℝ) 1,
      (∃ y, 2 ≤ |y| ∧ |y| ≤ 13 / 2 ∧ L.curve i u = bandPlane φ (fingerArc d y) ∧
        IsRaised φ (fingerArc d y) (L.framing i u)) ∨
      ∃ t, L.curve i u = A.curve i t ∧ A.curve i t ∉ φ '' bandCube ∧
        L.framing i u = A.framing i t := fun u hu => by
    rcases hcase (H i u) with ⟨y, hy, ha, hb⟩ | ⟨hn, ha, hb⟩
    · refine Or.inl ⟨y, hfar u hu y hy ha, hy, ha, ?_⟩
      rw [hLi]
      rcases (hχI u).1.eq_or_lt with h0 | h0
      · simpa [w, ← h0] using hb
      · obtain ⟨y', v, -, he, -, hra, hrb⟩ := hmix u h0
        rw [injective_fingerArc hd0 (hφ.injective_bandPlane (he.symm.trans ha))] at hra hrb
        exact hra.combination hrb (hχI u)
    · refine Or.inr ⟨H i u, ha, hn, ?_⟩
      rw [hLi]
      rcases (hχI u).1.eq_or_lt with h0 | h0
      · simpa [w, ← h0] using hb
      · obtain ⟨y, v, hy, he, -⟩ := hmix u h0
        refine absurd ⟨_, (point_mem_bandSquare.2 (fingerArc_mem_square hd0 hd1 hy)).1, ?_⟩ hn
        exact he.symm.trans ha
  obtain ⟨L', E₂, hex⟩ := L.exists_isTubeExchangeVia (i := i) (j := j) hij hσ hG hemb
    (hLj.1.trans (funext fun x => (haxis x).symm)) (by rw [hLj.1, hLj.2]; exact hhom)
    (fun k hk hk' t x z hz e' => (hclear x z hz).1 k hk' t
      (by rw [← (hLk k hk hk').1]; exact e'.symm))
    hin fun u hu x z hz e' => by
      rcases hout u (Ioo_subset_Icc_self hu) with ⟨y, hy, hy', ha, -⟩ | ⟨t, ha, -, -⟩
      · refine (hclear x z hz).2 _ (by linarith [(fingerArc_re_mem hd0 hd1 y).1])
          (fingerArc_re_le hd0 hd1 hy) (fingerArc_mem_square hd0 hd1 hy').2 (e'.symm.trans ha)
      · exact (hclear x z hz).1 i hij t (e'.symm.trans ha)
  exact ⟨L, L', Equiv.refl _, E₂, hiso, hex, hLk, hLj.1, hLj.2, hout⟩

end SpatialFramedLink

end Canon
