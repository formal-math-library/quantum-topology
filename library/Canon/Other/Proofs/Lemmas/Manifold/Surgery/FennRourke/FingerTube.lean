import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BandPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BandTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.ExchangeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.FingerArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.VariableTube

/-!
# Coordinates about a component that follow a band

A component banded to a parallel copy of another one has coordinates about the other one in which
the nearer arc is the finger in the plane of the band and the further one is made of the tail, its
reflection and the part of the copy outside the band.

## Main results

* `Canon.SpatialFramedLink.IsBandedAlong.exists_fingerTube`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The radius of the arcs is at least seven tenths. -/
lemma seven_tenths_le_arcRadius (y : ℝ) : 7 / 10 ≤ arcRadius y := by
  nlinarith [half_le_sq_arcRadius y, arcRadius_pos y]

/-- Up to `|y| = 5/2` the radius of the arcs is at most `5/2`. -/
lemma arcRadius_le_five_halves {y : ℝ} (h : |y| ≤ 5 / 2) : arcRadius y ≤ 5 / 2 := by
  rcases le_or_gt 1 |y| with h1 | h1
  · rwa [arcRadius_of_one_le h1]
  · nlinarith [sq_arcRadius_le h1.le, arcRadius_pos y]

/-- From its foot on the further arc turns at least a twentieth. -/
lemma twentieth_le_arcTurn {y : ℝ} (h : tailFoot ≤ y) : 1 / 20 ≤ arcTurn y := by
  rcases h.eq_or_lt with rfl | h
  · exact arcTurn_tailFoot.ge
  · exact (twentieth_lt_arcTurn h).le

namespace SpatialFramedLink

variable {A B : SpatialFramedLink} {e : Fin A.numComponents ≃ Fin B.numComponents}
  {i j : Fin A.numComponents} {ε : ℝ} {φ : E → E}

/-- Coordinates about the component `j` in which the nearer arc is the finger in the band and the
further arc is made of the tail, its reflection and the rest of the copy. -/
theorem IsBandedAlong.exists_fingerTube (h : A.IsBandedAlong B e i j ε φ) (g : CircleReparam)
    (hup : ∀ x ∈ Icc (-(9 / 20) : ℝ) (9 / 20),
      A.pushOff j ε (g.toFun x) = φ (bandSideEnd 1 (40 / 9 * x))) :
    ∃ (G : ℝ → ℂ → E) (d σ : ℝ), 0 < d ∧ d ≤ 1 / 4 ∧ (σ = 1 ∨ σ = -1) ∧ IsFrameMap G ∧
      IsEmbeddedNear G {p | ‖p.2‖ < 3} ∧ (∀ x, G x 0 = A.curve j (g.toFun x)) ∧
      AreFramingsHomotopic (fun x => A.curve j (g.toFun x)) (fun x => A.framing j (g.toFun x))
        (frameField G) ∧
      (∀ x w, ‖w‖ < 2 → (∀ k, k ≠ j → ∀ t, G x w ≠ A.curve k t) ∧
        ∀ z : ℂ, -2 ≤ z.re → z.re ≤ 1 - d → |z.im| ≤ 2 → G x w ≠ bandPlane φ z) ∧
      (∀ y, |y| ≤ 5 / 2 → uncurry G (nearArc y) = bandPlane φ (fingerArc d y) ∧
        IsRaised φ (fingerArc d y) (σ • tubeNormal G (nearArc y))) ∧
      (∀ y ∈ Icc tailFoot (5 / 2), uncurry G (farArc y) = bandPlane φ (tailArc d y) ∧
        IsRaised φ (tailArc d y) (σ • tubeNormal G (farArc y))) ∧
      (∀ y ∈ Icc tailFoot (5 / 2),
        uncurry G (farArc (-y)) = bandPlane φ (flipHalf (-1) (tailArc d y)) ∧
        IsRaised φ (flipHalf (-1) (tailArc d y)) (σ • tubeNormal G (farArc (-y)))) ∧
      ∀ y, |y| ≤ tailFoot →
        uncurry G (farArc y) = A.pushOff j ε (g.toFun (1 / 2 - arcTurn y)) ∧
        ∃ c : ℝ, 0 < c ∧
          σ • tubeNormal G (farArc y) = c • A.framing j (g.toFun (1 / 2 - arcTurn y)) := by
  obtain ⟨hij, ⟨hε, hind, hinj, hne⟩, hs, hi, hd, -, -, -, h2, hann, -, -, -, v2, -, -, -⟩ := h
  have hφ : IsBandChart φ := ⟨hs, hi, hd⟩
  set γ : ℝ → E := fun x => A.curve j (g.toFun x)
  set v : ℝ → E := fun x => A.framing j (g.toFun x)
  have hpush : ∀ s x, γ x + s • v x = A.pushOff j s (g.toFun x) := fun s x => rfl
  obtain ⟨G₀, d, σ, hd0, hd1, hσ, hG₀, hemb, haxis, hhom, hband, hone, hclear⟩ :=
    exists_bandTube (γ := γ) (v := v) ((A.smooth j).comp g.smooth)
      (fun x => by simp only [γ, g.map_add_one, A.periodic j _])
      ((A.isFraming j).smooth.comp g.smooth)
      (fun x => by simp only [v, g.map_add_one, (A.isFraming j).periodic _]) hε hφ
      (fun s hs t => by
        have hder : HasDerivAt (fun t => γ t + s • v t)
            (deriv g.toFun t • deriv (A.pushOff j s) (g.toFun t)) t := by
          have hp : Differentiable ℝ (A.pushOff j s) :=
            ((A.smooth j).add ((A.isFraming j).smooth.const_smul s)).differentiable (by simp)
          exact (hp _).hasDerivAt.scomp t (g.differentiable t).hasDerivAt
        rw [hder.deriv]
        refine LinearIndependent.pair_iff.2 fun a b hab => ?_
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hind s hs (g.toFun t))
          (a * deriv g.toFun t) b (by rwa [mul_smul])
        exact ⟨(mul_eq_zero.1 h1).resolve_right (g.deriv_pos t).ne', h2⟩)
      (fun s hs r hr t u e' => by
        obtain ⟨h1, m, hm⟩ := hinj s hs r hr _ _ e'
        exact ⟨h1, m, g.strictMono.injective (by rw [g.map_add_int, hm])⟩)
      (fun x hx => by
        have e' := hup x (abs_le.1 hx)
        have hx' : |40 / 9 * x| ≤ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40 / 9)]
          linarith
        obtain ⟨c, hc, hv⟩ := v2 (g.toFun x) (bandSideEnd 1 (40 / 9 * x)) (by
          simpa [bandCube, bandSideEnd, Fin.forall_fin_succ] using hx') e'.symm
        exact ⟨e', c, hc, hv⟩)
      (fun s hs t ⟨q, hq, e'⟩ => hann s hs _ q hq.1 hq.2 e')
      (fun t q hq e' => by
        have h' : q ∈ φ ⁻¹' range (A.pushOff j ε) ∩ bandCube := ⟨⟨_, e'.symm⟩, hq.1⟩
        rw [h2] at h'
        exact h'.1)
      (S := ⋃ k ∈ {k | k ≠ j}, range (A.curve k))
      ((Set.toFinite _).isClosed_biUnion fun k _ =>
        ((A.periodic k).image_Icc one_pos 0 ▸
          isCompact_Icc.image (A.smooth k).continuous).isClosed)
      (fun s hs t h => by
        obtain ⟨k, hk, u, hu⟩ := mem_iUnion₂.1 h
        exact hne k hk s hs _ u hu.symm)
  set G := variableTube G₀ arcScale
  have hμp : Periodic arcScale 1 := arcScale_add_one
  have hμ1 : ∀ x, arcScale x ≤ 1 := fun x => (arcScale_mem x).2
  have hG : IsFrameMap G := hG₀.variableTube contDiff_arcScale hμp arcScale_pos
  have hemb' : IsEmbeddedNear G {p | ‖p.2‖ < 3} :=
    hemb.variableTube hG₀.contDiff contDiff_arcScale hμp arcScale_pos hμ1
  -- a point of the band side of the tube
  have hpt : ∀ x r : ℝ, |x| ≤ 9 / 20 → arcScale x * r ∈ Icc (1 / 3 : ℝ) 3 →
      G x r = bandPlane φ ⟨1 - d * (arcScale x * r - 1), 40 / 9 * x⟩ ∧
      IsRaised φ ⟨1 - d * (arcScale x * r - 1), 40 / 9 * x⟩ (σ • tubeNormal G (x, (r : ℂ))) := by
    intro x r hx hr
    obtain ⟨h1, c, hc, h2⟩ := hband x _ hx hr
    refine ⟨?_, ?_⟩
    · show G₀ x (arcScale x • (r : ℂ)) = _
      rw [Complex.real_smul, ← Complex.ofReal_mul, h1]
      rfl
    · rw [tubeNormal, fderiv_variableTube_snd hG₀.contDiff contDiff_arcScale, smul_comm,
        Complex.real_smul, ← Complex.ofReal_mul]
      refine IsRaised.smul_pos ⟨c • EuclideanSpace.single 2 1, by simpa using hc, ?_⟩
        (arcScale_pos x)
      rw [map_smul]
      exact h2
  have hR : ∀ x y, |y| ≤ 5 / 2 → arcScale x * arcRadius y ∈ Icc (1 / 3 : ℝ) 3 := fun x y hy => by
    obtain ⟨h1, h2⟩ := arcScale_mem x
    have := seven_tenths_le_arcRadius y
    have := arcRadius_le_five_halves hy
    constructor <;> nlinarith
  have htail : ∀ y ∈ Icc tailFoot (5 / 2), |y| ≤ 5 / 2 ∧ |1 / 2 - arcTurn y| ≤ 9 / 20 :=
      fun y hy => by
    have h0 := tailFoot_pos
    have := twentieth_le_arcTurn hy.1
    have := abs_le.1 (abs_arcTurn_le y)
    exact ⟨abs_le.2 ⟨by linarith [hy.1], hy.2⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨G, d, σ, hd0, hd1, hσ, hG, hemb', fun x => by simp [G, variableTube, haxis, γ],
    hhom.variableTube hG₀.contDiff contDiff_arcScale hμp arcScale_pos, fun x w hw => ?_,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hw' : ‖arcScale x • w‖ < 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (arcScale_pos x)]
      nlinarith [hμ1 x, norm_nonneg w]
    obtain ⟨h1, h2⟩ := hclear x _ hw'
    exact ⟨fun k hk t e' => h1 (mem_iUnion₂.2 ⟨k, hk, t, e'.symm⟩),
      fun z hz hz' hz'' => h2 z.re z.im hz hz' hz''⟩
  · have hx := abs_arcTurn_le y
    have hμ : arcScale (arcTurn y) = 1 := arcScale_eq_one (le_trans (by norm_num)
      (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [(abs_le.1 hx).1, Real.pi_pos],
        by nlinarith [(abs_le.1 hx).2, Real.pi_pos]⟩))
    obtain ⟨h1, h2⟩ := hpt (arcTurn y) (arcRadius y) (hx.trans (by norm_num)) (hR _ _ hy)
    rw [hμ, one_mul, ← fingerArc_of_abs_le d hy] at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨hy', hx⟩ := htail y hy
    obtain ⟨h1, h2⟩ := hpt _ (arcRadius y) hx (hR _ _ hy')
    rw [← tailArc_of_abs_le d hy'] at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨hy', hx⟩ := htail y hy
    set x := -(1 / 2 - arcTurn y) with hxdef
    have hp : farArc (-y) = (x, (arcRadius y : ℂ)) + (((1 : ℤ) : ℝ), 0) := by
      simp [farArc, arcTurn_neg, arcRadius_neg, hxdef]
      ring
    have hμ : arcScale x = arcScale (1 / 2 - arcTurn y) := by
      rw [hxdef, arcScale_neg]
    obtain ⟨h1, h2⟩ := hpt x (arcRadius y) (by rwa [hxdef, abs_neg]) (hR _ _ hy')
    have hz : (⟨1 - d * (arcScale x * arcRadius y - 1), 40 / 9 * x⟩ : ℂ) =
        flipHalf (-1) (tailArc d y) := by
      rw [tailArc_of_abs_le d hy', hμ]
      simp [flipHalf, hxdef]
      ring
    rw [hz] at h1 h2
    constructor
    · rw [hp, ← h1]
      simp [uncurry, hG.periodic]
    · rw [hp, tubeNormal, fderiv_uncurry_add_int hG.periodic]
      exact h2
  · set x := 1 / 2 - arcTurn y
    have hμR : arcScale x * arcRadius y = 1 := arcScale_mul_arcRadius
      (lt_cos_of_abs_le (abs_arcTurn_le_twentieth hy)).le
    obtain ⟨h1, c, hc, h2⟩ := hone x
    have hcast : arcScale x • (arcRadius y : ℂ) = 1 := by
      rw [Complex.real_smul, ← Complex.ofReal_mul, hμR, Complex.ofReal_one]
    constructor
    · show G₀ x (arcScale x • (arcRadius y : ℂ)) = _
      rw [hcast, h1, hpush]
    · refine ⟨arcScale x * c, mul_pos (arcScale_pos x) hc, ?_⟩
      show σ • fderiv ℝ (uncurry G) (x, (arcRadius y : ℂ)) (0, Complex.I) = _
      rw [fderiv_variableTube_snd hG₀.contDiff contDiff_arcScale, hcast, smul_comm, mul_smul]
      exact congrArg _ h2

end SpatialFramedLink

end Canon
