/-
A tube of a link in the 3-sphere turned by the twist at its last component, with zero framing.
-/
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.TwistTurn
import Mathlib.Analysis.Convex.Contractible

/-!
# The tube of a crossing circle in the 3-sphere

Conjugating the disc coordinate reverses the turn of a tube, so the twist at a crossing circle
turns a tube that preserves orientation plus or minus once, its other solid tori being those of a
given such tube, thinned.  The parallel of the circle in it is a concentric circle of the box, which
bounds a disc pushed out of the plane of the crossing circle, so the framing of the circle
vanishes.

## Main results

* `SeibergWitten.TorsionSide.TubeTurn.conjOn`: the turn of a conjugated tube.
* `SeibergWitten.TorsionSide.exists_circleTurn`: the tube of the crossing circle.
-/

open scoped Manifold ContDiff
open Set Knot Kirby.CrossingCircle

noncomputable section

namespace SeibergWitten.TorsionSide

/-- Conjugating the disc coordinate of the last component reverses the turn. -/
theorem TubeTurn.conjOn {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Link (𝓡 3) M (n + 1)} {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {q : ℤ}
    {F : M → M} (h : TubeTurn T o q F) (c : Fin (n + 1) → Bool) :
    TubeTurn (T.conjOn c) o (if c (Fin.last n) then -q else q) F where
  bijective := h.bijective
  apply_core := h.apply_core
  isLocalDiffeomorphAt := h.isLocalDiffeomorphAt
  preservesAt := h.preservesAt
  apply_tube t w hw := by
    rw [Tube.conjOn_apply, Tube.conjOn_apply]
    cases c (Fin.last n) with
    | false => exact h.apply_tube t w hw
    | true =>
      have hconj : ∀ s, Tube.discConjIf true (s, w) = (s, (starRingEnd ℂ) w) := fun s => rfl
      rw [hconj, hconj, h.apply_tube t _ ((map_ne_zero (starRingEnd ℂ)).2 hw), Complex.arg_conj,
        if_pos rfl]
      split_ifs with hπ
      · rw [hπ, ← T.apply_add_int_mul _ (t - q * Real.pi) q]
        congr 2
        push_cast
        ring
      · push_cast
        ring_nf

/-- Thinning the disc coordinate preserves orientation at the origin. -/
private theorem preservesAt_thin {ε : ℝ} (hε : 0 < ε) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (fun p : ℝ × ℂ => (p.1, ε • Clasper.discShrink p.2)) 0 := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h0 : HasFDerivAt Clasper.discShrink (ContinuousLinearMap.id ℝ ℂ) (0 : ℝ × ℂ).2 :=
    Clasper.fderiv_discShrink_zero ▸
      (Clasper.contDiff_discShrink.differentiable (by simp) 0).hasFDerivAt
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, ε • Clasper.discShrink p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ε • (ContinuousLinearMap.id ℝ ℂ).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))) 0 :=
    hasFDerivAt_fst.prodMk ((h0.comp (0 : ℝ × ℂ) hasFDerivAt_snd).const_smul ε)
  rw [hd.fderiv]
  show 0 < LinearMap.det (LinearMap.prodMap LinearMap.id (ε • LinearMap.id) :
    ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
  positivity

/-- A real point of the disc coordinate lies in the plane of the crossing circle, off it. -/
private theorem tubeCoord_ofReal {r : ℝ} (hr : r ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 4 ∧ ρ ≠ 3 ∧
      ∀ t : ℝ, tubeCoord (t, r) = (0, ρ * Complex.exp (t * Complex.I)) := by
  obtain ⟨x, hx, hd⟩ : ∃ x : ℝ, x ≠ 0 ∧ discCoord r = x := by
    refine ⟨1 / 8 * (√(1 + r ^ 2))⁻¹ * r, mul_ne_zero (by positivity) hr, ?_⟩
    simp [discCoord, OpenPartialHomeomorph.univUnitBall, Complex.real_smul, mul_assoc]
  have hx1 : x < 1 := by
    have := norm_discCoord_lt r
    rw [hd, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [(abs_lt.1 this).2]
  have hH : halfPlane x = (0, 9 + 4 * x) := by
    rw [halfPlane, show (2 : ℂ) / (1 - x) = ((2 / (1 - x) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, Complex.ofReal_im, zero_div]
    congr 1
    field_simp [show (1 : ℝ) - x ≠ 0 by linarith]
    ring
  have hcoord : ∀ t : ℝ, tubeCoord (t, r) =
      (0, ((√(9 + 4 * x) : ℝ) : ℂ) * Complex.exp (t * Complex.I)) := fun t => by
    rw [tubeCoord, hd, hH]
  have hb := (tubeCoord_bounds (0, r)).2
  simp only [hcoord, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  refine ⟨_, one_pos.trans hb.1, hb.2, fun h3 => hx ?_, hcoord⟩
  rw [Real.sqrt_eq_iff_eq_sq (Real.sqrt_pos.1 (one_pos.trans hb.1)).le (by norm_num)] at h3
  linarith

/-- **The tube of a crossing circle in the 3-sphere.**  A link with a tube whose last component is
the circle of a box has a tube that preserves orientation, in which the twist turns the circle
plus or minus once, the framing of the circle is zero, the solid torus of the circle is that of the
box, conjugated if the turn is negative, and the other solid tori are those of the given tube, all
thinned. -/
theorem exists_circleTurn {m n : ℕ}
    {L₁ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {a b : Fin m}
    {Φ : ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsBox L₁ a b Φ)
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)} (T₀ : Tube L)
    (hT₀ : T₀.PreservesOrientation (Manifold.sphereOrientation 3))
    (hc : ∀ t : ℝ, L (Fin.last n) t = Φ (0, 3 * Complex.exp (t * Complex.I))) :
    ∃ (T : Tube L) (q : ℤ) (ε : ℝ), 0 < ε ∧ (q = 1 ∨ q = -1) ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      TubeTurn T (Manifold.sphereOrientation 3) q (twistMap Φ) ∧
      (T.corePair (Fin.last n)).sphereLinkingNumber 0 1 = 0 ∧
      (∀ t w, T (Fin.last n) (t, w) = Φ (tubeCoord
        (t, ε • Clasper.discShrink (if q = 1 then w else (starRingEnd ℂ) w)))) ∧
      ∀ (i : Fin n) t w, T i.castSucc (t, w) = T₀ i.castSucc (t, ε • Clasper.discShrink w) := by
  obtain ⟨T₁, ε, hε, hT₁, htube, hrest⟩ :=
    exists_tubeTurn_twistMap h T₀ hc (Manifold.sphereOrientation 3)
  have hthin : ∀ i : Fin n, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3)
        (T₁ i.castSucc) := fun i => by
    refine T₁.preserves_of_preservesAt i.castSucc (x₀ := 0) ?_
    rw [show T₁ i.castSucc = T₀ i.castSucc ∘ fun p : ℝ × ℂ => (p.1, ε • Clasper.discShrink p.2)
      from funext fun p => hrest i p.1 p.2]
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, ε • Clasper.discShrink p.2) :=
      contDiff_fst.prodMk ((Clasper.contDiff_discShrink.comp contDiff_snd).const_smul ε)
    exact Manifold.Orientation.PreservesAt.comp (hT₀ _ _) (preservesAt_thin hε)
      ((T₀.contMDiff_self _).mdifferentiableAt (by simp))
      (hs.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨c, hc0, hlast⟩ : ∃ c : Fin (n + 1) → Bool, (∀ i : Fin n, c i.castSucc = false) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        (Manifold.sphereOrientation 3) (T₁.conjOn c (Fin.last n)) := by
    obtain ⟨b, hb⟩ := T₁.exists_conjOn_preserves (Manifold.sphereOrientation 3)
    refine ⟨Fin.lastCases (b (Fin.last n)) fun _ => false, fun i => Fin.lastCases_castSucc i, ?_⟩
    convert hb (Fin.last n) using 1
    funext p
    rw [Tube.conjOn_apply, Tube.conjOn_apply, Fin.lastCases_last]
  have hsame : ∀ (i : Fin n) p, T₁.conjOn c i.castSucc p = T₁ i.castSucc p := fun i p => by
    rw [Tube.conjOn_apply, hc0]
    rfl
  refine ⟨T₁.conjOn c, _, ε, hε, ?_, fun i => ?_, hT₁.conjOn c, ?_, fun t w => ?_,
    fun i t w => (hsame i _).trans (hrest i t w)⟩
  rotate_right
  · rw [Tube.conjOn_apply]
    cases c (Fin.last n) with
    | false => exact (htube t w).trans (by simp)
    | true => exact (htube t _).trans (by simp)
  · split_ifs <;> simp
  · cases i using Fin.lastCases with
    | last => exact hlast
    | cast i =>
      rw [funext (hsame i)]
      exact hthin i
  obtain ⟨ρ, hρ0, hρ4, hρ3, hρ⟩ :=
    tubeCoord_ofReal (r := ε * (√2)⁻¹) (mul_ne_zero hε.ne' (by positivity))
  have hpar : ∀ t, T₁ (Fin.last n) (t, 1) = Φ (tubeCoord (t, ((ε * (√2)⁻¹ : ℝ) : ℂ))) := fun t => by
    rw [htube, Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, norm_one, one_pow,
      one_add_one_eq_two, smul_smul, Complex.real_smul, mul_one]
  have hmem : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, (1 - ‖z‖ / ρ, z) ∈ window := fun z hz => by
    have hzn := mem_closedBall_zero_iff.1 hz
    have h1 : ‖z‖ / ρ ≤ 1 := (div_le_one hρ0).2 hzn
    have h2 : 0 ≤ ‖z‖ / ρ := by positivity
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩
  -- the disc of the parallel, pushed out of the plane of the circle
  have hmiss : ∀ z : Metric.closedBall (0 : ℂ) ρ,
      Φ (1 - ‖(z : ℂ)‖ / ρ, z) ∈ (range (L (Fin.last n)))ᶜ := by
    rintro z ⟨t, ht⟩
    rw [hc] at ht
    have he := h.injOn ⟨by simp, by norm_num [Complex.norm_exp_ofReal_mul_I]⟩ (hmem z z.2) ht
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    simp only at h1 h2
    refine hρ3 ?_
    rw [← h2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ofNat] at h1
    field_simp at h1
    linarith
  have hcont : Continuous fun z : Metric.closedBall (0 : ℂ) ρ => Φ (1 - ‖(z : ℂ)‖ / ρ, z) :=
    h.contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun z => hmem z z.2
  let f : C(Metric.closedBall (0 : ℂ) ρ, ↥(range (L (Fin.last n)))ᶜ) :=
    ⟨_, hcont.subtype_mk hmiss⟩
  let z₀ : Metric.closedBall (0 : ℂ) ρ := ⟨ρ, by simp [abs_of_pos hρ0]⟩
  let γ : Path z₀ z₀ :=
    { toFun := fun s => ⟨ρ * Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I), by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]⟩
      continuous_toFun := by fun_prop
      source' := by simp [z₀]
      target' := by simp [z₀, Complex.exp_two_pi_mul_I] }
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) ρ) :=
    (convex_closedBall (0 : ℂ) ρ).contractibleSpace ⟨0, Metric.mem_closedBall_self hρ0.le⟩
  refine ((T₁.conjOn c).abelianization_parallel_eq_one_iff _ (γ.map f.continuous) fun s => ?_).1 ?_
  · show Φ _ = _
    rw [Tube.conjOn_apply_one, hpar, hρ]
    simp only [γ]
    refine congrArg Φ (Prod.ext ?_ rfl)
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0, hρ0.ne', -Complex.ofReal_mul]
  · have hγ : (Path.Homotopic.Quotient.mk γ).map f = .refl (f z₀) := by
      rw [Subsingleton.elim (Path.Homotopic.Quotient.mk γ) (.refl z₀)]
      exact Quotient.sound ⟨Path.Homotopy.refl _⟩
    exact (congrArg (fun p => Abelianization.of (FundamentalGroup.fromPath p)) hγ).trans
      (map_one _)

end SeibergWitten.TorsionSide

end
