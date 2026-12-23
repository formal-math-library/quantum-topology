/-
Data whose monopoles carry their direction to the field of the ends have one sign.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.FieldPath
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Intertwined
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Hypotheses
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSign

/-!
# One sign against the field of the ends

Let the field of the ends of a datum have no defect anywhere and let the spinor of every monopole
carry its direction to it.  An outward field which is the field of the ends on the compact part
turns into it along fields constant outside a compact set, and against the field of the ends the
flow from the turned configuration to each monopole is even.  So against that outward field every
zero has sign one.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_outwardField_zeroSign_eq_one`: the signs.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- The profile of the path of fields: zero up to one and beyond three. -/
private def bump (τ : ℝ) : ℝ :=
  Real.smoothTransition (τ - 1) * (1 - Real.smoothTransition (τ - 2))

/-- The members of a smooth family are smooth. -/
private theorem contMDiff_member (F : ℝ → P.carrier → Fin 3 → ℝ)
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × P.carrier => F p.1 p.2)
    (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (F t) :=
  hF.comp (contMDiff_const.prodMk contMDiff_id)

/-- The direction of a smooth family of fields given by their coefficients is smooth. -/
private theorem contMDiff_direction_segment {e : Fin 3 → P.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {X Y : P.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) P.carrier))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) P.carrier))
    {c : ℝ × P.carrier → ℝ} (hc : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ c)
    (h0 : ∀ p, (1 - c p) • X p.2 + c p • Y p.2 ≠ 0) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × P.carrier =>
      direction he (fun x => (1 - c (p.1, x)) • X x + c (p.1, x) • Y x) p.2 := by
  set v : ℝ × P.carrier → Fin 3 → ℝ := fun p i =>
    (1 - c p) * he.coeff i p.2 (X p.2) + c p * he.coeff i p.2 (Y p.2)
  have hv : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ v := contMDiff_pi_space.2 fun i =>
    ((contMDiff_const.sub hc).mul
      ((contMDiff_pi_space.1 (Manifold.contMDiff_frame_coeff he hX) i).comp contMDiff_snd)).add
      (hc.mul
        ((contMDiff_pi_space.1 (Manifold.contMDiff_frame_coeff he hY) i).comp contMDiff_snd))
  have heq : ∀ p : ℝ × P.carrier, (fun i => he.coeff i p.2
      ((1 - c p) • X p.2 + c p • Y p.2)) = v p := fun p => funext fun i => by
    simp [v]
  intro p
  have hS : ∑ i, v p i ^ 2 ≠ 0 := heq p ▸
    sum_sq_coeff_ne_zero he (h0 p)
  refine ((contDiffAt_inv_sqrt_smul (y := v p) hS).comp_contMDiffAt (hv p)).congr_of_eventuallyEq
    (Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply, ← heq q]
  rfl

namespace PreData

variable (d : P.PreData b)

/-- An outward field moved to the field of the ends up to the exhaustion one. -/
private def heldField (Q₁ : P.OutwardField) : P.Field := fun x =>
  (1 - Real.smoothTransition (d.exhaustion x - 1)) • d.endField x +
    Real.smoothTransition (d.exhaustion x - 1) • Q₁.toFun x

/-- Where the outward field has the component one, no combination with the field of the ends
vanishes. -/
private theorem combination_ne_zero {Q₁ : P.OutwardField} (hb : Q₁.bound = 0) {x : P.carrier}
    {c : ℝ} (hc : d.exhaustion x ≤ 1 → c = 0) :
    (1 - c) • d.endField x + c • Q₁.toFun x ≠ 0 := fun h => by
  rcases le_or_gt (d.exhaustion x) 1 with hx | hx
  · exact d.isEndField.ne_zero x (by simpa [hc hx] using h)
  · have h2 := congrArg (d.isFrame.coeff 2 x) h
    simp only [map_add, map_smul, d.coeff_two_endField (zero_lt_one.trans hx),
      d.coeff_two_outwardField Q₁ (show turnDepth Q₁ < d.exhaustion x by simpa [turnDepth, hb]),
      map_zero, smul_eq_mul, mul_zero, mul_one, zero_add] at h2
    exact d.isEndField.ne_zero x (by simpa [h2] using h)

/-- **The outward field**: the field of the ends up to one, outward beyond two, and joined to
the field of the ends by fields constant outside a compact set. -/
private theorem exists_path :
    ∃ (Q : P.OutwardField) (X : ℝ → P.Field),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        (fun p : ℝ × P.carrier => direction d.isFrame (X p.1) p.2) ∧
      (∀ t x, X t x ≠ 0) ∧ X 0 = d.endField ∧ X 1 = d.turnedField Q ∧
      (∀ t x, turnDepth Q + 1 < d.exhaustion x → X t x = d.endField x) ∧
      (∀ x, d.exhaustion x ≤ 1 → Q.toFun x = d.endField x) ∧
      ∀ i p, 1 < p.2 → ∃ c ∈ Icc (0 : ℝ) 1, Q.toFun (P.torusEnd i p) =
        (1 - c) • d.endField (P.torusEnd i p) +
          c • mfderiv endModel (𝓡 3) (P.torusEnd i) p (endDirection p) := by
  obtain ⟨Q₁, hb⟩ := exists_outwardField_bound_eq_zero (P := P) d.isFrame
  have hθ : ∀ a : ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x =>
      Real.smoothTransition (d.exhaustion x - a) := fun a =>
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp_contMDiff
      d.contMDiff_exhaustion
  let Q : P.OutwardField :=
    { toFun := d.heldField Q₁
      contMDiff := ((contMDiff_const.sub (hθ 1)).smul_section d.isEndField.contMDiff).add_section
        ((hθ 1).smul_section Q₁.contMDiff)
      ne_zero := fun x => d.combination_ne_zero hb fun hx =>
        Real.smoothTransition.zero_of_nonpos (by linarith)
      bound := 2
      apply_torusEnd := fun i p hp => by
        have h := d.exhaustion_torusEnd i p (by linarith)
        rw [heldField, Real.smoothTransition.one_of_one_le (by rw [h]; linarith), sub_self,
          zero_smul, zero_add, one_smul, Q₁.apply_torusEnd i p (by rw [hb]; linarith)] }
  have hQd : turnDepth Q = 2 := max_eq_left one_le_two
  set c : ℝ × P.carrier → ℝ := fun p => Real.smoothTransition p.1 * bump (d.exhaustion p.2)
  have hc : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ c :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
      (((hθ 1).mul (contMDiff_const.sub (hθ 2))).comp contMDiff_snd)
  have hc1 : ∀ t x, d.exhaustion x ≤ 1 → c (t, x) = 0 := fun t x hx => by
    simp [c, bump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)]
  refine ⟨Q, fun t x => (1 - c (t, x)) • d.endField x + c (t, x) • Q₁.toFun x,
    contMDiff_direction_segment d.isFrame d.isEndField.contMDiff Q₁.contMDiff hc
      fun p => d.combination_ne_zero hb (hc1 p.1 p.2),
    fun t x => d.combination_ne_zero hb (hc1 t x), funext fun x => ?_, funext fun x => ?_,
    fun t x hx => ?_, fun x hx => ?_, fun i p hp => ⟨_, ⟨Real.smoothTransition.nonneg
      (d.exhaustion (P.torusEnd i p) - 1), Real.smoothTransition.le_one _⟩, ?_⟩⟩
  · simp [c, Real.smoothTransition.zero]
  · simp only [c, bump, Real.smoothTransition.one, one_mul, turnedField, hQd]
    show _ = (1 - Real.smoothTransition (d.exhaustion x - 2)) • d.heldField Q₁ x + _
    simp only [heldField, smul_add, smul_smul]
    module
  · rw [hQd] at hx
    simp [c, bump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ d.exhaustion x - 2)]
  · simp [Q, heldField, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)]
  · show d.heldField Q₁ _ = _
    rw [heldField, Q₁.apply_torusEnd i p (by rw [hb]; linarith)]

end PreData

variable (d : P.Data b)

/-- The sign of an adapted monopole against such a field is one. -/
private theorem pieceSign_eq_one {Q : P.OutwardField} {X : ℝ → P.Field}
    (hXs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p : ℝ × P.carrier => direction d.isFrame (X p.1) p.2))
    (hX0 : ∀ t x, X t x ≠ 0) (hXz : X 0 = d.endField) (hX1 : X 1 = d.turnedField Q)
    (hXf : ∀ t x, PreData.turnDepth Q + 1 < d.exhaustion x → X t x = d.endField x)
    (hD0 : ∀ x, turnDefect d.isFrame (direction d.isFrame d.endField) x = 0)
    (p : EndSolution d.isFrame d.endField d.form d.reference)
    (hdu : ∀ x, 1 < d.exhaustion x →
      direction d.isFrame p.1.1 x = direction d.isFrame d.endField x)
    (hlim : Tendsto (fun x => p.1.2 x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hi : ∀ x, (p.1.2 x).1 * imQ (direction d.isFrame p.1.1 x) =
      imQ (direction d.isFrame d.endField x) * (p.1.2 x).1) :
    d.pieceSign Q p.1.1 p.1.2 = 1 := by
  obtain ⟨⟨u, f⟩, hu, hf⟩ := p
  dsimp only at hdu hlim hi ⊢
  set s := 2 * Real.sqrt d.strength
  have hs : s ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne'
  have hev : ∀ᶠ x in comap d.exhaustion atTop, d.reference x = ((s : ℍ[ℝ]), 0) :=
    ((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono fun x hx => d.reference_eq hx
  have hfl : Tendsto f (comap d.exhaustion atTop) (𝓝 ((s : ℍ[ℝ]), 0)) :=
    tendsto_sub_nhds_zero_iff.1 (hlim.congr' (hev.mono fun x hx => by rw [hx]))
  have hρl := d.tendsto_turnedConfiguration Q
  have hρm := d.memLp_top_linearizationField_of_tendsto hdu hu
    (d.continuous_turnedConfiguration Q) hρl
  have hfm := d.memLp_top_linearizationField_of_tendsto hdu hu hf.contMDiff.continuous hfl
  obtain ⟨B₁, hB₁⟩ := d.exists_bound_frameDeriv_direction_of_eq hdu hu
  obtain ⟨B₂, hB₂⟩ :=
    d.exists_bound_frameDeriv_direction_of_eq (T := 1) (fun _ _ => rfl) d.isEndField
  have hq1 : ∀ t x, direction d.isFrame (X t) x ⬝ᵥ direction d.isFrame (X t) x = 1 :=
    fun t x => dotProduct_direction_self d.isFrame _ (hX0 t x)
  have hD0' : ∀ x, defectTerm d.isFrame (direction d.isFrame (X 0)) x = 0 := fun x => by
    simp [defectTerm, hXz, hD0 x]
  have hDm : MemLp (defectTerm d.isFrame (direction d.isFrame (X 0))) ∞ (frameVolume d.frame) :=
    (memLp_congr_ae (ae_of_all _ hD0')).2 (memLp_top_const (0 : TripleSpace →L[ℝ] TripleSpace))
  have hdir : ∀ t x, PreData.turnDepth Q + 1 < d.exhaustion x →
      direction d.isFrame (X t) x = direction d.isFrame d.endField x := fun t x hx => by
    simp [direction, hXf t x hx]
  have hturn : ∀ t, IsTurnedPiece d.isFrame u (direction d.isFrame (X t))
      (d.turnedConfiguration Q) := fun t x => by
    rcases le_or_gt (d.exhaustion x) (PreData.turnDepth Q + 1) with hx | hx
    · refine Or.inl ?_
      simp [PreData.turnedConfiguration, Real.smoothTransition.zero_of_nonpos
        (by linarith : d.exhaustion x - PreData.turnDepth Q - 1 ≤ 0)]
    · refine Or.inr ⟨?_, Quaternion.coe_commutes _ _⟩
      rw [hdir t x hx, hdu x (by linarith [PreData.turnDepth_pos Q])]
  have hcomap := d.comap_exhaustion_sub (max 1 0)
  have hdn : ∀ i x, ‖frameDeriv d.frame i (direction d.isFrame u) x‖ ≤ max B₁ B₂ :=
    fun i x => (hB₁ x i).trans (le_max_left _ _)
  have hdq : ∀ i x, ‖frameDeriv d.frame i (direction d.isFrame (X 0)) x‖ ≤ max B₁ B₂ :=
    fun i x => by
      rw [hXz]
      exact (hB₂ x i).trans (le_max_right _ _)
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction d.isFrame (X 0)) :=
    contMDiff_member (fun t => direction d.isFrame (X t)) hXs 0
  have hpath := pieceParity_eq_of_fieldPath (d.isCylindricalEnd hdu) ⟨hu.contMDiff, hu.ne_zero⟩
    hXs hq1 (d.isCompact_le (PreData.turnDepth Q + 1))
    (fun t x hx => by rw [hdir t x (not_le.1 hx), hdir 0 x (not_le.1 hx)])
    hdn hdq hDm (R := 0) (fun x _ => hD0' x) hs hρm hfm (by rw [hcomap]; exact hρl)
    (by rw [hcomap]; exact hfl) hturn (d.injective_boundedLinearization hu hf hfm) 1 0
  rw [PreData.pieceSign, ← hX1, hpath]
  exact pieceParity_eq_one_of_intertwined (d.isCylindricalEnd hdu) ⟨hu.contMDiff, hu.ne_zero⟩
    hsm (hq1 0) hdn hdq hDm hD0' hs hρm hfm (by rw [hcomap]; exact hρl)
    (by rw [hcomap]; exact hfl) (fun x => (hturn 0).mul_imQ x) fun x => by rw [hXz]; exact hi x

/-- **One sign for all zeros**: when the field of the ends has no defect and the spinor of every
monopole carries its direction to it, against some outward field every zero has sign one.  The
field is that of the ends up to the exhaustion one and a combination of it and the direction
along the end beyond. -/
theorem Data.exists_outwardField_zeroSign_eq_one
    (hD0 : ∀ x, turnDefect d.isFrame (direction d.isFrame d.endField) x = 0)
    (hi : ∀ p : EndSolution d.isFrame d.endField d.form d.reference, ∀ x,
      (p.1.2 x).1 * imQ (direction d.isFrame p.1.1 x) =
        imQ (direction d.isFrame d.endField x) * (p.1.2 x).1) :
    ∃ Q : P.OutwardField, (∀ z, d.zeroSign Q z = 1) ∧
      (∀ x, d.exhaustion x ≤ 1 → Q.toFun x = d.endField x) ∧
      ∀ i p, 1 < p.2 → ∃ c ∈ Icc (0 : ℝ) 1, Q.toFun (P.torusEnd i p) =
        (1 - c) • d.endField (P.torusEnd i p) +
          c • mfderiv endModel (𝓡 3) (P.torusEnd i) p (endDirection p) := by
  obtain ⟨Q, X, hXs, hX0, hXz, hX1, hXf, hQ⟩ := d.toPreData.exists_path
  refine ⟨Q, fun z => ?_, hQ⟩
  obtain ⟨p, -, hdir, hlim, hz⟩ := d.exists_zeroSign_eq Q z
  rw [hz, pieceSign_eq_one d hXs hX0 hXz hX1 hXf hD0 p hdir hlim (hi p), Units.val_one]

end SeibergWitten.TorsionSide.TorusManifold

end
