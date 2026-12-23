/-
The pattern of a satellite as bands in the thickened annulus.
-/
import Canon.Lemmas.Skein.Satellite.TubeChart
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Knot.SatelliteFramedTube

/-!
# Pattern bands

The curves of a pattern in `ℝ × ℂ` that a tube carries to a link are the cores of bands in the
thickened annulus `(S¹ × ℝ) × ℝ`: the band is the projection of the flat band along the curve in
a constant direction parallel to no velocity, made thin.

## Main result

* `Skein.Satellite.exists_patternBand`: bands over a pattern, with a lift to `ℝ × ℂ`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Satellite

/-- **Bands over a pattern.**  If a tube carries the curves `P i` to a link, there is a family of
bands of the thickened annulus which, in the coordinates `(θ, v - u i)` of `((e^{iθ}, u), v)`,
are given by smooth maps `a i` into `ℝ × ℂ` with `a i (s, 0) = P i (2π s)`. -/
theorem exists_patternBand {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (A : Knot.Tube K)
    {m : ℕ} {P : Fin m → ℝ → ℝ × ℂ} (hP : ∀ i, ContDiff ℝ ∞ (P i))
    (C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hC : ∀ i s, C i s = A 0 (P i s)) :
    ∃ (b : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ) (a : Fin m → ℝ × ℝ → ℝ × ℂ),
      IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b ∧ (∀ i, ContDiff ℝ ∞ (a i)) ∧
      (∀ i q, b i q = ((Circle.exp (a i q).1, -(a i q).2.im), (a i q).2.re)) ∧
      ∀ i s, a i (s, 0) = P i (2 * Real.pi * s) := by
  set X : Fin m → ℝ → EuclideanSpace ℝ (Fin 3) := fun i σ => Knot.Tube.coordMap.symm (P i σ)
    with hXdef
  have hX : ∀ i, ContDiff ℝ ∞ (X i) := fun i => Knot.Tube.coordMap.symm.contDiff.comp (hP i)
  choose v hv using fun i => NormalFrame.exists_forall_ne_smul_deriv (hX i)
  set F : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i q => X i (2 * Real.pi * q.1) + q.2 • v i with hFdef
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i =>
    ((hX i).comp (contDiff_const.mul contDiff_fst)).add (contDiff_snd.smul contDiff_const)
  have hpi := Real.pi_pos
  -- the projection to the annulus
  set Φ : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ :=
    fun i q => Lens.solidCover (2 * Real.pi) (F i q) with hΦdef
  have hval : ∀ i q, Φ i q = ((Circle.exp (Knot.Tube.coordMap (F i q)).1,
      -(Knot.Tube.coordMap (F i q)).2.im), (Knot.Tube.coordMap (F i q)).2.re) := fun i q => by
    simp [hΦdef, Lens.solidCover_apply]
  have hco : ∀ i σ, Knot.Tube.coordMap (X i σ) = P i σ := fun i σ =>
    Knot.Tube.coordMap.apply_symm_apply _
  have haxis : ∀ i s, Knot.Tube.coordMap (F i (s, 0)) = P i (2 * Real.pi * s) := fun i s => by
    simp [hFdef, hco]
  have hper : ∀ i σ, Circle.exp (P i (σ + 2 * Real.pi)).1 = Circle.exp (P i σ).1 ∧
      (P i (σ + 2 * Real.pi)).2 = (P i σ).2 := fun i σ => by
    obtain ⟨-, hw, k, hk⟩ := A.injective (s := (P i (σ + 2 * Real.pi)).1)
      (w := (P i (σ + 2 * Real.pi)).2) (t := (P i σ).1) (w' := (P i σ).2)
      (i := 0) (j := 0) (by rw [Prod.mk.eta, Prod.mk.eta, ← hC, ← hC, C.periodic])
    exact ⟨Circle.exp_eq_exp.2 ⟨k, by linarith⟩, hw⟩
  have hgerm : IsBandGerm (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Φ := by
    refine ⟨fun i => (Lens.contMDiff_solidCover _).comp (hF i).contMDiff, fun i s t => ?_,
      fun i s => ?_, fun i j s s' h => ?_, fun i s => BoundarylessManifold.isInteriorPoint⟩
    · obtain ⟨he, hw⟩ := hper i (2 * Real.pi * s)
      have e : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
      simp only [hval, hFdef, map_add, map_smul, hco, e, Prod.fst_add, Prod.snd_add, hw,
        Circle.exp_add, he]
    · have hd : MDifferentiableAt (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
          (Lens.solidCover (2 * Real.pi)) (F i (s, 0)) :=
        (Lens.contMDiff_solidCover _).mdifferentiableAt (by simp)
      have hFd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) (s, 0) :=
        (hF i).contMDiff.mdifferentiableAt (by simp)
      have hc := mfderiv_comp (s, 0) hd hFd
      rw [mfderiv_eq_fderiv] at hc
      rw [show Φ i = Lens.solidCover (2 * Real.pi) ∘ F i from rfl, hc]
      suffices hFi : Injective (fderiv ℝ (F i) (s, 0)) from fun x y hxy =>
        hFi ((injective_mfderiv_of_preserves (Lens.preserves_solidCover Real.two_pi_pos)
          (F i (s, 0))) hxy)
      have hder : HasFDerivAt (F i) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          ((2 * Real.pi) • deriv (X i) (2 * Real.pi * s)) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (v i)) (s, 0) := by
        have h1 : HasDerivAt (fun r : ℝ => X i (2 * Real.pi * r))
            ((2 * Real.pi) • deriv (X i) (2 * Real.pi * s)) s := by
          have h := ((hX i).differentiable (by simp) (2 * Real.pi * s)).hasDerivAt.scomp s
            ((hasDerivAt_id s).const_mul (2 * Real.pi))
          simpa [Function.comp_def] using h
        have h2 := h1.hasFDerivAt.comp ((s, 0) : ℝ × ℝ)
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, 0)))
        refine (h2.add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const (v i))).congr_fderiv
          ?_
        ext x <;> simp
      rw [hder.fderiv, injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ h
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h
      have hd0 : deriv (X i) (2 * Real.pi * s) ≠ 0 := fun h0 => by
        refine A.deriv_ne_zero_of_link hP C hC i (2 * Real.pi * s) ?_
        have h3 := ((hX i).differentiable (by simp) (2 * Real.pi * s)).hasDerivAt
        rw [h0] at h3
        have h4 := (Knot.Tube.coordMap.hasFDerivAt.comp_hasDerivAt _ h3).deriv
        rwa [show Knot.Tube.coordMap ∘ X i = P i from funext (hco i), map_zero] at h4
      have hy : y = 0 := by
        by_contra hy
        refine hv i (-(x * (2 * Real.pi)) / y) (2 * Real.pi * s) ?_
        rw [smul_smul] at h
        rw [← inv_smul_smul₀ hy (v i), eq_neg_of_add_eq_zero_right h, smul_neg, smul_smul,
          ← neg_smul]
        congr 1
        ring
      subst hy
      rw [zero_smul, add_zero, smul_smul, smul_eq_zero] at h
      have hx := h.resolve_right hd0
      exact Prod.ext (mul_eq_zero.1 hx |>.resolve_right (by positivity)) rfl
    · rw [hval, hval, haxis, haxis, Prod.mk.injEq, Prod.mk.injEq, Circle.exp_eq_exp] at h
      obtain ⟨⟨⟨k, hk⟩, him⟩, hre⟩ := h
      have hp : Periodic (fun t => A 0 (t, (P j (2 * Real.pi * s')).2)) (2 * Real.pi) :=
        fun t => A.periodic 0 t _
      have heq : C i (2 * Real.pi * s) = C j (2 * Real.pi * s') := by
        rw [hC, hC, show P i (2 * Real.pi * s) = ((P j (2 * Real.pi * s')).1 + k * (2 * Real.pi),
          (P j (2 * Real.pi * s')).2) from Prod.ext hk (Complex.ext hre (neg_inj.1 him))]
        exact hp.int_mul k _
      obtain ⟨hij, l, hl⟩ := C.injective heq
      refine ⟨hij, -l, ?_⟩
      have : s - s' = l := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by linarith)
      push_cast
      linarith
  obtain ⟨ε, hε, hband⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ => Φ)
    (fun i => (hgerm.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)) fun _ _ => hgerm
  refine ⟨thinBand ε Φ, fun i q => Knot.Tube.coordMap (F i (q.1, ε * q.2)),
    hband 0 (by simp) ε hε le_rfl,
    fun i => Knot.Tube.coordMap.contDiff.comp ((hF i).comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))), fun i q => ?_, fun i s => ?_⟩
  · rw [show q = (q.1, q.2) from rfl, thinBand_apply, hval]
  · simp [haxis]

end Skein.Satellite
