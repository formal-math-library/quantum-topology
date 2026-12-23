/-
The equations of a smooth family of frames in the variables of one frame.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.SmoothFamily
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.FrameTransport.Jets
import Canon.Lemmas.SeibergWitten.FrameTransport.Operators
import Canon.Lemmas.SeibergWitten.FrameTransport.RatioFamily

/-!
# The equations along a smooth family of frames

Let `e' t` be frames with positive determinant in `e` and with matrix smooth in `(t, x)`, and let
`u' t` be fields with one direction in all of these frames, that of `u` in `e`.  The equations of
`(e' t, u' t)`, weighted and read in the variables of `e`, form a polynomial of degree two on the
configurations of `e` whose coefficients are bounded operators depending smoothly on `t`.

## Main results

* `SeibergWitten.contMDiff_transportLinear`, `SeibergWitten.contMDiff_transportQuadratic`: the
  coefficients are smooth in `(t, x)`.
* `SeibergWitten.exists_monopoleFamily`: the operators, with values and zeros.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x}

/-- The imaginary part of the spinor product is a real inner product. -/
theorem spinorInner_im_eq_inner (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) :
    (spinorInner n ψ φ).im = ⟪ψ, -(φ * imQ n)⟫ := by
  rw [← spinorSMul_I]
  rfl

variable (he : IsLocalFrameOn I E ∞ e univ) (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)

/-- **The linear coefficients form a smooth family.** -/
theorem contMDiff_transportLinear
    (hdet : ∀ t x, 0 < (frameMatrix he (e' t) x).det)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    {n : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    {u' : ℝ → (x : M) → TangentSpace I x} (hdir : ∀ t, direction (he' t) (u' t) = n)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞
      fun p : ℝ × M => transportLinear he (he' p.1) (u' p.1) p.2 J := by
  set F : ℝ × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℍ[ℝ]) × (Fin 3 → ℍ[ℝ]) × ℍ[ℝ] → ℍ[ℝ] := fun q =>
    q.1 • ∑ i, imQ (Pi.single i 1) * (∑ k, q.2.1 i k • (J.2 k).1
      + (1 / 2 : ℝ) • (q.2.2.1 i * J.1.1)
      - (1 / 2 : ℝ) • (J.1.1 * q.2.2.2.1 i * q.2.2.2.2)) with hF
  have hFd : ContDiff ℝ ∞ F := by
    simp only [hF]
    fun_prop
  have hN : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => frameDeriv (e' p.1) i (fun y => imQ (n y)) p.2 := fun i =>
    contMDiff_frameDeriv_family' he hA i (F := fun _ y => imQ (n y))
      (contMDiff_family_of_point (imQCLM.contMDiff.comp hn))
  have h1 := hFd.comp_contMDiff (f := fun p : ℝ × M => (frameRatio he (e' p.1) p.2,
      (fun i j => frameMatrix he (e' p.1) p.2 i j), (fun i => spinCoeff (he' p.1) i p.2),
      (fun i => frameDeriv (e' p.1) i (fun y => imQ (n y)) p.2), imQ (n p.2)))
    ((contMDiff_frameRatio_family he hdet hA).prodMk_space
      ((contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => hA i j).prodMk_space
        ((contMDiff_pi_space.2 fun i => contMDiff_spinCoeff_family he he' hA i).prodMk_space
          ((contMDiff_pi_space.2 hN).prodMk_space
            (contMDiff_family_of_point (imQCLM.contMDiff.comp hn))))))
  have h2 : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M => fun l =>
      -((J.2 (l + 1)).2 (l + 2) - (J.2 (l + 2)).2 (l + 1)
        - ∑ m, structureFunction he (l + 1) (l + 2) m p.2 * J.1.2 m) :=
    contMDiff_pi_space.2 fun l => contMDiff_family_of_point (((contMDiff_const.sub
      (ContMDiff.sum fun m _ => (contMDiff_structureFunction he _ _ m).mul contMDiff_const))).neg)
  refine (h1.prodMk_space h2).congr fun p => ?_
  simp only [transportLinear, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, hF, dirac,
    spinorDeriv, hdir, clifford, Pi.zero_apply, zero_div, zero_smul, sub_zero]

omit [FiniteDimensional ℝ E] in
/-- **The coefficients of degree two form a smooth family.** -/
theorem contMDiff_transportQuadratic
    (hdet : ∀ t x, 0 < (frameMatrix he (e' t) x).det)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    {n : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (v v' : ℍ[ℝ] × (Fin 3 → ℝ)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞
      fun p : ℝ × M => transportQuadratic he (e' p.1) (n p.2) p.2 v v' := by
  set G : ℝ × (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] → ℍ[ℝ] × (Fin 3 → ℝ) := fun q =>
    (q.1 • (1 / 2 : ℝ) • -(imQCLM (fun m => ∑ k, q.2.1 m k * v.2 k) * v'.1 * q.2.2),
      fun l => q.1 * ∑ k, q.2.1 k l * ((1 / 2) * (-(1 / 2) *
        ⟪imQ (Pi.single k 1) * v.1, -(v'.1 * q.2.2)⟫))) with hG
  have hN : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] => q.2.2 :=
    contDiff_snd.comp contDiff_snd
  have hij : ∀ i j, ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] => q.2.1 i j :=
    fun i j => by fun_prop
  have hw : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] =>
      imQCLM fun m => ∑ k, q.2.1 m k * v.2 k :=
    imQCLM.contDiff.comp (f := fun q : ℝ × (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] => fun m =>
      ∑ k, q.2.1 m k * v.2 k) (contDiff_pi' fun m =>
        ContDiff.sum fun k _ => (hij m k).mul contDiff_const)
  have hGd : ContDiff ℝ ∞ G :=
    ((contDiff_fst.smul ((((hw.mul contDiff_const).mul hN).neg).const_smul (1 / 2 : ℝ))).prodMk
      (contDiff_pi' fun l => contDiff_fst.mul (ContDiff.sum fun k _ => (hij k l).mul
        (contDiff_const.mul (contDiff_const.mul
          (contDiff_const.inner ℝ ((contDiff_const.mul hN).neg)))))))
  refine (hGd.comp_contMDiff (f := fun p : ℝ × M => (frameRatio he (e' p.1) p.2,
      (fun i j => frameMatrix he (e' p.1) p.2 i j), imQ (n p.2)))
    ((contMDiff_frameRatio_family he hdet hA).prodMk_space
      ((contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => hA i j).prodMk_space
        (contMDiff_family_of_point (imQCLM.contMDiff.comp hn))))).congr fun p => ?_
  simp only [transportQuadratic, LinearMap.mk₂_apply, Function.comp_apply, hG, quadraticPolar_im,
    spinorInner_im_eq_inner, spinorSMul_I, clifford]
  rfl

/-- The weighted equations vanish with the equations. -/
theorem transported_row_eq_zero_iff {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) {ρ : ℝ}
    (hρ : ρ ≠ 0) (s : ℍ[ℝ] × (Fin 3 → ℝ)) :
    ((ρ • s.1, fun l => ρ * ∑ k, A k l * s.2 k) : ℍ[ℝ] × (Fin 3 → ℝ)) = 0 ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; ext <;> simp⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext ((smul_eq_zero.1 h1).resolve_left hρ) ?_
  refine Matrix.eq_zero_of_vecMul_eq_zero hA (funext fun l => ?_)
  have h3 := (mul_eq_zero.1 (congrFun h2 l)).resolve_left hρ
  simpa [Matrix.vecMul, dotProduct, mul_comm] using h3

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **The equations along a family of frames.**  The polynomial `F₀ + L t c + Q t (c, c)`, with
`F₀` the value of the map of `e` at zero, is the weighted map of `(e' t, u' t)` at the transported
configuration, and its zeros are the configurations transported to monopoles. -/
theorem exists_monopoleFamily (hE : finrank ℝ E = 3)
    (hdet : ∀ t x, 0 < (frameMatrix he (e' t) x).det)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    {u' : ℝ → (x : M) → TangentSpace I x}
    (hdir : ∀ t, direction (he' t) (u' t) = direction he u) :
    ∃ (L : ℝ → Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e))
      (Q : ℝ → Configuration he →L[ℝ] Configuration he →L[ℝ]
        Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
      (ContDiff ℝ ∞ L ∧
        ContDiff ℝ ∞ fun p : ℝ × Configuration he × Configuration he => Q p.1 p.2.1 p.2.2) ∧
      (∀ t c, ⇑(L t c) =ᵐ[frameVolume e]
        fun x => transportLinear he (he' t) (u' t) x (c.1 x)) ∧
      (∀ t c h, ⇑(Q t c h) =ᵐ[frameVolume e]
        fun x => transportQuadratic he (e' t) (direction he u x) x (c.1 x).1 (h.1 x).1) ∧
      ∀ (t : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
        (F₀ : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
        ⇑F₀ =ᵐ[frameVolume e] (fun x => seibergWittenAt he u η x 0) →
        ∀ (c : Configuration he) (c' : Configuration (he' t)),
          (∀ᵐ x ∂frameVolume (e' t), c'.1 x = transportJet he (e' t) x (c.1 x)) →
          (⇑(F₀ + L t c + Q t c c) =ᵐ[frameVolume e] fun x =>
            (frameRatio he (e' t) x • (seibergWittenAt (he' t) (u' t) η x (c'.1 x)).1,
              fun l => frameRatio he (e' t) x * ∑ k, frameMatrix he (e' t) x k l *
                (seibergWittenAt (he' t) (u' t) η x (c'.1 x)).2 k)) ∧
          (IsMonopole (he' t) (u' t) η c' ↔ F₀ + L t c + Q t c c = 0) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨T, hT, hTe⟩ := exists_contDiff_coefficientLp (frameVolume e)
    (fun t x => transportLinear he (he' t) (u' t) x)
    (contMDiff_transportLinear he he' hdet hA hn hdir)
  obtain ⟨Q, hQ, hQe⟩ := exists_contDiff_bilinLp hE he
    (fun t x => transportQuadratic he (e' t) (direction he u x) x)
    (contMDiff_transportQuadratic he hdet hA hn)
  refine ⟨fun t => (T t).comp (frameSobolevJets _ he).subtypeL, Q,
    ⟨hT.clm_comp contDiff_const, hQ⟩, fun t c => hTe t c.1, hQe, ?_⟩
  intro t η F₀ hF₀ c c' hc'
  have hac := frameVolume_absolutelyContinuous_of_frames (he' t) he
  have hac' := frameVolume_absolutelyContinuous_of_frames he (he' t)
  have hval : ⇑(F₀ + (T t).comp (frameSobolevJets _ he).subtypeL c + Q t c c) =ᵐ[frameVolume e]
      fun x => (frameRatio he (e' t) x • (seibergWittenAt (he' t) (u' t) η x (c'.1 x)).1,
        fun l => frameRatio he (e' t) x * ∑ k, frameMatrix he (e' t) x k l *
          (seibergWittenAt (he' t) (u' t) η x (c'.1 x)).2 k) := by
    filter_upwards [Lp.coeFn_add (F₀ + (T t).comp (frameSobolevJets _ he).subtypeL c) (Q t c c),
      Lp.coeFn_add F₀ ((T t).comp (frameSobolevJets _ he).subtypeL c), hF₀, hTe t c.1,
      hQe t c c, hac hc'] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.add_apply]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) h3 h4) h5).trans ?_
    rw [h6]
    exact (transported_seibergWittenAt he (he' t) (hdir t) η x (hdet t x) (c.1 x)).symm
  refine ⟨hval, ?_⟩
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hne : ∀ x, frameRatio he (e' t) x ≠ 0 := fun x =>
    inv_ne_zero (abs_ne_zero.2 (hdet t x).ne')
  refine ⟨fun hm => ?_, fun hz => ?_⟩
  · filter_upwards [hval, hac hm] with x h1 h2
    rw [h1]
    exact (transported_row_eq_zero_iff (hdet t x).ne' (hne x) _).2 h2
  · refine hac' ?_
    filter_upwards [hval, hz] with x h1 h2
    exact (transported_row_eq_zero_iff (hdet t x).ne' (hne x) _).1 (h1.symm.trans h2)

end SeibergWitten
