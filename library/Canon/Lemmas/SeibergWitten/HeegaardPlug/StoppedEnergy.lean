/-
The energy of solutions for a field that moves and then rests.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ZeroEnergy
import Canon.Lemmas.MonopoleFloer.Opposite.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Backwards
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VacuumIntegrable
import Canon.Lemmas.SeibergWitten.VortexSurface.LineValue
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The energy of solutions for a stopped field

A field moves and comes to rest at early and late times. The energy of a solution for a multiple of
it is the fall of the level, up to the flux of the curvature through the velocity of the one-forms.
Here we compare the curvature with that of the vacua. The levels are those of the one-forms of the
field with the differential of one function added.

## Main results

* `SeibergWitten.HeegaardPlug.IsMovingField.integral_flux_eq`: the flux of the vacua is the change
  of the energy of the connection zero.
* `SeibergWitten.HeegaardPlug.IsMovingField.integral_flux_sub_eq`: the flux of a path.
* `SeibergWitten.HeegaardPlug.IsMovingField.exists_integral_le_flux`: the energy of a solution.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Direction

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y}

/-- The curvature depends on `u` only through its direction. -/
private theorem starCurvature_congr (h : e = e') (hu : direction he u = direction he' u') :
    starCurvature he u = starCurvature he' u' := by
  subst h
  funext a y k
  simp only [starCurvature, curvature, hu]

/-- Vacua depend on `u` only through its direction. -/
private theorem isVacuumData_congr (h : e = e') (hu : direction he u = direction he' u')
    {v v' A : Y → Fin 3 → ℝ} {τ : Y → Fin 3 → Fin 3 → ℝ} (hv : v = v')
    (hA : IsVacuumData he u v A τ) : IsVacuumData he' u' v' A τ := by
  subst h hv
  have h1 {x : MonopoleFloer.Field Y} {y : Y} (hx : IsVacuumAt he' u' v x y) :
      IsVacuumAt he u v x y :=
    ⟨hx.isSmoothField, by simpa only [hu] using hx.spinorVector_eq,
      by simpa only [dirac, SeibergWitten.spinorDeriv, hu] using hx.dirac_eq_zero⟩
  refine ⟨fun hy hx => ?_, fun hy hx j k => ?_⟩
  · rw [← hA.starCurvature_eq hy (h1 hx), starCurvature_congr rfl hu]
  · rw [← hA.inner_eq hy (h1 hx)]
    simp only [SeibergWitten.spinorDeriv, hu]

end Direction

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {l A : ℝ → Y → Fin 3 → ℝ} {τ : ℝ → Y → Fin 3 → Fin 3 → ℝ}

/-- **The energy of the connection zero** for one-forms that do not move near the zeros of their
curls. -/
private theorem contDiff_integral_sub (hl : IsSmoothFunctionFamily l)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h0 : ∀ t y, exactForm he (l t) y = 0 → ∀ᶠ z in 𝓝 y, ∀ s, l s z = l 0 z)
    (hA : ∀ t, IsVacuumData he u (exactForm he (l t)) (A t) (τ t)) {s₀ : ℝ}
    (hi : Integrable (A s₀) (frameVolume e))
    (hz : ∀ᵐ y ∂frameVolume e, exactForm he (l s₀) y ≠ 0) :
    let E (t : ℝ) := ∫ y, l t y ⬝ᵥ (A t y - starCurvature he u 0 y) ∂frameVolume e
    (∀ t, Integrable (A t) (frameVolume e)) ∧ ContDiff ℝ 1 E ∧ ∀ t, deriv E t =
      ∫ y, deriv (fun t => l t y) t ⬝ᵥ (A t y - starCurvature he u 0 y) ∂frameVolume e := by
  have hn0 (y : Y) : direction he u y ≠ 0 := fun h => by simpa [h] using hn1 y
  let P : DataPath Y :=
    { frame := fun _ => e
      isLocalFrameOn := fun _ => he
      contMDiff_frame := fun i j => contMDiff_const.congr fun p => he.coeff_self (mem_univ p.2) j i
      direction := direction he u
      contMDiff_direction := hn
      direction_ne_zero := hn0
      form := fun t => exactForm he (l t)
      contMDiff_form := isSmoothFunctionFamily_frameCurl hl
      isTame := fun t => by
        borelize Y
        exact isTame_exactPerturbation (IsSmoothFunctionFamily.contMDiff hl t) }
  have hd (t : ℝ) : direction he u = direction (P.isLocalFrameOn t) (P.datum t).field := by
    funext y
    have h1 : ∑ j, direction he u y j ^ 2 = 1 := by simpa only [sq, dotProduct] using hn1 y
    refine Eq.trans ?_ (P.direction_datum t y).symm
    change _ = (√(∑ j, direction he u y j ^ 2))⁻¹ • direction he u y
    rw [h1, Real.sqrt_one, inv_one, one_smul]
  have hF (t : ℝ) : starCurvature (P.isLocalFrameOn t) (P.datum t).field = starCurvature he u :=
    (starCurvature_congr rfl (hd t)).symm
  have hA' (t : ℝ) : IsVacuumData (P.isLocalFrameOn t) (P.datum t).field (P.form t) (A t) (τ t) :=
    isVacuumData_congr rfl (hd t) rfl (hA t)
  have h0' (t : ℝ) (y : Y) (hy : P.form t y = 0) : ∃ μ : ℝ → ℝ, ∀ᶠ z in 𝓝 y, ∀ s,
      l s z = μ s • l 0 z ∧ ∀ i, P.frame s i z = μ s • P.frame 0 i z :=
    ⟨fun _ => 1, (h0 t y hy).mono fun z hz s =>
      ⟨by rw [one_smul, hz], fun i => (one_smul ℝ (e i z)).symm⟩⟩
  have hz0 : frameVolume (P.frame 0) {y | P.form 0 y = 0} = 0 := by
    refine measure_mono_null (fun y hy => not_not.2 ?_) (ae_iff.1 hz)
    obtain ⟨μ, hμ⟩ := P.exists_form_eq_sq_smul hl (fun _ _ _ => rfl) h0' 0 hy
    exact ((hμ.self_of_nhds s₀).2.2.trans (congrArg _ hy)).trans (smul_zero _)
  obtain ⟨-, -, hAi, -⟩ := P.exists_integral_sub_starCurvature_eq hl (fun _ _ _ => rfl) h0' hA' hi
    hz
  obtain ⟨-, h1, h2⟩ := P.contDiff_integral_sub_starCurvature_zero hl (fun _ _ _ => rfl) hA'
    (hAi 0) hz0 h0'
  simp only [hF] at h1 h2
  have h3 (s t : ℝ) (y : Y) : frameMatrix (P.isLocalFrameOn s) (P.frame t) y = 1 :=
    frameMatrix_self he y
  have h4 (t : ℝ) (y : Y) : P.formSpeed l t y = deriv (fun t => l t y) t := by
    rw [deriv_pi fun k => differentiableAt_pi.1 (hl.differentiableAt y t) k]
    funext k
    simp only [DataPath.formSpeed, h3, Matrix.one_mulVec]
  refine ⟨hAi, h1, fun t => (h2 t).trans ?_⟩
  simp [h4, DataPath.strain, P]

variable {o : Manifold.Orientation (𝓡 3) Y}

omit [ConnectedSpace Y] in
/-- The energy of the connection zero, from any vacua. -/
private theorem ExactField.IsZeroEnergy.integral_eq {H : ExactField o} {b : ℝ}
    (hb : H.IsZeroEnergy (direction he u) b) (hH : H.HasMildZeros) (hHe : H.frame = e)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v W : Y → Fin 3 → ℝ}
    {τ : Y → Fin 3 → Fin 3 → ℝ} (hW : IsVacuumData he u v W τ) (hv : v = H.field) :
    Integrable W (frameVolume e) ∧ (∀ᵐ y ∂frameVolume e, v y ≠ 0) ∧
      ∫ y, formField e H.form y ⬝ᵥ (W y - starCurvature he u 0 y) ∂frameVolume e =
        4 * Real.pi * b := by
  subst hHe hv
  have hn0 (y : Y) : direction he u y ≠ 0 := fun h => by simpa [h] using hn1 y
  have hd : direction he u = direction H.isFrame fun y => H.vector (direction he u y) y :=
    (ExactField.direction_eq hn1).symm
  have hW' := isVacuumData_congr rfl hd rfl hW
  have hi := hH.integrable hn hn1 hW'
  refine ⟨hi, hH.ae_ne_zero, ?_⟩
  borelize Y
  rw [hb.eq hH hn hn0 ⟨W, τ, hW', hi, rfl⟩, VortexLine.energy,
    mul_inv_cancel_left₀ (by positivity), starCurvature_congr rfl hd]
  rfl

variable {F : ℝ → ExactField o} {A : Set Y} {G G' : ExactField o}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The stopped one-forms are smooth, in the frame of the fields. -/
private theorem IsMovingField.isSmoothFunctionFamily_stoppedForm_self (hF : IsMovingField F A G G')
    (R : ℝ) : IsSmoothFunctionFamily (stoppedForm G.frame F G G' R) := by
  refine (hF.isSmoothFunctionFamily_stoppedForm (e := fun k y => -G.frame k y) (fun _ _ => rfl)
    R).neg.congr fun p => ?_
  rw [stoppedForm_opposite fun _ _ => rfl, neg_neg]

/-- **The energies of the connection zero** at the ends of a stopped field differ by the flux of the
vacua through the velocity of the one-forms. -/
theorem IsMovingField.integral_flux_eq (hF : IsMovingField F A G G') (hGe : G.frame = e) {R : ℝ}
    (hR : 0 ≤ R) (h0 : ∀ t y, stoppedField F G G' R t y = 0 → ∀ᶠ z in 𝓝 y,
      (∀ s, (F s).form z = G.form z) ∧ G'.form z = G.form z)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {W : ℝ → Y → Fin 3 → ℝ} {τ : ℝ → Y → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ t, IsVacuumData he u (stoppedField F G G' R t) (W t) (τ t)) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {H H' : ExactField o} (hH : H.HasMildZeros)
    (hH' : H'.HasMildZeros) (hHG : H.frame = e ∧ H.field = G.field ∧
      H.form = G.form + differential (𝓡 3) f)
    (hHG' : H'.frame = e ∧ H'.field = G'.field ∧ H'.form = G'.form + differential (𝓡 3) f)
    {b b' : ℝ} (hb : H.IsZeroEnergy (direction he u) b)
    (hb' : H'.IsZeroEnergy (direction he u) b') :
    let E (t : ℝ) := ∫ y, deriv (fun t => stoppedForm e F G G' R t y) t ⬝ᵥ
      (W t y - starCurvature he u 0 y) ∂frameVolume e
    (∀ t, Integrable (W t) (frameVolume e)) ∧ Continuous E ∧ (∀ t, R + 1 < |t| → E t = 0) ∧
      ∫ t, E t = 4 * Real.pi * (b' - b) := by
  subst hGe
  set d := formField G.frame (differential (𝓡 3) f)
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d :=
    contMDiff_formField he (isSmoothForm_differential hf)
  have hs := hF.isSmoothFunctionFamily_stoppedForm_self R
  have hl : IsSmoothFunctionFamily fun t y => stoppedForm G.frame F G G' R t y + d y :=
    hs.add (hd.comp contMDiff_snd)
  -- the curls of the one-forms
  have hcurl (t : ℝ) : exactForm he (fun y => stoppedForm G.frame F G G' R t y + d y) =
      stoppedField F G G' R t := by
    have ho : AreOpposite G.frame (fun k y => -G.frame k y) u (fun y => -u y) 0 0 :=
      ⟨rfl, rfl, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
    have he' := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun he
    rw [← hF.exactForm_stoppedForm he' (fun _ _ => rfl)]
    funext y k
    have h1 : frameCurl he (fun i y => d y i) k y = 0 := by
      have h1 : (fun i y => d y i) = fun i => frameDeriv G.frame i f := by
        funext i y
        have h2 := differential_apply (hf.mdifferentiable (by simp) y) (G.frame i y)
        rw [show ![G.frame i y] = fun _ => G.frame i y by ext i; fin_cases i; rfl] at h2
        exact h2
      rw [h1]
      exact frameCurl_frameDeriv he hf k y
    have h2 := frameCurl_add_mul (he := he) (hs.contMDiff t) hd 1 k y
    simp only [h1, one_mul, add_zero] at h2
    have h3 (i : Fin 3) : (fun y => stoppedForm (fun k y => -G.frame k y) F G G' R t y i) =
        -fun y => stoppedForm G.frame F G G' R t y i :=
      funext fun y => congrFun (stoppedForm_opposite (fun _ _ => rfl) F G' R t y) i
    refine h2.trans ?_
    simp only [exactForm, frameCurl, h3, stoppedForm_opposite (e := fun k y => -G.frame k y)
      (fun _ _ => rfl) F G' R t y, frameDeriv_neg, ho.frameDeriv, ho.structureFunction he he',
      Pi.neg_apply, neg_mul_neg, neg_neg]
  have hR' : R + 1 ≤ R + 2 := by linarith
  have h1 := stoppedField_of_le (F := F) (G := G) (G' := G') hR hR'
  have h2 := stoppedForm_of_le (e := G.frame) (F := F) (G := G) (G' := G') hR hR'
  obtain ⟨hi, hz, hE0⟩ := hb.integral_eq hH hHG.1 hn hn1 (hW (-(R + 2))) (h1.1.trans hHG.2.1.symm)
  obtain ⟨-, -, hE1⟩ := hb'.integral_eq hH' hHG'.1 hn hn1 (hW (R + 2)) (h1.2.trans hHG'.2.1.symm)
  have h0' (t : ℝ) (y : Y)
      (hy : exactForm he (fun y => stoppedForm G.frame F G G' R t y + d y) y = 0) :
      ∀ᶠ z in 𝓝 y, ∀ s, stoppedForm G.frame F G G' R s z + d z =
        stoppedForm G.frame F G G' R 0 z + d z := by
    rw [hcurl] at hy
    have h (s : ℝ) (z : Y) (hz : (∀ s, (F s).form z = G.form z) ∧ G'.form z = G.form z) :
        stoppedForm G.frame F G G' R s z = formField G.frame G.form z := by
      have h {E : ExactField o} (hE : E.form z = G.form z) :
          formField G.frame E.form z = formField G.frame G.form z :=
        funext fun k => congrArg (fun B => B fun _ => G.frame k z) hE
      simp [stoppedForm, h (hz.1 s), h hz.2]
    exact (h0 t y hy).mono fun z hz s => by rw [h s z hz, h 0 z hz]
  obtain ⟨hWi, hE, hE'⟩ := contDiff_integral_sub (A := W) (τ := τ) hl hn hn1 h0'
    (fun t => (hcurl t).symm ▸ hW t) hi ((hcurl _).symm ▸ hz)
  · simp only [deriv_add_const] at hE'
    rw [← funext hE']
    have h0 (t : ℝ) (ht : R + 1 < |t|) : deriv (fun t => ∫ y, (stoppedForm G.frame F G G' R t y +
        d y) ⬝ᵥ (W t y - starCurvature he u 0 y) ∂frameVolume G.frame) t = 0 :=
      (hE' t).trans (by simp [deriv_stoppedForm_of_lt _ _ _ _ hR ht])
    refine ⟨hWi, hE.continuous_deriv le_rfl, h0, ?_⟩
    have hd (H G : ExactField o) (h : H.form = G.form + differential (𝓡 3) f) (e y) :
        formField e G.form y + formField e (differential (𝓡 3) f) y =
          formField e H.form y := by
      rw [h]
      rfl
    rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -(R + 2)) (b := R + 2),
      intervalIntegral.integral_deriv_eq_sub (fun t _ => hE.differentiable one_ne_zero t)
        ((hE.continuous_deriv le_rfl).intervalIntegrable _ _), mul_sub, ← hE0, ← hE1]
    · simp only [h2.1, h2.2, d, hd H G hHG.2.2, hd H' G' hHG'.2.2]
    · intro t ht
      by_contra h
      refine ht (h0 t ?_)
      by_contra! h4
      exact h ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩

/-- **The flux of a path** through the velocity of the one-forms, compared with that of the
connection zero, is the change of the energies, up to the flux compared with that of the vacua. -/
theorem IsMovingField.integral_flux_sub_eq (hF : IsMovingField F A G G') (hGe : G.frame = e) {R : ℝ}
    (hR : 0 ≤ R) (h0 : ∀ t y, stoppedField F G G' R t y = 0 → ∀ᶠ z in 𝓝 y,
      (∀ s, (F s).form z = G.form z) ∧ G'.form z = G.form z)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {W : ℝ → Y → Fin 3 → ℝ} {τ : ℝ → Y → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ t, IsVacuumData he u (stoppedField F G G' R t) (W t) (τ t)) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {H H' : ExactField o} (hH : H.HasMildZeros)
    (hH' : H'.HasMildZeros) (hHG : H.frame = e ∧ H.field = G.field ∧
      H.form = G.form + differential (𝓡 3) f)
    (hHG' : H'.frame = e ∧ H'.field = G'.field ∧ H'.form = G'.form + differential (𝓡 3) f)
    {b b' : ℝ} (hb : H.IsZeroEnergy (direction he u) b)
    (hb' : H'.IsZeroEnergy (direction he u) b') {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) :
    let α t y := deriv (fun t => stoppedForm e F G G' R t y) t
    ∫ t, ∫ y, α t y ⬝ᵥ (starCurvature he u (z t).1 y - starCurvature he u 0 y) ∂frameVolume e =
      4 * Real.pi * (b' - b) +
        ∫ t, ∫ y, α t y ⬝ᵥ (starCurvature he u (z t).1 y - W t y) ∂frameVolume e := by
  intro α
  obtain ⟨hWi, hE, hE0, h2⟩ := hF.integral_flux_eq hGe hR h0 hn hn1 hW hf hH hH' hHG hHG' hb hb'
  have := isFiniteMeasure_frameVolume he
  have hα : Continuous fun p : ℝ × Y => α p.1 p.2 := by
    subst hGe
    exact (hF.isSmoothFunctionFamily_stoppedForm_self R).deriv.continuous
  have hFz : Continuous fun p : ℝ × Y => starCurvature he u (z p.1).1 p.2 :=
    continuous_pi fun k => (isSmoothFunctionFamily_starCurvature
      (a := fun t => (z t).1) hn hz.1 k).continuous
  have hF0 : Continuous (starCurvature he u 0) := continuous_pi fun k =>
    continuous_starCurvature hn contMDiff_const k
  set Φ : ℝ → ℝ := fun t => ∫ y, α t y ⬝ᵥ (starCurvature he u (z t).1 y - starCurvature he u 0 y)
    ∂frameVolume e
  set E : ℝ → ℝ := fun t => ∫ y, α t y ⬝ᵥ (W t y - starCurvature he u 0 y) ∂frameVolume e
  have h3 (t : ℝ) : ∫ y, α t y ⬝ᵥ (starCurvature he u (z t).1 y - W t y) ∂frameVolume e =
      Φ t - E t := by
    have hαt : Continuous (α t) := hα.comp (by fun_prop : Continuous fun y => (t, y))
    have hFt : Continuous (starCurvature he u (z t).1) :=
      hFz.comp (by fun_prop : Continuous fun y => (t, y))
    have hi {g : Y → Fin 3 → ℝ} (hg : Continuous g) : Integrable g (frameVolume e) :=
      hg.integrable_of_hasCompactSupport (.of_compactSpace _)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      (integral_sub (integrable_dotProduct hαt (hi (hFt.sub hF0)))
        (integrable_dotProduct hαt ((hWi t).sub (hi hF0))))
    exact (congrArg _ (sub_sub_sub_cancel_right _ _ _).symm).trans (dotProduct_sub _ _ _)
  have hΦ : Continuous Φ := by
    have h4 := continuous_parametric_integral_of_continuous (μ := frameVolume e) (f := fun t y =>
      α t y ⬝ᵥ (starCurvature he u (z t).1 y - starCurvature he u 0 y))
      (hα.dotProduct (hFz.sub (hF0.comp continuous_snd))) isCompact_univ
    simpa only [Measure.restrict_univ] using h4
  have hs {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, R + 1 < |t| → g t = 0) : Integrable g := by
    refine hg.integrable_of_hasCompactSupport (.intro (isCompact_Icc (a := -(R + 1)) (b := R + 1))
      fun t ht => h0 t ?_)
    by_contra! h4
    exact ht (abs_le.1 h4)
  rw [integral_congr_ae (ae_of_all _ h3), integral_sub (hs hΦ fun t ht => ?_) (hs hE hE0), h2]
  · ring
  · simp [Φ, α, deriv_stoppedForm_of_lt _ _ _ _ hR ht]

/-- The velocity and the curvature of a path read backwards, up to a gauge transformation. -/
private theorem isSmoothFamily_of_reverseField {D : SliceDatum}
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
    {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice) {z path : ℝ → MonopoleFloer.Field D.Slice}
    (hz : ∀ t, path t = gaugeField D.isLocalFrameOn D.field γ (reverseField z t))
    (hs : IsSmoothFamily path) : IsSmoothFamily z ∧ ∀ t,
      fieldNorm D.frame 0 (timeDeriv 1 path t) = fieldNorm e 0 (timeDeriv 1 z (-t)) ∧
        starCurvature D.isLocalFrameOn D.field (path t).1 = starCurvature he u (z (-t)).1 := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have h1 : IsSmoothFamily (reverseField z) := by
    have h1 := isSmoothFamily_gaugeField D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hs
      (G := fun _ y => (γ y)⁻¹) ((inv_mem_gaugeGroup hγ).1.comp contMDiff_snd)
        fun _ => (inv_mem_gaugeGroup hγ).2
    simpa only [hz, gaugeField_inv_gaugeField D.field_ne_zero hγ] using h1
  have h2 : IsSmoothFamily fun t => oppositeField (z t) := by
    have h2 := isSmoothFamily_comp h1 (f := fun t => -t) contDiff_neg
    simpa only [reverseField, neg_neg] using h2
  refine ⟨⟨h2.1.neg.congr fun p => (neg_neg _).symm, h2.2⟩, fun t => ⟨?_, ?_⟩⟩
  · have h4 := fieldNorm_timeDeriv_gaugeField_sub D.isLocalFrameOn D.field_ne_zero hγ h2 0 t
    have h5 : path = fun s => gaugeField D.isLocalFrameOn D.field γ (oppositeField (z (0 - s))) :=
      funext fun s => by rw [hz, zero_sub]; rfl
    rw [h5, h4, zero_sub]
    exact (congrArg (fieldNorm _ 0) (congrFun (timeDeriv_turnPath 1 z) (-t))).trans
      (ho.fieldNorm he 0 _)
  · rw [hz, starCurvature_gaugeField hn (fun y => ?_) hγ (isSmoothField_slice h1 t)]
    · exact ho.starCurvature he D.isLocalFrameOn _
    · exact dotProduct_direction_self _ _ (D.field_ne_zero y)

/-- The energy of a rigid line for a stopped field, read backwards. -/
private theorem IsMovingField.exists_integral_le {D : SliceDatum}
    {o : Manifold.Orientation (𝓡 3) D.Slice} {F : ℝ → ExactField o} {A : Set D.Slice}
    {G G' : ExactField o} (hF : IsMovingField F A G G')
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (hGe : G.frame = e)
    (ho : AreOpposite e D.frame u D.field 0 0) {c : MonopoleFloer.Field D.Slice}
    (hD : D.perturbation = fun _ => c) {r S S' : ℝ} (hS : 0 ≤ S) (hS' : S + 1 < S') {m : ℕ}
    {b : Fin m → ℝ → ℝ} {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
    {z path : ℝ → MonopoleFloer.Field D.Slice} {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice)
    (hz : ∀ t, path t = gaugeField D.isLocalFrameOn D.field γ (reverseField z t))
    (h : D.IsRigidLine (fun t => r • stoppedField F G G' S (-t)) S' b η x y path) :
    IsSmoothFamily z ∧ ∃ k l, D.HasDegree x k ∧ D.HasDegree y l ∧
      ∀ (hx : IsTame D.isLocalFrameOn D.field fun _ => (r • G'.field, 0))
        (hy : IsTame D.isLocalFrameOn D.field fun _ => (r • G.field, 0)) (t₀ t₁ : ℝ), t₀ ≤ t₁ →
      ∫ t in t₀..t₁, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤
        4 * ((D.perturb hx).value x k - (D.perturb hy).value y l) +
          r * ∫ t, ∫ y, deriv (fun t => stoppedForm e F G G' S t y) t ⬝ᵥ
            (starCurvature he u (z t).1 y - starCurvature he u 0 y) ∂frameVolume e := by
  obtain ⟨l, hk, hl⟩ := h.exists_hasDegree hD
  obtain ⟨hzs, hz'⟩ := isSmoothFamily_of_reverseField (he := he) ho hγ hz h.isMovingLine.smooth
  refine ⟨hzs, _, l, hk, hl, fun hx hy t₀ t₁ ht => ?_⟩
  have heD (k : Fin 3) (y : D.Slice) : D.frame k y = -G.frame k y := by rw [ho.frame, hGe]
  set ξ : ℝ → D.Slice → Fin 3 → ℝ := fun t y => r • stoppedForm D.frame F G G' S (-t) y
  have hξ : IsSmoothFunctionFamily ξ :=
    (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
      ((hF.isSmoothFunctionFamily_stoppedForm heD S).comp
        ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have h0 (t : ℝ) (y : D.Slice) : ξ t y = -r • stoppedForm e F G G' S (-t) y := by
    subst hGe
    change r • stoppedForm D.frame F G G' S (-t) y = _
    rw [stoppedForm_opposite heD]
    module
  have h1 (t : ℝ) (y : D.Slice) : deriv (fun s => ξ s y) t =
      r • deriv (fun t => stoppedForm e F G G' S t y) (-t) := by
    simp only [h0]
    rw [deriv_fun_const_smul_field, deriv_comp_neg (fun t => stoppedForm e F G G' S t y)]
    module
  have h2 := h.integral_sq_le_value_sub hξ.deriv (fun t ht => funext fun y => ?_)
    (fun t y k => ?_) (k := l + m) (l := l) (by simp) (neg_le_neg ht)
  · have hv {v v' : D.Slice → Fin 3 → ℝ} (hv : v = v')
        (h1 : IsTame D.isLocalFrameOn D.field fun _ => (v, 0))
        (h2 : IsTame D.isLocalFrameOn D.field fun _ => (v', 0)) (x k) :
        (D.perturb h1).value x k = (D.perturb h2).value x k := by
      subst hv
      rfl
    have hw := stoppedField_of_le (F := F) (G := G) (G' := G') hS hS'.le
    rw [hv (by rw [neg_neg, hw.2]) _ hx x, hv (by rw [hw.1]) _ hy y] at h2
    have h3 : starCurvature D.isLocalFrameOn D.field 0 = starCurvature he u 0 := by
      rw [← ho.starCurvature he D.isLocalFrameOn 0, neg_zero]
    simp only [(hz' _).1, (hz' _).2, h1, ho.frameVolume he, h3, smul_dotProduct, smul_eq_mul,
      integral_const_mul] at h2
    rw [intervalIntegral.integral_comp_neg fun t => fieldNorm e 0 (timeDeriv 1 z t) ^ 2, neg_neg,
      neg_neg, integral_neg_eq_self (fun t => ∫ y, deriv (fun t => stoppedForm e F G G' S t y) t ⬝ᵥ
        (starCurvature he u (z t).1 y - starCurvature he u 0 y) ∂frameVolume e) volume] at h2
    exact h2
  · rw [h1, deriv_stoppedForm_of_lt _ _ _ _ hS (by rw [abs_neg]; linarith), smul_zero]
    rfl
  · have h3 (s : ℝ) : r • stoppedField F G G' S (-s) = exactForm D.isLocalFrameOn (ξ s) := by
      rw [← hF.exactForm_stoppedForm D.isLocalFrameOn heD]
      funext y k
      exact (frameCurl_const_mul D.isLocalFrameOn r (fun j => (contMDiff_pi_space.1
        ((hF.isSmoothFunctionFamily_stoppedForm heD S).contMDiff (-s)) j y).mdifferentiableAt
          (by simp)) k).symm
    have h4 (i : Fin 3) (y : D.Slice) : deriv (fun s => ξ s y) t i = deriv (fun s => ξ s y i) t :=
      (hasDerivAt_pi.1 (hξ.differentiableAt y t).hasDerivAt i).deriv.symm
    simp only [h3, h4]
    exact deriv_frameCurl hξ k t y

/-- **The energy of a rigid line for a stopped field**, read backwards, is at most a multiple of the
fall of the level, up to the flux of the curvature through the velocity of the one-forms. -/
theorem IsMovingField.exists_integral_le_flux {D : SliceDatum} [ConnectedSpace D.Slice]
    {o : Manifold.Orientation (𝓡 3) D.Slice} {F : ℝ → ExactField o} {A : Set D.Slice}
    {G G' : ExactField o} (hF : IsMovingField F A G G')
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (hGe : G.frame = e)
    (hDe : D.frame = fun k y => -e k y) (hu : direction he u = direction D.isLocalFrameOn D.field)
    {c : MonopoleFloer.Field D.Slice} (hD : D.perturbation = fun _ => c) {r S S' : ℝ} (hS : 0 ≤ S)
    (hS' : S + 1 < S') (h0 : ∀ t y, stoppedField F G G' S t y = 0 → ∀ᶠ z in 𝓝 y,
      (∀ s, (F s).form z = G.form z) ∧ G'.form z = G.form z) {f : D.Slice → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {H H' : ExactField o} (hH : H.HasMildZeros)
    (hH' : H'.HasMildZeros)
    (hHG : H.frame = e ∧ H.field = G.field ∧ H.form = G.form + differential (𝓡 3) f)
    (hHG' : H'.frame = e ∧ H'.field = G'.field ∧ H'.form = G'.form + differential (𝓡 3) f)
    {β β' : ℝ} (hβ : H.IsZeroEnergy (direction he u) β)
    (hβ' : H'.IsZeroEnergy (direction he u) β') {m : ℕ} {b : Fin m → ℝ → ℝ}
    {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
    {z path : ℝ → MonopoleFloer.Field D.Slice} {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice)
    (hz : ∀ t, path t = gaugeField D.isLocalFrameOn D.field γ (reverseField z t))
    (h : D.IsRigidLine (fun t => r • stoppedField F G G' S (-t)) S' b η x y path)
    {W : ℝ → D.Slice → Fin 3 → ℝ} {τ : ℝ → D.Slice → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ t, IsVacuumData he u (stoppedField F G G' S t) (W t) (τ t)) :
    ∃ k l, D.HasDegree x k ∧ D.HasDegree y l ∧
      ∀ (hx : IsTame D.isLocalFrameOn D.field fun _ => (r • G'.field, 0))
        (hy : IsTame D.isLocalFrameOn D.field fun _ => (r • G.field, 0)) (t₀ t₁ : ℝ), t₀ ≤ t₁ →
      ∫ t in t₀..t₁, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤
        4 * (((D.perturb hx).value x k + Real.pi * r * β') -
          ((D.perturb hy).value y l + Real.pi * r * β)) +
          r * ∫ t, ∫ y, deriv (fun t => stoppedForm e F G G' S t y) t ⬝ᵥ
            (starCurvature he u (z t).1 y - W t y) ∂frameVolume e := by
  have ho : AreOpposite e D.frame (fun y => -D.field y) D.field 0 0 :=
    ⟨hDe, funext fun y => (neg_neg _).symm, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  have hu' : direction he u = direction he fun y => -D.field y :=
    hu.trans (ho.direction he D.isLocalFrameOn)
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) :=
    hu ▸ SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero
  have hn1 (y : D.Slice) : direction he u y ⬝ᵥ direction he u y = 1 := by
    rw [hu]
    exact dotProduct_direction_self _ _ (D.field_ne_zero y)
  obtain ⟨hzs, k, l, hk, hl, h1⟩ := hF.exists_integral_le (he := he) hGe ho hD hS hS' hγ hz h
  have h2 := hF.integral_flux_sub_eq hGe hS h0 hn hn1 hW hf hH hH' hHG hHG' hβ hβ' hzs
  refine ⟨k, l, hk, hl, fun hx hy t₀ t₁ ht => (h1 hx hy t₀ t₁ ht).trans (le_of_eq ?_)⟩
  rw [← starCurvature_congr rfl hu', h2]
  ring

end SeibergWitten.HeegaardPlug
