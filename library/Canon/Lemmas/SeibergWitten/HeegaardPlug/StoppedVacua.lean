/-
The flux of the vacua of a stopped guided field.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FixedMetric
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantEnergy
import Canon.Lemmas.SeibergWitten.LargeField.OppositeVacuum

/-!
# The vacua of stopped fields

A guided field that is stopped at late times has vacua at each time. We compare their curvature with
that of the connection zero. The flux through the velocity of the one-forms is the difference of the
energies of the connection zero at both ends.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isVacuumData`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField (IsVacuumData)
open SeibergWitten.VortexSurface (formField)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- The energy of the connection zero by the vacua in another frame, which is equal. -/
private theorem ExactField.isZeroEnergy_of_frame_eq {G : ExactField o}
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (h : G.frame = e)
    {n : M → Fin 3 → ℝ} {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ} {v : M → Fin 3 → ℝ}
    (hv : G.field = v) (hW : IsVacuumData he (fun x => ∑ k, n x k • e k x) v W τ)
    (hi : Integrable W (frameVolume e)) :
    G.IsZeroEnergy n ((4 * π)⁻¹ * ∫ y, (fun k => G.form y fun _ => e k y) ⬝ᵥ
      (W y - starCurvature he (fun x => ∑ k, n x k • e k x) 0 y) ∂frameVolume e) := by
  borelize M
  subst h hv
  exact ⟨W, τ, hW, hi, rfl⟩

variable [T2Space M] [CompactSpace M]

/-- Vacua with an integrable curvature, from an energy of the connection zero. -/
private theorem ExactField.IsZeroEnergy.integrable {G : ExactField o} (hG : G.HasMildZeros)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (h : G.frame = e)
    {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ x, n x ≠ 0)
    {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ} {v : M → Fin 3 → ℝ} (hv : G.field = v)
    (hW : IsVacuumData he (fun x => ∑ k, n x k • e k x) v W τ) {β : ℝ}
    (hβ : G.IsZeroEnergy n β) :
    Integrable W (frameVolume e) ∧ ∀ᵐ y ∂frameVolume e, v y ≠ 0 := by
  borelize M
  subst h hv
  obtain ⟨W', τ', hW', hi, -⟩ := hβ
  obtain ⟨_, _, -, h1⟩ := G.exists_isVacuumData (LargeField.isSmoothFunctionFamily_const hn)
    fun _ => hn0
  refine ⟨hi.congr (hG.ae_ne_zero.mono fun x hx => ?_), hG.ae_ne_zero⟩
  obtain ⟨y, hy⟩ := (h1 0 x hx).1
  exact (hW'.starCurvature_eq hx hy).symm.trans (hW.starCurvature_eq hx hy)

variable [ConnectedSpace M] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {D : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- **The vacua of a stopped guided field**: the flux of their curvature through the velocity of the
one-forms, compared with that of the connection zero, is the difference of the energies of the
connection zero at both ends. -/
theorem AlignedField.IsGuided.exists_isVacuumData (h : N.IsGuided K κ ℓ η q D ξ V)
    {G G' : Fin 2 → ExactField o} (hG : IsMovingField D A (G 0) (G 1)) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ) (hG' : ∀ i, (G' i).frame = N.frame ∧
      (G' i).form = (G i).form + differential (𝓡 3) φ ∧ (G' i).HasMildZeros) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {β : Fin 2 → ℝ}
    (hβ : ∀ i, (G' i).IsZeroEnergy n (β i)) {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : ∀ k x, f k x = -N.frame k x) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (W : ℝ → M → Fin 3 → ℝ) (σ : ℝ → M → Fin 3 → Fin 3 → ℝ),
      (∀ t, IsVacuumData N.isFrame (fun x => N.vector (n x) x) (stoppedField D (G 0) (G 1) R t)
        (W t) (σ t) ∧ Integrable (W t) (frameVolume N.frame)) ∧
      let Φ t := ∫ y, deriv (fun t => stoppedForm f D (G 0) (G 1) R t y) t ⬝ᵥ
        (W t y - starCurvature N.isFrame (fun x => N.vector (n x) x) 0 y) ∂frameVolume N.frame
      Continuous Φ ∧ ∫ t, Φ t = 4 * π * (β 0 - β 1) := by
  have hn0 (x : M) : n x ≠ 0 := fun h0 => by simpa [h0] using hn1 x
  have hfr (i : Fin 2) : (G i).frame = N.frame := by
    have h1 := (hG.frame_eq 0).symm.trans (h.frame_eq 0)
    fin_cases i
    exacts [h1, hG.frame_end_eq.trans h1]
  have hfL : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ := by
    obtain rfl : f = fun k x => -N.frame k x := funext₂ hf
    exact FurtherProofs.PropertyP.isLocalFrameOn_neg_fun N.isFrame
  have hfG (k : Fin 3) (x : M) : f k x = -(G 0).frame k x := by rw [hf, hfr]
  let u (x : M) : TangentSpace (𝓡 3) x := ∑ k, n x k • f k x
  have hopp : AreOpposite f N.frame u (fun x => N.vector (n x) x) 0 0 :=
    ⟨funext fun k => funext fun x => by rw [hf, neg_neg], funext fun x => by
      simp [u, ExactField.vector, hf], fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  -- the one-forms
  let p (y : M) (k : Fin 3) : ℝ := frameDeriv f k φ y
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ p := FrameHodge.contMDiff_frameDeriv_pi hfL hφ
  set s := stoppedForm f D (G 0) (G 1) R
  have hs : IsSmoothFunctionFamily s := hG.isSmoothFunctionFamily_stoppedForm hfG R
  have hl : IsSmoothFunctionFamily fun t y => s t y + p y :=
    hs.add (LargeField.isSmoothFunctionFamily_const hp)
  have hv (t : ℝ) : exactForm hfL (fun y => s t y + p y) = stoppedField D (G 0) (G 1) R t := by
    rw [← hG.exactForm_stoppedForm hfL hfG R t]
    funext y k
    have h1 := LargeField.frameCurl_add_mul (he := hfL) (hs.contMDiff t) hp 1 k y
    have h2 : frameCurl hfL (fun i y => p y i) k y = 0 := frameCurl_frameDeriv hfL hφ k y
    simp only [one_mul, h2, add_zero] at h1
    exact h1
  have h0 (t : ℝ) (y : M) (hy : exactForm hfL (fun y => s t y + p y) y = 0) :
      ∀ᶠ z in 𝓝 y, ∀ t', s t' z + p z = s 0 z + p z := by
    rw [hv] at hy
    have h1 := (h.stoppedField_and hG hR t y).2
    rw [hy, zero_dotProduct, mul_zero] at h1
    have hN : Continuous fun x => N.field x ⬝ᵥ N.field x :=
      N.contMDiff.continuous.dotProduct N.contMDiff.continuous
    filter_upwards [hN.continuousAt.eventually_lt_const (h1.trans_lt one_pos)] with z hz t'
    refine congrArg (· + p z) (is_const_of_deriv_eq_zero (fun t => hs.differentiableAt z t)
      (fun t => ?_) t' 0)
    have h2 := hG.norm_deriv_stoppedForm_le hfG one_pos (x := z) (K := 0) (fun s => ?_) hR t
    · rwa [mul_zero, zero_mul, norm_le_zero_iff] at h2
    · have h3 (s : ℝ) : formField (G 0).frame (D s).form z = formField (G 0).frame N.form z :=
        funext fun k => congrArg (fun L => L fun _ => (G 0).frame k z) (h.form_eq s z
          fun j p hp _ hpz => hz.not_ge (hpz ▸ (h.isLineMap j p hp).dotProduct_self.ge))
      simp [h3]
  -- the vacua
  obtain ⟨W, τ, hW⟩ := exists_isVacuumData_exactForm hfL hn hn1 hl
  have hvol : frameVolume f = frameVolume N.frame := (hopp.frameVolume hfL).symm
  have hcurv : starCurvature hfL u 0 = starCurvature N.isFrame (fun x => N.vector (n x) x) 0 := by
    rw [← hopp.starCurvature hfL N.isFrame, neg_zero]
  have hW' (t : ℝ) : IsVacuumData N.isFrame (fun x => N.vector (n x) x)
      (stoppedField D (G 0) (G 1) R t) (W t) (-τ t) := hv t ▸ (hW t).opposite hopp
  have hR' : R + 1 ≤ R + 2 := by linarith
  have hfield (i : Fin 2) : (G' i).field = (G i).field :=
    ExactField.field_eq_of_differential ((hG' i).1.trans (hfr i).symm) hφ (hG' i).2.1
  obtain ⟨h3, h4⟩ := stoppedField_of_le (F := D) (G := G 0) (G' := G 1) hR hR'
  obtain ⟨hi, hz⟩ := (hβ 1).integrable (hG' 1).2.2 (hG' 1).1 hn hn0 ((hfield 1).trans h4.symm)
    (hW' (R + 2))
  rw [← hvol] at hi hz
  rw [← hv] at hz
  obtain ⟨h5, h6, h7⟩ := integral_sub_starCurvature_zero_sub hfL hn hn1 hl h0 hW hi hz (-(R + 2))
    (R + 2)
  have hderiv (t : ℝ) (y : M) : deriv (fun t => s t y + p y) t = deriv (fun t => s t y) t :=
    deriv_add_const (p y)
  simp only [hderiv, hvol, show (fun y => ∑ k, n y k • f k y) = u from rfl, hcurv] at h5 h6 h7
  refine ⟨W, fun t => -τ t, fun t => ⟨hW' t, h5 t⟩, h6, ?_⟩
  -- the ends
  have hend (i : Fin 2) {t : ℝ} (ht : stoppedField D (G 0) (G 1) R t = (G i).field)
      (ht' : ∀ y, s t y = formField f (G i).form y) : ∫ y, (s t y + p y) ⬝ᵥ (W t y -
        starCurvature N.isFrame (fun x => N.vector (n x) x) 0 y) ∂frameVolume N.frame =
          -(4 * π * β i) := by
    have h8 (y : M) : s t y + p y = -fun k => (G' i).form y fun _ => N.frame k y := by
      refine funext fun k => ?_
      have h9 := differential_apply (hφ.mdifferentiable (by simp) y) (f k y)
      rw [show ![f k y] = fun _ => f k y by ext i; fin_cases i; rfl] at h9
      have h10 : (G' i).form y (fun _ => f k y) = -(G' i).form y fun _ => N.frame k y := by
        simp only [hf]
        simpa using ((G' i).form y).map_smul_univ (fun _ => (-1 : ℝ)) fun _ => N.frame k y
      rw [Pi.add_apply, ht', Pi.neg_apply, ← h10, (hG' i).2.1]
      exact congrArg (_ + ·) h9.symm
    have h9 := (hβ i).eq (hG' i).2.2 hn hn0 (ExactField.isZeroEnergy_of_frame_eq (hG' i).1
      ((hfield i).trans ht.symm) (hW' t) (h5 t))
    simp only [h8, neg_dotProduct, integral_neg]
    rw [h9, mul_inv_cancel_left₀ (by positivity)]
    rfl
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := -(R + 2)) (b := R + 2), h7,
    hend 1 h4 fun y => ?_, hend 0 h3 fun y => ?_]
  · ring
  · change stoppedForm f D (G 0) (G 1) R _ y = _
    rw [stoppedForm, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ - -(R + 2) - R),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · change stoppedForm f D (G 0) (G 1) R _ y = _
    rw [stoppedForm, Real.smoothTransition.zero_of_nonpos (by linarith : -(R + 2) - R ≤ 0),
      Real.smoothTransition.one_of_one_le (by linarith)]
    simp
  · refine fun t ht => ?_
    have h8 : |t| ≤ R + 1 := le_of_not_gt fun h8 => ht (by
      simp [s, deriv_stoppedForm_of_lt f D (G 0) (G 1) hR h8])
    exact ⟨by linarith [(abs_le.1 h8).1], by linarith [(abs_le.1 h8).2]⟩

end SeibergWitten.HeegaardPlug
