/-
The flux identity of solutions near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.FibreFlux
import Canon.Lemmas.SeibergWitten.ZeroLine.MixedPart

/-!
# The flux identity near a line of zeros

The mixed density of a solution near a line of zeros is nearly a divergence. We integrate it against
a product of two cut-off functions, one along the line and one across it. The terms that are left
contain the derivatives of the cut-off functions; those of the first function are integrals over the
fibres.

## Main definitions

* `SeibergWitten.ZeroLine.fluxFst`, `SeibergWitten.ZeroLine.fluxSnd`: the components of the flux.
* `SeibergWitten.ZeroLine.fibreConnection`: the connection over a fibre.

## Main results

* `SeibergWitten.ZeroLine.IsSolutionOn.dbarAlong_flux`: the divergence of the flux.
* `SeibergWitten.ZeroLine.IsSolutionOn.integral_mixedDensity_eq`: the flux identity.
-/

open Complex EmbeddedContact MeasureTheory Metric SeibergWitten.PlaneVortex Set
open StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ K R : ℝ} {c : ℂ × ℂ → ℝ} {m b z : ℂ} {w : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
  {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β l η : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

/-- The operator of the trivial connection. -/
theorem dbarAlong_zero (f : ℂ × ℂ → ℂ) (x p : ℂ × ℂ) :
    dbarAlong 0 f x p = fderiv ℝ f p x + I * fderiv ℝ f p (I • x) := by
  simp [dbarAlong, covariantDeriv]

/-- The component of the flux along the line of zeros. -/
def fluxFst (m : ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (β : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  delAlong A β (1, 0) p * conj (β p) + I * conj m * p.2 * (A p (0, 1) + I * A p (0, I))

/-- The component of the flux across the line of zeros. -/
def fluxSnd (m : ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (β : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  delAlong A β (0, 1) p * conj (β p) - I * conj m * p.2 * (A p (1, 0) + I * A p (I, 0))

/-- Covariant derivatives of smooth sections are smooth. -/
theorem contDiffOn_covariantDeriv (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hη : ContDiffOn ℝ ∞ η U) (x : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p => covariantDeriv A η p x) U :=
  ((hη.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).add
    ((contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn
      (hA.clm_apply contDiffOn_const))).mul hη)

/-- The operators take smooth sections to smooth sections. -/
theorem contDiffOn_delAlong (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hη : ContDiffOn ℝ ∞ η U) (x : ℂ × ℂ) : ContDiffOn ℝ ∞ (delAlong A η x) U :=
  (contDiffOn_covariantDeriv hU hA hη x).sub
    (contDiffOn_const.mul (contDiffOn_covariantDeriv hU hA hη (I • x)))

private theorem contDiffOn_connection (hA : ContDiffOn ℝ ∞ A U) (a : ℂ) (x y : ℂ × ℂ) :
    ContDiffOn ℝ ∞ (fun p => a * p.2 * (A p x + I * A p y : ℂ)) U :=
  (contDiffOn_const.mul contDiffOn_snd).mul ((ofRealCLM.contDiff.comp_contDiffOn
    (hA.clm_apply contDiffOn_const)).add (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn
      (hA.clm_apply contDiffOn_const))))

/-- The flux is smooth. -/
theorem contDiffOn_flux (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hβ : ContDiffOn ℝ ∞ β U) :
    ContDiffOn ℝ ∞ (fluxFst m A β) U ∧ ContDiffOn ℝ ∞ (fluxSnd m A β) U :=
  ⟨((contDiffOn_delAlong hU hA hβ _).mul (conjCLE.contDiff.comp_contDiffOn hβ)).add
    (contDiffOn_connection hA _ _ _),
    ((contDiffOn_delAlong hU hA hβ _).mul (conjCLE.contDiff.comp_contDiffOn hβ)).sub
    (contDiffOn_connection hA _ _ _)⟩

private theorem fderiv_connection (hA : DifferentiableAt ℝ A p) (a : ℂ) (x y v : ℂ × ℂ) :
    DifferentiableAt ℝ (fun q => a * q.2 * (A q x + I * A q y : ℂ)) p ∧
    fderiv ℝ (fun q => a * q.2 * (A q x + I * A q y : ℂ)) p v =
      a * v.2 * (A p x + I * A p y) +
        a * p.2 * (fderiv ℝ A p v x + I * fderiv ℝ A p v y) := by
  have h (x : ℂ × ℂ) : HasFDerivAt (fun q => (A q x : ℂ))
      (ofRealCLM ∘L (ContinuousLinearMap.apply ℝ ℝ x ∘L fderiv ℝ A p)) p :=
    (ofRealCLM ∘L ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp p hA.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) p :=
    hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q => a * q.2 * (A q x + I * A q y : ℂ)) _ p :=
    (h2.const_mul a).mul ((h x).add ((h y).const_mul I))
  refine ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv]
  simp
  ring

/-- **The flux** of a solution: its divergence is nearly the mixed density. -/
theorem IsSolutionOn.dbarAlong_flux (h : IsSolutionOn κ c w U A α β) (hU : IsOpen U) (hp : p ∈ U) :
    dbarAlong 0 (fluxFst m A β) (1, 0) p + dbarAlong 0 (fluxSnd m A β) (0, 1) p =
      ‖delAlong A β (1, 0) p‖ ^ 2 + ‖delAlong A β (0, 1) p‖ ^ 2 +
        2 * κ * (conj (α p) * β p - w p) * conj (conj (α p) * β p - m * conj p.2) := by
  have hn : U ∈ 𝓝 p := hU.mem_nhds hp
  have hA : DifferentiableAt ℝ A p := (h.contDiffOn_form.contDiffAt hn).differentiableAt (by simp)
  have e1 := h.mixedDensity_eq hU hp
  have e2 := h.curvature_eq p hp
  have hd (x : ℂ × ℂ) : DifferentiableAt ℝ (fun q => delAlong A β x q * conj (β q)) p :=
    (h.differentiableAt_delAlong hn x).mul (conjCLE.differentiableAt.comp p
      (h.differentiableAt_snd hn))
  have k1 := fun v => fderiv_connection hA (I * conj m) (0, 1) (0, I) v
  have k2 := fun v => fderiv_connection hA (I * conj m) (1, 0) (I, 0) v
  have f1 (v) : fderiv ℝ (fluxFst m A β) p v =
      fderiv ℝ (fun q => delAlong A β (1, 0) q * conj (β q)) p v +
      fderiv ℝ (fun q => I * conj m * q.2 * (A q (0, 1) + I * A q (0, I) : ℂ)) p v := by
    rw [← add_apply, ← fderiv_add (hd _) (k1 0).1]
    rfl
  have f2 (v) : fderiv ℝ (fluxSnd m A β) p v =
      fderiv ℝ (fun q => delAlong A β (0, 1) q * conj (β q)) p v -
      fderiv ℝ (fun q => I * conj m * q.2 * (A q (1, 0) + I * A q (I, 0) : ℂ)) p v := by
    rw [← sub_apply, ← fderiv_sub (hd _) (k2 0).1]
    rfl
  simp only [dbarAlong_zero, f1, f2, (k1 _).2, (k2 _).2] at e1 ⊢
  simp only [mixedDensity, connectionCurvature] at e1 e2
  simp at e1 e2 ⊢
  have e3 : (‖conj (α p) * β p - w p‖ : ℂ) ^ 2 = (conj (α p) * β p - w p) *
      (α p * conj (β p) - conj (w p)) := by
    rw [← Complex.mul_conj']
    simp
  rw [e3] at e1
  linear_combination -e1 + I * conj m * p.2 * e2 + (I * conj m * p.2 *
    (fderiv ℝ A p (I, 0) (0, I) - fderiv ℝ A p (0, I) (I, 0)) - I * conj m * A p (1, 0) +
      2 * κ * conj m * p.2 * (conj (α p) * β p - w p) - I ^ 2 * conj m * A p (I, 0)) * I_sq

/-- The flux where `α` has a logarithm. -/
theorem IsSolutionOn.flux_eq (h : IsSolutionOn κ c w U A α β) (hp : p ∈ U)
    (hl : DifferentiableAt ℝ l p) (h0 : p.2 ≠ 0) (hα : α =ᶠ[𝓝 p] fun q => q.2 * exp (l q)) :
    fluxFst m A β p + conj m * p.2 * dbarAlong 0 l (0, 1) p =
        conj (conj (α p) * β p - m * conj p.2) * delAlong A β (1, 0) p / α p ∧
      fluxSnd m A β p - conj m * p.2 * dbarAlong 0 l (1, 0) p =
        conj (conj (α p) * β p - m * conj p.2) * delAlong A β (0, 1) p / α p := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.2 * exp (l q)) _ p :=
    (hasFDerivAt_snd (p := p)).mul hl.hasFDerivAt.cexp
  have h2 : α p = p.2 * exp (l p) := hα.self_of_nhds
  have h3 : exp (l p) ≠ 0 := exp_ne_zero _
  have e1 : delAlong A β (0, 1) p = _ := (h.dbarAlong_fst p hp).symm
  have e2 : delAlong A β (1, 0) p = _ := neg_eq_iff_eq_neg.1 (h.dbarAlong_snd p hp).symm
  rw [fluxFst, fluxSnd, e1, e2]
  simp only [dbarAlong, covariantDeriv, hα.fderiv_eq, h1.fderiv, h2]
  simp
  constructor
  · field_simp
    ring_nf
    simp
    ring
  · field_simp
    ring

/-- The support of the product of a function of `b` and one of `z`. -/
theorem tsupport_prod_subset (χ ρ : ℂ → ℂ) :
    tsupport (fun p : ℂ × ℂ => χ p.1 * ρ p.2) ⊆ tsupport χ ×ˢ tsupport ρ :=
  closure_minimal (fun _ hp => ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
    subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
      ((isClosed_tsupport _).prod (isClosed_tsupport _))

/-- A function of `b` times one of `z` times a function that is defined near the support. -/
theorem integrable_prod_mul {χ ρ : ℂ → ℂ} (hU : IsOpen U) (hχ : Continuous χ) (hρ : Continuous ρ)
    (hχc : HasCompactSupport χ) (hρc : HasCompactSupport ρ) (hs : tsupport χ ×ˢ tsupport ρ ⊆ U)
    {g : ℂ × ℂ → ℂ} (hg : ContinuousOn g U) : Integrable fun p => χ p.1 * ρ p.2 * g p :=
  integrable_mul_of_tsupport_subset hU ((hχ.comp continuous_fst).mul (hρ.comp continuous_snd))
    ((hχc.isCompact.prod hρc.isCompact).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_prod_subset χ ρ)) ((tsupport_prod_subset χ ρ).trans hs) hg

/-- **Integration by parts** with the product of a function of `b` and one of `z`. -/
theorem integral_prod_cutoff {χ ρ : ℂ → ℂ} (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hρ : ContDiff ℝ ∞ ρ) (hχc : HasCompactSupport χ) (hρc : HasCompactSupport ρ)
    (hs : tsupport χ ×ˢ tsupport ρ ⊆ U) {g : ℂ × ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g U) :
    (Integrable (fun p => χ p.1 * ρ p.2 * dbarAlong 0 g (1, 0) p +
        2 * wirtingerBar χ p.1 * ρ p.2 * g p) ∧
      ∫ p, (χ p.1 * ρ p.2 * dbarAlong 0 g (1, 0) p +
        2 * wirtingerBar χ p.1 * ρ p.2 * g p) = 0) ∧
    Integrable (fun p => χ p.1 * ρ p.2 * dbarAlong 0 g (0, 1) p +
        χ p.1 * (2 * wirtingerBar ρ p.2) * g p) ∧
      ∫ p, (χ p.1 * ρ p.2 * dbarAlong 0 g (0, 1) p +
        χ p.1 * (2 * wirtingerBar ρ p.2) * g p) = 0 := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => χ p.1 * ρ p.2 :=
    (hχ.comp contDiff_fst).mul (hρ.comp contDiff_snd)
  have h2 := tsupport_prod_subset χ ρ
  have h3 : HasCompactSupport fun p : ℂ × ℂ => χ p.1 * ρ p.2 :=
    (hχc.isCompact.prod hρc.isCompact).of_isClosed_subset (isClosed_tsupport _) h2
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h4 := integral_mul_fderiv_add (μ := volume) hU (h1.of_le (by simp)) h3 (h2.trans hs)
    (hg.of_le (by simp)) 1 I
  have h5 (p v : ℂ × ℂ) : fderiv ℝ (fun p : ℂ × ℂ => χ p.1 * ρ p.2) p v =
      fderiv ℝ χ p.1 v.1 * ρ p.2 + χ p.1 * fderiv ℝ ρ p.2 v.2 := by
    have k1 := (hχ.differentiable (by simp) p.1).hasFDerivAt.comp p (hasFDerivAt_fst (p := p))
    have k2 := (hρ.differentiable (by simp) p.2).hasFDerivAt.comp p (hasFDerivAt_snd (p := p))
    have k3 : HasFDerivAt (fun p : ℂ × ℂ => χ p.1 * ρ p.2) _ p := k1.mul k2
    rw [k3.fderiv]
    simp
    ring
  have h6 (p : ℂ × ℂ) : 1 * fderiv ℝ g p (1, 0) + I * fderiv ℝ g p (I, 0) =
      dbarAlong 0 g (1, 0) p := by
    simp [dbarAlong_zero]
  have h7 (p : ℂ × ℂ) : 1 * fderiv ℝ g p (0, 1) + I * fderiv ℝ g p (0, I) =
      dbarAlong 0 g (0, 1) p := by
    simp [dbarAlong_zero]
  have h8 (p : ℂ × ℂ) : 1 * (fderiv ℝ χ p.1 1 * ρ p.2 + χ p.1 * fderiv ℝ ρ p.2 0) +
      I * (fderiv ℝ χ p.1 I * ρ p.2 + χ p.1 * fderiv ℝ ρ p.2 0) =
        2 * wirtingerBar χ p.1 * ρ p.2 := by
    rw [map_zero, wirtingerBar]
    ring
  have h9 (p : ℂ × ℂ) : 1 * (fderiv ℝ χ p.1 0 * ρ p.2 + χ p.1 * fderiv ℝ ρ p.2 1) +
      I * (fderiv ℝ χ p.1 0 * ρ p.2 + χ p.1 * fderiv ℝ ρ p.2 I) =
        χ p.1 * (2 * wirtingerBar ρ p.2) := by
    rw [map_zero, wirtingerBar]
    ring
  simp only [h5] at h4
  have h10 := h4 (1, 0) (I, 0)
  have h11 := h4 (0, 1) (0, I)
  simp only [h6, h7, h8, h9] at h10 h11
  exact ⟨h10, h11⟩

/-- The mixed density is continuous. -/
theorem continuousOn_mixedDensity (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hα : ContDiffOn ℝ ∞ α U) (hβ : ContDiffOn ℝ ∞ β U) (hw : ContinuousOn w U) :
    ContinuousOn (mixedDensity κ w A α β) U :=
  (((contDiffOn_delAlong hU hA hβ _).continuousOn.norm.pow 2).add
    ((contDiffOn_delAlong hU hA hβ _).continuousOn.norm.pow 2)).add (continuousOn_const.mul
      ((((continuous_conj.comp_continuousOn hα.continuousOn).mul hβ.continuousOn).sub hw).norm.pow
        2))

/-- The connection over a fibre. -/
def fibreConnection (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (b z : ℂ) : ℂ :=
  -(A (b, z) (0, 1) + I * A (b, z) (0, I))

/-- The operators over a fibre. -/
theorem dbarAlong_fibre (hη : DifferentiableAt ℝ η (b, z)) :
    dbarAlong A η (0, 1) (b, z) = dbar (fibreConnection A b) (fun z => η (b, z)) z ∧
      delAlong A η (0, 1) (b, z) = del (fibreConnection A b) (fun z => η (b, z)) z := by
  have h : HasFDerivAt (fun z => η (b, z)) _ z :=
    hη.hasFDerivAt.comp z (hasFDerivAt_prodMk_right b z)
  simp only [dbarAlong, delAlong, covariantDeriv, dbar, del, wirtinger, wirtingerBar, h.fderiv,
    fibreConnection]
  simp
  constructor <;> ring

/-- **The flux identity.** -/
theorem IsSolutionOn.integral_mixedDensity_eq {χ ρ σ : ℂ → ℂ} {s : ℝ}
    (h : IsSolutionOn κ c w (ball 0 R) A α β) (hw : ContDiffOn ℝ ∞ w (ball 0 R)) (hK : 0 < K)
    (hl : ContDiffOn ℝ ∞ l {p ∈ ball 0 R | K < ‖p.2‖})
    (hαl : ∀ p ∈ ball (0 : ℂ × ℂ) R, K < ‖p.2‖ → α p = p.2 * exp (l p))
    (hχ : ContDiff ℝ ∞ χ) (hρ : ContDiff ℝ ∞ ρ) (hσ : ContDiff ℝ ∞ σ)
    (hχc : HasCompactSupport χ) (hρc : HasCompactSupport ρ) (hσc : HasCompactSupport σ)
    (hχR : tsupport χ ⊆ ball 0 R) (hρR : tsupport ρ ⊆ ball 0 R) (hσR : tsupport σ ⊆ ball 0 R)
    (hs : K < s) (hρ1 : ∀ z ∈ ball (0 : ℂ) s, ρ z = 1) (hσ1 : ∀ z ∈ ball (0 : ℂ) s, σ z = 1) :
    ∫ p, χ p.1 * ρ p.2 * (mixedDensity κ (fun q => m * conj q.2) A α β p : ℂ) =
      -(∫ b, 2 * wirtingerBar χ b * fibreFlux m σ (fibreConnection A b) (fun z => α (b, z))
        (fun z => β (b, z)) fun z => l (b, z)) -
      (∫ p, (2 * wirtingerBar χ p.1 * (ρ p.2 - σ p.2) * delAlong A β (1, 0) p +
        χ p.1 * (2 * wirtingerBar ρ p.2) * delAlong A β (0, 1) p) *
          conj (conj (α p) * β p - m * conj p.2) / α p) -
      ∫ p, χ p.1 * ρ p.2 * (2 * κ * (m * conj p.2 - w p) *
        conj (conj (α p) * β p - m * conj p.2)) := by
  have hB : IsOpen (ball (0 : ℂ × ℂ) R) := isOpen_ball
  have hV : IsOpen {p ∈ ball (0 : ℂ × ℂ) R | K < ‖p.2‖} :=
    hB.inter (isOpen_lt continuous_const continuous_snd.norm)
  have hF := contDiffOn_flux (m := m) hB h.contDiffOn_form h.contDiffOn_second
  have hprod {χ ρ : ℂ → ℂ} (hχ : tsupport χ ⊆ ball 0 R) (hρ : tsupport ρ ⊆ ball 0 R) :
      tsupport χ ×ˢ tsupport ρ ⊆ ball (0 : ℂ × ℂ) R := fun p hp =>
    mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 (hχ hp.1)) (mem_ball_zero_iff.1 (hρ hp.2)))
  have hρ' := (contDiff_wirtinger hρ).2
  have hχ' := (contDiff_wirtinger hχ).2
  have hL : ContDiffOn ℝ ∞ (fun p => conj m * p.2 * l p) {p ∈ ball 0 R | K < ‖p.2‖} :=
    (contDiffOn_const.mul contDiffOn_snd).mul hl
  have t1 := (integral_prod_cutoff hB hχ hρ hχc hρc (hprod hχR hρR) hF.1).1
  have t2 := (integral_prod_cutoff hB hχ hρ hχc hρc (hprod hχR hρR) hF.2).2
  have hoff {f : ℂ → ℂ} (hf : ∀ z ∈ ball (0 : ℂ) s, f z = 0) {z : ℂ} (hz : z ∈ tsupport f) :
      K < ‖z‖ := by
    have h1 : tsupport f ⊆ (ball (0 : ℂ) s)ᶜ := closure_minimal (fun z hz hz' => hz (hf z hz'))
      isOpen_ball.isClosed_compl
    have h2 := h1 hz
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at h2
    exact hs.trans_le h2
  have hd1 {f : ℂ → ℂ} (hf : ∀ z ∈ ball (0 : ℂ) s, f z = 1) (z : ℂ) (hz : z ∈ ball (0 : ℂ) s) :
      wirtingerBar f z = 0 := by
    have h1 : f =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hf y hy
    rw [(wirtinger_congr h1).2]
    simp [wirtingerBar]
  have hsub : ∀ z ∈ ball (0 : ℂ) s, ρ z - σ z = 0 := fun z hz => by
    rw [hρ1 z hz, hσ1 z hz, sub_self]
  have hts (f : ℂ → ℂ) : tsupport (fun z => 2 * wirtingerBar f z) ⊆ tsupport f :=
    closure_minimal (fun z hz => by_contra fun h => hz (by
      simp only [(wirtinger_of_notMem_tsupport h).2, mul_zero])) (isClosed_tsupport f)
  have hct {f : ℂ → ℂ} (hf : HasCompactSupport f) :
      HasCompactSupport fun z => 2 * wirtingerBar f z :=
    hf.mono' ((subset_tsupport _).trans (hts f))
  have hsubR : tsupport (fun z => ρ z - σ z) ⊆ ball 0 R :=
    (tsupport_sub ρ σ).trans (union_subset hρR hσR)
  have t3 := (integral_prod_cutoff hV hχ (contDiff_const.mul hρ') hχc
    (hct hρc) (fun p hp => ⟨hprod hχR ((hts ρ).trans hρR) hp,
      hoff (fun z hz => by rw [hd1 hρ1 z hz, mul_zero]) hp.2⟩) hL).1
  have t4 := (integral_prod_cutoff hV (contDiff_const.mul hχ') (hρ.sub hσ)
    (hct hχc) (hρc.sub hσc) (fun p hp =>
      ⟨hprod ((hts χ).trans hχR) hsubR hp, hoff hsub hp.2⟩) hL).2
  -- the identity at a point
  have key (p : ℂ × ℂ) :
      χ p.1 * ρ p.2 * (mixedDensity κ (fun q => m * conj q.2) A α β p : ℂ) +
      2 * wirtingerBar χ p.1 * (σ p.2 * fluxFst m A β p -
        2 * wirtingerBar σ p.2 * (conj m * p.2 * l p)) +
      (2 * wirtingerBar χ p.1 * (ρ p.2 - σ p.2) * delAlong A β (1, 0) p +
        χ p.1 * (2 * wirtingerBar ρ p.2) * delAlong A β (0, 1) p) *
          conj (conj (α p) * β p - m * conj p.2) / α p +
      χ p.1 * ρ p.2 * (2 * κ * (m * conj p.2 - w p) * conj (conj (α p) * β p - m * conj p.2)) =
      χ p.1 * ρ p.2 * dbarAlong 0 (fluxFst m A β) (1, 0) p +
        2 * wirtingerBar χ p.1 * ρ p.2 * fluxFst m A β p +
      (χ p.1 * ρ p.2 * dbarAlong 0 (fluxSnd m A β) (0, 1) p +
        χ p.1 * (2 * wirtingerBar ρ p.2) * fluxSnd m A β p) -
      (χ p.1 * (2 * wirtingerBar ρ p.2) * dbarAlong 0 (fun p => conj m * p.2 * l p) (1, 0) p +
        2 * wirtingerBar χ p.1 * (2 * wirtingerBar ρ p.2) * (conj m * p.2 * l p)) +
      (2 * wirtingerBar χ p.1 * (ρ p.2 - σ p.2) *
          dbarAlong 0 (fun p => conj m * p.2 * l p) (0, 1) p +
        2 * wirtingerBar χ p.1 * (2 * wirtingerBar (fun z => ρ z - σ z) p.2) *
          (conj m * p.2 * l p)) := by
    by_cases hp : p ∈ ball (0 : ℂ × ℂ) R
    · have e1 := h.dbarAlong_flux (m := m) hB hp
      have e2 : (mixedDensity κ (fun q => m * conj q.2) A α β p : ℂ) =
          ‖delAlong A β (1, 0) p‖ ^ 2 + ‖delAlong A β (0, 1) p‖ ^ 2 + 2 * κ *
            ((conj (α p) * β p - m * conj p.2) * conj (conj (α p) * β p - m * conj p.2)) := by
        rw [mixedDensity, mul_conj']
        push_cast
        rfl
      have e3 : wirtingerBar (fun z => ρ z - σ z) p.2 =
          wirtingerBar ρ p.2 - wirtingerBar σ p.2 := by
        simp only [wirtingerBar, fderiv_fun_sub (hρ.differentiable (by simp) p.2)
          (hσ.differentiable (by simp) p.2), sub_apply]
        ring
      rcases lt_or_ge ‖p.2‖ s with hps | hps
      · have hz : p.2 ∈ ball (0 : ℂ) s := mem_ball_zero_iff.2 hps
        rw [e3, e2, hd1 hρ1 _ hz, hd1 hσ1 _ hz, hρ1 _ hz, hσ1 _ hz]
        linear_combination -χ p.1 * e1
      · have hpV : p ∈ {p ∈ ball (0 : ℂ × ℂ) R | K < ‖p.2‖} := ⟨hp, hs.trans_le hps⟩
        have hld := (hl.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)
        obtain ⟨e4, e5⟩ := h.flux_eq (m := m) hp hld (norm_pos_iff.1 (hK.trans hpV.2)) (by
          filter_upwards [hV.mem_nhds hpV] with q hq using hαl q hq.1 hq.2)
        have e6 (x : ℂ × ℂ) : dbarAlong 0 (fun p => conj m * p.2 * l p) x p =
            conj m * p.2 * dbarAlong 0 l x p := by
          have k1 : HasFDerivAt (fun p : ℂ × ℂ => conj m * p.2 * l p) _ p :=
            ((hasFDerivAt_snd (p := p)).const_mul (conj m)).mul hld.hasFDerivAt
          rw [dbarAlong_zero, dbarAlong_zero, k1.fderiv]
          simp
          linear_combination l p * conj m * x.2 * I_sq
        rw [e3, e2, e6, e6]
        linear_combination -χ p.1 * ρ p.2 * e1 - 2 * wirtingerBar χ p.1 * (ρ p.2 - σ p.2) * e4 -
          χ p.1 * (2 * wirtingerBar ρ p.2) * e5
    · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, not_and_or] at hp
      rcases hp with hp | hp
      · have h1 : p.1 ∉ tsupport χ := fun h => hp (mem_ball_zero_iff.1 (hχR h))
        simp [image_eq_zero_of_notMem_tsupport h1, (wirtinger_of_notMem_tsupport h1).2]
      · have h1 : p.2 ∉ tsupport ρ := fun h => hp (mem_ball_zero_iff.1 (hρR h))
        have h2 : p.2 ∉ tsupport σ := fun h => hp (mem_ball_zero_iff.1 (hσR h))
        have h3 : p.2 ∉ tsupport fun z => ρ z - σ z := fun h => hp (mem_ball_zero_iff.1 (hsubR h))
        simp [image_eq_zero_of_notMem_tsupport h1, (wirtinger_of_notMem_tsupport h1).2,
          image_eq_zero_of_notMem_tsupport h2, (wirtinger_of_notMem_tsupport h2).2,
          (wirtinger_of_notMem_tsupport h3).2]
  have hwm : Continuous fun p : ℂ × ℂ => m * conj p.2 := by fun_prop
  have hP : ContinuousOn (fun p => conj (conj (α p) * β p - m * conj p.2)) (ball 0 R) :=
    continuous_conj.comp_continuousOn (((continuous_conj.comp_continuousOn
      h.contDiffOn_first.continuousOn).mul h.contDiffOn_second.continuousOn).sub hwm.continuousOn)
  have i1 : Integrable fun p => χ p.1 * ρ p.2 *
      (mixedDensity κ (fun q => m * conj q.2) A α β p : ℂ) :=
    integrable_prod_mul hB hχ.continuous hρ.continuous hχc hρc (hprod hχR hρR)
      (continuous_ofReal.comp_continuousOn (continuousOn_mixedDensity (κ := κ) hB h.contDiffOn_form
        h.contDiffOn_first h.contDiffOn_second hwm.continuousOn))
  have i4 : Integrable fun p => χ p.1 * ρ p.2 * (2 * κ * (m * conj p.2 - w p) *
      conj (conj (α p) * β p - m * conj p.2)) :=
    integrable_prod_mul hB hχ.continuous hρ.continuous hχc hρc (hprod hχR hρR)
      ((continuousOn_const (c := (2 * κ : ℂ)).mul (hwm.continuousOn.sub hw.continuousOn)).mul hP)
  have hX : Continuous fun b => 2 * wirtingerBar χ b := continuous_const.mul hχ'.continuous
  have hS : Continuous fun z => 2 * wirtingerBar σ z :=
    continuous_const.mul (contDiff_wirtinger hσ).2.continuous
  have i2 : Integrable fun p => 2 * wirtingerBar χ p.1 * (σ p.2 * fluxFst m A β p -
        2 * wirtingerBar σ p.2 * (conj m * p.2 * l p)) := by
    refine ((integrable_prod_mul hB hX hσ.continuous (hct hχc) hσc
      (hprod ((hts χ).trans hχR) hσR) hF.1.continuousOn).sub (integrable_prod_mul hV hX hS (hct hχc)
        (hct hσc) (fun p hp => ⟨hprod ((hts χ).trans hχR) ((hts σ).trans hσR) hp,
          hoff (fun z hz => by rw [hd1 hσ1 z hz, mul_zero]) hp.2⟩) hL.continuousOn)).congr
          (ae_of_all _ fun p => ?_)
    simp only [Pi.sub_apply]
    ring
  have e2 : ∫ p : ℂ × ℂ, 2 * wirtingerBar χ p.1 * (σ p.2 * fluxFst m A β p -
        2 * wirtingerBar σ p.2 * (conj m * p.2 * l p)) =
      ∫ b, 2 * wirtingerBar χ b * fibreFlux m σ (fibreConnection A b) (fun z => α (b, z))
        (fun z => β (b, z)) fun z => l (b, z) := by
    rw [Measure.volume_eq_prod, integral_prod _ i2]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only
    rw [integral_const_mul]
    by_cases hb : b ∈ tsupport χ
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport σ
      · have hp := hprod hχR hσR (mk_mem_prod hb hz)
        have k1 := (dbarAlong_fibre (A := A) (h.differentiableAt_fst (hB.mem_nhds hp))).1
        rw [h.dbarAlong_snd _ hp] at k1
        simp only [fluxFst, ← k1, fibreConnection]
        ring
      · simp [image_eq_zero_of_notMem_tsupport hz, (wirtinger_of_notMem_tsupport hz).2]
    · rw [(wirtinger_of_notMem_tsupport hb).2, mul_zero, zero_mul, zero_mul]
  have iT := ((t1.1.add t2.1).sub t3.1).add t4.1
  have eT := (integral_add' ((t1.1.add t2.1).sub t3.1) t4.1).trans (congrArg₂ _
    ((integral_sub' (t1.1.add t2.1) t3.1).trans (congrArg₂ _ (integral_add' t1.1 t2.1) rfl)) rfl)
  rw [t1.2, t2.2, t3.2, t4.2, sub_zero, add_zero, add_zero] at eT
  have i12 := ((iT.sub i1).sub i2).sub i4
  have e12 := (integral_sub' ((iT.sub i1).sub i2) i4).trans (congrArg₂ _
    ((integral_sub' (iT.sub i1) i2).trans (congrArg₂ _ (integral_sub' iT i1) rfl)) rfl)
  rw [eT, e2] at e12
  have e13 : ∫ p, (2 * wirtingerBar χ p.1 * (ρ p.2 - σ p.2) * delAlong A β (1, 0) p +
        χ p.1 * (2 * wirtingerBar ρ p.2) * delAlong A β (0, 1) p) *
          conj (conj (α p) * β p - m * conj p.2) / α p = _ :=
    (integral_congr_ae (ae_of_all _ fun p => ?_)).trans e12
  · rw [e13]
    ring
  · have := key p
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [← key]
    ring

end SeibergWitten.ZeroLine
