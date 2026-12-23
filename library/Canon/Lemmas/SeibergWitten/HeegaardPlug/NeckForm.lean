/-
The two-form of a still field in the necks of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatNeck

/-!
# The two-form in the neck

A still field leads given points of the curves to the axes of the handles. In the neck of a handle
we number its lines. The two-form of the field is the area of these numbers.

## Main definitions

* `SeibergWitten.HeegaardPlug.neckCurve`: the line of the given point.
* `SeibergWitten.HeegaardPlug.lineNumber`: the numbers of the lines.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsBent.extDeriv_apply`: the two-form of a bent field.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStill.extDeriv_neck`: **the two-form of a still
  field.**
* `SeibergWitten.HeegaardPlug.AlignedField.IsStill.extDeriv_moved`: **the moved two-form.**
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Bent

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {J : Type*} {N G G' : ExactField o}
  {n : J → ℂ × ℝ → M} {D : J → Set (ℂ × ℝ)} {f f' : J → ℂ × ℝ → ℝ × ℝ} {τ w : ℝ} {j : J} {p : ℂ × ℝ}

/-- **The two-form of a bent field** in the coordinates of the lines. -/
theorem ExactField.IsBent.extDeriv_apply (h : N.IsBent n D f G)
    (hn : N.IsLineStrip τ w (D j) (n j)) (hp : p ∈ D j) {A : ℂ × ℝ →L[ℝ] ℝ × ℝ}
    (hf : HasFDerivAt (f j) A p) (u v : ℂ × ℝ) :
    extDeriv (𝓡 3) G.form (n j p)
      ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p u, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p v] =
        u.1.re * v.1.im - u.1.im * v.1.re + ((A u).1 * v.1.re + (A u).2 * v.2) -
          ((A v).1 * u.1.re + (A v).2 * u.2) := by
  let η (E : ExactField o) : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) E.form
  have hs : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (n j) q :=
    eventually_of_mem (hn.isOpen.mem_nhds hp) hn.contMDiffAt
  have hη (E : ExactField o) : DifferentiableAt ℝ (η E) p := by
    have h1 := contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, ℂ × ℝ)) hs
      (E.isSmoothForm.contDiffWithinAt (n j p))
    rw [formInChart_modelSpace] at h1
    simp only [mfld_simps] at h1
    exact h1.contDiffAt univ_mem |>.differentiableAt (by simp)
  have hd (E : ExactField o) : extDeriv (𝓡 3) E.form (n j p)
      ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p u, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p v] =
        fderiv ℝ (fun q => η E q ![v]) p u - fderiv ℝ (fun q => η E q ![u]) p v := by
    rw [← extDeriv_oneForm_apply (hη E)]
    refine Eq.trans ?_ (congrArg (fun A : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => A ![u, v])
      (extDeriv_pullback_apply hs (E.isSmoothForm.differentiableWithinAt (n j p)))).symm
    exact congrArg (extDeriv (𝓡 3) E.form (n j p)) (funext fun i => by fin_cases i <;> rfl)
  have hf' (v : ℂ × ℝ) (u : ℂ × ℝ) : fderiv ℝ (fun q => η G q ![v]) p u =
      fderiv ℝ (fun q => η N q ![v]) p u + ((A u).1 * v.1.re + (A u).2 * v.2) := by
    have h1 : HasFDerivAt (fun q => η N q ![v]) _ p :=
      ((ContinuousAlternatingMap.apply ℝ (ℂ × ℝ) ℝ ![v]).differentiableAt.comp p
        (hη N)).hasFDerivAt
    have h2 := h1.add ((hf.fst.mul_const v.1.re).add (hf.snd.mul_const v.2))
    refine (congrArg (fun B : ℂ × ℝ →L[ℝ] ℝ => B u) (h2.congr_of_eventuallyEq (eventually_of_mem
      (hn.isOpen.mem_nhds hp) fun q hq => ?_)).fderiv).trans ?_
    · have h3 (E : ExactField o) : η E q ![v] =
          E.form (n j q) fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) q v :=
        congrArg (E.form (n j q)) (funext fun i => by fin_cases i; rfl)
      change η G q ![v] = η N q ![v] + ((f j q).1 * v.1.re + (f j q).2 * v.2)
      rw [h3, h3]
      exact h.form_apply j q hq v
    · simp [mul_comm]
      rfl
  have hN : extDeriv (𝓡 3) N.form (n j p)
      ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p u, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p v] =
        u.1.re * v.1.im - u.1.im * v.1.re := by
    obtain ⟨a, b, c, -, h1, h2⟩ := hn.exists_coord_mfderiv hp
    rw [N.extDeriv_form_apply, h2, h2]
    have h3 : N.field (n j p) ⬝ᵥ (b ⨯₃ a) = -1 := by
      rw [← cross_anticomm, dotProduct_neg, h1]
    simp [h1, h3]
    ring
  rw [hd] at hN ⊢
  rw [hf', hf', ← hN]
  ring

/-- Bent fields with the same one-form at a point. -/
theorem ExactField.IsBent.form_eq_of_eq (h : N.IsBent n D f G) (h' : N.IsBent n D f' G')
    (hτ : τ ≠ 0) (hn : N.IsLineStrip τ w (D j) (n j)) (hp : p ∈ D j) (hf : f j p = f' j p) :
    G.form (n j p) = G'.form (n j p) := by
  ext v
  obtain ⟨u, hu⟩ := ((hn.isLocalDiffeomorphAt hτ hp).mfderivToContinuousLinearEquiv
    (by simp)).surjective (v 0)
  have h1 : v = fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p u := funext fun i => by
    rw [Subsingleton.elim i 0, ← hu]
    rfl
  rw [h1]
  exact (h.form_apply j p hp u).trans (hf ▸ (h'.form_apply j p hp u).symm)

end Bent

/-- The line that leads the point `y` of the curve to the axis, in the coordinates of a neck of the
length `d`. -/
def neckCurve (d y t : ℝ) : ℝ := Real.smoothTransition ((t - 1) / (d - 2)) * y

theorem contDiff_neckCurve (d y : ℝ) : ContDiff ℝ ∞ (neckCurve d y) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    contDiff_const

theorem contDiff_deriv_neckCurve (d y : ℝ) : ContDiff ℝ ∞ (deriv (neckCurve d y)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_neckCurve d y)).2

/-- The inverse of the length of the vector `(deriv (neckCurve d y) t, 1)`. -/
private theorem contDiff_inv_sqrt (d y : ℝ) :
    ContDiff ℝ ∞ fun t => (√(1 + deriv (neckCurve d y) t ^ 2))⁻¹ :=
  ((contDiff_const.add ((contDiff_deriv_neckCurve d y).pow 2)).sqrt fun t => by positivity).inv
    fun t => by positivity

/-- The number of the line through a point of the neck, if the lines lead the point `y` of the curve
to the axis. -/
def lineNumber (d y : ℝ) (q : ℂ × ℝ) : ℂ :=
  ⟨q.1.re - neckCurve d y q.2, (√(1 + deriv (neckCurve d y) q.2 ^ 2))⁻¹ * q.1.im⟩

theorem contDiff_lineNumber (d y : ℝ) : ContDiff ℝ ∞ (lineNumber d y) :=
  equivRealProdCLM.symm.contDiff.comp (((reCLM.contDiff.comp contDiff_fst).sub
    ((contDiff_neckCurve d y).comp contDiff_snd)).prodMk
      (((contDiff_inv_sqrt d y).comp contDiff_snd).mul (imCLM.contDiff.comp contDiff_fst)))

/-- The area in the coordinates `(x - C t, K t * y)` of the plane. -/
private theorem area_eq {C K β : ℝ → ℝ} {p : ℂ × ℝ} (hC : HasDerivAt C (β p.2) p.2)
    (hK : DifferentiableAt ℝ K p.2) (hβ : DifferentiableAt ℝ β p.2) {A : ℂ × ℝ →L[ℝ] ℝ × ℝ}
    (hA : HasFDerivAt (fun q : ℂ × ℝ => ((1 - K q.2) * q.1.im, K q.2 * β q.2 * q.1.im)) A p)
    {E : ℂ × ℝ →L[ℝ] ℂ}
    (hE : HasFDerivAt (fun q : ℂ × ℝ => (⟨q.1.re - C q.2, K q.2 * q.1.im⟩ : ℂ)) E p)
    (u v : ℂ × ℝ) : u.1.re * v.1.im - u.1.im * v.1.re + ((A u).1 * v.1.re + (A u).2 * v.2) -
      ((A v).1 * u.1.re + (A v).2 * u.2) = (conj (E u) * E v).im := by
  have hre : HasFDerivAt (fun q : ℂ × ℝ => q.1.re) (reCLM.comp (.fst ℝ ℂ ℝ)) p :=
    reCLM.hasFDerivAt.comp p hasFDerivAt_fst
  have him : HasFDerivAt (fun q : ℂ × ℝ => q.1.im) (imCLM.comp (.fst ℝ ℂ ℝ)) p :=
    imCLM.hasFDerivAt.comp p hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℂ × ℝ => q.2) (.snd ℝ ℂ ℝ) p := hasFDerivAt_snd
  have hK' : HasFDerivAt (fun q : ℂ × ℝ => K q.2) _ p := hK.hasDerivAt.comp_hasFDerivAt p hsnd
  have hβ' : HasFDerivAt (fun q : ℂ × ℝ => β q.2) _ p := hβ.hasDerivAt.comp_hasFDerivAt p hsnd
  have h1 := (reCLM.hasFDerivAt.comp p hE).unique
    (hre.sub (hC.comp_hasFDerivAt p hsnd))
  have h2 := (imCLM.hasFDerivAt.comp p hE).unique (hK'.mul him)
  have h3 (u : ℂ × ℝ) : (E u).re = _ := congrArg (fun B : ℂ × ℝ →L[ℝ] ℝ => B u) h1
  have h4 (u : ℂ × ℝ) : (E u).im = _ := congrArg (fun B : ℂ × ℝ →L[ℝ] ℝ => B u) h2
  rw [hA.unique (((hK'.const_sub 1).mul him).prodMk ((hK'.mul hβ').mul him)), mul_im, conj_re,
    conj_im, h3, h3, h4, h4]
  simp
  ring

/-- The one-form of a constant edge in the neck. -/
private theorem cutForm_edgeGuide_neck {w σ μ d D : ℝ} (ν : ℂ × ℝ → ℂ) {h : ℝ → ℝ} (r : ℝ → ℝ)
    (y : ℝ) {t β : ℝ} (hμ : 0 < μ) (ht : μ < t) (hh : 0 < h t)
    (hβ : β = -(deriv (neckCurve d y) ((D - t) / μ) / μ)) (s : ℝ) (z : ℂ) :
    (edgeGuide w σ μ d D ν h fun _ => y).cutForm r (s, z, t) =
      Real.smoothTransition (2 - (z.im / r t) ^ 2) • ((1 - (√(h t * β ^ 2 + 1))⁻¹) * z.im,
        (√(h t * β ^ 2 + 1))⁻¹ * β * z.im) := by
  set E := edgeGuide w σ μ d D ν h fun _ => (y : ℂ) with hE
  have h1 : HasDerivAt (fun t => neckCurve d y ((D - t) / μ)) β t :=
    (((contDiff_neckCurve d y).differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_sub D).div_const μ)).congr_deriv (by
        rw [hβ, id]
        ring)
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ => x.2) (.snd ℝ ℝ ℝ) (s, t) := hasFDerivAt_snd
  have h2 := HasDerivAt.comp_hasFDerivAt (h₂ := fun t => neckCurve d y ((D - t) / μ)) (s, t) h1 hsnd
  have h3 : E.curve =ᶠ[𝓝 (s, t)] fun x => (neckCurve d y ((D - x.2) / μ) : ℂ) := by
    filter_upwards [(continuous_snd.tendsto (s, t)).eventually (lt_mem_nhds ht)] with x hx
    have h4 := Real.smoothTransition.zero_of_nonpos (x := 2 - 16 * x.2 / μ) <| by
      rw [sub_nonpos, le_div_iff₀ hμ]
      linarith
    simp only [hE, edgeGuide, edgeCurve, h4]
    simp [neckCurve]
  have h4 (a : ℝ × ℝ) : fderiv ℝ E.curve (s, t) a = (β * a.2 : ℝ) :=
    congrArg (fun B : ℝ × ℝ →L[ℝ] ℂ => B a)
      ((ofRealCLM.hasFDerivAt.comp (s, t) h2).congr_of_eventuallyEq h3).fderiv
  have h5 (z : ℂ) : E.turn (z, t) = h t * I := if_neg ht.le.not_gt
  have h6 : E.vector (s, t) = (√(h t * β ^ 2 + 1))⁻¹ • ((β : ℂ), (1 : ℝ)) := by
    have h6 : turnSq (h t * I) ((β : ℂ), (1 : ℝ)) = h t * β ^ 2 + 1 := by
      simp [turnSq_mul_I hh.ne']
    simp [Guide.vector, h4, h5, quarterTurn, h6]
  have h7 : E.pairing (s, t) (I, 0) = 0 := by
    rw [Guide.pairing, h5, fderiv_turnSq (by simpa using hh.ne'), h6]
    simp [quarterTurn]
  have h8 : E.tilt (s, t) = 0 := by simp [Guide.tilt, Guide.slope, h5, h7, Complex.ext_iff]
  simp [Guide.cutForm, Guide.form, h3.self_of_nhds, h6, h8]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B η : ℝ}

namespace AlignedField

variable {N : AlignedField F A H P ν ε δ μ B} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g}
  {G : ExactField o} {p : ℂ × ℝ}

/-- The points of the neck in the strips behind the pages. -/
theorem mem_strip_iff (hμ : 0 < μ) (ht : p.2 ∈ Ioo (N.delay j - μ * d) (N.delay j)) :
    2 * μ < p.2 ∧ N.height j p.2 = μ ^ 2 ∧ (p ∈ N.strip η j ↔ |p.1.im| < η * μ ^ 2) := by
  have h1 := N.lt_delay j
  have h2 : 2 * μ < p.2 := by linarith [ht.1]
  have h3 : N.height j p.2 = μ ^ 2 := by
    rw [height, neckHeight, H.stretch_eq_one, one_pow, mul_one]
    rw [div_le_iff₀ hμ]
    linarith [ht.1]
  refine ⟨h2, h3, ?_⟩
  rw [← h3]
  exact and_iff_right ⟨by linarith, ht.2⟩

/-- The two-form of a still field in the coordinates of the lines. -/
private theorem IsStill.extDeriv_line (hG : N.IsStill η x G) (hμ : 0 < μ) (hη : 0 < η)
    (hN : ∀ j, N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j))
    (ht : p.2 ∈ Ioo (N.delay j - μ * d) (N.delay j)) (hp : |p.1.im| < η / 2 * μ ^ 2)
    {E : ℂ × ℝ →L[ℝ] ℂ}
    (hE : HasFDerivAt (fun q : ℂ × ℝ => lineNumber d (x j) (q.1, (N.delay j - q.2) / μ)) E p)
    (u v : ℂ × ℝ) :
    extDeriv (𝓡 3) G.form (N.line j p) ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p u,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p v] = (conj (E u) * E v).im := by
  let s (t : ℝ) : ℝ := (N.delay j - t) / μ
  let C (t : ℝ) : ℝ := neckCurve d (x j) (s t)
  let K (t : ℝ) : ℝ := (√(1 + deriv (neckCurve d (x j)) (s t) ^ 2))⁻¹
  let β (t : ℝ) : ℝ := -(deriv (neckCurve d (x j)) (s t) / μ)
  have hs : HasDerivAt s (-1 / μ) p.2 := ((hasDerivAt_id p.2).const_sub _).div_const μ
  have hC : HasDerivAt C (β p.2) p.2 :=
    (((contDiff_neckCurve d (x j)).differentiable (by simp) _).hasDerivAt.comp p.2 hs).congr_deriv
      (by simp only [β]; ring)
  have hK : DifferentiableAt ℝ K p.2 :=
    ((contDiff_inv_sqrt d (x j)).differentiable (by simp) _).comp p.2 hs.differentiableAt
  have hβ : DifferentiableAt ℝ β p.2 :=
    ((((contDiff_deriv_neckCurve d (x j)).differentiable (by simp) _).comp p.2
      hs.differentiableAt).div_const μ).neg
  have hA : DifferentiableAt ℝ
      (fun q : ℂ × ℝ => ((1 - K q.2) * q.1.im, K q.2 * β q.2 * q.1.im)) p := by
    have h1 : DifferentiableAt ℝ (fun q : ℂ × ℝ => K q.2) p := hK.comp p differentiableAt_snd
    have h2 : DifferentiableAt ℝ (fun q : ℂ × ℝ => β q.2) p := hβ.comp p differentiableAt_snd
    have h3 : DifferentiableAt ℝ (fun q : ℂ × ℝ => q.1.im) p :=
      imCLM.differentiableAt.comp p differentiableAt_fst
    exact ((h1.const_sub 1).mul h3).prodMk ((h1.mul h2).mul h3)
  refine (ExactField.IsBent.extDeriv_apply hG (N.isLineStrip_strip hN j)
    ((mem_strip_iff hμ ht).2.2.2 (by linarith [mul_pos hη (pow_pos hμ 2)]))
    (hA.hasFDerivAt.congr_of_eventuallyEq ?_) u v).trans (area_eq hC hK hβ hA.hasFDerivAt hE u v)
  have h1 : Continuous fun q : ℂ × ℝ => |q.1.im| := by fun_prop
  filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds ht,
    h1.continuousAt.eventually_lt continuousAt_const hp] with q ht hq
  obtain ⟨h2, h3, -⟩ := mem_strip_iff (η := η) hμ ht
  have h4 : N.height j q.2 * β q.2 ^ 2 + 1 = 1 + deriv (neckCurve d (x j)) (s q.2) ^ 2 := by
    rw [h3]
    simp only [β]
    field_simp
    ring
  have h5 : (q.1.im / (η * N.height j q.2 / 2)) ^ 2 ≤ 1 := by
    rw [h3, sq_le_one_iff_abs_le_one, abs_div, div_le_one (by positivity)]
    exact hq.le.trans ((le_abs_self _).trans_eq (by ring_nf))
  refine (cutForm_edgeGuide_neck _ _ (x j) hμ (by linarith) (h3 ▸ pow_pos hμ 2) rfl 0 q.1).trans ?_
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  change (1 : ℝ) • ((1 - (√(N.height j q.2 * β q.2 ^ 2 + 1))⁻¹) * q.1.im,
    (√(N.height j q.2 * β q.2 ^ 2 + 1))⁻¹ * β q.2 * q.1.im) = _
  rw [one_smul, h4]

/-- The coordinates of a neck along the lines before it. -/
private theorem hasMFDerivAt_neck (hμ : 0 < μ)
    (hN : ∀ j, N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j)) (hη : η ≤ 1) {q : ℂ × ℝ}
    (ht : q.2 ∈ Ioo 0 d) (hq : |q.1.im| < η) (hB : neckPoint w H.radius q ∈ ball 0 B) :
    let p : ℂ × ℝ := (⟨q.1.re, zeroSign j * μ ^ 2 * q.1.im⟩, N.delay j - μ * q.2)
    let L : ℂ × ℝ →L[ℝ] ℂ × ℝ := (equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((reCLM.comp (.fst ℝ ℂ ℝ)).prod ((zeroSign j * μ ^ 2) • imCLM.comp (.fst ℝ ℂ ℝ)))).prod
        (-(μ • .snd ℝ ℂ ℝ))
    p ∈ N.strip η j ∧ N.line j p = N.neck j q ∧
      HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q
        ((mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p).comp L) := by
  intro p L
  have hσ : |(zeroSign j : ℝ)| = 1 := by cases j <;> simp [zeroSign]
  have h1 {q : ℂ × ℝ} (ht : q.2 ∈ Ioo 0 d) (hq : |q.1.im| < 1)
      (hB : neckPoint w H.radius q ∈ ball 0 B) : N.line j ((0, N.delay j) + L q) = N.neck j q := by
    rw [neck, ← N.line_eq_handle j q.1 q.2 ht.1 (by rwa [H.stretch_eq_one _ ht.2.le, one_pow]) hB]
    congr 1
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [L, ← ofReal_pow]
    · simp [L, ← ofReal_pow]
    · simp [L, sub_eq_add_neg]
  have hp : p = (0, N.delay j) + L q := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [p, L, sub_eq_add_neg]
  have h2 : p ∈ N.strip η j := by
    refine (mem_strip_iff hμ ⟨?_, ?_⟩).2.2.2 ?_
    · exact sub_lt_sub_left (mul_lt_mul_of_pos_left ht.2 hμ) _
    · exact sub_lt_self _ (mul_pos hμ ht.1)
    · simp only [p]
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos (pow_pos hμ 2), mul_comm]
      exact mul_lt_mul_of_pos_right hq (pow_pos hμ 2)
  refine ⟨h2, hp ▸ h1 ht (hq.trans_le hη) hB, ?_⟩
  have h3 : HasFDerivAt (fun q => (0, N.delay j) + L q) L q := L.hasFDerivAt.const_add _
  have h4 :=
    (((N.isLineStrip_strip hN j).contMDiffAt p h2).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hp] at h4 ⊢
  refine (HasMFDerivAt.comp q h4 h3.hasMFDerivAt).congr_of_eventuallyEq ?_
  have h5 : Continuous fun q : ℂ × ℝ => |q.1.im| := by fun_prop
  filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds ht,
    h5.continuousAt.eventually_lt continuousAt_const (hq.trans_le hη),
    (H.isLineMap q.1 q.2 ht.1 (by rw [H.stretch_eq_one _ ht.2.le, one_pow]; linarith)
      ).contMDiffAt.continuousAt (isOpen_ball.mem_nhds hB)] with q ht hq hB
  exact (h1 ht hq hB).symm

/-- **The two-form of a still field** in the neck of a handle is the area of the numbers of the
lines. -/
theorem IsStill.extDeriv_neck (hG : N.IsStill η x G) (hμ : 0 < μ) (hη : η ∈ Ioc 0 1)
    (hN : ∀ j, N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j)) {q : ℂ × ℝ} (ht : q.2 ∈ Ioo 0 d)
    (hq : |q.1.im| < η / 2) (hB : neckPoint w H.radius q ∈ ball 0 B) (u v : ℂ × ℝ) :
    let E := fderiv ℝ (lineNumber d (x j)) q
    extDeriv (𝓡 3) G.form (N.neck j q) ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q u,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q v] = zeroSign j * μ ^ 2 * (conj (E u) * E v).im := by
  intro E
  have hσ : |(zeroSign j : ℝ)| = 1 := by cases j <;> simp [zeroSign]
  obtain ⟨-, h1, h2⟩ := hasMFDerivAt_neck (j := j) hμ hN hη.2 ht (by linarith [hη.1]) hB
  set p : ℂ × ℝ := (⟨q.1.re, zeroSign j * μ ^ 2 * q.1.im⟩, N.delay j - μ * q.2) with hp
  set L : ℂ × ℝ →L[ℝ] ℂ × ℝ := (equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((reCLM.comp (.fst ℝ ℂ ℝ)).prod ((zeroSign j * μ ^ 2) • imCLM.comp (.fst ℝ ℂ ℝ)))).prod
      (-(μ • .snd ℝ ℂ ℝ)) with hL
  let f (p : ℂ × ℝ) : ℂ := lineNumber d (x j) (p.1, (N.delay j - p.2) / μ)
  have hf : HasFDerivAt f (fderiv ℝ f p) p :=
    (((contDiff_lineNumber d (x j)).comp (contDiff_fst.prodMk
      ((contDiff_const.sub contDiff_snd).div_const μ))).differentiable (by simp) p).hasFDerivAt
  have h3 (u : ℂ × ℝ) : fderiv ℝ f p (L u) = ⟨(E u).re, zeroSign j * μ ^ 2 * (E u).im⟩ := by
    have h3 : (0, N.delay j) + L q = p := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [hp, hL, sub_eq_add_neg]
    have h4 : HasFDerivAt (lineNumber d (x j)) E q :=
      ((contDiff_lineNumber d (x j)).differentiable (by simp) q).hasFDerivAt
    have h5 := HasFDerivAt.comp q (h3.symm ▸ hf) (L.hasFDerivAt.const_add (0, N.delay j))
    have h6 : (f ∘ fun q => (0, N.delay j) + L q) = fun q => equivRealProdCLM.symm
        ((lineNumber d (x j) q).re, zeroSign j * μ ^ 2 * (lineNumber d (x j) q).im) := by
      funext q
      have h6 : (N.delay j - ((0, N.delay j) + L q).2) / μ = q.2 := by
        simp [hL, hμ.ne']
      have h7 : ((0, N.delay j) + L q).1 = ⟨q.1.re, zeroSign j * μ ^ 2 * q.1.im⟩ := by
        simp [hL, Complex.ext_iff]
      simp only [f, Function.comp_apply, lineNumber, h6, h7]
      refine Complex.ext (by simp) ?_
      simp
      ring
    rw [h6, h3] at h5
    refine (congrArg (fun B : ℂ × ℝ →L[ℝ] ℂ => B u) (h5.unique
      (equivRealProdCLM.symm.hasFDerivAt.comp q ((reCLM.hasFDerivAt.comp q h4).prodMk
        ((imCLM.hasFDerivAt.comp q h4).const_mul (zeroSign j * μ ^ 2)))))).trans ?_
    refine Complex.ext ?_ ?_ <;> simp
  have h4 := hG.extDeriv_line (p := p) hμ hη.1 hN ⟨?_, ?_⟩ ?_ hf (L u) (L v)
  · let θ (y : M) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) G.form y
    have h5 (u : ℂ × ℝ) : (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q u : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p (L u) :=
      congrArg (fun B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => B u) h2.mfderiv
    refine Eq.trans (congrArg₂ (fun (y : M) (u : Fin 2 → EuclideanSpace ℝ (Fin 3)) => θ y u) h1.symm
      (congrArg₂ (fun u v => ![u, v]) (h5 u) (h5 v))) (h4.trans ?_)
    rw [h3, h3]
    simp
    ring
  · exact sub_lt_sub_left (mul_lt_mul_of_pos_left ht.2 hμ) _
  · exact sub_lt_self _ (mul_pos hμ ht.1)
  · simp only [hp]
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos (pow_pos hμ 2), mul_comm]
    exact mul_lt_mul_of_pos_right hq (pow_pos hμ 2)

/-- **The two-form of a moved still field** in the neck, where the diffeomorphism `Θ` is the inverse
of `ϑ`. -/
theorem IsStill.extDeriv_moved {G₁ : ExactField o} (hG₁ : N.IsStill η x G₁) (hμ : 0 < μ)
    (hη : η ∈ Ioc 0 1)
    (hN : ∀ j, N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j)) {Θ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hG : ∀ y, ∀ u : Fin 2 → TangentSpace (𝓡 3) y,
      extDeriv (𝓡 3) G.form (Θ y) (fun i => mfderiv (𝓡 3) (𝓡 3) Θ y (u i)) =
        extDeriv (𝓡 3) G₁.form y u)
    {ϑ : ℂ × ℝ → ℂ × ℝ} {q : ℂ × ℝ} (hϑ : DifferentiableAt ℝ ϑ q) (ht : (ϑ q).2 ∈ Ioo 0 d)
    (hq : |(ϑ q).1.im| < η / 2) (hB : neckPoint w H.radius (ϑ q) ∈ ball 0 B)
    (hΘ : ∀ᶠ q in 𝓝 q, Θ (N.neck j (ϑ q)) = N.neck j q) {E : ℂ × ℝ →L[ℝ] ℂ}
    (hE : HasFDerivAt (fun q => lineNumber d (x j) (ϑ q)) E q) (u v : ℂ × ℝ) :
    extDeriv (𝓡 3) G.form (N.neck j q) ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q u,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q v] = zeroSign j * μ ^ 2 * (conj (E u) * E v).im := by
  let m := N.neck j
  set p := ϑ q with hp
  have h1 : E = (fderiv ℝ (lineNumber d (x j)) p).comp (fderiv ℝ ϑ q) := hE.unique
    (((contDiff_lineNumber d (x j)).differentiable (by simp) p).hasFDerivAt.comp q hϑ.hasFDerivAt)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) m p :=
    (N.contMDiffAt_neck j ⟨ht.1, ht.2.le⟩ (by linarith [hη.2]) hB).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) Θ (m p) := Θ.contMDiff.mdifferentiableAt (by simp)
  have h4 := h3.hasMFDerivAt.comp q (h2.hasMFDerivAt.comp q hϑ.hasFDerivAt.hasMFDerivAt)
  have h5 (u : ℂ × ℝ) : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) m q u) =
      mfderiv (𝓡 3) (𝓡 3) Θ (m p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) m p (fderiv ℝ ϑ q u)) :=
    congrArg (fun D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D u)
      (h4.congr_of_eventuallyEq (hΘ.mono fun q hq => hq.symm)).mfderiv
  have h6 := hG₁.extDeriv_neck (j := j) hμ hη hN ht hq hB (fderiv ℝ ϑ q u) (fderiv ℝ ϑ q v)
  let θ (y : M) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) G.form y
  rw [h1]
  refine Eq.trans (congrArg₂ (fun (y : M) (u : Fin 2 → EuclideanSpace ℝ (Fin 3)) => θ y u)
    hΘ.self_of_nhds.symm (congrArg₂ (fun u v => ![u, v]) (h5 u) (h5 v))) (Eq.trans ?_ h6)
  refine Eq.trans ?_ (hG (m p) _)
  exact congrArg (θ (Θ (m p))) (funext fun i => by fin_cases i <;> rfl)

end AlignedField

end SeibergWitten.HeegaardPlug
