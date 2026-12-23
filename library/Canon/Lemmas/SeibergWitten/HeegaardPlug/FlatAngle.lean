/-
The lines and the pages of a Heegaard plug in polar coordinates of its flat balls.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesInBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagesNearZeros

/-!
# The angle of the lines in the flat balls

In the flat ball about a zero the coordinates `x + i y` of a line of the field are its angle and its
area. So the one-form of the flat ball takes the value `y dx` on the lines behind the pages and on
the pages.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatLines.exists_form_eq`: the lines.
* `SeibergWitten.HeegaardPlug.PlugField.HasCollar.exists_form_eq_near`: the pages.
-/

open Complex Manifold Set Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {z : E → ℂ} {σ ρ w : ℝ}

/-- The angle and the area of a map into a flat ball whose points lie on the lines `z`. -/
theorem mul_im_eq_of_eq_flatPoint {f : E → ℂ × ℝ} {f' : E →L[ℝ] ℂ × ℝ} {z' : E →L[ℝ] ℂ}
    (hσ : σ * σ = 1) (hρ : 0 < ρ) (hw : 0 < w) (hf : HasFDerivAt f f' p) (hz : HasFDerivAt z z' p)
    (h : ∀ᶠ x in 𝓝 p, f x = flatPoint σ ρ w ‖(f x).1‖ (z x)) (h0 : (f p).1 ≠ 0) (v : E) :
    σ * ρ ^ 2 / 2 * ((f p).2 * (conj (f p).1 * (f' v).1).im) = (z p).im * (z' v).re := by
  have hR : 0 < ‖(f p).1‖ := norm_pos_iff.2 h0
  let a : ℂ := -(2 * π / w * I)
  have ha (x : ℝ) : exp (a * x) * exp (2 * π * x / w * I) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    simp only [a]
    ring
  have h1 := (((ofRealCLM.comp reCLM).hasFDerivAt.comp p hz).const_mul a).cexp.mul hf.fst
  have h2 := imCLM.hasFDerivAt.comp p h1
  have h3 : (fun x => (exp (a * (z x).re) * (f x).1).im) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [h] with x hx
    rw [congrArg Prod.fst hx]
    change (exp (a * (z x).re) * (‖(f x).1‖ * exp (2 * π * (z x).re / w * I))).im = 0
    rw [mul_left_comm, ha, mul_one, ofReal_im]
  obtain ⟨e, he⟩ : ∃ e, e = exp (a * (z p).re) := ⟨_, rfl⟩
  have h4 : (e * (f' v).1 + (f p).1 * (e * (a * (z' v).re))).im = 0 := by
    rw [he]
    exact DFunLike.congr_fun (h2.unique ((hasFDerivAt_const 0 p).congr_of_eventuallyEq h3)) v
  obtain ⟨R, hRf⟩ : ∃ R, R = ‖(f p).1‖ := ⟨_, rfl⟩
  have h5 : f p = flatPoint σ ρ w R (z p) := hRf ▸ h.self_of_nhds
  have h6 : e * (f p).1 = R := by
    rw [congrArg Prod.fst h5, he]
    change exp (a * (z p).re) * (R * exp (2 * π * (z p).re / w * I)) = R
    rw [mul_left_comm, ha, mul_one]
  rw [← hRf] at hR
  have h7 : conj (f p).1 = R * e := by
    refine mul_right_cancel₀ (ofReal_ne_zero.2 hR.ne') ?_
    rw [← h6, mul_left_comm, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, ← hRf, h6]
    push_cast
    ring
  have h8 : (e * (f' v).1).im = 2 * π / w * R * (z' v).re := by
    rw [add_im, ← mul_assoc, mul_comm (f p).1, h6] at h4
    have h9 : ((R : ℂ) * (a * (z' v).re)).im = -(2 * π / w * R * (z' v).re) := by
      have h9 : (R : ℂ) * (a * (z' v).re) = (-(2 * π / w * R * (z' v).re) : ℝ) * I := by
        push_cast
        ring
      rw [h9, im_ofReal_mul, I_im, mul_one]
    linarith
  have h10 : (f p).2 = σ * w * (z p).im / (π * ρ ^ 2 * R ^ 2) := congrArg Prod.snd h5
  rw [h7, mul_assoc, im_ofReal_mul, h8, h10]
  have h1 := Real.pi_pos.ne'
  field_simp
  linear_combination (z p).im * (z' v).re * hσ

end Angle

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The one-form of a flat ball on a family of points whose first coordinate counts the lines. -/
theorem ExactField.IsFlatZero.exists_mfderiv_eq {F₀ : ExactField o} {σ ρ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F₀.IsFlatZero σ ρ f) (hσ : σ * σ = 1) (hρ : 0 < ρ)
    (hw : 0 < w) {y : ℂ × ℝ → M} {p : ℂ × ℝ} (hy : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) y p)
    (hp : y p ∈ f.target)
    (h : ∀ᶠ x in 𝓝 p, ∃ R, 0 < R ∧ f.symm (y x) = flatPoint σ ρ w R x.1) (v : ℂ × ℝ) :
    let q := f.symm (y p)
    ∃ u : ℂ × ℝ, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f q u = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) y p v ∧
      σ * ρ ^ 2 / 2 * (q.2 * (conj q.1 * u.1).im) = p.1.im * v.1.re := by
  have h1 := hf.isSmoothChart.mdifferentiable
  refine ⟨mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) f.symm (y p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) y p v),
    DFunLike.congr_fun (h1.comp_symm_deriv hp) _, ?_⟩
  refine mul_im_eq_of_eq_flatPoint hσ hρ hw
    ((h1.mdifferentiableAt_symm hp).hasMFDerivAt.comp p hy.hasMFDerivAt).hasFDerivAt
    hasFDerivAt_fst (h.mono fun x ⟨R, hR, hx⟩ => ?_) ?_ v
  · change f.symm (y x) = flatPoint σ ρ w ‖(f.symm (y x)).1‖ x.1
    rw [hx, norm_flatPoint_fst ρ hR.le]
  · obtain ⟨R, hR, hx⟩ := h.self_of_nhds
    change (f.symm (y p)).1 ≠ 0
    rw [← norm_pos_iff, hx, norm_flatPoint_fst ρ hR.le]
    exact hR

/-- **The lines behind the pages** in the flat balls: the one-form of the ball is `y dx`. -/
theorem AlignedField.HasFlatLines.exists_form_eq {N : AlignedField F A H P ν ε δ μ B}
    {ρ r : ℝ} {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (hN : N.HasFlatLines ρ r φ)
    {F₀ : ExactField o} (hφ : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (φ j)) (hρ : 0 < ρ) (hw : 0 < w)
    (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 < 1) (j : Fin g ⊕ Fin g) {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (v : ℂ × ℝ) :
    let q := (φ j).symm (N.line j p)
    ∃ u : ℂ × ℝ, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (φ j) q u = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p v ∧
      zeroSign j * ρ ^ 2 / 2 * (q.2 * (conj q.1 * u.1).im) = p.1.im * v.1.re := by
  refine (hφ j).exists_mfderiv_eq (by cases j <;> simp [zeroSign]) hρ hw
    (((N.isLineStrip j).contMDiffAt p hp).mdifferentiableAt (by simp))
    (hN.exists_flatPoint hφ hρ hw hr j hp).1 ?_ v
  filter_upwards [(isOpen_lineDomain _ _ _ _).mem_nhds hp] with x hx
  obtain ⟨-, R, hR, h, -⟩ := hN.exists_flatPoint hφ hρ hw hr j hx
  exact ⟨R, hR, h⟩

/-- **The pages near a zero** in its flat ball: the one-form of the ball is `y dx`. -/
theorem PlugField.HasCollar.exists_form_eq_near (hD : IsPlugDiagram a b c T) {C : Set S} {P : ℂ → S}
    {δ R₀ : ℝ} {j : Fin g ⊕ Fin g}
    (h : F.HasCollar (zeroSign j) w δ R₀ (Sum.elim F.lower F.upper j) C P) (hw : 0 < w) (hδ : 0 < δ)
    (hR₀ : 0 < R₀) {τ : ℂ × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (Sum.elim F.lower F.upper j).source)
    (hτ0 : τ 0 = (3 - zeroSign j) / 2)
    (hτF : ∀ p ∈ (Sum.elim F.lower F.upper j).source,
      F.winding (Sum.elim F.lower F.upper j p) = exp (2 * π / T * (τ p * I)) ∧
      (p ≠ 0 → 0 < zeroSign j * fderiv ℝ τ p (p.1, -2 * p.2))) {r : ℝ} (hr : 0 < r) :
    ∃ δ₁ > 0, ∃ c > 0, ∀ z : ℂ, |z.im| < δ₁ → ∀ t ∈ Ioo 0 c,
      let φ := Sum.elim F.lower F.upper j
      let t' := (3 - zeroSign j) / 2 + zeroSign j * t
      ∃ q ∈ φ.source, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2 ∧ flatArea (zeroSign j) F.scale w q = z.im ∧
        τ q = t' ∧ (P z, t') ∈ F.page.source ∧ F.page (P z, t') = φ q ∧
          ∀ (v : ℂ) (s : ℝ), ∃ u : ℂ × ℝ, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ q u =
              mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P z, t')
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z v, s) ∧
            zeroSign j * F.scale ^ 2 / 2 * (q.2 * (conj q.1 * u.1).im) = z.im * v.re := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  obtain ⟨δ₁, hδ₁, c, hc, h1⟩ := h.exists_page_eq_near hD hw hδ hR₀ hτ hτ0 hτF hr
  refine ⟨min δ δ₁, lt_min hδ hδ₁, c, hc, fun z hz t ht => ?_⟩
  obtain ⟨hz, hz1⟩ := lt_min_iff.1 hz
  obtain ⟨R, hR, hq, hqr, hqτ, hs, hF⟩ := h1 z hz1 t ht
  intro φ t'
  rw [hqτ] at hs hF
  refine ⟨_, hq, hqr, flatArea_flatPoint hσ F.scale_pos hw hR z, hqτ, hs, hF, fun v s => ?_⟩
  have hP := (h.isCollar.contMDiffOn.contMDiffAt ((isOpen_lt (by fun_prop)
    continuous_const).mem_nhds hz)).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun x : ℂ × ℝ => (P x.1, x.2)) (z, t')
      (((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℝ)) :=
    (hP.hasMFDerivAt.comp (z, t') hasFDerivAt_fst.hasMFDerivAt).prodMk
      hasFDerivAt_snd.hasMFDerivAt
  have h3 := (F.isSmoothChart_page.mdifferentiable.mdifferentiableAt hs).hasMFDerivAt.comp
    (z, t') h2
  have h4 : Continuous fun x : ℂ × ℝ => zeroSign j * (x.2 - (3 - zeroSign j) / 2) := by fun_prop
  have h5 : φ.symm (F.page (P z, t')) = flatPoint (zeroSign j) F.scale w R z := hF ▸ φ.left_inv hq
  obtain ⟨u, hu⟩ := (F.isFlatZero j).exists_mfderiv_eq hσ F.scale_pos hw h3.mdifferentiableAt
    (show F.page (P z, t') ∈ _ from hF ▸ φ.map_source hq) (by
      filter_upwards [(continuous_im.comp continuous_fst).abs.continuousAt.eventually_lt_const hz1,
        h4.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
          rwa [add_sub_cancel_left, ← mul_assoc, hσ, one_mul]))] with x hx hx'
      obtain ⟨R, hR, hq, -, hqτ, -, hF⟩ := h1 x.1 hx _ hx'
      rw [hqτ, ← mul_assoc, hσ, one_mul, add_sub_cancel] at hF
      exact ⟨R, hR, (congrArg φ.symm hF).trans (φ.left_inv hq)⟩) (v, s)
  exact ⟨u, h5 ▸ hu.1.trans (DFunLike.congr_fun h3.mfderiv (v, s)), h5 ▸ hu.2⟩

end SeibergWitten.HeegaardPlug
