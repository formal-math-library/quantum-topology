import Canon.Topology.ThreeManifold.SphereOrientation

noncomputable section

namespace StereographicModel

open Set Metric Module ThreeSphere
open scoped Manifold ContDiff

/-- The unnormalised map `(x, y, z) ↦ (2x, 2y, 2z, x² + y² + z² − 1)`.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
def Ng (p : ℝ × ℝ × ℝ) : E4 :=
  !₂[2 * p.1, 2 * p.2.1, 2 * p.2.2, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 1]

/-- The unnormalised map does not vanish.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem Ng_ne_zero (p : ℝ × ℝ × ℝ) : Ng p ≠ 0 := by
  intro h
  have h0 : Ng p 0 = 0 := by rw [h]; rfl
  have h1 : Ng p 1 = 0 := by rw [h]; rfl
  have h2 : Ng p 2 = 0 := by rw [h]; rfl
  have h3 : Ng p 3 = 0 := by rw [h]; rfl
  have h0' : 2 * p.1 = 0 := h0
  have h1' : 2 * p.2.1 = 0 := h1
  have h2' : 2 * p.2.2 = 0 := h2
  have h3' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 1 = 0 := h3
  have e0 : p.1 = 0 := by linarith
  have e1 : p.2.1 = 0 := by linarith
  have e2 : p.2.2 = 0 := by linarith
  rw [e0, e1, e2] at h3'
  norm_num at h3'

/-- The normalised map, valued in `E4`.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
def Fg (p : ℝ × ℝ × ℝ) : E4 := ‖Ng p‖⁻¹ • Ng p

/-- The normalised map takes its values on the unit sphere.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem Fg_mem (p : ℝ × ℝ × ℝ) : Fg p ∈ sphere (0 : E4) 1 := normalize_mem _ (Ng_ne_zero p)

/-- Inverse stereographic projection, valued in the sphere.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
def Tg (p : ℝ × ℝ × ℝ) : S3 := ⟨Fg p, Fg_mem p⟩

/-- The unnormalised map is smooth.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem Ng_contDiff : ContDiff ℝ ∞ Ng := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ 2 * p.1)
    fun_prop
  · show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ 2 * p.2.1)
    fun_prop
  · show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ 2 * p.2.2)
    fun_prop
  · show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 1)
    fun_prop

/-- The normalised map is smooth.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem Fg_contDiff : ContDiff ℝ ∞ Fg :=
  ((ContDiff.norm ℝ Ng_contDiff Ng_ne_zero).inv
    (fun p ↦ norm_ne_zero_iff.2 (Ng_ne_zero p))).smul Ng_contDiff

/-- Inverse stereographic projection is a smooth map of `ℝ³` to the sphere.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem Tg_contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ Tg :=
  ContMDiff.codRestrict_sphere (n := 3) Fg_contDiff.contMDiff Fg_mem

/-- Chain rule: the derivative of `Fg` at `p` is `J (Tg p)` after the derivative of `Tg` read in
the chart at `Tg p`.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem Fg_chain (p : ℝ × ℝ × ℝ) :
    fderiv ℝ Fg p =
      (J (Tg p)).comp (fderiv ℝ (fun q ↦ extChartAt (𝓡 3) (Tg p) (Tg q)) p) := by
  set x := Tg p with hx
  set h : ℝ × ℝ × ℝ → E3 := fun q ↦ extChartAt (𝓡 3) x (Tg q) with hh
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Tg p :=
    (Tg_contMDiff p).mdifferentiableAt (by simp)
  have hchart : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E3) (extChartAt (𝓡 3) x) (Tg p) :=
    mdifferentiableAt_extChartAt (mem_chart_source E3 x)
  have hh' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) h p := hchart.comp p hT
  have hd : DifferentiableAt ℝ h p := hh'.differentiableAt
  have heq : Fg =ᶠ[nhds p] G x ∘ h := by
    have hopen : IsOpen (extChartAt (𝓡 3) x).source := isOpen_extChartAt_source x
    have hmem : Tg ⁻¹' (extChartAt (𝓡 3) x).source ∈ nhds p :=
      (Tg_contMDiff.continuous.continuousAt).preimage_mem_nhds
        (hopen.mem_nhds (mem_extChartAt_source x))
    filter_upwards [hmem] with q hq
    simp only [Function.comp, G, hh]
    rw [(extChartAt (𝓡 3) x).left_inv hq]
    rfl
  rw [heq.fderiv_eq,
    fderiv_comp p ((G_contDiff x).differentiable (by norm_num)).differentiableAt hd, J_eq]

/-- The derivative of `2x`.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem Ng_hasFDerivAt0 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q ↦ Ng q 0) ((2:ℝ) • πx) p := by
  have h := ((2:ℝ) • πx).hasFDerivAt (x := p)
  have e : ⇑((2:ℝ) • πx) = fun q : ℝ × ℝ × ℝ ↦ Ng q 0 := by
    funext q
    simp [πx, Ng]
  rwa [e] at h

/-- The derivative of `2y`.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem Ng_hasFDerivAt1 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q ↦ Ng q 1) ((2:ℝ) • πy) p := by
  have h := ((2:ℝ) • πy).hasFDerivAt (x := p)
  have e : ⇑((2:ℝ) • πy) = fun q : ℝ × ℝ × ℝ ↦ Ng q 1 := by
    funext q
    simp [πy, Ng]
  rwa [e] at h

/-- The derivative of `2z`.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem Ng_hasFDerivAt2 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q ↦ Ng q 2) ((2:ℝ) • πz) p := by
  have h := ((2:ℝ) • πz).hasFDerivAt (x := p)
  have e : ⇑((2:ℝ) • πz) = fun q : ℝ × ℝ × ℝ ↦ Ng q 2 := by
    funext q
    simp [πz, Ng]
  rwa [e] at h

/-- The derivative of `x² + y² + z² − 1`.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem Ng_hasFDerivAt3 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q ↦ Ng q 3)
      ((2 * p.1) • πx + (2 * p.2.1) • πy + (2 * p.2.2) • πz) p := by
  have hx := πx.hasFDerivAt (x := p)
  have hy := πy.hasFDerivAt (x := p)
  have hz := πz.hasFDerivAt (x := p)
  have h : HasFDerivAt (fun q ↦ πx q * πx q + πy q * πy q + πz q * πz q - 1)
      (πx p • πx + πx p • πx + (πy p • πy + πy p • πy) + (πz p • πz + πz p • πz)) p :=
    (((hx.mul hx).add (hy.mul hy)).add (hz.mul hz)).sub_const 1
  have e : (fun q : ℝ × ℝ × ℝ ↦ Ng q 3) =
      fun q ↦ πx q * πx q + πy q * πy q + πz q * πz q - 1 := by
    funext q
    simp [πx, πy, πz, Ng]
    ring
  rw [e]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [πx, πy, πz, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ring

/-- The derivative of `Ng`, coordinate by coordinate.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem fderiv_Ng_apply (p v : ℝ × ℝ × ℝ) (i : Fin 4) :
    (fderiv ℝ Ng p v) i = fderiv ℝ (fun q ↦ Ng q i) p v := by
  have hN := (Ng_contDiff.differentiable (by norm_num) p).hasFDerivAt
  have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Ng p) i).comp p hN).fderiv
  rw [show (fun q ↦ Ng q i) = (fun f : E4 ↦ f i) ∘ Ng from rfl, h]
  rfl

/-- The determinant of the position vector followed by the three partial derivatives:
`det (Fg, ∂ₓ Fg, ∂_y Fg, ∂_z Fg) = ‖Ng‖⁻¹ ^ 4 * 8 (x² + y² + z² + 1)`.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem D4_Fg (p : ℝ × ℝ × ℝ) :
    D4 ![Fg p, fderiv ℝ Fg p (sb 0), fderiv ℝ Fg p (sb 1), fderiv ℝ Fg p (sb 2)] =
      ‖Ng p‖⁻¹ ^ 4 * (8 * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1)) := by
  have h0 := (Ng_hasFDerivAt0 p).fderiv
  have h1 := (Ng_hasFDerivAt1 p).fderiv
  have h2 := (Ng_hasFDerivAt2 p).fderiv
  have h3 := (Ng_hasFDerivAt3 p).fderiv
  have hN : DifferentiableAt ℝ Ng p := Ng_contDiff.differentiable (by norm_num) p
  have hc : DifferentiableAt ℝ (fun q ↦ ‖Ng q‖⁻¹) p :=
    ((ContDiff.norm ℝ Ng_contDiff Ng_ne_zero).inv
      (fun p ↦ norm_ne_zero_iff.2 (Ng_ne_zero p))).differentiable (by norm_num) p
  have hF : fderiv ℝ Fg p = ‖Ng p‖⁻¹ • fderiv ℝ Ng p +
      (fderiv ℝ (fun q ↦ ‖Ng q‖⁻¹) p).smulRight (Ng p) := fderiv_fun_smul hc hN
  have e0 : (Ng p) 0 = 2 * p.1 := rfl
  have e1 : (Ng p) 1 = 2 * p.2.1 := rfl
  have e2 : (Ng p) 2 = 2 * p.2.2 := rfl
  have e3 : (Ng p) 3 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 1 := rfl
  have f0 : (Fg p) 0 = ‖Ng p‖⁻¹ * (2 * p.1) := rfl
  have f1 : (Fg p) 1 = ‖Ng p‖⁻¹ * (2 * p.2.1) := rfl
  have f2 : (Fg p) 2 = ‖Ng p‖⁻¹ * (2 * p.2.2) := rfl
  have f3 : (Fg p) 3 = ‖Ng p‖⁻¹ * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 1) := rfl
  have px : ∀ a b c : ℝ, πx (a, b, c) = a := fun _ _ _ ↦ rfl
  have py : ∀ a b c : ℝ, πy (a, b, c) = b := fun _ _ _ ↦ rfl
  have pz : ∀ a b c : ℝ, πz (a, b, c) = c := fun _ _ _ ↦ rfl
  rw [D4_apply, det4, hF]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    fderiv_Ng_apply, h0, h1, h2, h3, sb_zero, sb_one, sb_two, e0, e1, e2, e3, f0, f1, f2, f3,
    px, py, pz]
  generalize ‖Ng p‖⁻¹ = c
  generalize (fderiv ℝ (fun q => ‖Ng q‖⁻¹) p) (1, 0, 0) = c1
  generalize (fderiv ℝ (fun q => ‖Ng q‖⁻¹) p) (0, 1, 0) = c2
  generalize (fderiv ℝ (fun q => ‖Ng q‖⁻¹) p) (0, 0, 1) = c3
  ring

/-- The derivative of `Tg`, read in the chart of the sphere at `Tg p`, is invertible and carries
the standard orientation of `ℝ³` to `ThreeSphere.orientation`.
See more: Müger, From subfactors to categories and topology II, §8.2, prose (pdf p. 50).
-/
theorem chart_condition (p : ℝ × ℝ × ℝ) :
    ∃ e : (ℝ × ℝ × ℝ) ≃L[ℝ] E3,
      (e : (ℝ × ℝ × ℝ) →L[ℝ] E3) = fderiv ℝ (fun y ↦ extChartAt (𝓡 3) (Tg p) (Tg y)) p ∧
      Orientation.map (Fin 3) e.toLinearEquiv Canon.Skein.StandardBall.orientation =
        Orientation.reindex ℝ E3 (finCongr (Fact.out : finrank ℝ E3 = 3))
          (orientation.toFun (Tg p)) := by
  set x := Tg p with hx
  set e₀ := fderiv ℝ (fun y ↦ extChartAt (𝓡 3) x (Tg y)) p with he₀
  have hpos : 0 < form (x : E4) (J x) (fun i ↦ e₀ (sb i)) := by
    rw [form_apply']
    have hch := Fg_chain p
    have hv : ∀ v, J x (e₀ v) = fderiv ℝ Fg p v := fun v ↦ by rw [hch]; rfl
    rw [hv, hv, hv]
    have hD := D4_Fg p
    have hxe : (x : E4) = Fg p := rfl
    rw [hxe, hD]
    have : 0 < ‖Ng p‖ := norm_pos_iff.2 (Ng_ne_zero p)
    positivity
  have hli : LinearIndependent ℝ (fun i ↦ e₀ (sb i)) := by
    by_contra h
    have h0 := (form (x : E4) (J x)).map_linearDependent _ h
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  have hcard : Fintype.card (Fin 3) = finrank ℝ E3 := by simp
  set b3 : Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hli hcard with hb3def
  have hb3 : ⇑b3 = fun i ↦ e₀ (sb i) := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set eL : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] E3 := sb.equiv b3 (Equiv.refl _) with heL
  refine ⟨eL.toContinuousLinearEquiv, ?_, ?_⟩
  · apply ContinuousLinearMap.coe_injective
    apply sb.ext
    intro i
    simp [eL, hb3]
  · rw [← sb_orientation, ← Basis.orientation_map]
    have hmap : sb.map eL.toContinuousLinearEquiv.toLinearEquiv = b3 := by
      apply Basis.eq_of_apply_eq
      intro i
      simp [eL]
    rw [hmap]
    apply orientation_eq_of_pos
    rw [hb3]
    exact hpos

end StereographicModel
