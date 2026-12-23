import Canon.Other.Proofs.Lemmas.Analysis.RectangleTurning
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArc
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Side
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Straightening an interior ideal arc

About a point of an interior ideal arc the surface has coordinates in which the arc is the real
axis, run through with unit speed, and in which positive frames have determinants of one sign.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- The standard basis of the plane, indexed by its dimension. -/
def planeFrameBasis :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- A form on the plane is its value on the standard basis times the determinant. -/
lemma apply_planeFrame
    (f : EuclideanSpace ℝ (Fin 2) [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    f (fun j => ![v, w] (Fin.cast finrank_euclideanSpace_fin j)) =
      f planeFrameBasis * (v 0 * w 1 - w 0 * v 1) := by
  conv_lhs => rw [f.eq_smul_basis_det planeFrameBasis]
  rw [AlternatingMap.smul_apply, smul_eq_mul, planeFrameBasis, Basis.det_reindex, Basis.det_apply,
    Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, finCongr]

namespace IdealArc

variable {S : MarkedSurface}

/-- Coordinates about the point with parameter `t₀` of an interior ideal arc: on the open set `U`
the map `ψ` is injective, the arc is the real axis with parameter shifted by `t₀`, and a map into
`U` whose differential gives a positive frame has a derivative in these coordinates with
determinant of the sign of `σ`. -/
theorem exists_straightening (a : IdealArc S) (ha : a.IsInterior) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ (U : Set S.carrier) (ψ : S.carrier → ℂ) (σ : ℝ), IsOpen U ∧ a t₀ ∈ U ∧
      ContinuousOn ψ U ∧ InjOn ψ U ∧ ψ (a t₀) = 0 ∧
      (∀ x ∈ U, (ψ x).im = 0 ↔ x ∈ a.inner) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, a t ∈ U → (ψ (a t)).re = t - t₀) ∧
      ∀ (G : ℝ × ℝ → S.carrier) (z : ℝ × ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 G z →
        G z ∈ U →
        MarkedSurface.IsPositiveFrame (G z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G z (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G z (0, 1)) →
        ∃ L : ℝ × ℝ →L[ℝ] ℂ, HasStrictFDerivAt (ψ ∘ G) L z ∧ 0 < σ * planeDet L := by
  classical
  set y := a t₀ with hy
  set φ := extChartAt (𝓡∂ 2) y with hφ
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let i : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  -- the arc in the chart
  have ha₀ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ a.toFun t₀ :=
    a.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht₀)
  let γ : ℝ → ℂ := fun t => e (φ (a t))
  have hφa : ContDiffAt ℝ ∞ (fun t => φ (a t)) t₀ :=
    ContMDiffAt.contDiffAt ((contMDiffAt_extChartAt' (by simp [y])).comp t₀ ha₀)
  have hγ : ContDiffAt ℝ ∞ γ t₀ := e.contDiff.contDiffAt.comp t₀ hφa
  set c := deriv γ t₀
  have hc : c ≠ 0 := by
    intro h
    apply a.immersion t₀ ht₀
    have hm : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) a.toFun t₀ := ha₀.mdifferentiableAt (by simp)
    have hd : DifferentiableAt ℝ (fun t => φ (a t)) t₀ := hφa.differentiableAt (by simp)
    have h₁ := (e.hasFDerivAt.comp_hasDerivAt t₀ hd.hasDerivAt).deriv
    rw [show (⇑e ∘ fun t => φ (a t)) = γ from rfl] at h₁
    have h₂ : deriv (fun t => φ (a t)) t₀ = 0 :=
      e.injective (h₁.symm.trans (h.trans (map_zero e).symm))
    rw [hm.mfderiv]
    simp only [writtenInExtChartAt, Function.comp_def, mfld_simps,
      fderivWithin_univ]
    exact h₂
  -- the straightened coordinates
  let Γ : ℝ × ℝ → ℂ := fun p => γ (t₀ + p.1) + p.2 • (Complex.I * c)
  let D : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * c)
  have hD : ∀ p : ℝ × ℝ, D p = (⟨p.1, p.2⟩ : ℂ) * c := fun p => by
    simp [D, Complex.ext_iff]
    ring
  have hDi : Function.Injective D.toLinearMap := fun p q h => by
    have h' : D p = D q := h
    rw [hD, hD] at h'
    have := mul_right_cancel₀ hc h'
    exact Prod.ext (congrArg Complex.re this) (congrArg Complex.im this)
  let De : (ℝ × ℝ) ≃L[ℝ] ℂ := (LinearMap.linearEquivOfInjective D.toLinearMap hDi
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hDe : (De : ℝ × ℝ →L[ℝ] ℂ) = D := ContinuousLinearMap.ext fun _ => rfl
  have hγd : HasDerivAt γ c (t₀ + 0) := by
    rw [add_zero]
    exact (hγ.differentiableAt (by simp)).hasDerivAt
  have hΓd : HasFDerivAt Γ (De : ℝ × ℝ →L[ℝ] ℂ) 0 := by
    have h₁ := HasFDerivAt.comp (f := fun p : ℝ × ℝ => t₀ + p.1) ((0 : ℝ), (0 : ℝ))
      hγd.hasFDerivAt ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_add t₀)
    have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := ((0 : ℝ), (0 : ℝ)))).smul_const (Complex.I * c)
    have := h₁.add h₂
    rw [hDe]
    refine this.congr_fderiv ?_
    ext <;> simp [D]
  have hΓc : ContDiffAt ℝ ∞ Γ 0 := by
    refine ContDiffAt.add ?_ (contDiffAt_snd.smul contDiffAt_const)
    refine ContDiffAt.comp (g := γ) (f := fun p : ℝ × ℝ => t₀ + p.1) (0 : ℝ × ℝ) ?_
      (contDiffAt_const.add contDiffAt_fst)
    simpa using hγ
  let P := hΓc.toOpenPartialHomeomorph Γ hΓd (by simp)
  have hPcoe : (P : ℝ × ℝ → ℂ) = Γ := hΓc.toOpenPartialHomeomorph_coe hΓd (by simp)
  have hP0 : (0 : ℝ × ℝ) ∈ P.source := hΓc.mem_toOpenPartialHomeomorph_source hΓd (by simp)
  have hΓ0 : Γ 0 = e (φ y) := by simp [Γ, γ, y]
  have hPy : e (φ y) ∈ P.target := hΓ0 ▸ hPcoe ▸ P.map_source hP0
  have hPy' : P.symm (e (φ y)) = 0 := by rw [← hΓ0, ← hPcoe, P.left_inv hP0]
  let ψ : S.carrier → ℂ := fun x => i (P.symm (e (φ x)))
  -- the smoothness of the inverse near the point
  have hPs : ContDiffAt ℝ ∞ P.symm (e (φ y)) := by
    have := hΓc.to_localInverse hΓd (by simp)
    rw [hΓ0] at this
    exact this
  have hi : ContDiffAt ℝ ∞ (fun w => i (P.symm w)) (e (φ y)) :=
    i.contDiff.contDiffAt.comp _ hPs
  let T : S.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := fun x =>
    (fderiv ℝ (fun w => i (P.symm w)) (e (φ x))).comp (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let k : S.carrier → ℝ := fun x => (conj (T x e₀) * T x e₁).im
  have hφy : ContinuousAt φ y := continuousAt_extChartAt y
  have hk : ContinuousAt k y := by
    have h₁ : ContinuousAt (fun x => fderiv ℝ (fun w => i (P.symm w)) (e (φ x))) y :=
      ContinuousAt.comp (f := fun x => e (φ x))
        (hi.fderiv_right (m := 0) (by simp)).continuousAt
        ((e.continuous.continuousAt (x := φ y)).comp hφy)
    have hT : ∀ v, ContinuousAt (fun x => T x v) y := fun v =>
      h₁.clm_apply continuousAt_const
    exact Complex.continuous_im.continuousAt.comp
      ((Complex.continuous_conj.continuousAt.comp (hT e₀)).mul (hT e₁))
  have hk0 : k y ≠ 0 := by
    have hev : (fun p => i (P.symm (Γ p))) =ᶠ[𝓝 (0 : ℝ × ℝ)] i := by
      filter_upwards [P.open_source.mem_nhds hP0] with p hp
      rw [← hPcoe, P.left_inv hp]
    have h₁ : (fderiv ℝ (fun w => i (P.symm w)) (e (φ y))).comp (De : ℝ × ℝ →L[ℝ] ℂ) =
        (i : ℝ × ℝ →L[ℝ] ℂ) := by
      have hd : HasFDerivAt (fun w => i (P.symm w))
          (fderiv ℝ (fun w => i (P.symm w)) (e (φ y))) (Γ 0) :=
        hΓ0.symm ▸ (hi.differentiableAt (by simp)).hasFDerivAt
      exact ((hd.comp 0 hΓd).congr_of_eventuallyEq hev.symm).unique i.hasFDerivAt
    have hinj : Function.Injective (fderiv ℝ (fun w => i (P.symm w)) (e (φ y))) := fun v w h => by
      have h' := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (De.symm v)) h₁
      have h'' := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (De.symm w)) h₁
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] at h' h''
      exact De.symm.injective (i.injective (h'.symm.trans (h.trans h'')))
    intro hz
    let L : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (T y e₀) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (T y e₁)
    have hL : planeDet L = 0 := by simpa [planeDet, L, k] using hz
    have hTi : Function.Injective (T y) := hinj.comp e.injective
    have hli : ∀ r : ℝ × ℝ, T y (r.1 • e₀ + r.2 • e₁) = L r := fun r => by simp [L]
    have hne : T y e₀ ≠ 0 := fun h => by
      have := hTi (h.trans (map_zero _).symm)
      simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) this
    -- a combination of the two images vanishes
    have hn := Complex.normSq_pos.2 hne
    have : T y e₁ = ((conj (T y e₀) * T y e₁).re / Complex.normSq (T y e₀)) • T y e₀ := by
      apply mul_left_cancel₀ (a := conj (T y e₀)) (by simpa using hne)
      rw [mul_smul_comm, ← Complex.normSq_eq_conj_mul_self]
      apply Complex.ext
      · simp [div_mul_cancel₀ _ hn.ne']
      · simpa [k] using hz
    rw [← map_smul] at this
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hTi this)
    simp [e₀, e₁] at this
  -- the frame form of the orientation at the point
  obtain ⟨f, hf, hfo⟩ : ∃ (f : EuclideanSpace ℝ (Fin 2)
      [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ) (hf : f ≠ 0),
      rayOfNeZero ℝ f hf = S.orientation.orient y := by
    induction S.orientation.orient y using Module.Ray.ind with
    | h f hf => exact ⟨f, hf, rfl⟩
  set b := planeFrameBasis with hb
  have hform := apply_planeFrame f
  -- the open set
  have hyS : y ∈ S.interior := ha ⟨t₀, ht₀, rfl⟩
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
      t ∈ Ioo (0 : ℝ) 1 ∧ a t ∈ φ.source ∧ ((t - t₀, 0) : ℝ × ℝ) ∈ P.source := by
    have h₃ : ∀ᶠ t in 𝓝 t₀, ((t - t₀, 0) : ℝ × ℝ) ∈ P.source :=
      (((continuous_id.sub continuous_const).prodMk continuous_const).tendsto' t₀ 0
        (by simp)).eventually (P.open_source.mem_nhds hP0)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 ((isOpen_Ioo.eventually_mem ht₀).and
      ((ha₀.continuousAt.eventually ((isOpen_extChartAt_source (I := 𝓡∂ 2) y).mem_nhds
        (mem_extChartAt_source y))).and h₃))
    exact ⟨δ, hδ, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
  have hpar : ∀ᶠ x in 𝓝 y, ∀ t ∈ Icc (0 : ℝ) 1, a t = x → t ∈ Metric.ball t₀ δ :=
    a.eventually_parameter_mem ht₀ Metric.isOpen_ball (Metric.mem_ball_self hδ)
  have hev : ∀ᶠ x in 𝓝 y, x ∈ φ.source ∧ e (φ x) ∈ P.target ∧ |(P.symm (e (φ x))).1| < δ ∧
      ContDiffAt ℝ 1 (fun w => i (P.symm w)) (e (φ x)) ∧
      0 < k y * k x ∧
      PreservesOrientation (tangentCoordChange (𝓡∂ 2) x y x).toLinearMap
        (S.orientation.orient x) (S.orientation.orient y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, a t = x → t ∈ Metric.ball t₀ δ := by
    have hec : ContinuousAt (fun x => e (φ x)) y :=
      (e.continuous.continuousAt (x := φ y)).comp hφy
    have hfst : ∀ᶠ x in 𝓝 y, |(P.symm (e (φ x))).1| < δ := by
      have : ContinuousAt (fun x => |(P.symm (e (φ x))).1|) y :=
        (continuous_abs.comp continuous_fst).continuousAt.comp
          (ContinuousAt.comp (f := fun x => e (φ x)) (P.continuousAt_symm hPy) hec)
      exact this.eventually_lt continuousAt_const (by simp [hPy', hδ])
    refine ((isOpen_extChartAt_source y).eventually_mem (mem_extChartAt_source y)).and
      ((hec.eventually (P.open_target.mem_nhds hPy)).and (hfst.and
      ((hec.eventually (((hi.of_le (m := 1) (by simp)).eventually (by simp)).mono fun w hw => hw)).and
      (((continuousAt_const.mul hk).eventually (isOpen_Ioi.mem_nhds (mul_self_pos.2 hk0))).and
      ((S.orientation.eventually_preserves y).and hpar)))))
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 hev
  refine ⟨U, ψ, k y * f b, hUo, hyU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine (i.continuous.continuousAt.comp ((P.continuousAt_symm (hU x hx).2.1).comp
      (f := fun x => e (φ x)) ?_)).continuousWithinAt
    exact (e.continuous.continuousAt (x := φ x)).comp (continuousAt_extChartAt' (hU x hx).1)
  · intro x hx x' hx' h
    exact φ.injOn (hU x hx).1 (hU x' hx').1
      (e.injective (P.symm.injOn (hU x hx).2.1 (hU x' hx').2.1 (i.injective h)))
  · show i (P.symm (e (φ y))) = 0
    rw [hPy', map_zero]
  · intro x hx
    obtain ⟨hxs, hxt, hsmall, -, -, -, hball⟩ := hU x hx
    constructor
    · intro h
      set q := P.symm (e (φ x))
      have hq : q.2 = 0 := by simpa [ψ, i, q] using h
      obtain ⟨ht, hts, -⟩ := hδs (t₀ + q.1) (by simpa using hsmall)
      refine ⟨t₀ + q.1, ht, φ.injOn hts hxs (e.injective ?_)⟩
      have := P.right_inv hxt
      rw [hPcoe] at this
      simpa [Γ, γ, q, hq] using this
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨-, -, hsrc⟩ := hδs t (by
        simpa [Real.dist_eq] using hball t (Ioo_subset_Icc_self ht) rfl)
      have e' : P (t - t₀, 0) = e (φ (a t)) := by simp [hPcoe, Γ, γ]
      show (i (P.symm (e (φ (a t))))).im = 0
      rw [← e', P.left_inv hsrc]
      simp [i]
  · intro t ht htU
    obtain ⟨-, -, -, -, -, -, hball⟩ := hU _ htU
    obtain ⟨-, -, hsrc⟩ := hδs t (by
      simpa [Real.dist_eq] using hball t (Ioo_subset_Icc_self ht) rfl)
    have e' : P (t - t₀, 0) = e (φ (a t)) := by simp [hPcoe, Γ, γ]
    show (i (P.symm (e (φ (a t))))).re = t - t₀
    rw [← e', P.left_inv hsrc]
    simp [i]
  · intro G z hG hGU hpos
    obtain ⟨hxs, -, -, hdiff, hkpos, htc, -⟩ := hU _ hGU
    set x := G z
    have hxc : x ∈ (chartAt (EuclideanHalfSpace 2) y).source := by
      rwa [← extChartAt_source (𝓡∂ 2)]
    set A := tangentCoordChange (𝓡∂ 2) x y x
    set dG : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G z
    have hφG : HasFDerivAt (φ ∘ G) (A.comp dG) z := by
      have h₁ := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) hxc).hasMFDerivAt
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt hxc,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hxc] at h₁
      exact hasMFDerivAt_iff_hasFDerivAt.1
        (h₁.comp z (hG.mdifferentiableAt (by simp)).hasMFDerivAt)
    have hψG : HasFDerivAt (ψ ∘ G) ((T x).comp (A.comp dG)) z :=
      (hdiff.differentiableAt (by simp)).hasFDerivAt.comp (f := fun z => e (φ (G z))) z
        (e.hasFDerivAt.comp z hφG)
    have hψc : ContDiffAt ℝ 1 (ψ ∘ G) z := by
      have h₂ : ContDiffAt ℝ 1 (φ ∘ G) z :=
        ContMDiffAt.contDiffAt ((contMDiffAt_extChartAt' (n := 1) hxc).comp z hG)
      exact hdiff.comp (f := fun z => e (φ (G z))) z (e.contDiff.contDiffAt.comp z h₂)
    refine ⟨_, hψc.hasStrictFDerivAt' hψG (by simp), ?_⟩
    set v := A (dG (1, 0))
    set w := A (dG (0, 1))
    have hvw : 0 < f b * (v 0 * w 1 - w 0 * v 1) := by
      obtain ⟨h, hA⟩ := htc
      have := (hA _).1 hpos
      rw [← hfo, isPositiveFrame_rayOfNeZero] at this
      rw [← hform]
      convert this using 2
      ext j : 1
      simp only [frameMap, Fin.cast_cast]
      generalize Fin.cast _ j = j'
      fin_cases j' <;> rfl
    have hdet : planeDet ((T x).comp (A.comp dG)) = k x * (v 0 * w 1 - w 0 * v 1) := by
      have hexp : ∀ u : EuclideanSpace ℝ (Fin 2), T x u = u 0 • T x e₀ + u 1 • T x e₁ := fun u => by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        ext l
        fin_cases l <;> simp [e₀, e₁]
      simp only [planeDet, ContinuousLinearMap.comp_apply]
      change (conj (T x v) * T x w).im = _
      rw [hexp v, hexp w]
      simp [k]
      ring
    rw [hdet]
    nlinarith [mul_pos hkpos hvw]

end IdealArc

end Canon

end
