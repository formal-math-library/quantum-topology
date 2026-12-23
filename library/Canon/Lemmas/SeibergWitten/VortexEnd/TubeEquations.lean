/-
The Seiberg-Witten equations for the field of `P exp g` in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Radial
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeOperator

/-!
# The equations near ends with many sheets

In the flat coordinates of a linear tube the section `P exp g` is holomorphic for its connection. So
it solves the Dirac equation, and the other Seiberg-Witten equation is one for the function `g`.

## Main results

* `SeibergWitten.VortexEnd.pathDirac_tube`: the equations.
-/

open Complex Filter InnerProductSpace Laplacian Manifold MonopoleFloer Polynomial
open FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

section Plane

variable {ν k ρ s : ℝ} {p : ℝ × ℂ} {g : ℂ → ℂ → ℝ} {c : ℂ × ℂ}

/-- The connections along both factors from the derivative of the real function. -/
theorem realConnection_eq_fderiv (hg : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) c) :
    realConnection (fun b => g b c.2) c.1 = fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c (I, 0) -
        I * fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c (1, 0) ∧
      realConnection (g c.1) c.2 = fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c (0, I) -
        I * fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c (0, 1) := by
  have h1 : HasFDerivAt (fun b => (g b c.2 : ℂ)) _ c.1 := ofRealCLM.hasFDerivAt.comp c.1
    (hg.hasFDerivAt.comp c.1 (f := fun b => (b, c.2))
      ((hasFDerivAt_id c.1).prodMk (hasFDerivAt_const c.2 c.1)))
  have h2 : HasFDerivAt (fun z => (g c.1 z : ℂ)) _ c.2 := ofRealCLM.hasFDerivAt.comp c.2
    (hg.hasFDerivAt.comp c.2 (f := fun z => (c.1, z))
      ((hasFDerivAt_const c.1 c.2).prodMk (hasFDerivAt_id c.2)))
  constructor
  · rw [realConnection, wirtingerBar, h1.fderiv]
    simp
    linear_combination -(fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c (I, 0)) * I_mul_I
  · rw [realConnection, wirtingerBar, h2.fderiv]
    simp
    linear_combination -(fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c (0, I)) * I_mul_I

/-- The Laplacian of the restriction of a function to a plane. -/
theorem laplacian_comp_eq {H : ℂ × ℂ → ℝ} {j : ℂ → ℂ × ℂ} {L : ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}
    (hj : ∀ z, HasFDerivAt j L z) (hH : ContDiffAt ℝ 2 H (j z)) :
    Δ (fun z => H (j z)) z = fderiv ℝ (fderiv ℝ H) (j z) (L 1) (L 1) +
      fderiv ℝ (fderiv ℝ H) (j z) (L I) (L I) := by
  have h1 : fderiv ℝ (fun z => H (j z)) =ᶠ[𝓝 z] fun z =>
      (ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℝ).flip L (fderiv ℝ H (j z)) := by
    filter_upwards [(hj z).continuousAt.eventually (hH.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z (hj z)).fderiv
  have h2 : DifferentiableAt ℝ (fderiv ℝ H) (j z) :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3 := (((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℝ).flip L).hasFDerivAt.comp z
    (h2.hasFDerivAt.comp z (hj z))).fderiv
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  rw [h1.fderiv_eq]
  exact congrArg (fun F : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => F 1 1 + F I I) h3

/-- The Laplacians along both factors from the second derivative. -/
theorem laplacian_eq_fderiv (hg : ContDiffAt ℝ 2 (fun c : ℂ × ℂ => g c.1 c.2) c) :
    Δ (fun b => g b c.2) c.1 =
        fderiv ℝ (fderiv ℝ fun c : ℂ × ℂ => g c.1 c.2) c (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ fun c : ℂ × ℂ => g c.1 c.2) c (I, 0) (I, 0) ∧
      Δ (g c.1) c.2 =
        fderiv ℝ (fderiv ℝ fun c : ℂ × ℂ => g c.1 c.2) c (0, 1) (0, 1) +
          fderiv ℝ (fderiv ℝ fun c : ℂ × ℂ => g c.1 c.2) c (0, I) (0, I) := by
  have h1 := laplacian_comp_eq (H := fun c : ℂ × ℂ => g c.1 c.2) (j := fun b => (b, c.2))
    (fun b => (hasFDerivAt_id b).prodMk (hasFDerivAt_const c.2 b)) hg
  have h2 := laplacian_comp_eq (H := fun c : ℂ × ℂ => g c.1 c.2) (j := fun z => (c.1, z))
    (fun z => (hasFDerivAt_const c.1 z).prodMk (hasFDerivAt_id z)) hg
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    _root_.zero_apply] at h1 h2
  exact ⟨h1, h2⟩

/-- The derivatives of the connections along both factors. -/
theorem fderiv_realConnection (hg : ContDiffAt ℝ 2 (fun c : ℂ × ℂ => g c.1 c.2) c) :
    let S := fderiv ℝ (fderiv ℝ fun c : ℂ × ℂ => g c.1 c.2) c
    (DifferentiableAt ℝ (fun c : ℂ × ℂ => realConnection (fun b => g b c.2) c.1) c ∧ ∀ d,
      fderiv ℝ (fun c : ℂ × ℂ => realConnection (fun b => g b c.2) c.1) c d =
        S d (I, 0) - I * S d (1, 0)) ∧
    (DifferentiableAt ℝ (fun c : ℂ × ℂ => realConnection (g c.1) c.2) c ∧ ∀ d,
      fderiv ℝ (fun c : ℂ × ℂ => realConnection (g c.1) c.2) c d =
        S d (0, I) - I * S d (0, 1)) := by
  intro S
  have h1 : ∀ᶠ c in 𝓝 c, DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) c :=
    (hg.eventually (by simp)).mono fun c hc => hc.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ fun c : ℂ × ℂ => g c.1 c.2) c :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3 (v w : ℂ × ℂ) (f : ℂ × ℂ → ℂ) (hf : ∀ᶠ c in 𝓝 c, f c =
      fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c v - I * fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c w) :
      DifferentiableAt ℝ f c ∧ ∀ d, fderiv ℝ f c d = S d v - I * S d w := by
    have h4 (v : ℂ × ℂ) : HasFDerivAt
        (fun c => (fderiv ℝ (fun c : ℂ × ℂ => g c.1 c.2) c v : ℂ)) _ c :=
      ofRealCLM.hasFDerivAt.comp c
        ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp c h2.hasFDerivAt)
    have h5 := ((h4 v).sub ((h4 w).const_mul I)).congr_of_eventuallyEq hf
    exact ⟨h5.differentiableAt, fun d => congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L d) h5.fderiv⟩
  exact ⟨h3 _ _ _ (h1.mono fun c hc => (realConnection_eq_fderiv hc).1),
    h3 _ _ _ (h1.mono fun c hc => (realConnection_eq_fderiv hc).2)⟩

/-- The derivative of the one-form of `P exp g` in the tube. -/
theorem fderiv_tubeForm (hg : ContDiffAt ℝ 2 (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p)) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => tubeForm ν k ρ g q.1 q.2) (s, p) ∧
      ∀ d : ℝ × ℝ × ℂ,
        let c := flatPoint ν ρ s p
        let S := fderiv ℝ (fderiv ℝ fun c : ℂ × ℂ => g c.1 c.2) c
        let d' : ℂ × ℂ := (⟨d.1, d.2.1⟩, ρ * exp (-(ν * p.1 * I)) * (d.2.2 - ν * d.2.1 * I * p.2))
        let z := exp (ν * p.1 * I) * (ν * d.2.1 * I * realConnection (g c.1) c.2 +
          (S d' (0, I) - I * S d' (0, 1)))
        fderiv ℝ (fun q : ℝ × ℝ × ℂ => tubeForm ν k ρ g q.1 q.2) (s, p) d =
          ⟨-(2 * S d' (I, 0)), 2 * S d' (1, 0), -(2 * ρ * z.re), -(2 * ρ * z.im)⟩ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := fderiv_realConnection hg
  obtain ⟨h5, h6⟩ := fderiv_comp_flatPoint h1
  obtain ⟨h7, h8⟩ := fderiv_phase_mul ν h3
  obtain ⟨f, hf⟩ : ∃ f : ℂ × ℂ → ℍ[ℝ], ∀ z, (f z).re = -(2 * z.1.re) ∧ (f z).imI = -(2 * z.1.im) ∧
      (f z).imJ = -(2 * ρ * z.2.re) ∧ (f z).imK = -(2 * ρ * z.2.im) :=
    ⟨fun z => ⟨-(2 * z.1.re), -(2 * z.1.im), -(2 * ρ * z.2.re), -(2 * ρ * z.2.im)⟩, fun z =>
      ⟨rfl, rfl, rfl, rfl⟩⟩
  set K : ℂ × ℂ →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
    { toFun := f
      map_add' := fun z w => by ext <;> simp [hf] <;> ring
      map_smul' := fun c z => by ext <;> simp [hf] <;> ring } with hK
  have h9 := (K.hasFDerivAt.comp (s, p) (h5.hasFDerivAt.prodMk h7.hasFDerivAt)).add_const
    (imQ ![-(2 * k + ν), 0, 0])
  have h10 (q : ℝ × ℝ × ℂ) : tubeForm ν k ρ g q.1 q.2 =
      K (realConnection (fun b => g b (flatPoint ν ρ q.1 q.2).2) (flatPoint ν ρ q.1 q.2).1,
        exp (ν * q.2.1 * I) * realConnection (g (flatPoint ν ρ q.1 q.2).1)
          (flatPoint ν ρ q.1 q.2).2) + imQ ![-(2 * k + ν), 0, 0] := by
    change _ = f _ + _
    ext
    · simp only [Quaternion.re_add, hf, imQ_re, add_zero]
      rfl
    · simp only [Quaternion.imI_add, hf, imQ_imI]
      simp [tubeForm]
      ring
    · simp only [Quaternion.imJ_add, hf, imQ_imJ]
      simp [tubeForm]
    · simp only [Quaternion.imK_add, hf, imQ_imK]
      simp [tubeForm]
  have h11 := h9.congr_of_eventuallyEq (.of_forall h10)
  refine ⟨h11.differentiableAt, fun d => ?_⟩
  refine (congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] ℍ[ℝ] => L d) h11.fderiv).trans ?_
  change f (fderiv ℝ _ (s, p) d, fderiv ℝ _ (s, p) d) = _
  rw [h6, h8, h2, h4]
  ext <;> simp [hf]

end Plane

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {κ ν k ρ s : ℝ} {p : ℝ × ℂ} {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}

/-- The Dirac operator of a tube on sections of the line bundle. -/
theorem dirac_orbitSpinor (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hp : ‖p.2‖ < T.radius)
    (β : ℂ) (β' : Fin 3 → ℂ) :
    dirac he u (T p) 0 (orbitSpinor β) (fun k => orbitSpinor (β' k)) =
      -(pairValue !₂[0, I * β' 0 - T.rotation p.1 / 2 * β] !₂[0, β' 1 + I * β' 2]).snd := by
  have h1 := LinearTube.frameDeriv_eq_zero (f := fun y => imQ (direction he u y))
    ((imQCLM.contMDiff.comp hn).mdifferentiableAt (by simp))
    (fun p hp => congrArg imQ (hT.direction_eq p hp)) hp
  have h2 (k : Fin 3) : (spinCoeff he k (T p)).re = 0 ∧
      (spinCoeff he k (T p)).imI = frameLeviCivitaCoeff he k 1 2 (T p) ∧
      (spinCoeff he k (T p)).imJ = frameLeviCivitaCoeff he k 2 0 (T p) ∧
      (spinCoeff he k (T p)).imK = frameLeviCivitaCoeff he k 0 1 (T p) := ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [dirac, spinorDeriv, h2, frameLeviCivitaCoeff, h1, pairValue_components,
    orbitSpinor_components, LinearTube.structureFunction_apply hp, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK, Fin.sum_univ_three, flow, clifford]
  all_goals ring

/-- The derivative of a section of the line bundle. -/
theorem fderiv_orbitSpinor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E → ℂ} {q : E}
    (hB : DifferentiableAt ℝ B q) : DifferentiableAt ℝ (fun q => orbitSpinor (B q)) q ∧
      ∀ d, fderiv ℝ (fun q => orbitSpinor (B q)) q d = orbitSpinor (fderiv ℝ B q d) := by
  set L : ℂ →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
    { toFun := orbitSpinor
      map_add' := fun z w => by ext <;> simp [orbitSpinor_components]; ring
      map_smul' := fun c z => by ext <;> simp [orbitSpinor_components] }
  have h := L.hasFDerivAt.comp q hB.hasFDerivAt
  exact ⟨h.differentiableAt, fun d => congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L d) h.fderiv⟩

/-- The Dirac operator on the product, on sections of the line bundle in a tube. -/
theorem pathDirac_orbitSpinor (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hp : ‖p.2‖ < T.radius)
    {B : ℝ × ℝ × ℂ → ℂ} (hB : DifferentiableAt ℝ B (s, p))
    (hφ : ∀ᶠ q in 𝓝 (s, p), φ q.1 (T q.2) = orbitSpinor (B q)) :
    pathDirac he u A φ s (T p) = (pairValue
      !₂[0, fderiv ℝ B (s, p) (1, 0) + (I * fderiv ℝ B (s, p) (0, T.field 0 p) -
        T.rotation p.1 / 2 * B (s, p)) +
          I / 2 * ((A s (T p)).re + (A s (T p)).imI * I) * B (s, p)]
      !₂[0, fderiv ℝ B (s, p) (0, T.field 1 p) + I * fderiv ℝ B (s, p) (0, T.field 2 p) +
          I / 2 * ((A s (T p)).imJ + (A s (T p)).imK * I) * B (s, p)]).snd := by
  obtain ⟨h1, h2⟩ := fderiv_orbitSpinor hB
  have hφ' : (fun q : ℝ × ℝ × ℂ => φ q.1 (T q.2)) =ᶠ[𝓝 (s, p)] fun q => orbitSpinor (B q) := hφ
  have h3 := h1.congr_of_eventuallyEq hφ'
  have h4 : φ s (T p) = orbitSpinor (B (s, p)) := hφ.self_of_nhds
  rw [pathDirac, deriv_eq_fderiv h3, hφ'.fderiv_eq, h2, h4, hT.direction_eq p hp]
  simp only [frameDeriv_eq_fderiv he hp h3, hφ'.fderiv_eq, h2]
  rw [dirac_orbitSpinor hT hn hp]
  ext <;> simp [pairValue_components, orbitSpinor_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  all_goals ring

/-- The self-dual part of the curvature of a one-form in a tube. -/
theorem pathCurvature_tube (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hμ : ∀ t, T.shear t = 0) (hp : ‖p.2‖ < T.radius)
    (hA : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => A q.1 (T q.2)) (s, p)) :
    let D := fderiv ℝ (fun q : ℝ × ℝ × ℂ => A q.1 (T q.2)) (s, p)
    pathCurvature he u A s (T p) = imQ
      ![(D (1, 0)).imI - (D (0, T.field 0 p)).re + (D (0, T.field 1 p)).imK -
          (D (0, T.field 2 p)).imJ,
        (D (1, 0)).imJ - (D (0, T.field 1 p)).re + (D (0, T.field 2 p)).imI -
          (D (0, T.field 0 p)).imK + ν * (A s (T p)).imJ,
        (D (1, 0)).imK - (D (0, T.field 2 p)).re + (D (0, T.field 0 p)).imJ -
          (D (0, T.field 1 p)).imI + ν * (A s (T p)).imK] := by
  intro D
  have h1 (L : ℍ[ℝ] →ₗ[ℝ] ℝ) :
      deriv (fun s => L (A s (T p))) s = L (D (1, 0)) ∧
        ∀ k, frameDeriv e k (fun y => L (A s y)) (T p) = L (D (0, T.field k p)) := by
    have h2 := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp (s, p) hA.hasFDerivAt
    have h3 (d : ℝ × ℝ × ℂ) :
        fderiv ℝ (fun q : ℝ × ℝ × ℂ => L (A q.1 (T q.2))) (s, p) d = L (D d) :=
      congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] ℝ => L d) h2.fderiv
    exact ⟨(deriv_eq_fderiv (f := fun s y => L (A s y)) h2.differentiableAt).trans (h3 _), fun k =>
      (frameDeriv_eq_fderiv (f := fun s y => L (A s y)) he hp h2.differentiableAt k).trans (h3 _)⟩
  have r0 (k : Fin 3) : frameDeriv e k (fun y => (A s y).re) (T p) = (D (0, T.field k p)).re :=
    (h1 (QuaternionAlgebra.reₗ _ _ _)).2 k
  obtain ⟨i1, i2⟩ : deriv (fun s => (A s (T p)).imI) s = (D (1, 0)).imI ∧
      ∀ k, frameDeriv e k (fun y => (A s y).imI) (T p) = (D (0, T.field k p)).imI :=
    h1 (QuaternionAlgebra.imIₗ _ _ _)
  obtain ⟨j1, j2⟩ : deriv (fun s => (A s (T p)).imJ) s = (D (1, 0)).imJ ∧
      ∀ k, frameDeriv e k (fun y => (A s y).imJ) (T p) = (D (0, T.field k p)).imJ :=
    h1 (QuaternionAlgebra.imJₗ _ _ _)
  obtain ⟨k1, k2⟩ : deriv (fun s => (A s (T p)).imK) s = (D (1, 0)).imK ∧
      ∀ k, frameDeriv e k (fun y => (A s y).imK) (T p) = (D (0, T.field k p)).imK :=
    h1 (QuaternionAlgebra.imKₗ _ _ _)
  have h2 := LinearTube.frameDeriv_eq_zero (hn.mdifferentiableAt (by simp)) hT.direction_eq hp
  ext <;> simp [pathCurvature, imQ_re, imQ_imI, imQ_imJ, imQ_imK, imPart, starCurvature, curvature,
    h2, Fin.sum_univ_three, LinearTube.structureFunction_apply hp, r0, i1, i2, j1, j2, k1, k2, hν,
    hμ, flow]
  all_goals ring

/-- **The equations in a tube.** -/
theorem pathDirac_tube (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hμ : ∀ t, T.shear t = 0) (hκ : 0 ≤ κ) (hp : ‖p.2‖ < T.radius)
    (hA : ∀ᶠ q in 𝓝 (s, p), A q.1 (T q.2) = tubeForm ν k ρ g q.1 q.2)
    (hφ : ∀ᶠ q in 𝓝 (s, p), φ q.1 (T q.2) = tubeSpinor κ ν k ρ P g q.1 q.2)
    (hP : DifferentiableAt ℂ (fun c : ℂ × ℂ => (P c.1).eval c.2) (flatPoint ν ρ s p))
    (hg : ContDiffAt ℝ 2 (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p)) :
    pathDirac he u A φ s (T p) = 0 ∧
      pathCurvature he u A s (T p) -
          φ s (T p) * imQ (direction he u (T p)) * star (φ s (T p)) +
          (2 * κ * ρ ^ 2) • imQ (v (T p)) =
        (2 * (Δ (fun c => g c (flatPoint ν ρ s p).2) (flatPoint ν ρ s p).1 +
          ρ ^ 2 * (Δ (g (flatPoint ν ρ s p).1) (flatPoint ν ρ s p).2 +
            κ * (1 - ‖endSection P g (flatPoint ν ρ s p).1 (flatPoint ν ρ s p).2‖ ^ 2)))) •
          imQ (v (T p)) := by
  have hH : DifferentiableAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p) :=
    hg.differentiableAt (by simp)
  have hα : DifferentiableAt ℝ (fun c : ℂ × ℂ => endSection P g c.1 c.2) (flatPoint ν ρ s p) :=
    (hP.restrictScalars ℝ).mul (ofRealCLM.differentiableAt.comp _ hH.exp)
  obtain ⟨h1, h2⟩ := fderiv_phase_mul k hα
  have hφ' : ∀ᶠ q in 𝓝 (s, p), φ q.1 (T q.2) = orbitSpinor ((ρ * √(2 * κ) : ℝ) *
      (exp (k * q.2.1 * I) * endSection P g (flatPoint ν ρ q.1 q.2).1
        (flatPoint ν ρ q.1 q.2).2)) := by
    filter_upwards [hφ] with q hq
    rw [hq, tubeSpinor, orbitSpinor_ofReal_mul]
  constructor
  · have d1 : dbar (realConnection fun b => g b (flatPoint ν ρ s p).2)
        (fun b => endSection P g b (flatPoint ν ρ s p).2) (flatPoint ν ρ s p).1 = 0 :=
      dbar_realConnection (g := fun b => g b (flatPoint ν ρ s p).2)
        (P := fun b => (P b).eval (flatPoint ν ρ s p).2)
        (hH.comp (flatPoint ν ρ s p).1 (f := fun b => (b, (flatPoint ν ρ s p).2))
          (differentiableAt_id.prodMk (differentiableAt_const _)))
        (hP.comp (flatPoint ν ρ s p).1 (f := fun b => (b, (flatPoint ν ρ s p).2))
          (differentiableAt_id.prodMk (differentiableAt_const _)))
    have d2 : dbar (realConnection (g (flatPoint ν ρ s p).1))
        (endSection P g (flatPoint ν ρ s p).1) (flatPoint ν ρ s p).2 = 0 :=
      dbar_realConnection (g := g (flatPoint ν ρ s p).1)
        (P := fun z => (P (flatPoint ν ρ s p).1).eval z)
        (hH.comp (flatPoint ν ρ s p).2 (f := fun z => ((flatPoint ν ρ s p).1, z))
          ((differentiableAt_const _).prodMk differentiableAt_id))
        (hP.comp (flatPoint ν ρ s p).2 (f := fun z => ((flatPoint ν ρ s p).1, z))
          ((differentiableAt_const _).prodMk differentiableAt_id))
    rw [pathDirac_orbitSpinor hT hn hp (h1.const_mul _) hφ', fderiv_const_mul h1,
      hA.self_of_nhds, tubeForm, hν]
    simp only [smul_apply, h2, fderiv_prod_apply hα, LinearTube.field, hν, hμ, flow]
    clear hφ' h1 h2 hα hH hg hP hφ hA
    generalize flatPoint ν ρ s p = c at *
    have e1 : conj (exp (-(ν * p.1 * I))) = exp (ν * p.1 * I) := by
      rw [← exp_conj]
      simp
    have f1 : (⟨1, 0⟩ : ℂ) = 1 := rfl
    have f2 : (⟨0, 1⟩ : ℂ) = I := rfl
    have f3 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    generalize exp (k * p.1 * I) = E at *
    generalize exp (ν * p.1 * I) = F at *
    generalize exp (-(ν * p.1 * I)) = G at *
    rw [dbar] at d1 d2
    generalize endSection P g c.1 c.2 = α at *
    generalize realConnection (g c.1) c.2 = q at *
    generalize realConnection (fun b => g b c.2) c.1 = q' at *
    generalize hQ : F * q = Q at *
    have g1 := re_add_im q'
    have g3 := re_add_im Q
    have e7 := I_mul_I
    have h0 {z w : ℂ} (hz : z = 0) (hw : w = 0) : (pairValue !₂[0, z] !₂[0, w]).snd = 0 := by
      subst hz hw
      ext <;> simp [pairValue_components]
    refine h0 ?_ ?_ <;> simp [f1, f2, f3, e1]
    · grind
    · grind
  · obtain ⟨h3, h4⟩ := fderiv_tubeForm (k := k) hg
    have hA' : (fun q : ℝ × ℝ × ℂ => A q.1 (T q.2)) =ᶠ[𝓝 (s, p)]
      fun q => tubeForm ν k ρ g q.1 q.2 := hA
    have h5 : IsSymmSndFDerivAt ℝ (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p) :=
      hg.isSymmSndFDerivAt (by simp)
    obtain ⟨h6, h7⟩ := laplacian_eq_fderiv hg
    rw [pathCurvature_tube hT hn hν hμ hp (h3.congr_of_eventuallyEq hA'), hA'.fderiv_eq,
      hA.self_of_nhds, tubeForm, hφ'.self_of_nhds, hT.direction_eq p hp, hT.field_eq p hp, h6, h7]
    simp only [h4, LinearTube.field, hν, hμ, flow]
    clear h6 h7 h4 h3 hA' hφ' h1 h2 hα hH hg hP hφ hA
    generalize flatPoint ν ρ s p = c at *
    set S := fderiv ℝ (fderiv ℝ fun c : ℂ × ℂ => g c.1 c.2) c
    obtain ⟨L, h6⟩ : ∃ L : Fin 4 → ℂ × ℂ → ℝ, ∀ z w v, S (z, w) v =
        z.re * L 0 v + z.im * L 1 v + (w.re * L 2 v + w.im * L 3 v) := by
      refine ⟨![S (1, 0), S (I, 0), S (0, 1), S (0, I)], fun z w v => ?_⟩
      have h7 : (z, w) = z.re • ((1, 0) : ℂ × ℂ) + z.im • ((I, 0) : ℂ × ℂ) +
          (w.re • ((0, 1) : ℂ × ℂ) + w.im • ((0, I) : ℂ × ℂ)) :=
        Prod.ext (by simp) (by simp)
      rw [h7]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rfl
    have s2 : S (1, 0) (0, 1) = S (0, 1) (1, 0) := h5 _ _
    have s3 : S (1, 0) (0, I) = S (0, I) (1, 0) := h5 _ _
    have s4 : S (I, 0) (0, 1) = S (0, 1) (I, 0) := h5 _ _
    have s5 : S (I, 0) (0, I) = S (0, I) (I, 0) := h5 _ _
    simp only [h6] at *
    simp at s2 s3 s4 s5
    have h7 : exp (-(ν * p.1 * I)) = conj (exp (ν * p.1 * I)) := by
      rw [← exp_conj]
      simp
    have h8 : (exp (ν * p.1 * I)).re ^ 2 + (exp (ν * p.1 * I)).im ^ 2 = 1 := by
      rw [← ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
    have h9 : ‖endSection P g c.1 c.2‖ ^ 2 = (exp (k * p.1 * I) * endSection P g c.1 c.2).re ^ 2 +
        (exp (k * p.1 * I) * endSection P g c.1 c.2).im ^ 2 := by
      rw [← one_mul ‖endSection P g c.1 c.2‖, ← norm_exp_ofReal_mul_I (k * p.1), ← norm_mul,
        Complex.sq_norm, normSq_apply]
      push_cast
      ring
    have h10 : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
    rw [h9, h7]
    generalize exp (k * p.1 * I) * endSection P g c.1 c.2 = z at *
    generalize exp (ν * p.1 * I) = F at *
    generalize √(2 * κ) = r at *
    ext <;> simp [imQ_re, orbitSpinor_components, imQ_imI, imQ_imJ, imQ_imK]
    · ring
    · linear_combination 2 * ρ ^ 2 * (L 2 (0, 1) + L 3 (0, I)) * h8 -
        ρ ^ 2 * (z.re ^ 2 + z.im ^ 2) * h10
    · rw [s2, s3, s4, s5]
      ring
    · rw [s2, s3, s4, s5]
      ring

end SeibergWitten.VortexEnd
