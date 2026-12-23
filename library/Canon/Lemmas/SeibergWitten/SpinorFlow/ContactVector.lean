/-
Vectors of the contact planes from quaternions.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernNumber
import Canon.Lemmas.EmbeddedContact.Index.LocalFrame
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.SeibergWitten.SpinorFlow.LinePairing
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.OneFormFields

/-!
# Vectors of the contact planes from quaternions

A frame gives a vector for the imaginary part of a quaternion. We project it along the Reeb field to
the contact plane. So products of sections of the two line bundles of spinors give sections of the
contact planes.

## Main definitions

* `SeibergWitten.SpinorFlow.frameVector e y`: the vector of a quaternion.
* `SeibergWitten.SpinorFlow.contactVector e α v y`: its part in the contact plane.

## Main results

* `SeibergWitten.SpinorFlow.hasSectionOrder_contactVector`: the order of the section given by a
  product.
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open SeibergWitten.VortexSurface (IsReebFrame)
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The vector of the imaginary part of a quaternion in the frame `e`. -/
def frameVector (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (y : Y) :
    ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ k, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp imVecCLM).smulRight
    (show EuclideanSpace ℝ (Fin 3) from e k y)

/-- The part of this vector in the plane `α = 0` along the field `v`. -/
def contactVector (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    (α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (v : Y → Fin 3 → ℝ) (y : Y) (q : ℍ[ℝ]) :
    EuclideanSpace ℝ (Fin 3) :=
  frameVector e y (q - α y (fun _ => frameVector e y q) • imQ (v y))

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {o : Manifold.Orientation (𝓡 3) Y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v n : Y → Fin 3 → ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {φ : (y : Y) → TangentSpace (𝓡 3) y} {y : Y}

omit [IsManifold (𝓡 3) ∞ Y] in
theorem frameVector_apply (y : Y) (q : ℍ[ℝ]) :
    frameVector e y q = ∑ k, imVec q k • (show EuclideanSpace ℝ (Fin 3) from e k y) := by
  rw [frameVector, sum_apply]
  rfl

omit [IsManifold (𝓡 3) ∞ Y] in
theorem frameVector_imQ (y : Y) (w : Fin 3 → ℝ) :
    frameVector e y (imQ w) = ∑ k, w k • (show EuclideanSpace ℝ (Fin 3) from e k y) := by
  rw [frameVector_apply, imVec_imQ]

theorem form_contactVector (hα : IsReebFrame o he α v) (y : Y) (q : ℍ[ℝ]) :
    α y (fun _ => contactVector e α v y q) = 0 := by
  let A := (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm
    (α y)
  have h1 : A (frameVector e y (imQ (v y))) = 1 :=
    (congrArg A (frameVector_imQ y (v y))).trans (hα.form_apply y)
  have h2 : A (contactVector e α v y q) = 0 := by
    rw [contactVector, map_sub, map_smul, map_sub, map_smul, h1]
    exact (congrArg (A (frameVector e y q) - ·) (mul_one _)).trans (sub_self _)
  exact h2

/-- The coordinates in the contact plane forget the part along the Reeb field. -/
theorem planeCoord_contactVector (hα : IsReebFrame o he α v) (y : Y)
    (w : EuclideanSpace ℝ (Fin 3)) (q : ℍ[ℝ]) :
    planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α y) (J y) w
        (frameVector e y (imQ (v y))) = 0 ∧
      planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α y) (J y) w
        (contactVector e α v y q) =
          planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α y) (J y) w
            (frameVector e y q) := by
  let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α y
  have h1 (u : EuclideanSpace ℝ (Fin 3)) : η ![frameVector e y (imQ (v y)), u] = 0 :=
    (congrArg (fun x => η ![x, u]) (frameVector_imQ y (v y))).trans ((hα.isReebVector y).2 u)
  let K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := J y
  have h2 : planeCoord η K w (frameVector e y (imQ (v y))) = 0 := by
    rw [planeCoord_apply, h1, form_swap η (frameVector e y (imQ (v y))) w, h1, neg_zero, zero_div]
    rfl
  have h3 : planeCoord η K w (contactVector e α v y q) =
      planeCoord η K w (frameVector e y q) := by
    rw [contactVector, map_sub, map_sub, map_smul, map_smul, h2, smul_zero, sub_zero]
  exact ⟨h2, h3⟩

/-- The frame is a basis. -/
theorem imVec_eq_zero_of_frameVector
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {q : ℍ[ℝ]}
    (h : frameVector e y q = 0) : imVec q = 0 := by
  rw [frameVector_apply] at h
  funext k
  exact Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ y)) _ h k

/-- Only quaternions that commute with `v` have no vector in the contact plane. -/
theorem imQ_mul_comm_of_contactVector
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {q : ℍ[ℝ]}
    (h : contactVector e α v y q = 0) : imQ (v y) * q = q * imQ (v y) := by
  have h1 := imVec_eq_zero_of_frameVector he h
  set r := α y (fun _ => frameVector e y q)
  have h2 : q - r • imQ (v y) = (q.re : ℍ[ℝ]) := by
    refine ext_re_imVec (by simp [imQ_re]) (h1.trans ?_)
    ext i
    fin_cases i <;> simp [imVec]
  rw [sub_eq_iff_eq_add] at h2
  rw [h2, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, (Quaternion.coe_commutes _ _).symm]

/-- **The coordinates in the contact plane** preserve the orientation. -/
theorem im_conj_planeCoord_pos (hα : IsReebFrame o he α v) (hJ : IsCompatibleStructure α J)
    (hφ : α y (fun _ => φ y) = 0) (hφ0 : φ y ≠ 0) {X : ℍ[ℝ]} (hX : X ≠ 0)
    (hvX : imQ (v y) * X = -(X * imQ (v y))) :
    0 < (conj (planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α y) (J y) (φ y)
      (frameVector e y X)) *
        planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α y) (J y) (φ y)
          (frameVector e y (imQ (v y) * X))).im := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα.isContactForm hJ y
  let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α y
  let K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := J y
  let w : EuclideanSpace ℝ (Fin 3) := φ y
  have hw : A w = 0 := (hA _).symm.trans hφ
  let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := reCLM.smulRight (frameVector e y X) +
    imCLM.smulRight (frameVector e y (imQ (v y) * X))
  have h2 : 0 < η ![D 1, D I] := by
    have h3 : D 1 = frameVector e y X := by simp [D]
    have h4 : D I = frameVector e y (imQ (v y) * X) := by simp [D]
    rw [h3, h4, frameVector_apply, frameVector_apply]
    refine lt_of_lt_of_eq ?_ (hα.extDeriv_apply y _ _).symm
    have h5 := hα.dotProduct_self y
    have h6 := congrArg QuaternionAlgebra.re hvX
    have h7 := congrArg QuaternionAlgebra.imI hvX
    have h8 := congrArg QuaternionAlgebra.imJ hvX
    have h9 := congrArg QuaternionAlgebra.imK hvX
    have h10 : 0 < Quaternion.normSq X := by
      rw [Quaternion.normSq_eq_norm_mul_self]
      positivity
    rw [Quaternion.normSq_def'] at h10
    simp only [dotProduct, Fin.sum_univ_three] at h5
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h6 h7 h8 h9
    have h11 : X.re = 0 := by
      linear_combination (v y 0 * h7 + v y 1 * h8 + v y 2 * h9) / 2 - X.re * h5
    have h12 : X.imI * v y 0 + X.imJ * v y 1 + X.imK * v y 2 = 0 := by linear_combination -h6 / 2
    refine h10.trans_eq ?_
    simp [imVec, imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply, dotProduct, Fin.sum_univ_three]
    linear_combination X.re * h11 - (X.imI ^ 2 + X.imJ ^ 2 + X.imK ^ 2) * h5 +
      (X.imI * v y 0 + X.imJ * v y 1 + X.imK * v y 2) * h12
  have h3 : 0 < ((planeCoord η K w).comp D).det := by
    rw [h.det_planeCoord_comp hw hφ0 D]
    exact div_pos h2 (h.form_pos w hw hφ0)
  rw [det_eq_re_im] at h3
  have h4 : (planeCoord η K w).comp D 1 = planeCoord η K w (frameVector e y X) := by simp [D]
  have h5 : (planeCoord η K w).comp D I = planeCoord η K w (frameVector e y (imQ (v y) * X)) := by
    simp [D]
  rw [h4, h5] at h3
  refine h3.trans_eq ?_
  rw [mul_im, conj_re, conj_im]
  ring

/-- Combinations of the fields of the frame along a map are continuous. -/
theorem continuousAt_frameVector {D : Type*} [TopologicalSpace D] {f : D → Y} {q : D → ℍ[ℝ]}
    {z₀ : D} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : ContinuousAt f z₀) (hq : ContinuousAt q z₀) :
    ContinuousAt (fun z => (⟨f z, frameVector e (f z) (q z)⟩ : TangentBundle (𝓡 3) Y)) z₀ := by
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨hf, ?_⟩
  have h1 (k : Fin 3) : ContinuousAt (fun z => tangentCoordChange (𝓡 3) (f z) (f z₀) (f z)
      (e k (f z))) z₀ := by
    have h2 : ContinuousAt (fun y => (⟨y, e k y⟩ : TangentBundle (𝓡 3) Y)) (f z₀) :=
      (contMDiffOn_univ.1 (he.contMDiffOn k)).continuous.continuousAt
    exact ((FiberBundle.continuousAt_totalSpace _ _).1 (h2.comp (f := f) hf)).2
  have h2 (k : Fin 3) : ContinuousAt (fun z => imVec (q z) k) z₀ :=
    ((continuous_apply k).comp imVecCLM.continuous).continuousAt.comp hq
  have h3 (z : D) : tangentCoordChange (𝓡 3) (f z) (f z₀) (f z) (frameVector e (f z) (q z)) =
      ∑ k, imVec (q z) k • tangentCoordChange (𝓡 3) (f z) (f z₀) (f z) (e k (f z)) := by
    rw [frameVector_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have h4 : ContinuousAt (fun z => ∑ k, imVec (q z) k •
      tangentCoordChange (𝓡 3) (f z) (f z₀) (f z) (e k (f z))) z₀ :=
    tendsto_finsetSum Finset.univ fun k _ => (h2 k).smul (h1 k)
  exact h4.congr (.of_forall fun z => (h3 z).symm)

/-- Products of continuous sections give continuous sections of the contact planes. -/
theorem continuousAt_contactVector {D : Type*} [TopologicalSpace D] {f : D → Y} {q : D → ℍ[ℝ]}
    {z₀ : D} (hα : IsReebFrame o he α v) (hf : ContinuousAt f z₀) (hq : ContinuousAt q z₀) :
    ContinuousAt (fun z => (⟨f z, contactVector e α v (f z) (q z)⟩ : TangentBundle (𝓡 3) Y))
      z₀ := by
  have h1 (k : Fin 3) : ContinuousAt (fun z => α (f z) ![e k (f z)]) z₀ :=
    (hα.isSmoothForm.contMDiff_apply_vectorField
      (contMDiffOn_univ.1 (he.contMDiffOn k))).continuous.continuousAt.comp hf
  have h2 (k : Fin 3) : ContinuousAt (fun z => imVec (q z) k) z₀ :=
    ((continuous_apply k).comp imVecCLM.continuous).continuousAt.comp hq
  have h3 (z : D) : α (f z) (fun _ => frameVector e (f z) (q z)) =
      ∑ k, imVec (q z) k * α (f z) ![e k (f z)] := by
    let A := (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      (0 : Fin 1)).symm (α (f z))
    have h4 : A (frameVector e (f z) (q z)) =
        ∑ k, imVec (q z) k * A (show EuclideanSpace ℝ (Fin 3) from e k (f z)) := by
      rw [frameVector_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul A _ _
    refine h4.trans (Finset.sum_congr rfl fun k _ => congrArg (imVec (q z) k * ·) ?_)
    exact congrArg (α (f z)) (funext fun i => by fin_cases i; rfl)
  have h4 : ContinuousAt (fun z => α (f z) (fun _ => frameVector e (f z) (q z))) z₀ := by
    simp only [h3]
    exact tendsto_finsetSum Finset.univ fun k _ => (h2 k).mul (h1 k)
  exact continuousAt_frameVector he hf (hq.sub (h4.smul
    (continuous_imQ.continuousAt.comp (hα.contMDiff.continuous.continuousAt.comp hf))))

/-- The coordinates of the vectors of quaternions depend continuously on the point. -/
theorem tendsto_norm_planeCoord_sub {X : Type*} [TopologicalSpace X] {g : X → Y} {x₀ : X}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hg : ContinuousAt g x₀)
    (hφ : ContinuousAt (fun y => (⟨y, φ y⟩ : TangentBundle (𝓡 3) Y)) (g x₀))
    (hφ0 : α (g x₀) (fun _ => φ (g x₀)) = 0 ∧ φ (g x₀) ≠ 0) {Φ : X → ℍ[ℝ] →L[ℝ] ℂ}
    (hΦ : ∀ x q, Φ x q = frameCoord α J φ (g x) (frameVector e (g x) q)) :
    Tendsto (fun x => ‖Φ x - Φ x₀‖) (𝓝 x₀) (𝓝 0) := by
  let E (k : Fin 3) (x : X) : ℂ := frameCoord α J φ (g x) (e k (g x))
  have hE (k) : Tendsto (fun x => ‖imVecCLM‖ * ‖E k x - E k x₀‖) (𝓝 x₀) (𝓝 0) := by
    have h1 : ContinuousAt (E k) x₀ := (continuousWithinAt_univ _ _).1
      (continuousWithinAt_frameCoord hα hJ (hφ.comp (f := g) hg).continuousWithinAt
        ((contMDiffOn_univ.1 (he.contMDiffOn k)).continuous.continuousAt.comp (f := g)
          hg).continuousWithinAt hφ0)
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h1.tendsto).const_mul ‖imVecCLM‖
  have h1 (x) (q : ℍ[ℝ]) : Φ x q = ∑ k, imVec q k • E k x := by
    have h2 (w : EuclideanSpace ℝ (Fin 3)) := frameCoord_eq (α := α) (J := J) φ (g x) w
    rw [hΦ, h2, frameVector_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (h2 _).symm)
  refine squeeze_zero (fun x => ContinuousLinearMap.opNorm_nonneg _) (fun x => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun k _ => hE k)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [sub_apply, h1, h1, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← smul_sub, norm_smul]
  have h2 : ‖imVec q k‖ ≤ ‖imVecCLM‖ * ‖q‖ :=
    (norm_le_pi_norm (imVec q) k).trans (imVecCLM.le_opNorm q)
  nlinarith [norm_nonneg (E k x - E k x₀)]

/-- **The order of the section of the contact planes given by a product** is the difference of the
orders of the factors. -/
theorem hasSectionOrder_contactVector {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    (hα : IsReebFrame o he α v) (hJ : IsCompatibleStructure α J) (hn : Continuous n)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) {f : D → Y} {a b : D → ℍ[ℝ]} {z : D}
    (hf : ∀ᶠ z' in 𝓝 z, ContinuousAt f z')
    (hab : ∀ᶠ z' in 𝓝[≠] z, ContinuousAt a z' ∧ ContinuousAt b z')
    (hb : ∀ᶠ z' in 𝓝[≠] z, imQ (v (f z')) * b z' = -(b z' * imQ (n (f z')))) {χ ψ : ℍ[ℝ]}
    (hχ : imQ (v (f z)) * χ = χ * imQ (n (f z))) (hψ : imQ (v (f z)) * ψ = -(ψ * imQ (n (f z))))
    (h1 : ‖χ‖ = 1) (h2 : ‖ψ‖ = 1) {k m : ℤ}
    (hB : HasOrder (fun ζ => spinorInner (n (f z)) (b ((chartAt ℂ z).symm ζ)) ψ) (chartAt ℂ z z) k)
    (hA : HasOrder (fun ζ => spinorInner (n (f z)) (a ((chartAt ℂ z).symm ζ)) χ) (chartAt ℂ z z) m)
    {C : ℝ} (hC : ∀ᶠ z' in 𝓝[≠] z, ‖a z'‖ ≤ C * ‖spinorInner (n (f z)) (a z') χ‖) :
    HasSectionOrder α J f (fun z => contactVector e α v (f z) (b z * star (a z))) z (k - m) := by
  obtain ⟨φ, hφk, hφ0, hφ⟩ := exists_localFrame hα.isContactForm hJ (f z)
  have hopen := (chartAt (EuclideanSpace ℝ (Fin 3)) (f z)).open_source
  have hsrc := mem_chart_source (EuclideanSpace ℝ (Fin 3)) (f z)
  refine ⟨φ, fun y hy => ⟨hφk y, hy ▸ hφ0⟩, .of_forall hφk,
    hφ.contMDiffAt (hopen.mem_nhds hsrc), ?_⟩
  set ζ₀ := chartAt ℂ z z
  let g (ζ : ℂ) : Y := f ((chartAt ℂ z).symm ζ)
  have hg : g ζ₀ = f z := congrArg f ((chartAt ℂ z).left_inv (mem_chart_source ℂ z))
  have hφ0' : φ (g ζ₀) ≠ 0 := by rwa [hg]
  have hφc : ContinuousAt (fun y => (⟨y, φ y⟩ : TangentBundle (𝓡 3) Y)) (g ζ₀) := by
    rw [hg]
    exact (hφ.contMDiffAt (hopen.mem_nhds hsrc)).continuousAt
  have ht := tendsto_chartAt_symm z
  have htar : ∀ᶠ ζ in 𝓝 ζ₀, ζ ∈ (chartAt ℂ z).target :=
    (chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ z)
  have hgc : ∀ᶠ ζ in 𝓝 ζ₀, ContinuousAt g ζ := by
    have h3 := ((chartAt ℂ z).tendsto_symm (mem_chart_source ℂ z)).eventually hf
    filter_upwards [h3, htar] with ζ h4 h5 using h4.comp ((chartAt ℂ z).continuousAt_symm h5)
  let Φ (ζ : ℂ) : ℍ[ℝ] →L[ℝ] ℂ := (planeCoord (E := EuclideanSpace ℝ (Fin 3))
    (Manifold.extDeriv (𝓡 3) α (g ζ)) (J (g ζ)) (φ (g ζ))).comp (frameVector e (g ζ))
  have hΦ (ζ q) : Φ ζ q = frameCoord α J φ (g ζ) (frameVector e (g ζ) q) := (frameCoord_eq ..).symm
  have hΦ' (ζ q) : Φ ζ q = frameCoord α J φ (g ζ) (contactVector e α v (g ζ) q) :=
    (planeCoord_contactVector hα (g ζ) (φ (g ζ)) q).2.symm.trans (frameCoord_eq ..).symm
  have h3 := hasOrder_mul_star (Φ := Φ) (v := fun ζ => v (g ζ)) (n := fun ζ => n (g ζ)) (ζ₀ := ζ₀)
    (φ := χ) (ψ := ψ) (a := fun ζ => a ((chartAt ℂ z).symm ζ))
    (b := fun ζ => b ((chartAt ℂ z).symm ζ)) (k := k) (m := m) (C := C)
    (tendsto_norm_planeCoord_sub hα.isContactForm hJ he hgc.self_of_nhds ?_ ?_ hΦ)
    (hα.contMDiff.continuous.continuousAt.comp hgc.self_of_nhds)
    (hn.continuousAt.comp hgc.self_of_nhds) (fun ζ => hα.dotProduct_self _) (fun ζ => hn1 _)
    ?_ (planeCoord_contactVector hα (g ζ₀) (φ (g ζ₀)) 0).1
    (fun X hX hX' => im_conj_planeCoord_pos hα hJ (hφk _) ?_ hX hX') ?_ ?_ h1 h2 ?_ ?_ ?_ ?_ ?_
  · exact h3.congr (.of_forall fun ζ => (hΦ' ζ _).symm)
  · exact hφc
  · exact ⟨hφk _, hφ0'⟩
  · have h4 : frameVector e (g ζ₀) 1 = 0 := by
      have h5 : imVec 1 = 0 := by ext i; fin_cases i <;> rfl
      rw [frameVector_apply, h5]
      exact Finset.sum_eq_zero fun k _ => zero_smul ℝ _
    simp only [Φ, ContinuousLinearMap.comp_apply, h4, map_zero]
  · exact hφ0'
  · simpa only [hg] using hχ
  · simpa only [hg] using hψ
  · exact ht.eventually hb
  · simpa only [hg] using hB
  · simpa only [hg] using hA
  · simpa only [hg] using ht.eventually hC
  · have h4 : ∀ᶠ ζ in 𝓝 ζ₀, g ζ ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (f z)).source :=
      hgc.self_of_nhds (hopen.mem_nhds (hg.symm ▸ hsrc))
    have h5 : ∀ᶠ ζ in 𝓝 ζ₀, φ (g ζ) ≠ 0 :=
      eventually_ne_zero (f := g) (w := fun ζ => φ (g ζ)) (hφc.comp (f := g) hgc.self_of_nhds) hφ0'
    filter_upwards [ht.eventually hab, nhdsWithin_le_nhds hgc, nhdsWithin_le_nhds htar,
      nhdsWithin_le_nhds h4, nhdsWithin_le_nhds h5] with ζ h6 h7 h8 h9 h10
    have h11 := (chartAt ℂ z).continuousAt_symm h8
    simp only [hΦ']
    exact (continuousWithinAt_univ _ _).1 (continuousWithinAt_frameCoord hα.isContactForm hJ
      ((hφ.contMDiffAt (hopen.mem_nhds h9)).continuousAt.comp (f := g) h7).continuousWithinAt
      (continuousAt_contactVector hα h7 ((h6.2.comp h11).mul
        (continuous_star.continuousAt.comp (h6.1.comp h11)))).continuousWithinAt ⟨hφk _, h10⟩)

end SeibergWitten.SpinorFlow
