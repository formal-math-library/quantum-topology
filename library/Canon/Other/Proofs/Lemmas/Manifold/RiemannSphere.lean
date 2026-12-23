import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The Riemann sphere as a closed surface of genus zero

The one-point compactification of the plane is compact, connected, simply connected, and oriented
by the two charts `z` and `1/z`.
-/

namespace Canon.RiemannSphere

open Filter Topology Set OnePoint

/-- The inversion `z ↦ 1/z` of the Riemann sphere. -/
noncomputable def inversion : OnePoint ℂ → OnePoint ℂ :=
  fun x => x.elim ((0 : ℂ) : OnePoint ℂ) fun z => if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ)

theorem continuous_inversion : Continuous inversion := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine continuousAt_infty'.2 ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (Bornology.cobounded ℂ)
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      (continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded
    refine h.congr' ?_
    filter_upwards [(Bornology.isBounded_singleton (x := (0 : ℂ))).compl] with z hz
    simp [inversion, show z ≠ 0 from hz]
  | coe z =>
    rw [continuousAt_coe]
    by_cases hz : z = 0
    · subst hz
      rw [continuousAt_iff_punctured_nhds, show (inversion ∘ ((↑) : ℂ → OnePoint ℂ)) 0 = ∞ by
        simp [inversion]]
      have h : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 ∞) := by
        refine tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [inversion, show w ≠ 0 from hw]
    · refine ContinuousAt.congr (f := fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ))
        (continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)) ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [inversion, hw]

theorem inversion_inversion (x : OnePoint ℂ) : inversion (inversion x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [inversion]
  | coe z => by_cases hz : z = 0 <;> simp [inversion, hz]

/-- The inversion as a homeomorphism. -/
noncomputable def inversionHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := inversion
  invFun := inversion
  left_inv := inversion_inversion
  right_inv := inversion_inversion
  continuous_toFun := continuous_inversion
  continuous_invFun := continuous_inversion

/-- The plane as the Euclidean plane. -/
noncomputable def planeEquiv : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The chart of the Riemann sphere at the finite points. -/
noncomputable def finiteChart : OpenPartialHomeomorph (OnePoint ℂ) (EuclideanSpace ℝ (Fin 2)) :=
  (isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm.trans
    planeEquiv.toHomeomorph.toOpenPartialHomeomorph

/-- The chart of the Riemann sphere at the points other than zero. -/
noncomputable def infiniteChart : OpenPartialHomeomorph (OnePoint ℂ) (EuclideanSpace ℝ (Fin 2)) :=
  inversionHomeomorph.toOpenPartialHomeomorph.trans finiteChart

theorem finiteChart_coe (z : ℂ) : finiteChart (z : OnePoint ℂ) = planeEquiv z := by
  simp [finiteChart, isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv]

theorem finiteChart_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    finiteChart.symm v = ((planeEquiv.symm v : ℂ) : OnePoint ℂ) := by
  simp [finiteChart]

theorem source_finiteChart : finiteChart.source = {∞}ᶜ := by
  ext x
  simp [finiteChart, compl_infty]

theorem source_infiniteChart : infiniteChart.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [infiniteChart, source_finiteChart, inversionHomeomorph, inversion]
  | coe z =>
    by_cases hz : z = 0 <;>
      simp [infiniteChart, source_finiteChart, inversionHomeomorph, inversion, hz]

/-- The map `z ↦ 1/z`, read in the Euclidean plane. -/
noncomputable def planeInversion (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeEquiv (planeEquiv.symm v)⁻¹

theorem isOrientationPreservingAt_planeInversion {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    IsOrientationPreservingAt planeInversion v := by
  set z := planeEquiv.symm v with hz
  have hz0 : z ≠ 0 := by simpa [hz] using hv
  set w : ℂ := -(z ^ 2)⁻¹ with hw
  have hw0 : w ≠ 0 := by simp [hw, hz0]
  let M : ℂ →L[ℝ] ℂ := ((w • (1 : ℂ →L[ℂ] ℂ)) : ℂ →L[ℂ] ℂ).restrictScalars ℝ
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (planeEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (M.comp (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))
  have hd : HasFDerivAt planeInversion L v := by
    have h1 : HasFDerivAt (fun y : ℂ => y⁻¹) M z := by
      refine HasFDerivAt.restrictScalars ℝ ?_
      have := (hasDerivAt_inv hz0).hasFDerivAt
      refine this.congr_fderiv ?_
      ext
      simp [hw, M]
    exact planeEquiv.hasFDerivAt.comp v (h1.comp v planeEquiv.symm.hasFDerivAt)
  have hdet : L.det = Complex.normSq w := by
    have : (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        planeEquiv.toLinearEquiv.conj (Algebra.lmul ℝ ℂ w) := by
      refine LinearMap.ext fun u => ?_
      simp [L, M, LinearEquiv.conj_apply]
    rw [ContinuousLinearMap.det, this, LinearEquiv.conj_apply, LinearMap.comp_assoc,
      LinearMap.det_conj, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  let e := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero L
    (by rw [hdet]; exact (Complex.normSq_pos.2 hw0).ne')
  refine (isOrientationPreservingAt_iff_det_pos (L := e) (by simpa [e] using hd) ?_).2
    (by simpa [e, hdet] using Complex.normSq_pos.2 hw0)
  filter_upwards [isOpen_ne.mem_nhds hv] with u hu
  exact planeEquiv.continuous.continuousAt.comp'
    ((continuousAt_inv₀ (by simpa using hu)).comp' planeEquiv.symm.continuous.continuousAt)

theorem isOrientationPreservingAt_congr {n : ℕ} [NeZero n]
    {f f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)}
    (h : IsOrientationPreservingAt f p) (hf : f =ᶠ[𝓝 p] f') : IsOrientationPreservingAt f' p :=
  (isOrientationPreservingAt_iff).2 (HasLocalClass.congr ((isOrientationPreservingAt_iff).1 h) hf)

theorem isOrientableManifold_riemannSphere : IsOrientableManifold 2 (OnePoint ℂ) := by
  have hcover : ∀ x : OnePoint ℂ, x ∈ finiteChart.source ∨ x ∈ infiniteChart.source := by
    intro x
    induction x using OnePoint.rec with
    | infty => right; simp [source_infiniteChart]
    | coe z => left; simp [source_finiteChart]
  have hint : manifoldInterior 2 (OnePoint ℂ) = univ :=
    eq_univ_of_forall fun x => (hcover x).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have hsc : SecondCountableTopology (OnePoint ℂ) := by
    exact (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)).secondCountableTopology
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint,
    {finiteChart, infiniteChart}, fun x _ => ?_, ?_⟩
  · exact (hcover x).elim (fun h => ⟨_, Or.inl rfl, h⟩) fun h => ⟨_, Or.inr rfl, h⟩
  have hself : ∀ (e : OpenPartialHomeomorph (OnePoint ℂ) (EuclideanSpace ℝ (Fin 2))),
      ∀ x ∈ e.source, IsOrientationPreservingAt (e ∘ e.symm) (e x) := fun e x hx =>
    isOrientationPreservingAt_congr (hasLocalClass_id _) (by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with u hu
      exact (e.right_inv hu).symm)
  have hinv : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      infiniteChart (finiteChart.symm v) = planeInversion v ∧
        finiteChart (infiniteChart.symm v) = planeInversion v := by
    intro v hv
    have h0 : planeEquiv.symm v ≠ 0 := by simpa using hv
    refine ⟨?_, ?_⟩ <;>
      simp [infiniteChart, finiteChart_symm_apply, inversionHomeomorph, inversion, h0,
        finiteChart_coe, planeInversion]
  rintro e (rfl | rfl) e' (rfl | rfl) x ⟨h1, h2⟩
  · exact hself _ x h1
  · have hne : finiteChart x ≠ 0 := by
      induction x using OnePoint.rec with
      | infty => simp [source_finiteChart] at h1
      | coe z => simpa [finiteChart_coe, source_infiniteChart] using h2
    refine isOrientationPreservingAt_congr (isOrientationPreservingAt_planeInversion hne) ?_
    filter_upwards [isOpen_ne.mem_nhds hne] with u hu
    exact (hinv u hu).1.symm
  · have hne : infiniteChart x ≠ 0 := by
      induction x using OnePoint.rec with
      | infty => simp [source_finiteChart] at h2
      | coe z =>
        have hz : z ≠ 0 := by simpa [source_infiniteChart] using h1
        simp [infiniteChart, inversionHomeomorph, inversion, hz, finiteChart_coe]
    refine isOrientationPreservingAt_congr (isOrientationPreservingAt_planeInversion hne) ?_
    filter_upwards [isOpen_ne.mem_nhds hne] with u hu
    exact (hinv u hu).2.symm
  · exact hself _ x h1

theorem simplyConnectedSpace_riemannSphere : SimplyConnectedSpace (OnePoint ℂ) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  exact (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
    ).toHomotopyEquiv.simplyConnectedSpace

theorem firstHomology_subsingleton {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) : Subsingleton (AbelianizedFundamentalGroup X x) := by
  have : Subsingleton (Abelianization (FundamentalGroup X x)) :=
    ⟨fun a b => by
      induction a using QuotientGroup.induction_on with
      | _ a => induction b using QuotientGroup.induction_on with
        | _ b => rw [Subsingleton.elim a b]⟩
  exact Additive.toMul.injective.subsingleton

theorem isSurfaceOfType_riemannSphere : IsSurfaceOfType 0 0 (OnePoint ℂ) where
  orientable := isOrientableManifold_riemannSphere
  compactSpace := inferInstance
  connectedSpace := inferInstance
  boundaryComponents := by
    have hb : manifoldBoundary 2 (OnePoint ℂ) = ∅ := by
      refine manifoldBoundary_eq_empty_iff.2 (eq_univ_of_forall fun x => ?_)
      induction x using OnePoint.rec with
      | infty => exact ⟨infiniteChart, by simp [source_infiniteChart]⟩
      | coe z => exact ⟨finiteChart, by simp [source_finiteChart]⟩
    rw [hb]
    have : IsEmpty (ConnectedComponents (∅ : Set (OnePoint ℂ))) :=
      ⟨fun c => (Quotient.exists_rep c).choose.2⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩
  firstHomology x := by
    have := simplyConnectedSpace_riemannSphere
    have := firstHomology_subsingleton x
    exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _,
             right_inv := fun _ => funext fun i => absurd i.isLt (by simp), map_add' := fun _ _ =>
               (add_zero 0).symm }⟩

/-- The coordinate `z` at the finite points of the Riemann sphere. -/
noncomputable def coordinate : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm

/-- The coordinate `1/z` at the points other than zero. -/
noncomputable def coordinateAtInfinity : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  inversionHomeomorph.toOpenPartialHomeomorph.trans coordinate

@[simp]
theorem coordinate_coe (z : ℂ) : coordinate (z : OnePoint ℂ) = z := by
  simp [coordinate, isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv]

@[simp]
theorem coordinate_symm_apply (z : ℂ) : coordinate.symm z = (z : OnePoint ℂ) := by
  simp [coordinate]

@[simp]
theorem source_coordinate : coordinate.source = {∞}ᶜ := by
  ext x
  simp [coordinate, compl_infty]

@[simp]
theorem source_coordinateAtInfinity : coordinateAtInfinity.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [coordinateAtInfinity, inversionHomeomorph, inversion]
  | coe z => by_cases hz : z = 0 <;> simp [coordinateAtInfinity, inversionHomeomorph, inversion, hz]

@[simp]
theorem coordinateAtInfinity_apply (x : OnePoint ℂ) :
    coordinateAtInfinity x = coordinate (inversion x) :=
  rfl

@[simp]
theorem coordinateAtInfinity_symm_apply (z : ℂ) :
    coordinateAtInfinity.symm z = inversion (z : OnePoint ℂ) := by
  simp [coordinateAtInfinity, inversionHomeomorph]

end Canon.RiemannSphere
