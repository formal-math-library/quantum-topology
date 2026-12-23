/-
The family of all polarisations along the Lagrangian of a family of words.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.PolarisedFrame
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.WordCoordinates
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.Nondegenerate
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.DarbouxFamily
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.TupleArray

/-!
# The universal family of polarisations

Words `v` with a left inverse `w`, killing the relator, describe a handlebody: their values at
`SL₂(ℂ)^g` are a Lagrangian `L` of the twisted character variety. The parameters are pairs of a
tuple of matrices with determinants in the half plane, standing for a point of `L`, and a matrix,
standing for its symmetric part and so for a Lagrangian complement of the tangent space of `L` at
the point. For each parameter we give coordinates `(q, p)` near the point in which `L` is `p = 0`
and, at the point, the form is `∑ dpᵢ ∧ dqᵢ` and the complement is `q = 0`: this is the datum from
which the relative Darboux theorem makes symplectic charts, for all polarisations at once.

## Main definitions

* `FarTopology.SkeinFloer.polarisedMap`: the coordinates.
* `FarTopology.SkeinFloer.polarisedDomain`: their domain.
* `FarTopology.SkeinFloer.zeroMomentum`: the projection `(q, p) ↦ (0, p)`.

## Main results

* `FarTopology.SkeinFloer.fderiv_polarisedMap_base`: the derivative at the point.
* `FarTopology.SkeinFloer.mem_polarisedDomain`
* `FarTopology.SkeinFloer.isDarbouxData_polarisedMap`
-/

open Matrix Filter Topology Set

open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ}

/-- A tuple of matrices standing for a point of the Lagrangian, and a matrix standing for a
polarisation at it. -/
abbrev PolarisationParam (g : ℕ) : Type :=
  (Fin g → Fin 2 → Fin 2 → ℂ) × (Fin (g * 3) → Fin (g * 3) → ℂ)

/-- The parameters whose determinants have positive real part. -/
def polarisationParams (g : ℕ) : Set (PolarisationParam g) :=
  {t | ∀ j, 0 < (Matrix.of (t.1 j)).det.re}

/-- The parameters form an open set. -/
theorem isOpen_polarisationParams (g : ℕ) : IsOpen (polarisationParams g) := by
  simp only [polarisationParams, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
    (Complex.continuous_re.comp (Continuous.matrix_det (A := fun t : PolarisationParam g =>
      Matrix.of (t.1 j)) (by fun_prop)))

/-- The tuple of determinant one of a parameter. -/
def paramTuple (x : Fin g → Fin 2 → Fin 2 → ℂ) : Fin g → Fin 2 → Fin 2 → ℂ :=
  fun j => detNormalise (x j)

/-- The tuple of a parameter has determinant one. -/
theorem det_paramTuple {t : PolarisationParam g} (ht : t ∈ polarisationParams g) (j : Fin g) :
    (Matrix.of (paramTuple t.1 j)).det = 1 :=
  det_detNormalise fun h => by simpa [h] using ht j

/-- The tuple of a parameter is holomorphic in it. -/
theorem analyticAt_paramTuple {t : PolarisationParam g} (ht : t ∈ polarisationParams g) :
    AnalyticAt ℂ paramTuple t.1 :=
  analyticAt_pi_iff.2 fun j => AnalyticAt.comp_of_eq (g := detNormalise)
    (f := fun x : Fin g → Fin 2 → Fin 2 → ℂ => x j) (analyticAt_detNormalise (ht j))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => Fin 2 → Fin 2 → ℂ) j).analyticAt _)
    rfl

/-- The coordinates of `g` traceless matrices in a row. -/
def blockEquiv (g : ℕ) : (Fin (g * 3) → ℂ) ≃L[ℂ] (Fin g → Fin 3 → ℂ) :=
  ((LinearEquiv.funCongrLeft ℂ ℂ finProdFinEquiv).trans
    (LinearEquiv.curry ℂ ℂ (Fin g) (Fin 3))).toContinuousLinearEquiv

/-- The symmetric part of a matrix, as a map. -/
def symmetricPart {n : ℕ} (σ : Fin n → Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] Fin n → ℂ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin' ((1 / 2 : ℂ) • (Matrix.of σ + (Matrix.of σ)ᵀ)))

/-- The symmetric part is symmetric. -/
theorem symmetricPart_dotProduct {n : ℕ} (σ : Fin n → Fin n → ℂ) (a b : Fin n → ℂ) :
    symmetricPart σ a ⬝ᵥ b = a ⬝ᵥ symmetricPart σ b := by
  simp only [symmetricPart, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

/-- The projection `(q, p) ↦ (0, p)`. -/
def zeroMomentum (n : ℕ) :
    (Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) × (Fin n → ℂ) :=
  (0 : (Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] Fin n → ℂ).prod (ContinuousLinearMap.snd ℂ _ _)

/-- The projection kills exactly the vectors with `p = 0`. -/
theorem zeroMomentum_eq_zero {n : ℕ} {z : (Fin n → ℂ) × (Fin n → ℂ)} :
    zeroMomentum n z = 0 ↔ z.2 = 0 := by
  simp [zeroMomentum, Prod.ext_iff]

/-- A tuple of determinant one as a tuple of elements of `SL₂(ℂ)`. -/
def specialTuple (y : Fin g → Fin 2 → Fin 2 → ℂ) (hy : ∀ j, (Matrix.of (y j)).det = 1) :
    Fin g → SL(2, ℂ) :=
  fun j => ⟨Matrix.of (y j), hy j⟩

variable (v : Fin g ⊕ Fin g → FreeGroup (Fin g)) (w : Fin g → FreeGroup (Fin g ⊕ Fin g))

/-- Coordinates of the space of tuples around the point of a parameter. -/
def translatedPoint (p : (Fin g → Fin 2 → Fin 2 → ℂ) × (Fin g ⊕ Fin g → Fin 3 → ℂ)) :
    SurfaceTuple g :=
  translate (wordMap v (paramTuple p.1)) p.2

/-- The form at the point of a parameter, in coordinates. -/
def pointForm (x : Fin g → Fin 2 → Fin 2 → ℂ) :
    (Fin g ⊕ Fin g → Fin 3 → ℂ) →L[ℂ] (Fin g ⊕ Fin g → Fin 3 → ℂ) →L[ℂ] ℂ :=
  fibreForm (translatedPoint v) (x, 0)

/-- The tangent space of the Lagrangian at the point of a parameter, in coordinates. -/
def lagrangianTangent (x : Fin g → Fin 2 → Fin 2 → ℂ) :
    (Fin (g * 3) → ℂ) →L[ℂ] Fin g ⊕ Fin g → Fin 3 → ℂ :=
  (wordDifferential v (paramTuple x)).comp (blockEquiv g).toContinuousLinearMap

/-- A left inverse of the tangent space of the Lagrangian. -/
def lagrangianRetraction (x : Fin g → Fin 2 → Fin 2 → ℂ) :
    (Fin g ⊕ Fin g → Fin 3 → ℂ) →L[ℂ] Fin (g * 3) → ℂ :=
  (blockEquiv g).symm.toContinuousLinearMap.comp
    (wordDifferential w (wordMap v (paramTuple x)))

/-- The complement of a parameter, in coordinates. -/
def complementFrame (t : PolarisationParam g) :
    (Fin (g * 3) → ℂ) →L[ℂ] Fin g ⊕ Fin g → Fin 3 → ℂ :=
  polarisationFrame (pointForm v t.1) (lagrangianTangent v t.1) (lagrangianRetraction v w t.1)
    (symmetricPart t.2)

/-- The coordinates `(q, p)` of a parameter. -/
def polarisedMap (z : PolarisationParam g × (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)) :
    SurfaceTuple g :=
  translate (wordMap v (translate (paramTuple z.1.1) (blockEquiv g z.2.1)))
    (complementFrame v w z.1 z.2.2)

/-- The open set where the coordinates are holomorphic, land in the neighbourhood and put
`p = 0` in the Lagrangian. -/
def polarisedDomain : Set (PolarisationParam g × (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)) :=
  interior {z | AnalyticAt ℂ (polarisedMap v w) z ∧ polarisedMap v w z ∈ twistedNeighbourhood g ∧
    z.1 ∈ polarisationParams g ∧
      ∀ j, 0 <
        (1 - blockEquiv g z.2.1 j 0 ^ 2 - blockEquiv g z.2.1 j 1 * blockEquiv g z.2.1 j 2).re}

variable {v w}

/-- In the domain the tuples whose words give the slice `p = 0` have determinant one. -/
theorem det_translate_of_mem_polarisedDomain
    {z : PolarisationParam g × (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)}
    (hz : z ∈ polarisedDomain v w) (j : Fin g) :
    (Matrix.of (translate (paramTuple z.1.1) (blockEquiv g z.2.1) j)).det = 1 := by
  obtain ⟨-, -, hz₁, hz₂⟩ := interior_subset hz
  have hne := det_sl2Chart (v := blockEquiv g z.2.1 j) fun h => by simpa [h] using hz₂ j
  simp [translate, Matrix.det_mul, det_paramTuple hz₁ j, hne]

/-- Tuples of determinant one near a point of the neighbourhood are in it. -/
theorem eventually_mem_twistedNeighbourhood {E : Type*} [TopologicalSpace E]
    {f : E → SurfaceTuple g} {x : E} (hf : ContinuousAt f x) (hx : f x ∈ twistedNeighbourhood g)
    (hdet : ∀ᶠ z in 𝓝 x, ∀ s, (Matrix.of (f z s)).det = 1) :
    ∀ᶠ z in 𝓝 x, f z ∈ twistedNeighbourhood g := by
  have hC : ContinuousAt (commutatorProduct (g := g)) (f x) := continuousAt_pi.2 fun i =>
    continuousAt_pi.2 fun j => (analyticAt_commutatorProduct _ i j).continuousAt
  filter_upwards [hdet, (hC.comp hf).preimage_mem_nhds (sliceDomain_mem_nhds hx.2)] with z h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The symmetric part is holomorphic in the matrix. -/
theorem analyticAt_symmetricPart {n : ℕ} (σ : Fin n → Fin n → ℂ) :
    AnalyticAt ℂ symmetricPart σ := by
  refine analyticAt_of_forall_apply fun a => analyticAt_pi_iff.2 fun i => ?_
  simp only [symmetricPart, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul]
  have he : ∀ i j, AnalyticAt ℂ (fun σ : Fin n → Fin n → ℂ => σ i j) σ := fun i j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin n → ℂ) i)).analyticAt σ
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_const.mul ((he i j).add (he j i))).mul analyticAt_const

/-- The coordinates around the point of a parameter are holomorphic. -/
theorem analyticAt_translatedPoint {t : PolarisationParam g} (ht : t ∈ polarisationParams g) :
    AnalyticAt ℂ (translatedPoint v) (t.1, 0) :=
  analyticAt_translate
    ((analyticAt_wordMap v _).comp_of_eq ((analyticAt_paramTuple ht).comp_of_eq analyticAt_fst rfl)
      rfl)
    analyticAt_snd (by simp)

/-- The values of the words at a tuple of `SL₂(ℂ)`. -/
theorem wordMap_eq_tupleArray {y : Fin g → Fin 2 → Fin 2 → ℂ}
    (hy : ∀ j, (Matrix.of (y j)).det = 1) :
    wordMap v y = tupleArray fun s => FreeGroup.lift (specialTuple y hy) (v s) := by
  have h := wordMap_coe v (specialTuple y hy)
  simp only [specialTuple, Equiv.symm_apply_apply] at h
  exact h

section Lagrangian

variable (hv : FreeGroup.lift v (Surface.surfaceRelator g) = 1)

include hv in
/-- The values of the words have product of commutators one. -/
theorem commutatorProduct_wordMap {y : Fin g → Fin 2 → Fin 2 → ℂ}
    (hy : ∀ j, (Matrix.of (y j)).det = 1) : commutatorProduct (wordMap v y) = 1 := by
  rw [wordMap_eq_tupleArray hy, commutatorProduct_tupleArray]
  rw [show (FreeGroup.lift fun s => FreeGroup.lift (specialTuple y hy) (v s)) =
      (FreeGroup.lift (specialTuple y hy)).comp (FreeGroup.lift v) from
        FreeGroup.ext_hom _ _ fun i => by simp,
    MonoidHom.comp_apply, hv, map_one]
  rfl

include hv in
/-- **The values of the words form an isotropic submanifold.** -/
theorem twistedSurfaceForm_fderiv_wordMap (hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {y : E → Fin g → Fin 2 → Fin 2 → ℂ}
    {x : E} (hy : DifferentiableAt ℂ y x) (hdet : ∀ᶠ z in 𝓝 x, ∀ j, (Matrix.of (y z j)).det = 1)
    (a b : E) :
    twistedSurfaceForm stabilise (wordMap v (y x)) (fderiv ℂ (fun z => wordMap v (y z)) x a)
      (fderiv ℂ (fun z => wordMap v (y z)) x b) = 0 := by
  let ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →*
      FreeGroup (Fin g) :=
    PresentedGroup.toGroup (f := v) (by simpa using hv)
  have hι : Function.Surjective ι := by
    intro γ
    refine ⟨PresentedGroup.mk _ (FreeGroup.lift w γ), ?_⟩
    have h : ι.comp ((PresentedGroup.mk _).comp (FreeGroup.lift w)) = MonoidHom.id _ :=
      FreeGroup.ext_hom _ _ fun j => by
        have h1 : ι.comp (PresentedGroup.mk _) = FreeGroup.lift v :=
          FreeGroup.ext_hom _ _ fun s => by simp [ι, ← PresentedGroup.of.eq_def]
        have h2 := DFunLike.congr_fun h1 (w j)
        rw [hw j] at h2
        simpa using h2
    exact DFunLike.congr_fun h γ
  refine twistedSurfaceForm_eq_zero_of_factoring (MulEquiv.refl _) ι hι
    (σ := fun z => wordMap v (y z))
    ((analyticAt_wordMap v _).differentiableAt.comp x hy) (hdet.mono fun z hz => ?_) a b
  rw [wordMap_eq_tupleArray hz, factoringTuples_eq_range]
  exact ⟨FreeGroup.lift (specialTuple (y z) hz), congrArg tupleArray (funext fun s => by simp [ι])⟩

/-- The form at the point of a parameter is the form on left translates. -/
theorem pointForm_apply {t : PolarisationParam g} (ht : t ∈ polarisationParams g)
    (ξ η : Fin g ⊕ Fin g → Fin 3 → ℂ) :
    pointForm v t.1 ξ η = twistedSurfaceForm stabilise (wordMap v (paramTuple t.1))
      (leftTangent (wordMap v (paramTuple t.1)) ξ)
      (leftTangent (wordMap v (paramTuple t.1)) η) := by
  have hd : DifferentiableAt ℂ (translatedPoint v) (t.1, 0) :=
    (analyticAt_translatedPoint ht).differentiableAt
  have h : ∀ u, fderiv ℂ (translatedPoint v) (t.1, 0) (0, u) =
      leftTangent (wordMap v (paramTuple t.1)) u := fun u => by
    have h' := (hd.hasFDerivAt.comp (0 : Fin g ⊕ Fin g → Fin 3 → ℂ)
      ((hasFDerivAt_const t.1 _).prodMk (hasFDerivAt_id _))).unique
      (f := translate (wordMap v (paramTuple t.1))) (hasFDerivAt_translate _)
    simpa using DFunLike.congr_fun h' u
  rw [pointForm, fibreForm_apply, h, h, translatedPoint, translate_zero]

variable {t : PolarisationParam g} (ht : t ∈ polarisationParams g)

include hv ht in
/-- The point of a parameter lies in the neighbourhood. -/
theorem wordMap_paramTuple_mem : wordMap v (paramTuple t.1) ∈ twistedNeighbourhood g :=
  ⟨det_wordMap (det_paramTuple ht), by
    rw [commutatorProduct_wordMap hv (det_paramTuple ht)]
    exact one_mem_sliceDomain⟩

/-- The form at a point is alternating. -/
theorem pointForm_skew (x : Fin g → Fin 2 → Fin 2 → ℂ) (ξ η : Fin g ⊕ Fin g → Fin 3 → ℂ) :
    pointForm v x ξ η = -pointForm v x η ξ :=
  fibreForm_neg _ _ _ _

include hv ht in
/-- **The form at a point is nondegenerate.** -/
theorem isInvertible_pointForm : (pointForm v t.1).IsInvertible := by
  set m := wordMap v (paramTuple t.1) with hm
  have hdet : ∀ s, (Matrix.of (m s)).det = 1 := det_wordMap (det_paramTuple ht)
  have htr : ∀ (δ : SurfaceTuple g) s, (letterVariation m δ s).trace =
      ((Matrix.of (m s)).adjugate * Matrix.of (δ s)).trace := fun δ s =>
    Matrix.trace_mul_comm _ _
  have hinj : Function.Injective (pointForm v t.1) := (injective_iff_map_eq_zero _).2 fun ξ hξ => by
    have hu : ∀ s, (letterVariation m (leftTangent m ξ) s).trace = 0 := fun s => by
      rw [htr, leftTangent_apply, ← Matrix.mul_assoc, adjugate_mul, hdet s, one_smul,
        Matrix.one_mul, trace_tracelessArray]
    have h0 := eq_zero_of_twistedSurfaceForm_eq_zero hdet
      (commutatorProduct_wordMap hv (det_paramTuple ht)) hu fun δ hδ => by
        rw [← leftTangent_leftCoord hdet (δ := δ) fun s => by rw [← htr]; exact hδ s,
          ← pointForm_apply ht, hξ]
        rfl
    rw [← leftCoord_leftTangent hdet ξ, h0, map_zero]
  have hbij : Function.Bijective (pointForm v t.1) := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (pointForm v t.1).toLinearMap) (by
        rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℂ)
          (E := Fin g ⊕ Fin g → Fin 3 → ℂ) (F' := ℂ))]
        exact Subspace.dual_finrank_eq.symm)).1 hinj⟩
  exact ⟨(LinearEquiv.ofBijective (pointForm v t.1).toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

variable (hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j)

include hw ht in
/-- The retraction undoes the tangent space. -/
theorem lagrangianRetraction_tangent (a : Fin (g * 3) → ℂ) :
    lagrangianRetraction v w t.1 (lagrangianTangent v t.1 a) = a := by
  simp [lagrangianRetraction, lagrangianTangent,
    wordDifferential_leftInverse hw (det_paramTuple ht)]

include hv hw ht in
/-- The tangent space is isotropic. -/
theorem pointForm_lagrangianTangent (a b : Fin (g * 3) → ℂ) :
    pointForm v t.1 (lagrangianTangent v t.1 a) (lagrangianTangent v t.1 b) = 0 := by
  have h := twistedSurfaceForm_fderiv_wordMap hv hw (y := translate (paramTuple t.1))
    (x := (0 : Fin g → Fin 3 → ℂ))
    (hasFDerivAt_translate _).differentiableAt
    (eventually_det_translate (y := fun _ => paramTuple t.1) (a := id) continuousAt_id rfl
      (Eventually.of_forall fun _ => det_paramTuple ht))
    (blockEquiv g a) (blockEquiv g b)
  rw [translate_zero, (hasFDerivAt_wordMap_translate (det_paramTuple ht)).fderiv] at h
  rw [pointForm_apply ht]
  exact h

include hv hw ht in
/-- The frame of a parameter carries the standard form to the form at the point. -/
theorem pointForm_frame (u u' : (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)) :
    pointForm v t.1 (lagrangianTangent v t.1 u.1 + complementFrame v w t u.2)
      (lagrangianTangent v t.1 u'.1 + complementFrame v w t u'.2) = stdForm (g * 3) u u' :=
  form_polarisedFrame (isInvertible_pointForm hv ht) (pointForm_skew t.1)
    (pointForm_lagrangianTangent hv ht hw) (lagrangianRetraction_tangent ht hw)
    (symmetricPart_dotProduct t.2) u u'

include hv ht in
/-- The complement is holomorphic in the parameter. -/
theorem analyticAt_complementFrame : AnalyticAt ℂ (complementFrame v w) t := by
  have hx : AnalyticAt ℂ (fun t : PolarisationParam g => paramTuple t.1) t :=
    (analyticAt_paramTuple ht).comp_of_eq analyticAt_fst rfl
  have hnear : ∀ᶠ p in 𝓝 (t.1, (0 : Fin g ⊕ Fin g → Fin 3 → ℂ)),
      translatedPoint v p ∈ twistedNeighbourhood g := by
    refine eventually_mem_twistedNeighbourhood (analyticAt_translatedPoint ht).continuousAt
      (by rw [translatedPoint, translate_zero]; exact wordMap_paramTuple_mem hv ht)
      (eventually_det_translate continuousAt_snd rfl ?_)
    have ho : ∀ᶠ p in 𝓝 (t.1, (0 : Fin g ⊕ Fin g → Fin 3 → ℂ)),
        (p.1, t.2) ∈ polarisationParams g :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually
        ((isOpen_polarisationParams g).eventually_mem ht)
    refine ho.mono fun p hp s => ?_
    exact det_wordMap (v := v) (y := paramTuple p.1)
      (fun j => det_paramTuple (t := (p.1, t.2)) hp j) s
  have hB : AnalyticAt ℂ (fun t : PolarisationParam g => pointForm v t.1) t := by
    obtain ⟨U, hsub, hU, hxU⟩ := mem_nhds_iff.1 <| Filter.inter_mem
      (analyticAt_translatedPoint (v := v) ht).eventually_analyticAt
      hnear
    exact AnalyticAt.comp_of_eq (g := fibreForm (translatedPoint v))
      (f := fun t : PolarisationParam g => (t.1, (0 : Fin g ⊕ Fin g → Fin 3 → ℂ)))
      (analyticAt_fibreForm hU (fun z hz => (hsub hz).1) (fun z hz => (hsub hz).2) hxU)
      (analyticAt_fst.prod analyticAt_const) rfl
  have hD : AnalyticAt ℂ (fun t : PolarisationParam g => lagrangianTangent v t.1) t :=
    analyticAt_clmComp ((analyticAt_wordDifferential v _).comp_of_eq hx rfl) analyticAt_const
  have hW : AnalyticAt ℂ (fun t : PolarisationParam g => lagrangianRetraction v w t.1) t :=
    analyticAt_clmComp analyticAt_const ((analyticAt_wordDifferential w _).comp_of_eq
      ((analyticAt_wordMap v _).comp_of_eq hx rfl) rfl)
  exact analyticAt_polarisationFrame hB hD hW
    ((analyticAt_symmetricPart _).comp_of_eq analyticAt_snd rfl)
    (isInvertible_pointForm hv ht)

include hv ht in
/-- The coordinates are holomorphic near the point of a parameter. -/
theorem analyticAt_polarisedMap : AnalyticAt ℂ (polarisedMap v w) (t, 0) := by
  have hx : AnalyticAt ℂ (fun z : PolarisationParam g × (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ) =>
      paramTuple z.1.1) (t, 0) :=
    (analyticAt_paramTuple ht).comp_of_eq (analyticAt_fst.comp analyticAt_fst) rfl
  have hq : AnalyticAt ℂ (fun z : PolarisationParam g × (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ) =>
      translate (paramTuple z.1.1) (blockEquiv g z.2.1)) (t, 0) :=
    analyticAt_translate hx (((blockEquiv g).toContinuousLinearMap.analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)) (by simp)
  refine analyticAt_translate ((analyticAt_wordMap v _).comp_of_eq hq rfl) ?_ (by simp)
  exact ((ContinuousLinearMap.id ℂ ((Fin (g * 3) → ℂ) →L[ℂ] Fin g ⊕ Fin g → Fin 3 → ℂ)
    ).analyticAt_bilinear _).comp₂
      ((analyticAt_complementFrame hv ht).comp_of_eq analyticAt_fst rfl)
      (analyticAt_snd.comp analyticAt_snd)

/-- The coordinates send the origin to the point. -/
theorem polarisedMap_zero : polarisedMap v w (t, 0) = wordMap v (paramTuple t.1) := by
  simp [polarisedMap]

include hv ht in
/-- **The derivative of the coordinates at the point.** -/
theorem fderiv_polarisedMap_base (u : (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)) :
    fderiv ℂ (polarisedMap v w) (t, 0) (0, u) = leftTangent (wordMap v (paramTuple t.1))
      (lagrangianTangent v t.1 u.1 + complementFrame v w t u.2) := by
  set m := wordMap v (paramTuple t.1) with hm
  have hd := (analyticAt_polarisedMap (w := w) hv ht).differentiableAt.hasFDerivAt
  have hl : HasFDerivAt (fun a : Fin (g * 3) → ℂ => polarisedMap v w (t, a, 0))
      ((leftTangent m).comp (lagrangianTangent v t.1)) 0 := by
    have h := HasFDerivAt.comp (g := fun b => wordMap v (translate (paramTuple t.1) b))
      (0 : Fin (g * 3) → ℂ)
      ((map_zero (blockEquiv g)).symm ▸ hasFDerivAt_wordMap_translate (det_paramTuple ht) :
        HasFDerivAt _ _ (blockEquiv g (0 : Fin (g * 3) → ℂ))) (blockEquiv g).hasFDerivAt
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
    simp [polarisedMap]
  have hr : HasFDerivAt (fun b : Fin (g * 3) → ℂ => polarisedMap v w (t, 0, b))
      ((leftTangent m).comp (complementFrame v w t)) 0 := by
    have h := HasFDerivAt.comp (g := translate m) (0 : Fin (g * 3) → ℂ)
      ((map_zero (complementFrame v w t)).symm ▸ hasFDerivAt_translate m :
        HasFDerivAt _ _ (complementFrame v w t (0 : Fin (g * 3) → ℂ)))
      (complementFrame v w t).hasFDerivAt
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
    simp [polarisedMap, hm]
  have hl' : HasFDerivAt (fun a : Fin (g * 3) → ℂ => polarisedMap v w (t, a, 0)) _ 0 :=
    HasFDerivAt.comp (g := polarisedMap v w) 0 hd
      ((hasFDerivAt_const t _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const 0 _)))
  have hr' : HasFDerivAt (fun b : Fin (g * 3) → ℂ => polarisedMap v w (t, 0, b)) _ 0 :=
    HasFDerivAt.comp (g := polarisedMap v w) 0 hd
      ((hasFDerivAt_const t _).prodMk ((hasFDerivAt_const 0 _).prodMk (hasFDerivAt_id _)))
  have e1 := DFunLike.congr_fun (hl'.unique hl) u.1
  have e2 := DFunLike.congr_fun (hr'.unique hr) u.2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, _root_.zero_apply,
    ContinuousLinearMap.id_apply] at e1 e2
  rw [show ((0 : PolarisationParam g), u) = (0, u.1, 0) + (0, 0, u.2) by simp, map_add, e1, e2,
    map_add]

include hv ht in
/-- **The point of every parameter is in the domain.** -/
theorem mem_polarisedDomain : (t, 0) ∈ polarisedDomain v w := by
  have ho : ∀ᶠ z in 𝓝 (t, (0 : (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ))),
      z.1 ∈ polarisationParams g :=
    continuousAt_fst.eventually ((isOpen_polarisationParams g).eventually_mem ht)
  have hq : ∀ᶠ z in 𝓝 (t, (0 : (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ))),
      ∀ j, (Matrix.of (translate (paramTuple z.1.1) (blockEquiv g z.2.1) j)).det = 1 :=
    eventually_det_translate (Continuous.continuousAt (by fun_prop)) (by simp)
      (ho.mono fun z hz => det_paramTuple hz)
  have hp : ContinuousAt (fun z : PolarisationParam g × (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ) =>
      complementFrame v w z.1 z.2.2) (t, 0) :=
    ((analyticAt_complementFrame hv ht).continuousAt.comp_of_eq continuousAt_fst rfl).clm_apply
      (continuous_snd.comp continuous_snd).continuousAt
  refine mem_interior_iff_mem_nhds.2 (Filter.inter_mem
    (analyticAt_polarisedMap hv ht).eventually_analyticAt
    (Filter.inter_mem ?_ (Filter.inter_mem ho (eventually_all.2 fun j => ?_))))
  swap
  · have hc : ContinuousAt (fun z : PolarisationParam g × (Fin (g * 3) → ℂ) ×
        (Fin (g * 3) → ℂ) => (1 - blockEquiv g z.2.1 j 0 ^ 2 -
          blockEquiv g z.2.1 j 1 * blockEquiv g z.2.1 j 2).re) (t, 0) :=
      Continuous.continuousAt (by fun_prop)
    exact hc.eventually_const_lt (by simp)
  exact eventually_mem_twistedNeighbourhood (analyticAt_polarisedMap hv ht).continuousAt
    (by rw [polarisedMap_zero]; exact wordMap_paramTuple_mem hv ht)
    (eventually_det_translate hp (by simp) (hq.mono fun z hz => det_wordMap hz))

include hv hw in
/-- The forms vanish on the slice `p = 0`. -/
theorem fibreForm_polarisedMap_slice {s : PolarisationParam g} {q : Fin (g * 3) → ℂ}
    (hz : (s, q, 0) ∈ polarisedDomain v w) (a b : Fin (g * 3) → ℂ) :
    fibreForm (polarisedMap v w) (s, q, 0) (a, 0) (b, 0) = 0 := by
  let y : (Fin (g * 3) → ℂ) → Fin g → Fin 2 → Fin 2 → ℂ := fun c =>
    translate (paramTuple s.1) (blockEquiv g c)
  have hd : DifferentiableAt ℂ (polarisedMap v w) (s, q, 0) :=
    (interior_subset hz).1.differentiableAt
  have he : (fun c : Fin (g * 3) → ℂ => wordMap v (y c)) =
      fun c => polarisedMap v w (s, c, 0) := funext fun c => by
    simp only [y, polarisedMap, map_zero, translate_zero]
  have hsl : HasFDerivAt (fun c : Fin (g * 3) → ℂ => polarisedMap v w (s, c, 0))
      ((fderiv ℂ (polarisedMap v w) (s, q, 0)).comp _) q :=
    HasFDerivAt.comp (g := polarisedMap v w) q hd.hasFDerivAt
      ((hasFDerivAt_const s q).prodMk ((hasFDerivAt_id q).prodMk (hasFDerivAt_const 0 q)))
  have hg : Continuous fun c : Fin (g * 3) → ℂ => (s, c, (0 : Fin (g * 3) → ℂ)) := by fun_prop
  have hm : ∀ᶠ c in 𝓝 q, (s, c, (0 : Fin (g * 3) → ℂ)) ∈ polarisedDomain v w :=
    hg.continuousAt.eventually ((isOpen_interior :
      IsOpen (polarisedDomain v w)).eventually_mem hz)
  have hy : ∀ᶠ c in 𝓝 q, ∀ j, (Matrix.of (y c j)).det = 1 := by
    refine hm.mono fun c hc j => ?_
    exact det_translate_of_mem_polarisedDomain (v := v) (w := w) (z := (s, c, 0)) hc j
  have hyd : DifferentiableAt ℂ y q :=
    (analyticAt_translate (y := fun _ : Fin (g * 3) → ℂ => paramTuple s.1)
      (a := fun c => blockEquiv g c) (x := q) analyticAt_const
      ((blockEquiv g).toContinuousLinearMap.analyticAt q)
      (interior_subset hz).2.2.2).differentiableAt
  have h := twistedSurfaceForm_fderiv_wordMap hv hw hyd hy a b
  rw [he, hsl.fderiv] at h
  rw [fibreForm_apply, show polarisedMap v w (s, q, 0) = wordMap v (y q) from (congrFun he q).symm]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, _root_.zero_apply,
    ContinuousLinearMap.id_apply] using h

include hv hw in
/-- **The coordinates give Darboux data**: holomorphic closed forms, vanishing on the slice
`p = 0`, over an open set. -/
theorem isDarbouxData_polarisedMap :
    IsDarbouxData (stdForm (g * 3)) (zeroMomentum (g * 3)) (polarisedDomain v w)
      (fibreForm (polarisedMap v w)) := by
  have hσ : AnalyticOnNhd ℂ (polarisedMap v w) (polarisedDomain v w) := fun z hz =>
    (interior_subset hz).1
  have hmaps : MapsTo (polarisedMap v w) (polarisedDomain v w) (twistedNeighbourhood g) :=
    fun z hz => (interior_subset hz).2.1
  exact
    { isOpen := isOpen_interior
      analyticOn := fun z hz => analyticAt_fibreForm isOpen_interior hσ hmaps hz
      idem := fun z => by simp [zeroMomentum]
      skew_const := stdForm_skew
      ker_const := fun a b ha hb => by
        rw [stdForm_apply, zeroMomentum_eq_zero.1 ha, zeroMomentum_eq_zero.1 hb]
        simp
      skew := fun z _ => fibreForm_neg _ z
      closed := fun z hz => fderiv_fibreForm_cyclic isOpen_interior hσ hmaps hz
      ker := fun ⟨s, q, p⟩ hz hp ⟨a, a'⟩ ⟨b, b'⟩ ha hb => by
        obtain rfl : p = 0 := zeroMomentum_eq_zero.1 hp
        obtain rfl : a' = 0 := zeroMomentum_eq_zero.1 ha
        obtain rfl : b' = 0 := zeroMomentum_eq_zero.1 hb
        exact fibreForm_polarisedMap_slice hv hw hz a b }

include hv hw ht in
/-- The form at the point of a parameter is the standard form. -/
theorem fibreForm_polarisedMap_base :
    fibreForm (polarisedMap v w) (t, 0) =
      (stdForm (g * 3) : _ →L[ℂ] (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ) →L[ℂ] ℂ) := by
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  rw [fibreForm_apply, fderiv_polarisedMap_base hv ht, fderiv_polarisedMap_base hv ht,
    polarisedMap_zero, ← pointForm_apply ht, pointForm_frame hv ht hw]
  rfl

/-- Where `p = 0` the coordinates take values of the words. -/
theorem polarisedMap_eq_wordMap {z : PolarisationParam g × (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)}
    (hp : z.2.2 = 0) :
    polarisedMap v w z = wordMap v (translate (paramTuple z.1.1) (blockEquiv g z.2.1)) := by
  simp [polarisedMap, hp]

end Lagrangian

end FarTopology.SkeinFloer
