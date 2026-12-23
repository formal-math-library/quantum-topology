/-
The flat brane: ℝ³ in ℂ³ with the third coordinate field and the two halves of {y₁ = y₂ = 0}.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Lemmas.Manifold.AlmostComplexShear
import Canon.Lemmas.Manifold.FlatKahlerPlane
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.OrientedBoundaryEdge
import Canon.Lemmas.Manifold.OrientedBoundaryReverse
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.Orientation.Sum
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The flat brane

The standard form of `ℂ³`, the Lagrangian `ℝ³` with the vector field `∂/∂x₃`, and the four-chain
made of the two half-spaces `{y₁ = y₂ = 0, ± y₃ ≥ 0}`.
-/

noncomputable section

open Set Module
open Manifold.FlatKahlerPlane (area area_apply)
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Flat

/-- The standard form `∑ dx_k ∧ dy_k` of `ℂ³`. -/
def form : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ k, area.compContinuousLinearMap (ContinuousLinearMap.proj k)

/-- The value of the standard form. -/
theorem form_apply (v w : Fin 3 → ℂ) :
    form ![v, w] = ∑ k, ((v k).re * (w k).im - (w k).re * (v k).im) := by
  rw [form, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine ((congrArg area (funext fun i => by fin_cases i <;> rfl)).trans
    (area_apply (v k) (w k))).trans ?_
  ring

/-- The standard form is nondegenerate. -/
theorem form_nondegenerate (v : Fin 3 → ℂ) (h : ∀ w, form ![v, w] = 0) : v = 0 := by
  funext k
  apply Complex.ext
  · simpa [form_apply, Pi.single_apply, apply_ite] using h (Pi.single k Complex.I)
  · simpa [form_apply, Pi.single_apply, apply_ite] using h (Pi.single k 1)

/-- The symplectic space `ℂ³`. -/
def symplectic : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ) where
  toFun _ := form
  contDiffWithinAt x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ) (fun _ => form) x =
        fun _ => form := by
      funext y; ext v; simp [Manifold.localTwoForm, chartAt_self_eq]; rfl
    rw [h]
    exact contDiffWithinAt_const
  closed x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ) (fun _ => form) x =
        fun _ => form := by
      funext y; ext v; simp [Manifold.localTwoForm, chartAt_self_eq]; rfl
    rw [h]
    simp only [extDerivWithin, fderivWithin_const_apply]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  nondegenerate _ v h := form_nondegenerate v h

/-- The coordinates `x₁, y₁, x₂, y₂, x₃, y₃` of `ℂ³`. -/
def frame : Basis (Fin (finrank ℝ (Fin 3 → ℂ))) ℝ (Fin 3 → ℂ) :=
  (Complex.basisOneI.smulTower (Pi.basisFun ℂ (Fin 3))).reindex <|
    ((Equiv.prodComm (Fin 2) (Fin 3)).trans finProdFinEquiv).trans <| finCongr (by
      rw [finrank_real_of_complex, Module.finrank_fin_fun])

/-- The orientation `x₁, y₁, x₂, y₂, x₃, y₃`. -/
abbrev ambient : Manifold.Orientation 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℂ) frame.orientation

theorem finrank_complex_three : finrank ℝ (Fin 3 → ℂ) = 6 := by
  rw [finrank_real_of_complex, Module.finrank_fin_fun]

/-- The vector of the frame with index `p + 2q` is `i^p` in the `q`-th coordinate. -/
theorem frame_apply (i : Fin (finrank ℝ (Fin 3 → ℂ))) :
    frame i = Pi.single (⟨(i : ℕ) / 2, by
      have h := i.2; simp only [finrank_complex_three] at h; omega⟩ : Fin 3)
        (if (i : ℕ) % 2 = 0 then (1 : ℂ) else Complex.I) := by
  have h := i.2
  simp only [finrank_complex_three] at h
  rw [frame, Basis.reindex_apply, Basis.smulTower_apply]
  funext k
  rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with h2 | h2 <;>
    simp [Complex.coe_basisOneI, finProdFinEquiv, Pi.single_apply, Fin.divNat, Fin.modNat, h2]

/-- The pairings of the frame. -/
theorem form_frame : ∀ a b : Fin 6, (a : ℕ) < b →
    form ![Pi.single (⟨(a : ℕ) / 2, by omega⟩ : Fin 3)
        (if (a : ℕ) % 2 = 0 then (1 : ℂ) else Complex.I),
      Pi.single (⟨(b : ℕ) / 2, by omega⟩ : Fin 3)
        (if (b : ℕ) % 2 = 0 then (1 : ℂ) else Complex.I)] =
      if Even (a : ℕ) ∧ (b : ℕ) = (a : ℕ) + 1 then 1 else 0 := by
  intro a b hab
  rw [form_apply]
  fin_cases a <;> fin_cases b <;> first
    | (exact absurd hab (by decide))
    | simp [Fin.sum_univ_three, Pi.single_apply]
  all_goals decide

/-- `ℝ³ ⊆ ℂ³`. -/
def real : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (EuclideanSpace.proj k)

/-- The coordinates. -/
theorem real_apply (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : real x k = (x k : ℂ) := rfl

theorem real_injective : Function.Injective real := fun x y h => by
  ext k
  exact Complex.ofReal_injective (congrFun h k)

/-- The form vanishes on `ℝ³`. -/
theorem form_real (v w : EuclideanSpace ℝ (Fin 3)) : form ![real v, real w] = 0 := by
  rw [form_apply]
  exact Finset.sum_eq_zero fun k _ => by simp [real_apply]

theorem isLagrangian : symplectic.IsLagrangianEmbedding (𝓡 3) real := by
  refine ⟨⟨(real.toLinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 real_injective)).isEmbedding, real.contMDiff, fun y => ?_⟩, ?_,
    fun y v w => ?_⟩
  · rw [mfderiv_eq_fderiv, real.fderiv]
    exact real_injective
  · rw [finrank_real_of_complex, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
  · simp only [mfderiv_eq_fderiv, real.fderiv]
    exact form_real v w

/-- The linear map `v ↦ (v₁, v₂, v₃ + i e v₀)`. -/
def halfLinear (e : ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi ![Complex.ofRealCLM.comp (EuclideanSpace.proj 1),
    Complex.ofRealCLM.comp (EuclideanSpace.proj 2),
    Complex.ofRealCLM.comp (EuclideanSpace.proj 3) +
      (EuclideanSpace.proj 0).smulRight (e * Complex.I : ℂ)]

/-- The coordinates of `halfLinear e v`. -/
theorem halfLinear_apply (e : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    halfLinear e v = ![(v 1 : ℂ), (v 2 : ℂ), (v 3 : ℂ) + (v 0 : ℂ) * ((e : ℂ) * Complex.I)] := by
  funext k
  fin_cases k <;> simp [halfLinear, Complex.real_smul]

/-- The boundary `x ↦ (0, x)`. -/
def edgeLinear : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![0, EuclideanSpace.proj 0, EuclideanSpace.proj 1,
      EuclideanSpace.proj 2])

/-- The coordinates of the boundary map. -/
theorem edgeLinear_apply (x : EuclideanSpace ℝ (Fin 3)) :
    (edgeLinear x : Fin 4 → ℝ) = ![0, x 0, x 1, x 2] := by
  funext k
  fin_cases k <;> simp [edgeLinear]

/-- The edge of the half-space. -/
def edge (x : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 4 :=
  ⟨edgeLinear x, le_of_eq (congrFun (edgeLinear_apply x) 0).symm⟩

theorem contMDiff_edge : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ edge := by
  have h2 : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ ((𝓡∂ 4).symm ∘ edgeLinear) :=
    (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 4) (n := ∞)).comp_contMDiff
      edgeLinear.contDiff.contMDiff fun x => ⟨edge x, rfl⟩
  refine h2.congr fun x => ?_
  change edge x = (𝓡∂ 4).symm ((𝓡∂ 4) (edge x))
  rw [ModelWithCorners.left_inv]

theorem mfderiv_edge (x : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) edge x v = edgeLinear v := by
  rw [((contMDiff_edge.mdifferentiable (by norm_num)) x).mfderiv]
  have h : writtenInExtChartAt (𝓡 3) (𝓡∂ 4) x edge = edgeLinear := by
    funext y
    simp [writtenInExtChartAt, chartAt_self_eq, edge]
  rw [h]
  simp
  rfl

/-- The domain of the chain: two half-spaces. -/
abbrev Chain : Type := EuclideanHalfSpace 4 ⊕ EuclideanHalfSpace 4

instance : T2Space (EuclideanHalfSpace 4) :=
  inferInstanceAs (T2Space {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 0})

/-- The chain. -/
def chainMap : Chain → (Fin 3 → ℂ) :=
  Sum.elim (fun v => halfLinear 1 v.val) (fun v => halfLinear (-1) v.val)

/-- The boundary parametrisation. -/
def boundaryParam : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3) → Chain :=
  Sum.map edge edge

theorem halfLinear_injective {e : ℝ} (he : e ≠ 0) : Function.Injective (halfLinear e) := by
  intro v w h
  rw [halfLinear_apply, halfLinear_apply] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [Complex.ext_iff, he] at h0 h1 h2
  ext k
  fin_cases k
  exacts [h2.2, h0, h1, h2.1]

theorem edge_val (x : EuclideanSpace ℝ (Fin 3)) : (edge x).val = edgeLinear x := rfl

theorem halfLinear_edge (e : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    halfLinear e (edge x).val = real x := by
  rw [halfLinear_apply, edge_val, edgeLinear_apply]
  funext k
  fin_cases k <;> simp [real_apply]

theorem chainMap_boundaryParam (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    chainMap (boundaryParam m) = real (Sum.elim id id m) := by
  rcases m with x | x <;> simp [chainMap, boundaryParam, halfLinear_edge]

/-- The projection of the half-space on its edge. -/
def edgeInv (y : EuclideanHalfSpace 4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![y.val 1, y.val 2, y.val 3]

theorem edgeInv_edge (x : EuclideanSpace ℝ (Fin 3)) : edgeInv (edge x) = x := by
  ext k
  fin_cases k <;> simp [edgeInv, edge_val, edgeLinear_apply]

theorem continuous_edge : Continuous edge :=
  Continuous.subtype_mk edgeLinear.continuous _

theorem continuous_edgeInv : Continuous edgeInv := by
  have h : ∀ i : Fin 4, Continuous fun y : EuclideanHalfSpace 4 => y.val i := fun i =>
    ((EuclideanSpace.proj i).continuous).comp continuous_subtype_val
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  refine continuous_pi fun k => ?_
  fin_cases k <;> exact h _

theorem isEmbedding_edge : Topology.IsEmbedding edge := by
  exact Function.LeftInverse.isEmbedding edgeInv_edge continuous_edgeInv continuous_edge

theorem mem_boundary_iff (y : EuclideanHalfSpace 4) :
    y ∈ (𝓡∂ 4).boundary (EuclideanHalfSpace 4) ↔ y.val 0 = 0 := by
  change (𝓡∂ 4).IsBoundaryPoint y ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

theorem range_edge : range edge = (𝓡∂ 4).boundary (EuclideanHalfSpace 4) := by
  ext y
  rw [mem_boundary_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [edge_val, edgeLinear_apply]
    rfl
  · intro h
    refine ⟨WithLp.toLp 2 ![y.val 1, y.val 2, y.val 3], Subtype.ext ?_⟩
    ext k
    fin_cases k <;> simp [edge_val, edgeLinear_apply, h]

theorem edgeLinear_injective : Function.Injective edgeLinear := fun x y h => by
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => (v : Fin 4 → ℝ)) h
  simp only [edgeLinear_apply] at h'
  ext k
  fin_cases k
  exacts [congrFun h' 1, congrFun h' 2, congrFun h' 3]

/-- The standard frame of `ℝ⁴`. -/
def frameFour : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- The orientation of a half-space for which its edge has the orientation of `ℝ³`. -/
def halfOrientation : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4) :=
  Manifold.Orientation.ofModel (𝓡∂ 4) (-(Manifold.Orientation.euclidean 4).toFun 0)

theorem finrank_three_add_one :
    finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

/-- An outward vector in front of a positive frame of the edge gives a negative frame. -/
theorem det_edge_nonpos (c : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (b : Fin 3 → EuclideanSpace ℝ (Fin 3)) (h0 : c 0 0 ≤ 0)
    (hi : ∀ i : Fin 3, c i.succ = edgeLinear (b i))
    (hb : 0 ≤ (Matrix.of fun a i : Fin 3 => b i a).det) :
    (Matrix.of fun a i : Fin 4 => c i a).det ≤ 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by
    rw [Matrix.of_apply, hi, edgeLinear_apply]; simp, add_zero]
  have hsub : (Matrix.of fun a i : Fin 4 => c i a).submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.of fun a i : Fin 3 => b i a := by
    ext a i
    rw [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.of_apply, Matrix.of_apply, hi,
      edgeLinear_apply]
    fin_cases a <;> rfl
  rw [hsub, Fin.val_zero, pow_zero, one_mul, Matrix.of_apply]
  exact mul_nonpos_of_nonpos_of_nonneg h0 hb

theorem isBoundary_edge :
    (Manifold.Orientation.euclidean 3).IsBoundary edge halfOrientation := by
  refine Manifold.Orientation.IsBoundary.of_forall_exists_basis
    (contMDiff_edge.of_le (by norm_num)) isEmbedding_edge range_edge finrank_three_add_one
    (fun x b hb => ?_) (fun h0 => absurd h0 (by rw [finrank_euclideanSpace_fin]; norm_num))
  have hbd : (𝓡∂ 4).IsBoundaryPoint (edge x) := by
    have hx : edge x ∈ (𝓡∂ 4).boundary (EuclideanHalfSpace 4) := range_edge ▸ mem_range_self x
    exact hx
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) edge x) := fun v w h =>
    edgeLinear_injective ((mfderiv_edge x v).symm.trans (h.trans (mfderiv_edge x w)))
  obtain ⟨c, hc0, hci⟩ := Manifold.exists_basis_isOutwardPointing
    ((contMDiff_edge.mdifferentiable (by norm_num)) x) BoundarylessManifold.isInteriorPoint hbd
    hinj finrank_three_add_one b
  refine ⟨c, ?_, hc0, hci⟩
  have hν := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2
  have hb' := (Manifold.orientation_eq_euclidean_iff b x).1 hb
  change c.orientation = -(Manifold.Orientation.euclidean 4).toFun 0
  have hne : ¬ c.orientation = (Manifold.Orientation.euclidean 4).toFun 0 := by
    intro h
    have hd := (Manifold.orientation_eq_euclidean_iff c 0).1 h
    let c' : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i =>
      c (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i)
    let b' : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i =>
      b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm i)
    have hi : ∀ i : Fin 3, c' i.succ = edgeLinear (b' i) := fun i => by
      have hcast : finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i.succ =
        Fin.cast finrank_three_add_one
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm i).succ := Fin.ext rfl
      exact (congrArg c hcast).trans ((hci _).trans (mfderiv_edge x _))
    have h0 : c' 0 0 ≤ 0 := by
      have e0 : finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm 0 =
          Fin.cast finrank_three_add_one 0 := Fin.ext rfl
      exact le_of_eq_of_le
        (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) (congrArg c e0)) hν.le
    exact absurd hd (not_lt.2 (det_edge_nonpos c' b' h0 hi hb'.le))
  have h := (c.orientation_ne_iff_eq_neg _).1 (Ne.symm hne)
  exact ((congrArg (fun o => -o) h).trans (neg_neg c.orientation)).symm

/-- The orientation of the chain. -/
def chainOrientation : Manifold.Orientation (𝓡∂ 4) Chain :=
  halfOrientation.sum halfOrientation

theorem contMDiff_chainMap : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ chainMap :=
  ContMDiff.sumElim ((halfLinear 1).contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 4)))
    ((halfLinear (-1)).contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 4)))

theorem contMDiff_boundaryParam : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ boundaryParam :=
  ContMDiff.sumMap contMDiff_edge contMDiff_edge

theorem isClosedEmbedding_half {e : ℝ} (he : e ≠ 0) :
    Topology.IsClosedEmbedding fun v : EuclideanHalfSpace 4 => halfLinear e v.val :=
  ((halfLinear e).toLinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 (halfLinear_injective he))).comp
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous
        ).isClosedEmbedding_subtypeVal

theorem isProperMap_chainMap : IsProperMap chainMap := by
  have h1 := (isClosedEmbedding_half (e := 1) one_ne_zero).isProperMap
  have h2 := (isClosedEmbedding_half (e := -1) (by norm_num)).isProperMap
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨h1.continuous.sumElim h2.continuous, ?_, fun y => ?_⟩
  · exact h1.isClosedMap.sumElim h2.isClosedMap
  · have h : chainMap ⁻¹' {y} =
        Sum.inl '' ((fun v : EuclideanHalfSpace 4 => halfLinear 1 v.val) ⁻¹' {y}) ∪
          Sum.inr '' ((fun v : EuclideanHalfSpace 4 => halfLinear (-1) v.val) ⁻¹' {y}) := by
      ext w
      rcases w with v | v <;> simp [chainMap]
    rw [h]
    exact ((h1.isCompact_preimage isCompact_singleton).image continuous_inl).union
      ((h2.isCompact_preimage isCompact_singleton).image continuous_inr)

theorem chainMap_notMem (w : Chain) (hw : w ∉ range boundaryParam) :
    chainMap w ∉ range real := by
  rintro ⟨x, hx⟩
  apply hw
  have key : ∀ (e : ℝ), e ≠ 0 → ∀ v : EuclideanHalfSpace 4, halfLinear e v.val = real x →
      v ∈ range edge := fun e he v h => by
    rw [range_edge, mem_boundary_iff]
    have := congrFun h 2
    rw [halfLinear_apply] at this
    simp [Complex.ext_iff, he, real_apply] at this
    exact this.2
  rcases w with v | v
  · obtain ⟨y, rfl⟩ := key 1 one_ne_zero v hx.symm
    exact ⟨Sum.inl y, rfl⟩
  · obtain ⟨y, rfl⟩ := key (-1) (by norm_num) v hx.symm
    exact ⟨Sum.inr y, rfl⟩

theorem mfderiv_boundaryParam_inl (x v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) boundaryParam (Sum.inl x) v = edgeLinear v := by
  have hb := contMDiff_boundaryParam.mdifferentiable (by norm_num) (Sum.inl x)
  have h1 := mfderiv_comp x hb (ContMDiff.inl.mdifferentiable (n := ∞) (by norm_num) x)
  have h2 := mfderiv_comp x ((ContMDiff.inl (I := 𝓡∂ 4) (n := ∞) (M := EuclideanHalfSpace 4)
    (M' := EuclideanHalfSpace 4)).mdifferentiable (by norm_num) (edge x))
    (contMDiff_edge.mdifferentiable (by norm_num) x)
  rw [mfderiv_sumInl (q := x) (p := Sum.inl x)] at h1
  rw [mfderiv_sumInl (q := edge x) (p := Sum.inl (edge x))] at h2
  exact (DFunLike.congr_fun h1 v).symm.trans ((DFunLike.congr_fun h2 v).trans (mfderiv_edge x v))

theorem mfderiv_boundaryParam_inr (x v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) boundaryParam (Sum.inr x) v = edgeLinear v := by
  have hb := contMDiff_boundaryParam.mdifferentiable (by norm_num) (Sum.inr x)
  have h1 := mfderiv_comp x hb (ContMDiff.inr.mdifferentiable (n := ∞) (by norm_num) x)
  have h2 := mfderiv_comp x ((ContMDiff.inr (I := 𝓡∂ 4) (n := ∞) (M := EuclideanHalfSpace 4)
    (M' := EuclideanHalfSpace 4)).mdifferentiable (by norm_num) (edge x))
    (contMDiff_edge.mdifferentiable (by norm_num) x)
  rw [mfderiv_sumInr (q' := x)] at h1
  rw [mfderiv_sumInr (q' := edge x)] at h2
  exact (DFunLike.congr_fun h1 v).symm.trans ((DFunLike.congr_fun h2 v).trans (mfderiv_edge x v))

/-- Oriented half-spaces bound two copies of `ℝ³`. -/
theorem isBoundary_boundaryParam_of
    {o o' : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {h h' : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4)}
    (H : o.IsBoundary edge h) (H' : o'.IsBoundary edge h') :
    (o.sum o').IsBoundary boundaryParam (h.sum h') := by
  obtain ⟨-, -, -, -, h₄, hor⟩ := H
  obtain ⟨-, -, -, -, h₄', hor'⟩ := H'
  refine ⟨contMDiff_boundaryParam.of_le (by norm_num), Function.LeftInverse.isEmbedding
      (f := Sum.map edgeInv edgeInv) (fun p => by rcases p with x | x <;> simp [boundaryParam,
        edgeInv_edge]) (continuous_edgeInv.sumMap continuous_edgeInv)
        (continuous_edge.sumMap continuous_edge),
    ?_, ?_, finrank_three_add_one, ?_⟩
  · rw [ModelWithCorners.boundary_disjointUnion, boundaryParam, ← range_edge, ← range_comp,
      ← range_comp]
    ext (y | y) <;> simp
  · rintro (x | x) v w h
    · exact edgeLinear_injective ((mfderiv_boundaryParam_inl x v).symm.trans
        (h.trans (mfderiv_boundaryParam_inl x w)))
    · exact edgeLinear_injective ((mfderiv_boundaryParam_inr x v).symm.trans
        (h.trans (mfderiv_boundaryParam_inr x w)))
  · rintro (x | x) b c hc0 hci
    · have hbd : (𝓡∂ 4).IsBoundaryPoint (edge x) := by
        have hx : edge x ∈ (𝓡∂ 4).boundary (EuclideanHalfSpace 4) :=
          range_edge ▸ mem_range_self x
        exact hx
      exact hor x b c
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
          ⟨hbd, ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2⟩)
        fun i => (hci i).trans ((mfderiv_boundaryParam_inl x _).trans (mfderiv_edge x _).symm)
    · have hbd : (𝓡∂ 4).IsBoundaryPoint (edge x) := by
        have hx : edge x ∈ (𝓡∂ 4).boundary (EuclideanHalfSpace 4) :=
          range_edge ▸ mem_range_self x
        exact hx
      exact hor' x b c
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
          ⟨hbd, ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2⟩)
        fun i => (hci i).trans ((mfderiv_boundaryParam_inr x _).trans (mfderiv_edge x _).symm)

theorem isBoundary_boundaryParam :
    ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)).IsBoundary
      boundaryParam chainOrientation :=
  isBoundary_boundaryParam_of isBoundary_edge isBoundary_edge

/-- The constant vector field `∂/∂x₃`. -/
def field : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- Multiplication by `i`. -/
def mulI : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  Complex.I • ContinuousLinearMap.id ℝ (Fin 3 → ℂ)

theorem mulI_apply (v : Fin 3 → ℂ) : mulI v = Complex.I • v := rfl

/-- The standard almost complex structure. -/
def complexStructure : ∀ x : Fin 3 → ℂ,
    TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x :=
  fun _ => mulI

theorem isAlmostComplexStructure : IsAlmostComplexStructure complexStructure where
  comp_self x := by
    ext v
    exact (smul_smul Complex.I Complex.I (show Fin 3 → ℂ from v)).trans
      (by rw [Complex.I_mul_I, neg_one_smul]; rfl)
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2 contDiffAt_const


theorem isTamed : symplectic.IsTamed complexStructure := by
  refine ⟨isAlmostComplexStructure, fun x v hv => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : Fin 3 → ℂ, u = v := ⟨v, rfl⟩
  show 0 < form ![u, Complex.I • u]
  rw [form_apply]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  refine Finset.sum_pos' (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, Complex.I_mul_im, Complex.I_mul_re]
    nlinarith [mul_self_nonneg (u i).re, mul_self_nonneg (u i).im]
  · simp only [Pi.smul_apply, smul_eq_mul, Complex.I_mul_im, Complex.I_mul_re]
    have := Complex.normSq_pos.2 hk
    rw [Complex.normSq_apply] at this
    linarith

theorem mfderiv_half (e : ℝ) (v : EuclideanHalfSpace 4) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun u : EuclideanHalfSpace 4 => halfLinear e u.val) v ν =
      halfLinear e ν := by
  have h := (halfLinear e).hasFDerivAt (x := v.val) |>.hasMFDerivAt.comp v
    ((𝓡∂ 4).hasMFDerivAt (x := v))
  exact DFunLike.congr_fun h.mfderiv ν

theorem mfderiv_chainMap_inl (v : EuclideanHalfSpace 4) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) chainMap (Sum.inl v) ν = halfLinear 1 ν := by
  have hb := contMDiff_chainMap.mdifferentiable (by norm_num) (Sum.inl v)
  have h1 := mfderiv_comp v hb (ContMDiff.inl.mdifferentiable (n := ∞) (by norm_num) v)
  rw [mfderiv_sumInl (q := v) (p := Sum.inl v)] at h1
  exact (DFunLike.congr_fun h1 ν).symm.trans (mfderiv_half 1 v ν)

theorem mfderiv_chainMap_inr (v : EuclideanHalfSpace 4) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) chainMap (Sum.inr v) ν = halfLinear (-1) ν := by
  have hb := contMDiff_chainMap.mdifferentiable (by norm_num) (Sum.inr v)
  have h1 := mfderiv_comp v hb (ContMDiff.inr.mdifferentiable (n := ∞) (by norm_num) v)
  rw [mfderiv_sumInr (q' := v)] at h1
  exact (DFunLike.congr_fun h1 ν).symm.trans (mfderiv_half (-1) v ν)

/-- An inward vector goes to a multiple of `i ∂/∂x₃` of the sign of the half, up to a real vector. -/
theorem neg_halfLinear (e : ℝ) (ν : EuclideanSpace ℝ (Fin 4)) :
    -halfLinear e ν = (e * -ν 0) • mulI (real field) +
      real (WithLp.toLp 2 ![-ν 1, -ν 2, -ν 3]) := by
  funext k
  rw [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, halfLinear_apply, mulI_apply, Pi.smul_apply,
    real_apply, real_apply]
  fin_cases k <;> simp [field, Complex.real_smul, Complex.ext_iff, mul_comm]

/-- On the two halves an inward vector goes to a positive, resp. negative, multiple of
`i ∂/∂x₃` up to a real vector. -/
theorem exists_inward (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin 4))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (boundaryParam m) ν) :
    ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin 3)), 0 < r ∧
      -(show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) chainMap (boundaryParam m) ν) =
        (Sum.elim (fun _ => 1) (fun _ => -1) m * r) • mulI
          (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (Sum.elim id id m) field) +
        (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (Sum.elim id id m) w) := by
  have hν0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  have hd : ∀ (x u : EuclideanSpace ℝ (Fin 3)),
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real x u = real u := fun x u => by
    rw [mfderiv_eq_fderiv, real.fderiv]
    rfl
  refine ⟨-ν 0, WithLp.toLp 2 ![-ν 1, -ν 2, -ν 3], neg_pos.2 hν0, ?_⟩
  rcases m with x | x
  · exact ((congrArg Neg.neg (mfderiv_chainMap_inl (edge x) ν)).trans (neg_halfLinear 1 ν)).trans
      (congrArg₂ (fun p q => (1 * -ν 0) • mulI p + q) (hd x field).symm (hd x _).symm)
  · exact ((congrArg Neg.neg (mfderiv_chainMap_inr (edge x) ν)).trans
      (neg_halfLinear (-1) ν)).trans
      (congrArg₂ (fun p q => (-1 * -ν 0) • mulI p + q) (hd x field).symm (hd x _).symm)

theorem contMDiff_field : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (⟨p.2, field⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  have h : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p.2
        ⟨q.2, field⟩).2) = fun _ => field := by
    funext q
    simp
  rw [h]
  exact contMDiffAt_const

theorem field_ne_zero : field ≠ 0 := fun h =>
  one_ne_zero ((by simp [field] : field 2 = 1).symm.trans
    (congrFun (congrArg WithLp.ofLp h) 2))

theorem isClosedEmbedding_track :
    Topology.IsClosedEmbedding fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (p.1, real p.2) :=
  Topology.IsClosedEmbedding.id.prodMap
    (real.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 real_injective))

/-- In a basis not all pairings vanish. -/
theorem exists_pairing_ne_zero (b : Basis (Fin (finrank ℝ (Fin 3 → ℂ))) ℝ (Fin 3 → ℂ)) :
    ∃ i j : Fin (finrank ℝ (Fin 3 → ℂ)), (i : ℕ) < (j : ℕ) ∧ form ![b i, b j] ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have h0 : ∀ i j, form ![b i, b j] = 0 := fun i j => by
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
    · exact hne i j h
    · rw [Fin.ext h]
      exact form.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl Fin.zero_ne_one
    · have := hne j i h
      rw [form_apply] at this ⊢
      simp only [Finset.sum_sub_distrib] at this ⊢
      linarith
  refine b.ne_zero ⟨0, by rw [finrank_complex_three]; norm_num⟩ (form_nondegenerate _ fun w => ?_)
  rw [← b.sum_repr w, form_apply]
  have e : ∀ i v, (form ![b i, v]) = ∑ k, ((b i k).re * (v k).im - (v k).re * (b i k).im) :=
    fun i v => form_apply _ _
  simp only [Finset.sum_apply, Pi.smul_apply, Complex.re_sum, Complex.im_sum, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := (e ⟨0, by rw [finrank_complex_three]; norm_num⟩ (b j)).symm.trans (h0 _ j)
  rw [← mul_zero (b.repr w j), ← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The Euclidean metric of `ℝ³`. -/
def metric : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x :=
  { riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3)) with
    contMDiff := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).contMDiff.of_le le_top }

/-- Against `i ∂/∂x₃` the form reads off the third real part. -/
theorem form_mulI_field (p : Fin 3 → ℂ) : form ![p, mulI (real field)] = (p 2).re := by
  simp [form_apply, mulI_apply, real_apply, field, Fin.sum_univ_three]

/-- Against `J ξ` the form is the inner product with `ξ`. -/
theorem form_dual (w : EuclideanSpace ℝ (Fin 3)) :
    form ![real w, mulI (real field)] = inner ℝ field w := by
  rw [form_mulI_field]
  simp [real_apply, field, EuclideanSpace.inner_single_left]

/-- The rays of the flat brane are dual to the vector field for the Euclidean metric. -/
theorem symplectic_dual (m : EuclideanSpace ℝ (Fin 3)) (w : TangentSpace (𝓡 3) m) :
    symplectic.toFun (real m) ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real m w,
      complexStructure (real m) (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real m field)] =
      metric.inner m field w := by
  simp only [mfderiv_eq_fderiv, real.fderiv]
  exact form_dual w

end SkeinsOnBranes.Flat
