/-
The complex vector bundle with connection given by a Hermitian line bundle with connection forms.
-/
import Canon.Lemmas.Manifold.ChernWeil.ComplexClass
import Canon.Lemmas.Manifold.ChernWeil.OneForm
import Canon.Lemmas.Manifold.HermitianLineConnection.Curvature
import Canon.Lemmas.Manifold.LeviCivitaSmooth

/-!
# A Hermitian line bundle as a complex vector bundle with connection

A `Manifold.HermitianLineConnection` consists of lines with unit frames over the sets of an open
cover, and of a real one-form for each frame.  The scalar products of the frames are the coordinate
changes of a vector bundle, and the forms give a connection on it.

* `Manifold.HermitianLineConnection.core`: the vector bundle.
* `Manifold.HermitianLineConnection.connection`: the connection.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.HermitianLineConnection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (B : HermitianLineConnection I M)

/-- The transition function from the frame `i` to the frame `j`. -/
def transition (i j : B.Index) (x : M) : ℂ := inner ℂ (B.frame j x) (B.frame i x)

variable {B}

/-- A frame is a multiple of another frame. -/
theorem frame_eq_transition_smul {i j : B.Index} {x : M} (hj : x ∈ B.domain j) :
    B.frame i x = B.transition i j x • B.frame j x := by
  have h0 : B.frame j x ≠ 0 := fun h => by simpa [h] using B.norm_frame j x hj
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (B.frame j x) h0).1 (B.finrank_line x)
    (B.frame i x)
  rw [transition, ← ha, inner_smul_right, inner_self_eq_norm_sq_to_K, B.norm_frame j x hj]
  simp

/-- The transition from a frame to itself is the identity. -/
theorem transition_self {i : B.Index} {x : M} (hi : x ∈ B.domain i) : B.transition i i x = 1 := by
  rw [transition, inner_self_eq_norm_sq_to_K, B.norm_frame i x hi]
  simp

/-- The transition functions form a cocycle. -/
theorem transition_mul {i j k : B.Index} {x : M} (hj : x ∈ B.domain j) :
    B.transition j k x * B.transition i j x = B.transition i k x := by
  conv_rhs => rw [transition, frame_eq_transition_smul (i := i) hj, inner_smul_right]
  exact mul_comm _ _

variable (B)

/-- The line bundle, by its coordinate changes. -/
def core : VectorBundleCore ℝ M ℂ B.Index where
  baseSet := B.domain
  isOpen_baseSet := B.isOpen_domain
  indexAt x := (B.exists_mem_domain x).choose
  mem_baseSet_at x := (B.exists_mem_domain x).choose_spec
  coordChange i j x := ContinuousLinearMap.mul ℝ ℂ (B.transition i j x)
  coordChange_self i x hx v := by simp [transition_self hx]
  continuousOn_coordChange i j := (ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn
    ((B.contMDiffOn_transition j i).continuousOn.mono (inter_comm _ _).subset)
  coordChange_comp i j k x hx v := by
    simp [← transition_mul (i := i) (k := k) hx.1.2, mul_assoc]

/-- The coordinate changes are smooth. -/
instance isContMDiff_core : B.core.IsContMDiff I ∞ :=
  ⟨fun i j => (ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn
    ((B.contMDiffOn_transition j i).mono (inter_comm _ _).subset)⟩

/-- The fibres are complex vector spaces. -/
instance (x : M) : Module ℂ (B.core.Fiber x) := inferInstanceAs (Module ℂ ℂ)

/-- The addition in the fibres is continuous. -/
instance (x : M) : IsTopologicalAddGroup (B.core.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup ℂ)

/-- The multiplication with complex numbers is continuous. -/
instance (x : M) : ContinuousSMul ℂ (B.core.Fiber x) := inferInstanceAs (ContinuousSMul ℂ ℂ)

/-- The multiplication with real numbers is continuous. -/
instance (x : M) : ContinuousSMul ℝ (B.core.Fiber x) := inferInstanceAs (ContinuousSMul ℝ ℂ)

/-- The real and the complex multiplication agree. -/
instance (x : M) : IsScalarTower ℝ ℂ (B.core.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ ℂ)

/-- The trivialisations are complex linear. -/
instance isLinear_localTriv (i : B.Index) : (B.core.localTriv i).IsLinear ℂ :=
  ⟨fun x _ => ⟨(ContinuousLinearMap.mul ℂ ℂ (B.transition (B.core.indexAt x) i x)).map_add,
    (ContinuousLinearMap.mul ℂ ℂ (B.transition (B.core.indexAt x) i x)).map_smul⟩⟩

/-- The bundle is a complex vector bundle. -/
instance vectorBundle_core : VectorBundle ℂ ℂ B.core.Fiber where
  trivialization_linear' := by
    rintro _ ⟨i, rfl⟩
    exact B.isLinear_localTriv i
  continuousOn_coordChange' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    refine ((ContinuousLinearMap.mul ℂ ℂ).continuous.comp_continuousOn
      ((B.contMDiffOn_transition j i).continuousOn.mono (inter_comm _ _).subset)).congr
        fun x hx => ContinuousLinearMap.ext fun v => ?_
    exact (Trivialization.coordChangeL_apply (R := ℂ) (B.core.localTriv i) (B.core.localTriv j)
      hx v).trans ((Trivialization.coordChangeL_apply (R := ℝ) (B.core.localTriv i)
        (B.core.localTriv j) hx v).symm.trans (B.core.localTriv_coordChange_eq i j hx v))

/-- The trivialisations belong to the atlas. -/
instance memTrivializationAtlas_localTriv (i : B.Index) :
    MemTrivializationAtlas (B.core.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

variable {B} {i j : B.Index} {σ σ' : (x : M) → B.core.Fiber x} {x : M}

omit [IsManifold I ∞ M] in
/-- The derivative of a product of complex functions. -/
theorem mvfderiv_mul_complex {f g : M → ℂ} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (v : TangentSpace I x) :
    mvfderiv I (f * g) x v = f x * mvfderiv I g x v + g x * mvfderiv I f x v :=
  congrArg (fun L => L v) (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv

variable (i σ) in
/-- The coordinate of a section in a frame. -/
def coordinate (x : M) : ℂ := (B.core.localTriv i ⟨x, σ x⟩).2

/-- At a point the fibre is the line of the frame that belongs to the point. -/
theorem coordinate_indexAt : coordinate (B.core.indexAt x) σ x = σ x :=
  congrArg Prod.snd (B.core.localTrivAt_apply_mk x (σ x))

/-- The change of the frame. -/
theorem coordinate_eq (hi : x ∈ B.domain i) :
    coordinate j σ x = B.transition i j x * coordinate i σ x := by
  change B.transition _ j x * (show ℂ from σ x) =
    B.transition i j x * (B.transition _ i x * (show ℂ from σ x))
  rw [← mul_assoc, transition_mul hi]

/-- The coordinate is differentiable where the section is. -/
theorem mdifferentiableAt_coordinate
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ)) (fun y => TotalSpace.mk' ℂ y (σ y)) x)
    (hi : x ∈ B.domain i) : MDifferentiableAt I 𝓘(ℝ, ℂ) (coordinate i σ) x :=
  ((B.core.localTriv i).mdifferentiableAt_section_iff I σ hi).1 hσ

variable (i x) in
/-- The connection form of a frame at a point, as a complex linear form. -/
def linearForm : TangentSpace I x →L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).comp
    ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm (B.form i x))

/-- The values of the connection form. -/
theorem linearForm_apply (v : TangentSpace I x) :
    linearForm i x v = Complex.I * (B.form i x ![v] : ℝ) := by
  have h : (fun _ : Fin 1 => v) = ![v] := funext fun i => by fin_cases i; rfl
  change Complex.I * (B.form i x (fun _ => v) : ℝ) = _
  rw [h]

variable (i σ x) in
/-- The covariant derivative in a frame. -/
def localDeriv : TangentSpace I x →L[ℝ] ℂ :=
  mvfderiv I (coordinate i σ) x + coordinate i σ x • linearForm i x

/-- The value of the covariant derivative in a frame. -/
theorem localDeriv_apply (v : TangentSpace I x) : localDeriv i σ x v =
    mvfderiv I (coordinate i σ) x v + coordinate i σ x * linearForm i x v :=
  rfl

/-- The derivative of a transition function. -/
theorem mvfderiv_transition (hi : x ∈ B.domain i) (hj : x ∈ B.domain j) (v : TangentSpace I x) :
    mvfderiv I (B.transition i j) x v =
      (linearForm i x v - linearForm j x v) * B.transition i j x := by
  refine (B.mfderiv_transition j i x ⟨hj, hi⟩ v).trans ?_
  rw [linearForm_apply, linearForm_apply, transition, ← mul_sub, Complex.ofReal_sub]

/-- The covariant derivatives in two frames agree. -/
theorem localDeriv_eq
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ)) (fun y => TotalSpace.mk' ℂ y (σ y)) x)
    (hi : x ∈ B.domain i) (hj : x ∈ B.domain j) (v : TangentSpace I x) :
    localDeriv j σ x v = B.transition i j x * localDeriv i σ x v := by
  have h1 : coordinate j σ =ᶠ[𝓝 x] B.transition i j * coordinate i σ := by
    filter_upwards [(B.isOpen_domain i).mem_nhds hi] with y hy using coordinate_eq hy
  have h2 : mvfderiv I (coordinate j σ) x = mvfderiv I (B.transition i j * coordinate i σ) x :=
    h1.mfderiv_eq
  have h3 : MDifferentiableAt I 𝓘(ℝ, ℂ) (B.transition i j) x :=
    ((B.contMDiffOn_transition j i).contMDiffAt (((B.isOpen_domain j).inter
      (B.isOpen_domain i)).mem_nhds ⟨hj, hi⟩)).mdifferentiableAt (by simp)
  rw [localDeriv_apply, localDeriv_apply, h2,
    mvfderiv_mul_complex h3 (mdifferentiableAt_coordinate hσ hi), mvfderiv_transition hi hj,
    coordinate_eq (j := j) hi]
  generalize mvfderiv I (coordinate i σ) x v = a
  generalize linearForm i x v = b
  generalize linearForm j x v = c
  generalize coordinate i σ x = d
  ring

/-- The coordinate of a sum. -/
theorem coordinate_add : coordinate i (σ + σ') = coordinate i σ + coordinate i σ' :=
  funext fun x => (ContinuousLinearMap.mul ℂ ℂ (B.transition (B.core.indexAt x) i x)).map_add _ _

/-- The coordinate of a product with a function. -/
theorem coordinate_smul (f : M → ℂ) : coordinate i (f • σ) = f * coordinate i σ :=
  funext fun x =>
    (ContinuousLinearMap.mul ℂ ℂ (B.transition (B.core.indexAt x) i x)).map_smul (f x) (σ x)

/-- The Leibniz rule in a frame. -/
theorem localDeriv_smul {f : M → ℂ} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ)) (fun y => TotalSpace.mk' ℂ y (σ y)) x)
    (hi : x ∈ B.domain i) (v : TangentSpace I x) : localDeriv i (f • σ) x v =
      f x * localDeriv i σ x v + mvfderiv I f x v * coordinate i σ x := by
  rw [localDeriv_apply, localDeriv_apply, coordinate_smul,
    mvfderiv_mul_complex hf (mdifferentiableAt_coordinate hσ hi), Pi.mul_apply]
  ring

variable (B)

/-- The covariant derivative. -/
def covDeriv (σ : (x : M) → B.core.Fiber x) (x : M) : TangentSpace I x →L[ℝ] B.core.Fiber x :=
  localDeriv (B.core.indexAt x) σ x

variable {B}

/-- The Leibniz rule for complex functions. -/
theorem covDeriv_smul {f : M → ℂ} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ)) (fun y => TotalSpace.mk' ℂ y (σ y)) x) :
    B.covDeriv (f • σ) x = f x • B.covDeriv σ x + (mvfderiv I f x).smulRight (σ x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine (localDeriv_smul hf hσ (B.core.mem_baseSet_at x) v).trans ?_
  rw [coordinate_indexAt]
  rfl

/-- The covariant derivative is one. -/
theorem isCovariantDerivativeOn_covDeriv :
    IsCovariantDerivativeOn ℂ (I := I) (V := B.core.Fiber) B.covDeriv univ where
  add {σ σ' x} hσ hσ' _ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hx := B.core.mem_baseSet_at x
    have h := mvfderiv_add (mdifferentiableAt_coordinate hσ hx)
      (mdifferentiableAt_coordinate hσ' hx)
    have h2 : localDeriv (B.core.indexAt x) (σ + σ') x v =
        localDeriv (B.core.indexAt x) σ x v + localDeriv (B.core.indexAt x) σ' x v := by
      rw [localDeriv_apply, localDeriv_apply, localDeriv_apply, coordinate_add, h, Pi.add_apply,
        _root_.add_apply]
      ring
    exact h2
  leibniz {σ g x} hσ hg _ := by
    have hf := Complex.ofRealCLM.hasMFDerivAt.comp x hg.hasMFDerivAt
    have h1 : (fun y => (g y : ℂ)) • σ = g • σ := funext fun y => algebraMap_smul ℂ (g y) (σ y)
    have h := covDeriv_smul (f := fun y => (g y : ℂ)) hf.mdifferentiableAt hσ
    rw [h1] at h
    rw [h]
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : mvfderiv I (fun y => (g y : ℂ)) x v = (mvfderiv I g x v : ℂ) :=
      congrArg (fun L => L v) hf.mfderiv
    rw [_root_.add_apply, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, h2]
    exact congrArg₂ (· + ·) (algebraMap_smul ℂ (g x) (B.covDeriv σ x v))
      (algebraMap_smul ℂ (mvfderiv I g x v) (σ x))

/-- The covariant derivatives of a smooth section are smooth. -/
theorem contMDiffAt_localDeriv [I.Boundaryless]
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun y => TotalSpace.mk' ℂ y (σ y)) (hi : x ∈ B.domain i)
    {X : (y : M) → TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => localDeriv i σ y (X y)) x := by
  have h1 : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (coordinate i σ) (B.domain i) := fun y hy =>
    (((B.core.localTriv i).contMDiffAt_section_iff hy).1 (hσ y)).contMDiffWithinAt
  have h2 := contMDiffAt_mfderiv_section (B.isOpen_domain i) hi h1 hX
  have h3 := contMDiffAt_form_section (B.isOpen_domain i) hi (B.contDiffOn_form i x) hX
  have h4 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => linearForm i y (X y)) x := by
    simp only [linearForm_apply]
    exact ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
      Complex.ofRealCLM).contMDiff.contMDiffAt.comp x h3
  exact h2.add (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x
    (h1.contMDiffAt ((B.isOpen_domain i).mem_nhds hi))).clm_apply h4)

variable (B) in
/-- **A unitary connection given by forms is a connection on the bundle.** -/
def connection [I.Boundaryless] [FiniteDimensional ℝ E] :
    ComplexVectorBundle.Connection I ℂ B.core.Fiber where
  toFun := B.covDeriv
  isCovariantDerivativeOnUniv := isCovariantDerivativeOn_covDeriv
  leibniz_complex hσ hf := covDeriv_smul hf hσ
  contMDiff := ⟨⟨fun {σ} hσ => contMDiffOn_univ.2 fun x₀ => by
    refine ChernWeil.contMDiffAt_hom_of_chartField fun v => ?_
    have hi := B.core.mem_baseSet_at x₀
    have hX := (ChernWeil.contMDiffOn_chartField x₀ v).contMDiffAt
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source (I := I) x₀))
    refine ((B.core.localTriv (B.core.indexAt x₀)).contMDiffAt_section_iff hi).2
      ((contMDiffAt_localDeriv (contMDiffOn_univ.1 hσ) hi hX).congr_of_eventuallyEq ?_)
    filter_upwards [(B.isOpen_domain _).mem_nhds hi] with y hy
    exact (localDeriv_eq ((contMDiffOn_univ.1 hσ y).mdifferentiableAt (by simp))
      (B.core.mem_baseSet_at y) hy _).symm⟩⟩

end Manifold.HermitianLineConnection
