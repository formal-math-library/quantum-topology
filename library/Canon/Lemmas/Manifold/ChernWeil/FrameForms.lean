/-
The connection with given forms in the frames of a vector bundle.
-/
import Canon.Lemmas.Manifold.ChernWeil.CurvatureTensor
import Canon.Lemmas.Manifold.ChernWeil.OneForm
import Canon.Lemmas.Manifold.DerivativeSection

/-!
# Connections given by their forms in frames

A vector bundle that is given by its coordinate changes has a frame over each set of an open cover.
One-forms with values in the endomorphisms of the fibre, which the coordinate changes carry to each
other, give a connection on it.

## Main definitions

* `ChernWeil.FrameForms`: the forms.
* `ChernWeil.FrameForms.connection`: the connection.

## Main results

* `ChernWeil.FrameForms.coordinate_of_isCurvature`: its curvature in a frame.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}

/-- A one-form with values in a normed space is smooth on smooth fields if it is so on the fields
with constant coordinates in a chart. -/
theorem contMDiffAt_apply_of_chartField [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {θ : (x : B) → TangentSpace I x →L[ℝ] G} {x : B}
    (h : ∀ v : E, ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y => θ y (chartField I x v y)) x)
    {X : (y : B) → TangentSpace I y} (hX : CMDiffAt ∞ (T% X) x) :
    ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y => θ y (X y)) x := by
  let e := finBasis ℝ E
  have h1 : ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y => ∑ k, e.repr (tangentCoordChange I y x y (X y)) k •
      θ y (chartField I x (e k) y)) x :=
    contMDiffAt_finsetSum fun k _ => ((e.coord k).toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      ((contMDiffAt_section x).1 hX)).smul (h (e k))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds
    (mem_extChartAt_source x)] with y hy
  have h2 : X y = chartField I x (tangentCoordChange I y x y (X y)) y :=
    ((tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source (I := I) y, hy⟩, mem_extChartAt_source y⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source y))).symm
  let L : E →L[ℝ] G := θ y
  conv_lhs => rw [h2, ← e.sum_repr (tangentCoordChange I y x y (X y)), chartField, map_sum]
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun k _ =>
    (congrArg L (map_smul _ _ _)).trans (L.map_smul _ _))

/-- The forms of a connection in the frames of a vector bundle. -/
structure FrameForms (I : ModelWithCorners ℝ E H) [IsManifold I ∞ B]
    (Z : VectorBundleCore ℝ B F ι) where
  /-- The forms. -/
  form : ι → (x : B) → TangentSpace I x →L[ℝ] F →L[ℝ] F
  /-- They are smooth. -/
  contMDiffAt_form : ∀ i, ∀ x ∈ Z.baseSet i, ∀ v : E,
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F) ∞ (fun y => form i y (chartField I x v y)) x
  /-- The coordinate changes carry them to each other. -/
  form_coordChange : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ (v : TangentSpace I x) (z : F),
    form j x v (Z.coordChange i j x z) =
      Z.coordChange i j x (form i x v z) - mvfderiv I (Z.coordChange i j) x v z

/-- The addition in the fibres is continuous. -/
instance (Z : VectorBundleCore ℝ B F ι) (x : B) : IsTopologicalAddGroup (Z.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup F)

/-- The multiplication with real numbers is continuous. -/
instance (Z : VectorBundleCore ℝ B F ι) (x : B) : ContinuousSMul ℝ (Z.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ F)

namespace FrameForms

variable {Z : VectorBundleCore ℝ B F ι} {i j : ι} {x : B} {σ σ' : (x : B) → Z.Fiber x}

section Coordinate

variable (i σ) in
/-- The coordinates of a section in a frame. -/
def coordinate (x : B) : F := (Z.localTriv i ⟨x, σ x⟩).2

theorem coordinate_indexAt : coordinate (Z.indexAt x) σ x = σ x :=
  congrArg Prod.snd (Z.localTrivAt_apply_mk x (σ x))

/-- The change of the frame. -/
theorem coordinate_eq (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) :
    coordinate j σ x = Z.coordChange i j x (coordinate i σ x) :=
  (Z.coordChange_comp _ i j x ⟨⟨Z.mem_baseSet_at x, hi⟩, hj⟩ (σ x)).symm

theorem coordinate_add : coordinate i (σ + σ') = coordinate i σ + coordinate i σ' :=
  funext fun x => (Z.coordChange (Z.indexAt x) i x).map_add _ _

theorem coordinate_smul (f : B → ℝ) : coordinate i (f • σ) = f • coordinate i σ :=
  funext fun x => (Z.coordChange (Z.indexAt x) i x).map_smul (f x) (σ x)

omit [IsManifold I ∞ B] in
/-- The coordinates of a differentiable section are differentiable. -/
theorem mdifferentiableAt_coordinate [Z.IsContMDiff I ∞]
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (σ y)) x)
    (hi : x ∈ Z.baseSet i) : MDifferentiableAt I 𝓘(ℝ, F) (coordinate i σ) x :=
  have : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  ((Z.localTriv i).mdifferentiableAt_section_iff I σ hi).1 hσ

end Coordinate

variable (A : FrameForms I Z)

/-- The covariant derivative in a frame. -/
def localDeriv (i : ι) (σ : (x : B) → Z.Fiber x) (x : B) : TangentSpace I x →L[ℝ] F :=
  mvfderiv I (coordinate i σ) x +
    (ContinuousLinearMap.apply ℝ F (coordinate i σ x)).comp (A.form i x)

theorem localDeriv_apply (v : TangentSpace I x) : A.localDeriv i σ x v =
    mvfderiv I (coordinate i σ) x v + A.form i x v (coordinate i σ x) :=
  rfl

omit [IsManifold I ∞ B] in
/-- The derivative of a function with values in the linear maps applied to a function. -/
theorem mvfderiv_clm_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : B → F →L[ℝ] G} {f : B → F} (hh : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] G) h x)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (v : TangentSpace I x) :
    mvfderiv I (fun y => h y (f y)) x v = mvfderiv I h x v (f x) + h x (mvfderiv I f x v) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, G) (fun y => h y (f y)) x _ :=
    ⟨hh.continuousAt.clm_apply hf.continuousAt,
      hh.hasMFDerivAt.2.clm_apply hf.hasMFDerivAt.2⟩
  refine (congrArg (fun L => L v) h1.mfderiv).trans ((add_comm _ _).trans ?_)
  have h2 := extChartAt_to_inv (I := I) x
  exact congrArg₂ (fun a b => mvfderiv I h x v (f a) + h b (mvfderiv I f x v)) h2 h2

variable [Z.IsContMDiff I ∞]

/-- The covariant derivatives in two frames agree. -/
theorem localDeriv_eq
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (σ y)) x)
    (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) (v : TangentSpace I x) :
    A.localDeriv j σ x v = Z.coordChange i j x (A.localDeriv i σ x v) := by
  have h1 : coordinate j σ =ᶠ[𝓝 x] fun y => Z.coordChange i j y (coordinate i σ y) := by
    filter_upwards [(Z.isOpen_baseSet i).mem_nhds hi, (Z.isOpen_baseSet j).mem_nhds hj]
      with y hy hy' using coordinate_eq hy hy'
  have h2 : mvfderiv I (coordinate j σ) x =
      mvfderiv I (fun y => Z.coordChange i j y (coordinate i σ y)) x := h1.mfderiv_eq
  have h3 : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) (Z.coordChange i j) x :=
    ((Z.contMDiffOn_coordChange I i j).contMDiffAt (((Z.isOpen_baseSet i).inter
      (Z.isOpen_baseSet j)).mem_nhds ⟨hi, hj⟩)).mdifferentiableAt (n := ∞) (by simp)
  rw [localDeriv_apply, localDeriv_apply, h2, mvfderiv_clm_apply h3
    (mdifferentiableAt_coordinate hσ hi), coordinate_eq hi hj, A.form_coordChange i j x ⟨hi, hj⟩,
    map_add]
  abel

/-- The covariant derivative. -/
def covDeriv (σ : (x : B) → Z.Fiber x) (x : B) : TangentSpace I x →L[ℝ] Z.Fiber x :=
  A.localDeriv (Z.indexAt x) σ x

/-- The covariant derivative is one. -/
theorem isCovariantDerivativeOn_covDeriv :
    IsCovariantDerivativeOn F (I := I) (V := Z.Fiber) A.covDeriv univ where
  add {σ σ' x} hσ hσ' _ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hx := Z.mem_baseSet_at x
    have h := mvfderiv_add (mdifferentiableAt_coordinate hσ hx)
      (mdifferentiableAt_coordinate hσ' hx)
    have h2 : A.localDeriv (Z.indexAt x) (σ + σ') x v =
        A.localDeriv (Z.indexAt x) σ x v + A.localDeriv (Z.indexAt x) σ' x v := by
      rw [localDeriv_apply, localDeriv_apply, localDeriv_apply, coordinate_add, h, Pi.add_apply,
        _root_.add_apply, map_add]
      abel
    exact h2
  leibniz {σ g x} hσ hg _ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hx := Z.mem_baseSet_at x
    have h := mvfderiv_smul hg (mdifferentiableAt_coordinate hσ hx)
    have h2 : A.localDeriv (Z.indexAt x) (g • σ) x v =
        g x • A.localDeriv (Z.indexAt x) σ x v +
          mvfderiv I g x v • coordinate (Z.indexAt x) σ x := by
      rw [localDeriv_apply, localDeriv_apply, coordinate_smul, h, Pi.smul_apply', map_smul,
        smul_add]
      exact add_right_comm _ _ _
    rw [coordinate_indexAt] at h2
    exact h2

variable [FiniteDimensional ℝ E]

omit [Z.IsContMDiff I ∞] in
/-- The values of the forms on smooth fields are smooth. -/
theorem contMDiffAt_form_apply (hi : x ∈ Z.baseSet i) {X : (y : B) → TangentSpace I y}
    (hX : CMDiffAt ∞ (T% X) x) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F) ∞ (fun y => A.form i y (X y)) x :=
  contMDiffAt_apply_of_chartField (A.contMDiffAt_form i x hi) hX

/-- The covariant derivatives of a smooth section along a smooth field are smooth. -/
theorem contMDiffAt_localDeriv {U : Set B} (hU : IsOpen U)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (σ y)) U) (hx : x ∈ U)
    (hi : x ∈ Z.baseSet i) {X : (y : B) → TangentSpace I y} (hX : CMDiffAt ∞ (T% X) x) :
    ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y => A.localDeriv i σ y (X y)) x := by
  have : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hO := hU.inter (Z.isOpen_baseSet i)
  have h1 : ContMDiffOn I 𝓘(ℝ, F) ∞ (coordinate i σ) (U ∩ Z.baseSet i) := fun y hy =>
    (((Z.localTriv i).contMDiffAt_section_iff hy.2).1
      (hσ.contMDiffAt (hU.mem_nhds hy.1))).contMDiffWithinAt
  exact (Manifold.contMDiffAt_mfderiv_section hO ⟨hx, hi⟩ h1 hX).add
    ((A.contMDiffAt_form_apply hi hX).clm_apply (h1.contMDiffAt (hO.mem_nhds ⟨hx, hi⟩)))

/-- **Forms in the frames of a bundle give a connection.** -/
def connection : CovariantDerivative I F Z.Fiber where
  toFun := A.covDeriv
  isCovariantDerivativeOnUniv := A.isCovariantDerivativeOn_covDeriv

omit [FiniteDimensional ℝ E] in
/-- The connection in a frame. -/
theorem coordinate_connection
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (σ y)) x)
    (hi : x ∈ Z.baseSet i) (v : TangentSpace I x) :
    Z.coordChange (Z.indexAt x) i x (A.connection σ x v) = A.localDeriv i σ x v :=
  (A.localDeriv_eq hσ (Z.mem_baseSet_at x) hi v).symm

/-- **The connection is smooth.** -/
theorem contMDiff_connection :
    CovariantDerivative.ContMDiffCovariantDerivative A.connection ∞ :=
  ⟨⟨fun {σ} hσ => contMDiffOn_univ.2 fun x₀ => by
    refine contMDiffAt_hom_of_chartField fun v => ?_
    have hi := Z.mem_baseSet_at x₀
    have : MemTrivializationAtlas (Z.localTriv (Z.indexAt x₀)) := ⟨⟨_, rfl⟩⟩
    have hX := (contMDiffOn_chartField x₀ v).contMDiffAt
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source (I := I) x₀))
    refine ((Z.localTriv (Z.indexAt x₀)).contMDiffAt_section_iff hi).2
      ((A.contMDiffAt_localDeriv isOpen_univ hσ (mem_univ _) hi hX).congr_of_eventuallyEq ?_)
    filter_upwards [(Z.isOpen_baseSet _).mem_nhds hi] with y hy
    exact A.coordinate_connection ((contMDiffOn_univ.1 hσ y).mdifferentiableAt (by simp)) hy _⟩⟩

section Curvature

variable (i) in
/-- The section with constant coordinates in a frame. -/
def constantSection (z : F) (x : B) : Z.Fiber x := Z.coordChange i (Z.indexAt x) x z

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H B] in
theorem coordinate_constantSection (hi : x ∈ Z.baseSet i) (z : F) :
    coordinate i (constantSection (Z := Z) i z) x = z :=
  (Z.coordChange_comp i _ i x ⟨⟨hi, Z.mem_baseSet_at x⟩, hi⟩ z).trans (Z.coordChange_self i x hi z)

omit [IsManifold I ∞ B] [FiniteDimensional ℝ E] in
theorem contMDiffOn_constantSection (z : F) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (constantSection (Z := Z) i z y)) (Z.baseSet i) := by
  have : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  refine (Z.localTriv i).contMDiffOn_section_baseSet_iff.2
    ((contMDiffOn_const (c := z)).congr fun x hx => ?_)
  exact coordinate_constantSection hx z

omit [Z.IsContMDiff I ∞] [FiniteDimensional ℝ E] in
/-- The covariant derivative of a section with constant coordinates. -/
theorem localDeriv_constantSection (hi : x ∈ Z.baseSet i) (z : F) (v : TangentSpace I x) :
    A.localDeriv i (constantSection i z) x v = A.form i x v z := by
  have h : coordinate i (constantSection (Z := Z) i z) =ᶠ[𝓝 x] fun _ => z := by
    filter_upwards [(Z.isOpen_baseSet i).mem_nhds hi] with y hy
      using coordinate_constantSection hy z
  have h1 : mvfderiv I (coordinate i (constantSection (Z := Z) i z)) x = 0 :=
    h.mfderiv_eq.trans mfderiv_const
  rw [localDeriv_apply, h1, coordinate_constantSection hi]
  exact zero_add _

/-- The curvature on two vector fields, in a frame. -/
def frameCurvature (i : ι) (X Y : (y : B) → TangentSpace I y) (x : B) : F →L[ℝ] F :=
  mvfderiv I (fun y => A.form i y (Y y)) x (X x) - mvfderiv I (fun y => A.form i y (X y)) x (Y x) +
    (A.form i x (X x) * A.form i x (Y x) - A.form i x (Y x) * A.form i x (X x)) -
      A.form i x (VectorField.mlieBracket I X Y x)

variable {K : (x : B) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (Z.Fiber x →L[ℝ] Z.Fiber x)}

/-- **The curvature of the connection in a frame.** -/
theorem coordinate_of_isCurvature (hK : IsCurvature A.connection K) {U : Set B} (hU : IsOpen U)
    (hx : x ∈ U) (hi : x ∈ Z.baseSet i) {X Y : (y : B) → TangentSpace I y} (hX : CMDiff[U] ∞ (T% X))
    (hY : CMDiff[U] ∞ (T% Y)) (z : Z.Fiber x) :
    Z.coordChange (Z.indexAt x) i x (K x ![X x, Y x] z) =
      A.frameCurvature i X Y x (Z.coordChange (Z.indexAt x) i x z) := by
  set w := Z.coordChange (Z.indexAt x) i x z
  let s := constantSection (Z := Z) i w
  have hs : s x = z := (Z.coordChange_comp _ i _ x ⟨⟨Z.mem_baseSet_at x, hi⟩, Z.mem_baseSet_at x⟩
    z).trans (Z.coordChange_self _ x (Z.mem_baseSet_at x) z)
  have hV := hU.inter (Z.isOpen_baseSet i)
  have hsm := contMDiffOn_constantSection (I := I) (Z := Z) (i := i) w
  have hsd : ∀ y ∈ Z.baseSet i,
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (s y)) y := fun y hy =>
    (hsm.contMDiffAt ((Z.isOpen_baseSet i).mem_nhds hy)).mdifferentiableAt (by simp)
  have h0 : ∀ y ∈ Z.baseSet i, ∀ v : TangentSpace I y,
      Z.coordChange (Z.indexAt y) i y (A.connection s y v) = A.form i y v w := fun y hy v =>
    (A.coordinate_connection (hsd y hy) hy v).trans (A.localDeriv_constantSection hy w v)
  have h1 : ∀ {X Y : (y : B) → TangentSpace I y}, CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) →
      Z.coordChange (Z.indexAt x) i x (A.connection (fun y => A.connection s y (Y y)) x (X x)) =
        mvfderiv I (fun y => A.form i y (Y y)) x (X x) w +
          A.form i x (X x) (A.form i x (Y x) w) := by
    intro X Y hX hY
    have : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
    have hf := (A.contMDiffAt_form_apply hi (hY.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt
      (by simp)
    have h2 : coordinate i (fun y => A.connection s y (Y y)) =ᶠ[𝓝 x]
        fun y => A.form i y (Y y) w := by
      filter_upwards [(Z.isOpen_baseSet i).mem_nhds hi] with y hy using h0 y hy (Y y)
    have h3 : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y => TotalSpace.mk' F y (A.connection s y (Y y))) x :=
      ((Z.localTriv i).mdifferentiableAt_section_iff I _ hi).2
        ((hf.clm_apply mdifferentiableAt_const).congr_of_eventuallyEq h2)
    have h4 : mvfderiv I (coordinate i (fun y => A.connection s y (Y y))) x =
        mvfderiv I (fun y => A.form i y (Y y) w) x := h2.mfderiv_eq
    rw [A.coordinate_connection h3 hi, localDeriv_apply, h4,
      mvfderiv_clm_apply hf mdifferentiableAt_const, mvfderiv_const, h2.self_of_nhds]
    simp
  have h2 := hK ⟨_, hV⟩ X Y s (hX.mono inter_subset_left) (hY.mono inter_subset_left)
    (hsm.mono inter_subset_right) x ⟨hx, hi⟩
  rw [hs] at h2
  have h3 : ∀ a b c : Z.Fiber x, Z.coordChange (Z.indexAt x) i x (a - b - c : Z.Fiber x) =
      Z.coordChange (Z.indexAt x) i x a - Z.coordChange (Z.indexAt x) i x b -
        Z.coordChange (Z.indexAt x) i x c := fun a b c =>
    ((Z.coordChange _ i x).map_sub _ _).trans (congrArg (· - _) ((Z.coordChange _ i x).map_sub a b))
  refine (congrArg (Z.coordChange (Z.indexAt x) i x) h2).trans ((h3 _ _ _).trans ?_)
  rw [h1 hX hY, h1 hY hX, h0 x hi]
  simp only [frameCurvature, sub_apply, add_apply]
  show _ = _ - _ + (A.form i x (X x) (A.form i x (Y x) w) -
    A.form i x (Y x) (A.form i x (X x) w)) - _
  abel

end Curvature

end FrameForms

end ChernWeil
