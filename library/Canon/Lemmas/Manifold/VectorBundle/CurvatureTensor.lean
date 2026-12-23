/-
Uniqueness of the curvature tensor of a connection, its description through the fields which are
smooth everywhere, and the curvature tensors of the connections on a product bundle.
-/
import Canon.Geometry.Manifold.VectorBundle.CurvatureTensor
import Canon.Lemmas.Manifold.VectorBundle.PlaneConnection
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension

/-!
# Curvature tensors: uniqueness, global fields and product bundles

* `ComplexVectorBundle.Connection.IsCurvatureTensor.unique`: a connection has at most one
  curvature tensor.
* `ComplexVectorBundle.Connection.extDerivOneForm_congr_nhds`: `(∇(∇ σ))(X, Y)` at a point
  depends only on `σ`, `X`, `Y` near the point.
* `ComplexVectorBundle.Connection.isCurvatureTensor_iff_forall_contMDiff`: on a Hausdorff
  finite-dimensional manifold the curvature tensor is described by the fields which are smooth on
  all of the manifold.
* `ComplexVectorBundle.Connection.isCurvatureTensor_productConnection_iff`: the curvature
  tensor of `d + A` on a product bundle is `dA + A ∧ A`.
* `ComplexVectorBundle.Connection.isCurvatureTensor_planeConnection_iff`: the curvature tensor
  of `d + a dx + (b + x c) dy` over the plane is `(c + [a, b + x c]) dx ∧ dy`.
-/

open Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplexVectorBundle.Connection

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {cov : ComplexVectorBundle.Connection I F V}
  {K K' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)}

/-- **Uniqueness of the curvature tensor.**  A connection has at most one curvature tensor:
every tangent vector and every vector of the bundle is the value of a field which is smooth near
the point, so the values of `K` are determined. -/
theorem IsCurvatureTensor.unique (h : cov.IsCurvatureTensor K) (h' : cov.IsCurvatureTensor K') :
    K = K' := by
  funext x
  refine ContinuousAlternatingMap.ext fun m => ContinuousLinearMap.ext fun z => ?_
  obtain ⟨a, ha, hX⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E (m 0)
  obtain ⟨b, hb, hY⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E (m 1)
  obtain ⟨c, hc, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I F z
  let U : TopologicalSpace.Opens M := ⟨interior (a ∩ b ∩ c), isOpen_interior⟩
  have hxU : x ∈ U := mem_interior_iff_mem_nhds.2 (Filter.inter_mem (Filter.inter_mem ha hb) hc)
  have hUa : (U : Set M) ⊆ a := fun y hy => (interior_subset hy).1.1
  have hUb : (U : Set M) ⊆ b := fun y hy => (interior_subset hy).1.2
  have hUc : (U : Set M) ⊆ c := fun y hy => (interior_subset hy).2
  have e1 := (h U _ _ _ (hX.mono hUa) (hY.mono hUb) (hs.mono hUc)).2 x hxU
  have e2 := (h' U _ _ _ (hX.mono hUa) (hY.mono hUb) (hs.mono hUc)).2 x hxU
  simp only [FiberBundle.extend_apply_self] at e1 e2
  have hm : m = ![m 0, m 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hm]
  exact e1.trans e2.symm

/-- **`(∇(∇ σ))(X, Y)` is local.**  If a section `σ` and vector fields `X`, `Y` agree near `x`
with a smooth section `σ'` and smooth vector fields `X'`, `Y'`, then
`(∇(∇ σ))(X, Y) = (∇(∇ σ'))(X', Y')` at `x`. -/
theorem extDerivOneForm_congr_nhds (cov : ComplexVectorBundle.Connection I F V)
    {σ σ' : (x : M) → V x} {X X' Y Y' : (x : M) → TangentSpace I x} {x : M}
    (hσ' : CMDiff ∞ (T% σ')) (hX' : CMDiff ∞ (T% X')) (hY' : CMDiff ∞ (T% Y'))
    (hσ : ∀ᶠ y in 𝓝 x, σ y = σ' y) (hX : ∀ᶠ y in 𝓝 x, X y = X' y)
    (hY : ∀ᶠ y in 𝓝 x, Y y = Y' y) :
    cov.toCovariantDerivative.extDerivOneForm (cov.toCovariantDerivative σ) X Y x =
      cov.toCovariantDerivative.extDerivOneForm (cov.toCovariantDerivative σ') X' Y' x := by
  have hd' : ∀ y, MDiffAt (T% σ') y := fun y => (hσ' y).mdifferentiableAt (by simp)
  have hcov : ∀ᶠ y in 𝓝 x, cov.toCovariantDerivative σ y = cov.toCovariantDerivative σ' y := by
    filter_upwards [hσ.eventually_nhds] with y hy
    have hd : MDiffAt (T% σ) y := (hd' y).congr_of_eventuallyEq (by
      filter_upwards [hy] with z hz
      rw [hz])
    exact cov.toCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd (hd' y)
      Filter.univ_mem hy
  have hsm : ∀ {Z Z' : (x : M) → TangentSpace I x}, CMDiff ∞ (T% Z') →
      (∀ᶠ y in 𝓝 x, Z y = Z' y) →
      cov.toCovariantDerivative (fun y => cov.toCovariantDerivative σ y (Z y)) x =
        cov.toCovariantDerivative (fun y => cov.toCovariantDerivative σ' y (Z' y)) x := by
    intro Z Z' hZ' hZ
    have h1 : CMDiff ∞ (T% (fun y => cov.toCovariantDerivative σ' y (Z' y))) :=
      (contMDiffOn_univ.1 (cov.contMDiff.contMDiff.contMDiff (σ := σ')
        hσ'.contMDiffOn)).clm_bundle_apply hZ'
    have h2 : ∀ᶠ y in 𝓝 x, cov.toCovariantDerivative σ y (Z y) =
        cov.toCovariantDerivative σ' y (Z' y) := by
      filter_upwards [hcov, hZ] with y hy hy'
      rw [hy, hy']
    have h3 : MDiffAt (T% (fun y => cov.toCovariantDerivative σ' y (Z' y))) x :=
      (h1 x).mdifferentiableAt (by simp)
    have h4 : MDiffAt (T% (fun y => cov.toCovariantDerivative σ y (Z y))) x :=
      h3.congr_of_eventuallyEq (by
        filter_upwards [h2] with y hy
        rw [hy])
    exact cov.toCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq h4 h3
      Filter.univ_mem h2
  have hbr : VectorField.mlieBracket I X Y x = VectorField.mlieBracket I X' Y' x :=
    Filter.EventuallyEq.mlieBracket_vectorField_eq hX hY
  unfold CovariantDerivative.extDerivOneForm
  rw [hsm hY' hY, hsm hX' hX, hcov.self_of_nhds, hbr, hX.self_of_nhds, hY.self_of_nhds]

/-- **Global fields suffice on a Hausdorff finite-dimensional manifold.**  There a two-form `K`
is the curvature tensor of the connection as soon as the two conditions hold for the fields
which are smooth on all of the manifold: the fields smooth on an open subset agree near each of
its points with fields smooth everywhere. -/
theorem isCurvatureTensor_iff_forall_contMDiff [T2Space M] [FiniteDimensional ℝ E] :
    cov.IsCurvatureTensor K ↔
      ∀ (X Y : (x : M) → TangentSpace I x) (s : (x : M) → V x),
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% s) →
          CMDiff ∞ (T% (fun x => K x ![X x, Y x] (s x))) ∧
            ∀ x, K x ![X x, Y x] (s x) =
              cov.toCovariantDerivative.extDerivOneForm (cov.toCovariantDerivative s) X Y x := by
  constructor
  · intro h X Y s hX hY hs
    obtain ⟨h1, h2⟩ := h ⊤ X Y s hX.contMDiffOn hY.contMDiffOn hs.contMDiffOn
    exact ⟨contMDiffOn_univ.1 h1, fun x => h2 x trivial⟩
  · intro h U X Y s hX hY hs
    have key : ∀ x ∈ U, ∃ (X' Y' : (x : M) → TangentSpace I x) (s' : (x : M) → V x),
        CMDiff ∞ (T% X') ∧ CMDiff ∞ (T% Y') ∧ CMDiff ∞ (T% s') ∧
          (∀ᶠ y in 𝓝 x, X y = X' y) ∧ (∀ᶠ y in 𝓝 x, Y y = Y' y) ∧
            ∀ᶠ y in 𝓝 x, s y = s' y := by
      intro x hx
      obtain ⟨X', hX', hXe⟩ :=
        FiberBundle.exists_contMDiff_section_eventuallyEq I E U.isOpen hX hx
      obtain ⟨Y', hY', hYe⟩ :=
        FiberBundle.exists_contMDiff_section_eventuallyEq I E U.isOpen hY hx
      obtain ⟨s', hs', hse⟩ :=
        FiberBundle.exists_contMDiff_section_eventuallyEq I F U.isOpen hs hx
      exact ⟨X', Y', s', hX', hY', hs', hXe.mono fun y hy => hy.symm,
        hYe.mono fun y hy => hy.symm, hse.mono fun y hy => hy.symm⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨X', Y', s', hX', hY', hs', hXe, hYe, hse⟩ := key x hx
      refine (((h X' Y' s' hX' hY' hs').1 x).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hXe, hYe, hse] with y h1 h2 h3
      rw [h1, h2, h3]
    · obtain ⟨X', Y', s', hX', hY', hs', hXe, hYe, hse⟩ := key x hx
      rw [hXe.self_of_nhds, hYe.self_of_nhds, hse.self_of_nhds, (h X' Y' s' hX' hY' hs').2 x]
      exact (extDerivOneForm_congr_nhds cov hs' hX' hY' hse hXe hYe).symm

end General

section Real

open Bundle.Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A section of the product bundle `E × F` is smooth on an open subset `U` of `E`, as a section,
exactly when it is smooth at the points of `U` as a map `E → F`. -/
theorem contMDiffOn_section_iff_forall_contDiffAt {U : TopologicalSpace.Opens E}
    {σ : (x : E) → Trivial E F x} :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (σ y)) U ↔
      ∀ x ∈ U, ContDiffAt ℝ ∞ (σ : E → F) x := by
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have h1 := h.contMDiffAt (U.isOpen.mem_nhds hx)
    rw [contMDiffAt_section] at h1
    exact contMDiffAt_iff_contDiffAt.1 h1
  · refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_section]
    exact contMDiffAt_iff_contDiffAt.2 (h x hx)

/-- A vector field on the normed space `E` is smooth on an open subset `U` exactly when it is
smooth at the points of `U` as a map `E → E`. -/
theorem contMDiffOn_vectorField_iff_forall_contDiffAt {U : TopologicalSpace.Opens E}
    {X : (x : E) → TangentSpace 𝓘(ℝ, E) x} :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun y => (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) E)) U ↔
      ∀ x ∈ U, ContDiffAt ℝ ∞ (X : E → E) x := by
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · exact contMDiffAt_vectorSpace_iff_contDiffAt.1 (h.contMDiffAt (U.isOpen.mem_nhds hx))
  · exact (contMDiffAt_vectorSpace_iff_contDiffAt.2 (h x hx)).contMDiffWithinAt

/-- The expression `(dA + A ∧ A)(X, Y) s` is smooth at a point where `X`, `Y`, `s` are smooth,
for a smooth `A`. -/
theorem contDiffAt_connectionOfForm_commutator {A : E → E →L[ℝ] F →L[ℝ] F} {X Y : E → E}
    {σ : E → F} {x₀ : E} (hAs : ContDiff ℝ ∞ A) (hX : ContDiffAt ℝ ∞ X x₀)
    (hY : ContDiffAt ℝ ∞ Y x₀) (hσ : ContDiffAt ℝ ∞ σ x₀) :
    ContDiffAt ℝ ∞ (fun x : E =>
      fderiv ℝ (fun y => A y (Y x) (σ x)) x (X x) - fderiv ℝ (fun y => A y (X x) (σ x)) x (Y x)
        + A x (X x) (A x (Y x) (σ x)) - A x (Y x) (A x (X x) (σ x))) x₀ := by
  have hA0 : ContDiffAt ℝ ∞ A x₀ := hAs.contDiffAt
  have hD : ∀ {Z W : E → E}, ContDiffAt ℝ ∞ Z x₀ → ContDiffAt ℝ ∞ W x₀ →
      ContDiffAt ℝ ∞ (fun x : E => fderiv ℝ (fun y => A y (W x) (σ x)) x (Z x)) x₀ := by
    intro Z W hZ hW
    have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (x y : E) => A y (W x) (σ x)) (x₀, x₀) :=
      ((hAs.contDiffAt.comp (x₀, x₀) contDiffAt_snd).clm_apply
        (hW.comp (x₀, x₀) contDiffAt_fst)).clm_apply (hσ.comp (x₀, x₀) contDiffAt_fst)
    exact (ContDiffAt.fderiv (f := fun (x y : E) => A y (W x) (σ x)) (g := id) hu contDiffAt_id
      (by simp)).clm_apply hZ
  exact (((hD hX hY).sub (hD hY hX)).add
    ((hA0.clm_apply hX).clm_apply ((hA0.clm_apply hY).clm_apply hσ))).sub
    ((hA0.clm_apply hY).clm_apply ((hA0.clm_apply hX).clm_apply hσ))

end Real

section Product

open Bundle.Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The curvature tensors of the connections `d + A`.**  A two-form `K` with values in the
complex endomorphisms of `F` is the curvature tensor of `d + A`, with `A` smooth, exactly when
`K (v, w) z = (D_v A) w z - (D_w A) v z + A v (A w z) - A w (A v z)` at every point, that is
`K = dA + A ∧ A`; here `(D_v A) w z` is the derivative at the point along `v` of
`y ↦ A y w z`. -/
theorem isCurvatureTensor_productConnection_iff {A : E → E →L[ℝ] F →L[ℝ] F}
    (hA : ∀ x v (c : ℂ) z, A x v (c • z) = c • A x v z) (hAs : ContDiff ℝ ∞ A)
    (K : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] (Trivial E F x →L[ℂ] Trivial E F x)) :
    (productConnection A hA hAs).IsCurvatureTensor K ↔
      ∀ (x v w : E) (z : F), K x ![v, w] z =
        fderiv ℝ (fun y => A y w z) x v - fderiv ℝ (fun y => A y v z) x w
          + A x v (A x w z) - A x w (A x v z) := by
  have hAd : ∀ x, DifferentiableAt ℝ A x := fun x =>
    (hAs.differentiable (by simp)).differentiableAt
  constructor
  · intro h x v w z
    have h1 := (h ⊤ (fun _ => v) (fun _ => w) (fun _ => z)
      (contMDiff_vectorField_iff.2 contDiff_const).contMDiffOn
      (contMDiff_vectorField_iff.2 contDiff_const).contMDiffOn
      (contMDiff_section_iff.2 contDiff_const).contMDiffOn).2 x trivial
    rw [h1]
    exact connectionOfForm_curvature (X := fun _ => v) (Y := fun _ => w)
      (σ := fun _ => z) (hAd x) (differentiableAt_const _) (differentiableAt_const _)
      contDiffAt_const
  · intro h U X Y s hX hY hs
    have hX' := contMDiffOn_vectorField_iff_forall_contDiffAt.1 hX
    have hY' := contMDiffOn_vectorField_iff_forall_contDiffAt.1 hY
    have hs' := contMDiffOn_section_iff_forall_contDiffAt.1 hs
    refine ⟨?_, fun x hx => ?_⟩
    · rw [contMDiffOn_section_iff_forall_contDiffAt]
      intro x hx
      have h2 := contDiffAt_connectionOfForm_commutator hAs (hX' x hx) (hY' x hx) (hs' x hx)
      have he : (fun x => (K x ![X x, Y x] (s x) : F)) = _ :=
        funext fun x => h x (X x) (Y x) (s x)
      exact he ▸ h2
    · rw [h x (X x) (Y x) (s x)]
      exact (connectionOfForm_curvature (hAd x)
        ((hX' x hx).differentiableAt (by simp))
        ((hY' x hx).differentiableAt (by simp))
        ((hs' x hx).of_le (WithTop.coe_le_coe.2 le_top))).symm

/-- **The curvature tensor of `d + a dx + (b + x c) dy`.**  A two-form `K` is the curvature
tensor of this connection exactly when `K = (c + [a, b + x c]) dx ∧ dy`. -/
theorem isCurvatureTensor_planeConnection_iff (a b c : F →L[ℂ] F)
    (K : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ]
      (Trivial (ℝ × ℝ) F p →L[ℂ] Trivial (ℝ × ℝ) F p)) :
    (planeConnection a b c).IsCurvatureTensor K ↔
      ∀ (p v w : ℝ × ℝ) (z : F), K p ![v, w] z = planeCurvature a b c p ![v, w] z := by
  unfold planeConnection
  rw [isCurvatureTensor_productConnection_iff]
  refine forall_congr' fun p => forall_congr' fun v => forall_congr' fun w =>
    forall_congr' fun z => ?_
  rw [planeForm_curvature]

/-- The connection `d + a dx + (b + x c) dy` has the curvature tensor
`(c + [a, b + x c]) dx ∧ dy`. -/
theorem isCurvatureTensor_planeCurvature (a b c : F →L[ℂ] F) :
    (planeConnection a b c).IsCurvatureTensor (planeCurvature a b c) :=
  (isCurvatureTensor_planeConnection_iff a b c _).2 fun _ _ _ _ => rfl

end Product

end ComplexVectorBundle.Connection
