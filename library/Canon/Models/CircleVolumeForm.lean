/-
Top forms on a manifold with a real atlas: the angular form of the circle, and the sign of the
ratio of two nowhere-vanishing top forms.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Ray

/-!
# The angular form of the circle and the two orientations of a connected manifold

Support for tests about nowhere-vanishing top forms on manifolds; the forms are plain families
of alternating maps on the tangent spaces, with their properties as hypotheses.

* `Manifold.CircleVolume.angularForm`: the form `x dy - y dx` on the unit circle of the Euclidean
  plane, with the stereographic charts of Mathlib. It vanishes nowhere (`angularForm_ne_zero`) and
  its coefficient in every chart is smooth (`contMDiffOn_angularForm`), by
  `contMDiffOn_mvfderiv_tangentCoordChange`: the differential of a smooth function, evaluated on
  a vector that is constant in the tangent coordinates of a chart, is smooth on the domain of
  that chart.
* `Manifold.CircleVolume.forall_sameRay_or_forall_sameRay_neg`: on a connected manifold two
  nowhere-vanishing top forms with continuous coefficients are everywhere positive multiples or
  everywhere negative multiples of each other, because the set where they are positive multiples
  is open (`isOpen_setOf_sameRay`).
-/

open scoped Manifold ContDiff EuclideanSpace
open Bundle Metric Set Topology

noncomputable section

namespace Manifold.CircleVolume

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The vector field that is the constant `v` in the tangent coordinates of the chart at `x₀` is
smooth on the domain of that chart. -/
theorem contMDiffOn_tangentCoordChange_section (x₀ : M) (v : E) :
    ContMDiffOn I I.tangent ∞
      (fun x ↦ (⟨x, tangentCoordChange I x₀ x x v⟩ : TangentBundle I M))
      (chartAt H x₀).source := by
  have h := Bundle.Trivialization.contMDiffOn_section_baseSet_iff (E := TangentSpace I) (F := E)
    (IB := I) (n := ∞) (s := fun x ↦ tangentCoordChange I x₀ x x v)
    (trivializationAt E (TangentSpace I) x₀)
  rw [TangentBundle.trivializationAt_baseSet] at h
  refine h.2 ((contMDiffOn_const (c := v)).congr fun x hx ↦ ?_)
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := hx
  have h1 : ((trivializationAt E (TangentSpace I) x₀)
      (⟨x, tangentCoordChange I x₀ x x v⟩ : TangentBundle I M)).2 =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x
        (tangentCoordChange I x₀ x x v) := by
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx']
  have h2 : tangentCoordChange I x x₀ x (tangentCoordChange I x₀ x x v) = v := by
    have hxs : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    rw [tangentCoordChange_comp ⟨⟨hxs, mem_extChartAt_source x⟩, hxs⟩,
      tangentCoordChange_self hxs]
  rw [h1, TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  exact h2

/-- The differential of a smooth function, evaluated on the vector that is the constant `v` in
the tangent coordinates of the chart at `x₀`, is smooth on the domain of that chart. -/
theorem contMDiffOn_mfderiv_tangentCoordChange {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x₀ : M)
    (v : E) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ mfderiv I 𝓘(ℝ) g x (tangentCoordChange I x₀ x x v))
      (chartAt H x₀).source := by
  have ht : ContMDiff I.tangent 𝓘(ℝ).tangent ∞ (tangentMap I 𝓘(ℝ) g) :=
    hg.contMDiff_tangentMap le_rfl
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp_contMDiffOn
    (ht.comp_contMDiffOn (contMDiffOn_tangentCoordChange_section x₀ v))

/-- The same for the differential with values in `ℝ`. -/
theorem contMDiffOn_mvfderiv_tangentCoordChange {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (x₀ : M) (v : E) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ mvfderiv I g x (tangentCoordChange I x₀ x x v))
      (chartAt H x₀).source :=
  contMDiffOn_mfderiv_tangentCoordChange hg x₀ v

end Chart

section Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] {n : ℕ}

/-- A nonzero top form takes a nonzero value on every basis. -/
theorem apply_basis_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {f : V [⋀^Fin n]→ₗ[ℝ] ℝ}
    (hf : f ≠ 0) (b : Module.Basis (Fin n) ℝ V) : f b ≠ 0 := fun h ↦
  hf (by rw [f.eq_smul_basis_det b, h, zero_smul])

/-- Two nonzero top forms are positive multiples of each other exactly when the product of their
values on a basis is positive. -/
theorem sameRay_iff_mul_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : V [⋀^Fin n]→ₗ[ℝ] ℝ} (hf : f ≠ 0) (hg : g ≠ 0) (b : Module.Basis (Fin n) ℝ V) :
    SameRay ℝ f g ↔ 0 < f b * g b := by
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := h.exists_pos_left hf hg
    rw [AlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (f b), mul_assoc]
    exact mul_pos hr (mul_self_pos.2 (apply_basis_ne_zero hf b))
  · intro h
    have hfb := apply_basis_ne_zero hf b
    have e : g = (g b / f b) • f :=
      calc g = g b • b.det := g.eq_smul_basis_det b
        _ = (g b / f b) • (f b • b.det) := by rw [smul_smul, div_mul_cancel₀ _ hfb]
        _ = (g b / f b) • f := by rw [← f.eq_smul_basis_det b]
    rw [e]
    refine SameRay.sameRay_pos_smul_right _ ?_
    have : g b / f b = f b * g b / (f b * f b) := by field_simp
    rw [this]
    exact div_pos h (mul_self_pos.2 hfb)

/-- The tangent coordinate change from the chart at `x₀` to the chart at `x`, at a point `x` of
the domain of the chart at `x₀`, as a linear equivalence. -/
def coordChangeEquiv (x₀ x : M) (hx : x ∈ (chartAt H x₀).source) : E ≃ₗ[ℝ] E where
  toFun := tangentCoordChange I x₀ x x
  invFun := tangentCoordChange I x x₀ x
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv v := by
    have hxs : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    rw [tangentCoordChange_comp ⟨⟨hxs, mem_extChartAt_source x⟩, hxs⟩,
      tangentCoordChange_self hxs]
  right_inv v := by
    have hxs : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hxs⟩, mem_extChartAt_source x⟩,
      tangentCoordChange_self (mem_extChartAt_source x)]

/-- The frame at `x` that is the basis `b` in the tangent coordinates of the chart at `x₀`. -/
def chartFrame (b : Module.Basis (Fin n) ℝ E) (x₀ x : M) (hx : x ∈ (chartAt H x₀).source) :
    Module.Basis (Fin n) ℝ E :=
  b.map (coordChangeEquiv (I := I) x₀ x hx)

omit [FiniteDimensional ℝ E] in
/-- The vectors of the frame are the tangent coordinate changes of the vectors of the basis. -/
theorem chartFrame_apply (b : Module.Basis (Fin n) ℝ E) (x₀ x : M)
    (hx : x ∈ (chartAt H x₀).source) (i : Fin n) :
    chartFrame (I := I) b x₀ x hx i = tangentCoordChange I x₀ x x (b i) := by
  simp [chartFrame, coordChangeEquiv]

omit [FiniteDimensional ℝ E] in
/-- Two nonzero top forms at a point `x` of the domain of the chart at `x₀` are positive
multiples of each other exactly when the product of their values on a basis in the tangent
coordinates of that chart is positive. -/
theorem sameRay_iff_mul_pos_chart {x : M} {f g : TangentSpace I x [⋀^Fin n]→ₗ[ℝ] ℝ} (hf : f ≠ 0)
    (hg : g ≠ 0) (b : Module.Basis (Fin n) ℝ E) (x₀ : M) (hx : x ∈ (chartAt H x₀).source) :
    SameRay ℝ f g ↔
      0 < f (fun i ↦ tangentCoordChange I x₀ x x (b i)) *
        g (fun i ↦ tangentCoordChange I x₀ x x (b i)) :=
  (sameRay_iff_mul_pos hf hg (chartFrame (I := I) b x₀ x hx)).trans
    (iff_of_eq (congrArg₂ (fun a c : ℝ ↦ 0 < a * c)
      (congrArg f (funext fun i ↦ chartFrame_apply b x₀ x hx i))
      (congrArg g (funext fun i ↦ chartFrame_apply b x₀ x hx i))))

variable {α β : ∀ x : M, TangentSpace I x [⋀^Fin n]→ₗ[ℝ] ℝ}

/-- The set of points at which two nowhere-vanishing top forms with continuous coefficients are
positive multiples of each other is open. -/
theorem isOpen_setOf_sameRay (hn : Module.finrank ℝ E = n) (hα : ∀ x, α x ≠ 0)
    (hβ : ∀ x, β x ≠ 0)
    (hc : ∀ (x₀ : M) (v : Fin n → E), ContinuousOn
      (fun x ↦ α x fun i ↦ tangentCoordChange I x₀ x x (v i)) (chartAt H x₀).source)
    (hc' : ∀ (x₀ : M) (v : Fin n → E), ContinuousOn
      (fun x ↦ β x fun i ↦ tangentCoordChange I x₀ x x (v i)) (chartAt H x₀).source) :
    IsOpen {x | SameRay ℝ (α x) (β x)} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  let b := Module.finBasisOfFinrankEq ℝ E hn
  have hU : (chartAt H x₀).source ∈ 𝓝 x₀ :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  have h0 := (sameRay_iff_mul_pos_chart (hα x₀) (hβ x₀) b x₀ (mem_chart_source H x₀)).1 hx₀
  filter_upwards [(((hc x₀ b).mul (hc' x₀ b)).continuousAt hU).eventually (lt_mem_nhds h0), hU]
    with x hx hxU
  exact (sameRay_iff_mul_pos_chart (hα x) (hβ x) b x₀ hxU).2 hx

/-- On a connected manifold two nowhere-vanishing top forms with continuous coefficients are
positive multiples of each other at every point, or negative multiples of each other at every
point. -/
theorem forall_sameRay_or_forall_sameRay_neg [PreconnectedSpace M]
    (hn : Module.finrank ℝ E = n) (hα : ∀ x, α x ≠ 0) (hβ : ∀ x, β x ≠ 0)
    (hc : ∀ (x₀ : M) (v : Fin n → E), ContinuousOn
      (fun x ↦ α x fun i ↦ tangentCoordChange I x₀ x x (v i)) (chartAt H x₀).source)
    (hc' : ∀ (x₀ : M) (v : Fin n → E), ContinuousOn
      (fun x ↦ β x fun i ↦ tangentCoordChange I x₀ x x (v i)) (chartAt H x₀).source) :
    (∀ x, SameRay ℝ (α x) (β x)) ∨ ∀ x, SameRay ℝ (α x) (-β x) := by
  let b := Module.finBasisOfFinrankEq ℝ E hn
  have key : ∀ x, (SameRay ℝ (α x) (β x) ∨ SameRay ℝ (α x) (-β x)) ∧
      ¬ (SameRay ℝ (α x) (β x) ∧ SameRay ℝ (α x) (-β x)) := by
    intro x
    have hb := chartFrame (I := I) b x x (mem_chart_source H x)
    rw [sameRay_iff_mul_pos (hα x) (hβ x) hb,
      sameRay_iff_mul_pos (hα x) (neg_ne_zero.2 (hβ x)) hb, AlternatingMap.neg_apply, mul_neg,
      neg_pos]
    have h1 := apply_basis_ne_zero (hα x) hb
    have h2 := apply_basis_ne_zero (hβ x) hb
    exact ⟨lt_or_gt_of_ne (mul_ne_zero h1 h2).symm, fun h ↦ lt_asymm h.1 h.2⟩
  have hA := isOpen_setOf_sameRay hn hα hβ hc hc'
  have hB : IsOpen {x | SameRay ℝ (α x) (-β x)} :=
    isOpen_setOf_sameRay (β := fun x ↦ -β x) hn hα (fun x ↦ neg_ne_zero.2 (hβ x)) hc
      fun x₀ v ↦ (hc' x₀ v).neg
  by_cases hA' : ∀ x, SameRay ℝ (α x) (β x)
  · exact Or.inl hA'
  by_cases hB' : ∀ x, SameRay ℝ (α x) (-β x)
  · exact Or.inr hB'
  exfalso
  obtain ⟨x, hx⟩ := not_forall.1 hA'
  obtain ⟨y, hy⟩ := not_forall.1 hB'
  obtain ⟨z, -, hz⟩ := isPreconnected_univ (α := M) _ _ hA hB
    (fun w _ ↦ (key w).1) ⟨y, trivial, ((key y).1.resolve_right hy)⟩
    ⟨x, trivial, ((key x).1.resolve_left hx)⟩
  exact (key z).2 hz

end Sign

section Circle

/-- The unit circle of the Euclidean plane is connected. -/
theorem connectedSpace_circle : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine Subtype.connectedSpace (isConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- The `i`-th coordinate of a point of the unit circle of the Euclidean plane. -/
def coord (i : Fin 2) (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  (p : EuclideanSpace ℝ (Fin 2)) i

/-- The coordinate functions of the circle are smooth. -/
theorem contMDiff_coord (i : Fin 2) : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (coord i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp contMDiff_coe_sphere

/-- The differential of a coordinate function of the circle is the coordinate of the
differential of the inclusion into the plane. -/
theorem mvfderiv_coord (i : Fin 2) (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (w : TangentSpace (𝓡 1) p) :
    mvfderiv (𝓡 1) (coord i) p w =
      (mvfderiv (𝓡 1) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
        p w) i := by
  have h := mfderiv_comp p
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.mdifferentiableAt (n := ∞)
      (x := (p : EuclideanSpace ℝ (Fin 2))) (by simp))
    ((contMDiff_coe_sphere (m := ∞) (n := 1)).mdifferentiableAt (x := p) (by simp))
  rw [ContinuousLinearMap.mfderiv_eq] at h
  exact congrArg (fun L ↦ L w) h

/-- The squares of the coordinates of a point of the unit circle add up to `1`. -/
theorem coord_sq_add_coord_sq (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    coord 0 p * coord 0 p + coord 1 p * coord 1 p = 1 := by
  have h := mem_sphere_zero_iff_norm.1 p.2
  have h2 : ‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  simp only [coord]
  nlinarith [h2]

/-- At every point `p = (x, y)` of the unit circle there is a tangent vector that the inclusion
into the plane sends to `(-y, x)`: on it `dx = -y` and `dy = x`. -/
theorem exists_tangent (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ w : TangentSpace (𝓡 1) p, mvfderiv (𝓡 1) (coord 0) p w = -coord 1 p ∧
      mvfderiv (𝓡 1) (coord 1) p w = coord 0 p := by
  have hmem : (!₂[-coord 1 p, coord 0 p] : EuclideanSpace ℝ (Fin 2)) ∈
      (ℝ ∙ (p : EuclideanSpace ℝ (Fin 2)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [coord, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp
    ring
  rw [← range_mvfderiv_subtypeVal (n := 1) p] at hmem
  obtain ⟨w, hw⟩ := hmem
  refine ⟨w, ?_, ?_⟩
  · rw [mvfderiv_coord]
    exact (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hw).trans (by simp)
  · rw [mvfderiv_coord]
    exact (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hw).trans (by simp)

/-- The angular form `x dy - y dx` of the unit circle at the point `p`. -/
def angularForm (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TangentSpace (𝓡 1) p [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 1) p) ℝ (0 : Fin 1)
    (coord 0 p • (mvfderiv (𝓡 1) (coord 1) p).toLinearMap -
      coord 1 p • (mvfderiv (𝓡 1) (coord 0) p).toLinearMap)

/-- The value of the angular form: `x dy - y dx` on the one vector of its argument. -/
theorem angularForm_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : Fin 1 → TangentSpace (𝓡 1) p) :
    angularForm p v = coord 0 p * mvfderiv (𝓡 1) (coord 1) p (v 0) -
      coord 1 p * mvfderiv (𝓡 1) (coord 0) p (v 0) := by
  simp [angularForm]

/-- The angular form `x dy - y dx` vanishes at no point of the circle. -/
theorem angularForm_ne_zero (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    angularForm p ≠ 0 := fun h ↦ by
  obtain ⟨w, h0, h1⟩ := exists_tangent p
  have := congrArg (fun a ↦ a fun _ ↦ w) h
  simp only [angularForm_apply, h0, h1, AlternatingMap.zero_apply] at this
  linarith [coord_sq_add_coord_sq p]

/-- The coefficient of the angular form `x dy - y dx` in the tangent coordinates of every
stereographic chart of the circle is smooth. -/
theorem contMDiffOn_angularForm (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    ContMDiffOn (𝓡 1) 𝓘(ℝ) ∞
      (fun p ↦ angularForm p fun i ↦ tangentCoordChange (𝓡 1) x₀ p p (v i))
      (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source :=
  (((contMDiff_coord 0).contMDiffOn.mul
    (contMDiffOn_mvfderiv_tangentCoordChange (contMDiff_coord 1) x₀ (v 0))).sub
    ((contMDiff_coord 1).contMDiffOn.mul
      (contMDiffOn_mvfderiv_tangentCoordChange (contMDiff_coord 0) x₀ (v 0)))).congr
    fun p _ ↦ angularForm_apply p _

end Circle

end Manifold.CircleVolume
