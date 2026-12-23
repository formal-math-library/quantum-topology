/-
Tests for orientations of manifolds and for orientation-preserving maps.
-/
import Canon.Manifold.Orientation
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.LinearAlgebra.AffineSpace.BasisPerm
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.RingTheory.Complex

/-!
# Tests for `Manifold.Orientation`

* Model spaces (vector spaces, half-spaces) are orientable; a connected one has exactly two
  orientations, the constant ones, also in dimension zero.  The empty manifold is orientable.
* On a connected manifold, two orientations are equal or opposite.
* A manifold is orientable exactly when its charts can be given signs for which the coordinate
  changes of the tangent bundle have positive determinant.
* The sphere `Sⁿ`, with its atlas of stereographic projections, is orientable; it has exactly
  two orientations for `n ≥ 1`, and four for `n = 0`, a sign at each of its two points.
* The open Möbius strip, the quotient of the plane by a glide reflection, has no orientation.
* The unit segment, whose two charts run in opposite directions, is orientable.
* The identity preserves every orientation; preserving and reversing exclude each other; a map
  that preserves orientation at a point is between manifolds of the same dimension.
* The charts of an oriented manifold preserve orientation near their centres, for the constant
  orientations of the model vector space.  Composites follow the rule of signs: preserving after
  preserving and reversing after reversing preserve, preserving after reversing reverses.  A
  diffeomorphism preserves orientation exactly when its inverse does, and likewise for reversing.
* On a finite-dimensional vector space, a map preserves the constant orientation at a point
  exactly when its Jacobian determinant there is positive, and reverses it exactly when the
  determinant is negative.  So `x ↦ -x` preserves orientation exactly in even dimension, and on
  the real line `x ↦ x ^ 2` preserves orientation at the positive points only, while a constant
  map preserves it nowhere.
* A linear map permuting the vectors of a basis preserves orientation exactly when the
  permutation is even; the reflection in a hyperplane reverses orientation in every dimension;
  complex differentiable maps with nonvanishing derivative, such as linear fractional maps and the
  exponential function, preserve the orientation of the complex plane, and complex conjugation
  reverses it.
* An affine map permuting the vertices of a simplex preserves orientation exactly when the
  permutation is even.
* On manifolds that are not vector spaces: the antipodal map of the sphere `Sⁿ`, `n ≥ 1`,
  preserves orientation exactly when `n` is odd and reverses it exactly when `n` is even; the
  reflections of the sphere in the hyperplanes through its centre reverse orientation;
  orientation preservation passes to open subsets; on the upper half-plane, the maps
  `z ↦ (a z + b) / (c z + d)` with real coefficients and `a d - b c > 0`, the
  orientation-preserving isometries of the hyperbolic plane, preserve orientation.  An open
  interval `(-ε, ε)` of the oriented real line has its standard orientation, for which the
  inclusion preserves orientation, and the reverse, and no other.
* When `finrank ℝ E = 0`, in dimension zero and for model vector spaces of infinite dimension,
  the orientations are the locally constant signs, and a finite discrete manifold with `k` points
  has `2 ^ k` of them.  Every manifold of dimension zero is orientable.
-/

namespace Manifold

open scoped Manifold Topology
open Module

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- An orientation of a manifold is determined by the orientations of the tangent spaces. -/
theorem Orientation.toFun_injective :
    Function.Injective (Orientation.toFun : Orientation I M → _) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  cases h
  rfl

/-- The reversed orientation is the opposite orientation of each tangent space. -/
theorem Orientation.toFun_neg_apply (o : Orientation I M) (x : M) :
    (-o).toFun x = -o.toFun x :=
  rfl

/-- Reversing an orientation twice gives it back. -/
theorem Orientation.neg_neg_self (o : Orientation I M) : - -o = o :=
  Orientation.toFun_injective (funext fun x => neg_neg (o.toFun x))

/-- On a nonempty manifold, the reversed orientation is a different orientation. -/
theorem Orientation.neg_ne_self [Nonempty M] (o : Orientation I M) : -o ≠ o := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  exact Module.Ray.ne_neg_self (o.toFun x) (congrArg (fun w => w.toFun x) h).symm

/-- The empty manifold is orientable. -/
theorem isOrientable_of_isEmpty [FiniteDimensional ℝ E] [IsEmpty M] : IsOrientableB I M :=
  ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩

/-- When `finrank ℝ E = 0`, that is in dimension zero and, by Mathlib's convention for `finrank`,
for a model vector space of infinite dimension, an orientation of a tangent space is a sign, and
the sign of an orientation of the manifold is locally constant: the set of points where it is
positive is open and closed. -/
theorem Orientation.isClopen_setOf_toFun_eq_positiveOrientation [IsEmpty (Fin (finrank ℝ E))]
    (o : Orientation I M) : IsClopen {x : M | o.toFun x = positiveOrientation} := by
  have hne : ∀ V : Type _, ∀ [AddCommGroup V], ∀ [Module ℝ V],
      (-positiveOrientation : _root_.Orientation ℝ V (Fin (finrank ℝ E))) ≠
        positiveOrientation := fun V _ _ h => Module.Ray.ne_neg_self _ h.symm
  have key : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀,
      (o.toFun x = positiveOrientation ↔ o.toFun x₀ = positiveOrientation) := by
    intro x₀
    filter_upwards [o.locally_const x₀] with x hx
    obtain ⟨A, -, hA⟩ := hx
    rcases _root_.Orientation.eq_or_eq_neg_of_isEmpty (o.toFun x) with h | h
    · have h2 : o.toFun x₀ = positiveOrientation := by
        rw [← hA, h]
        exact _root_.Orientation.map_positiveOrientation_of_isEmpty _ A
      exact ⟨fun _ => h2, fun _ => h⟩
    · have h2 : o.toFun x₀ = -positiveOrientation := by
        rw [← hA, h, _root_.Orientation.map_neg]
        exact congrArg _ (_root_.Orientation.map_positiveOrientation_of_isEmpty _ A)
      exact ⟨fun h' => absurd (h.symm.trans h') (hne _),
        fun h' => absurd (h2.symm.trans h') (hne _)⟩
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x₀ hx₀
    filter_upwards [key x₀] with x hx
    exact fun h => hx₀ (hx.1 h)
  · rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    filter_upwards [key x₀] with x hx
    exact hx.2 hx₀

/-- Conversely, when `finrank ℝ E = 0` every open and closed subset of the manifold is the set
of points where some orientation is positive: the orientations are the locally constant
signs. -/
theorem Orientation.exists_toFun_eq_positiveOrientation_iff [IsEmpty (Fin (finrank ℝ E))]
    {U : Set M} (hU : IsClopen U) :
    ∃ o : Orientation I M, ∀ x, o.toFun x = positiveOrientation ↔ x ∈ U := by
  classical
  have hne : ∀ V : Type _, ∀ [AddCommGroup V], ∀ [Module ℝ V],
      (-positiveOrientation : _root_.Orientation ℝ V (Fin (finrank ℝ E))) ≠
        positiveOrientation := fun V _ _ h => Module.Ray.ne_neg_self _ h.symm
  refine ⟨⟨fun x => if x ∈ U then positiveOrientation else -positiveOrientation, fun x₀ => ?_⟩,
    fun x => ?_⟩
  · have hsrc : (chartAt H x₀).source ∈ 𝓝 x₀ :=
      (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
    have hside : ∀ᶠ x in 𝓝 x₀, (x ∈ U ↔ x₀ ∈ U) := by
      by_cases h : x₀ ∈ U
      · filter_upwards [hU.isOpen.mem_nhds h] with x hx using ⟨fun _ => h, fun _ => hx⟩
      · filter_upwards [hU.isClosed.isOpen_compl.mem_nhds h] with x hx
        exact ⟨fun h' => absurd h' hx, fun h' => absurd h' h⟩
    filter_upwards [hsrc, hside] with x hx hxU
    have h1 : x ∈ (extChartAt I x).source ∩ (extChartAt I x₀).source ∩
        (extChartAt I x).source := by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source H x, hx⟩, mem_chart_source H x⟩
    have h2 : x ∈ (extChartAt I x₀).source ∩ (extChartAt I x).source ∩
        (extChartAt I x₀).source := by
      simp only [extChartAt_source]
      exact ⟨⟨hx, mem_chart_source H x⟩, hx⟩
    let A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀ :=
      { toFun := fun v => tangentCoordChange I x x₀ x v
        map_add' := fun v w => map_add (tangentCoordChange I x x₀ x) v w
        map_smul' := fun c v => map_smul (tangentCoordChange I x x₀ x) c v
        invFun := fun v => tangentCoordChange I x₀ x x v
        left_inv := fun v => (tangentCoordChange_comp (I := I) (v := v) h1).trans
          (tangentCoordChange_self (mem_extChartAt_source x))
        right_inv := fun v => (tangentCoordChange_comp (I := I) (v := v) h2).trans
          (tangentCoordChange_self (by rwa [extChartAt_source])) }
    refine ⟨A, fun v => rfl, ?_⟩
    by_cases h : x₀ ∈ U
    · rw [if_pos (hxU.2 h), if_pos h]
      exact _root_.Orientation.map_positiveOrientation_of_isEmpty _ A
    · rw [if_neg (fun h' => h (hxU.1 h')), if_neg h, _root_.Orientation.map_neg]
      exact congrArg _ (_root_.Orientation.map_positiveOrientation_of_isEmpty _ A)
  · by_cases h : x ∈ U
    · simp [h]
    · simp only [h, if_false, iff_false]
      exact hne _

/-- A manifold of dimension zero is orientable: the sign `+` at every point is an
orientation. -/
theorem isOrientable_of_finrank_eq_zero [FiniteDimensional ℝ E] (h0 : finrank ℝ E = 0) :
    IsOrientableB I M := by
  have : IsEmpty (Fin (finrank ℝ E)) := by rw [h0]; infer_instance
  obtain ⟨o, -⟩ := Orientation.exists_toFun_eq_positiveOrientation_iff (I := I) (M := M)
    isClopen_univ
  exact ⟨o⟩

/-- A manifold of dimension zero with `k` points, a finite discrete space, has `2 ^ k`
orientations: a sign at each point. -/
theorem Orientation.card_of_finrank_eq_zero (h0 : finrank ℝ E = 0) [DiscreteTopology M]
    [Finite M] : Nat.card (Orientation I M) = 2 ^ Nat.card M := by
  classical
  have : IsEmpty (Fin (finrank ℝ E)) := by rw [h0]; infer_instance
  have hne : ∀ V : Type _, ∀ [AddCommGroup V], ∀ [Module ℝ V],
      (-positiveOrientation : _root_.Orientation ℝ V (Fin (finrank ℝ E))) ≠
        positiveOrientation := fun V _ _ h => Module.Ray.ne_neg_self _ h.symm
  have hbij : Function.Bijective fun o : Orientation I M =>
      {x : M | o.toFun x = positiveOrientation} := by
    constructor
    · intro o o' h
      refine Orientation.toFun_injective (funext fun x => ?_)
      have hx : o.toFun x = positiveOrientation ↔ o'.toFun x = positiveOrientation :=
        Set.ext_iff.1 h x
      rcases _root_.Orientation.eq_or_eq_neg_of_isEmpty (o.toFun x) with h1 | h1
      · exact h1.trans (hx.1 h1).symm
      · rcases _root_.Orientation.eq_or_eq_neg_of_isEmpty (o'.toFun x) with h2 | h2
        · exact absurd (h1.symm.trans (hx.2 h2)) (hne _)
        · exact h1.trans h2.symm
    · intro U
      obtain ⟨o, ho⟩ := Orientation.exists_toFun_eq_positiveOrientation_iff (I := I)
        (isClopen_discrete U)
      exact ⟨o, Set.ext ho⟩
  have := Fintype.ofFinite M
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_set,
    Nat.card_eq_fintype_card]

/-- On a connected manifold of finite dimension, any two orientations are equal or opposite. -/
theorem Orientation.eq_or_eq_neg_of_preconnectedSpace [FiniteDimensional ℝ E]
    [PreconnectedSpace M] (o o' : Orientation I M) : o = o' ∨ o = -o' := by
  rcases eq_or_eq_neg_of_eventually_map_tangentCoordChange I o.toFun o'.toFun o.locally_const
    o'.locally_const with h | h
  · exact Or.inl (Orientation.toFun_injective (funext h))
  · exact Or.inr (Orientation.toFun_injective (funext h))

/-- A connected nonempty manifold of finite dimension that has an orientation has exactly two
orientations. -/
theorem Orientation.card_eq_two [FiniteDimensional ℝ E] [ConnectedSpace M]
    (o : Orientation I M) : Nat.card (Orientation I M) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨o, -o, fun h => o.neg_ne_self h.symm, ?_⟩
  ext o'
  simpa using o'.eq_or_eq_neg_of_preconnectedSpace o

/-! ### Model spaces -/

/-- The constant orientation of a model space has the given orientation at every point. -/
theorem Orientation.toFun_ofModel (I : ModelWithCorners ℝ E H)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (x : H) :
    (Orientation.ofModel I o).toFun x = o :=
  rfl

/-- For the constant orientation of a model space given by a basis `b` of the model vector
space, a basis `b'` is positively oriented at a point exactly when its determinant with respect
to `b` is positive. -/
theorem Orientation.toFun_ofModel_eq_orientation_iff (I : ModelWithCorners ℝ E H)
    (b b' : Basis (Fin (finrank ℝ E)) ℝ E) (x : H) :
    (Orientation.ofModel I b.orientation).toFun x = b'.orientation ↔ 0 < b.det b' :=
  b.orientation_eq_iff_det_pos b'

/-- Different orientations of the model vector space give different orientations of a nonempty
model space. -/
theorem Orientation.ofModel_injective [Nonempty H] :
    Function.Injective (Orientation.ofModel I) := by
  intro o o' h
  obtain ⟨x⟩ := ‹Nonempty H›
  exact congrArg (fun w => w.toFun x) h

/-- The constant orientation given by the opposite orientation is the reversed one. -/
theorem Orientation.ofModel_neg (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    Orientation.ofModel I (-o) = -Orientation.ofModel I o :=
  rfl

/-- Every orientation of a connected model space is constant. -/
theorem Orientation.eq_ofModel_toFun [PreconnectedSpace H] (o : Orientation I H) (x : H) :
    o = Orientation.ofModel I (o.toFun x) :=
  Orientation.toFun_injective (funext fun y =>
    eq_of_eventually_map_tangentCoordChange_modelSpace I o.toFun o.locally_const y x)

/-- A connected model space of finite dimension has at most two orientations: the constant
orientation `Orientation.ofModel I c` and its reverse. -/
theorem Orientation.eq_ofModel_or_eq_ofModel_neg [FiniteDimensional ℝ E] [PreconnectedSpace H]
    (o : Orientation I H) (c : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    o = Orientation.ofModel I c ∨ o = Orientation.ofModel I (-c) := by
  rcases isEmpty_or_nonempty H with hH | ⟨⟨x⟩⟩
  · exact Or.inl (Orientation.toFun_injective (funext fun x => isEmptyElim x))
  · have h0 : ∀ c' : _root_.Orientation ℝ E (Fin (finrank ℝ E)), c' = c ∨ c' = -c :=
      fun c' => _root_.Orientation.eq_or_eq_neg c' c (Fintype.card_fin _)
    rw [o.eq_ofModel_toFun x]
    rcases h0 (o.toFun x) with h | h
    · exact Or.inl (congrArg _ h)
    · exact Or.inr (congrArg _ h)

/-- A connected nonempty model space of finite dimension, a point in dimension zero included,
has exactly two orientations. -/
theorem Orientation.card_modelSpace [FiniteDimensional ℝ E] [ConnectedSpace H] :
    Nat.card (Orientation I H) = 2 := by
  obtain ⟨c⟩ := nonempty_orientation_fin_finrank E
  exact (Orientation.ofModel I c).card_eq_two

/-- Every model space of finite dimension is orientable. -/
theorem isOrientable_modelSpace [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) :
    IsOrientableB I H :=
  (nonempty_orientation_fin_finrank E).map (Orientation.ofModel I)

/-- Orientability is the reduction of the structure group of the tangent bundle to the linear
maps of positive determinant, read on the coordinate changes.  A manifold of finite dimension is
orientable exactly when its preferred charts can be given signs `ε x` such that, near every point
`x₀`, the coordinate change of the tangent bundle from the chart at `x` to the chart at `x₀` has
at `x` a determinant of the sign of `ε x * ε x₀`.  Composing the chart at `x` with a reflection
wherever `ε x` is negative then gives coordinate changes of positive determinant. -/
theorem isOrientable_iff_exists_forall_eventually_mul_det_pos [FiniteDimensional ℝ E] :
    IsOrientableB I M ↔ ∃ ε : M → ℝ, ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀,
      0 < ε x * ε x₀ * (tangentCoordChange I x x₀ x).det := by
  let w : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := (finBasis ℝ E).orientation
  refine ⟨fun ⟨o⟩ => ⟨o.sign w, o.eventually_sign_mul_det_pos w⟩, fun ⟨ε, h⟩ => ?_⟩
  obtain ⟨o, -⟩ := Orientation.exists_of_sign w ε h
  exact ⟨o⟩

end General

/-- Euclidean space is orientable. -/
theorem isOrientable_euclideanSpace (n : ℕ) : IsOrientableB (𝓡 n) (EuclideanSpace ℝ (Fin n)) :=
  isOrientable_modelSpace _

/-- The Euclidean half-space, a manifold with boundary, is orientable. -/
theorem isOrientable_euclideanHalfSpace (n : ℕ) [NeZero n] :
    IsOrientableB (𝓡∂ n) (EuclideanHalfSpace n) :=
  isOrientable_modelSpace _

/-! ### Spheres -/

/-- The sphere `S⁰` of the real line consists of two points. -/
theorem card_sphere_zero : Nat.card (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 1),
      z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔ z 0 = 1 ∨ z 0 = -1 := by
    intro z
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs, abs_eq zero_le_one]
  have hext : ∀ z w : EuclideanSpace ℝ (Fin 1), z 0 = w 0 → z = w := by
    intro z w h
    ext i
    rw [Fin.fin_one_eq_zero i]
    exact h
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨EuclideanSpace.single 0 1, (hmem _).2 (Or.inl (by simp))⟩,
    ⟨EuclideanSpace.single 0 (-1), (hmem _).2 (Or.inr (by simp))⟩, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 =>
      (z : EuclideanSpace ℝ (Fin 1)) 0) h
    simp at h1
    norm_num at h1
  · ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases (hmem z.1).1 z.2 with h | h
    · exact Or.inl (Subtype.ext (hext _ _ (by simp [h])))
    · exact Or.inr (Subtype.ext (hext _ _ (by simp [h])))

/-- The sphere `S⁰`, two points, has exactly four orientations: a sign at each point. -/
theorem Orientation.card_unitSphere_zero :
    Nat.card (Orientation (𝓡 0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) = 4 := by
  have : Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Nat.finite_of_card_ne_zero (by rw [card_sphere_zero]; norm_num)
  rw [Orientation.card_of_finrank_eq_zero (by simp), card_sphere_zero]
  norm_num

/-- The unit sphere `Sⁿ` of `ℝⁿ⁺¹`, with Mathlib's atlas of stereographic projections (one chart
for every point), is orientable, in every dimension `n`: the forms
`(v₁, …, vₙ) ↦ det (x, dι v₁, …, dι vₙ)`, with `dι` the derivative of the inclusion, orient the
tangent spaces consistently. -/
theorem isOrientable_unitSphere (n : ℕ) :
    IsOrientableB (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let D := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
  let σ : Fin n ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    finCongr finrank_euclideanSpace_fin.symm
  have hD : D ≠ 0 := by simp [D, Basis.det_ne_zero]
  exact ⟨⟨fun x => rayOfNeZero ℝ _
      (curryLeft_compLinearMap_mvfderiv_coe_sphere_ne_zero n x D hD x (by simp) σ),
    eventually_map_tangentCoordChange_rayOfNeZero _ _
      (continuousAt_curryLeft_compLinearMap_mvfderiv_coe_sphere n D _ (by fun_prop) σ)⟩⟩

/-- For `n ≥ 1` the sphere `Sⁿ`, which is connected, has exactly two orientations. -/
theorem Orientation.card_unitSphere (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Orientation (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) = 2 := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_of_le hn
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Subtype.connectedSpace (isConnected_sphere hrank 0 zero_le_one)
  obtain ⟨o⟩ := isOrientable_unitSphere n
  exact o.card_eq_two

/-! ### Maps -/

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The identity map preserves every orientation at every point. -/
theorem Orientation.preservesAt_id_self (o : Orientation I M) (x : M) :
    o.PreservesAt o id x := by
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · rw [mfderiv_id]
    rfl
  · exact (orientation_reindex_finCongr_self _ _).trans
      (DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E)))
        (o.toFun x))

/-- The identity map preserves every orientation. -/
theorem Orientation.preserves_id_self (o : Orientation I M) : o.Preserves o id :=
  fun x => o.preservesAt_id_self x

/-- A map that preserves orientation at a point is a map between manifolds of the same
dimension. -/
theorem Orientation.PreservesAt.finrank_eq_finrank {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} (h : o.PreservesAt o' f x) : finrank ℝ E = finrank ℝ E' := by
  obtain ⟨A, -, -⟩ := h
  exact A.finrank_eq

/-- A map that preserves orientation at a point does not reverse it there. -/
theorem Orientation.PreservesAt.not_preservesAt_neg {o : Orientation I M}
    {o' : Orientation I' M'} {f : M → M'} {x : M} (h : o.PreservesAt o' f x) :
    ¬ o.PreservesAt (-o') f x := by
  rintro ⟨B, hB, hB'⟩
  obtain ⟨A, hA, hA'⟩ := h
  have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  subst hAB
  exact Module.Ray.ne_neg_self _ (hA'.symm.trans hB')

/-- On a nonempty manifold, no map both preserves and reverses orientation. -/
theorem Orientation.not_preserves_and_reverses [Nonempty M] (o : Orientation I M)
    (o' : Orientation I' M') (f : M → M') : ¬ (o.Preserves o' f ∧ o.Reverses o' f) := by
  rintro ⟨h, h'⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  exact (h x).not_preservesAt_neg (h' x)

/-- A map reverses orientation exactly when it preserves orientation after the orientation of
the source is reversed. -/
theorem Orientation.reverses_iff_neg_preserves (o : Orientation I M) (o' : Orientation I' M')
    (f : M → M') : o.Reverses o' f ↔ (-o).Preserves o' f := by
  refine forall_congr' fun x => exists_congr fun A => and_congr Iff.rfl ?_
  have key : _root_.Orientation.reindex ℝ (TangentSpace I' (f x)) (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A (-o.toFun x)) =
      -_root_.Orientation.reindex ℝ (TangentSpace I' (f x)) (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) :=
    (congrArg _ (_root_.Orientation.map_neg A (o.toFun x))).trans
      (_root_.Orientation.reindex_neg _ _)
  constructor
  · intro h
    have h' : _ = -o'.toFun (f x) := h
    exact key.trans ((congrArg (fun w => -w) h').trans (neg_neg (o'.toFun (f x))))
  · intro h
    have h' : _ = o'.toFun (f x) := key.symm.trans h
    exact (neg_neg _).symm.trans (congrArg (fun w => -w) h')

end Maps

/-! ### Charts and composites -/

section Composites

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']

/-- The charts of an oriented manifold preserve orientation: the preferred chart at a point `x₀`,
as a map into the model vector space, preserves orientation at every point near `x₀`, when the
vector space carries the constant orientation equal to the orientation of the manifold at
`x₀`. -/
theorem Orientation.eventually_preservesAt_extChartAt (o : Orientation I M) (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀,
      o.PreservesAt (Orientation.ofModel 𝓘(ℝ, E) (o.toFun x₀)) (extChartAt I x₀) x := by
  filter_upwards [o.locally_const x₀, (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)]
    with x hx hxs
  obtain ⟨A, hA, hAo⟩ := hx
  have key : (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x : E →L[ℝ] E) =
      tangentCoordChange I x x₀ x := by
    rw [(mdifferentiableAt_extChartAt hxs).mfderiv, tangentCoordChange_def]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
    rfl
  refine ⟨A, fun v => (hA v).trans (congrArg (fun L : E →L[ℝ] E => L v) key).symm, ?_⟩
  exact (orientation_reindex_finCongr_self _ _).trans hAo

/-- A composite of maps that preserve orientation preserves orientation: if `f` preserves
orientation at `x` and `g` preserves orientation at `f x`, then `g ∘ f` preserves orientation
at `x`. -/
theorem Orientation.preservesAt_comp {o : Orientation I M} {o' : Orientation I' M'}
    {o'' : Orientation I'' M''} {f : M → M'} {g : M' → M''} {x : M}
    (hg : o'.PreservesAt o'' g (f x)) (hf : o.PreservesAt o' f x) :
    o.PreservesAt o'' (g ∘ f) x := by
  obtain ⟨A, hA, hAo⟩ := hf
  obtain ⟨B, hB, hBo⟩ := hg
  refine ⟨A.trans B, fun v => ?_, ?_⟩
  · by_cases hfd : MDifferentiableAt I I' f x
    · by_cases hgd : MDifferentiableAt I' I'' g (f x)
      · rw [mfderiv_comp x hgd hfd]
        simp [hA, hB]
      · have h0 : ∀ w, B w = 0 := fun w => by
          rw [hB w, mfderiv_zero_of_not_mdifferentiableAt hgd]
          rfl
        have hsub : Subsingleton (TangentSpace I'' ((g ∘ f) x)) :=
          ⟨fun a b => by rw [← B.apply_symm_apply a, ← B.apply_symm_apply b, h0, h0]⟩
        exact Subsingleton.elim _ _
    · have h0 : ∀ w, A w = 0 := fun w => by
        rw [hA w, mfderiv_zero_of_not_mdifferentiableAt hfd]
        rfl
      have hsub : Subsingleton (TangentSpace I'' ((g ∘ f) x)) :=
        ⟨fun a b => by
          rw [← (A.trans B).apply_symm_apply a, ← (A.trans B).apply_symm_apply b]
          simp [h0]⟩
      exact Subsingleton.elim _ _
  · have key : ∀ (n₁ n₂ n₃ : ℕ) (h₁₂ : n₁ = n₂) (h₂₃ : n₂ = n₃)
        (w : _root_.Orientation ℝ (TangentSpace I x) (Fin n₁)),
        _root_.Orientation.reindex ℝ (TangentSpace I'' ((g ∘ f) x)) (finCongr (h₁₂.trans h₂₃))
          (_root_.Orientation.map (Fin n₁) (A.trans B) w) =
        _root_.Orientation.reindex ℝ (TangentSpace I'' (g (f x))) (finCongr h₂₃)
          (_root_.Orientation.map (Fin n₂) B
            (_root_.Orientation.reindex ℝ (TangentSpace I' (f x)) (finCongr h₁₂)
              (_root_.Orientation.map (Fin n₁) A w))) := by
      intro n₁ n₂ n₃ h₁₂ h₂₃ w
      subst h₁₂ h₂₃
      induction w using Module.Ray.ind with
      | h v hv => rfl
    exact (key _ _ _ A.finrank_eq B.finrank_eq (o.toFun x)).trans
      ((congrArg _ (congrArg _ hAo)).trans hBo)

/-- A composite of orientation-preserving maps preserves orientation. -/
theorem Orientation.preserves_comp {o : Orientation I M} {o' : Orientation I' M'}
    {o'' : Orientation I'' M''} {f : M → M'} {g : M' → M''}
    (hg : o'.Preserves o'' g) (hf : o.Preserves o' f) : o.Preserves o'' (g ∘ f) :=
  fun x => Orientation.preservesAt_comp (hg (f x)) (hf x)

/-- A composite of two orientation-reversing maps preserves orientation. -/
theorem Orientation.preserves_comp_of_reverses {o : Orientation I M} {o' : Orientation I' M'}
    {o'' : Orientation I'' M''} {f : M → M'} {g : M' → M''}
    (hg : o'.Reverses o'' g) (hf : o.Reverses o' f) : o.Preserves o'' (g ∘ f) :=
  Orientation.preserves_comp ((Orientation.reverses_iff_neg_preserves o' o'' g).1 hg) hf

/-- An orientation-preserving map after an orientation-reversing map reverses orientation. -/
theorem Orientation.reverses_comp_of_preserves_of_reverses {o : Orientation I M}
    {o' : Orientation I' M'} {o'' : Orientation I'' M''} {f : M → M'} {g : M' → M''}
    (hg : o'.Preserves o'' g) (hf : o.Reverses o' f) : o.Reverses o'' (g ∘ f) :=
  (Orientation.reverses_iff_neg_preserves o o'' (g ∘ f)).2
    (Orientation.preserves_comp hg ((Orientation.reverses_iff_neg_preserves o o' f).1 hf))

open scoped ContDiff in
/-- The inverse of an orientation-preserving diffeomorphism preserves orientation, and
conversely.  With the identity and composites, the orientation-preserving diffeomorphisms of an
oriented manifold, among them its orientation-preserving isometries, form a group. -/
theorem Orientation.preserves_diffeomorph_symm_iff (o : Orientation I M) (o' : Orientation I' M')
    (f : M ≃ₘ^∞⟮I, I'⟯ M') : o'.Preserves o f.symm ↔ o.Preserves o' f :=
  ⟨fun h => h.diffeomorph_symm, fun h => h.diffeomorph_symm⟩

open scoped ContDiff in
/-- The inverse of an orientation-reversing diffeomorphism reverses orientation, and
conversely. -/
theorem Orientation.reverses_diffeomorph_symm_iff (o : Orientation I M) (o' : Orientation I' M')
    (f : M ≃ₘ^∞⟮I, I'⟯ M') : o'.Reverses o f.symm ↔ o.Reverses o' f :=
  (Orientation.reverses_iff_neg_preserves o' o f.symm).trans
    (Orientation.preserves_diffeomorph_symm_iff o (-o') f)

end Composites

/-! ### Maps of a vector space to itself -/

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map of a finite-dimensional vector space to itself carries the constant orientation `o`
to the constant orientation `o'` at a point exactly when its Jacobian determinant there is
positive and `o' = o`, or negative and `o' = -o`. -/
theorem Orientation.preservesAt_ofModel_iff (f : E → E) (x : E)
    (o o' : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).PreservesAt (Orientation.ofModel 𝓘(ℝ, E) o') f x ↔
      (0 < LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ∧ o' = o) ∨
        (LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) < 0 ∧ o' = -o) :=
  exists_linearEquiv_mfderiv_map_eq_iff f x o o'

/-- A map of a finite-dimensional vector space to itself preserves a constant orientation at a
point exactly when its Jacobian determinant there is positive. -/
theorem Orientation.preservesAt_ofModel_self_iff (f : E → E) (x : E)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).PreservesAt (Orientation.ofModel 𝓘(ℝ, E) o) f x ↔
      0 < LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) := by
  rw [Orientation.preservesAt_ofModel_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h
    · exact absurd h (Module.Ray.ne_neg_self o)
  · exact fun h => Or.inl ⟨h, rfl⟩

/-- A map of a finite-dimensional vector space to itself reverses a constant orientation at a
point exactly when its Jacobian determinant there is negative. -/
theorem Orientation.preservesAt_ofModel_neg_iff (f : E → E) (x : E)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).PreservesAt (-Orientation.ofModel 𝓘(ℝ, E) o) f x ↔
      LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) < 0 := by
  rw [← Orientation.ofModel_neg, Orientation.preservesAt_ofModel_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h.symm (Module.Ray.ne_neg_self o)
    · exact h
  · exact fun h => Or.inr ⟨h, rfl⟩

/-- A linear automorphism of a vector space preserves a constant orientation exactly when its
determinant is positive. -/
theorem Orientation.preserves_linear_iff (A : E ≃L[ℝ] E)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).Preserves (Orientation.ofModel 𝓘(ℝ, E) o) A ↔
      0 < LinearMap.det (A : E →ₗ[ℝ] E) := by
  have h : ∀ x : E, (fderiv ℝ A x : E →ₗ[ℝ] E) = (A : E →ₗ[ℝ] E) := fun x => by
    rw [ContinuousLinearEquiv.fderiv]
    rfl
  constructor
  · intro hA
    have h0 := (Orientation.preservesAt_ofModel_self_iff _ _ o).1 (hA 0)
    rwa [h] at h0
  · intro hA x
    rw [Orientation.preservesAt_ofModel_self_iff, h]
    exact hA

/-- A linear automorphism of a vector space reverses a constant orientation exactly when its
determinant is negative. -/
theorem Orientation.reverses_linear_iff (A : E ≃L[ℝ] E)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).Reverses (Orientation.ofModel 𝓘(ℝ, E) o) A ↔
      LinearMap.det (A : E →ₗ[ℝ] E) < 0 := by
  have h : ∀ x : E, (fderiv ℝ A x : E →ₗ[ℝ] E) = (A : E →ₗ[ℝ] E) := fun x => by
    rw [ContinuousLinearEquiv.fderiv]
    rfl
  constructor
  · intro hA
    have h0 := (Orientation.preservesAt_ofModel_neg_iff _ _ o).1 (hA 0)
    rwa [h] at h0
  · intro hA x
    rw [Orientation.preservesAt_ofModel_neg_iff, h]
    exact hA

omit [FiniteDimensional ℝ E] in
/-- The determinant of a linear map that permutes the vectors of a basis is the sign of the
permutation. -/
theorem det_of_apply_basis_eq_perm {n : ℕ} (b : Basis (Fin n) ℝ E) (σ : Equiv.Perm (Fin n))
    (A : E →ₗ[ℝ] E) (hA : ∀ i, A (b i) = b (σ i)) :
    LinearMap.det A = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  have h1 : b.det (A ∘ b) = LinearMap.det A * b.det b := b.det_comp A b
  have h2 : (A ∘ b : Fin n → E) = b ∘ σ := funext hA
  rw [h2, b.det_self, mul_one, AlternatingMap.map_perm, b.det_self] at h1
  rw [← h1]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- A linear automorphism that permutes the vectors of a basis preserves orientation exactly when
the permutation is even.  For the simplex whose vertices are the origin and the vectors of the
basis, this is the linear map that fixes the origin and permutes the other vertices. -/
theorem Orientation.preserves_basis_perm_iff {n : ℕ} (b : Basis (Fin n) ℝ E)
    (σ : Equiv.Perm (Fin n)) (A : E ≃L[ℝ] E) (hA : ∀ i, A (b i) = b (σ i))
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).Preserves (Orientation.ofModel 𝓘(ℝ, E) o) A ↔
      Equiv.Perm.sign σ = 1 := by
  rw [Orientation.preserves_linear_iff, det_of_apply_basis_eq_perm b σ (A : E →ₗ[ℝ] E) hA]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- A linear automorphism that permutes the vectors of a basis reverses orientation exactly when
the permutation is odd. -/
theorem Orientation.reverses_basis_perm_iff {n : ℕ} (b : Basis (Fin n) ℝ E)
    (σ : Equiv.Perm (Fin n)) (A : E ≃L[ℝ] E) (hA : ∀ i, A (b i) = b (σ i))
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).Reverses (Orientation.ofModel 𝓘(ℝ, E) o) A ↔
      Equiv.Perm.sign σ = -1 := by
  rw [Orientation.reverses_linear_iff, det_of_apply_basis_eq_perm b σ (A : E →ₗ[ℝ] E) hA]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Exchanging the two coordinates of the plane reverses orientation. -/
theorem Orientation.reverses_prod_swap
    (o : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))) :
    (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o).Reverses (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o)
      (fun p : ℝ × ℝ => (p.2, p.1)) :=
  (Orientation.reverses_basis_perm_iff (Basis.finTwoProd ℝ) (Equiv.swap 0 1)
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) (fun i => by fin_cases i <;> simp) o).2 (by simp)

/-- The reflection of a Euclidean vector space in the hyperplane orthogonal to a nonzero vector
reverses orientation, in every dimension. -/
theorem Orientation.reverses_reflection {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {v : F} (hv : v ≠ 0)
    (o : _root_.Orientation ℝ F (Fin (finrank ℝ F))) :
    (Orientation.ofModel 𝓘(ℝ, F) o).Reverses (Orientation.ofModel 𝓘(ℝ, F) o)
      (ℝ ∙ v)ᗮ.reflection := by
  have hdet : LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : F →ₗ[ℝ] F) = -1 := by
    have h := Submodule.det_reflection (ℝ ∙ v)ᗮ
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h
    exact h
  have hlin : ((ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv : F →ₗ[ℝ] F) =
      ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : F →ₗ[ℝ] F) := rfl
  exact (Orientation.reverses_linear_iff (ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv o).2
    (by rw [hlin, hdet]; norm_num)

/-- Negating the first coordinate of `ℝⁿ⁺¹`, the map `x ↦ x - 2 x₀ e₀`, reverses orientation,
for every `n`. -/
theorem Orientation.reverses_neg_first_coordinate (n : ℕ)
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))))) :
    (Orientation.ofModel (𝓡 (n + 1)) o).Reverses (Orientation.ofModel (𝓡 (n + 1)) o)
      (fun x => x - (2 * x 0) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) := by
  have hv : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h
    simp at this
  have hfun : (fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
      x - (2 * x 0) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
      (ℝ ∙ EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))ᗮ.reflection := by
    funext x
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [EuclideanSpace.inner_single_left, two_mul, add_smul, two_nsmul]
  rw [hfun]
  exact Orientation.reverses_reflection hv o

/-- A complex differentiable function preserves the orientation of the complex plane at every
point where its derivative does not vanish. -/
theorem Orientation.preservesAt_complex_of_hasDerivAt {f : ℂ → ℂ} {z c : ℂ}
    (hf : HasDerivAt f c z) (hc : c ≠ 0) (o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    (Orientation.ofModel 𝓘(ℝ, ℂ) o).PreservesAt (Orientation.ofModel 𝓘(ℝ, ℂ) o) f z := by
  rw [Orientation.preservesAt_ofModel_self_iff]
  have h1 : fderiv ℝ f z =
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ :=
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  have h2 : (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    rw [h1]
    ext w
    simp [mul_comm]
  rw [h2, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 hc

/-- The linear fractional maps `w ↦ (a w + b) / (c w + d)` with `a d - b c ≠ 0`, among them the
orientation-preserving isometries of the hyperbolic plane in the upper half-plane model,
preserve the orientation of the complex plane wherever they are defined. -/
theorem Orientation.preservesAt_linearFractional {a b c d z : ℂ} (had : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) (o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    (Orientation.ofModel 𝓘(ℝ, ℂ) o).PreservesAt (Orientation.ofModel 𝓘(ℝ, ℂ) o)
      (fun w => (a * w + b) / (c * w + d)) z := by
  have h1 : HasDerivAt (fun w : ℂ => a * w + b) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).add_const b
  have h2 : HasDerivAt (fun w : ℂ => c * w + d) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).add_const d
  refine Orientation.preservesAt_complex_of_hasDerivAt (h1.div h2 hz) ?_ o
  have hnum : a * (c * z + d) - (a * z + b) * c = a * d - b * c := by ring
  rw [hnum]
  exact div_ne_zero had (pow_ne_zero 2 hz)

/-- The exponential function of the complex plane preserves orientation, although it takes every
value other than zero infinitely often: preserving orientation is a condition at each point and
not on the map as a whole. -/
theorem Orientation.preserves_exp_complex (o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    (Orientation.ofModel 𝓘(ℝ, ℂ) o).Preserves (Orientation.ofModel 𝓘(ℝ, ℂ) o) Complex.exp :=
  fun z => Orientation.preservesAt_complex_of_hasDerivAt (Complex.hasDerivAt_exp z)
    (Complex.exp_ne_zero z) o

/-- Complex conjugation reverses the orientation of the complex plane. -/
theorem Orientation.reverses_conj (o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    (Orientation.ofModel 𝓘(ℝ, ℂ) o).Reverses (Orientation.ofModel 𝓘(ℝ, ℂ) o)
      (starRingEnd ℂ) := by
  have hlin : (Complex.conjCLE : ℂ →ₗ[ℝ] ℂ) = Complex.conjAe.toLinearEquiv.toLinearMap := rfl
  exact (Orientation.reverses_linear_iff Complex.conjCLE o).2
    (by rw [hlin, Complex.det_conjAe]; norm_num)

/-- A translation of a vector space preserves every constant orientation. -/
theorem Orientation.preserves_add_const (c : E) (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).Preserves (Orientation.ofModel 𝓘(ℝ, E) o) fun x => x + c := by
  intro x
  rw [Orientation.preservesAt_ofModel_self_iff]
  have h : (fderiv ℝ (fun y : E => y + c) x : E →ₗ[ℝ] E) = LinearMap.id := by
    ext v
    rw [fderiv_add_const, fderiv_fun_id]
    rfl
  rw [h, LinearMap.det_id]
  exact one_pos

omit [FiniteDimensional ℝ E] in
/-- The Jacobian determinant of the central symmetry `x ↦ -x` is `(-1) ^ n` in dimension `n`. -/
theorem det_fderiv_neg (x : E) :
    LinearMap.det (fderiv ℝ (fun y : E => -y) x : E →ₗ[ℝ] E) = (-1) ^ finrank ℝ E := by
  have h : (fderiv ℝ (fun y : E => -y) x : E →ₗ[ℝ] E) = (-1 : ℝ) • LinearMap.id := by
    ext v
    rw [fderiv_fun_neg, fderiv_fun_id]
    simp
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- The central symmetry `x ↦ -x` of a vector space preserves orientation exactly when the
dimension is even. -/
theorem Orientation.preserves_neg_ofModel_iff (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).Preserves (Orientation.ofModel 𝓘(ℝ, E) o) (fun x => -x) ↔
      Even (finrank ℝ E) := by
  constructor
  · intro h
    have h0 := (Orientation.preservesAt_ofModel_self_iff _ _ o).1 (h 0)
    rw [det_fderiv_neg] at h0
    by_contra hn
    rw [Nat.not_even_iff_odd] at hn
    rw [hn.neg_one_pow] at h0
    norm_num at h0
  · intro hn x
    rw [Orientation.preservesAt_ofModel_self_iff, det_fderiv_neg, hn.neg_one_pow]
    exact one_pos

/-- The central symmetry `x ↦ -x` of a vector space reverses orientation exactly when the
dimension is odd. -/
theorem Orientation.reverses_neg_ofModel_iff (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).Reverses (Orientation.ofModel 𝓘(ℝ, E) o) (fun x => -x) ↔
      Odd (finrank ℝ E) := by
  constructor
  · intro h
    have h0 := (Orientation.preservesAt_ofModel_neg_iff _ _ o).1 (h 0)
    rw [det_fderiv_neg] at h0
    by_contra hn
    rw [Nat.not_odd_iff_even] at hn
    rw [hn.neg_one_pow] at h0
    norm_num at h0
  · intro hn x
    rw [Orientation.preservesAt_ofModel_neg_iff, det_fderiv_neg, hn.neg_one_pow]
    norm_num

/-- Space-time `ℝ × E` with space `E`: the parity transformation `(t, x) ↦ (t, -x)`, which acts
as `-1` on space, preserves orientation exactly when the dimension of space-time is odd. -/
theorem Orientation.preserves_parity_iff
    (o : _root_.Orientation ℝ (ℝ × E) (Fin (finrank ℝ (ℝ × E)))) :
    (Orientation.ofModel 𝓘(ℝ, ℝ × E) o).Preserves (Orientation.ofModel 𝓘(ℝ, ℝ × E) o)
      (fun p => (p.1, -p.2)) ↔ Odd (finrank ℝ (ℝ × E)) := by
  have h := Orientation.preserves_linear_iff
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := E))) o
  have hdet : LinearMap.det (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.neg ℝ (M := E)) : (ℝ × E) ≃L[ℝ] (ℝ × E)) : (ℝ × E) →ₗ[ℝ] (ℝ × E)) =
      (-1) ^ finrank ℝ E := by
    have h1 : (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        (ContinuousLinearEquiv.neg ℝ (M := E)) : (ℝ × E) ≃L[ℝ] (ℝ × E)) : (ℝ × E) →ₗ[ℝ] (ℝ × E)) =
        (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap ((-1 : ℝ) • (LinearMap.id : E →ₗ[ℝ] E)) := by
      ext <;> simp
    rw [h1, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
      one_mul, mul_one]
  rw [hdet] at h
  have hfr : finrank ℝ (ℝ × E) = finrank ℝ E + 1 := by
    rw [Module.finrank_prod, finrank_self, add_comm]
  rw [hfr, Nat.odd_add_one, Nat.not_odd_iff_even]
  refine Iff.trans (show _ ↔ _ from h) ?_
  constructor
  · intro h0
    by_contra hn
    rw [Nat.not_even_iff_odd] at hn
    rw [hn.neg_one_pow] at h0
    norm_num at h0
  · intro hn
    rw [hn.neg_one_pow]
    exact one_pos

end VectorSpace

/-! ### Permuting the vertices of a simplex -/

section Simplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Jacobian determinant of an affine map is the determinant of its linear part. -/
theorem det_fderiv_affineMap (F : E →ᵃ[ℝ] E) (x : E) :
    LinearMap.det (fderiv ℝ F x : E →ₗ[ℝ] E) = LinearMap.det F.linear := by
  have h : HasFDerivAt (F : E → E) (LinearMap.toContinuousLinearMap F.linear) x := by
    have h1 := ((LinearMap.toContinuousLinearMap F.linear).hasFDerivAt (x := x)).add_const (F 0)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    exact congrFun F.decomp y
  rw [h.fderiv]
  rfl

/-- Permuting the vertices of a simplex: let `b` be an affine basis of `E` (the vertices of a
simplex of full dimension) and `σ` a permutation of its index set.  An affine map `F` of `E`
with `F (b i) = b (σ i)` for all `i` preserves orientation exactly when `σ` is even. -/
theorem Orientation.preserves_affineMap_perm_iff (b : AffineBasis ι ℝ E) (σ : Equiv.Perm ι)
    (F : E →ᵃ[ℝ] E) (hF : ∀ i, F (b i) = b (σ i))
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).Preserves (Orientation.ofModel 𝓘(ℝ, E) o) F ↔
      Equiv.Perm.sign σ = 1 := by
  have hdet : ∀ x : E, LinearMap.det (fderiv ℝ F x : E →ₗ[ℝ] E) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) := fun x =>
    (det_fderiv_affineMap F x).trans (b.det_linear_of_apply_eq_perm σ F hF)
  constructor
  · intro h
    have h0 := (Orientation.preservesAt_ofModel_self_iff _ _ o).1 (h 0)
    rw [hdet] at h0
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · exact h1
    · rw [h1] at h0
      norm_num at h0
  · intro h x
    rw [Orientation.preservesAt_ofModel_self_iff, hdet, h]
    norm_num

/-- An affine map that permutes the vertices of a simplex by `σ` reverses orientation exactly
when `σ` is odd. -/
theorem Orientation.reverses_affineMap_perm_iff (b : AffineBasis ι ℝ E) (σ : Equiv.Perm ι)
    (F : E →ᵃ[ℝ] E) (hF : ∀ i, F (b i) = b (σ i))
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Orientation.ofModel 𝓘(ℝ, E) o).Reverses (Orientation.ofModel 𝓘(ℝ, E) o) F ↔
      Equiv.Perm.sign σ = -1 := by
  have hdet : ∀ x : E, LinearMap.det (fderiv ℝ F x : E →ₗ[ℝ] E) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) := fun x =>
    (det_fderiv_affineMap F x).trans (b.det_linear_of_apply_eq_perm σ F hF)
  constructor
  · intro h
    have h0 := (Orientation.preservesAt_ofModel_neg_iff _ _ o).1 (h 0)
    rw [hdet] at h0
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · rw [h1] at h0
      norm_num at h0
    · exact h1
  · intro h x
    rw [Orientation.preservesAt_ofModel_neg_iff, hdet, h]
    norm_num

/-- For every permutation `σ` of the vertices of a simplex there is an affine map inducing it,
and it preserves orientation exactly when `σ` is even. -/
theorem Orientation.exists_affineMap_perm_preserves_iff (b : AffineBasis ι ℝ E)
    (σ : Equiv.Perm ι) (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ F : E →ᵃ[ℝ] E, (∀ i, F (b i) = b (σ i)) ∧
      ((Orientation.ofModel 𝓘(ℝ, E) o).Preserves (Orientation.ofModel 𝓘(ℝ, E) o) F ↔
        Equiv.Perm.sign σ = 1) := by
  obtain ⟨F, hF⟩ := b.exists_affineMap_apply_eq_perm σ
  exact ⟨F, hF, Orientation.preserves_affineMap_perm_iff b σ F hF o⟩

end Simplex

/-! ### Maps of manifolds that are not vector spaces -/

section Curved

/-- The antipodal map of the sphere `Sⁿ`, `n ≥ 1`, preserves an orientation of the sphere exactly
when `n` is odd. -/
theorem Orientation.preserves_antipodal_unitSphere_iff (n : ℕ) (hn : 1 ≤ n)
    (o : Orientation (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    o.Preserves o (fun x => -x) ↔ Odd n := by
  rcases eq_sphereOrientation_or_eq_neg n hn o with rfl | rfl
  · exact preserves_neg_sphereOrientation_iff n
  · refine Iff.trans ?_ (preserves_neg_sphereOrientation_iff n)
    have h := Orientation.reverses_iff_neg_preserves (-sphereOrientation n) (sphereOrientation n)
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x)
    rw [Orientation.neg_neg_self] at h
    exact h

/-- The antipodal map of the sphere `Sⁿ`, `n ≥ 1`, reverses an orientation of the sphere exactly
when `n` is even. -/
theorem Orientation.reverses_antipodal_unitSphere_iff (n : ℕ) (hn : 1 ≤ n)
    (o : Orientation (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    o.Reverses o (fun x => -x) ↔ Even n := by
  have key : (sphereOrientation n).Reverses (sphereOrientation n)
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x) ↔ Even n := by
    have h1 : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x) =
        sphereEquiv (LinearIsometryEquiv.neg ℝ) := by
      funext x
      exact Subtype.ext (by simp)
    have h2 : LinearMap.det ((LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearEquiv :
          EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
        (-1) ^ (n + 1) := by
      have h3 : ((LinearIsometryEquiv.neg ℝ :
          EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearEquiv :
            EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
          (-1 : ℝ) • LinearMap.id := by
        ext v
        simp
      rw [h3, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    rw [h1, reverses_sphereEquiv_iff, h2]
    rcases Nat.even_or_odd n with hn | hn
    · have h4 : (-1 : ℝ) ^ (n + 1) = -1 := Odd.neg_one_pow hn.add_one
      rw [h4]
      exact ⟨fun _ => hn, fun _ => by norm_num⟩
    · have h4 : (-1 : ℝ) ^ (n + 1) = 1 := Even.neg_one_pow hn.add_one
      rw [h4]
      constructor
      · intro h
        norm_num at h
      · intro h
        exact absurd hn (Nat.not_odd_iff_even.2 h)
  rcases eq_sphereOrientation_or_eq_neg n hn o with rfl | rfl
  · exact key
  · refine Iff.trans ?_ key
    have h := Orientation.reverses_iff_neg_preserves (-sphereOrientation n)
      (-sphereOrientation n)
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x)
    rw [Orientation.neg_neg_self] at h
    exact h

/-- The reflection of `ℝⁿ⁺¹` in the hyperplane orthogonal to a nonzero vector carries the sphere
`Sⁿ` to itself, and for `n ≥ 1` its restriction reverses every orientation of the sphere.  For
`n = 1` these are the reflections of the circle in the lines through its centre. -/
theorem Orientation.exists_reverses_reflection_unitSphere (n : ℕ) (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (∀ x, (f x : EuclideanSpace ℝ (Fin (n + 1))) = (ℝ ∙ v)ᗮ.reflection x) ∧
        ∀ o : Orientation (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
          o.Reverses o f := by
  refine ⟨sphereEquiv (ℝ ∙ v)ᗮ.reflection, fun x => rfl, fun o => ?_⟩
  have hdet : LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) = -1 := by
    have h := Submodule.det_reflection (ℝ ∙ v)ᗮ
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h
    exact h
  have key : (sphereOrientation n).Reverses (sphereOrientation n)
      (sphereEquiv (ℝ ∙ v)ᗮ.reflection) := by
    rw [reverses_sphereEquiv_iff, hdet]
    norm_num
  rcases eq_sphereOrientation_or_eq_neg n hn o with rfl | rfl
  · exact key
  · have h := Orientation.reverses_iff_neg_preserves (-sphereOrientation n)
      (-sphereOrientation n) (sphereEquiv (ℝ ∙ v)ᗮ.reflection)
    rw [Orientation.neg_neg_self] at h
    exact h.2 key

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Orientation preservation passes to open subsets: let `U` and `V` be open subsets of oriented
manifolds, oriented so that the inclusions preserve orientation.  If a map `f : U → V` is the
restriction of a map `F` that is continuously differentiable at `z ∈ U` and preserves orientation
there, then `f` preserves orientation at `z`. -/
theorem Orientation.PreservesAt.restrict_opens {U : TopologicalSpace.Opens M}
    {V : TopologicalSpace.Opens M'} {oU : Orientation I U} {oV : Orientation I' V}
    {o : Orientation I M} {o' : Orientation I' M'} (hU : oU.Preserves o Subtype.val)
    (hV : oV.Preserves o' Subtype.val) {f : U → V} {F : M → M'}
    (hfF : ∀ w : U, (f w : M') = F w) {z : U} (hF : ContMDiffAt I I' 1 F z)
    (h : o.PreservesAt o' F z) : oU.PreservesAt oV f z := by
  rw [Orientation.eq_restrictOpens_of_preserves hU, Orientation.eq_restrictOpens_of_preserves hV]
  have hcomp : (Subtype.val : V → M') ∘ f = F ∘ (Subtype.val : U → M) := funext hfF
  have hf1 : ContMDiffAt I I' 1 f z := by
    have h1 : ContMDiffAt I I' 1 ((Subtype.val : V → M') ∘ f) z := by
      rw [hcomp]
      exact contMDiffAt_subtype_iff.2 hF
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp I I' 1) f Set.univ z).1 h1
  have hfd : MDifferentiableAt I I' f z := hf1.mdifferentiableAt one_ne_zero
  have hιU : MDifferentiableAt I I (Subtype.val : U → M) z :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hιV : MDifferentiableAt I' I' (Subtype.val : V → M') (f z) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hFd : MDifferentiableAt I I' F (z : M) := hF.mdifferentiableAt one_ne_zero
  have h1 : mfderiv I I' ((Subtype.val : V → M') ∘ f) z = mfderiv I I' f z := by
    rw [mfderiv_comp z hιV hfd, mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  have h2 : mfderiv I I' (F ∘ (Subtype.val : U → M)) z = mfderiv I I' F (z : M) := by
    rw [mfderiv_comp z hFd hιU, mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.comp_id _
  have h3 : mfderiv I I' f z = mfderiv I I' F (z : M) := by
    rw [← h1, ← h2, hcomp]
  obtain ⟨A, hA, hAo⟩ := h
  have hz : (f z : M') = F z := hfF z
  let g : M' → _root_.Orientation ℝ E' (Fin (finrank ℝ E')) := fun x => o'.toFun x
  have hg : g (f z : M') = g (F z) := congrArg g hz
  refine ⟨A, fun v => ?_, hAo.trans hg.symm⟩
  rw [h3]
  exact hA v

/-- The orientation-preserving isometries of the hyperbolic plane: on the upper half-plane, an
open subset of the complex plane, every map `z ↦ (a z + b) / (c z + d)` with real coefficients
and `a d - b c > 0` preserves each orientation of the half-plane. -/
theorem Orientation.preserves_linearFractional_upperHalfPlane (U : TopologicalSpace.Opens ℂ)
    (hU : ∀ z : ℂ, z ∈ U ↔ 0 < z.im) (oU : Orientation 𝓘(ℝ, ℂ) U) {a b c d : ℝ}
    (had : 0 < a * d - b * c) (f : U → U)
    (hf : ∀ z : U, (f z : ℂ) = (a * z + b) / (c * z + d)) : oU.Preserves oU f := by
  obtain ⟨o₀⟩ := nonempty_orientation_fin_finrank ℂ
  have hs : ((Orientation.ofModel 𝓘(ℝ, ℂ) o₀).restrictOpens U).Preserves
      (Orientation.ofModel 𝓘(ℝ, ℂ) o₀) Subtype.val :=
    (Orientation.ofModel 𝓘(ℝ, ℂ) o₀).restrictOpens_preserves U
  have hconn : PreconnectedSpace U := by
    have hset : (U : Set ℂ) = {z : ℂ | 0 < z.im} := Set.ext hU
    have hpre : IsPreconnected (U : Set ℂ) := by
      rw [hset]
      exact (convex_halfSpace_im_gt 0).isPreconnected
    exact isPreconnected_iff_preconnectedSpace.1 hpre
  have key : ((Orientation.ofModel 𝓘(ℝ, ℂ) o₀).restrictOpens U).Preserves
      ((Orientation.ofModel 𝓘(ℝ, ℂ) o₀).restrictOpens U) f := by
    intro z
    have hz : 0 < (z : ℂ).im := (hU z).1 z.2
    have hcd : (c : ℂ) * z + d ≠ 0 := by
      intro h0
      have him : c * (z : ℂ).im = 0 := by
        have := congrArg Complex.im h0
        simpa using this
      have hc : c = 0 := by
        rcases mul_eq_zero.1 him with h | h
        · exact h
        · exact absurd h hz.ne'
      have hd : d = 0 := by
        have := congrArg Complex.re h0
        simpa [hc] using this
      rw [hc, hd] at had
      simp at had
    have hadC : (a : ℂ) * d - b * c ≠ 0 := by
      have h1 : ((a * d - b * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 had.ne'
      simpa using h1
    have h1 : ContDiff ℝ 1 (fun w : ℂ => (a : ℂ) * w + b) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    have h2 : ContDiff ℝ 1 (fun w : ℂ => (c : ℂ) * w + d) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    have hinv : ContDiffAt ℝ 1 (fun w : ℂ => ((c : ℂ) * w + d)⁻¹) (z : ℂ) :=
      h2.contDiffAt.inv hcd
    have hF0 : ContDiffAt ℝ 1 (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d)) (z : ℂ) := by
      simp only [div_eq_mul_inv]
      exact h1.contDiffAt.mul hinv
    have hF : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
        (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d)) (z : ℂ) := hF0.contMDiffAt
    exact Orientation.PreservesAt.restrict_opens hs hs hf hF
      (Orientation.preservesAt_linearFractional hadC hcd o₀)
  rcases Orientation.eq_or_eq_neg_of_preconnectedSpace oU
    ((Orientation.ofModel 𝓘(ℝ, ℂ) o₀).restrictOpens U) with h | h
  · rw [h]
    exact key
  · rw [h]
    have h' := Orientation.reverses_iff_neg_preserves
      (-(Orientation.ofModel 𝓘(ℝ, ℂ) o₀).restrictOpens U)
      ((Orientation.ofModel 𝓘(ℝ, ℂ) o₀).restrictOpens U) f
    rw [Orientation.neg_neg_self] at h'
    exact h'.2 key

/-- The open interval `(-ε, ε)` of the real line with its standard orientation: when the line
carries the constant orientation `c`, the interval has an orientation for which the inclusion
into the line preserves orientation, and every orientation of the interval is this one or its
reverse. -/
theorem Orientation.exists_preserves_val_ioo {ε : ℝ} (U : TopologicalSpace.Opens ℝ)
    (hU : (U : Set ℝ) = Set.Ioo (-ε) ε) (c : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ∃ oU : Orientation 𝓘(ℝ, ℝ) U,
      oU.Preserves (Orientation.ofModel 𝓘(ℝ, ℝ) c) Subtype.val ∧
        ∀ o' : Orientation 𝓘(ℝ, ℝ) U, o' = oU ∨ o' = -oU := by
  have hconn : PreconnectedSpace U := by
    have hpre : IsPreconnected (U : Set ℝ) := by
      rw [hU]
      exact isPreconnected_Ioo
    exact isPreconnected_iff_preconnectedSpace.1 hpre
  exact ⟨(Orientation.ofModel 𝓘(ℝ, ℝ) c).restrictOpens U,
    (Orientation.ofModel 𝓘(ℝ, ℝ) c).restrictOpens_preserves U,
    fun o' => Orientation.eq_or_eq_neg_of_preconnectedSpace o' _⟩

end Curved

/-! ### Maps of the real line -/

/-- A function on the real line preserves orientation at a point exactly when its derivative
there is positive. -/
theorem Orientation.preservesAt_real_iff (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (f : ℝ → ℝ) (x : ℝ) :
    (Orientation.ofModel 𝓘(ℝ, ℝ) o).PreservesAt (Orientation.ofModel 𝓘(ℝ, ℝ) o) f x ↔
      0 < deriv f x := by
  rw [Orientation.preservesAt_ofModel_self_iff, det_fderiv_real]

/-- A function on the real line preserves orientation exactly when its derivative is positive
everywhere. -/
theorem Orientation.preserves_real_iff (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (f : ℝ → ℝ) :
    (Orientation.ofModel 𝓘(ℝ, ℝ) o).Preserves (Orientation.ofModel 𝓘(ℝ, ℝ) o) f ↔
      ∀ x, 0 < deriv f x :=
  forall_congr' fun x => Orientation.preservesAt_real_iff o f x

/-- A function on the real line reverses orientation exactly when its derivative is negative
everywhere. -/
theorem Orientation.reverses_real_iff (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (f : ℝ → ℝ) :
    (Orientation.ofModel 𝓘(ℝ, ℝ) o).Reverses (Orientation.ofModel 𝓘(ℝ, ℝ) o) f ↔
      ∀ x, deriv f x < 0 :=
  forall_congr' fun x => by
    rw [Orientation.preservesAt_ofModel_neg_iff, det_fderiv_real]

/-- The reflection `x ↦ -x` of the real line reverses orientation. -/
theorem Orientation.reverses_neg_real (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    (Orientation.ofModel 𝓘(ℝ, ℝ) o).Reverses (Orientation.ofModel 𝓘(ℝ, ℝ) o) fun x => -x := by
  rw [Orientation.reverses_real_iff]
  intro x
  simp

/-- The reflection `x ↦ -x` of the real line does not preserve orientation. -/
theorem Orientation.not_preserves_neg_real (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ¬ (Orientation.ofModel 𝓘(ℝ, ℝ) o).Preserves (Orientation.ofModel 𝓘(ℝ, ℝ) o) fun x => -x :=
  fun h => Orientation.not_preserves_and_reverses _ _ _ ⟨h, Orientation.reverses_neg_real o⟩

/-- The identity of the real line does not reverse orientation. -/
theorem Orientation.not_reverses_id_real (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ¬ (Orientation.ofModel 𝓘(ℝ, ℝ) o).Reverses (Orientation.ofModel 𝓘(ℝ, ℝ) o) id :=
  fun h => Orientation.not_preserves_and_reverses _ _ _ ⟨Orientation.preserves_id_self _, h⟩

/-- The squaring map of the real line preserves orientation exactly at the positive points. -/
theorem Orientation.preservesAt_sq_iff (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (x : ℝ) :
    (Orientation.ofModel 𝓘(ℝ, ℝ) o).PreservesAt (Orientation.ofModel 𝓘(ℝ, ℝ) o)
      (fun y => y ^ 2) x ↔ 0 < x := by
  rw [Orientation.preservesAt_real_iff]
  simp

/-- The squaring map of the real line reverses orientation exactly at the negative points. -/
theorem Orientation.preservesAt_neg_sq_iff (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (x : ℝ) :
    (Orientation.ofModel 𝓘(ℝ, ℝ) o).PreservesAt (-Orientation.ofModel 𝓘(ℝ, ℝ) o)
      (fun y => y ^ 2) x ↔ x < 0 := by
  rw [Orientation.preservesAt_ofModel_neg_iff, det_fderiv_real]
  simp only [differentiableAt_fun_id, deriv_fun_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, deriv_id'', mul_one]
  constructor <;> intro h <;> linarith

/-- The cubing map of the real line, a homeomorphism, preserves orientation at every point but
the origin, where its differential is not invertible. -/
theorem Orientation.preservesAt_cube_iff (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (x : ℝ) :
    (Orientation.ofModel 𝓘(ℝ, ℝ) o).PreservesAt (Orientation.ofModel 𝓘(ℝ, ℝ) o)
      (fun y => y ^ 3) x ↔ x ≠ 0 := by
  rw [Orientation.preservesAt_real_iff]
  simp only [differentiableAt_fun_id, deriv_fun_pow, Nat.cast_ofNat, deriv_id'', mul_one]
  constructor
  · intro h hx
    rw [hx] at h
    norm_num at h
  · intro hx
    have h2 : 0 < x ^ 2 := by positivity
    norm_num
    exact h2

/-- The squaring map of the real line does not preserve orientation. -/
theorem Orientation.not_preserves_sq (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ¬ (Orientation.ofModel 𝓘(ℝ, ℝ) o).Preserves (Orientation.ofModel 𝓘(ℝ, ℝ) o)
      fun y => y ^ 2 :=
  fun h => lt_irrefl (0 : ℝ) ((Orientation.preservesAt_sq_iff o 0).1 (h 0))

/-- The squaring map of the real line does not reverse orientation. -/
theorem Orientation.not_reverses_sq (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ¬ (Orientation.ofModel 𝓘(ℝ, ℝ) o).Reverses (Orientation.ofModel 𝓘(ℝ, ℝ) o)
      fun y => y ^ 2 :=
  fun h => lt_irrefl (0 : ℝ) ((Orientation.preservesAt_neg_sq_iff o 0).1 (h 0))

/-- A constant map of the real line preserves orientation at no point, whatever the
orientations. -/
theorem Orientation.not_preservesAt_const (o o' : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (c x : ℝ) :
    ¬ (Orientation.ofModel 𝓘(ℝ, ℝ) o).PreservesAt (Orientation.ofModel 𝓘(ℝ, ℝ) o')
      (fun _ => c) x := by
  rw [Orientation.preservesAt_ofModel_iff, det_fderiv_real]
  simp

/-! ### The Möbius strip -/

/-- The open Möbius strip has no orientation: a field of orientations of its tangent planes
that is locally constant in charts would come back reversed after one turn around the core. -/
theorem isEmpty_orientation_moebiusStrip : IsEmpty (Orientation 𝓘(ℝ, ℝ × ℝ) MoebiusStrip) :=
  ⟨fun o => MoebiusStrip.not_exists_coherent_orientation ⟨o.toFun, o.locally_const⟩⟩

/-- The open Möbius strip is not orientable. -/
theorem not_isOrientable_moebiusStrip : ¬ IsOrientableB 𝓘(ℝ, ℝ × ℝ) MoebiusStrip :=
  fun ⟨o⟩ => isEmpty_orientation_moebiusStrip.false o

/-- What the strip is, and that it is not orientable.  `MoebiusStrip` is the quotient of the
plane by the glide reflection `(x, y) ↦ (x + 1, -y)`: there is a quotient map `π` of the plane
onto it whose fibres are the orbits.  Its charts make `π` a local diffeomorphism: read in the
preferred chart at `π q₀`, the map `π` is near `q₀` a power of the glide reflection.  This
manifold has no orientation. -/
theorem exists_isQuotientMap_moebiusStrip_and_not_isOrientable :
    ∃ π : ℝ × ℝ → MoebiusStrip, Topology.IsQuotientMap π ∧
      (∀ q q', π q = π q' ↔ ∃ n : ℤ, q' = (q.1 + n, (-1 : ℝ) ^ n * q.2)) ∧
      (∀ q₀, ∃ n : ℤ, ∀ᶠ q in 𝓝 q₀,
        chartAt (ℝ × ℝ) (π q₀) (π q) = (q.1 - n, (-1 : ℝ) ^ n * q.2)) ∧
      ¬ IsOrientableB 𝓘(ℝ, ℝ × ℝ) MoebiusStrip := by
  refine ⟨MoebiusStrip.proj, MoebiusStrip.isQuotientMap_proj,
    fun q q' => MoebiusStrip.proj_eq_proj_iff, fun q₀ => ?_, not_isOrientable_moebiusStrip⟩
  obtain ⟨n, hn⟩ := MoebiusStrip.eventuallyEq_chart_proj
    (chart_mem_atlas (ℝ × ℝ) (MoebiusStrip.proj q₀)) (mem_chart_source (ℝ × ℝ) _)
  exact ⟨n, hn⟩

/-! ### Separate components, boundary points -/

/-- The unit segment is orientable.  Its preferred chart is `s ↦ s` at the points other than `1`
and `s ↦ 1 - s` at `1`, a point that the first chart does not contain, and the change between the
two charts reverses the direction. -/
theorem isOrientable_unitInterval : IsOrientableB (𝓡∂ 1) unitInterval :=
  ⟨Orientation.icc 0 1⟩

/-- On two disjoint open subintervals the orientation may be chosen separately. -/
theorem Orientation.exists_of_two_components (U : TopologicalSpace.Opens ℝ)
    (h0 : (0 : ℝ) ∉ U) (c : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ∃ o : Orientation 𝓘(ℝ, ℝ) U,
      ∀ x : U, o.toFun x = if 0 < (x : ℝ) then c else -c := by
  refine ⟨⟨fun x => if 0 < (x : ℝ) then c else -c, fun x₀ => ?_⟩, fun _ => rfl⟩
  have hx₀ : (x₀ : ℝ) ≠ 0 := fun h => h0 (h ▸ x₀.2)
  have hev : ∀ᶠ x : U in 𝓝 x₀, (0 < (x : ℝ) ↔ 0 < (x₀ : ℝ)) := by
    rcases lt_or_gt_of_ne hx₀ with h | h
    · filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_lt_nhds h)]
        with x hx
      exact ⟨fun h' => absurd h' hx.not_gt, fun h' => absurd h' h.not_gt⟩
    · filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_gt_nhds h)]
        with x hx
      exact ⟨fun _ => h, fun _ => hx⟩
  filter_upwards [hev] with x hx
  refine ⟨LinearEquiv.refl ℝ ℝ, fun v => ?_, ?_⟩
  · rw [tangentCoordChange_opens]
    exact (tangentCoordChange_modelSpace 𝓘(ℝ, ℝ) (x : ℝ) (x₀ : ℝ) v).symm
  · simp only [hx]
    exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := ℝ) _) _

/-- The square of the coordinate of the half-line is singular at the boundary point only, so it
does not preserve orientation. -/
theorem Orientation.not_preserves_sq_halfLine (o : Orientation (𝓡∂ 1) (EuclideanHalfSpace 1))
    (o' : Orientation 𝓘(ℝ, ℝ) ℝ) :
    ¬ o.Preserves o' fun p => p.1 0 ^ 2 := by
  let p₀ : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
  intro h
  obtain ⟨A, hA, -⟩ := h p₀
  have hd : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun p : EuclideanHalfSpace 1 => p.1 0 ^ 2) p₀
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    refine ⟨?_, ?_⟩
    · exact ((continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).pow 2 |>.continuousAt
    · have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) => v 0 ^ 2)
          (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
        have hp := (EuclideanSpace.proj (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := 0)
        simpa [pow_two] using hp.fun_mul hp
      refine (hg.hasFDerivWithinAt).congr ?_ ?_
      · rintro v ⟨p, rfl⟩
        have hl : (𝓡∂ 1).symm ((𝓡∂ 1) p) = p := (𝓡∂ 1).left_inv p
        simp [writtenInExtChartAt, chartAt_self_eq]
        exact congrArg (fun q : EuclideanHalfSpace 1 => q.1 0 ^ 2) hl
      · have h₀ : (𝓡∂ 1).symm (0 : EuclideanSpace ℝ (Fin 1)) = p₀ := (𝓡∂ 1).left_inv p₀
        simp [writtenInExtChartAt, p₀, chartAt_self_eq, h₀]
  have hv : A (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := by
    erw [hA, hd.mfderiv]; rfl
  have h0 := A.map_eq_zero_iff.1 hv
  have h1 : ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) 0 = 0 :=
    (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0).trans rfl
  simp at h1

end Manifold
