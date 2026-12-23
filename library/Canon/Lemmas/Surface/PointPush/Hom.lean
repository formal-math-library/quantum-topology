/-
The point-pushing map is a group homomorphism.
-/
import Canon.Surface.PointPush.Map
import Canon.Lemmas.Surface.PointPush.Torus

/-!
# The point-pushing homomorphism

Let `S` be a finite-dimensional Hausdorff smooth manifold, with or without boundary, with an
orientation `o` and an interior point `x₀`.  This file collects, for the map
`Surface.Mod.pointPush` itself, the consequences of the existence and uniqueness of point
pushes.

## Main statements

* `Surface.Mod.isPointPush_iff_exists_isPushAlong`: a mapping class is a point push along a
  class exactly when it is the class of a diffeomorphism pushing the marked point along it.
* `Surface.Mod.isPointPush_pointPush`: the value of `Surface.Mod.pointPush` at a class is a point
  push along that class; `Surface.Mod.IsPointPush.eq_pointPush`: it is the only one;
  `Surface.IsPushAlong.mk_eq_pointPush`: it is the class of every diffeomorphism pushing the
  marked point along the class.
* `Surface.Mod.pointPush_one`, `Surface.Mod.pointPush_mul`: the point-pushing map is
  multiplicative; `Surface.Mod.pointPushHom` is the homomorphism.
* `Surface.Mod.pointPush_torus`: the point-pushing map of the torus is trivial.
-/

open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {x₀ : S}

/-- The mapping class of a diffeomorphism that pushes the marked point along a class is a point
push along that class. -/
theorem IsPushAlong.isPointPush {γ : FundamentalGroup S x₀} {f : diffeoGroup o {x₀}}
    (h : IsPushAlong o x₀ γ f) : Mod.IsPointPush o x₀ γ (QuotientGroup.mk f) := by
  obtain ⟨F, hF, hFs, hF0, hF1, q, hq, hγ⟩ := h
  have h₁ : F 1 ∈ diffeoGroup o {x₀} := hF1 ▸ f.2
  exact ⟨F, hF, hFs, hF0, h₁, q, hq, congrArg QuotientGroup.mk (Subtype.ext hF1), hγ⟩

/-- A mapping class is a point push along a class exactly when it is the class of a
diffeomorphism that pushes the marked point along that class. -/
theorem Mod.isPointPush_iff_exists_isPushAlong {γ : FundamentalGroup S x₀} {φ : Mod o {x₀}} :
    Mod.IsPointPush o x₀ γ φ ↔
      ∃ f : diffeoGroup o {x₀}, IsPushAlong o x₀ γ f ∧ QuotientGroup.mk f = φ := by
  constructor
  · rintro ⟨F, hF, hFs, hF0, h₁, q, hq, hφ, hγ⟩
    exact ⟨⟨F 1, h₁⟩, ⟨F, hF, hFs, hF0, rfl, q, hq, hγ⟩, hφ⟩
  · rintro ⟨f, hf, rfl⟩
    exact hf.isPointPush

end Surface

namespace Surface.Mod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (x₀ : S) (hx₀ : I.IsInteriorPoint x₀)

/-- The value of the point-pushing map at a class is a point push along that class. -/
theorem isPointPush_pointPush (γ : FundamentalGroup S x₀) :
    IsPointPush o x₀ γ (pointPush o x₀ hx₀ γ) :=
  (exists_isPushAlong o hx₀ γ).choose_spec.isPointPush

variable {o x₀} in
/-- A point push along a class is the value of the point-pushing map at that class. -/
theorem IsPointPush.eq_pointPush {γ : FundamentalGroup S x₀} {φ : Mod o {x₀}}
    (h : IsPointPush o x₀ γ φ) : φ = pointPush o x₀ hx₀ γ :=
  h.unique_of_isInteriorPoint hx₀ (isPointPush_pointPush o x₀ hx₀ γ)

variable {o x₀} in
/-- The value of the point-pushing map at a class is the mapping class of every diffeomorphism
that pushes the marked point along that class: the map does not depend on the diffeomorphism
chosen in its definition. -/
theorem _root_.Surface.IsPushAlong.mk_eq_pointPush {γ : FundamentalGroup S x₀}
    {f : diffeoGroup o {x₀}} (h : IsPushAlong o x₀ γ f) :
    QuotientGroup.mk f = pointPush o x₀ hx₀ γ :=
  h.isPointPush.eq_pointPush hx₀

/-- The point push along the trivial class is the identity class. -/
theorem pointPush_one : pointPush o x₀ hx₀ 1 = 1 :=
  ((isPointPush_one_one o x₀).eq_pointPush hx₀).symm

/-- The point-pushing map is multiplicative. -/
theorem pointPush_mul (γ γ' : FundamentalGroup S x₀) :
    pointPush o x₀ hx₀ (γ * γ') = pointPush o x₀ hx₀ γ * pointPush o x₀ hx₀ γ' :=
  (((isPointPush_pointPush o x₀ hx₀ γ').mul
    (isPointPush_pointPush o x₀ hx₀ γ)).eq_pointPush hx₀).symm

/-- The point-pushing homomorphism from the fundamental group at an interior point to the
mapping class group of the manifold with that point marked. -/
noncomputable def pointPushHom : FundamentalGroup S x₀ →* Mod o {x₀} where
  toFun := pointPush o x₀ hx₀
  map_one' := pointPush_one o x₀ hx₀
  map_mul' := pointPush_mul o x₀ hx₀

/-- The point-pushing homomorphism is the point-pushing map. -/
theorem pointPushHom_apply (γ : FundamentalGroup S x₀) :
    pointPushHom o x₀ hx₀ γ = pointPush o x₀ hx₀ γ :=
  rfl

/-- The point push along the inverse class is the inverse mapping class. -/
theorem pointPush_inv (γ : FundamentalGroup S x₀) :
    pointPush o x₀ hx₀ γ⁻¹ = (pointPush o x₀ hx₀ γ)⁻¹ :=
  map_inv (pointPushHom o x₀ hx₀) γ

/-- The point push along a power of a class is the power of the mapping class. -/
theorem pointPush_pow (γ : FundamentalGroup S x₀) (n : ℕ) :
    pointPush o x₀ hx₀ (γ ^ n) = pointPush o x₀ hx₀ γ ^ n :=
  map_pow (pointPushHom o x₀ hx₀) γ n

/-- The point-pushing map of the torus is trivial: the translations of the torus undo the motion
of the marked point. -/
theorem pointPush_torus (x₀ : Circle × Circle)
    (hx₀ : ((𝓡 1).prod (𝓡 1)).IsInteriorPoint x₀) (γ : FundamentalGroup (Circle × Circle) x₀) :
    pointPush torusOrientation x₀ hx₀ γ = 1 := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, hφ, -⟩ := isPointPush_pointPush torusOrientation x₀ hx₀ γ
  rw [← hφ]
  exact (QuotientGroup.eq_one_iff _).2 (Torus.smoothIsotopicThrough_one_of_isotopy hF hFs hF0
    (apply_eq_of_mem_diffeoGroup_singleton h1))

end Surface.Mod
