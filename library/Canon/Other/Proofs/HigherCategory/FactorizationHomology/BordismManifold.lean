import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedSubmanifold
import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Framed bordisms as framed manifolds

A family of framed bordisms over the point lies in some `ℝ^N × ℝ^n`, where it is a framed
submanifold. Bordisms of dimension below `n` are already thickened to `n`-manifolds in this model.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {n : ℕ} {k : Fin n → ℕ}

variable {I : IntervalGrid k 0} {T : Set (Point n 0)}

open scoped Classical in
/-- The least `N` such that a family lies in `ℝ^N × ℝ^n` as a family of submanifolds. -/
noncomputable def IsBordismFamily.ambientDim (hT : IsBordismFamily I T) : ℕ :=
  Nat.find hT.exists_chart

/-- The unique parameter of a family over the point. -/
noncomputable def point₀ : TopologicalSimplex 0 :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp⟩

theorem eq_point₀ (s : TopologicalSimplex 0) : s = point₀ := by
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [Fin.eq_zero i]
  simpa [point₀] using s.2.2

/-- The points of the manifold of a family over the point, in `ℝ^N × ℝ^n`. -/
def IsBordismFamily.points (hT : IsBordismFamily I T) :
    Set ((Fin hT.ambientDim → ℝ) × (Fin n → ℝ)) :=
  {v | (inclLinear n hT.ambientDim v, point₀) ∈ T}

theorem IsBordismFamily.image_points (hT : IsBordismFamily I T) :
    inclLinear n hT.ambientDim '' hT.points = fibre T point₀ := by
  classical
  refine subset_antisymm (image_subset_iff.2 fun v hv ↦ hv) fun e he ↦ ?_
  obtain ⟨⟨v, s⟩, hq⟩ := exists_inclPoint ((Nat.find_spec hT.exists_chart).1 _ he)
  rw [inclPoint_eq] at hq
  have hv : inclLinear n hT.ambientDim v = e := congrArg Prod.fst hq
  refine ⟨v, ?_, hv⟩
  show (inclLinear n hT.ambientDim v, point₀) ∈ T
  rw [hv]
  exact he

theorem IsBordismFamily.span_tangentCone (hT : IsBordismFamily I T) (p : hT.points) :
    (Submodule.span ℝ (tangentConeAt ℝ hT.points p.1)).map
        (inclLinear n hT.ambientDim).toLinearMap =
      verticalTangent T (inclLinear n hT.ambientDim p.1, point₀) := by
  rw [verticalTangent, ← hT.image_points,
    tangentConeAt_image _ _ (projLinear_inclLinear) hT.points, Submodule.map_span]
  rfl

variable {a : SimplexCategory}

/-- The framing vectors in `ℝ^N × ℝ^n`. -/
noncomputable def IsBordismFamily.vec {k : Fin n → ℕ} {I : IntervalGrid k (SimplexCategory.mk 0).len}
    {T : Set (Point n (SimplexCategory.mk 0).len)} (hT : IsBordismFamily I T)
    (φ : Framing (a := SimplexCategory.mk 0) T) (p : hT.points) (i : Fin n) :
    (Fin hT.ambientDim → ℝ) × (Fin n → ℝ) :=
  projLinear n _ (φ.vec ⟨(inclLinear n _ p.1, point₀), p.2⟩ i)

theorem IsBordismFamily.inclLinear_vec {k : Fin n → ℕ}
    {I : IntervalGrid k (SimplexCategory.mk 0).len} {T : Set (Point n (SimplexCategory.mk 0).len)}
    (hT : IsBordismFamily I T) (φ : Framing (a := SimplexCategory.mk 0) T) (p : hT.points)
    (i : Fin n) :
    inclLinear n _ (hT.vec φ p i) = φ.vec ⟨(inclLinear n _ p.1, point₀), p.2⟩ i := by
  have h : φ.vec ⟨(inclLinear n _ p.1, point₀), p.2⟩ i ∈
      verticalTangent T (inclLinear n hT.ambientDim p.1, point₀) :=
    φ.span_eq ⟨(inclLinear n _ p.1, point₀), p.2⟩ ▸ Submodule.subset_span (mem_range_self i)
  rw [← hT.span_tangentCone p] at h
  obtain ⟨v, -, hv⟩ := h
  rw [IsBordismFamily.vec, ← hv]
  exact congrArg _ (projLinear_inclLinear v)

/-- The manifold `M` of a framed bordism `(M, F, I)` with its framing, as a framed `n`-manifold:
in this model every bordism has an `n`-dimensional manifold, those of lower dimension being
thickened. The bordism is a family over the point, and the manifold lies in the least `ℝ^N × ℝ^n`
containing it as a submanifold.


-/
noncomputable def IsBordismFamily.thickenedManifold {k : Fin n → ℕ}
    {I : IntervalGrid k (SimplexCategory.mk 0).len} {T : Set (Point n (SimplexCategory.mk 0).len)}
    (hT : IsBordismFamily I T) (φ : Framing (a := SimplexCategory.mk 0) T) :
    FramedSubmanifold n ((Fin hT.ambientDim → ℝ) × (Fin n → ℝ)) where
  carrier := hT.points
  isSubmanifold := by
    classical
    have h := (Nat.find_spec hT.exists_chart).2.preimage
      (continuous_const (X := PUnit.{1}) (y := point₀))
    have e : hT.points ×ˢ (univ : Set PUnit.{1}) =
        Prod.map id (fun _ : PUnit.{1} ↦ point₀) ⁻¹' (inclPoint hT.ambientDim ⁻¹' T) := by
      ext q
      show q.1 ∈ hT.points ∧ q.2 ∈ univ ↔ inclPoint _ (q.1, point₀) ∈ T
      rw [inclPoint_eq, and_iff_left (mem_univ _)]
      rfl
    rw [e]
    exact h
  vec := hT.vec φ
  continuous_vec := continuous_pi fun i ↦ (projLinear n _).continuous.comp
    ((continuous_apply i).comp (φ.continuous_vec.comp
      ((((inclLinear n _).continuous.comp continuous_subtype_val).prodMk
        continuous_const).subtype_mk _)))
  linearIndependent p := LinearIndependent.of_comp (inclLinear n _).toLinearMap (by
    simpa [Function.comp_def, hT.inclLinear_vec φ p] using φ.linearIndependent _)
  span_eq p := by
    refine Submodule.map_injective_of_injective
      (f := (inclLinear n hT.ambientDim).toLinearMap)
      (Function.LeftInverse.injective (projLinear_inclLinear)) ?_
    rw [hT.span_tangentCone p, Submodule.map_span, ← Set.range_comp]
    refine Eq.trans ?_ (φ.span_eq ⟨(inclLinear n _ p.1, point₀), p.2⟩)
    exact congrArg _ (congrArg range (funext (hT.inclLinear_vec φ p)))

end Canon.Bordism
