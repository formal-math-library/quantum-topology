/-
Elliptic complexes of fields on the line are contractible on the fields that vanish near a point.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.FlatComplex
import Canon.Lemmas.RefinedNotions.LocalConstancy.IntegralOperator
import Canon.Lemmas.RefinedNotions.LocalConstancy.LineSplitting

/-!
# Contractions on the line

On the line an elliptic complex is a complex of differential operators whose leading coefficients
split.  So it is contractible on the fields that vanish near a given point, by an operator that
looks no further than from this point to the point of evaluation, and its linear functionals shrink
on balls.

## Main results

* `BVTheory.IsEllipticComplex.exists_isLineContraction`: the contraction.
* `BVTheory.IsEllipticComplex.shrinksOnBalls`: linear functionals on balls.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter RefinedNotions.FlatLine

noncomputable section

namespace BVTheory

variable {E : FieldBundle 1 (EuclideanSpace ℝ (Fin 1))} {Q : FieldOp E} {a : ℝ} {N : ℕ}

/-- A map of the line as a map of the one-dimensional Euclidean space. -/
def flatField : flatMaps N a →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) → Fin N → ℝ where
  toFun v x := v.1 (x 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of the map at a point. -/
theorem flatField_apply (v : flatMaps N a) (x : EuclideanSpace ℝ (Fin 1)) :
    flatField v x = v.1 (x 0) := rfl

/-- The map is smooth. -/
theorem contMDiff_flatField (v : flatMaps N a) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin N → ℝ) ∞ (flatField v) :=
  (v.2.1.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).contMDiff

/-- The map determines the map of the line. -/
theorem flatField_injective : Function.Injective (flatField (N := N) (a := a)) :=
  fun v w h => Subtype.ext <| funext fun t => by
    simpa [flatField_apply] using congrFun h (linePoint t)

/-- The components of degree `p + 1` of the differential come from those of degree `p`. -/
theorem IsEllipticComplex.degreeMatrix_mulVec_apply (hQ : IsEllipticComplex Q) (p : ℤ)
    {u : EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (x : EuclideanSpace ℝ (Fin 1)) :
    degreeMatrix E (p + 1) *ᵥ Q u x = Q.onDegree p u x := by
  rw [← hQ.degreeMatrix_onDegree p hu]
  funext b
  rw [degreeMatrix_mulVec, degreeMatrix_mulVec]
  split_ifs with hb
  · obtain ⟨r, hr⟩ := hQ.isFieldOperator.isDiffOp
    have h1 := contMDiff_degreeMatrix_mulVec p hu
    have h := hr.map_add _ (u - fun y => degreeMatrix E p *ᵥ u y) h1 (hu.sub h1)
    rw [add_sub_cancel] at h
    rw [h, onDegree_eq]
    refine add_eq_left.2 (hQ.isFieldOperator.apply_eq_zero _ (hu.sub h1) b x fun y c hc => ?_)
    simp [degreeMatrix_mulVec, show E.degree c = p by omega]
  · rfl

/-- **An elliptic complex on the line has contractions** with any base point. -/
theorem IsEllipticComplex.exists_isLineContraction (hQ : IsEllipticComplex Q) (a : ℝ) :
    ∃ h, IsLineContraction Q a h := by
  obtain ⟨r, A, τ, hA, hτs, hform, hτd, hτP⟩ := hQ.exists_line_splitting
  let A' : ℤ → ℕ → smoothMatrices E.size := fun p k => ⟨A p k, hA p k⟩
  let π : ℤ → smoothMatrices E.size := fun p =>
    ⟨fun _ => degreeMatrix E p, fun _ _ => contDiff_const⟩
  let P : smoothMatrices E.size := ⟨fun t => E.proj (linePoint t), fun i j =>
    (contMDiff_iff_contDiff.1 (E.contMDiff_proj i j)).comp contDiff_linePoint⟩
  let q : Module.End ℝ (flatMaps E.size a) := ∑ p ∈ Finset.univ.image E.degree,
    ∑ k ∈ Finset.range (r p + 1), multiply (A' p k) * derivative ^ k
  have hq1 : ∀ p v, flatField ((∑ k ∈ Finset.range (r p + 1), multiply (A' p k) * derivative ^ k :
      Module.End ℝ (flatMaps E.size a)) v) = Q.onDegree p (flatField v) := fun p v => by
    funext x
    rw [← linePoint_self x, linePoint, hform p _ (contMDiff_flatField v)]
    simp [flatField_apply, derivative_pow_apply, A']
  have hq : ∀ v, flatField (q v) = Q (flatField v) := fun v => by
    rw [← hQ.sum_onDegree (contMDiff_flatField v), LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun p _ => hq1 p v
  have hP : ∀ v : flatMaps E.size a, flatField (multiply P v) = E.projectField (flatField v) :=
    fun v => funext fun x => by simp [flatField_apply, FieldBundle.projectField, P, linePoint_self]
  have hπ : ∀ p, ∀ v : flatMaps E.size a, flatField (multiply (π p) v) =
      fun y => degreeMatrix E p *ᵥ flatField v y := fun p v => rfl
  have ext : ∀ {X Y : Module.End ℝ (flatMaps E.size a)}, (∀ v, flatField (X v) = flatField (Y v)) →
      X = Y := fun h => LinearMap.ext fun v => flatField_injective (h v)
  have hqπ : ∀ p, q * multiply (π p) =
      ∑ k ∈ Finset.range (r p + 1), multiply (A' p k) * derivative ^ k := fun p => ext fun v => by
    rw [Module.End.mul_apply, hq, hπ, hq1, onDegree_eq]
  have hπq : ∀ p, multiply (π (p + 1)) * q = q * multiply (π p) := fun p => ext fun v => by
    rw [hqπ, hq1, Module.End.mul_apply, hπ, hq]
    exact funext (hQ.degreeMatrix_mulVec_apply p (contMDiff_flatField v))
  have hτ : ∀ p, π p * ⟨τ, hτs⟩ = ⟨τ, hτs⟩ * π (p + 1) := fun p => Subtype.ext <| funext fun t => by
    refine Matrix.ext fun i j => ?_
    change (degreeMatrix E p * τ t) i j = (τ t * degreeMatrix E (p + 1)) i j
    rw [degreeMatrix, degreeMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : E.degree j = E.degree i + 1
    · simp [hij]
    · simp [hτd t i j hij]
  obtain ⟨M, h, ⟨R, hR, rfl⟩, hh⟩ := exists_contraction (S := Finset.univ.image E.degree) (P := P)
    (fun p => multiply_mul_primitive _) hqπ hπq hτ
    (Subtype.ext <| funext fun t => .trans (by simp [A']) (hτP t))
    (ext fun v => by
      rw [Module.End.mul_apply, hP, hq]
      exact hQ.isFieldOperator.projectField_apply _ (contMDiff_flatField v))
    (ext fun v => by
      rw [Module.End.mul_apply, hq, hP, hq]
      exact hQ.isFieldOperator.apply_projectField _ (contMDiff_flatField v))
    (ext fun v => by
      rw [Module.End.mul_apply, hq, hq, hQ.apply_apply _ (contMDiff_flatField v)]
      rfl)
    (Subtype.ext <| funext fun t => E.proj_mul_proj _)
  obtain ⟨k, c, β, rfl⟩ := exists_eq_sum hR
  refine BVTheory.exists_isLineContraction (B := M.1) (c := fun i => (c i).1)
    (β := fun i => (β i).1) hQ.isFieldOperator M.2 (fun i => (c i).2) (fun i => (β i).2)
    fun u hu h0 => ?_
  have hI : ∀ v : flatMaps E.size a, integralOperator a M.1 (fun i => (c i).1) (fun i => (β i).1)
      (flatField v) = flatField ((multiply M + ∑ i, rankOne (c i) (β i) :
        Module.End ℝ (flatMaps E.size a)) v) := fun v => funext fun x => by
    simp [integralOperator, flatField_apply, rankOne_apply]
  obtain ⟨v, rfl⟩ : ∃ v : flatMaps E.size a, flatField v = u :=
    ⟨⟨fun t => u (linePoint t), (contMDiff_iff_contDiff.1 hu).comp contDiff_linePoint,
      contDiff_linePoint.continuous.continuousAt.eventually h0⟩,
      funext fun x => congrArg u (linePoint_self x)⟩
  rw [hI, ← hq, ← hq, hI, ← map_add, ← hP, ← hh]
  rfl

/-- **Linear functionals of an elliptic complex on the line shrink on balls.**  The statement is the
conclusion of `shrinksOnBalls_of_isLineContraction` for `Q`. -/
theorem IsEllipticComplex.shrinksOnBalls (hQ : IsEllipticComplex Q) :
    type_of% (shrinksOnBalls_of_isLineContraction hQ.isFieldOperator hQ.apply_apply
      hQ.exists_isLineContraction) :=
  shrinksOnBalls_of_isLineContraction hQ.isFieldOperator hQ.apply_apply hQ.exists_isLineContraction

end BVTheory
