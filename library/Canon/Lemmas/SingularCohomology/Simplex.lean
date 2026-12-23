/-
Singular simplices of a topological space as continuous maps, and affine singular simplices.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Path

/-!
# Singular simplices given by continuous maps

Mathlib's singular simplicial set `TopCat.toSSet.obj (TopCat.of X)` has as `n`-simplices the
continuous maps from the standard simplex `stdSimplex ℝ (Fin (n + 1))` to `X`, up to the
equivalence `TopCat.toSSetObjEquiv`.  This file gives the simplex of a continuous map, its
faces, and the simplices that are needed to compare singular cochains of degree one with
functions on paths: points, segments and triangles read through a continuous map out of a real
topological vector space, and the `1`-simplex of a path.

## Main definitions

* `SingularSimplex.ofMap f`: the singular simplex of a continuous map `f`.
* `SingularSimplex.affine p`: the affine map from the standard simplex with vertices `p i`.
* `SingularSimplex.point`, `SingularSimplex.seg`, `SingularSimplex.tri`: singular simplices of
  dimension `0`, `1`, `2` obtained from points of a vector space and a continuous map.
* `SingularSimplex.ofPath γ`: the singular `1`-simplex of a path.
* `SingularSimplex.edgePath e`: the path of a singular `1`-simplex.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SingularSimplex

variable {X : Type u} [TopologicalSpace X]

/-- The singular `n`-simplex of `X` given by a continuous map from the standard simplex. -/
noncomputable def ofMap {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm f

/-- The continuous map from the standard simplex underlying a singular `n`-simplex of `X`. -/
noncomputable def toMap {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    C(stdSimplex ℝ (Fin (n + 1)), X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) s

/-- A singular simplex is the simplex of its underlying continuous map. -/
@[simp]
theorem ofMap_toMap {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ofMap (toMap s) = s :=
  Equiv.symm_apply_apply _ _

/-- The continuous map underlying the simplex of `f` is `f`. -/
@[simp]
theorem toMap_ofMap {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    toMap (ofMap f) = f :=
  Equiv.apply_symm_apply _ _

/-- The `i`-th face of the simplex of `f` is the simplex of `f` composed with the `i`-th face
inclusion of standard simplices. -/
theorem δ_ofMap {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 2)), X)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (ofMap f) =
      ofMap (f.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩) :=
  rfl

section Affine

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The affine map from the standard `n`-simplex to `E` with prescribed images of the
vertices: barycentric coordinates `s` go to `∑ i, s i • p i`. -/
def affine {n : ℕ} (p : Fin (n + 1) → E) : C(stdSimplex ℝ (Fin (n + 1)), E) where
  toFun s := ∑ i, s i • p i
  continuous_toFun := by
    refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ continuous_const
    exact (continuous_apply i).comp continuous_subtype_val

/-- The value of the affine map with vertices `p` at barycentric coordinates `s`. -/
theorem affine_apply {n : ℕ} (p : Fin (n + 1) → E) (s : stdSimplex ℝ (Fin (n + 1))) :
    affine p s = ∑ i, s i • p i := rfl

/-- Precomposing the affine map with vertices `p` with the map of standard simplices induced
by `f` on vertices gives the affine map with vertices `p ∘ f`. -/
theorem affine_map {m n : ℕ} (p : Fin (n + 1) → E) (f : Fin (m + 1) → Fin (n + 1))
    (z : stdSimplex ℝ (Fin (m + 1))) :
    affine p (stdSimplex.map f z) = affine (p ∘ f) z := by
  classical
  simp only [affine_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_smul, Function.comp_apply]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun k => {f k})]
  · simp
  · intro j k
    simp [eq_comm]

/-- The affine singular simplex with vertices `p`, read through the continuous map `g`. -/
noncomputable def affineSimplex (g : C(E, X)) {n : ℕ} (p : Fin (n + 1) → E) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  ofMap (g.comp (affine p))

/-- The `i`-th face of an affine singular simplex is the affine singular simplex on the
vertices other than the `i`-th. -/
theorem δ_affineSimplex (g : C(E, X)) {n : ℕ} (p : Fin (n + 2) → E) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (affineSimplex g p) =
      affineSimplex g (p ∘ i.succAbove) := by
  rw [affineSimplex, δ_ofMap, affineSimplex]
  congr 1
  ext z
  exact congrArg g (affine_map p i.succAbove z)

/-- The singular `0`-simplex at the image under `g` of a point. -/
noncomputable def point (g : C(E, X)) (P : E) : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ :=
  affineSimplex g ![P]

/-- The singular `1`-simplex obtained by reading the segment from `P` to `Q` through `g`. -/
noncomputable def seg (g : C(E, X)) (P Q : E) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  affineSimplex g ![P, Q]

/-- The singular `2`-simplex obtained by reading the triangle `P₀ P₁ P₂` through `g`. -/
noncomputable def tri (g : C(E, X)) (P₀ P₁ P₂ : E) : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ :=
  affineSimplex g ![P₀, P₁, P₂]

/-- The face of a triangle opposite to its vertex `0`. -/
theorem δ_zero_tri (g : C(E, X)) (P₀ P₁ P₂ : E) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 (tri g P₀ P₁ P₂) = seg g P₁ P₂ := by
  rw [tri, δ_affineSimplex, seg]
  exact congrArg (affineSimplex g) (by funext i; fin_cases i <;> rfl)

/-- The face of a triangle opposite to its vertex `1`. -/
theorem δ_one_tri (g : C(E, X)) (P₀ P₁ P₂ : E) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 (tri g P₀ P₁ P₂) = seg g P₀ P₂ := by
  rw [tri, δ_affineSimplex, seg]
  exact congrArg (affineSimplex g) (by funext i; fin_cases i <;> rfl)

/-- The face of a triangle opposite to its vertex `2`. -/
theorem δ_two_tri (g : C(E, X)) (P₀ P₁ P₂ : E) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 2 (tri g P₀ P₁ P₂) = seg g P₀ P₁ := by
  rw [tri, δ_affineSimplex, seg]
  exact congrArg (affineSimplex g) (by funext i; fin_cases i <;> rfl)

/-- The end point of a segment. -/
theorem δ_zero_seg (g : C(E, X)) (P Q : E) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 (seg g P Q) = point g Q := by
  rw [seg, δ_affineSimplex, point]
  exact congrArg (affineSimplex g) (by funext i; fin_cases i; rfl)

/-- The starting point of a segment. -/
theorem δ_one_seg (g : C(E, X)) (P Q : E) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 (seg g P Q) = point g P := by
  rw [seg, δ_affineSimplex, point]
  exact congrArg (affineSimplex g) (by funext i; fin_cases i; rfl)

end Affine

section Path

/-- The affine coordinate `s ↦ s 1` on the standard `1`-simplex, as the affine map to `ℝ` with
vertices `0` and `1`. -/
theorem affine_zero_one (s : stdSimplex ℝ (Fin 2)) : affine ![(0 : ℝ), 1] s = s 1 := by
  simp [affine_apply, Fin.sum_univ_two]

/-- The value of an affine map of the standard `1`-simplex. -/
theorem affine_pair {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (P Q : E) (s : stdSimplex ℝ (Fin 2)) :
    affine ![P, Q] s = (1 - s 1) • P + s 1 • Q := by
  have h : s 0 = 1 - s 1 := eq_sub_of_add_eq (stdSimplex.add_eq_one s)
  simp [affine_apply, Fin.sum_univ_two, h]

/-- The second barycentric coordinate of a point of the standard `1`-simplex lies in the unit
interval. -/
theorem coord_one_mem (s : stdSimplex ℝ (Fin 2)) : s 1 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨stdSimplex.zero_le s 1, stdSimplex.le_one s 1⟩

/-- The singular `1`-simplex of a path `γ`: barycentric coordinates `(s₀, s₁)` go to `γ s₁`,
so its vertex `0` is the source of `γ` and its vertex `1` the target. -/
noncomputable def ofPath {a b : X} (γ : Path a b) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  seg γ.extend 0 1

/-- The continuous map underlying the simplex of a path. -/
theorem toMap_ofPath {a b : X} (γ : Path a b) (s : stdSimplex ℝ (Fin 2)) :
    toMap (ofPath γ) s = γ ⟨s 1, coord_one_mem s⟩ := by
  rw [ofPath, seg, affineSimplex, toMap_ofMap]
  change γ.extend (affine ![(0 : ℝ), 1] s) = _
  rw [affine_zero_one, Path.extend_apply γ (coord_one_mem s)]

/-- Two singular simplices are equal when their underlying maps agree pointwise. -/
theorem ext_toMap {n : ℕ} {s t : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (h : ∀ z, toMap s z = toMap t z) : s = t := by
  rw [← ofMap_toMap s, ← ofMap_toMap t]
  exact congrArg ofMap (ContinuousMap.ext h)

/-- A segment read through `g` is the simplex of any path that parametrises it affinely. -/
theorem seg_eq_ofPath {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (g : C(E, X)) (P Q : E) {a b : X} (γ : Path a b)
    (h : ∀ t : unitInterval, g ((1 - (t : ℝ)) • P + (t : ℝ) • Q) = γ t) :
    seg g P Q = ofPath γ := by
  refine ext_toMap fun s => ?_
  rw [toMap_ofPath, seg, affineSimplex, toMap_ofMap]
  change g (affine ![P, Q] s) = _
  rw [affine_pair]
  exact h ⟨s 1, coord_one_mem s⟩

/-- The path of a singular `1`-simplex, from its vertex `0` to its vertex `1`. -/
noncomputable def edgePath (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    Path (toMap e (stdSimplex.vertex 0)) (toMap e (stdSimplex.vertex 1)) where
  toFun t := toMap e (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := (toMap e).continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by
    rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply]
  target' := by
    rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply]

/-- Every singular `1`-simplex is the simplex of its path. -/
theorem ofPath_edgePath (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    ofPath (edgePath e) = e := by
  refine ext_toMap fun s => ?_
  rw [toMap_ofPath]
  change toMap e (stdSimplexHomeomorphUnitInterval.symm ⟨s 1, coord_one_mem s⟩) = _
  congr 1
  rw [Homeomorph.symm_apply_eq]
  rfl

/-- The singular `0`-simplex at a point of `X`. -/
noncomputable def vertexAt (a : X) : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ :=
  ofMap (ContinuousMap.const _ a)

/-- Every singular `0`-simplex is the simplex at a point. -/
theorem exists_vertexAt (v : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    ∃ a : X, vertexAt a = v := by
  refine ⟨toMap v default, ext_toMap fun z => ?_⟩
  rw [vertexAt, toMap_ofMap, Subsingleton.elim z default]
  rfl

/-- The simplex at a point determines the point. -/
theorem vertexAt_injective : Function.Injective (vertexAt : X → _) := by
  intro a b h
  have := congrArg (fun v => toMap v default) h
  simpa [vertexAt] using this

/-- The end point of the simplex of a path is the simplex at its target. -/
theorem δ_zero_ofPath {a b : X} (γ : Path a b) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 (ofPath γ) = vertexAt b := by
  rw [ofPath, δ_zero_seg]
  refine ext_toMap fun z => ?_
  rw [point, affineSimplex, toMap_ofMap, vertexAt, toMap_ofMap]
  change γ.extend (affine ![(1 : ℝ)] z) = b
  simp [affine_apply]

/-- The starting point of the simplex of a path is the simplex at its source. -/
theorem δ_one_ofPath {a b : X} (γ : Path a b) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 (ofPath γ) = vertexAt a := by
  rw [ofPath, δ_one_seg]
  refine ext_toMap fun z => ?_
  rw [point, affineSimplex, toMap_ofMap, vertexAt, toMap_ofMap]
  change γ.extend (affine ![(0 : ℝ)] z) = a
  simp [affine_apply]

end Path

end SingularSimplex
