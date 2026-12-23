/-
The direction map of a nearby fibre of a quadratic function and its behaviour under changes of
coordinates.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.OrthogonalGerms

/-!
# The direction map

A point `z` with `splitSquare z = exp w` has a direction in the unit sphere: that of the real part
of `exp (- w / 2) z`. For any map `y` into pairs of vectors this turns the universal cover of the
complement of the zero set of `splitSquare ∘ y` into a space over the sphere, and vanishing
classes are pulled back along it. Maps of spaces over the quadratic function that are homotopic
give homotopic directions; a complex orthogonal matrix acts by the identity or by a reflection,
according to its determinant.

## Main results

* `FarTopology.SkeinFloer.quadraticDirection`.
* `FarTopology.SkeinFloer.direction_homotopic_of_det_eq_one`,
  `FarTopology.SkeinFloer.direction_homotopic_of_det_eq_neg_one`.
* `FarTopology.SkeinFloer.map_direction_matrix`: the pulled back classes transform by the
  determinant.
-/

open AlgebraicTopology Metric Matrix
open scoped RealInnerProductSpace

universe u w

noncomputable section

namespace FarTopology.SkeinFloer

variable {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The pairs of a vector and a logarithm of the value of the quadratic function at it. -/
def squareLogSet (G : Type u) [NormedAddCommGroup G] [InnerProductSpace ℝ G] : Set ((G × G) × ℂ) :=
  {q | splitSquare q.1 = Complex.exp q.2}

/-- The real part of a normalised point is not zero. -/
theorem fst_normalisedPoint_ne_zero {q : (G × G) × ℂ} (hq : q ∈ squareLogSet G) :
    (normalisedPoint q.1 q.2).1 ≠ 0 := by
  intro h
  have h1 : splitSquare (normalisedPoint q.1 q.2) = 1 := by
    rw [normalisedPoint, splitSquare_splitSMul, show splitSquare q.1 = _ from hq, sq,
      ← Complex.exp_add, ← Complex.exp_add,
      show -(q.2 / 2) + -(q.2 / 2) + q.2 = 0 by ring, Complex.exp_zero]
  have h2 := congrArg Complex.re h1
  simp only [splitSquare, Complex.one_re, h, norm_zero] at h2
  nlinarith [sq_nonneg ‖(normalisedPoint q.1 q.2).2‖]

/-- The direction of the real part of the normalised point. -/
def quadraticDirection : C(squareLogSet G, sphere (0 : G) 1) where
  toFun q := ⟨‖(normalisedPoint q.1.1 q.1.2).1‖⁻¹ • (normalisedPoint q.1.1 q.1.2).1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (fst_normalisedPoint_ne_zero q.2))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun q : squareLogSet G => (normalisedPoint q.1.1 q.1.2).1 := by
      simp only [normalisedPoint, splitSMul]
      fun_prop
    exact (hc.norm.inv₀ fun q =>
      norm_ne_zero_iff.2 (fst_normalisedPoint_ne_zero q.2)).smul hc

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The map of a nearby fibre to the pairs of a vector and a logarithm. -/
def quadraticCoverToSquareLog (C : Set Y) (r : ℝ) : C(quadraticCover C G r, squareLogSet G) where
  toFun p := ⟨(p.1.2.1, p.1.2.2), p.2.2.2⟩

omit [NormedSpace ℝ Y] in
/-- The projection of a nearby fibre to the sphere is the direction. -/
theorem quadraticDirection_comp_toSquareLog (C : Set Y) (r : ℝ) :
    (quadraticDirection (G := G)).comp (quadraticCoverToSquareLog C r) =
      quadraticCoverProj C G r :=
  rfl

section Matrix

variable {d : ℕ} {T : Type} [TopologicalSpace T]

/-- The standard space of pairs for `d + 1` variables. -/
abbrev standardSquareLogSet (d : ℕ) :
    Set ((EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))) × ℂ) :=
  squareLogSet (EuclideanSpace ℝ (Fin (d + 1)))

/-- The action of an orthogonal matrix on pairs of a vector and a logarithm. -/
def squareLogMatrixMap (P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (hP : P ∈ complexOrthogonalSet (Fin (d + 1))) :
    C(standardSquareLogSet d, standardSquareLogSet d) where
  toFun q := ⟨(splitMulVec P q.1.1, q.1.2), (splitSquare_splitMulVec hP _).trans q.2⟩
  continuous_toFun :=
    ((continuous_splitMulVec.comp (continuous_const.prodMk
      (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- Orthogonal matrices in one component act homotopically. -/
theorem squareLogMatrixMap_homotopic {P Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (h : JoinedIn (complexOrthogonalSet (Fin (d + 1))) P Q) :
    (squareLogMatrixMap P h.source_mem).Homotopic (squareLogMatrixMap Q h.target_mem) :=
  ⟨{  toFun := fun x => squareLogMatrixMap (h.somePath x.1) (h.somePath_mem x.1) x.2
      continuous_toFun :=
        ((continuous_splitMulVec.comp ((h.somePath.continuous.comp continuous_fst).prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun q => by simp [squareLogMatrixMap]
      map_one_left := fun q => by simp [squareLogMatrixMap] }⟩

/-- A matrix of determinant one does not change the direction up to homotopy. -/
theorem direction_homotopic_of_det_eq_one {P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hP : P ∈ complexOrthogonalSet (Fin (d + 1))) (hdet : P.det = 1) :
    (quadraticDirection.comp (squareLogMatrixMap P hP)).Homotopic quadraticDirection := by
  have h := (squareLogMatrixMap_homotopic (joinedIn_one_of_det_eq_one hP hdet)).symm
  have he : (quadraticDirection (G := EuclideanSpace ℝ (Fin (d + 1)))).comp
      (squareLogMatrixMap 1 one_mem_complexOrthogonalSet) = quadraticDirection := by
    have h1 : squareLogMatrixMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
        one_mem_complexOrthogonalSet = ContinuousMap.id _ :=
      ContinuousMap.ext fun q => Subtype.ext (Prod.ext (splitMulVec_one q.1.1) rfl)
    rw [h1, ContinuousMap.comp_id]
  have h' := (ContinuousMap.Homotopic.refl
    (quadraticDirection (G := EuclideanSpace ℝ (Fin (d + 1))))).comp h
  rwa [he] at h' 

/-- The first pole of the sphere. -/
def firstPole (d : ℕ) : unitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- A matrix of determinant minus one reflects the direction up to homotopy. -/
theorem direction_homotopic_of_det_eq_neg_one {P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hP : P ∈ complexOrthogonalSet (Fin (d + 1))) (hdet : P.det = -1) :
    (quadraticDirection.comp (squareLogMatrixMap P hP)).Homotopic
      ((sphereReflection (firstPole d)).comp quadraticDirection) := by
  obtain ⟨hR, hR2, hRdet⟩ := coordinateReflection_spec d
  have h := (squareLogMatrixMap_homotopic
    (joinedIn_reflection_of_det_eq_neg_one hP hR hR2 hRdet hdet)).symm
  have he : (quadraticDirection (G := EuclideanSpace ℝ (Fin (d + 1)))).comp
      (squareLogMatrixMap (coordinateReflection d) hR) =
        (sphereReflection (firstPole d)).comp quadraticDirection := by
    refine ContinuousMap.ext fun q => Subtype.ext ?_
    have e : ∀ z : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)), ∀ c : ℂ,
        (splitSMul c (splitMulVec (coordinateReflection d) z)).1 =
          (splitSMul c z).1 - (2 * ⟪(firstPole d : EuclideanSpace ℝ (Fin (d + 1))),
            (splitSMul c z).1⟫) • (firstPole d : EuclideanSpace ℝ (Fin (d + 1))) := fun z c => by
      simp only [splitMulVec_coordinateReflection, splitSMul, firstPole, inner_sub_right,
        inner_smul_right]
      module
    simp only [quadraticDirection, squareLogMatrixMap, sphereReflection, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, normalisedPoint, e, norm_sub_two_inner_smul, inner_smul_right]
    module
  rw [← he]
  exact (ContinuousMap.Homotopic.refl _).comp h

variable {R : Type w} [CommRing R]

/-- **Classes pulled back by the direction transform by the determinant**, modulo the classes of
a point: `ε` is the determinant, `1` or `-1`. -/
theorem map_direction_matrix {P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hP : P ∈ complexOrthogonalSet (Fin (d + 1))) (ε : R)
    (hε : P.det = 1 ∧ ε = 1 ∨ P.det = -1 ∧ ε = -1) (h : C(T, standardSquareLogSet d))
    (c : singularCohomologyB R (unitSphere d) R d) :
    singularCohomologyB.map R R d ((quadraticDirection.comp (squareLogMatrixMap P hP)).comp h) c -
        ε • singularCohomologyB.map R R d (quadraticDirection.comp h) c ∈
      pointClasses R T d := by
  rcases hε with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · rw [singularCohomologyB.map_eq_of_homotopic R R d
      ((direction_homotopic_of_det_eq_one hP h1).comp (ContinuousMap.Homotopic.refl h)),
      one_smul, sub_self]
    exact zero_mem _
  · rw [singularCohomologyB.map_eq_of_homotopic R R d
      ((direction_homotopic_of_det_eq_neg_one hP h1).comp (ContinuousMap.Homotopic.refl h)),
      neg_one_smul, sub_neg_eq_add, ← singularCohomologyB.map_map,
      ← singularCohomologyB.map_map _ quadraticDirection h c, ← singularCohomologyB.map_map,
      ← map_add, ← map_add]
    exact map_mem_pointClasses _
      (map_mem_pointClasses _ (map_sphereReflection_add_self_mem d (firstPole d) c))

end Matrix

end FarTopology.SkeinFloer
