/-
The matrices of a half-braiding of Vec_G^ω at the one-dimensional objects.
-/
import Canon.Lemmas.DrinfeldCenter.ToricSimples
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.HalfBraidingMatrix
import Canon.TensorCat.DrinfeldCenter

/-!
# Central objects of `Vec_G^ω` in the matrix model

An object `X` of the Drinfeld centre of `Vec_G^ω` is determined by its degrees and, for each
`g : G`, the square matrix `centerLineMat X g` of its half-braiding at `δ_g`: the half-braiding
at an object `U` has this matrix, at the degree of `u`, on the block of each basis vector `u`
(`mat_halfBraiding`). For objects all of whose degrees are `1`
(`centerDegreeOne`) the matrices, multiplied by `lineNorm ω g = ω(1,1,g) ω(g,1,1)`, are
multiplicative (`centerNormMat_mul`): the objects are representations of `G`.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open DrinfeldCenter ToricCenter

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The matrix of a left whiskering. -/
theorem mat_whiskerLeft_apply (W : VecG k ω) {X Y : VecG k ω} (f : X ⟶ Y) (w w' : W.ι)
    (x : X.ι) (y : Y.ι) :
    mat (W ◁ f) (w, x) (w', y) = (if w = w' then 1 else 0) * mat f x y := by
  rw [← mat_id_apply]
  rfl

/-- The matrix of a right whiskering. -/
theorem mat_whiskerRight_apply {X Y : VecG k ω} (f : X ⟶ Y) (W : VecG k ω) (x : X.ι)
    (y : Y.ι) (w w' : W.ι) :
    mat (f ▷ W) (x, w) (y, w') = mat f x y * (if w = w' then 1 else 0) := by
  rw [← mat_id_apply]
  rfl

/-- The matrix of a left whiskering by a line. -/
theorem mat_single_whiskerLeft (g : G) {X Y : VecG k ω} (f : X ⟶ Y) (a b : (single k ω g).ι)
    (x : X.ι) (y : Y.ι) : mat (single k ω g ◁ f) (a, x) (b, y) = mat f x y :=
  (mat_whiskerLeft_apply (single k ω g) f a b x y).trans (by rw [if_pos rfl, one_mul])

/-- The matrix of a right whiskering by a line. -/
theorem mat_whiskerRight_single {X Y : VecG k ω} (f : X ⟶ Y) (g : G) (x : X.ι) (y : Y.ι)
    (a b : (single k ω g).ι) : mat (f ▷ single k ω g) (x, a) (y, b) = mat f x y :=
  (mat_whiskerRight_apply f (single k ω g) x y a b).trans (by rw [if_pos rfl, mul_one])

/-- The basis vectors of the underlying object of a central object. -/
abbrev centerι (X : DrinfeldCenter (VecG k ω)) : Type :=
  ((forget (VecG k ω)).obj X).ι

/-- The degree of a basis vector of a central object. -/
noncomputable abbrev centerDeg (X : DrinfeldCenter (VecG k ω)) : centerι X → G :=
  ((forget (VecG k ω)).obj X).deg

/-- The matrix of the half-braiding at the line of degree `g`. -/
noncomputable def centerLineMat (X : DrinfeldCenter (VecG k ω)) (g : G) :
    Matrix (centerι X) (centerι X) k :=
  Matrix.of fun i j => mat (halfBraiding X (single k ω g)).hom (i, PUnit.unit) (PUnit.unit, j)

/-- The scalar that makes the matrices of a central object of degree `1` multiplicative. -/
def lineNorm (ω : mulCocycles₃ G kˣ) (g : G) : kˣ :=
  ω.1 1 1 g * ω.1 g 1 1

/-- The normalised matrix of the half-braiding at the line of degree `g`. -/
noncomputable def centerNormMat (X : DrinfeldCenter (VecG k ω)) (g : G) :
    Matrix (centerι X) (centerι X) k :=
  (lineNorm ω g : k) • centerLineMat X g

/-- The central objects supported in degree `1`. -/
def centerDegreeOne (k : Type u) [CommRing k] {G : Type v} [Group G]
    (ω : mulCocycles₃ G kˣ) : ObjectProperty (DrinfeldCenter (VecG k ω)) :=
  fun X => ∀ i, centerDeg X i = 1

/-- The half-braiding at any object, in terms of the matrices at lines. -/
theorem mat_halfBraiding (X : DrinfeldCenter (VecG k ω)) (U : VecG k ω) (i : centerι X)
    (u u' : U.ι) (j : centerι X) :
    mat (halfBraiding X U).hom (i, u) (u', j) =
      if u = u' then centerLineMat X (U.deg u) i j else 0 := by
  classical
  have h := congrArg (fun f => mat f (i, PUnit.unit) (u', j))
    (halfBraiding_naturality X (incl U u))
  have hL : mat ((forget (VecG k ω)).obj X ◁ incl U u ≫ (halfBraiding X U).hom)
      (i, PUnit.unit) (u', j) = mat (halfBraiding X U).hom (i, u) (u', j) := by
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    simp [mat_whiskerLeft_apply, mat_incl]
  have hR : mat ((halfBraiding X (single k ω (U.deg u))).hom ≫
        incl U u ▷ (forget (VecG k ω)).obj X) (i, PUnit.unit) (u', j) =
      if u = u' then centerLineMat X (U.deg u) i j else 0 := by
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    by_cases huu : u = u' <;>
      simp [mat_whiskerRight_apply, mat_incl, huu, centerLineMat]
  exact hL.symm.trans (h.trans hR)

/-- A morphism of the centre intertwines the matrices at lines. -/
theorem mat_mul_centerLineMat {X Y : DrinfeldCenter (VecG k ω)} (f : X ⟶ Y) (g : G) :
    mat ((forget (VecG k ω)).map f) * centerLineMat Y g =
      centerLineMat X g * mat ((forget (VecG k ω)).map f) := by
  classical
  refine Matrix.ext fun i j => ?_
  have h := congrArg (fun e => mat e (i, PUnit.unit) (PUnit.unit, j))
    (halfBraiding_comm f (single k ω g))
  have h' := ((mat_comp_tensor_apply _ _ _ _ _ _).symm.trans h).trans
    (mat_comp_tensor_apply _ _ _ _ _ _)
  refine Eq.trans ?_ (h'.trans ?_) <;>
    simp only [Matrix.mul_apply, centerLineMat, Matrix.of_apply, Fintype.sum_unique]
  · exact Finset.sum_congr rfl fun a _ =>
      congrArg (· * _) (mat_whiskerRight_single _ g i a _ _).symm
  · exact Finset.sum_congr rfl fun a _ =>
      congrArg (_ * ·) (mat_single_whiskerLeft g _ _ _ a j)

/-- A morphism of the centre intertwines the normalised matrices. -/
theorem mat_mul_centerNormMat {X Y : DrinfeldCenter (VecG k ω)} (f : X ⟶ Y) (g : G) :
    mat ((forget (VecG k ω)).map f) * centerNormMat Y g =
      centerNormMat X g * mat ((forget (VecG k ω)).map f) := by
  simp [centerNormMat, mat_mul_centerLineMat]

/-- The matrix at the unit line is diagonal. -/
theorem centerLineMat_one_apply (X : DrinfeldCenter (VecG k ω)) (i j : centerι X) :
    centerLineMat X 1 i j =
      if i = j then (lineNorm ω (centerDeg X i) : k) else 0 := by
  classical
  have h := congrArg
    (fun e : (forget (VecG k ω)).obj X ⊗ 𝟙_ (VecG k ω) ⟶
      𝟙_ (VecG k ω) ⊗ (forget (VecG k ω)).obj X => mat e (i, PUnit.unit) (PUnit.unit, j))
    (halfBraiding_unit_hom X)
  refine h.trans ?_
  rw [mat_rightUnitor_hom_comp, mat_leftUnitor_inv]
  by_cases hij : i = j
  · subst hij
    simp [lineNorm, centerDeg, mul_comm]
  · simp [hij]

/-- The normalisation at `1` is trivial. -/
theorem lineNorm_one : lineNorm ω (1 : G) = 1 := by
  simp [lineNorm, IsMulCocycle₃B.map_one_one_one (mem_mulCocycles₃.mp ω.2)]

/-- At the unit line a central object of degree `1` has the identity matrix. -/
theorem centerLineMat_one {X : DrinfeldCenter (VecG k ω)} (hX : centerDegreeOne k ω X) :
    centerLineMat X 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [centerLineMat_one_apply, hX i, lineNorm_one, Units.val_one, Matrix.one_apply]

/-- The scalar of the hexagon at two lines of a central object of degree `1`. -/
theorem lineNorm_mul (g h : G) :
    lineNorm ω (g * h) * ((ω.1 1 g h)⁻¹ * ω.1 g 1 h * (ω.1 g h 1)⁻¹) =
      lineNorm ω g * lineNorm ω h := by
  have hω := mem_mulCocycles₃.mp ω.2
  have h1 : ω.1 1 1 (g * h) = ω.1 1 1 g * ω.1 1 g h := by
    have := hω 1 1 g h
    simp only [one_mul] at this
    exact mul_left_cancel (a := ω.1 1 g h) (this.trans
      (by rw [mul_comm (ω.1 1 g h)]))
  have h2 : ω.1 (g * h) 1 1 = ω.1 g h 1 * ω.1 h 1 1 := by
    have := hω g h 1 1
    simp only [mul_one] at this
    exact mul_right_cancel (b := ω.1 g h 1) (this.trans (mul_right_comm _ _ _))
  simp only [lineNorm, h1, h2, IsMulCocycle₃B.map_one_mid hω g h]
  calc _ = ω.1 1 1 g * ω.1 g 1 1 * (ω.1 1 1 h * ω.1 h 1 1) *
        (ω.1 1 g h * (ω.1 1 g h)⁻¹) * (ω.1 g h 1 * (ω.1 g h 1)⁻¹) := by ac_rfl
    _ = _ := by simp

/-- The hexagon at two lines, for a central object of degree `1`. -/
theorem centerLineMat_mul {X : DrinfeldCenter (VecG k ω)} (hX : centerDegreeOne k ω X)
    (g h : G) :
    centerLineMat X (g * h) =
      (((ω.1 1 g h)⁻¹ * ω.1 g 1 h * (ω.1 g h 1)⁻¹ : kˣ) : k) •
        (centerLineMat X g * centerLineMat X h) := by
  classical
  refine Matrix.ext fun i j => ?_
  have e := congrArg (fun f => mat f (i, (PUnit.unit, PUnit.unit))
    ((PUnit.unit, PUnit.unit), j)) (halfBraiding_tensor X (single k ω g) (single k ω h))
  have hl := mat_halfBraiding X (single k ω g ⊗ single k ω h) i (PUnit.unit, PUnit.unit)
    (PUnit.unit, PUnit.unit) j
  simp only [if_true] at hl
  refine (hl.symm.trans e).trans ?_
  refine (mat_associator_inv_comp _ _ _ _ _ _).trans ?_
  refine (congrArg (_ * ·) (mat_comp_tensor₃_apply (single k ω g)
    ((forget (VecG k ω)).obj X) (single k ω h) _ _ _ _)).trans ?_
  simp only [Fintype.sum_unique, Finset.mul_sum, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (congrArg (_ * ·) (congrArg (_ * ·) (mat_associator_hom_comp _ _ _ _ _ _))).trans ?_
  refine (congrArg (_ * ·) (congrArg (_ * ·) (congrArg (_ * ·)
    (mat_comp_associator_inv _ _ _ _ _ _)))).trans ?_
  refine (congrArg (_ * ·) (congrArg₂ (· * ·)
    (mat_whiskerRight_single (halfBraiding X (single k ω g)).hom h (i, PUnit.unit)
      (PUnit.unit, a) _ _)
    (congrArg (_ * ·) (congrArg (· * _)
      (mat_single_whiskerLeft g (halfBraiding X (single k ω h)).hom _ _ (a, PUnit.unit)
        (PUnit.unit, j)))))).trans ?_
  change ((((ω.1 (centerDeg X i) g h)⁻¹ : kˣ) : k)) * (centerLineMat X g i a *
    ((ω.1 g (centerDeg X a) h : k) * (centerLineMat X h a j *
      (((ω.1 g h (centerDeg X j))⁻¹ : kˣ) : k)))) = _
  rw [hX i, hX a, hX j]
  push_cast
  ring

/-- The normalised matrices of a central object of degree `1` are multiplicative. -/
theorem centerNormMat_mul {X : DrinfeldCenter (VecG k ω)} (hX : centerDegreeOne k ω X)
    (g h : G) : centerNormMat X (g * h) = centerNormMat X g * centerNormMat X h := by
  rw [centerNormMat, centerLineMat_mul hX, smul_smul, ← Units.val_mul, lineNorm_mul]
  simp [centerNormMat, smul_smul, mul_comm]

/-- The normalised matrix at `1` is the identity. -/
theorem centerNormMat_one {X : DrinfeldCenter (VecG k ω)} (hX : centerDegreeOne k ω X) :
    centerNormMat X 1 = 1 := by
  rw [centerNormMat, centerLineMat_one hX, lineNorm_one, Units.val_one, one_smul]

end VecG

end TensorCat
