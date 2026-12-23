import Canon.Lemmas.StatementNotions.ModuliSpace.MatrixFamily
import Canon.Lemmas.StatementNotions.ModuliSpace.SEquivalence
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Vectors in the plane

A section of the trivial bundle of rank two on a scheme and a tuple of sections of its determinant
are a vector with two components and a tuple of functions. They are read up to invertible matrices,
which act on the functions by their determinants. Over a field every vector degenerates to zero,
while the functions do not change.

## Main definitions

* `StatementNotions.PlaneVector k ι`: the category of these families over a field `k`.
* `StatementNotions.PlaneVector.toBase`: its projection to schemes.

## Main results

* `StatementNotions.PlaneVector.isDegeneration_zeroPoint`: the degeneration to zero.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Matrix

noncomputable section

namespace StatementNotions

variable {k ι : Type u} [Field k]

variable (k ι) in
/-- A vector with two components and a tuple of functions on a scheme over `k`: a section of the
trivial bundle of rank two and sections of its determinant. -/
structure PlaneVector extends ScaledFunction k ι where
  /-- The vector. -/
  vec : Fin 2 → Γ(base.left, ⊤)

namespace PlaneVector

/-- A map of schemes under which the vectors agree up to an invertible matrix and the functions up
to its determinant. -/
@[ext]
structure Hom (a b : PlaneVector k ι) where
  /-- The map of schemes. -/
  map : a.base ⟶ b.base
  /-- The matrix. -/
  mat : GL (Fin 2) Γ(a.base.left, ⊤)
  /-- The functions agree up to the determinant. -/
  pull_val (i : ι) : pullFunction map (b.val i) = mat.det * a.val i
  /-- The vectors agree up to the matrix. -/
  pull_vec (i : Fin 2) : pullFunction map (b.vec i) = (mat.val *ᵥ a.vec) i

instance : Category (PlaneVector k ι) where
  Hom := Hom
  id a := ⟨𝟙 _, 1, by simp, by simp⟩
  comp f g := ⟨f.map ≫ g.map, GeneralLinearGroup.map (pullFunction f.map) g.mat * f.mat,
    fun i => by
      rw [pullFunction_comp, g.pull_val, map_mul, f.pull_val, map_mul, GeneralLinearGroup.map_det,
        Units.val_mul, mul_assoc]
      rfl,
    fun i => by
      rw [pullFunction_comp, g.pull_vec, RingHom.map_mulVec, Units.val_mul, ← mulVec_mulVec]
      exact congrFun (congrArg _ (funext f.pull_vec)) i⟩
  id_comp f := Hom.ext (Category.id_comp _) (Units.ext (by ext; simp))
  comp_id f := Hom.ext (Category.comp_id _) (by simp)
  assoc f g h := Hom.ext (Category.assoc _ _ _) <| Units.ext <| by
    have e : ⇑(pullFunction (f.map ≫ g.map)) = pullFunction f.map ∘ pullFunction g.map :=
      funext (pullFunction_comp _ _)
    simp [mul_assoc, e]

/-- The functions alone are read up to the determinants. -/
def toScaled : PlaneVector k ι ⥤ ScaledFunction k ι where
  obj a := a.toScaledFunction
  map f := ⟨f.map, f.mat.det, f.pull_val⟩
  map_id _ := ScaledFunction.Hom.ext rfl (map_one _)
  map_comp _ _ := ScaledFunction.Hom.ext rfl
    ((map_mul _ _ _).trans (congrArg (· * _) (GeneralLinearGroup.map_det _ _)))

/-- The projection to the schemes. -/
abbrev toBase : PlaneVector k ι ⥤ Over (Spec (CommRingCat.of k)) :=
  toScaled ⋙ ScaledFunction.toBase

/-- Every map of the families is cartesian. -/
instance isStronglyCartesian_toBase {a b : PlaneVector k ι} (f : a ⟶ b) :
    toBase.IsStronglyCartesian (toBase.map f) f :=
  isStronglyCartesian_of_existsUnique f fun d h (g : d.base ⟶ a.base) (hg : g ≫ f.map = h.map) => by
    let v := GeneralLinearGroup.map (pullFunction g) f.mat
    have hv : v.val *ᵥ (pullFunction g ∘ a.vec) = h.mat.val *ᵥ d.vec := funext fun i => by
      rw [← h.pull_vec, ← hg, pullFunction_comp, f.pull_vec, RingHom.map_mulVec]
      rfl
    have hd (i : ι) : v.det * pullFunction g (a.val i) = h.mat.det * d.val i := by
      rw [← h.pull_val, ← hg, pullFunction_comp, f.pull_val, map_mul, GeneralLinearGroup.map_det]
      rfl
    refine ⟨⟨g, v⁻¹ * h.mat, fun i => ?_, fun i => ?_⟩,
      ⟨rfl, Hom.ext hg (mul_inv_cancel_left v h.mat)⟩, ?_⟩
    · rw [map_mul, map_inv, Units.val_mul, mul_assoc, ← hd, Units.inv_mul_cancel_left]
    · rw [Units.val_mul, ← mulVec_mulVec, ← hv, mulVec_mulVec, Units.inv_mul, one_mulVec]
      rfl
    · rintro χ ⟨rfl, hχ⟩
      exact Hom.ext rfl (eq_inv_mul_of_mul_eq (congrArg Hom.mat hχ))

/-- The family in which the vector is zero. -/
abbrev withZero (a : ScaledFunction k ι) : PlaneVector k ι := ⟨a, 0⟩

/-- The functions determine the families in which the vector is zero. -/
def withZeroMap {a b : ScaledFunction k ι} (f : a ⟶ b) : withZero a ⟶ withZero b where
  map := f.map
  mat := MatrixFamily.diagonalUnit ![f.unit, 1]
  pull_val i := by
    have h : GeneralLinearGroup.det (MatrixFamily.diagonalUnit ![f.unit, 1]) = f.unit :=
      Units.ext (by simp [MatrixFamily.diagonalUnit])
    exact (f.pull_val i).trans (congrArg (·.val * a.val i) h.symm)
  pull_vec i := by simp

section InverseImage

variable (a : PlaneVector k ι) {S : Over (Spec (CommRingCat.of k))} (q : S ⟶ a.base)

/-- The inverse image of a family. -/
abbrev inverseImage : PlaneVector k ι where
  base := S
  val i := pullFunction q (a.val i)
  vec i := pullFunction q (a.vec i)

/-- The inverse image maps to the family. -/
def inverseImageMap : inverseImage a q ⟶ a where
  map := q
  mat := 1
  pull_val i := by simp
  pull_vec i := by simp

end InverseImage

section Multiple

/-- The matrix of determinant one that multiplies the vector `v` by a unit. -/
def multipleMatrix {R : Type*} [CommRing R] {v w : Fin 2 → R} (h : v ⬝ᵥ w = 1) (u : Rˣ) :
    SpecialLinearGroup (Fin 2) R :=
  ⟨u⁻¹.val • 1 + (u.val - u⁻¹.val) • vecMulVec v w, by
    rw [dotProduct, Fin.sum_univ_two] at h
    simp [det_fin_two, vecMulVec_apply]
    linear_combination u⁻¹.val * (u.val - u⁻¹.val) * h + u.mul_inv⟩

theorem multipleMatrix_mulVec {R : Type*} [CommRing R] {v w : Fin 2 → R} (h : v ⬝ᵥ w = 1)
    (u : Rˣ) : (multipleMatrix h u).val *ᵥ v = u.val • v := by
  rw [multipleMatrix, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
    (dotProduct_comm w v).trans h, MulOpposite.op_one, one_smul, ← add_smul, add_sub_cancel]

variable (a : PlaneVector k ι) {S T : Over (Spec (CommRingCat.of k))} (q : S ⟶ a.base)
  (t : Γ(S.left, ⊤))

/-- The multiples of the vector by a function on a scheme over the base. -/
abbrev multiple : PlaneVector k ι where
  base := S
  val i := pullFunction q (a.val i)
  vec i := t * pullFunction q (a.vec i)

variable {a q t}

/-- Where the function is a unit, the multiple agrees with the vector up to a matrix of determinant
one. -/
def unitMultipleToSelf {w : Fin 2 → Γ(a.base.left, ⊤)} (h : a.vec ⬝ᵥ w = 1) {g : T ⟶ S}
    (hu : IsUnit (pullFunction g t)) : inverseImage (multiple a q t) g ⟶ a where
  map := g ≫ q
  mat := (multipleMatrix (v := pullFunction (g ≫ q) ∘ a.vec) (w := pullFunction (g ≫ q) ∘ w)
    ((RingHom.map_dotProduct _ a.vec w).symm.trans ((congrArg _ h).trans (map_one _)))
      hu.unit⁻¹).toGL
  pull_val i := by simp
  pull_vec i := by
    have h2 : (inverseImage (multiple a q t) g).vec =
        hu.unit.val • pullFunction (g ≫ q) ∘ a.vec := by
      ext i
      simp
    rw [h2, SpecialLinearGroup.coe_GL_coe_matrix, mulVec_smul, multipleMatrix_mulVec, smul_smul,
      hu.unit.mul_inv, one_smul]
    rfl

/-- Where the function vanishes, the multiple of the vector is zero. -/
def zeroToMultiple {g : a.base ⟶ S} (hg : g ≫ q = 𝟙 _) (ht : pullFunction g t = 0) :
    withZero a.toScaledFunction ⟶ multiple a q t where
  map := g
  mat := 1
  pull_val i := by simp [← pullFunction_comp, hg]
  pull_vec i := by simp [ht]

end Multiple

section SEquivalence

variable {P : ObjectProperty (ScaledFunction k ι)} {K : Type u} [Field K]
  {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}

/-- The object over a field with the same functions in which the vector is zero. -/
abbrev zeroPoint (x : CostructuredArrow ((P.inverseImage toScaled).ι ⋙ toBase) (Over.mk b)) :
    CostructuredArrow ((P.inverseImage toScaled).ι ⋙ toBase) (Over.mk b) :=
  CostructuredArrow.mk (Y := ⟨withZero x.left.obj.toScaledFunction, x.left.property⟩) x.hom

variable (hP : ∀ {a b : ScaledFunction k ι}, (a ⟶ b) → P b → P a)
  {x : CostructuredArrow ((P.inverseImage toScaled).ι ⋙ toBase) (Over.mk b)} [IsIso x.hom]

include hP in
/-- A vector that is not zero degenerates to zero, while the functions do not change. -/
theorem isDegeneration_zeroPoint {w : Fin 2 → Γ(x.left.obj.base.left, ⊤)}
    (h : x.left.obj.vec ⬝ᵥ w = 1) : IsDegeneration x (zeroPoint x) := by
  let a := x.left.obj
  let e := asIso x.hom
  let r : Over.mk b ⟶ a.base := e.inv
  let A := 𝔸(PUnit; Spec (CommRingCat.of K))
  let S : Over (Spec (CommRingCat.of k)) := Over.mk (A ↘ Spec (CommRingCat.of K) ≫ b)
  let l : S ⟶ Over.mk b := Over.homMk (A ↘ Spec (CommRingCat.of K))
  let t : Γ(S.left, ⊤) := AffineSpace.coord _ PUnit.unit
  let T : Over (Spec (CommRingCat.of k)) :=
    Over.mk ((A.basicOpen t).ι ≫ A ↘ Spec (CommRingCat.of K) ≫ b)
  let i : T ⟶ S := Over.homMk (A.basicOpen t).ι
  let z : Over.mk b ⟶ S := Over.homMk (AffineSpace.homOfVector (𝟙 _) fun _ => 0)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b) (AffineSpace.homOfVector_over _ _)).trans (Category.id_comp b)))
  let F : (P.inverseImage toScaled).FullSubcategory := ⟨multiple a (l ≫ r) t,
    hP (b := a.toScaledFunction) ⟨l ≫ r, 1, fun i => (one_mul _).symm⟩ x.left.property⟩
  let G : (P.inverseImage toScaled).FullSubcategory :=
    ⟨inverseImage F.obj i, hP (toScaled.map (inverseImageMap F.obj i)) F.property⟩
  let f : CostructuredArrow ((P.inverseImage toScaled).ι ⋙ toBase) (Over.mk b) :=
    CostructuredArrow.mk (Y := F) l
  let u : CostructuredArrow ((P.inverseImage toScaled).ι ⋙ toBase) (Over.mk b) :=
    CostructuredArrow.mk (Y := G) (i ≫ l)
  let i' : u ⟶ f := CostructuredArrow.homMk (ObjectProperty.homMk (inverseImageMap F.obj i))
  let p : u ⟶ x := CostructuredArrow.homMk (ObjectProperty.homMk
    (unitMultipleToSelf h (ScaledFunction.isUnit_coord K)))
      (congrArg (i ≫ ·) ((congrArg (l ≫ ·) e.inv_hom_id).trans (Category.comp_id l)))
  have hz : z ≫ l = 𝟙 _ := Over.OverMorphism.ext (AffineSpace.homOfVector_over _ _)
  have hr : (e.hom ≫ z) ≫ l ≫ r = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc z, hz]
    exact (congrArg (e.hom ≫ ·) (Category.id_comp _)).trans e.hom_inv_id
  have ht : pullFunction (e.hom ≫ z) t = 0 := by
    have h0 : pullFunction z t = 0 := AffineSpace.homOfVector_appTop_coord _ _ _
    rw [pullFunction_comp, h0, map_zero]
  let j : zeroPoint x ⟶ f := CostructuredArrow.homMk (ObjectProperty.homMk (zeroToMultiple hr ht))
    ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) hz).trans (Category.comp_id _)))
  have hz : IsIso (zeroPoint x).hom := inferInstanceAs (IsIso x.hom)
  refine ⟨inferInstance, hz, f, u, i', p, j, isStronglyCartesian_ι_comp _,
    isStronglyCartesian_ι_comp _, isStronglyCartesian_ι_comp _, inferInstanceAs (IsIntegral A),
    inferInstanceAs (IsOpenImmersion (A.basicOpen t).ι),
    ScaledFunction.nonempty_unitMultiples b fun _ : PUnit => 0⟩

end SEquivalence

end PlaneVector

end StatementNotions
