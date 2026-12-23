/-
The module of the vectors of all coloured triangles, and its pairing.
-/
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Colours
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Triangles
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Colours

/-!
# The vectors of coloured triangles

A triangle with boundary `u → v → w → u` coloured by the ends `x, y, z` has the space of vectors
`𝟙 ⟶ x ⊗ (z ⊗ y)`. The product of these spaces over all three ends is one module, on which the
change of the first vertex acts, with the pairing of opposite triangles.

## Main results

* `RelativeModular.trianglePairing_swap`, `RelativeModular.trianglePairing_turn`: the pairing is
  symmetric and does not depend on the first vertex.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory StringDiagram

universe w₁ w v u

namespace RelativeModular

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {G : Type w₁}
  {𝒞 : G → ObjectProperty C} {X : Set G}

/-- The vectors of a triangle coloured `x, y, z`. -/
abbrev TriangleVector (x y z : GenericEnd k 𝒞 X) : Type v :=
  𝟙_ C ⟶ x.obj ⊗ (z.obj ⊗ y.obj)

variable (k) in
/-- The vectors of all coloured triangles. -/
abbrev TriangleVectors (𝒞 : G → ObjectProperty C) (X : Set G) : Type (max u v) :=
  ∀ x y z : GenericEnd k 𝒞 X, TriangleVector x y z

variable [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]

attribute [local instance] leftDualPairing GenericEnd.pairing GenericEnd.pairing'

variable (k 𝒞 X) in
/-- The change of the first vertex of all triangles to the second. -/
noncomputable def turnTriangles : TriangleVectors k 𝒞 X ≃ₗ[k] TriangleVectors k 𝒞 X where
  toFun v a b c := turnVector (turnVector (v c a b))
  map_add' v w := by
    funext a b c
    exact ((turnEquiv k).trans (turnEquiv k)).map_add (v c a b) (w c a b)
  map_smul' r v := by
    funext a b c
    exact ((turnEquiv k).trans (turnEquiv k)).map_smul r (v c a b)
  invFun v a b c := turnVector (v b c a)
  left_inv v := by funext a b c; exact turnVector_three _
  right_inv v := by funext a b c; exact turnVector_three _

/-- Three changes of the first vertex lead back. -/
theorem turnTriangles_three (v : TriangleVectors k 𝒞 X) :
    turnTriangles k 𝒞 X (turnTriangles k 𝒞 X (turnTriangles k 𝒞 X v)) = v := by
  funext a b c
  change turnVector (turnVector (turnVector (turnVector (turnVector (turnVector (v a b c)))))) = _
  rw [turnVector_three, turnVector_three]

open Classical in
/-- The vector `φ` at one coloured triangle and zero at all others. -/
noncomputable def singleTriangle (x y z : GenericEnd k 𝒞 X) :
    TriangleVector x y z →ₗ[k] TriangleVectors k 𝒞 X :=
  (LinearMap.single k (fun a => ∀ b c, TriangleVector a b c) x).comp
    ((LinearMap.single k (fun b => ∀ c, TriangleVector x b c) y).comp
      (LinearMap.single k (fun c => TriangleVector x y c) z))

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A vector at its triangle. -/
theorem singleTriangle_self {x y z : GenericEnd k 𝒞 X} (φ : TriangleVector x y z) :
    singleTriangle x y z φ x y z = φ := by
  simp [singleTriangle]

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
open Classical in
/-- A vector away from its triangle. -/
theorem singleTriangle_of_ne {x y z a b c : GenericEnd k 𝒞 X} (φ : TriangleVector x y z)
    (h : ¬(a = x ∧ b = y ∧ c = z)) : singleTriangle x y z φ a b c = 0 := by
  by_cases ha : a = x
  · subst ha
    by_cases hb : b = y
    · subst hb
      simp [singleTriangle, Pi.single_eq_of_ne (show c ≠ z from fun hc => h ⟨rfl, rfl, hc⟩)]
    · simp [singleTriangle, Pi.single_eq_of_ne hb]
  · simp [singleTriangle, Pi.single_eq_of_ne ha]

/-- The change of the first vertex of one vector. -/
theorem turnTriangles_single {x y z : GenericEnd k 𝒞 X} (φ : TriangleVector x y z) :
    turnTriangles k 𝒞 X (singleTriangle x y z φ) =
      singleTriangle y z x (turnVector (turnVector φ)) := by
  funext a b c
  change turnVector (turnVector (singleTriangle x y z φ c a b)) = _
  by_cases h : a = y ∧ b = z ∧ c = x
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [singleTriangle_self, singleTriangle_self]
  · rw [singleTriangle_of_ne _ h, singleTriangle_of_ne _ fun h' => h ⟨h'.2.1, h'.2.2, h'.1⟩]
    exact ((turnEquiv k).trans (turnEquiv k)).map_zero

/-- The change back of the first vertex of one vector. -/
theorem turnTriangles_symm_single {x y z : GenericEnd k 𝒞 X} (φ : TriangleVector x y z) :
    (turnTriangles k 𝒞 X).symm (singleTriangle x y z φ) = singleTriangle z x y (turnVector φ) := by
  rw [LinearEquiv.symm_apply_eq, turnTriangles_single, turnVector_three]

/-- The projection to one coloured triangle. -/
def triangleProj (x y z : GenericEnd k 𝒞 X) :
    TriangleVectors k 𝒞 X →ₗ[k] TriangleVector x y z :=
  (LinearMap.proj (R := k) (φ := fun c => TriangleVector x y c) z).comp
    ((LinearMap.proj (R := k) (φ := fun b => ∀ c, TriangleVector x b c) y).comp
      (LinearMap.proj (R := k) (φ := fun a => ∀ b c, TriangleVector a b c) x))

/-- The vector of a triangle as a morphism from the reversed second end, which is given. -/
noncomputable def splitAt (x y z y' : GenericEnd k 𝒞 X) (hy : y.flip = y') :
    TriangleVector x y z →ₗ[k] (y'.obj ⟶ x.obj ⊗ z.obj) :=
  letI : ExactPairing y'.obj y.obj := endPairing (e := y'.1) (e' := y.1)
    (by subst hy; exact congrArg Subtype.val (GenericEnd.flip_flip y).symm)
  (splitEquiv k y'.obj).toLinearMap

/-- The vector of an opposite triangle as a morphism to the reversed second end, with the other
two given. -/
noncomputable def mergeAt (x z x' y' z' : GenericEnd k 𝒞 X) (hx : x.flip = x')
    (hz : z.flip = z') : TriangleVector z' y' x' →ₗ[k] (x.obj ⊗ z.obj ⟶ y'.obj) :=
  letI : ExactPairing x.obj x'.obj :=
    endPairing (e := x.1) (e' := x'.1) (congrArg Subtype.val hx).symm
  letI : ExactPairing z.obj z'.obj :=
    endPairing (e := z.1) (e' := z'.1) (congrArg Subtype.val hz).symm
  (mergeEquiv k (X := x.obj) (Z := z.obj)).toLinearMap

/-- The composite at `y'` of the vector of a triangle and of that of the opposite one, with the
three reversed ends given. -/
noncomputable def thetaComposite (x y z x' y' z' : GenericEnd k 𝒞 X) (hx : x.flip = x')
    (hy : y.flip = y') (hz : z.flip = z') :
    TriangleVector x y z →ₗ[k] TriangleVector z' y' x' →ₗ[k] (y'.obj ⟶ y'.obj) :=
  (Linear.comp y'.obj (x.obj ⊗ z.obj) y'.obj).compl₁₂
    (splitAt x y z y' hy) (mergeAt x z x' y' z' hx hz)

/-- The composite with the canonical reversed ends. -/
theorem thetaComposite_apply (x y z : GenericEnd k 𝒞 X) (φ : TriangleVector x y z)
    (ψ : TriangleVector z.flip y.flip x.flip) :
    thetaComposite x y z _ _ _ rfl rfl rfl φ ψ =
      Pivotal.splitLast y.flip.obj φ ≫ mergeEquiv k (X := x.obj) (Z := z.obj) ψ :=
  rfl

variable [AddCommGroup G] {d : C → k}

/-- The pairing of the vectors of opposite triangles. -/
noncomputable def trianglePairing (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (x y z : GenericEnd k 𝒞 X) : TriangleVectors k 𝒞 X →ₗ[k] TriangleVectors k 𝒞 X →ₗ[k] k :=
  haveI key (a : k) : endScalar k (a • 𝟙 y.flip.obj) = a :=
    (y.flip.isGenericSimple_obj hC).1.endScalar_eq rfl
  letI value : (y.flip.obj ⟶ y.flip.obj) →ₗ[k] k :=
    { toFun := fun f => d y.flip.obj * endScalar k f
      map_add' := fun f g => by
        obtain ⟨a, rfl⟩ : ∃ a : k, a • 𝟙 y.flip.obj = f := (y.flip.isGenericSimple_obj hC).1.2 f
        obtain ⟨b, rfl⟩ : ∃ b : k, b • 𝟙 y.flip.obj = g := (y.flip.isGenericSimple_obj hC).1.2 g
        simp only [← add_smul, key, mul_add]
      map_smul' := fun r f => by
        obtain ⟨a, rfl⟩ : ∃ a : k, a • 𝟙 y.flip.obj = f := (y.flip.isGenericSimple_obj hC).1.2 f
        simp only [smul_smul, key, RingHom.id_apply, smul_eq_mul]
        exact mul_left_comm _ _ _ }
  ((thetaComposite x y z _ _ _ rfl rfl rfl).compl₁₂ (triangleProj x y z)
    (triangleProj z.flip y.flip x.flip)).compr₂ value

variable (hC : IsAmbidextrousSpherical k 𝒞 X d)

/-- The pairing as a weighted scalar. -/
theorem trianglePairing_apply (x y z : GenericEnd k 𝒞 X) (u v : TriangleVectors k 𝒞 X) :
    trianglePairing hC x y z u v = d y.flip.obj * endScalar k (Pivotal.splitLast y.flip.obj
      (u x y z) ≫ mergeEquiv k (X := x.obj) (Z := z.obj) (v z.flip y.flip x.flip)) := by
  change _ = d y.flip.obj * endScalar k
    (thetaComposite x y z _ _ _ rfl rfl rfl (u x y z) (v z.flip y.flip x.flip))
  rfl

/-- The pairing with reversed ends given. -/
theorem trianglePairing_eq {x y z : GenericEnd k 𝒞 X} (x' y' z' : GenericEnd k 𝒞 X)
    (hx : x.flip = x') (hy : y.flip = y') (hz : z.flip = z') (u v : TriangleVectors k 𝒞 X) :
    trianglePairing hC x y z u v =
      d y'.obj * endScalar k (thetaComposite x y z x' y' z' hx hy hz (u x y z) (v z' y' x')) := by
  subst hx hy hz
  exact trianglePairing_apply hC x y z u v

/-- The first step of the symmetries: the opposite triangle first, one vertex further. -/
theorem trianglePairing_flip_turn (x y z : GenericEnd k 𝒞 X) (u v : TriangleVectors k 𝒞 X) :
    trianglePairing hC y.flip x.flip z.flip (turnTriangles k 𝒞 X v)
        ((turnTriangles k 𝒞 X).symm u) = trianglePairing hC x y z u v := by
  rw [trianglePairing_eq hC y x z y.flip_flip x.flip_flip z.flip_flip, trianglePairing_apply,
    hC.isPairwiseAmbidextrous.theta_turnRight _ _ (x.isGenericSimple_obj hC)
      (y.flip.isGenericSimple_obj hC) z.pairing_compatible]
  rfl

/-- The second step of the symmetries: the opposite triangle first, at its last vertex. -/
theorem trianglePairing_flip_turn_symm (x y z : GenericEnd k 𝒞 X) (u v : TriangleVectors k 𝒞 X) :
    trianglePairing hC x.flip z.flip y.flip ((turnTriangles k 𝒞 X).symm v)
        (turnTriangles k 𝒞 X u) = trianglePairing hC x y z u v := by
  rw [trianglePairing_eq hC x z y x.flip_flip z.flip_flip y.flip_flip, trianglePairing_apply,
    hC.isPairwiseAmbidextrous.theta_turnLeft _ _ (y.flip.isGenericSimple_obj hC)
      (z.isGenericSimple_obj hC) x.pairing_compatible
      (endPairing_compatible (e := x.flip.1) (e' := x.1) _ rfl)]
  rfl

/-- The pairing does not depend on the first vertex. -/
theorem trianglePairing_turn (x y z : GenericEnd k 𝒞 X) (u v : TriangleVectors k 𝒞 X) :
    trianglePairing hC y z x (turnTriangles k 𝒞 X u) ((turnTriangles k 𝒞 X).symm v) =
      trianglePairing hC x y z u v := by
  have key : ∀ (a b c : GenericEnd k 𝒞 X) (s t : TriangleVectors k 𝒞 X),
      trianglePairing hC c a b ((turnTriangles k 𝒞 X).symm s) (turnTriangles k 𝒞 X t) =
        trianglePairing hC a b c s t := by
    intro a b c s t
    have h := trianglePairing_flip_turn hC a.flip c.flip b.flip
      ((turnTriangles k 𝒞 X).symm t) (turnTriangles k 𝒞 X s)
    rw [a.flip_flip, c.flip_flip, b.flip_flip, trianglePairing_flip_turn_symm] at h
    rw [← h]
    congr 2
    rw [LinearEquiv.symm_apply_eq, turnTriangles_three]
  rw [← key y z x (turnTriangles k 𝒞 X u) ((turnTriangles k 𝒞 X).symm v),
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

/-- The pairing is symmetric. -/
theorem trianglePairing_swap (x y z : GenericEnd k 𝒞 X) (u v : TriangleVectors k 𝒞 X) :
    trianglePairing hC z.flip y.flip x.flip v u = trianglePairing hC x y z u v := by
  rw [← trianglePairing_flip_turn hC x y z, trianglePairing_turn]

end RelativeModular
