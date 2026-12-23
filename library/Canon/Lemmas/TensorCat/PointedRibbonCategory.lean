import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.CategoryTheory.Monoidal.Fusion.ModularData

/-!
# The pointed category of a bicharacter as a ribbon category

The category `TensorCat.Pointed b` of a bicharacter `b` on an abelian group `G` is braided and
rigid.  The twist `θ_x = b(x, x)` makes it a ribbon category in the sense of
`CategoryTheory.RibbonCategory`.  Over the complex numbers its classes of simple objects are
the elements of `G`, the dual of the class of `g` is the class of `-g`, all quantum dimensions
are `1`, and the entry of the `S`-matrix at the classes of `g` and `h` is the double braiding
`b(-g, h) b(h, -g)`.

* `TensorCat.Pointed.ribbonCategory`: the ribbon structure with twist `b(x, x)`.
* `TensorCat.Pointed.label`, `TensorCat.Pointed.labelEquiv`: the class of simple objects of a
  degree, a bijection from `G`.
* `TensorCat.Pointed.dualClass_label`: the dual of the class of `g` is the class of `-g`.
* `TensorCat.Pointed.sMatrix_label`, `TensorCat.Pointed.globalDim_eq_card`: the `S`-matrix and
  the global dimension.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section Ring

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]

namespace Pointed

variable {b : Bicharacter G R}

variable (b) in
/-- The pointed category of a bicharacter `b` is balanced, with twist `θ_x = b(x, x)`. -/
@[instance_reducible]
def balancedCategory : BalancedCategory (Pointed b) where
  twist x := isoOfUnit (b.toFun x.deg x.deg) rfl
  twist_naturality {x y} f := hom_ext (by
    by_cases h : x.deg = y.deg
    · simp only [scalar_comp, scalar_isoOfUnit_hom]
      rw [h, mul_comm]
    · simp [scalar_eq_zero f h])
  twist_tensor x y := hom_ext (by
    simp only [scalar_comp, scalar_isoOfUnit_hom, scalar_braiding_hom, scalar_tensorHom,
      deg_tensorObj, b.map_add_left, b.map_add_right, Units.val_mul]
    ring)

variable (b) in
/-- The pointed category of a bicharacter `b` is a ribbon category, with twist
`θ_x = b(x, x)`. -/
@[instance_reducible]
def ribbonCategory : RibbonCategory (Pointed b) :=
  { balancedCategory b with
    twist_rightDual := fun x => hom_ext (by
      rw [scalar_rightAdjointMate]
      change ((b.toFun (-x.deg) (-x.deg) : Rˣ) : R) = b.toFun x.deg x.deg
      rw [b.neg_left, b.neg_right, inv_inv]) }

attribute [local instance] ribbonCategory

/-- The scalar of the twist of the ribbon structure at `x` is `b(x, x)`. -/
theorem scalar_twist_hom (x : Pointed b) :
    scalar (BalancedCategory.twist x).hom = b.toFun x.deg x.deg := rfl

/-- The pivotal isomorphism `x ≅ x**` of the ribbon structure has scalar `1`. -/
theorem scalar_canonicalPivotal (x : Pointed b) :
    scalar (RibbonCategory.canonicalPivotal x) = 1 := by
  simp only [RibbonCategory.canonicalPivotal, scalar_comp, scalar_twist_hom,
    scalar_rightUnitor_inv, scalar_whiskerLeft, scalar_coevaluation, scalar_associator_inv,
    scalar_whiskerRight, scalar_braiding_hom, scalar_evaluation, scalar_leftUnitor_hom,
    deg_rightDual, mul_one, one_mul, b.neg_right]
  exact Units.mul_inv _

end Pointed

end Ring

section Field

namespace Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

/-- Over a field every object of the pointed category is absolutely simple: its
endomorphisms are the scalars. -/
instance isAbsolutelySimple (x : Pointed b) : IsAbsolutelySimple k x where
  surjective_algebraMap f :=
    ⟨scalar f, hom_ext (by rw [Algebra.algebraMap_eq_smul_one, scalar_smul]; simp)⟩

/-- The scalar of an endomorphism in the sense of `IsAbsolutelySimple.scalar` is its scalar. -/
theorem absScalar_eq_scalar {x : Pointed b} (f : x ⟶ x) :
    IsAbsolutelySimple.scalar k f = scalar f := by
  have h := congrArg scalar (Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := k) (X := x) f))
  rw [Algebra.algebraMap_eq_smul_one, scalar_smul] at h
  exact (mul_one _).symm.trans h

variable (b) in
/-- The class of simple objects of the pointed category whose objects have degree `g`, as an
element of `CategoryTheory.SimpleClass`. -/
def label (g : G) : CategoryTheory.SimpleClass (Pointed b) :=
  ⟨_root_.Quotient.mk (isIsomorphicSetoid (Pointed b)) ⟨g⟩, simple _⟩

/-- The chosen representative of the class of degree `g` has degree `g`. -/
theorem deg_out_label (g : G) : (label b g).1.out.deg = g :=
  deg_eq_of_iso (Nonempty.some (α := _ ≅ (⟨g⟩ : Pointed b))
    (_root_.Quotient.mk_out (s := isIsomorphicSetoid (Pointed b)) _))

variable (b) in
/-- The classes of simple objects of the pointed category over a field are the elements of
the group. -/
noncomputable def labelEquiv : G ≃ CategoryTheory.SimpleClass (Pointed b) where
  toFun := label b
  invFun a := a.1.out.deg
  left_inv := deg_out_label
  right_inv a := Subtype.ext (_root_.Quotient.out_eq (s := isIsomorphicSetoid (Pointed b)) a.1)

/-- The value of `labelEquiv` is `label`. -/
theorem labelEquiv_apply (g : G) : labelEquiv b g = label b g := rfl

/-- Classes of different degrees are different. -/
theorem label_injective : Function.Injective (label b) := (labelEquiv b).injective

/-- Every class of simple objects is the class of a degree. -/
theorem label_surjective : Function.Surjective (label b) := (labelEquiv b).surjective

/-- The dual of the class of degree `g` is the class of degree `-g`. -/
theorem dualClass_label (g : G) : dualClass (label b g).1 = (label b (-g)).1 := rfl

/-- The classes of simple objects are finite in number when the group is finite. -/
noncomputable instance fintypeLabel [Fintype G] :
    Fintype (CategoryTheory.SimpleClass (Pointed b)) :=
  Fintype.ofEquiv G (labelEquiv b)

/-- Equality of classes of simple objects is decidable when equality in the group is. -/
noncomputable instance decidableEqLabel [DecidableEq G] :
    DecidableEq (CategoryTheory.SimpleClass (Pointed b)) :=
  (labelEquiv b).symm.decidableEq

/-- A sum over the classes of simple objects is a sum over the group. -/
theorem sum_label [Fintype G] {M : Type*} [AddCommMonoid M]
    (f : CategoryTheory.SimpleClass (Pointed b) → M) : ∑ a, f a = ∑ g, f (label b g) :=
  ((labelEquiv b).sum_comp f).symm

end Pointed

end Field

section Complex

namespace Pointed

variable {G : Type u} [AddCommGroup G] {b : Bicharacter G ℂ}

attribute [local instance] ribbonCategory

/-- The quantum trace of an endomorphism of the pointed category over `ℂ`, for the twist
`b(x, x)`, is its scalar. -/
theorem qtrace_eq_scalar {x : Pointed b} (f : x ⟶ x) : RibbonCategory.qtrace f = scalar f := by
  rw [RibbonCategory.qtrace, absScalar_eq_scalar]
  simp only [scalar_comp, scalar_coevaluation, scalar_whiskerRight, scalar_canonicalPivotal,
    scalar_evaluation, mul_one, one_mul]

/-- Every object of the pointed category over `ℂ` has quantum dimension `1`. -/
theorem qdim_eq_one (x : Pointed b) : RibbonCategory.qdim ℂ x = 1 := by
  rw [RibbonCategory.qdim, absScalar_eq_scalar]
  simp only [RibbonCategory.dim, scalar_comp, scalar_coevaluation, scalar_whiskerRight,
    scalar_canonicalPivotal, scalar_evaluation, mul_one]

/-- The twist scalar of an object `x` of the pointed category over `ℂ` is `b(x, x)`. -/
theorem twistScalar_eq (x : Pointed b) :
    RibbonCategory.twistScalar x = b.toFun x.deg x.deg := by
  have h := congrArg scalar (Classical.epsilon_spec
    (p := fun c : ℂ => (BalancedCategory.twist x).hom = c • 𝟙 x)
    ⟨scalar (BalancedCategory.twist x).hom, hom_ext (by simp)⟩)
  rw [RibbonCategory.twistScalar]
  simpa [scalar_twist_hom] using h.symm

/-- The entry of the `S`-matrix of the pointed category over `ℂ` at the classes of degrees
`g` and `h` is the double braiding `b(-g, h) b(h, -g)`. -/
theorem sMatrix_label (g h : G) :
    RibbonCategory.sMatrix (Pointed b) (label b g) (label b h) =
      b.toFun (-g) h * b.toFun h (-g) := by
  rw [RibbonCategory.sMatrix, Matrix.of_apply, qtrace_eq_scalar]
  simp only [scalar_comp, scalar_braiding_hom, deg_rightDual,
    deg_out_label]

/-- The global dimension of the pointed category of a finite group over `ℂ` is the order of
the group. -/
theorem globalDim_eq_card [Fintype G] :
    RibbonCategory.globalDim (Pointed b) = Fintype.card G := by
  rw [RibbonCategory.globalDim, finsum_eq_sum_of_fintype]
  simp only [qdim_eq_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_congr (labelEquiv b)]

end Pointed

end Complex

end TensorCat
