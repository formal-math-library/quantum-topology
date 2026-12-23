import Canon.StatementNotions.WebsterWilliamson.QuotientStack.Sanity
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests of maps of quotient stacks

* A map of quotient stacks sends isomorphic points to isomorphic points.
* The maps of affine varieties are the maps of their algebras.
* The `n`-th powers of the points of the affine line are a map for the `n`-th powers of the
  multiplicative group. The squares of the points are no map for the identity of the group.
* The quotient of the affine line by the multiplicative group is a line bundle over the quotient of
  a point, so that it is smooth over it. The inclusion of the origin in the affine line is not
  smooth.
-/

namespace WebsterWilliamson.QuotientStack.StackMapSanity

open CategoryTheory Sanity

noncomputable section

variable {k : Type} [Field k]

/-- A map of quotient stacks sends isomorphic points to isomorphic points. -/
theorem nonempty_onPoints_iso {S T : QuotientStack k} (φ : Map S T) {A : Type} [CommRing A]
    [Algebra k A] {x y : S.Points A} (h : Nonempty (quotientPoint k x ≅ quotientPoint k y)) :
    Nonempty (quotientPoint k (φ.onPoints x) ≅ quotientPoint k (φ.onPoints y)) := by
  rw [nonempty_quotientPoint_iso_iff] at h ⊢
  obtain ⟨g, rfl⟩ := h
  exact ⟨_, (φ.onPoints_smul g x).symm⟩

theorem map_ext {S T : QuotientStack k} {φ ψ : Map S T}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A), φ.onGroup A g = ψ.onGroup A g)
    (h' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), φ.onPoints x = ψ.onPoints x) :
    φ = ψ := by
  obtain ⟨a, b, _, _, _⟩ := φ
  obtain ⟨a', b', _, _, _⟩ := ψ
  obtain rfl : a = a' := by
    funext A _ _
    exact MonoidHom.ext (h A)
  obtain rfl : @b = @b' := by
    funext A _ _ x
    exact h' A x
  rfl

section Affine

variable {L L' : Type} [CommRing L] [Algebra k L] [CommRing L'] [Algebra k L']

/-- The map of affine varieties that a map of their algebras gives. -/
def affineMap (u : L' →ₐ[k] L) : Map (affineStack k L) (affineStack k L') where
  onGroup _ _ _ := MonoidHom.id PUnit
  onPoints {A} _ _ (x : L →ₐ[k] A) := x.comp u
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- The maps of affine varieties are the maps of their algebras. -/
theorem bijective_affineMap :
    Function.Bijective (affineMap : (L' →ₐ[k] L) → Map (affineStack k L) (affineStack k L')) := by
  let e : (affineStack k L).Points L := AlgHom.id k L
  refine ⟨fun u u' h ↦ congrArg (fun φ : Map (affineStack k L) (affineStack k L') ↦ φ.onPoints e) h,
    fun φ ↦ ⟨φ.onPoints e, ?_⟩⟩
  refine map_ext (fun A _ _ g ↦ Subsingleton.elim (α := PUnit) _ _) fun A _ _ x ↦ ?_
  exact (φ.onPoints_mapPoint (x : L →ₐ[k] A) e).symm

end Affine

/-- The `n`-th powers of the points of the affine line and of the multiplicative group. -/
def powerMap (n : ℕ) : Map (lineStack k) (lineStack k) where
  onGroup A _ _ := powMonoidHom (α := Aˣ) n
  onPoints {A} _ _ (x : A) := (x ^ n : A)
  onGroup_mapGroup f _ := (map_pow (Units.map f.toMonoidHom) _ n).symm
  onPoints_mapPoint f _ := (map_pow f _ n).symm
  onPoints_smul {A} _ _ (g : Aˣ) (x : A) := (mul_pow (g : A) x n).trans
    (congrArg (· * x ^ n) (Units.val_pow_eq_pow_val g n).symm)

/-- The squares of the points are no map for the identity of the group. -/
theorem not_exists_square : ¬ ∃ φ : Map (lineStack k) (lineStack k), ∀ (A : Type) [CommRing A]
    [Algebra k A], φ.onGroup A = MonoidHom.id _ ∧
      ∀ x : A, φ.onPoints (linePoint k x) = linePoint k (x ^ 2) := by
  rintro ⟨φ, h⟩
  obtain ⟨h₁, h₂⟩ := h (LaurentPolynomial k)
  let t : (LaurentPolynomial k)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  have h₃ : φ.onPoints (linePoint k (t * 1 : LaurentPolynomial k)) =
      φ.onGroup (LaurentPolynomial k) t • φ.onPoints (linePoint k (1 : LaurentPolynomial k)) :=
    φ.onPoints_smul (A := LaurentPolynomial k) t (linePoint k 1)
  rw [h₁, h₂, h₂] at h₃
  have h₄ : (LaurentPolynomial.T 1 * 1 : LaurentPolynomial k) ^ 2 =
    LaurentPolynomial.T 1 * 1 ^ 2 := h₃
  rw [mul_one, one_pow, mul_one, LaurentPolynomial.T_pow] at h₄
  simpa using congrArg LaurentPolynomial.degree h₄

section Bundle

/-- The quotient of the affine line by the multiplicative group over the quotient of a point. -/
def lineBundle : Map (lineStack k) (classifyingStack k (unitsFunctor k)) where
  onGroup A _ _ := MonoidHom.id Aˣ
  onPoints _ := PUnit.unit
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- It is a line bundle. -/
theorem isAffineBundle_lineBundle : (lineBundle (k := k)).IsAffineBundle Unit := by
  intro A _ _ y
  refine ⟨(MvPolynomial.X () : MvPolynomial Unit A), (1 : (MvPolynomial Unit A)ˣ), rfl, ?_⟩
  intro C _ _ f (x : C) (h : Cˣ) _
  let g : MvPolynomial Unit A →ₐ[k] C :=
    { MvPolynomial.eval₂Hom f.toRingHom fun _ ↦ h * x with
      commutes' c := (MvPolynomial.eval₂_C f.toRingHom _ _).trans (f.commutes c) }
  have hg : g (MvPolynomial.X ()) = h * x := MvPolynomial.eval₂_X _ _ _
  have h₁ (g : MvPolynomial Unit A →ₐ[k] C) (h : Cˣ) :
      Units.map g.toMonoidHom 1 * h = h := by
    rw [map_one, one_mul]
  refine ⟨(g, h), ⟨AlgHom.ext fun a ↦ MvPolynomial.eval₂_C f.toRingHom _ a, hg.symm, h₁ g h⟩, ?_⟩
  rintro ⟨g', h'⟩ ⟨e₁, e₂, e₃⟩
  obtain rfl : h' = h := (h₁ g' h').symm.trans e₃
  refine Prod.ext (AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun a ↦ ?_) ?_)) rfl
  · exact congr($e₁ a).trans (MvPolynomial.eval₂_C f.toRingHom _ a).symm
  · exact fun _ ↦ e₂.symm.trans hg.symm

/-- It is smooth over the quotient of a point. -/
theorem isSmooth_lineBundle : (lineBundle (k := k)).IsSmooth :=
  isAffineBundle_lineBundle.isSmooth

/-- The inclusion of the origin in the affine line. -/
def origin : Map (pointStack k) (affineStack k (Polynomial k)) where
  onGroup _ _ _ := MonoidHom.id PUnit
  onPoints {A} _ _ _ := (Polynomial.aeval (0 : A) : Polynomial k →ₐ[k] A)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint {A B} _ _ _ _ f _ := by
    refine Polynomial.algHom_ext (f := (_ : Polynomial k →ₐ[k] B)) ?_
    exact (Polynomial.aeval_X _).trans
      ((map_zero f).symm.trans (congrArg f (Polynomial.aeval_X (0 : A)).symm))
  onPoints_smul _ _ := rfl

/-- The inclusion of the origin in the affine line is not smooth. -/
theorem not_isSmooth_origin : ¬ (origin (k := k)).IsSmooth := by
  intro h
  have := subsingleton_of_isSmooth (h ((isSmooth_pointStack_iff k (A := k) PUnit.unit).2
    inferInstance)) (Polynomial.aeval_X (0 : k))
  exact false_of_nontrivial_of_subsingleton k

end Bundle

end

end WebsterWilliamson.QuotientStack.StackMapSanity
