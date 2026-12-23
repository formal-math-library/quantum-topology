import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtGenerators

/-!
# Bases of extensions over an exact functor

Finitely many classes are a basis of the extensions of an object, if every extension of its image
under an exact functor is uniquely a combination of them, with extensions of the object as
coefficients.

## Main definitions

* `EtaleCohomology.IsExtBasis`: the classes are a basis.

## Main results

* `EtaleCohomology.isExtBasis_iff`: the map given by the classes is bijective.
* `EtaleCohomology.IsExtBasis.of_iso`: products with isomorphisms.
-/

universe w w' v v' u u'

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] (U : A ⥤ B) [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] {ι : Type*} {M : ι → A} {N : B} {d : ι → ℕ}
  (x : ∀ i, Ext (U.obj (M i)) N (d i)) {X : A} {n : ℕ}

/-- A multiple of the class `x i`. It is zero, if its degree is too small. -/
def extTerm (i : ι) (y : d i ≤ n → Ext X (M i) (n - d i)) : Ext (U.obj X) N n :=
  if h : d i ≤ n then ((y h).mapExactFunctor U).comp (x i) (Nat.sub_add_cancel h) else 0

variable [Fintype ι]

variable (X n) in
/-- Every extension of the image of `X` is uniquely a combination of the classes `x i`. -/
def IsExtBasis : Prop :=
  ∀ z : Ext (U.obj X) N n, ∃! y : ∀ i, d i ≤ n → Ext X (M i) (n - d i), ∑ i, extTerm U x i (y i) = z

theorem sum_extTerm (y : ∀ i, d i ≤ n → Ext X (M i) (n - d i)) :
    ∑ i, extTerm U x i (y i) = extSum U x X n fun i ↦ y i i.2 := by
  refine (Fintype.sum_of_injective (fun i : {i // d i ≤ n} ↦ i.1) Subtype.val_injective _ _
    (fun i hi ↦ dif_neg fun h ↦ hi ⟨⟨i, h⟩, rfl⟩) fun i ↦ ?_).symm
  rw [extTerm, dif_pos i.2]

theorem isExtBasis_iff : IsExtBasis U x X n ↔ Function.Bijective (extSum U x X n) := by
  let e : (∀ i, d i ≤ n → Ext X (M i) (n - d i)) ≃ ∀ i : {i // d i ≤ n}, Ext X (M i) (n - d i) :=
    { toFun y i := y i i.2
      invFun y i h := y ⟨i, h⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine Iff.trans ?_ (Function.Bijective.of_comp_iff (extSum U x X n) e.bijective)
  rw [Function.bijective_iff_existsUnique]
  exact forall_congr' fun z ↦ existsUnique_congr fun y ↦ by rw [sum_extTerm]; rfl

section Iso

variable {U x} {M' : ι → A} {x' : ∀ i, Ext (U.obj (M' i)) N (d i)} (f : ∀ i, M' i ≅ M i)
  (hx : ∀ i, x' i = (Ext.mk₀ (U.map (f i).hom)).comp (x i) (zero_add _))

include hx

omit [Fintype ι] in
/-- The multiples of a class and of its product with an isomorphism. -/
theorem extTerm_of_iso (i : ι) (y : d i ≤ n → Ext X (M' i) (n - d i)) : extTerm U x' i y =
    extTerm U x i fun h ↦ (y h).comp (Ext.mk₀ (f i).hom) (add_zero _) := by
  rw [extTerm, extTerm]
  split_ifs with h
  · rw [hx, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero]
  · rfl

/-- The products of the classes in a basis with isomorphisms are a basis. -/
theorem IsExtBasis.of_iso (h : IsExtBasis U x X n) : IsExtBasis U x' X n := by
  intro z
  obtain ⟨y, hy, hu⟩ := h z
  have key (y : ∀ i, d i ≤ n → Ext X (M' i) (n - d i)) : ∑ i, extTerm U x' i (y i) =
      ∑ i, extTerm U x i fun h ↦ (y i h).comp (Ext.mk₀ (f i).hom) (add_zero _) :=
    Finset.sum_congr rfl fun i _ ↦ extTerm_of_iso f hx i (y i)
  refine ⟨fun i h ↦ (y i h).comp (Ext.mk₀ (f i).inv) (add_zero _), (key _).trans ?_,
    fun y' hy' ↦ ?_⟩
  · simpa using hy
  · rw [← hu _ ((key y').symm.trans hy')]
    simp

end Iso

end StatementNotions.EtaleCohomology
