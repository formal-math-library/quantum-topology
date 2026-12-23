import Canon.ClassicalLanglands.ChernClass
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.SixOperations.FunctionsQuotient
import Canon.Lemmas.ClassicalLanglands.SixOperations.RegularKoszulCoordinates
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpaceCrystalsWeyl
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpaceCoordinates

/-!
# Classes of degree one of the functions

Let `X` be affine with coordinates `x₀, …, xₙ` over a field of characteristic zero. A function `f`
that is constant in the first directions and no derivative in the last one gives a class in
`Ext¹(O, O)` that is not zero, the one of `f dxₙ`. As `Ext^q(O, D)` vanishes away from the
dimension, for `n ≠ 0` the product of such a class with that of `0 → N → D → O → 0` is not zero.

Both apply to affine space without a coordinate hyperplane, where `f` is the inverse of the
coordinate.

## Main results

* `SatakeTheory.ext_structureModule_unit_eq_zero`: `Ext^q(O, D)`.
* `SatakeTheory.exists_ext_one_ne_zero`: classes of degree one.
* `SatakeTheory.comp_extClass_augmentation_ne_zero`: products of two classes of degree one.
* `SatakeTheory.exists_ext_one_puncturedSpace_ne_zero`: the example.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Abelian Limits AlgebraicGeometry DerivedGeometry
  TopologicalSpace Opposite ClassicalLanglands
open ClassicalLanglands.SixOperations ClassicalLanglands.SixOperations.RightQuotient
  ClassicalLanglands.SixOperations.SheafRightQuotient
  ClassicalLanglands.SixOperations.RelativeDeRham ClassicalLanglands.SixOperations.FunctionsQuotient

namespace SatakeTheory

/-- A map out of a quotient of a tower that is no multiple of the next endomorphism gives a class
of degree one that is not zero. -/
theorem extClass_comp_ne_zero {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {d : ℕ}
    (T : RegularTower C d) (i : Fin d) {M : C} (g : T.obj i ⟶ M) (hg : ∀ g', T.endo i i ≫ g' ≠ g) :
    (T.shortExact i).extClass.comp (Ext.mk₀ g) (add_zero 1) ≠ 0 := fun h => by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ (T.shortExact i) M (Ext.mk₀ g)
    (add_zero 1) h
  obtain ⟨g', rfl⟩ := Ext.addEquiv₀.symm.surjective y
  exact hg g' ((Ext.mk₀_bijective _ _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hy))

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

section Affine

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (hX : IsAffineOpen (⊤ : X.left.Opens)) {n : ℕ}

include hX in
/-- **`Ext^q(O, D)` vanishes away from the dimension.** -/
theorem ext_structureModule_unit_eq_zero [Smooth X.hom]
    (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n)) {q : ℕ} (hq : q ≠ n)
    (x : Ext (structureModule X) (SheafOfModules.unit (differentialOperatorSheaf X)) q) :
    x = 0 := by
  have h := ext_chart_eq_zero X hX c id (SheafOfModules.unit (differentialOperatorSheaf X))
    Function.injective_id isQuasicoherentDModule_unit
    (isLeftRegular_op_self (differentialFrameOn X hX c) id Function.injective_id) hq
    ((Ext.mk₀ (quotStructureIso hX c).hom).comp x (zero_add q))
  have e := congrArg (fun z => (Ext.mk₀ (quotStructureIso hX c).inv).comp z (zero_add q)) h
  simpa using e

include hX in
/-- **The product of a class of degree one with that of `0 → N → D → O → 0` is not zero** if the
dimension is not one. -/
theorem comp_extClass_augmentation_ne_zero [Smooth X.hom]
    (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n)) (hn : 1 ≠ n)
    {x : Ext (structureModule X) (structureModule X) 1} (hx : x ≠ 0) :
    x.comp (augmentationSequence_shortExact X).extClass (rfl : 1 + 1 = 2) ≠ 0 := fun h => by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ (augmentationSequence_shortExact X) x rfl h
  have h0 : y = 0 := ext_structureModule_unit_eq_zero hX c hn y
  rw [h0, Ext.zero_comp] at hy
  exact hx hy.symm

variable (c : CoordinateSystem k Γ(X.left, ⊤) (Fin (n + 1)))

/-- The resolution of the functions by the coordinate derivations. -/
abbrev coordinateTower : RegularTower (SheafOfModules.{u} (differentialOperatorSheaf X)) (n + 1) :=
  tower _ (commute_chartOps X hX c id) (isLocallyRightRegular_op X hX c id Function.injective_id)

/-- Maps out of the bottom of the resolution are the sections. -/
abbrev towerValue (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((coordinateTower hX c).obj 0 ⟶ M) ≃+ M.val.obj (op ⊤) :=
  towerSections _ (commute_chartOps X hX c id)
    (isLocallyRightRegular_op X hX c id Function.injective_id) M

/-- The endomorphisms of the resolution act on functions as the coordinate derivations. -/
theorem towerValue_endo (i : Fin (n + 1))
    (g : (coordinateTower hX c).obj 0 ⟶ structureModule X) :
    (towerValue hX c _ ((coordinateTower hX c).endo i 0 ≫ g) : Γ(X.left, ⊤)) =
      c.deriv i (towerValue hX c _ g : Γ(X.left, ⊤)) :=
  (towerSections_endo _ _ _ _ i g).trans (differentialFrameOn_op_apply X hX c i _)

include hX c in
/-- **A function constant in the first directions and no derivative in the last one gives a class of
degree one that is not zero.** -/
theorem exists_ext_one_ne_zero (f : Γ(X.left, ⊤)) (hf : ∀ i : Fin n, c.deriv i.castSucc f = 0)
    (hf' : ∀ h, c.deriv (Fin.last n) h ≠ f) :
    ∃ x : Ext (structureModule X) (structureModule X) 1, x ≠ 0 := by
  let T := coordinateTower hX c
  let g₀ : T.obj 0 ⟶ structureModule X := (towerValue hX c _).symm f
  have hg₀ : (towerValue hX c _ g₀ : Γ(X.left, ⊤)) = f := (towerValue hX c _).apply_symm_apply _
  obtain ⟨g, hg⟩ := (T.exists_fromZero_comp_iff g₀ n (Nat.le_succ n)).2 fun i hi => by
    refine (towerValue hX c _).injective ((towerValue_endo hX c i g₀).trans ?_)
    rw [hg₀, show i = (⟨i.1, hi⟩ : Fin n).castSucc from rfl, hf]
    exact (map_zero _).symm
  let δ : Ext (quot (differentialOperatorSheaf X) (chartOps X hX c id) (n + 1))
      (structureModule X) 1 :=
    (T.shortExact (Fin.last n)).extClass.comp (Ext.mk₀ g) (add_zero 1)
  have h : δ ≠ 0 := extClass_comp_ne_zero T (Fin.last n) g fun g' hg' => by
    refine hf' (towerValue hX c _ (T.fromZero n ≫ g')) ((towerValue_endo hX c _ _).symm.trans
      (Eq.trans ?_ hg₀))
    refine congrArg (towerValue hX c _) ?_
    rw [← hg, ← hg', ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ g') (T.endo_fromZero (Fin.last n) n)
  refine ⟨(Ext.mk₀ (quotStructureIso hX c).inv).comp δ (zero_add 1), fun h0 => h ?_⟩
  have e := congrArg (fun z => (Ext.mk₀ (quotStructureIso hX c).hom).comp z (zero_add 1)) h0
  simpa using e

end Affine

section Inverse

open MvPolynomial

/-- A variable times the derivative in its direction: the coefficients are multiplied by the
exponents. -/
theorem coeff_X_mul_pderiv {σ R : Type*} [CommSemiring R] (i : σ) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (X i * pderiv i p) = m i * coeff m p := by
  classical
  rw [coeff_X_mul']
  split_ifs with h
  · have h1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h)
    rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1), mul_comm,
      Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel h1]
  · rw [Finsupp.notMem_support_iff.1 h, Nat.cast_zero, zero_mul]

variable {k : Type*} [Field k] {n : ℕ} {B : Type*} [CommRing B]
  [Algebra (MvPolynomial (Fin n) k) B] [Algebra k B] [IsScalarTower k (MvPolynomial (Fin n) k) B]
  (i : Fin n) [IsLocalization.Away (X i : MvPolynomial (Fin n) k) B]

/-- The coordinate derivations on the complement of a coordinate hyperplane. -/
theorem deriv_localization_algebraMap (j : Fin n) (p : MvPolynomial (Fin n) k) :
    ((polynomialCoordinates k n).localization (.powers (X i)) B).deriv j (algebraMap _ B p) =
      algebraMap _ B (pderiv j p) :=
  (CoordinateSystem.deriv_localization _ _ _ j p).trans
    (congrArg (fun d : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) =>
      algebraMap _ B (d p)) (polynomialCoordinates_deriv k n j))

/-- The inverse of a variable is constant in the other directions. -/
theorem deriv_invSelf {j : Fin n} (hj : j ≠ i) :
    ((polynomialCoordinates k n).localization (.powers (X i)) B).deriv j
      (IsLocalization.Away.invSelf (X i : MvPolynomial (Fin n) k)) = 0 := by
  let D := ((polynomialCoordinates k n).localization (.powers (X i)) B).deriv j
  have h2 := IsLocalization.Away.mul_invSelf (S := B) (X i : MvPolynomial (Fin n) k)
  have h3 := congrArg D h2
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, deriv_localization_algebraMap,
    pderiv_X_of_ne hj.symm, map_zero, smul_zero, add_zero, smul_eq_mul] at h3
  have h4 := congrArg (IsLocalization.Away.invSelf (X i : MvPolynomial (Fin n) k) * ·) h3
  linear_combination h4 - D _ * h2

/-- The inverse of a variable is no derivative in its direction. -/
theorem deriv_ne_invSelf (h : B) :
    ((polynomialCoordinates k n).localization (.powers (X i)) B).deriv i h ≠
      IsLocalization.Away.invSelf (X i : MvPolynomial (Fin n) k) := fun e => by
  let P := MvPolynomial (Fin n) k
  let D := ((polynomialCoordinates k n).localization (.powers (X i)) B).deriv i
  let t : B := algebraMap P B (X i)
  have hD : ∀ p : P, D (algebraMap P B p) = algebraMap P B (pderiv i p) :=
    deriv_localization_algebraMap i i
  obtain ⟨N, p, hp⟩ := IsLocalization.Away.surj (X i : P) h
  have ht : t * D (t ^ N) = N * t ^ N := by
    rw [← map_pow, hD, ← map_mul, ← map_natCast (algebraMap P B), ← map_mul]
    refine congrArg _ (MvPolynomial.ext _ _ fun m => ?_)
    rw [coeff_X_mul_pderiv, ← map_natCast (C : k →+* P), coeff_C_mul, coeff_X_pow]
    split_ifs with hm
    · rw [← hm, Finsupp.single_eq_same]
    · rw [mul_zero, mul_zero]
  have h1 : algebraMap P B ((N : P) * p + X i ^ N) = algebraMap P B (X i * pderiv i p) := by
    have h2 : t * IsLocalization.Away.invSelf (X i : P) = 1 := IsLocalization.Away.mul_invSelf _
    have h3 : D (h * t ^ N) = algebraMap P B (pderiv i p) := by rw [← hD, ← hp]
    rw [Derivation.leibniz, show D h = _ from e, smul_eq_mul, smul_eq_mul] at h3
    rw [map_add, map_mul, map_mul, map_natCast, map_pow, ← h3, ← hp]
    change (N : B) * (h * t ^ N) + t ^ N = t * _
    linear_combination -h * ht - t ^ N * h2
  have h4 := IsLocalization.injective B
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero i)) h1
  have h5 := congrArg (coeff (Finsupp.single i N)) h4
  rw [coeff_X_mul_pderiv, coeff_add, ← map_natCast (C : k →+* P), coeff_C_mul, coeff_X_pow,
    if_pos rfl, Finsupp.single_eq_same, add_eq_left] at h5
  exact one_ne_zero h5

end Inverse

section PuncturedSpace

variable (k : Type u) [Field k] (n : ℕ)

/-- Affine space of dimension `n + 1` without the last coordinate hyperplane. -/
abbrev puncturedSpace : Over (Spec (CommRingCat.of k)) :=
  DifferentialOperatorSheafTests.specOver k
    (Localization.Away (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) k))

theorem isAffineOpen_puncturedSpace : IsAffineOpen (⊤ : (puncturedSpace k n).left.Opens) :=
  haveI : IsAffine (puncturedSpace k n).left := inferInstanceAs (IsAffine (Spec _))
  isAffineOpen_top _

instance smoothOfRelativeDimension_puncturedSpace :
    SmoothOfRelativeDimension (n + 1) (puncturedSpace k n).hom := by
  let P := MvPolynomial (Fin (n + 1)) k
  let A := Localization.Away (MvPolynomial.X (Fin.last n) : P)
  have h : Algebra.IsStandardSmoothOfRelativeDimension (n + 1) k P := by
    have := Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin (n + 1))
    rwa [Nat.card_fin] at this
  have h' : Algebra.IsStandardSmoothOfRelativeDimension 0 P A :=
    .localization_away (MvPolynomial.X (Fin.last n))
  have hA : Algebra.IsStandardSmoothOfRelativeDimension (n + 1) k A := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.trans (n + 1) 0 k P A
    rwa [zero_add] at this
  change SmoothOfRelativeDimension (n + 1) (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (n + 1)), CommRingCat.hom_ofHom]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 hA)

instance smooth_puncturedSpace : Smooth (puncturedSpace k n).hom :=
  SmoothOfRelativeDimension.smooth (n + 1) _

/-- The functions of the punctured space are the polynomials with the last variable inverted. -/
theorem exists_isLocalization_puncturedSpace :
    ∃ (_ : Algebra (MvPolynomial (Fin (n + 1)) k) Γ((puncturedSpace k n).left, ⊤))
      (_ : IsScalarTower k (MvPolynomial (Fin (n + 1)) k) Γ((puncturedSpace k n).left, ⊤)),
      IsLocalization.Away (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) k)
        Γ((puncturedSpace k n).left, ⊤) := by
  let P := MvPolynomial (Fin (n + 1)) k
  let A := Localization.Away (MvPolynomial.X (Fin.last n) : P)
  let B := Γ((puncturedSpace k n).left, ⊤)
  let σ : A ≃ₐ[k] B := functionsOnSpec k A
  let : Algebra A B := σ.toAlgHom.toRingHom.toAlgebra
  let : Algebra P B := (σ.toAlgHom.toRingHom.comp (algebraMap P A)).toAlgebra
  have : IsScalarTower P A B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k P B := .of_algebraMap_eq fun r => (σ.commutes r).symm.trans
    (congrArg σ (IsScalarTower.algebraMap_apply k P A r))
  exact ⟨‹_›, ‹_›, IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofRingEquiv
    (f := σ.toRingEquiv) (show ∀ p : P, σ (algebraMap P A p) = algebraMap P B p from fun _ => rfl))⟩

/-- The coordinates of the punctured space, with the inverse of the last one. -/
theorem exists_coordinates_puncturedSpace :
    ∃ (c : CoordinateSystem k Γ((puncturedSpace k n).left, ⊤) (Fin (n + 1)))
      (f : Γ((puncturedSpace k n).left, ⊤)), c.coord (Fin.last n) * f = 1 ∧
        (∀ i : Fin n, c.deriv i.castSucc f = 0) ∧ ∀ h, c.deriv (Fin.last n) h ≠ f := by
  let P := MvPolynomial (Fin (n + 1)) k
  let B := Γ((puncturedSpace k n).left, ⊤)
  obtain ⟨_, _, _⟩ := exists_isLocalization_puncturedSpace k n
  exact ⟨(polynomialCoordinates k (n + 1)).localization (.powers (MvPolynomial.X (Fin.last n))) B,
    IsLocalization.Away.invSelf (MvPolynomial.X (Fin.last n) : P),
    IsLocalization.Away.mul_invSelf (MvPolynomial.X (Fin.last n) : P),
    fun i => deriv_invSelf (Fin.last n) i.castSucc_lt_last.ne, deriv_ne_invSelf (Fin.last n)⟩

variable [CharZero k]

/-- **There is a class of degree one on the punctured space that is not zero**, that of `dx / x`. -/
theorem exists_ext_one_puncturedSpace_ne_zero :
    ∃ x : Ext (structureModule (puncturedSpace k n)) (structureModule (puncturedSpace k n)) 1,
      x ≠ 0 :=
  let ⟨c, f, _, hf, hf'⟩ := exists_coordinates_puncturedSpace k n
  exists_ext_one_ne_zero (isAffineOpen_puncturedSpace k n) c f hf hf'

/-- **Two classes of degree one on the punctured space whose product is not zero**, in dimension at
least two. -/
theorem exists_comp_extClass_puncturedSpace_ne_zero (hn : n ≠ 0) :
    ∃ x : Ext (structureModule (puncturedSpace k n)) (structureModule (puncturedSpace k n)) 1,
      x.comp (augmentationSequence_shortExact (puncturedSpace k n)).extClass
        (rfl : 1 + 1 = 2) ≠ 0 :=
  let ⟨c, _⟩ := exists_coordinates_puncturedSpace k n
  let ⟨x, hx⟩ := exists_ext_one_puncturedSpace_ne_zero k n
  ⟨x, comp_extClass_augmentation_ne_zero (isAffineOpen_puncturedSpace k n) c (by omega) hx⟩

end PuncturedSpace

end SatakeTheory
