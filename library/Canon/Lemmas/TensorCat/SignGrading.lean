/-
Gradings by the two signs of representation categories of commutative groups.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.Lemmas.TensorCat.ToricRep
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The grading of representations by the sign of an involution

Let `G` be a commutative group, `z` an element of `G` with `z * z = 1` and `k` a field in which
`2` is invertible. Every representation of `G` over `k` is the direct sum of the two eigenspaces
of `z`, for the scalars `1` and `-1`, and these are subrepresentations. This grades the category
of representations by the group `ℤˣ` of the two signs:

* `Rep.signComponent z s`: the representations on which `z` acts by the scalar of the sign `s`;
* `Rep.isoSignBiproduct`: a representation is the biproduct of its two eigenspaces;
* `Rep.signGrading`: the grading, as a `CategoryTheory.MonoidalCategory.Grading`, once a
  nonzero representation on which `z` acts by `-1` is given.

Two cases are spelled out for tests:

* `TensorCat.ToricRep.chargeGrading`: the toric code graded by the charge, the sign by which
  `(-1, 1)` acts; the electric line has degree `-1` and the magnetic line has degree `1`;
* `Rep.lineGrading`: the representations of the group of two signs over the rationals, graded
  by the sign by which `-1` acts.

The last sections are about any grading `γ`: when its component of degree `1` contains the
unit object, that component is closed under tensor products (`Grading.isMonoidal_one`), so it
is a full monoidal subcategory; and every category that is not zero is graded by the group
with one element (`Grading.punit`).
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace Rep

variable {k : Type u} [Field k] {G : Type u} [CommGroup G]

/-- The scalar `1` or `-1` of the field `k` attached to a unit of the integers. -/
def unitScalar (k : Type u) [Field k] (s : ℤˣ) : k := ((s : ℤ) : k)

/-- The scalar of the sign `1` is `1`. -/
@[simp] theorem unitScalar_one : unitScalar k 1 = 1 := by
  simp [unitScalar]

/-- The scalar of the sign `-1` is `-1`. -/
@[simp] theorem unitScalar_neg_one : unitScalar k (-1) = -1 := by
  simp [unitScalar]

/-- The scalar of a product of signs is the product of their scalars. -/
theorem unitScalar_mul (s t : ℤˣ) : unitScalar k (s * t) = unitScalar k s * unitScalar k t := by
  simp [unitScalar]

/-- The scalar of a sign squares to `1`. -/
theorem unitScalar_mul_self (s : ℤˣ) : unitScalar k s * unitScalar k s = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- The scalars of the two signs differ when `2` is not zero in `k`. -/
theorem unitScalar_sub_ne_zero (h2 : (2 : k) ≠ 0) {s t : ℤˣ} (hst : s ≠ t) :
    unitScalar k s - unitScalar k t ≠ 0 := by
  obtain rfl := Int.units_ne_iff_eq_neg.1 hst
  rcases Int.units_eq_one_or t with rfl | rfl
  · rw [unitScalar_neg_one, unitScalar_one]
    intro h
    apply h2
    linear_combination -h
  · rw [neg_neg, unitScalar_neg_one, unitScalar_one]
    intro h
    apply h2
    linear_combination h

variable (z : G)

/-- The representations on which the element `z` acts by the scalar of the sign `s`. -/
def signComponent (s : ℤˣ) : ObjectProperty (Rep.{u} k G) :=
  fun X => ∀ x : X.V, X.ρ z x = unitScalar k s • x

/-- The element `z` acts on `X` by the scalar of `s` exactly when its action, as an
endomorphism of `X`, is that scalar. -/
theorem signComponent_iff_applyAsHom (s : ℤˣ) (X : Rep.{u} k G) :
    signComponent z s X ↔ X.applyAsHom z = unitScalar k s • 𝟙 X := by
  constructor
  · intro h
    ext x
    exact h x
  · intro h x
    exact congrArg (fun f : X ⟶ X => f.hom x) h

variable {z}

/-- The element `z` commutes with every element of the commutative group `G`. -/
theorem rho_comm_apply (X : Rep.{u} k G) (g : G) (x : X.V) :
    X.ρ z (X.ρ g x) = X.ρ g (X.ρ z x) := by
  rw [← LinearMap.comp_apply, ← Rep.ρ_mul, mul_comm, Rep.ρ_mul, LinearMap.comp_apply]

variable (z) in
/-- The eigenspace of `z` in `X` for the scalar of the sign `s`. -/
def signEigenspace (X : Rep.{u} k G) (s : ℤˣ) : Submodule k X.V where
  carrier := {x | X.ρ z x = unitScalar k s • x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, smul_add]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [map_smul, hx, smul_comm]

/-- The eigenspaces of `z` are stable under the group. -/
theorem signEigenspace_le_comap (X : Rep.{u} k G) (s : ℤˣ) (g : G) :
    signEigenspace z X s ≤ (signEigenspace z X s).comap (X.ρ g) :=
  fun x (hx : X.ρ z x = unitScalar k s • x) => by
    show X.ρ z (X.ρ g x) = unitScalar k s • X.ρ g x
    rw [rho_comm_apply, hx, map_smul]

variable (z) in
/-- The eigenspace of `z` in `X` for the sign `s`, as a subrepresentation. -/
abbrev signSummand (X : Rep.{u} k G) (s : ℤˣ) : Rep.{u} k G :=
  X.subrepresentation (signEigenspace z X s) (signEigenspace_le_comap X s)

/-- On the eigenspace for the sign `s`, the element `z` acts by the scalar of `s`. -/
theorem signSummand_mem (X : Rep.{u} k G) (s : ℤˣ) : signComponent z s (signSummand z X s) :=
  fun y => Subtype.ext y.2

variable (z) in
/-- The projection `x ↦ (x + s z x) / 2` onto the eigenspace for the sign `s`, as a linear
map. -/
def signProjection (X : Rep.{u} k G) (s : ℤˣ) : X.V →ₗ[k] X.V :=
  (2⁻¹ : k) • (LinearMap.id + unitScalar k s • X.ρ z)

/-- The value of the projection onto the eigenspace for the sign `s`. -/
theorem signProjection_apply (X : Rep.{u} k G) (s : ℤˣ) (x : X.V) :
    signProjection z X s x = (2⁻¹ : k) • (x + unitScalar k s • X.ρ z x) := rfl

/-- The projection lands in the eigenspace. -/
theorem signProjection_mem (hz : z * z = 1) (X : Rep.{u} k G) (s : ℤˣ) (x : X.V) :
    signProjection z X s x ∈ signEigenspace z X s := by
  show X.ρ z (signProjection z X s x) = unitScalar k s • signProjection z X s x
  have hsq : X.ρ z (X.ρ z x) = x := by
    rw [← LinearMap.comp_apply, ← Rep.ρ_mul, hz]
    simp
  have key : (unitScalar k s * unitScalar k s) • X.ρ z x = X.ρ z x := by
    rw [unitScalar_mul_self, one_smul]
  rw [signProjection_apply, map_smul, map_add, map_smul, hsq]
  linear_combination (norm := module) (-(2⁻¹ : k)) • key

/-- There is no nonzero morphism between representations on which `z` acts by the scalars of
two different signs. -/
theorem hom_eq_zero_of_signComponent (h2 : (2 : k) ≠ 0) {s t : ℤˣ} (hst : s ≠ t)
    {X Y : Rep.{u} k G} (hX : signComponent z s X) (hY : signComponent z t Y) (f : X ⟶ Y) :
    f = 0 := by
  ext x
  have h := Rep.hom_comm_apply f z x
  rw [hX, hY, map_smul] at h
  have h' : (unitScalar k s - unitScalar k t) • f.hom x = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.1 h').resolve_left (unitScalar_sub_ne_zero h2 hst)

/-- The category of representations is abelian, hence has finite biproducts. -/
theorem hasFiniteBiproducts_rep : HasFiniteBiproducts (Rep.{u} k G) :=
  Abelian.hasFiniteBiproducts

attribute [local instance] hasFiniteBiproducts_rep

variable (z) in
/-- The projection of `X` onto its eigenspace for the sign `s`, as a morphism of
representations. -/
def signProjectionHom (hz : z * z = 1) (X : Rep.{u} k G) (s : ℤˣ) : X ⟶ signSummand z X s :=
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict (signEigenspace z X s) (signProjection z X s)
        (signProjection_mem hz X s)
      isIntertwining' := fun g => by
        ext x
        show signProjection z X s (X.ρ g x) = X.ρ g (signProjection z X s x)
        rw [signProjection_apply, signProjection_apply, map_smul, map_add, map_smul,
          rho_comm_apply] }

variable (z) in
/-- Every representation is the biproduct of its two eigenspaces for `z`. -/
def isoSignBiproduct (h2 : (2 : k) ≠ 0) (hz : z * z = 1) (X : Rep.{u} k G) :
    X ≅ ⨁ (fun s : ℤˣ => signSummand z X s) where
  hom := biproduct.lift fun s => signProjectionHom z hz X s
  inv := biproduct.desc fun s => Rep.subtype X (signEigenspace z X s)
    (signEigenspace_le_comap X s)
  hom_inv_id := by
    rw [biproduct.lift_desc, UnitsInt.univ,
      Finset.sum_pair (Int.units_ne_iff_eq_neg.2 (neg_neg 1).symm)]
    ext x
    show signProjection z X 1 x + signProjection z X (-1) x = x
    rw [signProjection_apply, signProjection_apply, unitScalar_one, unitScalar_neg_one]
    have h : (2⁻¹ : k) + 2⁻¹ = 1 := by field_simp; norm_num
    linear_combination (norm := module) h • x
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun i => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    by_cases h : j = i
    · subst h
      rw [biproduct.ι_π_self]
      ext y
      have hy : X.ρ z (y : X.V) = unitScalar k j • (y : X.V) := y.2
      show signProjection z X j (y : X.V) = y
      rw [signProjection_apply, hy, smul_smul, unitScalar_mul_self, one_smul]
      have h : (2⁻¹ : k) + 2⁻¹ = 1 := by field_simp; norm_num
      linear_combination (norm := module) h • (y : X.V)
    · rw [biproduct.ι_π_ne _ h]
      exact hom_eq_zero_of_signComponent h2 h (signSummand_mem X j) (signSummand_mem X i) _

/-- The unit object, the trivial representation, lies in the component of the sign `1`. -/
theorem signComponent_one_unit : signComponent z 1 (𝟙_ (Rep.{u} k G)) := fun x => by
  show x = unitScalar k 1 • x
  rw [unitScalar_one, one_smul]

/-- The unit object of the category of representations is not a zero object. -/
theorem not_isZero_unit : ¬ IsZero (𝟙_ (Rep.{u} k G)) := fun h => by
  have h1 : Subsingleton (𝟙_ (Rep.{u} k G)).V := (Rep.isZero_iff (M := _)).1 h
  have h2 : Subsingleton k := h1
  exact not_subsingleton k h2

/-- The tensor product of representations on which `z` acts by the scalars of `s` and of `t`
is one on which `z` acts by the scalar of `s * t`. -/
theorem signComponent_tensor {s t : ℤˣ} {X Y : Rep.{u} k G} (hX : signComponent z s X)
    (hY : signComponent z t Y) : signComponent z (s * t) (X ⊗ Y) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    show TensorProduct.map (X.ρ z) (Y.ρ z) (x ⊗ₜ y) = _
    rw [TensorProduct.map_tmul, hX, hY, TensorProduct.smul_tmul_smul, unitScalar_mul]
  | add a b ha hb => rw [map_add, ha, hb, smul_add]

variable (z) in
/-- The grading of the representations of a commutative group by the two signs: the component
of `s` consists of the representations on which the involution `z` acts by the scalar of `s`.
The representation `L` shows that the component of `-1` is not zero. -/
def signGrading (h2 : (2 : k) ≠ 0) (hz : z * z = 1) (L : Rep.{u} k G)
    (hL : signComponent z (-1) L) (hL0 : ¬ IsZero L) :
    MonoidalCategory.Grading (Rep.{u} k G) ℤˣ where
  component := signComponent z
  isClosedUnderIsomorphisms s := ⟨fun {X Y} e hX y => by
    rw [← Rep.hom_inv_apply (e := e) (x := y), ← Rep.hom_comm_apply, hX, map_smul]⟩
  hom_eq_zero := hom_eq_zero_of_signComponent h2
  exists_iso_biproduct X :=
    ⟨fun s => signSummand z X s, fun s => signSummand_mem X s, ⟨isoSignBiproduct z h2 hz X⟩⟩
  tensor_mem := signComponent_tensor
  exists_not_isZero s := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨𝟙_ (Rep.{u} k G), signComponent_one_unit, not_isZero_unit⟩
    · exact ⟨L, hL, hL0⟩

/-- The sign representation of the group of two signs on the rational line: the sign `s` acts
by the scalar `s`. -/
def signLine : Rep.{0} ℚ ℤˣ :=
  Rep.of ((algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp
    ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)))

/-- The sign `-1` acts on the sign representation by the scalar `-1`. -/
theorem signComponent_signLine : signComponent (k := ℚ) (G := ℤˣ) (-1) (-1) signLine :=
  fun x => by
    show (((-1 : ℤˣ) : ℤ) : ℚ) • x = unitScalar ℚ (-1) • x
    rw [unitScalar_neg_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

/-- The sign representation is not a zero object. -/
theorem not_isZero_signLine : ¬ IsZero signLine := fun h => by
  have h1 : Subsingleton signLine.V := (Rep.isZero_iff (M := _)).1 h
  have h2 : Subsingleton ℚ := h1
  exact not_subsingleton ℚ h2

/-- The grading of the rational representations of the group of two signs by the two lines:
the component of the sign `s` consists of the representations on which `-1` acts by the
scalar of `s`. -/
def lineGrading : MonoidalCategory.Grading (Rep.{0} ℚ ℤˣ) ℤˣ :=
  signGrading (k := ℚ) (G := ℤˣ) (-1) two_ne_zero rfl signLine signComponent_signLine
    not_isZero_signLine

end Rep

namespace TensorCat.ToricRep

/-- The toric code, a category of representations, has finite biproducts. -/
instance hasFiniteBiproducts : HasFiniteBiproducts ToricRep :=
  Rep.hasFiniteBiproducts_rep (k := ℂ) (G := ℤˣ × ℤˣ)

/-- The objects of the toric code whose charge is the sign `s`: the group element `(-1, 1)`
acts on them by the scalar of `s`. -/
def chargeComponent (s : ℤˣ) : ObjectProperty ToricRep :=
  Rep.signComponent (k := ℂ) (G := ℤˣ × ℤˣ) (-1, 1) s

/-- An object has charge `s` exactly when its charge operator is the scalar of `s`. -/
theorem chargeComponent_iff (s : ℤˣ) (X : ToricRep) :
    chargeComponent s X ↔ charge X = Rep.unitScalar ℂ s • 𝟙 X :=
  Rep.signComponent_iff_applyAsHom (k := ℂ) (G := ℤˣ × ℤˣ) (-1, 1) s X

/-- The electric line has charge `-1`. -/
theorem chargeComponent_e : chargeComponent (-1) e := by
  rw [chargeComponent_iff, charge_e, Rep.unitScalar_neg_one, neg_smul, one_smul]

/-- The charge operator of the magnetic line is the identity. -/
theorem charge_m : charge m = 𝟙 m :=
  applyAsHom_eq_id (Rep.of (scalarRep chi₂ ℂ)) _ fun x => by
    simp [scalarRep_apply, chi₂_apply]

/-- The magnetic line has charge `1`. -/
theorem chargeComponent_m : chargeComponent 1 m := by
  rw [chargeComponent_iff, charge_m, Rep.unitScalar_one, one_smul]

/-- The unit object has charge `1`. -/
theorem chargeComponent_unit : chargeComponent 1 (𝟙_ ToricRep) :=
  Rep.signComponent_one_unit (k := ℂ) (G := ℤˣ × ℤˣ)

/-- The electric line is not a zero object. -/
theorem not_isZero_e : ¬ IsZero e := fun h => by
  have h1 : Subsingleton (Rep.of (scalarRep chi₁ ℂ)).V := (Rep.isZero_iff (M := _)).1 h
  have h2 : Subsingleton ℂ := h1
  exact not_subsingleton ℂ h2

/-- The grading of the toric code by the charge: the component of the sign `s` consists of the
objects on which `(-1, 1)` acts by the scalar of `s`. -/
def chargeGrading : MonoidalCategory.Grading ToricRep ℤˣ :=
  Rep.signGrading (k := ℂ) (G := ℤˣ × ℤˣ) (-1, 1) two_ne_zero rfl e chargeComponent_e
    not_isZero_e

/-- The electric line does not have charge `1`. -/
theorem not_chargeComponent_one_e : ¬ chargeComponent 1 e := fun h => by
  have h1 := (chargeComponent_iff 1 e).1 h
  rw [charge_e, Rep.unitScalar_one, one_smul] at h1
  have h2 : 𝟙 e = 0 := by
    have h3 : (2 : ℂ) • 𝟙 e = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  exact not_isZero_e ((IsZero.iff_id_eq_zero e).2 h2)

end TensorCat.ToricRep

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C]

/-- The essential image of the inclusion of a full subcategory closed under isomorphisms is
the class of objects that defines it. -/
theorem essImage_ι_eq (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    P.ι.essImage = P := by
  ext X
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    exact P.prop_of_iso e Y.property
  · intro hX
    exact ⟨⟨X, hX⟩, ⟨Iso.refl _⟩⟩

end CategoryTheory.ObjectProperty

namespace CategoryTheory.MonoidalCategory.Grading

universe w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [HasFiniteBiproducts C] {G : Type w'} [Group G] [Finite G] (γ : Grading C G)

/-- The component of degree `1` of a grading that contains the unit object is closed under
tensor products: it is a monoidal subcategory. -/
theorem isMonoidal_one (h1 : γ.component 1 (𝟙_ C)) : (γ.component 1).IsMonoidal where
  prop_unit := h1
  prop_tensor X Y hX hY := by
    have h := γ.tensor_mem hX hY
    rwa [mul_one] at h

omit [Finite G] in
/-- The grading by the group with one element: every object has degree `1`. The object `X₀`
shows that the category is not zero. -/
def punit (X₀ : C) (h₀ : ¬ IsZero X₀) : Grading C PUnit.{1} where
  component _ := fun _ => True
  isClosedUnderIsomorphisms _ := ⟨fun _ _ => trivial⟩
  hom_eq_zero hgh := absurd (Subsingleton.elim _ _) hgh
  exists_iso_biproduct X := ⟨fun _ => X, fun _ => trivial,
    ⟨(biproductUniqueIso fun _ : PUnit.{1} => X).symm⟩⟩
  tensor_mem _ _ := trivial
  exists_not_isZero _ := ⟨X₀, trivial, h₀⟩

end CategoryTheory.MonoidalCategory.Grading

namespace TensorCat.ToricRep

/-- The unit object of the toric code is not a zero object. -/
theorem not_isZero_unit : ¬ IsZero (𝟙_ ToricRep) :=
  Rep.not_isZero_unit (k := ℂ) (G := ℤˣ × ℤˣ)

/-- The objects of charge `1` of the toric code are closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_chargeGrading_one :
    (chargeGrading.component 1).IsClosedUnderIsomorphisms :=
  chargeGrading.isClosedUnderIsomorphisms 1

/-- The objects of charge `1` of the toric code contain the unit object and are closed under
tensor products. -/
instance isMonoidal_chargeGrading_one : (chargeGrading.component 1).IsMonoidal :=
  chargeGrading.isMonoidal_one chargeComponent_unit

end TensorCat.ToricRep

namespace Rep

attribute [local instance] hasFiniteBiproducts_rep

/-- The rational representations of the group of two signs on which `-1` acts trivially
contain the unit object and are closed under tensor products. -/
instance isMonoidal_lineGrading_one : (lineGrading.component 1).IsMonoidal :=
  lineGrading.isMonoidal_one (signComponent_one_unit (k := ℚ) (G := ℤˣ))

/-- The component of degree `1` of the grading by the two lines consists of the trivial
representations: those on which every sign acts by the identity. -/
theorem lineGrading_component_one_iff (X : Rep.{0} ℚ ℤˣ) :
    lineGrading.component 1 X ↔ ∀ (s : ℤˣ) (x : X.V), X.ρ s x = x := by
  constructor
  · intro h s x
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [map_one, Module.End.one_apply]
    · exact (h x).trans (by rw [unitScalar_one, one_smul])
  · intro h x
    exact (h (-1) x).trans (by rw [unitScalar_one, one_smul])

end Rep
