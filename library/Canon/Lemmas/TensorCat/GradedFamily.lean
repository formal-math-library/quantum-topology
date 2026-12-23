/-
Families of full subcategories indexed by a group that decompose a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Group.Basic

/-!
# Group-indexed decompositions of a monoidal preadditive category

Let `P : G → ObjectProperty C` be a family of classes of objects of a preadditive category
`C`, indexed by a group `G`. The lemmas of this file are about such a family when

* each `P g` is closed under finite direct sums (bilimit bicones),
* there is no non-zero morphism from an object of `P g` to an object of `P h` for `g ≠ h`,
* every object is a finite direct sum of objects that each lie in some `P g`.

They do not use any definition of the library, so that they can be quoted for a family
before it is known to be a grading.

## Main results

* `TensorCat.GradedFamily.of_isZero`, `TensorCat.GradedFamily.of_iso`: closure under finite
  direct sums gives the zero objects and closure under isomorphism.
* `TensorCat.GradedFamily.of_retract`: each `P g` is closed under direct summands.
* `TensorCat.GradedFamily.of_mono`, `TensorCat.GradedFamily.of_epi`: each `P g` is closed under
  subobjects and quotients, hence under kernels and cokernels
  (`TensorCat.GradedFamily.isClosedUnderKernels`,
  `TensorCat.GradedFamily.isClosedUnderCokernels`).
* `TensorCat.GradedFamily.isClosedUnderFiniteProducts`: each `P g` is closed under finite
  products, which in a preadditive category are direct sums.
* `TensorCat.GradedFamily.unit_mem`: if moreover `P g ⊗ P h ⊆ P (g * h)` and the tensor
  product is additive, the unit object lies in `P 1`; so `P 1` is a monoidal subcategory
  (`TensorCat.GradedFamily.isMonoidal_one`).
-/

namespace TensorCat

namespace GradedFamily

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {G : Type w} {C : Type u} [Category.{v} C] [Preadditive C]
  (P : G → ObjectProperty C)

/-- A class of objects closed under finite direct sums contains the zero objects. -/
theorem of_isZero
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (g : G) {X : C} (hX : IsZero X) : P g X := by
  let b : Bicone (fun i : Fin 0 => (i.elim0 : C)) :=
    { pt := X
      π := fun i => i.elim0
      ι := fun i => i.elim0
      ι_π := fun i => i.elim0 }
  have hb : b.IsBilimit := isBilimitOfTotal b (by simpa using (hX.eq_of_src _ _))
  exact hsum g b hb (fun i => i.elim0)

/-- A class of objects closed under finite direct sums is closed under isomorphism. -/
theorem of_iso
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    {g : G} {X Y : C} (e : X ≅ Y) (hX : P g X) : P g Y := by
  let b : Bicone (fun _ : Fin 1 => X) :=
    { pt := Y
      π := fun _ => e.inv
      ι := fun _ => e.hom
      ι_π := fun i j => by
        have : i = j := Subsingleton.elim _ _
        subst this
        simp }
  have hb : b.IsBilimit := isBilimitOfTotal b (by simp [b])
  exact hsum g b hb (fun _ => hX)

/-- An object lying in two classes with no non-zero morphisms between them is zero. -/
theorem isZero_of_mem_of_mem
    (horth : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    {g h : G} (hgh : g ≠ h) {X : C} (hg : P g X) (hh : P h X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (horth hgh hg hh (𝟙 X))

/-- In a decomposition of `C` into the classes `P g`, a direct summand of an object of
`P g` lies in `P g`. -/
theorem of_retract
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (horth : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    {g : G} {X A : C} (i : A ⟶ X) (r : X ⟶ A) (hir : i ≫ r = 𝟙 A) (hX : P g X) :
    P g A := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := hdec A
  refine of_iso P hsum e.symm (hsum g b hb fun j => ?_)
  by_cases hj : d j = g
  · exact hj ▸ hY j
  · refine of_isZero P hsum g ((IsZero.iff_id_eq_zero _).2 ?_)
    have h0 : b.ι j ≫ e.inv ≫ i = 0 := horth hj (hY j) hX _
    calc 𝟙 (Y j) = (b.ι j ≫ e.inv ≫ i) ≫ r ≫ e.hom ≫ b.π j := by
          simp [reassoc_of% hir]
      _ = 0 := by rw [h0, zero_comp]

/-- In a decomposition of `C` into the classes `P g`, a subobject of an object of `P g` lies
in `P g`: its summands of the other degrees map to the object by zero, and the inclusion is a
monomorphism, so they are zero. -/
theorem of_mono
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (horth : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    {g : G} {X A : C} (m : A ⟶ X) [Mono m] (hX : P g X) : P g A := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := hdec A
  refine of_iso P hsum e.symm (hsum g b hb fun j => ?_)
  by_cases hj : d j = g
  · exact hj ▸ hY j
  · refine of_isZero P hsum g ((IsZero.iff_id_eq_zero _).2 ?_)
    have h0 : (b.ι j ≫ e.inv) ≫ m = 0 := horth hj (hY j) hX _
    have h1 : b.ι j ≫ e.inv = 0 := by rw [← cancel_mono m, h0, zero_comp]
    have h2 : b.ι j = 0 := by rw [← cancel_mono e.inv, h1, zero_comp]
    rw [← bicone_ι_π_self b j, h2, zero_comp]

/-- In a decomposition of `C` into the classes `P g`, a quotient of an object of `P g` lies in
`P g`: the object maps to the summands of the other degrees by zero, and the projection is an
epimorphism, so they are zero. -/
theorem of_epi
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (horth : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    {g : G} {X B : C} (p : X ⟶ B) [Epi p] (hX : P g X) : P g B := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := hdec B
  refine of_iso P hsum e.symm (hsum g b hb fun j => ?_)
  by_cases hj : d j = g
  · exact hj ▸ hY j
  · refine of_isZero P hsum g ((IsZero.iff_id_eq_zero _).2 ?_)
    have h0 : p ≫ e.hom ≫ b.π j = 0 := horth (Ne.symm hj) hX (hY j) _
    have h1 : e.hom ≫ b.π j = 0 := by rw [← cancel_epi p, h0, comp_zero]
    have h2 : b.π j = 0 := by rw [← cancel_epi e.hom, h1, comp_zero]
    rw [← bicone_ι_π_self b j, h2, comp_zero]

/-- A class of objects closed under finite direct sums is closed under isomorphism, in the
sense of Mathlib's class. -/
theorem isClosedUnderIsomorphisms
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (g : G) : (P g).IsClosedUnderIsomorphisms where
  of_iso e hX := of_iso P hsum e hX

/-- In a decomposition of `C` into the classes `P g`, each class is closed under kernels: a
kernel of a morphism between objects of `P g` is a subobject of its source. -/
theorem isClosedUnderKernels
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (horth : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (g : G) : (P g).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    have : Mono (Fork.ι k) := Fork.IsLimit.mono hk
    exact of_mono P hsum horth hdec (Fork.ι k) hf.1

/-- In a decomposition of `C` into the classes `P g`, each class is closed under cokernels: a
cokernel of a morphism between objects of `P g` is a quotient of its target. -/
theorem isClosedUnderCokernels
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (horth : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (g : G) : (P g).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    have : Epi (Cofork.π k) := Cofork.IsColimit.epi hk
    exact of_epi P hsum horth hdec (Cofork.π k) hf.2

/-- In a decomposition of a monoidal category with additive tensor product into classes
`P g` indexed by a group, with `P g ⊗ P h ⊆ P (g * h)`, the unit object lies in `P 1`. -/
theorem unit_mem [Group G] [MonoidalCategory C] [MonoidalPreadditive C]
    (htensor : ∀ {g h : G} {X Y : C}, P g X → P h Y → P (g * h) (X ⊗ Y))
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (horth : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    P 1 (𝟙_ C) := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := hdec (𝟙_ C)
  refine of_iso P hsum e.symm (hsum 1 b hb fun i => ?_)
  by_cases hi : d i = 1
  · exact hi ▸ hY i
  · refine of_isZero P hsum 1 ?_
    -- `Y i ⊗ Y j` is zero for every `j`
    have h1 : ∀ j, 𝟙 (Y i ⊗ Y j) = 0 := fun j => by
      have hne : d i * d j ≠ d j := fun h => hi (by simpa using h)
      have h0 : b.ι i ▷ Y j ≫ e.inv ▷ Y j ≫ (λ_ (Y j)).hom = 0 :=
        horth hne (htensor (hY i) (hY j)) (hY j) _
      calc 𝟙 (Y i ⊗ Y j)
          = (b.ι i ▷ Y j ≫ e.inv ▷ Y j ≫ (λ_ (Y j)).hom) ≫
              (λ_ (Y j)).inv ≫ e.hom ▷ Y j ≫ b.π i ▷ Y j := by
            simp [← comp_whiskerRight, ← comp_whiskerRight_assoc]
        _ = 0 := by rw [h0, zero_comp]
    -- hence `Y i ⊗ b.pt` is zero
    have h2 : 𝟙 (Y i ⊗ b.pt) = 0 := by
      rw [← whiskerLeft_id, ← IsBilimit.total hb, CategoryTheory.whiskerLeft_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [whiskerLeft_comp, ← Category.comp_id (Y i ◁ b.π j), h1 j, comp_zero, zero_comp]
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 (Y i) = (ρ_ (Y i)).inv ≫ Y i ◁ e.hom ≫ 𝟙 (Y i ⊗ b.pt) ≫ Y i ◁ e.inv ≫
          (ρ_ (Y i)).hom := by
          simp [← whiskerLeft_comp_assoc]
      _ = 0 := by simp [h2]

/-- In a decomposition of a monoidal category with additive tensor product into classes
`P g` indexed by a group, with `P g ⊗ P h ⊆ P (g * h)`, the class `P 1` contains the unit
object and is closed under tensor products. -/
theorem isMonoidal_one [Group G] [MonoidalCategory C] [MonoidalPreadditive C]
    (htensor : ∀ {g h : G} {X Y : C}, P g X → P h Y → P (g * h) (X ⊗ Y))
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (horth : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, P (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    (P 1).IsMonoidal where
  prop_unit := unit_mem P htensor hsum horth hdec
  prop_tensor X Y hX hY := by
    have h := htensor hX hY
    rwa [mul_one] at h

/-- A class of objects closed under finite direct sums contains a zero object, when there is
one. -/
theorem containsZero [HasZeroObject C]
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (g : G) : (P g).ContainsZero :=
  ⟨⟨_, isZero_zero C, of_isZero P hsum g (isZero_zero C)⟩⟩

/-- A class of objects closed under finite direct sums is closed under finite products, in the
sense of Mathlib's class: in a preadditive category a product of finitely many objects is
their direct sum. -/
theorem isClosedUnderFiniteProducts
    (hsum : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, P g (Y i)) → P g b.pt)
    (g : G) : (P g).IsClosedUnderFiniteProducts := by
  refine ⟨fun J _ => ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  have : (P g).IsClosedUnderLimitsOfShape (Discrete (Fin n)) := by
    refine ⟨?_⟩
    rintro X ⟨p⟩
    have ht : IsLimit ((Cone.postcompose (Discrete.natIsoFunctor (F := p.diag)).hom).obj
        (Cone.mk X p.π)) :=
      (IsLimit.postcomposeHomEquiv _ _).symm p.isLimit
    exact hsum g (Bicone.ofLimitCone ht) (biconeIsBilimitOfLimitConeOfIsLimit ht)
      fun i => p.prop_diag_obj ⟨i⟩
  exact ObjectProperty.IsClosedUnderLimitsOfShape.of_equivalence (Discrete.equivalence e.symm)

end GradedFamily

end TensorCat
