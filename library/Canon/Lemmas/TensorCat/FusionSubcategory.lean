import Canon.Lemmas.Semisimple.SchurFamily
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.ThickMonoidal
import Canon.TensorCat.Quotient
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Fusion subcategories of a fusion category are rigid

Let `C` be a fusion category over a field `k` whose simple objects have scalar endomorphisms
(automatic when `k` is algebraically closed) and `K` a fusion subcategory of `C`: a class of
objects that contains the unit object and is closed under tensor products, direct sums and
retracts. Nothing about duals is part of this definition. This file shows that `K` contains
the right and left duals of its objects, and that the full subcategory on `K` is a fusion
category.

For a class `K` that is only closed under tensor products and retracts:

* `TensorCat.prop_out_of_finrank_ne_zero`: a simple object with a non-zero morphism to an
  object of `K` lies in `K`;
* `TensorCat.prop_dual_out_of_tensor`: the classes of simple objects of `K` are closed under
  passing to the dual class;
* `TensorCat.prop_unit_of_tensor`: if `K` contains an object that is not zero, it contains the
  unit object.

For a fusion subcategory `K`:

* `TensorCat.IsThickMonoidal.prop_iff_forall_out`: an object lies in `K` if and only if
  its simple constituents do;
* `TensorCat.IsThickMonoidal.prop_rightDual_of_split`,
  `TensorCat.IsThickMonoidal.prop_leftDual_of_split`: `K` contains every right dual and
  every left dual of each of its objects;
* `TensorCat.IsThickMonoidal.isFusion_fullSubcategory_of_split`: the full subcategory on
  `K` is a fusion category;
* `TensorCat.IsThickMonoidal.prop_rightDual`, `prop_leftDual`, `isFusion_fullSubcategory`:
  the same over an algebraically closed field, with no hypothesis on the simple objects.

For an additive monoidal functor `F` to a locally finite semisimple category:

* `TensorCat.thickClosure_obj_eq_top_iff_isSurjective`: the values of `F` generate the whole
  target as a fusion subcategory if and only if `F` is surjective.

The classes of simple objects of `K` form a set of labels of the fusion rules of `C` that is
closed under the product; such a set is closed under duality by `FusionClosure.dual_mem`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v u

namespace TensorCat

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The endomorphisms of an object of a full subcategory of a linear category are the scalars
if and only if those of the underlying object are. -/
theorem bijective_algebraMap_end_fullSubcategory (P : ObjectProperty C)
    (X : P.FullSubcategory) :
    Function.Bijective (algebraMap k (End X)) ↔
      Function.Bijective (algebraMap k (End X.obj)) := by
  have h : ⇑(algebraMap k (End X.obj))
      = ⇑(InducedCategory.homLinearEquiv (R := k) (X := X) (Y := X)) ∘
        ⇑(algebraMap k (End X)) := by
    funext c
    rw [Function.comp_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul]
    rfl
  rw [h]
  exact (Function.Bijective.of_comp_iff' (LinearEquiv.bijective _) _).symm

variable (k) in
/-- **Schur's lemma** in a locally finite linear category over an algebraically closed field:
every endomorphism of a simple object is a scalar multiple of the identity. -/
theorem IsLocallyFinite.exists_eq_smul_id_of_simple [IsAlgClosed k] [IsLocallyFinite k C]
    (X : C) (hX : Simple X) (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X := by
  let := IsLocallyFinite.toAbelian k C
  have := IsLocallyFinite.finite_hom (k := k) X X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨c, hc.symm⟩

end Linear

section Retract

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C] (K : ObjectProperty C) [K.IsStableUnderRetracts]

include k in
/-- A simple object with scalar endomorphisms that has a non-zero morphism to an object of a
class closed under retracts lies in the class: it is a direct summand of that object. -/
theorem prop_out_of_finrank_ne_zero
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {Z : C} (hZ : K Z)
    (a : SimpleClass C) (h : finrank k (a.out ⟶ Z) ≠ 0) : K a.out := by
  let := IsLocallyFinite.toAbelian k C
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  obtain ⟨s, r, hsr⟩ := D.exists_retract_of_finrank_ne_zero SimpleClass.homOrthogonal_out
    (fun a => hsplit a.out inferInstance) SimpleClass.id_out_ne_zero h
  exact K.prop_of_retract ⟨s, r, hsr⟩ hZ

include k in
/-- An object that is not zero has a non-zero morphism from a simple object. -/
theorem exists_finrank_out_ne_zero {Z : C} (hZ : ¬ IsZero Z) :
    ∃ a : SimpleClass C, finrank k (a.out ⟶ Z) ≠ 0 := by
  let := IsLocallyFinite.toAbelian k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  by_contra hcon
  apply hZ
  rw [IsZero.iff_id_eq_zero, ← D.total]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : D.ι j = 0 := by
    by_contra hne
    exact hcon ⟨D.idx j, (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨D.ι j, hne⟩).ne'⟩
  rw [h0, comp_zero]

end Retract

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] (K : ObjectProperty C) [K.IsStableUnderRetracts]

/-- In a fusion category whose simple objects have scalar endomorphisms, let `K` be a class
of objects closed under tensor products and retracts. Then the classes of simple objects of
`K` are closed under passing to the dual class. -/
theorem prop_dual_out_of_tensor
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hK : ∀ X Y : C, K X → K Y → K (X ⊗ Y)) (a : SimpleClass C) (ha : K a.out) :
    K (SimpleClass.dual k a).out := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  exact FusionClosure.dual_mem (D := {a : SimpleClass C | K a.out})
    (SimpleClass.isFusionSystem_of_split k hsplit)
    (fun i j l hi hj hl => prop_out_of_finrank_ne_zero k K hsplit (hK _ _ hi hj) l hl) ha

/-- In a fusion category whose simple objects have scalar endomorphisms, a class of objects
that is closed under tensor products and retracts and contains an object that is not zero
contains the unit object. -/
theorem prop_unit_of_tensor
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hK : ∀ X Y : C, K X → K Y → K (X ⊗ Y)) {Z : C} (hZ : K Z) (hZ0 : ¬ IsZero Z) :
    K (𝟙_ C) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨a, ha⟩ := exists_finrank_out_ne_zero k hZ0
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  exact K.prop_of_iso e (FusionClosure.one_mem (D := {a : SimpleClass C | K a.out})
    (SimpleClass.isFusionSystem_of_split k hsplit)
    (fun i j l hi hj hl => prop_out_of_finrank_ne_zero k K hsplit (hK _ _ hi hj) l hl)
    ⟨a, prop_out_of_finrank_ne_zero k K hsplit hZ a ha⟩)

end Tensor

namespace IsThickMonoidal

section Semisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsLocallyFinite k C] [IsSemisimple C]
  (K : ObjectProperty C) [IsThickMonoidal K]

include k in
/-- An object of a semisimple category lies in a fusion subcategory as soon as every simple
object with a non-zero morphism to it does: it is a direct sum of such simple objects. -/
theorem prop_of_forall_out {Z : C}
    (h : ∀ a : SimpleClass C, finrank k (a.out ⟶ Z) ≠ 0 → K a.out) : K Z := by
  let := IsLocallyFinite.toAbelian k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  obtain ⟨b, hpt, ⟨hb⟩⟩ := D.exists_bicone
  rw [← hpt]
  refine prop_of_bicone K b hb fun j => h _ ?_
  have hne : D.ι j ≠ 0 := by
    intro h0
    apply SimpleClass.id_out_ne_zero (D.idx j)
    rw [← D.ι_π j, h0, zero_comp]
  exact (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨D.ι j, hne⟩).ne'

include k in
/-- A fusion subcategory of a semisimple category whose simple objects have scalar
endomorphisms is generated, under direct sums, by the simple objects that it contains: an
object lies in it if and only if every simple object with a non-zero morphism to it does. -/
theorem prop_iff_forall_out
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {Z : C} :
    K Z ↔ ∀ a : SimpleClass C, finrank k (a.out ⟶ Z) ≠ 0 → K a.out :=
  ⟨fun hZ a h => prop_out_of_finrank_ne_zero k K hsplit hZ a h, prop_of_forall_out k K⟩

end Semisimple

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] (K : ObjectProperty C) [IsThickMonoidal K]

/-- **A fusion subcategory is closed under right duals.** In a fusion category whose simple
objects have scalar endomorphisms, a right dual `Y` of an object `X` of a fusion subcategory
lies in the subcategory. -/
theorem prop_rightDual_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {X Y : C}
    [ExactPairing X Y] (hX : K X) : K Y := by
  let := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  refine prop_of_forall_out k K fun c hc => ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k c (c.out)ᘁ
  have h1 : finrank k (c.out ⊗ X ⟶ 𝟙_ C) = finrank k (c.out ⟶ Y) :=
    (tensorRightHomLinearEquiv (k := k) c.out X Y (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl c.out) (λ_ Y)).finrank_eq
  have h2 : finrank k (𝟙_ C ⟶ c.out ⊗ X) = finrank k (c.out ⊗ X ⟶ 𝟙_ C) :=
    finrank_hom_symm_of_split k hsplit _ _
  have h3 : finrank k ((c.out)ᘁ ⊗ 𝟙_ C ⟶ X) = finrank k (𝟙_ C ⟶ c.out ⊗ X) :=
    (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) c.out (c.out)ᘁ X).finrank_eq
  have h4 : finrank k ((SimpleClass.dual k c).out ⟶ X) = finrank k ((c.out)ᘁ ⊗ 𝟙_ C ⟶ X) :=
    (Linear.homCongr k (e ≪≫ (ρ_ _).symm) (Iso.refl X)).finrank_eq
  have h5 : K (SimpleClass.dual k c).out :=
    prop_out_of_finrank_ne_zero k K hsplit hX _ (by rw [h4, h3, h2, h1]; exact hc)
  have h6 := prop_dual_out_of_tensor k K hsplit (fun _ _ => K.prop_tensor) _ h5
  rwa [SimpleClass.dual_dual_of_split k hsplit] at h6

/-- **A fusion subcategory is closed under left duals.** In a fusion category whose simple
objects have scalar endomorphisms, a left dual `Y` of an object `X` of a fusion subcategory
lies in the subcategory. -/
theorem prop_leftDual_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {X Y : C}
    [ExactPairing Y X] (hX : K X) : K Y := by
  let := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  refine prop_of_forall_out k K fun c hc => ?_
  have h1 : finrank k (X ⊗ c.out ⟶ 𝟙_ C) = finrank k (c.out ⟶ Y) :=
    (tensorLeftHomLinearEquiv (k := k) c.out Y X (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl c.out) (ρ_ Y)).finrank_eq
  have h2 : finrank k (𝟙_ C ⟶ X ⊗ c.out) = finrank k (X ⊗ c.out ⟶ 𝟙_ C) :=
    finrank_hom_symm_of_split k hsplit _ _
  have h3 : finrank k (Xᘁ ⊗ 𝟙_ C ⟶ c.out) = finrank k (𝟙_ C ⟶ X ⊗ c.out) :=
    (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) X Xᘁ c.out).finrank_eq
  have h4 : finrank k (c.out ⟶ Xᘁ) = finrank k (Xᘁ ⊗ 𝟙_ C ⟶ c.out) :=
    (finrank_hom_symm_of_split k hsplit _ _).trans
      (Linear.homCongr k (ρ_ (Xᘁ : C)).symm (Iso.refl c.out)).finrank_eq
  exact prop_out_of_finrank_ne_zero k K hsplit
    (prop_rightDual_of_split k K hsplit (X := X) (Y := Xᘁ) hX) c
    (by rw [h4, h3, h2, h1]; exact hc)

/-- **A fusion subcategory of a fusion category is a fusion category.** In a fusion category
`C` whose simple objects have scalar endomorphisms, the full subcategory on a fusion
subcategory `K`, with the linear and monoidal structures of `C`, is a fusion category. -/
theorem isFusion_fullSubcategory_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    IsFusion k K.FullSubcategory := by
  classical
  let := IsLocallyFinite.toAbelian k C
  let := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have : HasFiniteBiproducts K.FullSubcategory := HasFiniteBiproducts.of_hasFiniteProducts
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let S : {a : SimpleClass C // K a.out} → K.FullSubcategory := fun i => ⟨i.1.out, i.2⟩
  refine SemisimpleAbelian.isFusion_of_family k S ?_ ?_ ?_ ?_ inferInstance inferInstance ?_
  · intro i j f
    by_cases hf : f.hom = 0
    · exact Or.inl (ObjectProperty.hom_ext _ hf)
    · have : IsIso f.hom := isIso_of_hom_simple hf
      exact Or.inr ((K.isIso_hom_iff f).mp this)
  · intro i j
    exact Module.Finite.equiv (InducedCategory.homLinearEquiv (R := k) (X := S i) (Y := S j)).symm
  · intro X
    obtain ⟨D⟩ := nonempty_decomposition_out k X.obj
    let c : Fin D.n → {a : SimpleClass C // K a.out} := fun j =>
      ⟨D.idx j, K.prop_of_retract ⟨D.ι j, D.π j, D.ι_π j⟩ X.property⟩
    let ι : ∀ j, S (c j) ⟶ X := fun j => K.homMk (D.ι j)
    let π : ∀ j, X ⟶ S (c j) := fun j => K.homMk (D.π j)
    refine ⟨D.n, c, { pt := X, π := π, ι := ι, ι_π := fun j j' => ?_ },
      ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
    · by_cases h : j = j'
      · subst h
        rw [dif_pos rfl]
        exact ObjectProperty.hom_ext _ (D.ι_π j)
      · rw [dif_neg h]
        exact ObjectProperty.hom_ext _ (D.ι_π_ne j j' h)
    · apply ObjectProperty.hom_ext
      exact (map_sum (InducedCategory.homAddEquiv (X := X) (Y := X))
        (fun j => π j ≫ ι j) Finset.univ).trans D.total
  · exact ⟨{ rightDual := fun X =>
              { rightDual := ⟨(X.obj)ᘁ, prop_rightDual_of_split k K hsplit X.property⟩
                exact := K.exactPairingFullSubcategory X ⟨_, _⟩ }
             leftDual := fun X =>
              { leftDual := ⟨ᘁ(X.obj), prop_leftDual_of_split k K hsplit X.property⟩
                exact := K.exactPairingFullSubcategory ⟨_, _⟩ X } }⟩
  · exact (bijective_algebraMap_end_fullSubcategory K (𝟙_ K.FullSubcategory)).mpr
      (IsTensor.unit_end (k := k) (C := C))

end Fusion

section AlgClosed

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] (K : ObjectProperty C)
  [IsThickMonoidal K]

include k in
/-- A fusion subcategory of a fusion category over an algebraically closed field contains
every right dual of each of its objects. -/
theorem prop_rightDual {X Y : C} [ExactPairing X Y] (hX : K X) : K Y :=
  prop_rightDual_of_split k K (IsLocallyFinite.exists_eq_smul_id_of_simple k) hX

include k in
/-- A fusion subcategory of a fusion category over an algebraically closed field contains
every left dual of each of its objects. -/
theorem prop_leftDual {X Y : C} [ExactPairing Y X] (hX : K X) : K Y :=
  prop_leftDual_of_split k K (IsLocallyFinite.exists_eq_smul_id_of_simple k) hX

/-- A fusion subcategory of a fusion category over an algebraically closed field is a fusion
category: the full subcategory on it, with the linear and monoidal structures of the ambient
category, is one. -/
theorem isFusion_fullSubcategory : IsFusion k K.FullSubcategory :=
  isFusion_fullSubcategory_of_split k K (IsLocallyFinite.exists_eq_smul_id_of_simple k)

end AlgClosed

end IsThickMonoidal

section Surjective

universe v' u'

variable (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsLocallyFinite k C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsLocallyFinite k D] [IsSemisimple D]

/-- For an additive monoidal functor to a locally finite semisimple category, the values of the
functor generate the whole target as a fusion subcategory exactly when the functor is
surjective, that is, when every simple object is a subquotient of a value: in the target,
subquotients are direct summands and every object is a direct sum of simple objects. -/
theorem thickClosure_obj_eq_top_iff_isSurjective (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    thickClosure (fun Y : D => ∃ X : C, Y = F.obj X) = ⊤ ↔ IsSurjective k F := by
  rw [thickClosure_obj_eq]
  constructor
  · intro h S _
    have hS : (fun Y : D => ∃ X : C, Nonempty (Retract Y (F.obj X))) S := by rw [h]; trivial
    obtain ⟨X, ⟨r⟩⟩ := hS
    have : IsSplitMono r.i := ⟨⟨⟨r.r, r.retract⟩⟩⟩
    exact ⟨X, S, r.i, 𝟙 S, inferInstance, inferInstance⟩
  · intro h
    have hK := isThickMonoidal_retract_obj F
    ext Z
    simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
    have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
    refine IsThickMonoidal.prop_of_forall_out k
      (fun Y : D => ∃ X : C, Nonempty (Retract Y (F.obj X))) fun a _ => ?_
    obtain ⟨X, B, i, q, hi, hq⟩ := h a.out inferInstance
    obtain ⟨r, hr⟩ := SemisimpleAbelian.exists_retraction_of_mono
      (fun f => SemisimpleAbelian.exists_regular_of_isSemisimple k f) i
    obtain ⟨s, hs⟩ := SemisimpleAbelian.exists_section_of_epi
      (fun f => SemisimpleAbelian.exists_regular_of_isSemisimple k f) q
    exact ⟨X, ⟨⟨s ≫ i, r ≫ q, by rw [Category.assoc, reassoc_of% hr, hs]⟩⟩⟩

end Surjective

end TensorCat
