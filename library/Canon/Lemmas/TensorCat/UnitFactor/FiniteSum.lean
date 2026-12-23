/-
The factors of a finite direct sum of fusion categories, and its modularity.
-/
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.FiniteSum
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.UnitFactor.Splitting

/-!
# The factors of a finite direct sum of fusion categories

The unit object of a finite direct sum `∀ i, D i` of fusion categories is the family of their unit
objects, which are simple.  So a factor of the direct sum is the unit object of one summand `D j`,
with zeros at the other places, and what is read on this factor is what is read in `D j`.

* `TensorCat.UnitFactor.exists_isSimpleAt`, `TensorCat.UnitFactor.exists_isSimpleAt_subobject`:
  every factor has a place, and every place has a factor.
* `TensorCat.UnitFactor.exists_simplesEquiv`: the classes of simple objects that a factor preserves
  are those of the simple objects of the summand at its place.
* `TensorCat.UnitFactor.nondegenerate_sMatrix_iff_of_isSimpleAt`: the S-matrix of a factor is that
  of the summand at its place.
* `TensorCat.FiniteSum.isMultimodular_twist_iff`: the direct sum is a modular category, its unit
  object not necessarily simple, exactly when every summand is a modular category.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory FiniteSum

attribute [local instance] PiAbelian.preadditive FiniteSum.linear FiniteSum.rightRigid

variable (k : Type w) [Field k] {ι : Type} {D : ι → Type u} [∀ i, Category.{v} (D i)]
  [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]

namespace UnitFactor

section Finite

variable [Finite ι]

/-- The underlying object of a factor of a direct sum has one simple member, and the others are
zero. -/
theorem exists_isSimpleAt [∀ i, IsMultifusion k (D i)] (s : UnitFactor (∀ i, D i)) :
    ∃ j, IsSimpleAt j (s.subobject : ∀ i, D i) :=
  (simple_iff k _).1 s.simple

variable [∀ i, IsFusion k (D i)]

include k in
/-- At its place the inclusion of a factor of a direct sum of fusion categories is an
isomorphism. -/
theorem isIso_arrow_apply (s : UnitFactor (∀ i, D i)) {j : ι}
    (h : IsSimpleAt j (s.subobject : ∀ i, D i)) : IsIso (s.subobject.arrow j) := by
  have := FiniteSum.isMultifusion (D := D) k
  have := IsLocallyFinite.hasKernels k (∀ i, D i)
  have := IsLocallyFinite.hasKernels k (D j)
  obtain ⟨r, hr⟩ := exists_arrow_comp_eq_id (exists_bicone_simple k (𝟙_ (∀ i, D i))) s
  have := h.simple
  have : Simple ((𝟙_ (∀ i, D i)) j) := IsFusion.simple_unit k (D j)
  refine isIso_of_hom_simple fun h0 => id_nonzero ((s.subobject : ∀ i, D i) j) ?_
  rw [← show s.subobject.arrow j ≫ r j = 𝟙 _ from congrFun hr j, h0, zero_comp]

omit [Finite ι] in
/-- An endomorphism of the unit object of a direct sum acts on a factor by the scalar of its member
at the place of the factor. -/
theorem scalar_eq_endScalar_apply (s : UnitFactor (∀ i, D i)) {j : ι}
    (h : IsSimpleAt j (s.subobject : ∀ i, D i)) (f : End (𝟙_ (∀ i, D i))) :
    s.scalar k f = endScalar k (X := 𝟙_ (D j)) (f j) := by
  refine scalar_eq k s (funext fun i => ?_)
  by_cases hi : i = j
  · subst hi
    obtain ⟨a, ha⟩ := exists_smul_id_eq (IsFusion.unit_end (k := k) (C := D i)) (f i)
    change s.subobject.arrow i ≫ f i = endScalar k (f i) • s.subobject.arrow i
    rw [← ha, endScalar_smul_id k
      (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := D i))),
      Linear.comp_smul]
    exact congrArg (a • ·) (Category.comp_id _)
  · exact (h.isZero hi).eq_of_src _ _

include k in
/-- A factor of a direct sum preserves the simple families with a simple member at its place. -/
theorem mem_simples_iff_isSimpleAt (s : UnitFactor (∀ i, D i)) {j : ι}
    (h : IsSimpleAt j (s.subobject : ∀ i, D i)) (X : ∀ i, D i) [Simple X] :
    SimpleClass.mk X ∈ s.simples ↔ IsSimpleAt j X := by
  have (i : ι) : MonoidalPreadditive (D i) := IsMultitensor.monoidalPreadditiveB (k := k)
  rw [s.mem_simples_iff X]
  constructor
  · rintro ⟨e⟩
    obtain ⟨j', hj'⟩ := (simple_iff k X).1 inferInstance
    obtain rfl : j' = j := by
      by_contra hne
      have := hj'.simple
      exact Simple.not_isZero (X j')
        ((isZero_tensorObj_of_isZero_left (h.isZero hne) (X j')).of_iso (Pi.isoApp e j').symm)
    exact hj'
  · intro hX
    refine nonempty_iso fun i => ?_
    by_cases hi : i = j
    · subst hi
      have := isIso_arrow_apply k s h
      exact ⟨whiskerRightIso (asIso (s.subobject.arrow i)) (X i) ≪≫ λ_ (X i)⟩
    · exact ⟨(isZero_tensorObj_of_isZero_right _ (hX.isZero hi)).iso (hX.isZero hi)⟩

include k in
/-- The simple families that a factor of a direct sum preserves correspond to the simple objects of
the summand at its place. -/
theorem exists_simplesEquiv (s : UnitFactor (∀ i, D i)) {j : ι}
    (h : IsSimpleAt j (s.subobject : ∀ i, D i)) :
    ∃ e : s.simples ≃ SimpleClass (D j), ∀ a, Nonempty (a.1.out j ≅ (e a).out) := by
  have hs (a : s.simples) : IsSimpleAt j a.1.out :=
    (mem_simples_iff_isSimpleAt k s h a.1.out).1 (by rw [SimpleClass.mk_out]; exact a.2)
  have (i : ι) : HasFiniteBiproducts (D i) := IsLocallyFinite.hasFiniteBiproducts k (D i)
  have (i : ι) : HasZeroObject (D i) := hasZeroObject_of_hasFiniteBiproducts (D i)
  let f (a : s.simples) : SimpleClass (D j) := have := (hs a).simple; SimpleClass.mk (a.1.out j)
  have hf (a : s.simples) : Nonempty (a.1.out j ≅ (f a).out) :=
    have := (hs a).simple
    (SimpleClass.nonempty_out_mk_iso (a.1.out j)).map Iso.symm
  refine ⟨Equiv.ofBijective f ⟨fun a b hab => ?_, fun b => ?_⟩, hf⟩
  · refine Subtype.ext (SimpleClass.eq_of_nonempty_out_iso (nonempty_iso fun i => ?_))
    by_cases hi : i = j
    · subst hi
      obtain ⟨φ⟩ := hf a
      obtain ⟨ψ⟩ := hf b
      exact ⟨φ ≪≫ eqToIso (congrArg SimpleClass.out hab) ≪≫ ψ.symm⟩
    · exact ⟨((hs a).isZero hi).iso ((hs b).isZero hi)⟩
  · obtain ⟨X, ⟨φ⟩, hX⟩ := exists_extension j b.out
    have hX' : IsSimpleAt j X := ⟨Simple.of_iso φ, fun hi => hX _ hi⟩
    have : Simple X := (simple_iff k X).2 ⟨j, hX'⟩
    refine ⟨⟨SimpleClass.mk X, (mem_simples_iff_isSimpleAt k s h X).2 hX'⟩, ?_⟩
    refine SimpleClass.eq_of_nonempty_out_iso ?_
    obtain ⟨ψ⟩ := hf ⟨SimpleClass.mk X, (mem_simples_iff_isSimpleAt k s h X).2 hX'⟩
    obtain ⟨χ⟩ := SimpleClass.nonempty_out_mk_iso X
    exact ⟨ψ.symm ≪≫ Pi.isoApp χ j ≪≫ φ⟩

variable [∀ i, BraidedCategory (D i)] [∀ i, RightRigidCategory (D i)]
  (θ : ∀ i, 𝟭 (D i) ≅ 𝟭 (D i))

/-- The S-matrix of a factor of a direct sum is non-degenerate when that of the summand at its place
is. -/
theorem nondegenerate_sMatrix_iff_of_isSimpleAt (s : UnitFactor (∀ i, D i)) {j : ι}
    (h : IsSimpleAt j (s.subobject : ∀ i, D i)) :
    (∃ _ : Finite s.simples, (s.sMatrix k (twist θ)).Nondegenerate) ↔
      ∃ _ : Finite (SimpleClass (D j)), (TensorCat.sMatrix k (θ j)).Nondegenerate := by
  classical
  obtain ⟨e, he⟩ := exists_simplesEquiv k s h
  have key : TensorCat.sMatrix k (θ j) = Matrix.reindex e e (s.sMatrix k (twist θ)) := by
    ext a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    unfold sMatrix TensorCat.sMatrix
    rw [scalar_eq_endScalar_apply k s h, ← sPairing_congr (θ j) (he a).some (he b).some]
    rfl
  constructor
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite (SimpleClass (D j)) := Finite.of_equiv _ e
    refine ⟨hfin', ?_⟩
    have := Fintype.ofFinite s.simples
    have := Fintype.ofFinite (SimpleClass (D j))
    rw [Matrix.nondegenerate_iff_det_ne_zero] at hnd ⊢
    rwa [key, Matrix.det_reindex_self]
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite s.simples := Finite.of_equiv _ e.symm
    refine ⟨hfin', ?_⟩
    have := Fintype.ofFinite s.simples
    have := Fintype.ofFinite (SimpleClass (D j))
    rw [Matrix.nondegenerate_iff_det_ne_zero] at hnd ⊢
    rwa [key, Matrix.det_reindex_self] at hnd

omit [∀ i, BraidedCategory (D i)] [∀ i, RightRigidCategory (D i)] in
/-- The endomorphisms of a factor of a direct sum of fusion categories are the scalars. -/
theorem bijective_algebraMap_end_of_isSimpleAt (s : UnitFactor (∀ i, D i)) {j : ι}
    (h : IsSimpleAt j (s.subobject : ∀ i, D i)) :
    Function.Bijective (algebraMap k (End (s.subobject : ∀ i, D i))) := by
  have := isIso_arrow_apply k s h
  have := s.simple
  have hj := bijective_algebraMap_end_of_iso
    (IsFusion.unit_end (k := k) (C := D j)) (asIso (s.subobject.arrow j)).symm
  refine bijective_algebraMap_end_of_forall_exists_smul (id_nonzero _) fun f => ?_
  obtain ⟨a, ha⟩ := exists_smul_id_eq hj (f j)
  refine ⟨a, funext fun i => ?_⟩
  by_cases hi : i = j
  · subst hi
    exact ha
  · exact (h.isZero hi).eq_of_src _ _

omit [∀ i, BraidedCategory (D i)] [∀ i, RightRigidCategory (D i)] in
include k in
/-- A direct sum of fusion categories has a factor at every place. -/
theorem exists_isSimpleAt_subobject (j : ι) :
    ∃ s : UnitFactor (∀ i, D i), IsSimpleAt j (s.subobject : ∀ i, D i) := by
  classical
  have (i : ι) : HasFiniteBiproducts (D i) := IsLocallyFinite.hasFiniteBiproducts k (D i)
  have (i : ι) : HasZeroObject (D i) := hasZeroObject_of_hasFiniteBiproducts (D i)
  have : Simple (𝟙_ (D j)) := IsFusion.simple_unit k (D j)
  obtain ⟨X, ⟨φ⟩, hX⟩ := exists_extension j (𝟙_ (D j))
  have hX' : IsSimpleAt j X := ⟨Simple.of_iso φ, fun hi => hX _ hi⟩
  have : Simple X := (simple_iff k X).2 ⟨j, hX'⟩
  let f : X ⟶ 𝟙_ (∀ i, D i) := hom j φ.hom
  have : Mono f := (SplitMono.mk (hom j φ.inv) (by
    rw [hom_comp_hom]
    funext i
    by_cases hi : i = j
    · subst hi
      rw [hom_apply_self, Iso.hom_inv_id]
      rfl
    · exact (hX i hi).eq_of_src _ _)).mono
  exact ⟨ofMono f, hX'.of_iso (ofMonoIso f).symm⟩

end Finite

end UnitFactor

section Modular

variable [∀ i, BraidedCategory (D i)] [∀ i, RightRigidCategory (D i)]
  (θ : ∀ i, 𝟭 (D i) ≅ 𝟭 (D i))

omit [∀ i, Preadditive (D i)] in
/-- A family of twists is a ribbon structure on the direct sum exactly when every member is one. -/
theorem FiniteSum.isRibbon_twist_iff : IsRibbon (twist θ) ↔ ∀ j, IsRibbon (θ j) := by
  classical
  refine ⟨fun h j => ?_, fun h => ⟨fun X Y => funext fun i => (h i).1 (X i) (Y i),
    fun X => funext fun i => (h i).2 (X i)⟩⟩
  have : (Pi.eval D j).EssSurj := ⟨fun S => ⟨Function.update (𝟙_ (∀ i, D i)) j S,
    ⟨eqToIso (Function.update_self j S (𝟙_ (∀ i, D i)))⟩⟩⟩
  exact h.map_of_essSurj (Pi.eval D j) fun _ => rfl

/-- **A finite direct sum of fusion categories with twists is modular, its unit object not
necessarily simple, exactly when every summand is a modular category.** -/
theorem FiniteSum.isMultimodular_twist_iff [Finite ι] [∀ i, IsFusion k (D i)] :
    IsMultimodular k (twist θ) ↔ ∀ j, IsModular k (θ j) := by
  unfold IsMultimodular IsModular IsPremodular
  rw [isRibbon_twist_iff]
  constructor
  · rintro ⟨-, hr, hs⟩ j
    obtain ⟨s, h⟩ := UnitFactor.exists_isSimpleAt_subobject k (D := D) j
    exact ⟨⟨inferInstance, hr j⟩, (s.nondegenerate_sMatrix_iff_of_isSimpleAt k θ h).1 (hs s).2⟩
  · intro h
    refine ⟨FiniteSum.isMultifusion k, fun j => (h j).1.2, fun s => ?_⟩
    obtain ⟨j, hj⟩ := s.exists_isSimpleAt k
    exact ⟨s.bijective_algebraMap_end_of_isSimpleAt k hj,
      (s.nondegenerate_sMatrix_iff_of_isSimpleAt k θ hj).2 (h j).2⟩

end Modular

end TensorCat
