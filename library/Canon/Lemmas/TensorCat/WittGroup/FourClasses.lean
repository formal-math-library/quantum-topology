/-
Braided fusion categories of Frobenius–Perron dimension four with a fermion.
-/
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.IsingDimension
import Canon.Lemmas.TensorCat.PointedBraided.SelfBraiding
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.UniversalGrading.MonodromyScalar

/-!
# Braided fusion categories of dimension four with a fermion

Let `C` be a braided fusion category of Frobenius–Perron dimension `4` over an algebraically
closed field in which `2` is invertible and `f` an invertible object with self-braiding `-1`, a
fermion.  An object is odd when its double braiding with `f` is `-1`.

* `TensorCat.nonempty_iso_of_FPdimCat_eq_four`: for an odd invertible `a` every simple object
  is one of `𝟙`, `f`, `a`, `f ⊗ a`.
* `TensorCat.nonempty_tensor_self_iso_unit_of_FPdimCat_eq_four`: then `f ⊗ f ≅ 𝟙`.
* `TensorCat.exists_isInvertible_of_FPdim_eq_two`: if an odd object has dimension `2`, there is
  an odd invertible object.
* `TensorCat.pow_four_eq_neg_one_of_eigenvectors`: if moreover that object absorbs `f` and its
  self-braiding has two different eigenvalues on the morphisms from the unit object to its
  square, the self-braiding scalar `ω` of the odd invertible object has `ω ^ 4 = -1`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Semisimple

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- An invertible object braids with itself by a scalar. -/
theorem IsInvertible.exists_braiding_self_eq_smul {X : C} (hX : IsInvertible X) :
    ∃ s : k, (β_ X X).hom = s • 𝟙 (X ⊗ X) :=
  IsLocallyFinite.exists_eq_smul_id_of_simple k _ ((hX.tensor hX).simple k) _

omit [BraidedCategory C] in
include k in
/-- The identity of an invertible object of a fusion category is not zero. -/
theorem IsInvertible.id_tensor_ne_zero {X Y : C} (hX : IsInvertible X) (hY : IsInvertible Y) :
    𝟙 (X ⊗ Y) ≠ 0 :=
  have := (hX.tensor hY).simple k
  id_nonzero _

/-- Isomorphic objects have the same self-braiding scalar. -/
theorem IsInvertible.scalar_eq_of_iso {X Y : C} (hX : IsInvertible X) (e : X ≅ Y) {s t : k}
    (hs : (β_ X X).hom = s • 𝟙 (X ⊗ X)) (ht : (β_ Y Y).hom = t • 𝟙 (Y ⊗ Y)) : s = t :=
  smul_id_inj (hX.id_tensor_ne_zero k hX)
    (hs.symm.trans (braiding_self_eq_smul_of_iso e.symm ht))

variable {f a : C} {ω : k}

/-- Objects isomorphic to each other have the same double braiding scalar with an invertible
object. -/
theorem doubleBraiding_scalar_eq_of_iso {X Y : C} (hf : IsInvertible f) (hX : IsInvertible X)
    (e : X ≅ Y) {s t : k} (hs : (β_ f X).hom ≫ (β_ X f).hom = s • 𝟙 (f ⊗ X))
    (ht : (β_ f Y).hom ≫ (β_ Y f).hom = t • 𝟙 (f ⊗ Y)) : s = t :=
  smul_id_inj (hf.id_tensor_ne_zero k hX)
    (hs.symm.trans (doubleBraiding_eq_smul_of_iso (Iso.refl f) e.symm ht))

section Fermion

variable (hf : IsInvertible f) (hff : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f))

include hff in
omit [IsAlgClosed k] [IsFusion k C] in
/-- The double braiding of a fermion with itself is trivial. -/
theorem doubleBraiding_fermion_self :
    (β_ f f).hom ≫ (β_ f f).hom = (1 : k) • 𝟙 (f ⊗ f) := by
  rw [hff, Linear.smul_comp, Category.id_comp, smul_smul]
  norm_num

omit [IsAlgClosed k] [IsFusion k C] in
/-- The double braiding with the unit object is trivial. -/
theorem doubleBraiding_unit_eq_smul :
    (β_ f (𝟙_ C)).hom ≫ (β_ (𝟙_ C) f).hom = (1 : k) • 𝟙 (f ⊗ 𝟙_ C) := by
  rw [one_smul]
  exact centralize_unit_right f

include hf hff in
/-- A fermion is not the unit object. -/
theorem isEmpty_fermion_iso_unit (h2 : (2 : k) ≠ 0) : IsEmpty (f ≅ 𝟙_ C) := by
  refine ⟨fun e => h2 ?_⟩
  have h : (-1 : k) = 1 := hf.scalar_eq_of_iso k e hff (by
    rw [one_smul, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id])
  linear_combination -h

variable (ha : IsInvertible a) (hfa : (β_ f a).hom ≫ (β_ a f).hom = (-1 : k) • 𝟙 (f ⊗ a))

include hff hfa in
omit [IsAlgClosed k] in
/-- The product of a fermion with an odd object is odd. -/
theorem doubleBraiding_fermion_tensor :
    (β_ f (f ⊗ a)).hom ≫ (β_ (f ⊗ a) f).hom = (-1 : k) • 𝟙 (f ⊗ f ⊗ a) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [doubleBraiding_tensor_right_of_smul (doubleBraiding_fermion_self k hff) hfa, one_mul]

include hff hfa in
omit [IsAlgClosed k] in
/-- The product of a fermion with an odd invertible object braids with itself as that object
does. -/
theorem braiding_self_fermion_tensor (hω : (β_ a a).hom = ω • 𝟙 (a ⊗ a)) :
    (β_ (f ⊗ a) (f ⊗ a)).hom = ω • 𝟙 ((f ⊗ a) ⊗ (f ⊗ a)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [braiding_tensor_self_of_smul hff hω (doubleBraiding_swap_of_smul hfa)]
  congr 1
  ring

include hf hff ha hfa in
/-- The four classes `𝟙`, `f`, `a`, `f ⊗ a` are different. -/
theorem injective_fourClasses (h2 : (2 : k) ≠ 0) {i j : Fin 4}
    (e : (![𝟙_ C, f, a, f ⊗ a] : Fin 4 → C) i ≅ (![𝟙_ C, f, a, f ⊗ a] : Fin 4 → C) j) :
    i = j := by
  have hm1 := doubleBraiding_unit_eq_smul k (f := f)
  have hmf := doubleBraiding_fermion_self k hff
  have hmfa := doubleBraiding_fermion_tensor k hff hfa
  have hne : (-1 : k) ≠ 1 := fun h => h2 (by linear_combination -h)
  have h01 := isEmpty_fermion_iso_unit k hf hff h2
  have h1 : IsInvertible (𝟙_ C) := IsInvertible.unit
  have h02 : IsEmpty (a ≅ 𝟙_ C) :=
    ⟨fun e => hne (doubleBraiding_scalar_eq_of_iso k hf ha e hfa hm1)⟩
  have h12 : IsEmpty (a ≅ f) :=
    ⟨fun e => hne (doubleBraiding_scalar_eq_of_iso k hf ha e hfa hmf)⟩
  have h03 : IsEmpty (f ⊗ a ≅ 𝟙_ C) :=
    ⟨fun e => hne (doubleBraiding_scalar_eq_of_iso k hf (hf.tensor ha) e hmfa hm1)⟩
  have h13 : IsEmpty (f ⊗ a ≅ f) :=
    ⟨fun e => hne (doubleBraiding_scalar_eq_of_iso k hf (hf.tensor ha) e hmfa hmf)⟩
  have h23 : IsEmpty (f ⊗ a ≅ a) := by
    refine ⟨fun e => h01.false ?_⟩
    have hY := ((exists_exactPairing_isIso_iff a).1 ha)
    exact (ρ_ f).symm ≪≫ whiskerLeftIso f hY.choose_spec.1.some.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso e hY.choose ≪≫ hY.choose_spec.1.some
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h01.false e).elim
    | exact (h01.false e.symm).elim
    | exact (h02.false e).elim
    | exact (h02.false e.symm).elim
    | exact (h03.false e).elim
    | exact (h03.false e.symm).elim
    | exact (h12.false e).elim
    | exact (h12.false e.symm).elim
    | exact (h13.false e).elim
    | exact (h13.false e.symm).elim
    | exact (h23.false e).elim
    | exact (h23.false e.symm).elim

include hf hff ha hfa in
/-- The classes of `𝟙`, `f`, `a`, `f ⊗ a` are all classes of simple objects, once each. -/
theorem exists_fourClasses (h2 : (2 : k) ≠ 0) (h4 : FPdimCat k C = 4) :
    ∃ E : Fin 4 ≃ SimpleClass C,
      ∀ i, Nonempty ((E i).out ≅ (![𝟙_ C, f, a, f ⊗ a] : Fin 4 → C) i) := by
  classical
  let O : Fin 4 → C := ![𝟙_ C, f, a, f ⊗ a]
  have hO : ∀ i, IsInvertible (O i) := by
    intro i
    fin_cases i
    exacts [IsInvertible.unit, hf, ha, hf.tensor ha]
  have hs : ∀ i, Simple (O i) := fun i => (hO i).simple k
  let c : Fin 4 → SimpleClass C := fun i =>
    haveI := hs i
    SimpleClass.mk (O i)
  have hc : ∀ i, Nonempty ((c i).out ≅ O i) := fun i =>
    haveI := hs i
    SimpleClass.nonempty_out_mk_iso (O i)
  have hinj : Function.Injective c := fun i j h =>
    injective_fourClasses k hf hff ha hfa h2
      ((hc i).some.symm ≪≫ eqToIso (congrArg SimpleClass.out h) ≪≫ (hc j).some)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsurj : Function.Surjective c := by
    intro z
    by_contra hz
    have hzS : z ∉ Finset.univ.image c := by simpa using hz
    have h1 : ∀ i, FPdim (c i).out ^ 2 = 1 := fun i => by
      rw [FrobeniusPerron.FPdim_eq_of_iso (hc i).some,
        (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k (O i)).1 (hO i), one_pow]
    have hle : ∑ x ∈ insert z (Finset.univ.image c), FPdim x.out ^ 2 ≤ FPdimCat k C := by
      rw [FPdimCat, finsum_eq_sum_of_fintype]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
    have hpos := FrobeniusPerron.one_le_FPdim k z.out (Simple.not_isZero _)
    rw [Finset.sum_insert hzS, Finset.sum_image fun x _ y _ h => hinj h] at hle
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h4, nsmul_eq_mul] at hle
    push_cast at hle
    nlinarith
  exact ⟨Equiv.ofBijective c ⟨hinj, hsurj⟩, hc⟩

include hf hff ha hfa in
/-- Every simple object is one of `𝟙`, `f`, `a`, `f ⊗ a`. -/
theorem nonempty_iso_of_FPdimCat_eq_four (h2 : (2 : k) ≠ 0) (h4 : FPdimCat k C = 4) {Y : C}
    (hY : Simple Y) :
    Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ a) ∨ Nonempty (Y ≅ f ⊗ a) := by
  obtain ⟨E, hE⟩ := exists_fourClasses k hf hff ha hfa h2 h4
  obtain ⟨i, hi⟩ := E.surjective (SimpleClass.mk Y)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Y
  obtain ⟨e'⟩ := hE i
  have e'' := e.symm ≪≫ eqToIso (congrArg SimpleClass.out hi).symm ≪≫ e'
  fin_cases i
  exacts [Or.inl ⟨e''⟩, Or.inr (Or.inl ⟨e''⟩), Or.inr (Or.inr (Or.inl ⟨e''⟩)),
    Or.inr (Or.inr (Or.inr ⟨e''⟩))]

include hf hff ha hfa in
/-- The tensor square of the fermion is the unit object. -/
theorem nonempty_tensor_self_iso_unit_of_FPdimCat_eq_four (h2 : (2 : k) ≠ 0)
    (h4 : FPdimCat k C = 4) : Nonempty (f ⊗ f ≅ 𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hm := doubleBraiding_fermion_self k hff
  have hne : (-1 : k) ≠ 1 := fun h => h2 (by linear_combination -h)
  have hmt := doubleBraiding_tensor_right_of_smul hm hm
  rw [one_mul] at hmt
  have hc := braiding_tensor_self_of_smul hff hff hm
  rcases nonempty_iso_of_FPdimCat_eq_four k hf hff ha hfa h2 h4
    ((hf.tensor hf).simple k) with h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact h
  · exact absurd ((hf.tensor hf).scalar_eq_of_iso k e hc hff).symm (by simpa using hne)
  · exact absurd (doubleBraiding_scalar_eq_of_iso k hf (hf.tensor hf) e hmt hfa).symm hne
  · exact absurd (doubleBraiding_scalar_eq_of_iso k hf (hf.tensor hf) e hmt
      (doubleBraiding_fermion_tensor k hff hfa)).symm hne

end Fermion

section Odd

variable (hf : IsInvertible f) (hff : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f)) {S : C}
  (hS : (β_ f S).hom ≫ (β_ S f).hom = (-1 : k) • 𝟙 (f ⊗ S))

omit [IsAlgClosed k] in
include hS in
/-- A simple object with a non-zero morphism to an odd object is odd. -/
theorem doubleBraiding_of_hom_ne_zero {Y : C} (hY : Simple Y) {g : Y ⟶ S} (hg : g ≠ 0) :
    (β_ f Y).hom ≫ (β_ Y f).hom = (-1 : k) • 𝟙 (f ⊗ Y) := by
  obtain ⟨D⟩ := nonempty_decomposition_out k S
  have hker := IsLocallyFinite.hasKernels k C
  obtain ⟨j, hj⟩ : ∃ j, g ≫ D.π j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hg
    rw [← Category.comp_id g, ← D.total, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hcon j, zero_comp]
  have := isIso_of_hom_simple hj
  exact doubleBraiding_eq_smul_of_iso (Iso.refl f) (asIso (g ≫ D.π j)).symm
    (doubleBraiding_of_retract_of_smul (⟨D.ι j, D.π j, D.ι_π j⟩ : Retract _ S) hS)

include hf hff hS in
/-- In dimension `4`, an odd object of dimension `2` yields an odd invertible object. -/
theorem exists_isInvertible_of_FPdim_eq_two (h2 : (2 : k) ≠ 0) (h4 : FPdimCat k C = 4)
    (hS2 : FPdim S = 2) :
    ∃ a : C, IsInvertible a ∧ (β_ f a).hom ≫ (β_ a f).hom = (-1 : k) • 𝟙 (f ⊗ a) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hne : (-1 : k) ≠ 1 := fun h => h2 (by linear_combination -h)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hunit := IsFusion.simple_unit k C
  have hfs := hf.simple k
  let n : SimpleClass C → ℕ := fun z => Module.finrank k (z.out ⟶ S)
  have hodd : ∀ z, n z ≠ 0 → (β_ f z.out).hom ≫ (β_ z.out f).hom = (-1 : k) • 𝟙 _ := by
    intro z hz
    obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hz)
    exact doubleBraiding_of_hom_ne_zero k hS inferInstance hg
  have hsum : ∑ z, (n z : ℝ) * FPdim z.out = 2 :=
    (FrobeniusPerron.FPdim_eq_sum_finrank_mul k S).symm.trans hS2
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne (by norm_num))
  have hnz : n z ≠ 0 := fun h => hz (by rw [h, Nat.cast_zero, zero_mul])
  by_cases hd : FPdim z.out = 1
  · exact ⟨z.out, (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k z.out).2 hd, hodd z hnz⟩
  exfalso
  have hd2 := FrobeniusPerron.two_le_FPdim_sq_of_ne_one k z.out hd
  obtain ⟨u⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  obtain ⟨p⟩ := SimpleClass.nonempty_out_mk_iso f
  -- the classes of `𝟙`, `f` and every class of the support are different
  have hu : ∀ y, n y ≠ 0 → y ≠ SimpleClass.mk (𝟙_ C) := by
    rintro y hy rfl
    refine hne (smul_id_inj (hf.id_tensor_ne_zero k IsInvertible.unit)
      ((doubleBraiding_eq_smul_of_iso (Iso.refl f) u (hodd _ hy)).symm.trans
        (doubleBraiding_unit_eq_smul k)))
  have hp : ∀ y, n y ≠ 0 → y ≠ SimpleClass.mk f := by
    rintro y hy rfl
    refine hne (smul_id_inj (hf.id_tensor_ne_zero k hf)
      ((doubleBraiding_eq_smul_of_iso (Iso.refl f) p (hodd _ hy)).symm.trans
        (doubleBraiding_fermion_self k hff)))
  have hup : SimpleClass.mk (𝟙_ C) ≠ SimpleClass.mk f := fun h =>
    (isEmpty_fermion_iso_unit k hf hff h2).false
      ((SimpleClass.mk_eq_mk_iff _ _).1 h).some.symm
  have hbound : ∀ T : Finset (SimpleClass C), (∀ y ∈ T, n y ≠ 0) →
      ∑ y ∈ T, FPdim y.out ^ 2 ≤ 2 := by
    intro T hT
    have h1 : SimpleClass.mk (𝟙_ C) ∉ insert (SimpleClass.mk f) T := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hup, fun h => hu _ (hT _ h) rfl⟩
    have hle : ∑ y ∈ insert (SimpleClass.mk (𝟙_ C)) (insert (SimpleClass.mk f) T),
        FPdim y.out ^ 2 ≤ FPdimCat k C := by
      rw [FPdimCat, finsum_eq_sum_of_fintype]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
    rw [Finset.sum_insert h1, Finset.sum_insert fun h => hp _ (hT _ h) rfl,
      FrobeniusPerron.FPdim_eq_of_iso u, FrobeniusPerron.FPdim_unit k,
      FrobeniusPerron.FPdim_eq_of_iso p,
      (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k f).1 hf, h4] at hle
    linarith
  have honly : ∀ y, n y ≠ 0 → y = z := by
    intro y hy
    by_contra hyz
    have := hbound {y, z} (by simp [hy, hnz])
    rw [Finset.sum_pair hyz] at this
    have := FrobeniusPerron.one_le_FPdim k y.out (Simple.not_isZero _)
    nlinarith
  rw [Finset.sum_eq_single z (fun y _ hy => by
    rw [show n y = 0 from not_not.1 fun h => hy (honly y h), Nat.cast_zero, zero_mul])
    fun h => absurd (Finset.mem_univ z) h] at hsum
  have hz2 := hbound {z} (by simp [hnz])
  rw [Finset.sum_singleton] at hz2
  have hsq : (n z : ℝ) ^ 2 * 2 = 4 := by
    rw [show (2 : ℝ) = FPdim z.out ^ 2 from le_antisymm hd2 hz2, ← mul_pow, hsum]
    norm_num
  have h3 : n z ^ 2 * 2 = 4 := by exact_mod_cast hsq
  have : n z ≤ 1 := by nlinarith
  interval_cases hn : n z <;> omega

variable (ha : IsInvertible a) (hfa : (β_ f a).hom ≫ (β_ a f).hom = (-1 : k) • 𝟙 (f ⊗ a))
  (hω : (β_ a a).hom = ω • 𝟙 (a ⊗ a))

include hf hff hS ha hfa in
/-- An odd object of dimension `2` that absorbs the fermion has `a` and `f ⊗ a` as summands,
each once. -/
theorem finrank_hom_le_one_of_absorbs (h2 : (2 : k) ≠ 0) (h4 : FPdimCat k C = 4)
    (hS2 : FPdim S = 2) (e : f ⊗ S ≅ S) (z : SimpleClass C) :
    Module.finrank k (z.out ⟶ S) ≤ 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hne : (-1 : k) ≠ 1 := fun h => h2 (by linear_combination -h)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨E, hE⟩ := exists_fourClasses k hf hff ha hfa h2 h4
  let n : Fin 4 → ℕ := fun i => Module.finrank k ((E i).out ⟶ S)
  have heven : ∀ i, (β_ f (E i).out).hom ≫ (β_ (E i).out f).hom = (1 : k) • 𝟙 _ → n i = 0 := by
    intro i hi
    by_contra h0
    obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero h0)
    have hinv : IsInvertible (E i).out := by
      obtain ⟨e'⟩ := hE i
      fin_cases i
      exacts [IsInvertible.unit.of_iso e'.symm, hf.of_iso e'.symm, ha.of_iso e'.symm,
        (hf.tensor ha).of_iso e'.symm]
    exact hne (smul_id_inj (hf.id_tensor_ne_zero k hinv)
      ((doubleBraiding_of_hom_ne_zero k hS inferInstance hg).symm.trans hi))
  have h0 : n 0 = 0 := heven 0
    (doubleBraiding_eq_smul_of_iso (Iso.refl f) (hE 0).some.symm (doubleBraiding_unit_eq_smul k))
  have h1 : n 1 = 0 := heven 1
    (doubleBraiding_eq_smul_of_iso (Iso.refl f) (hE 1).some.symm
      (doubleBraiding_fermion_self k hff))
  have h23 : n 2 = n 3 := by
    obtain ⟨Y, hp, hε, hη⟩ := hf
    change Module.finrank k _ = Module.finrank k _
    rw [(Linear.homCongr k (hE 3).some e.symm).finrank_eq,
      (Linear.homCongr k (hE 2).some (Iso.refl S)).finrank_eq]
    exact (finrank_tensorLeft_hom k f Y a S).symm
  have hsum : ∑ i, (n i : ℝ) * FPdim (E i).out = 2 := by
    rw [← hS2, FrobeniusPerron.FPdim_eq_sum_finrank_mul k S]
    exact Equiv.sum_comp E fun z => (Module.finrank k (z.out ⟶ S) : ℝ) * FPdim z.out
  have hd2 : FPdim (E 2).out = 1 := by
    rw [FrobeniusPerron.FPdim_eq_of_iso (hE 2).some]
    exact (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k a).1 ha
  have hd3 : FPdim (E 3).out = 1 := by
    rw [FrobeniusPerron.FPdim_eq_of_iso (hE 3).some]
    exact (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k (f ⊗ a)).1 (hf.tensor ha)
  rw [Fin.sum_univ_four, h0, h1, h23, hd2, hd3] at hsum
  have h3 : n 3 = 1 := by
    have : (n 3 : ℝ) = 1 := by push_cast at hsum; linarith
    exact_mod_cast this
  obtain ⟨i, rfl⟩ := E.surjective z
  fin_cases i
  exacts [h0.le.trans zero_le_one, h1.le.trans zero_le_one, (h23.trans h3).le, h3.le]

include hf hff hS ha hfa hω in
/-- **The order of the invariant.** If the self-braiding of an odd object `S` of dimension `2`
absorbing `f` has two different eigenvalues on the morphisms from the unit object to `S ⊗ S`,
then the self-braiding `ω` of an odd invertible object satisfies `ω ^ 4 = -1`. -/
theorem pow_four_eq_neg_one_of_eigenvectors (h2 : (2 : k) ≠ 0) (h4 : FPdimCat k C = 4)
    (hS2 : FPdim S = 2) (e : f ⊗ S ≅ S) {s t : k} (hst : s ≠ t) {φ ψ : 𝟙_ C ⟶ S ⊗ S}
    (hφ0 : φ ≠ 0) (hψ0 : ψ ≠ 0) (hφ : φ ≫ (β_ S S).hom = s • φ)
    (hψ : ψ ≫ (β_ S S).hom = t • ψ) : ω ^ 4 = -1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hne : (-1 : k) ≠ 1 := fun h => h2 (by linear_combination -h)
  have hunit := IsFusion.simple_unit k C
  have hcases := fun {Y : C} (hY : Simple Y) =>
    nonempty_iso_of_FPdimCat_eq_four k hf hff ha hfa h2 h4 hY
  have hmaa := doubleBraiding_tensor_right_of_smul hfa hfa
  rw [show ((-1 : k) * -1) = 1 by ring] at hmaa
  rcases hcases ((ha.tensor ha).simple k) with ⟨⟨e1⟩⟩ | ⟨⟨ef⟩⟩ | ⟨⟨ea⟩⟩ | ⟨⟨efa⟩⟩
  rotate_left
  · -- `a ⊗ a ≅ f`
    have hm : (β_ a a).hom ≫ (β_ a a).hom = (ω * ω) • 𝟙 (a ⊗ a) := by
      rw [hω, Linear.smul_comp, Category.id_comp, smul_smul]
    have h := (ha.tensor ha).scalar_eq_of_iso k ef (braiding_tensor_self_of_smul hω hω hm) hff
    linear_combination h
  · exact absurd (doubleBraiding_scalar_eq_of_iso k hf (ha.tensor ha) ea hmaa hfa).symm hne
  · exact absurd (doubleBraiding_scalar_eq_of_iso k hf (ha.tensor ha) efa hmaa
      (doubleBraiding_fermion_tensor k hff hfa)).symm hne
  -- if `a ⊗ a ≅ 𝟙`, the braiding of `S` would be the scalar `ω` on these morphisms
  exfalso
  have hcross : IsEmpty (a ⊗ (f ⊗ a) ≅ 𝟙_ C) := ⟨fun g =>
    (isEmpty_fermion_iso_unit k hf hff h2).false ((ρ_ f).symm ≪≫ whiskerLeftIso f e1.symm ≪≫
      (α_ f a a).symm ≪≫ β_ (f ⊗ a) a ≪≫ g)⟩
  have hker := IsLocallyFinite.hasKernels k C
  obtain ⟨D⟩ := nonempty_decomposition_out k S
  have hodd : ∀ i, Nonempty ((D.idx i).out ≅ a) ∨ Nonempty ((D.idx i).out ≅ f ⊗ a) := by
    intro i
    have hi := doubleBraiding_of_retract_of_smul (⟨D.ι i, D.π i, D.ι_π i⟩ : Retract _ S) hS
    rcases hcases (inferInstance : Simple (D.idx i).out) with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩ | h | h
    · exact absurd (doubleBraiding_scalar_eq_of_iso k hf (IsInvertible.unit.of_iso g.symm) g hi
        (doubleBraiding_unit_eq_smul k)) hne
    · exact absurd (doubleBraiding_scalar_eq_of_iso k hf (hf.of_iso g.symm) g hi
        (doubleBraiding_fermion_self k hff)) hne
    · exact Or.inl h
    · exact Or.inr h
  have hself : ∀ i, (β_ (D.idx i).out (D.idx i).out).hom = ω • 𝟙 _ := fun i =>
    (hodd i).elim (fun h => braiding_self_eq_smul_of_iso h.some.symm hω)
      fun h =>
        braiding_self_eq_smul_of_iso h.some.symm (braiding_self_fermion_tensor k hff hfa hω)
  have heq : ∀ i j, ∀ g : 𝟙_ C ⟶ (D.idx i).out ⊗ (D.idx j).out, g ≠ 0 → i = j := by
    intro i j g hg
    have hinv : IsInvertible ((D.idx i).out ⊗ (D.idx j).out) :=
      ((hodd i).elim (fun h => ha.of_iso h.some.symm) fun h => (hf.tensor ha).of_iso h.some.symm
        ).tensor
      ((hodd j).elim (fun h => ha.of_iso h.some.symm) fun h => (hf.tensor ha).of_iso h.some.symm)
    have := hinv.simple k
    have := isIso_of_hom_simple hg
    have hidx : D.idx i = D.idx j := by
      refine SimpleClass.eq_of_nonempty_out_iso ?_
      rcases hodd i with ⟨⟨x⟩⟩ | ⟨⟨x⟩⟩ <;> rcases hodd j with ⟨⟨y⟩⟩ | ⟨⟨y⟩⟩
      · exact ⟨x ≪≫ y.symm⟩
      · exact (hcross.false ((x.symm ⊗ᵢ y.symm) ≪≫ (asIso g).symm)).elim
      · exact (hcross.false (β_ a (f ⊗ a) ≪≫ (x.symm ⊗ᵢ y.symm) ≪≫ (asIso g).symm)).elim
      · exact ⟨x ≪≫ y.symm⟩
    by_contra hij
    have hle := finrank_hom_le_one_of_absorbs k hf hff hS ha hfa h2 h4 hS2 e (D.idx i)
    have := IsLocallyFinite.finite_hom (k := k) (D.idx i).out S
    have hli : LinearIndependent k ![D.ι i, eqToHom (congrArg SimpleClass.out hidx) ≫ D.ι j] := by
      rw [LinearIndependent.pair_iff]
      intro x y hxy
      have hx := congrArg (· ≫ D.π i) hxy
      simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, D.ι_π,
        D.ι_π_ne j i (Ne.symm hij), comp_zero, smul_zero, add_zero, zero_comp] at hx
      have hx0 : x = 0 := (smul_eq_zero.1 hx).resolve_right (SimpleClass.id_out_ne_zero _)
      refine ⟨hx0, ?_⟩
      have hy := congrArg (· ≫ D.π j) hxy
      simp only [hx0, zero_smul, zero_add, Linear.smul_comp, Category.assoc, D.ι_π,
        Category.comp_id, zero_comp] at hy
      refine (smul_eq_zero.1 hy).resolve_right fun h => SimpleClass.id_out_ne_zero (D.idx j) ?_
      rw [← cancel_epi (eqToHom (congrArg SimpleClass.out hidx)), Category.comp_id, comp_zero, h]
    have := hli.fintype_card_le_finrank
    simp at this
    omega
  have key : ∀ g : 𝟙_ C ⟶ S ⊗ S, g ≫ (β_ S S).hom = ω • g := by
    intro g
    have hid : 𝟙 (S ⊗ S) = ∑ i, ∑ j, (D.π i ⊗ₘ D.π j) ≫ (D.ι i ⊗ₘ D.ι j) := by
      rw [← id_tensorHom_id, ← D.total, sum_tensor]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tensor_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tensorHom_comp_tensorHom]
    conv_lhs => rw [← Category.comp_id (g ≫ (β_ S S).hom), hid]
    conv_rhs => rw [← Category.comp_id g, hid]
    simp only [Preadditive.comp_sum, Finset.smul_sum, Category.assoc]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← BraidedCategory.braiding_naturality_assoc, ← Category.assoc g, ← Category.assoc g]
    by_cases hji : g ≫ (D.π j ⊗ₘ D.π i) = 0
    · by_cases hij : g ≫ (D.π i ⊗ₘ D.π j) = 0
      · rw [hji, hij, zero_comp, zero_comp, smul_zero]
      · obtain rfl := heq i j _ hij
        exact absurd hji hij
    · obtain rfl := heq j i _ hji
      rw [hself, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  refine hst ?_
  have hs : s = ω := by
    by_contra h
    have h' : (s - ω) • φ = 0 := by rw [sub_smul, ← hφ, key, sub_self]
    exact hφ0 ((smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 h))
  have ht : t = ω := by
    by_contra h
    have h' : (t - ω) • ψ = 0 := by rw [sub_smul, ← hψ, key, sub_self]
    exact hψ0 ((smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 h))
  rw [hs, ht]

end Odd

end TensorCat
