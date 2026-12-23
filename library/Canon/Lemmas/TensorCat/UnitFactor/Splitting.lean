/-
A monoidal category whose unit object is a direct sum of simple objects splits along its factors.
-/
import Canon.Lemmas.TensorCat.TensorZero
import Canon.Lemmas.TensorCat.UnitFactor.Equivalence
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The splitting of a monoidal category along the factors of its unit object

Let the unit object of a monoidal category with additive tensor product be a direct sum of
finitely many simple objects.

* `TensorCat.UnitFactor.existsUnique_nonempty_tensor_iso`,
  `TensorCat.UnitFactor.existsUnique_mem_simples`: every simple object is preserved by exactly
  one factor.
* `TensorCat.UnitFactor.isZero_tensor_of_ne`, `TensorCat.UnitFactor.nonempty_tensor_self_iso`:
  the tensor product of two distinct factors is zero, and every factor preserves itself.
* `TensorCat.UnitFactor.nonempty_tensor_iso_of_hom_ne_zero`: a simple object with a non-zero
  morphism to a tensor product `X ⊗ Y`, with `X` preserved by a factor, is preserved by that
  factor.
* `TensorCat.UnitFactor.isZero_tensor_of_preserved_of_ne`: in a braided category the tensor
  product of objects preserved by distinct factors is zero.
* `TensorCat.UnitFactor.bijective_ofMono_of_bicone`: the summands of a decomposition of the unit
  object into simple objects correspond bijectively to the factors.
* `TensorCat.UnitFactor.finite`, `TensorCat.UnitFactor.finsum_comp_arrow_eq_id`: there are
  finitely many factors, and the unit object is their direct sum.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace UnitFactor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C] [MonoidalCategory C]
  [MonoidalPreadditive C]

omit [MonoidalPreadditive C] in
/-- When the unit object is a direct sum of finitely many simple objects, the inclusion of a
factor has a retraction. -/
theorem exists_arrow_comp_eq_id
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (s : UnitFactor C) : ∃ r : 𝟙_ C ⟶ (s.subobject : C), s.subobject.arrow ≫ r = 𝟙 _ :=
  have := s.simple
  IsSemisimpleObject.exists_comp_eq_id h s.arrow_ne_zero

omit [MonoidalPreadditive C] in
/-- When the unit object is a direct sum of finitely many simple objects and the tensor product
of a factor `s` with a simple object `X` is not zero, the morphism `s ⊗ X ⟶ 𝟙 ⊗ X ≅ X` given
by the inclusion of `s` is an isomorphism. -/
theorem isIso_arrow_whiskerRight_comp_leftUnitor
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (s : UnitFactor C) (X : C) [Simple X] (hz : ¬ IsZero ((s.subobject : C) ⊗ X)) :
    IsIso (s.subobject.arrow ▷ X ≫ (λ_ X).hom) := by
  obtain ⟨r, hr⟩ := exists_arrow_comp_eq_id h s
  have hm : Mono (s.subobject.arrow ▷ X ≫ (λ_ X).hom) :=
    (SplitMono.mk ((λ_ X).inv ≫ r ▷ X) (by
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, hr,
        id_whiskerRight])).mono
  have hne : s.subobject.arrow ▷ X ≫ (λ_ X).hom ≠ 0 := fun h0 =>
    hz ((IsZero.iff_id_eq_zero _).2 (by
      rw [← cancel_mono (s.subobject.arrow ▷ X ≫ (λ_ X).hom), Category.id_comp, zero_comp, h0]))
  exact (Simple.mono_isIso_iff_nonzero _).2 hne

omit [MonoidalPreadditive C] in
/-- A factor `s` preserves a simple object `X` exactly when `s ⊗ X` is not zero. -/
theorem nonempty_tensor_iso_iff_not_isZero
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (s : UnitFactor C) (X : C) [Simple X] :
    Nonempty ((s.subobject : C) ⊗ X ≅ X) ↔ ¬ IsZero ((s.subobject : C) ⊗ X) := by
  constructor
  · rintro ⟨e⟩ hz
    exact Simple.not_isZero X (hz.of_iso e.symm)
  · intro hz
    have := isIso_arrow_whiskerRight_comp_leftUnitor h s X hz
    exact ⟨asIso (s.subobject.arrow ▷ X ≫ (λ_ X).hom)⟩

omit [MonoidalPreadditive C] in
/-- A simple object `X` is preserved from the right by a factor `s` as soon as `X ⊗ s` is not
zero. -/
theorem nonempty_tensor_iso_right_iff_not_isZero
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (s : UnitFactor C) (X : C) [Simple X] :
    Nonempty (X ⊗ (s.subobject : C) ≅ X) ↔ ¬ IsZero (X ⊗ (s.subobject : C)) := by
  constructor
  · rintro ⟨e⟩ hz
    exact Simple.not_isZero X (hz.of_iso e.symm)
  · intro hz
    obtain ⟨r, hr⟩ := exists_arrow_comp_eq_id h s
    have hm : Mono (X ◁ s.subobject.arrow ≫ (ρ_ X).hom) :=
      (SplitMono.mk ((ρ_ X).inv ≫ X ◁ r) (by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp, hr,
          MonoidalCategory.whiskerLeft_id])).mono
    have hne : X ◁ s.subobject.arrow ≫ (ρ_ X).hom ≠ 0 := fun h0 =>
      hz ((IsZero.iff_id_eq_zero _).2 (by
        rw [← cancel_mono (X ◁ s.subobject.arrow ≫ (ρ_ X).hom), Category.id_comp, zero_comp, h0]))
    have := (Simple.mono_isIso_iff_nonzero _).2 hne
    exact ⟨asIso (X ◁ s.subobject.arrow ≫ (ρ_ X).hom)⟩

omit [MonoidalPreadditive C] in
/-- When the unit object is a direct sum of finitely many simple objects, the tensor product of
two distinct factors is a zero object. -/
theorem isZero_tensor_of_ne
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    {s s' : UnitFactor C} (hss' : s ≠ s') : IsZero ((s.subobject : C) ⊗ (s'.subobject : C)) := by
  have := s.simple
  have := s'.simple
  by_contra hz
  obtain ⟨e⟩ := (nonempty_tensor_iso_iff_not_isZero h s (s'.subobject : C)).2 hz
  obtain ⟨e'⟩ := (nonempty_tensor_iso_right_iff_not_isZero h s' (s.subobject : C)).2 hz
  exact hss' (eq_of_iso h (e'.symm ≪≫ e))

omit [HasKernels C] in
/-- When the unit object is a direct sum of finitely many simple objects, an object that is not
zero has a non-zero tensor product with some factor. -/
theorem exists_not_isZero_tensor
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    {X : C} (hX : ¬ IsZero X) : ∃ s : UnitFactor C, ¬ IsZero ((s.subobject : C) ⊗ X) := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := h
  by_contra hall
  simp only [not_exists, not_not] at hall
  apply hX
  have hzero : ∀ i, IsZero (T i ⊗ X) := fun i => by
    have := hT i
    have hm : Mono (b.ι i ≫ e.inv) :=
      (SplitMono.mk (e.hom ≫ b.π i) (by simp)).mono
    exact (hall (ofMono (b.ι i ≫ e.inv))).of_iso
      (whiskerRightIso (ofMonoIso (b.ι i ≫ e.inv)) X).symm
  have hid : 𝟙 (𝟙_ C ⊗ X) = 0 := by
    have h1 : 𝟙 (𝟙_ C) = ∑ i, (e.hom ≫ b.π i) ≫ (b.ι i ≫ e.inv) := by
      have := IsBilimit.total hb
      calc 𝟙 (𝟙_ C) = e.hom ≫ 𝟙 b.pt ≫ e.inv := by simp
        _ = _ := by
          rw [← this]
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
    rw [← id_whiskerRight, h1, sum_whiskerRight]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [comp_whiskerRight, (hzero i).eq_of_tgt ((e.hom ≫ b.π i) ▷ X) 0, zero_comp]
  exact ((IsZero.iff_id_eq_zero _).2 hid).of_iso (λ_ X).symm

/-- When the unit object is a direct sum of finitely many simple objects, every factor preserves
itself: `s ⊗ s ≅ s`. -/
theorem nonempty_tensor_self_iso
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (s : UnitFactor C) : Nonempty ((s.subobject : C) ⊗ (s.subobject : C) ≅ (s.subobject : C)) := by
  have := s.simple
  obtain ⟨t, ht⟩ := exists_not_isZero_tensor h (Simple.not_isZero (s.subobject : C))
  have hts : t = s := by
    by_contra hne
    exact ht (isZero_tensor_of_ne h hne)
  subst hts
  exact (nonempty_tensor_iso_iff_not_isZero h t _).2 ht

/-- When the unit object is a direct sum of finitely many simple objects, a factor annihilates
the objects preserved by another factor. -/
theorem isZero_tensor_of_preserved
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    {s s' : UnitFactor C} (hss' : s ≠ s') {X : C}
    (hX : Nonempty ((s.subobject : C) ⊗ X ≅ X)) : IsZero ((s'.subobject : C) ⊗ X) := by
  obtain ⟨e⟩ := hX
  exact (isZero_tensorObj_of_isZero_left (isZero_tensor_of_ne h (Ne.symm hss')) X).of_iso
    ((whiskerLeftIso _ e).symm ≪≫ (α_ _ _ _).symm)

/-- When the unit object is a direct sum of finitely many simple objects, every simple object is
preserved by exactly one factor. -/
theorem existsUnique_nonempty_tensor_iso
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (X : C) [Simple X] : ∃! s : UnitFactor C, Nonempty ((s.subobject : C) ⊗ X ≅ X) := by
  obtain ⟨s, hs⟩ := exists_not_isZero_tensor h (Simple.not_isZero X)
  refine ⟨s, (nonempty_tensor_iso_iff_not_isZero h s X).2 hs, ?_⟩
  intro s' hs'
  by_contra hne
  exact hs (isZero_tensor_of_preserved h hne hs')

/-- When the unit object is a direct sum of finitely many simple objects, every class of simple
objects is preserved by exactly one factor. -/
theorem existsUnique_mem_simples
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (i : SimpleClass C) : ∃! s : UnitFactor C, i ∈ s.simples :=
  existsUnique_nonempty_tensor_iso h i.out

/-- When the unit object is a direct sum of finitely many simple objects, a simple object with a
non-zero morphism to a tensor product `X ⊗ Y`, in which `X` is preserved by the factor `s`, is
preserved by `s`. -/
theorem nonempty_tensor_iso_of_hom_ne_zero
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (s : UnitFactor C) {X Y M : C} [Simple M] (hX : Nonempty ((s.subobject : C) ⊗ X ≅ X))
    {f : M ⟶ X ⊗ Y} (hf : f ≠ 0) : Nonempty ((s.subobject : C) ⊗ M ≅ M) := by
  obtain ⟨t, ht, -⟩ := existsUnique_nonempty_tensor_iso h M
  by_cases hts : t = s
  · exact hts ▸ ht
  exfalso
  have hz : IsZero ((t.subobject : C) ⊗ (X ⊗ Y)) :=
    (isZero_tensorObj_of_isZero_left (isZero_tensor_of_preserved h (Ne.symm hts) hX) Y).of_iso
      (α_ _ _ _).symm
  have hiso := isIso_arrow_whiskerRight_comp_leftUnitor h t M
    ((nonempty_tensor_iso_iff_not_isZero h t M).1 ht)
  have key : (t.subobject.arrow ▷ M ≫ (λ_ M).hom) ≫ f =
      (t.subobject : C) ◁ f ≫ t.subobject.arrow ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom := by
    rw [Category.assoc, ← leftUnitor_naturality, whisker_exchange_assoc]
  rw [hz.eq_of_tgt ((t.subobject : C) ◁ f) 0, zero_comp] at key
  exact hf ((cancel_epi (t.subobject.arrow ▷ M ≫ (λ_ M).hom)).1 (key.trans comp_zero.symm))

section Braided

variable [BraidedCategory C]

/-- When the unit object of a braided category is a direct sum of finitely many simple objects,
the tensor product of objects preserved by distinct factors is a zero object. -/
theorem isZero_tensor_of_preserved_of_ne
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    {s s' : UnitFactor C} (hss' : s ≠ s') {X Y : C}
    (hX : Nonempty ((s.subobject : C) ⊗ X ≅ X)) (hY : Nonempty ((s'.subobject : C) ⊗ Y ≅ Y)) :
    IsZero (X ⊗ Y) := by
  obtain ⟨eX⟩ := hX
  obtain ⟨eY⟩ := hY
  have hz : IsZero (X ⊗ (((s.subobject : C) ⊗ (s'.subobject : C)) ⊗ Y)) :=
    isZero_tensorObj_of_isZero_right X
      (isZero_tensorObj_of_isZero_left (isZero_tensor_of_ne h hss') Y)
  exact hz.of_iso ((eX ⊗ᵢ eY).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso X (α_ _ _ _).symm)

/-- When the unit object of a braided category is a direct sum of finitely many simple objects,
the chosen representatives of classes of simple objects preserved by distinct factors have
tensor product zero. -/
theorem isZero_tensor_out_of_mem_simples
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    {s s' : UnitFactor C} (hss' : s ≠ s') {i j : SimpleClass C} (hi : i ∈ s.simples)
    (hj : j ∈ s'.simples) : IsZero (i.out ⊗ j.out) :=
  isZero_tensor_of_preserved_of_ne h hss' hi hj

end Braided

omit [MonoidalPreadditive C] in
/-- When the unit object is a direct sum of finitely many simple objects, a retraction of the
inclusion of a factor vanishes on the other factors. -/
theorem arrow_comp_eq_zero_of_ne
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    {s s' : UnitFactor C} (hss' : s ≠ s') (r : 𝟙_ C ⟶ (s'.subobject : C)) :
    s.subobject.arrow ≫ r = 0 := by
  have := s.simple
  have := s'.simple
  by_contra hne
  have := isIso_of_hom_simple hne
  exact hss' (eq_of_iso h (asIso (s.subobject.arrow ≫ r)))

omit [MonoidalPreadditive C] in
/-- When the unit object is a direct sum of finitely many simple objects, every factor is the
factor of one of the summands. -/
theorem exists_eq_ofMono_of_bicone {n : ℕ} {T : Fin n → C} {b : Bicone T} [∀ i, Simple (T i)]
    (hb : b.IsBilimit) (e : 𝟙_ C ≅ b.pt) [∀ i, Mono (b.ι i ≫ e.inv)] (s : UnitFactor C) :
    ∃ i : Fin n, s = ofMono (b.ι i ≫ e.inv) := by
  have := s.simple
  have h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt) :=
    ⟨n, T, b, inferInstance, ⟨hb⟩, ⟨e⟩⟩
  have hi : ∃ i, s.subobject.arrow ≫ e.hom ≫ b.π i ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply s.arrow_ne_zero
    have h0 : s.subobject.arrow ≫ e.hom = 0 := hb.isLimit.hom_ext fun ⟨j⟩ => by simpa using hall j
    rw [← cancel_mono e.hom, h0, zero_comp]
  obtain ⟨i, hi⟩ := hi
  have := isIso_of_hom_simple hi
  exact ⟨i, eq_of_iso h (asIso (s.subobject.arrow ≫ e.hom ≫ b.π i) ≪≫
    (ofMonoIso (b.ι i ≫ e.inv)).symm)⟩

omit [HasKernels C] [MonoidalPreadditive C] in
/-- The factors of distinct summands of a decomposition of the unit object into simple objects
are distinct. -/
theorem ofMono_injective_of_bicone {n : ℕ} {T : Fin n → C} (b : Bicone T) [∀ i, Simple (T i)]
    (e : 𝟙_ C ≅ b.pt) [∀ i, Mono (b.ι i ≫ e.inv)] :
    Function.Injective fun i : Fin n => ofMono (b.ι i ≫ e.inv) := by
  intro i j hij
  by_contra hne
  have hmk : Subobject.mk (b.ι i ≫ e.inv) = Subobject.mk (b.ι j ≫ e.inv) :=
    congrArg UnitFactor.subobject hij
  have hcomp := Subobject.ofMkLEMk_comp hmk.le
  have h0 : 𝟙 (T i) = 0 := by
    have h1 : (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i = 𝟙 (T i) := by simp
    have h2 : (b.ι j ≫ e.inv) ≫ e.hom ≫ b.π i = 0 := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, b.ι_π, dif_neg (Ne.symm hne)]
    rw [← h1, ← hcomp, Category.assoc, h2, comp_zero]
  exact id_nonzero (T i) h0

omit [MonoidalPreadditive C] in
/-- The summands of a decomposition of the unit object into simple objects correspond
bijectively to the factors. -/
theorem bijective_ofMono_of_bicone {n : ℕ} {T : Fin n → C} {b : Bicone T} [∀ i, Simple (T i)]
    (hb : b.IsBilimit) (e : 𝟙_ C ≅ b.pt) [∀ i, Mono (b.ι i ≫ e.inv)] :
    Function.Bijective fun i : Fin n => ofMono (b.ι i ≫ e.inv) :=
  ⟨ofMono_injective_of_bicone b e, fun s =>
    (exists_eq_ofMono_of_bicone hb e s).imp fun _ h => h.symm⟩

omit [MonoidalPreadditive C] in
/-- When the unit object is a direct sum of finitely many simple objects, there are finitely
many factors. -/
theorem finite
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt)) :
    Finite (UnitFactor C) := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := h
  have hm : ∀ i, Mono (b.ι i ≫ e.inv) := fun i =>
    (SplitMono.mk (e.hom ≫ b.π i) (by simp)).mono
  refine Finite.of_surjective (fun i : Fin n => ofMono (b.ι i ≫ e.inv)) fun s => ?_
  obtain ⟨i, hi⟩ := exists_eq_ofMono_of_bicone hb e s
  exact ⟨i, hi.symm⟩

omit [MonoidalPreadditive C] in
/-- When the unit object is a direct sum of finitely many simple objects, it is the direct sum
of its factors: there are finitely many factors, and any retractions `π s` of their inclusions
`ι s`, which vanish on the other factors, satisfy `∑ s, π s ≫ ι s = 𝟙`. -/
theorem finsum_comp_arrow_eq_id
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (π : ∀ s : UnitFactor C, 𝟙_ C ⟶ (s.subobject : C))
    (hπ : ∀ s, s.subobject.arrow ≫ π s = 𝟙 _) :
    ∑ᶠ s, π s ≫ s.subobject.arrow = 𝟙 (𝟙_ C) := by
  have := finite h
  have := Fintype.ofFinite (UnitFactor C)
  rw [finsum_eq_sum_of_fintype]
  have hs : ∀ s : UnitFactor C,
      s.subobject.arrow ≫ ∑ s', π s' ≫ s'.subobject.arrow = s.subobject.arrow := fun s => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single s]
    · rw [← Category.assoc, hπ, Category.id_comp]
    · intro s' _ hs'
      rw [← Category.assoc, arrow_comp_eq_zero_of_ne h (Ne.symm hs'), zero_comp]
    · intro hs'
      exact absurd (Finset.mem_univ s) hs'
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := h
  have key : e.inv ≫ ∑ s, π s ≫ s.subobject.arrow = e.inv ≫ 𝟙 (𝟙_ C) := by
    refine hb.isColimit.hom_ext fun ⟨i⟩ => ?_
    have hm : Mono (b.ι i ≫ e.inv) := (SplitMono.mk (e.hom ≫ b.π i) (by simp)).mono
    have hf : b.ι i ≫ e.inv = (ofMonoIso (b.ι i ≫ e.inv)).inv ≫
        (ofMono (b.ι i ≫ e.inv)).subobject.arrow := by
      rw [← ofMonoIso_hom_comp, Iso.inv_hom_id_assoc]
    change b.ι i ≫ e.inv ≫ ∑ s, π s ≫ s.subobject.arrow = b.ι i ≫ e.inv ≫ 𝟙 (𝟙_ C)
    rw [Category.comp_id, ← Category.assoc (b.ι i), hf, Category.assoc, hs]
  exact (cancel_epi e.inv).1 key

end UnitFactor

end TensorCat
