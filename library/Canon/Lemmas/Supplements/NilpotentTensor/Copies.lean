import Canon.Lemmas.Checks.SemisimpleObject
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Direct sums of copies of a simple object

In an abelian category the direct sums of copies of one simple object are closed under subobjects,
quotients and direct sums. If the unit object of a monoidal category is simple, then its direct sums
are closed under tensor products and duals too.

## Main results

* `Supplements.NilpotentSeries.exists_iso_copies_iff`: an object `X` is a direct sum of copies of
  a simple object `A` exactly when the identity of `X` is a sum of endomorphisms that factor through
  `A`.
* `Supplements.NilpotentSeries.exists_iso_copies_of_mono`,
  `Supplements.NilpotentSeries.exists_iso_copies_of_epi`: subobjects and quotients.
* `Supplements.NilpotentSeries.exists_iso_unit_copies_tensor`,
  `Supplements.NilpotentSeries.exists_iso_unit_copies_rightDual`,
  `Supplements.NilpotentSeries.exists_iso_unit_copies_leftDual`: tensor products and duals.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace Supplements.NilpotentSeries

attribute [local instance] Abelian.hasFiniteBiproducts

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A direct sum of copies of a simple object is a semisimple object. -/
theorem isSemisimpleObject_copies (A : C) [Simple A] (m : ℕ) :
    TensorCat.IsSemisimpleObject (⨁ fun _ : Fin m => A) :=
  .of_bicone ⟨m, fun _ => A, biproduct.bicone _, fun _ => inferInstance,
    ⟨biproduct.isBilimit _⟩, ⟨Iso.refl _⟩⟩

/-- A retract of a direct sum of copies of a simple object is a direct sum of copies of it. -/
theorem exists_iso_copies_of_retract {A : C} [Simple A] {X : C} {m : ℕ}
    (r : Retract X (⨁ fun _ : Fin m => A)) :
    ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => A) := by
  have hX : TensorCat.IsSemisimpleObject X := Checks.SemisimpleObject.isSemisimpleObject_iff.2
    ⟨.of_mono r.i (isSemisimpleObject_copies A m).hasFiniteLength, fun Y j _ => by
      obtain ⟨s, hs⟩ := (Checks.SemisimpleObject.isSplitMono (isSemisimpleObject_copies A m)
        (j ≫ r.i)).exists_splitMono
      exact ⟨⟨r.i ≫ s, by simpa using hs⟩⟩⟩
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hX
  refine ⟨n, ⟨e ≪≫ biproduct.uniqueUpToIso S hb ≪≫ biproduct.mapIso fun i => ?_⟩⟩
  have := hS i
  have h : ∃ j, b.ι i ≫ e.inv ≫ r.i ≫ biproduct.π (fun _ : Fin m => A) j ≠ 0 := by
    by_contra! h0
    refine id_nonzero (S i) ?_
    have h1 : b.ι i ≫ e.inv ≫ r.i = 0 := biproduct.hom_ext _ _ fun j => by simpa using h0 j
    calc 𝟙 (S i) = (b.ι i ≫ e.inv ≫ r.i) ≫ r.r ≫ e.hom ≫ b.π i := by simp
      _ = 0 := by rw [h1, zero_comp]
  have := isIso_of_hom_simple h.choose_spec
  exact asIso (b.ι i ≫ e.inv ≫ r.i ≫ biproduct.π (fun _ : Fin m => A) h.choose)

/-- An object `X` is a direct sum of copies of a simple object `A` exactly when the identity of `X`
is a finite sum of endomorphisms that factor through `A`. -/
theorem exists_iso_copies_iff {A : C} [Simple A] {X : C} :
    (∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => A)) ↔
      ∃ (ι : Type) (_ : Fintype ι) (p : ι → (X ⟶ A)) (q : ι → (A ⟶ X)), ∑ i, p i ≫ q i = 𝟙 X := by
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    refine ⟨Fin n, inferInstance, fun i => e.hom ≫ biproduct.π (fun _ : Fin n => A) i,
      fun i => biproduct.ι (fun _ : Fin n => A) i ≫ e.inv, ?_⟩
    have h := congrArg (fun t => e.hom ≫ t ≫ e.inv) (biproduct.total (f := fun _ : Fin n => A))
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp,
      e.hom_inv_id] at h
    simpa only [Category.assoc] using h
  · rintro ⟨ι, _, p, q, h⟩
    let σ := (Fintype.equivFin ι).symm
    refine exists_iso_copies_of_retract (m := Fintype.card ι)
      ⟨biproduct.lift fun i => p (σ i), biproduct.desc fun i => q (σ i), ?_⟩
    rw [biproduct.lift_desc, ← h]
    exact σ.sum_comp fun i => p i ≫ q i

/-- A subobject of a direct sum of copies of a simple object is a direct sum of copies of it. -/
theorem exists_iso_copies_of_mono {A : C} [Simple A] {X Y : C} (f : X ⟶ Y) [Mono f]
    (hY : ∃ n : ℕ, Nonempty (Y ≅ ⨁ fun _ : Fin n => A)) :
    ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => A) := by
  obtain ⟨m, ⟨e⟩⟩ := hY
  obtain ⟨s, hs⟩ := (Checks.SemisimpleObject.isSplitMono (isSemisimpleObject_copies A m)
    (f ≫ e.hom)).exists_splitMono
  exact exists_iso_copies_of_retract ⟨f ≫ e.hom, s, hs⟩

/-- A quotient of a direct sum of copies of a simple object is a direct sum of copies of it. -/
theorem exists_iso_copies_of_epi {A : C} [Simple A] {X Y : C} (f : X ⟶ Y) [Epi f]
    (hX : ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => A)) :
    ∃ n : ℕ, Nonempty (Y ≅ ⨁ fun _ : Fin n => A) := by
  obtain ⟨m, ⟨e⟩⟩ := hX
  let g := e.inv ≫ f
  obtain ⟨s, hs⟩ := (Checks.SemisimpleObject.isSplitMono (isSemisimpleObject_copies A m)
    (kernel.ι g)).exists_splitMono
  let sp : (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).Splitting :=
    ShortComplex.Splitting.ofExactOfRetraction _ (ShortComplex.exact_kernel g) s hs inferInstance
  exact exists_iso_copies_of_retract ⟨sp.s, g, sp.s_g⟩

/-- The direct sum of two direct sums of copies of a simple object is a direct sum of copies of
it. -/
theorem exists_iso_copies_biprod {A X Y : C} [Simple A]
    (hX : ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => A))
    (hY : ∃ n : ℕ, Nonempty (Y ≅ ⨁ fun _ : Fin n => A)) :
    ∃ n : ℕ, Nonempty (X ⊞ Y ≅ ⨁ fun _ : Fin n => A) := by
  obtain ⟨ι, _, p, q, h⟩ := exists_iso_copies_iff.1 hX
  obtain ⟨κ, _, p', q', h'⟩ := exists_iso_copies_iff.1 hY
  refine exists_iso_copies_iff.2 ⟨ι ⊕ κ, inferInstance,
    Sum.elim (fun i => biprod.fst ≫ p i) (fun j => biprod.snd ≫ p' j),
    Sum.elim (fun i => q i ≫ biprod.inl) (fun j => q' j ≫ biprod.inr), ?_⟩
  have h1 := congrArg (fun t => (biprod.fst : X ⊞ Y ⟶ X) ≫ t ≫ (biprod.inl : X ⟶ X ⊞ Y)) h
  have h2 := congrArg (fun t => (biprod.snd : X ⊞ Y ⟶ Y) ≫ t ≫ (biprod.inr : Y ⟶ X ⊞ Y)) h'
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp, Category.assoc] at h1 h2
  rw [Fintype.sum_sum_type, ← biprod.total, ← h1, ← h2]
  simp

end Abelian

section Monoidal

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [Simple (𝟙_ C)]

/-- The tensor product of two direct sums of copies of the unit object is a direct sum of copies of
the unit object. -/
theorem exists_iso_unit_copies_tensor {X Y : C}
    (hX : ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C))
    (hY : ∃ n : ℕ, Nonempty (Y ≅ ⨁ fun _ : Fin n => 𝟙_ C)) :
    ∃ n : ℕ, Nonempty (X ⊗ Y ≅ ⨁ fun _ : Fin n => 𝟙_ C) := by
  obtain ⟨ι, _, p, q, h⟩ := exists_iso_copies_iff.1 hX
  obtain ⟨κ, _, p', q', h'⟩ := exists_iso_copies_iff.1 hY
  refine exists_iso_copies_iff.2 ⟨ι × κ, inferInstance,
    fun a => (p a.1 ⊗ₘ p' a.2) ≫ (λ_ (𝟙_ C)).hom,
    fun a => (λ_ (𝟙_ C)).inv ≫ (q a.1 ⊗ₘ q' a.2), ?_⟩
  have h1 : 𝟙 (X ⊗ Y) = ((∑ i, p i ≫ q i) ▷ Y) ≫ (X ◁ ∑ j, p' j ≫ q' j) := by
    rw [h, h']
    simp
  rw [h1, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_def]

/-- A right dual of a direct sum of copies of the unit object is a direct sum of copies of the unit
object. -/
theorem exists_iso_unit_copies_rightDual {X Y : C} [ExactPairing X Y]
    (hX : ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C)) :
    ∃ n : ℕ, Nonempty (Y ≅ ⨁ fun _ : Fin n => 𝟙_ C) := by
  obtain ⟨ι, _, p, q, h⟩ := exists_iso_copies_iff.1 hX
  let _ : HasRightDual X := ⟨Y⟩
  refine exists_iso_copies_iff.2 ⟨ι, inferInstance, fun i => (q i)ᘁ, fun i => (p i)ᘁ, ?_⟩
  let D : (X ⟶ X) →+ (Y ⟶ Y) :=
    { toFun := fun f => fᘁ
      map_zero' := by simp [rightAdjointMate]
      map_add' := fun f g => by simp [rightAdjointMate] }
  have h1 : D (𝟙 X) = 𝟙 Y := rightAdjointMate_id
  rw [← h1, ← h, map_sum]
  exact Finset.sum_congr rfl fun i _ => comp_rightAdjointMate.symm

/-- A left dual of a direct sum of copies of the unit object is a direct sum of copies of the unit
object. -/
theorem exists_iso_unit_copies_leftDual {X Y : C} [ExactPairing X Y]
    (hY : ∃ n : ℕ, Nonempty (Y ≅ ⨁ fun _ : Fin n => 𝟙_ C)) :
    ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C) := by
  obtain ⟨ι, _, p, q, h⟩ := exists_iso_copies_iff.1 hY
  let _ : HasLeftDual Y := ⟨X⟩
  refine exists_iso_copies_iff.2 ⟨ι, inferInstance, fun i => ᘁ(q i), fun i => ᘁ(p i), ?_⟩
  let D : (Y ⟶ Y) →+ (X ⟶ X) :=
    { toFun := fun f => ᘁf
      map_zero' := by simp [leftAdjointMate]
      map_add' := fun f g => by simp [leftAdjointMate] }
  have h1 : D (𝟙 Y) = 𝟙 X := leftAdjointMate_id
  rw [← h1, ← h, map_sum]
  exact Finset.sum_congr rfl fun i _ => comp_leftAdjointMate.symm

end Monoidal

end Supplements.NilpotentSeries
