import Canon.Lemmas.CategoryTheory.KaroubiMonoidal
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.Orbit.Monoidal
import Canon.Lemmas.TensorCat.ScalarAction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The idempotent-completed orbit category of a boson

Let `b` be a boson of a braided linear monoidal category `C`, with object `Z`.  It gives a central
involution of the category `Action C ℤˣ` of objects with an action of `ℤˣ`, and this file studies
the functors from `C` to the idempotent completion of its orbit category that let `ℤˣ` act on an
object through a character.

## Main definitions and results

* `TensorCat.Boson.img`: the functor, for a character `χ`; it is additive.
* `TensorCat.Boson.imgTensorIso`, `TensorCat.Boson.imgUnitIso`: the images of tensor products
  and of the unit object are the tensor products of the images and the unit object, with the
  characters multiplied.
* `TensorCat.Boson.id_unit_ne_zero`, `TensorCat.Boson.exists_smul_of_end_unit`: the unit object
  of the idempotent completion is not zero when that of `C` is not, and its endomorphisms are
  scalars when `C` is a fusion category without nonzero morphisms from the unit object to `Z`.
* `TensorCat.Boson.finite_idempotents_img`: the image of a simple object of a fusion category
  over an algebraically closed field has finitely many idempotent endomorphisms, because its
  endomorphisms are pairs of morphisms `S ⟶ S` and `S ⟶ S ⊗ Z` between simple objects.
* `Algebra.finite_isIdempotentElem_of_finrank_le_two`: an algebra of dimension at most two over
  a field has finitely many idempotents.
-/

open CategoryTheory MonoidalCategory

universe w v u

attribute [local instance] CategoryTheory.Idempotents.Karoubi.monoidalCategoryStruct
  CategoryTheory.Idempotents.Karoubi.monoidalCategory

/-- An algebra over a field that embeds linearly into a space of dimension at most two has
finitely many idempotents: if `e` is one of them other than `0` and `1`, the idempotents are
`0`, `1`, `e` and `1 - e`. -/
theorem Algebra.finite_isIdempotentElem_of_finrank_le_two {k A V : Type*} [Field k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] [Module.Finite k V] (φ : A →ₗ[k] V)
    (hφ : Function.Injective φ) (hV : Module.finrank k V ≤ 2) :
    {e : A | IsIdempotentElem e}.Finite := by
  classical
  -- any three elements are linearly dependent
  have hdep : ∀ x y z : A, ∃ a b c : k, ¬(a = 0 ∧ b = 0 ∧ c = 0) ∧
      a • x + b • y + c • z = 0 := by
    intro x y z
    have hnot : ¬LinearIndependent k ![φ x, φ y, φ z] := fun hli => by
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_fin] at this
      omega
    rw [Fintype.not_linearIndependent_iff] at hnot
    obtain ⟨g, hg, i, hi⟩ := hnot
    refine ⟨g 0, g 1, g 2, fun h => hi ?_, hφ ?_⟩
    · fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    · rw [Fin.sum_univ_three] at hg
      simpa using hg
  by_cases hex : ∃ e : A, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1
  · obtain ⟨e, he, he0, he1⟩ := hex
    -- `1` and `e` are linearly independent
    have hind : ∀ a b : k, a • (1 : A) + b • e = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have h1 : (a + b) • e = 0 := by
        have := congrArg (· * e) hab
        simp only [add_mul, smul_mul_assoc, one_mul, he.eq, zero_mul] at this
        rw [add_smul]
        exact this
      have hab0 : a + b = 0 := by
        by_contra h
        exact he0 ((smul_eq_zero.1 h1).resolve_left h)
      have hb : b = -a := by linear_combination hab0
      subst hb
      have h2 : a • ((1 : A) - e) = 0 := by
        rw [smul_sub, sub_eq_add_neg, ← neg_smul]
        exact hab
      have ha : a = 0 := by
        by_contra h
        exact he1 (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left h)).symm
      exact ⟨ha, by rw [ha, neg_zero]⟩
    refine Set.Finite.subset (Set.toFinite {0, 1, e, 1 - e}) ?_
    intro x hx
    obtain ⟨a, b, c, hne, habc⟩ := hdep 1 e x
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at habc
      obtain ⟨rfl, rfl⟩ := hind a b habc
      exact hne ⟨rfl, rfl, rfl⟩
    obtain ⟨α, β, rfl⟩ : ∃ α β : k, x = α • (1 : A) + β • e := by
      refine ⟨-a / c, -b / c, ?_⟩
      have h3 : c • x = -(a • (1 : A) + b • e) := eq_neg_of_add_eq_zero_right habc
      have h4 : x = c⁻¹ • c • x := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h4, h3, smul_neg, smul_add, smul_smul, smul_smul, neg_add, ← neg_smul, ← neg_smul]
      congr 2 <;> field_simp
    have hexp : (α • (1 : A) + β • e) * (α • (1 : A) + β • e) =
        (α * α) • (1 : A) + (2 * α * β + β * β) • e := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he.eq]
      module
    have h3 : (α * α - α) • (1 : A) + (2 * α * β + β * β - β) • e = 0 := by
      have h := sub_eq_zero.2 (hexp.symm.trans hx.eq)
      rw [← h]
      module
    obtain ⟨h4, h5⟩ := hind _ _ h3
    have hα : α = 0 ∨ α = 1 := by
      have h : α * (α - 1) = 0 := by linear_combination h4
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    have hβ : β = 0 ∨ β = 1 - 2 * α := by
      have h : β * (β - (1 - 2 * α)) = 0 := by linear_combination h5
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inl (by simp))
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [Set.mem_singleton_iff]
      module
  · refine Set.Finite.subset (Set.toFinite {0, 1}) fun x hx => ?_
    by_contra hx01
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx01
    exact hex ⟨x, hx, hx01.1, hx01.2⟩

namespace TensorCat

open CategoryTheory.Idempotents

attribute [local instance] CategoryTheory.Idempotents.Karoubi.linear

section Img

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The functor from `C` to the idempotent completion of the orbit category of the central
involution of a boson: an object goes to itself with `ℤˣ` acting through the character `χ`. -/
def Boson.img (b : Boson C) (χ : ℤˣ →* k) : C ⥤ Karoubi (Orbit b.involution) :=
  scalarActionFunctor χ ⋙ Orbit.functor b.involution ⋙ toKaroubi (Orbit b.involution)

/-- The functor to the idempotent-completed orbit category is additive. -/
instance Boson.img_additive (b : Boson C) (χ : ℤˣ →* k) : (b.img χ).Additive :=
  inferInstanceAs
    (scalarActionFunctor χ ⋙ Orbit.functor b.involution ⋙ toKaroubi (Orbit b.involution)).Additive

/-- The tensor product of the images of two objects is the image of their tensor product, with
the product character. -/
def Boson.imgTensorIso (b : Boson C) (χ χ' : ℤˣ →* k) (V W : C) :
    (b.img χ).obj V ⊗ (b.img χ').obj W ≅ (b.img (χ * χ')).obj (V ⊗ W) :=
  Functor.Monoidal.μIso (toKaroubi (Orbit b.involution)) (Orbit.of (scalarAction χ V))
      (Orbit.of (scalarAction χ' W)) ≪≫
    (toKaroubi (Orbit b.involution)).mapIso (Orbit.incIso (Action.mkIso (Iso.refl _) fun g => by
      have h := IsScalarAction.tensor (isScalarAction_scalarAction χ V)
        (isScalarAction_scalarAction χ' W) g
      rw [h]
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The unit object is the image of the unit object with the trivial character. -/
def Boson.imgUnitIso (b : Boson C) :
    𝟙_ (Karoubi (Orbit b.involution)) ≅ (b.img (1 : ℤˣ →* k)).obj (𝟙_ C) :=
  (toKaroubi (Orbit b.involution)).mapIso (Orbit.incIso (Action.mkIso (Iso.refl _) fun g => by
    have h := isScalarAction_unit (k := k) (C := C) g
    rw [h]
    exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- If the unit object of `C` is not zero, neither is the unit object of the idempotent-completed
orbit category. -/
theorem Boson.id_unit_ne_zero (b : Boson C) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    𝟙 (𝟙_ (Karoubi (Orbit b.involution))) ≠ 0 := fun h =>
  h1 (congrArg (fun f : 𝟙_ (Karoubi (Orbit b.involution)) ⟶ 𝟙_ _ => f.f.f₀.hom) h)

variable [IsAlgClosed k] [IsFusion k C]

omit [IsAlgClosed k] in
/-- If there is no nonzero morphism from the unit object to the boson, the unit object of the
idempotent-completed orbit category has only scalar endomorphisms. -/
theorem Boson.exists_smul_of_end_unit (b : Boson C) (hb : ∀ f : 𝟙_ C ⟶ b.Z, f = 0)
    (f : 𝟙_ (Karoubi (Orbit b.involution)) ⟶ 𝟙_ (Karoubi (Orbit b.involution))) :
    ∃ c : k, f = c • 𝟙 (𝟙_ (Karoubi (Orbit b.involution))) := by
  obtain ⟨c, hc⟩ := (IsFusion.unit_end (k := k) (C := C)).2 f.f.f₀.hom
  let g : 𝟙_ C ⟶ 𝟙_ C ⊗ b.Z := f.f.f₁.hom
  have hg : g = 0 :=
    (cancel_mono (λ_ b.Z).hom).1 ((hb (g ≫ (λ_ b.Z).hom)).trans Limits.zero_comp.symm)
  refine ⟨c, Karoubi.Hom.ext (Orbit.hom_ext (Action.Hom.ext ?_) (Action.Hom.ext ?_))⟩
  · exact hc.symm
  · exact hg.trans (smul_zero c).symm

/-- The image of a simple object has finitely many idempotent endomorphisms. -/
theorem Boson.finite_idempotents_img (b : Boson C) (χ : ℤˣ →* k) (S : C)
    [Simple S] : {e : (b.img χ).obj S ⟶ (b.img χ).obj S | e ≫ e = e}.Finite := by
  have hker : Limits.HasKernels C := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    infer_instance
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hZ : IsInvertible b.Z := (exists_exactPairing_isIso_iff b.Z).2 ⟨b.Z, ⟨b.ι⟩, ⟨b.ι⟩⟩
  have hSZ : Simple (S ⊗ b.Z) := hZ.simple_tensor_right k S
  let φ : ((b.img χ).obj S ⟶ (b.img χ).obj S) →ₗ[k] (S ⟶ S) × (S ⟶ S ⊗ b.Z) :=
    { toFun := fun f => (f.f.f₀.hom, f.f.f₁.hom)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hφ : Function.Injective φ := fun f g h =>
    Karoubi.Hom.ext (Orbit.hom_ext (Action.Hom.ext (congrArg Prod.fst h))
      (Action.Hom.ext (congrArg Prod.snd h)))
  have hV : Module.finrank k ((S ⟶ S) × (S ⟶ S ⊗ b.Z)) ≤ 2 := by
    rw [Module.finrank_prod, finrank_endomorphism_simple_eq_one k S]
    have := finrank_hom_simple_simple_le_one k S (S ⊗ b.Z)
    omega
  exact Algebra.finite_isIdempotentElem_of_finrank_le_two
    (A := End ((b.img χ).obj S)) φ hφ hV

end Img

end TensorCat
