/-
Finite semisimple linear categories are direct sums of module categories of division algebras.
-/
import Canon.Lemmas.CategoryTheory.Linear.DivisionSemisimpleFinite
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Semisimple linear categories by simple objects and by division algebras

A linear category is semisimple in the sense of `CategoryTheory.Linear.IsSemisimple` when it is a
direct sum of the categories of finite-dimensional right modules over finitely many division
algebras.  In terms of simple objects: it is finite semisimple
(`CategoryTheory.Linear.IsFiniteSemisimple`), and for an abelian category this says that every
object is a direct sum of finitely many simple ones (`TensorCat.IsSemisimple`), with
finite-dimensional spaces of morphisms and finitely many simple objects.  The division algebras are
those of the endomorphisms of the simple objects, and an object goes to the modules of the morphisms
from them.

## Main results

* `SharedLemmasB.DivisionBlocks.isSemisimple_iff_isFiniteSemisimple`: the equivalence of the notions.
* `SharedLemmasB.DivisionBlocks.isSemisimple_iff_of_abelian`: the form for abelian categories.
-/

open CategoryTheory Limits MulOpposite
open scoped ModuleCat

universe w v u

noncomputable section

namespace SharedLemmasB.DivisionBlocks

section Schur

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsPresemisimple C]

/-- **Schur's lemma**: a nonzero morphism between simple objects is an isomorphism. -/
theorem isIso_of_ne_zero {S T : C} [Simple S] [Simple T] {f : S ⟶ T} (hf : f ≠ 0) : IsIso f := by
  have : Mono f := by
    refine Preadditive.mono_of_cancel_zero f fun {X} g hg => ?_
    obtain ⟨n, R, b, hR, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    rw [← cancel_epi e.hom, comp_zero]
    refine hb.isColimit.hom_ext fun ⟨j⟩ => ?_
    have := hR j
    by_contra h
    refine IsPresemisimple.comp_ne_zero (f := b.ι j ≫ e.hom ≫ g) (g := f) ?_ hf ?_
    · simpa using h
    · simp [hg]
  exact isIso_of_mono_of_nonzero hf

/-- The endomorphisms of a simple object form a division ring. -/
@[reducible] def divisionRingEnd (S : C) [Simple S] : DivisionRing (End S) :=
  have : Nontrivial (End S) := ⟨𝟙 S, 0, id_nonzero S⟩
  DivisionRing.ofIsUnitOrEqZero fun f => by
    by_cases h : f = 0
    · exact .inr h
    · have := isIso_of_ne_zero h
      exact .inl ((isUnit_iff_isIso f).2 this)

end Schur

section Functor

variable (k : Type w) [Field k] {C : Type u} [Category.{w} C] [Preadditive C] [Linear k C]

/-- The scalars act on the morphisms out of an object through its endomorphisms. -/
def toBlock (S X : C) : (S ⟶ X) →ₗ[k] (preadditiveCoyonedaObj S).obj X where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' c f := by
    change c • f = (c • 𝟙 S) ≫ f
    rw [Linear.smul_comp, Category.id_comp]

/-- The functor that an object represents, with values in the right modules over the endomorphisms
of the object. -/
def blockFunctor (S : C) (hS : ∀ X : C, Module.Finite k (S ⟶ X)) :
    C ⥤ FinDimRightModuleCat k (End S) :=
  ObjectProperty.lift _ (preadditiveCoyonedaObj S) fun X =>
    have := hS X
    Module.Finite.of_surjective (toBlock k S X) fun f => ⟨f, rfl⟩

instance additive_blockFunctor (S : C) (hS : ∀ X : C, Module.Finite k (S ⟶ X)) :
    (blockFunctor k S hS).Additive where
  map_add := by
    intros
    apply ObjectProperty.hom_ext
    exact (preadditiveCoyonedaObj S).map_add

instance linear_blockFunctor (S : C) (hS : ∀ X : C, Module.Finite k (S ⟶ X)) :
    (blockFunctor k S hS).Linear k where
  map_smul {X Y} f c := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (a : S ⟶ X) => ?_
    exact (Linear.comp_smul (f := a) (r := c) (g := f)).trans ((toBlock k S Y).map_smul c (a ≫ f))

end Functor

section Equivalence

variable {k : Type w} [Field k] {C : Type u} [Category.{w} C] [Preadditive C] [Linear k C]
  [IsPresemisimple C] {n : ℕ} {S : Fin n → C} [∀ i, Simple (S i)]

omit [∀ i, Simple (S i)] in
/-- Morphisms from simple representatives separate the morphisms of a semisimple category. -/
theorem eq_of_comp_eq (hS : ∀ T : C, Simple T → ∃ i, Nonempty (T ≅ S i)) {X Y : C} {f g : X ⟶ Y}
    (h : ∀ i (a : S i ⟶ X), a ≫ f = a ≫ g) : f = g := by
  obtain ⟨m, R, b, hR, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  rw [← cancel_epi e.hom]
  refine hb.isColimit.hom_ext fun ⟨j⟩ => ?_
  obtain ⟨i, ⟨u⟩⟩ := hS (R j) (hR j)
  have := h i (u.inv ≫ b.ι j ≫ e.hom)
  simpa using this

/-- There is no nonzero morphism between different representatives. -/
theorem eq_zero_of_ne (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j) {i j : Fin n} (hij : i ≠ j)
    (f : S i ⟶ S j) : f = 0 := by
  by_contra h
  have := isIso_of_ne_zero h
  exact hij (hinj i j ⟨asIso f⟩)

/-- Every family of linear maps between the spaces of morphisms comes from a morphism. -/
theorem exists_comp_eq (hS : ∀ T : C, Simple T → ∃ i, Nonempty (T ≅ S i))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j) {X Y : C}
    (φ : ∀ i, (S i ⟶ X) →+ (S i ⟶ Y))
    (hφ : ∀ i (c : S i ⟶ S i) (a : S i ⟶ X), φ i (c ≫ a) = c ≫ φ i a) :
    ∃ f : X ⟶ Y, ∀ i (a : S i ⟶ X), a ≫ f = φ i a := by
  have key (i j) (c : S i ⟶ S j) (a : S j ⟶ X) : φ i (c ≫ a) = c ≫ φ j a := by
    by_cases hij : i = j
    · subst hij
      exact hφ i c a
    · rw [eq_zero_of_ne hinj hij c, zero_comp, zero_comp, map_zero]
  obtain ⟨m, R, b, hR, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  choose i u using fun j => hS (R j) (hR j)
  let u (j) := (u j).some
  refine ⟨∑ j, e.inv ≫ b.π j ≫ (u j).hom ≫ φ (i j) ((u j).inv ≫ b.ι j ≫ e.hom), fun l a => ?_⟩
  have h1 : a = ∑ j, (a ≫ e.inv ≫ b.π j ≫ (u j).hom) ≫ (u j).inv ≫ b.ι j ≫ e.hom := by
    have h2 := congrArg (fun t => a ≫ e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h2.symm
  conv_rhs => rw [h1, map_sum]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [key]
  simp

variable [HasFiniteBiproducts C]

/-- A morphism from a representative to a direct sum of representatives only sees the summands that
are this representative. -/
theorem sum_comp_ι_eq (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j) (m : Fin n → ℕ) (i : Fin n)
    (g : S i ⟶ ⨁ fun p : Σ i, Fin (m i) => S p.1) :
    ∑ s, (g ≫ biproduct.π _ ⟨i, s⟩) ≫ biproduct.ι (fun p : Σ i, Fin (m i) => S p.1) ⟨i, s⟩ = g := by
  refine biproduct.hom_ext _ _ fun ⟨j, t⟩ => ?_
  rw [Preadditive.sum_comp]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs
      rw [Category.assoc, biproduct.ι_π_ne _ (by simpa using hs), comp_zero]
    · simp
  · rw [eq_zero_of_ne hinj hij (g ≫ _)]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Category.assoc, biproduct.ι_π_ne _ (by simp [hij]), comp_zero]

/-- The morphisms from a representative to a direct sum of representatives are the families of
endomorphisms, one for each summand that is this representative. -/
def homEquiv (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j) (m : Fin n → ℕ) (i : Fin n) :
    (preadditiveCoyonedaObj (S i)).obj (⨁ fun p : Σ i, Fin (m i) => S p.1) ≃ₗ[(End (S i))ᵐᵒᵖ]
      (Fin (m i) → (End (S i))ᵐᵒᵖ) where
  toFun g t := op ((show S i ⟶ _ from g) ≫ biproduct.π (fun p : Σ i, Fin (m i) => S p.1) ⟨i, t⟩)
  map_add' f g := funext fun t => congrArg op (Preadditive.add_comp _ _ _ _ _ _)
  map_smul' c g := funext fun t => congrArg op (Category.assoc _ _ _)
  invFun v := (∑ t, (show S i ⟶ S i from unop (v t)) ≫
    biproduct.ι (fun p : Σ i, Fin (m i) => S p.1) ⟨i, t⟩ : S i ⟶ _)
  left_inv g := sum_comp_ι_eq hinj m i g
  right_inv v := by
    refine funext fun t => unop_injective ?_
    change (∑ t, (show S i ⟶ S i from unop (v t)) ≫
      biproduct.ι (fun p : Σ i, Fin (m i) => S p.1) ⟨i, t⟩) ≫ biproduct.π _ ⟨i, t⟩ = unop (v t)
    rw [Preadditive.sum_comp, Finset.sum_eq_single t]
    · simp
    · intro s _ hs
      rw [Category.assoc, biproduct.ι_π_ne _ (by simpa using hs), comp_zero]
    · simp

/-- Every family of finite-dimensional right modules over the endomorphism algebras comes from an
object. -/
theorem exists_obj_iso (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (M : ∀ i, FinDimRightModuleCat k (End (S i))) :
    ∃ X : C, ∀ i, Nonempty ((blockFunctor k (S i) (hfin (S i))).obj X ≅ M i) := by
  let d (i : Fin n) : DivisionRing (End (S i)) := divisionRingEnd (S i)
  have h (i : Fin n) : Module.Finite k (M i).obj := (M i).property
  have h' (i : Fin n) : Module.Finite (End (S i))ᵐᵒᵖ (M i).obj :=
    Module.Finite.of_restrictScalars_finite k _ _
  let β (i : Fin n) := Module.finBasis (End (S i))ᵐᵒᵖ (M i).obj
  let m (i : Fin n) := Module.finrank (End (S i))ᵐᵒᵖ (M i).obj
  exact ⟨⨁ fun p : Σ i, Fin (m i) => S p.1, fun i => ⟨ObjectProperty.isoMk _
    ((homEquiv hinj m i).trans (β i).equivFun.symm).toModuleIso⟩⟩

end Equivalence

/-- Finitely many simple objects, no two of them isomorphic, represent all simple objects. -/
theorem exists_representatives {C : Type u} [Category.{v} C] [Preadditive C]
    (h : ∃ s : Finset C, ∀ T : C, Simple T → ∃ S ∈ s, Nonempty (T ≅ S)) :
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      ∀ T : C, Simple T → ∃ i, Nonempty (T ≅ S i) := by
  let Q := {x : Quotient (isIsomorphicSetoid C) // Simple x.out}
  have : Finite Q := by
    obtain ⟨s, hs⟩ := h
    choose F hFs hF using fun x : Q => hs x.1.out x.2
    refine Finite.of_injective (fun x => (⟨F x, hFs x⟩ : s)) fun x y hxy => Subtype.ext ?_
    obtain ⟨ex⟩ := hF x
    obtain ⟨ey⟩ := hF y
    exact Quotient.out_equiv_out.1 ⟨ex ≪≫ eqToIso (congrArg Subtype.val hxy) ≪≫ ey.symm⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨n, fun i => (e.symm i).1.out, fun i => (e.symm i).2, fun i j hij =>
    e.symm.injective (Subtype.ext (Quotient.out_equiv_out.1 hij)), fun T hT => ?_⟩
  obtain ⟨u⟩ : Nonempty ((⟦T⟧ : Quotient (isIsomorphicSetoid C)).out ≅ T) :=
    Quotient.mk_out (s := isIsomorphicSetoid C) T
  let q : Q := ⟨⟦T⟧, Simple.of_iso u⟩
  exact ⟨e q, ⟨u.symm ≪≫ eqToIso (congrArg (fun x : Q => x.1.out) (e.symm_apply_apply q).symm)⟩⟩

/-- **A finite semisimple category is a direct sum of module categories of division algebras.** -/
theorem isSemisimple_of_isFiniteSemisimple (k : Type w) [Field k] {C : Type u} [Category.{w} C]
    [Preadditive C] [Linear k C] (h : Linear.IsFiniteSemisimple k C) : Linear.IsSemisimple k C := by
  have := h.1
  obtain ⟨n, S, hS, hinj, hsurj⟩ := exists_representatives h.2.2
  refine ⟨n, fun i => End (S i), fun i => divisionRingEnd (S i), fun i => inferInstance,
    fun i => h.2.1 _ _, fun i => blockFunctor k (S i) (h.2.1 (S i)), fun i => inferInstance,
    fun i => inferInstance, { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨fun M => ?_⟩ }⟩
  · intro X Y f g hfg
    refine eq_of_comp_eq hsurj fun i a => ?_
    exact congrArg (fun φ => φ.hom.hom a) (congrFun hfg i)
  · intro X Y φ
    obtain ⟨f, hf⟩ := exists_comp_eq hsurj hinj (X := X) (Y := Y)
      (fun i => (φ i).hom.hom.toAddMonoidHom) fun i c a => (φ i).hom.hom.map_smul (op c) a
    exact ⟨f, funext fun i => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (hf i)))⟩
  · obtain ⟨X, hX⟩ := exists_obj_iso hinj h.2.1 M
    exact ⟨X, ⟨Pi.isoMk fun i => (hX i).some⟩⟩

/-- **The two notions of a semisimple linear category**: a linear category is a direct sum of module
categories of finitely many division algebras exactly when it is finite semisimple. -/
theorem isSemisimple_iff_isFiniteSemisimple (k : Type w) [Field k] {C : Type u} [Category.{w} C]
    [Preadditive C] [Linear k C] : Linear.IsSemisimple k C ↔ Linear.IsFiniteSemisimple k C :=
  ⟨Linear.IsSemisimple.isFiniteSemisimple, isSemisimple_of_isFiniteSemisimple k⟩

/-- **For an abelian category** the semisimple linear categories are those in which every object is
a direct sum of finitely many simple objects, the spaces of morphisms are finite-dimensional and
there are only finitely many simple objects up to isomorphism. -/
theorem isSemisimple_iff_of_abelian (k : Type w) [Field k] {C : Type u} [Category.{w} C]
    [Abelian C] [Linear k C] : Linear.IsSemisimple k C ↔ TensorCat.IsSemisimple C ∧
      (∀ X Y : C, Module.Finite k (X ⟶ Y)) ∧
        ∃ s : Finset C, ∀ T : C, Simple T → ∃ S ∈ s, Nonempty (T ≅ S) := by
  rw [isSemisimple_iff_isFiniteSemisimple]
  refine and_congr_left fun _ => ⟨fun h => ⟨fun X => ?_⟩, fun h => ?_⟩
  · obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩
  · exact
      { isSemisimpleObject := fun X => by
          obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := h.isSemisimpleObject X
          exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩
        comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg => by
          have := isIso_of_hom_simple hf
          simpa using hg
        out := fun _ => Abelian.hasFiniteBiproducts.out _
        idempotents_split := IsIdempotentComplete.idempotents_split }

end SharedLemmasB.DivisionBlocks
