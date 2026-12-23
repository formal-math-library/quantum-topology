import Canon.Lemmas.SatakeTheory.Existence.Strata.ExactFunctor
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Data.Fintype.Order

/-!
# Nilpotent classes of morphisms

A class of morphisms is nilpotent when, for some `n`, every composite of `n` morphisms of the class
is zero.  Let the morphisms that an exact functor `F` on a triangulated category sends to zero be
nilpotent.  Then a triangulated property closed under direct summands holds for all objects as soon
as every object `A` has a morphism `η` to one with the property such that `F η` is a monomorphism.

See more: Mathew, *The Galois group of a stable homotopy theory*, Section 3.3.

## Main definitions and results

* `SatakeTheory.IsNilpotentClass`: nilpotent classes of morphisms.
* `SatakeTheory.IsNilpotentClass.of_pair`: classes seen by two functors.
* `SatakeTheory.IsNilpotentClass.prop`: properties of objects.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory

section

variable {C : Type u₁} [Category.{v₁} C]

/-- The morphisms that begin with `n` morphisms of a class. -/
def classPower (K : MorphismProperty C) : ℕ → MorphismProperty C
  | 0 => ⊤
  | n + 1 => fun A B f => ∃ (M : C) (g : A ⟶ M) (h : M ⟶ B), K g ∧ classPower K n h ∧ g ≫ h = f

/-- A morphism that begins with `m + n` morphisms of a class begins with `m`, then `n` of them. -/
theorem exists_of_classPower_add {K : MorphismProperty C} {m n : ℕ} {A B : C} {f : A ⟶ B}
    (hf : classPower K (m + n) f) : ∃ (M : C) (g : A ⟶ M) (h : M ⟶ B),
      classPower K m g ∧ classPower K n h ∧ g ≫ h = f := by
  induction m generalizing A with
  | zero => exact ⟨A, 𝟙 A, f, trivial, by rwa [Nat.zero_add] at hf, Category.id_comp f⟩
  | succ m ih =>
    rw [Nat.add_right_comm] at hf
    obtain ⟨M, g, h, hg, hh, rfl⟩ := hf
    obtain ⟨M', g', h', hg', hh', rfl⟩ := ih hh
    exact ⟨M', g ≫ g', h', ⟨M, g, g', hg, hg', rfl⟩, hh', Category.assoc _ _ _⟩

/-- Functors that map one class to another map its powers to those of the other. -/
theorem classPower_map {K : MorphismProperty C} {D : Type u₂} [Category.{v₂} D]
    {K' : MorphismProperty D} {F : C ⥤ D} (h : K ≤ K'.inverseImage F) {n : ℕ} {A B : C} {f : A ⟶ B}
    (hf : classPower K n f) : classPower K' n (F.map f) := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih =>
    obtain ⟨M, g, g', hg, hg', rfl⟩ := hf
    exact ⟨_, _, _, h g hg, ih hg', (F.map_comp g g').symm⟩

variable [HasZeroMorphisms C]

/-- A class of morphisms is *nilpotent* when all composites of `n` of its morphisms are zero, for
some `n`. -/
def IsNilpotentClass (K : MorphismProperty C) : Prop :=
  ∃ n, ∀ ⦃A B : C⦄ (f : A ⟶ B), classPower K n f → f = 0

namespace IsNilpotentClass

/-- A smaller class is nilpotent. -/
theorem mono {K K' : MorphismProperty C} (h : IsNilpotentClass K') (hK : K ≤ K') :
    IsNilpotentClass K :=
  let ⟨n, hn⟩ := h
  ⟨n, fun _ _ _ hf => hn _ (classPower_map (F := 𝟭 C) hK hf)⟩

/-- A class of zero morphisms is nilpotent. -/
theorem of_eq_zero {K : MorphismProperty C} (h : ∀ ⦃A B : C⦄ (f : A ⟶ B), K f → f = 0) :
    IsNilpotentClass K :=
  ⟨1, fun A B f ⟨M, g, g', hg, _, hf⟩ => by rw [← hf, h g hg, zero_comp]⟩

/-- **A class seen by two functors**, such that composites vanish when the first functor sends the
first factor and the second one the second factor to zero. -/
theorem of_pair {K : MorphismProperty C} {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
    {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E] {F : C ⥤ D} {G : C ⥤ E}
    {K₁ : MorphismProperty D} {K₂ : MorphismProperty E} (h₁ : IsNilpotentClass K₁)
    (h₂ : IsNilpotentClass K₂) (hF : K ≤ K₁.inverseImage F) (hG : K ≤ K₂.inverseImage G)
    (h : ∀ ⦃A B M : C⦄ (f : A ⟶ B) (g : B ⟶ M), F.map f = 0 → G.map g = 0 → f ≫ g = 0) :
    IsNilpotentClass K := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  refine ⟨m + n, fun A B f hf => ?_⟩
  obtain ⟨M, g, g', hg, hg', rfl⟩ := exists_of_classPower_add hf
  exact h g g' (hm _ (classPower_map hF hg)) (hn _ (classPower_map hG hg'))

/-- A class seen by finitely many functors that are jointly faithful at zero. -/
theorem of_forall {I : Type*} [Finite I] {D : I → Type u₂} [∀ i, Category.{v₂} (D i)]
    [∀ i, HasZeroMorphisms (D i)] {K : MorphismProperty C} {K' : ∀ i, MorphismProperty (D i)}
    {F : ∀ i, C ⥤ D i} (h : ∀ i, IsNilpotentClass (K' i)) (hF : ∀ i, K ≤ (K' i).inverseImage (F i))
    (h0 : ∀ ⦃A B : C⦄ (f : A ⟶ B), (∀ i, (F i).map f = 0) → f = 0) : IsNilpotentClass K := by
  choose n hn using h
  obtain ⟨m, hm⟩ := Finite.exists_le n
  refine ⟨m, fun A B f hf => h0 f fun i => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (hm i)
  obtain ⟨M, g, g', hg, -, rfl⟩ := exists_of_classPower_add hf
  rw [(F i).map_comp, hn i _ (classPower_map (hF i) hg), zero_comp]

end IsNilpotentClass

end

/-- A morphism that a localisation sends to zero factors through an object that it sends to
zero. -/
theorem IsExactFunctor.exists_factor {C : Type u₁} [Category.{v₁} C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {F : C ⥤ D} (hF : IsExactFunctor F)
    {G : D ⥤ C} (adj : F ⊣ G) [IsIso adj.counit] {A B : C} {f : A ⟶ B} (hf : F.map f = 0) :
    ∃ (M : C) (g : A ⟶ M) (h : M ⟶ B), IsZero (F.obj M) ∧ g ≫ h = f := by
  have := adj.isRightAdjoint
  have : G.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isRightAdjoint G
  obtain ⟨M, h, δ, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app B)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT f (by
    change f ≫ adj.unit.app B = 0
    rw [← adj.unit_naturality, hf, G.map_zero, comp_zero])
  obtain ⟨ε, hε⟩ := hF _ hT
  have hB : IsIso (F.map (adj.unit.app B)) :=
    isIso_of_comp_hom_eq_id _ (adj.left_triangle_components B)
  exact ⟨M, g, h, (Triangle.isZero₁_iff_isIso₂ _ hε).2 hB, hg.symm⟩

/-- The morphisms that a functor sends to zero. -/
def kernelClass {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasZeroMorphisms D] (F : C ⥤ D) : MorphismProperty C :=
  fun _ _ f => F.map f = 0

namespace IsNilpotentClass

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] {F : C ⥤ D}

/-- **Triangulated properties hold for all objects** when each one has a morphism, to an object with
the property, that becomes a monomorphism under a functor with nilpotent kernel. -/
theorem prop (hF : IsNilpotentClass (kernelClass F))
    (h0 : ∀ A B : C, F.map (0 : A ⟶ B) = 0) (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsStableUnderRetracts]
    (h : ∀ A : C, ∃ (B : C) (η : A ⟶ B), P B ∧ Mono (F.map η)) (A : C) : P A := by
  have key (n : ℕ) : ∃ (A' : C) (f : A' ⟶ A), P.trW f ∧ classPower (kernelClass F) n f := by
    induction n with
    | zero => exact ⟨A, 𝟙 A, P.trW_of_isIso _, trivial⟩
    | succ n ih =>
      obtain ⟨A', f, hf, hn⟩ := ih
      obtain ⟨B, η, hB, hη⟩ := h A'
      obtain ⟨A'', g, δ, hT⟩ := distinguished_cocone_triangle₁ η
      refine ⟨A'', g ≫ f, P.trW.comp_mem _ _ (ObjectProperty.trW.mk _ hT hB) hf, _, g, f, ?_, hn,
        rfl⟩
      change F.map g = 0
      rw [← cancel_mono (F.map η), ← F.map_comp, zero_comp]
      exact (congrArg F.map (comp_distTriang_mor_zero₁₂ _ hT)).trans (h0 _ _)
  obtain ⟨n, hn⟩ := hF
  obtain ⟨A', f, ⟨B, g, δ, hT, hB⟩, hf⟩ := key n
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 A) (by
    change f ≫ 𝟙 A = 0
    rw [hn f hf, zero_comp])
  exact P.prop_of_retract ⟨g, r, hr.symm⟩ hB

end IsNilpotentClass

end SatakeTheory
