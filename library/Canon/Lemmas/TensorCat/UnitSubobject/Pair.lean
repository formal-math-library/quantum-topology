/-
Subobjects of the unit object of the category of pairs of objects of a monoidal category.
-/
import Canon.Lemmas.Matrix.KroneckerNondegenerate
import Canon.Lemmas.TensorCat.FamilyTwist
import Canon.Lemmas.TensorCat.PairCategory
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.TensorZero
import Canon.Lemmas.TensorCat.UnitSubobject
import Canon.TensorCat.Modular

/-!
# Simple subobjects of the unit object of a category of pairs

For a monoidal category `C`, the category `Discrete WalkingPair ⥤ C` of pairs of objects of
`C` is the direct sum of `C` with itself; its unit object is the pair `(𝟙, 𝟙)`.  A subobject
`S` of a pair is *at the index `j`* when its component at the other index is a zero object
and its inclusion is an isomorphism at `j`: for the unit pair these are `(𝟙, 0)` and
`(0, 𝟙)`.  This file proves, without reference to any notion built on subobjects of the unit
object:

* there is exactly one subobject at each index (`TensorCat.pairSubobject_exists_support`,
  `TensorCat.pairSubobject_eq_of_support`), and when the components of the pair are simple
  every subobject with simple underlying pair is at exactly one index
  (`TensorCat.pairSubobject_exists_support_of_simple`,
  `TensorCat.pairSubobject_support_unique`);
* a subobject of the unit pair at the index `j` preserves exactly the pairs whose component
  at the other index is zero (`TensorCat.pairUnitSubobject_nonempty_tensor_iso_iff`), and an
  endomorphism of the unit pair acts on it by the scalar of its component at `j`
  (`TensorCat.pairUnitSubobject_dite_choose_eq_endScalar`);
* the classes of simple pairs with a zero component at the other index correspond to the
  classes of simple objects of `C` (`TensorCat.pairClass_bijOn`);
* for the componentwise automorphism `TensorCat.familyTwist θ` of a family `θ`, sums over the
  classes preserved by the subobject at `j` and the matrix of the traces of double braidings
  are those of `C` with `θ j` (`TensorCat.pairUnitSubobject_finsum_mem_eq`,
  `TensorCat.pairUnitSubobject_nondegenerate_iff`);
* for a fusion category `C` whose category of pairs is a multifusion category, the category
  of pairs is modular factor by factor exactly when `C` is modular with each `θ j`
  (`TensorCat.pairUnitSubobject_forall_iff_isModular`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Pair

variable {C : Type u} [Category.{v} C]

/-- A property of the two indices holds for both when it holds for one of them and for the
other one. -/
theorem pair_forall_iff (j : WalkingPair) (p : WalkingPair → Prop) :
    (∀ l, p l) ↔ p j ∧ p (WalkingPair.swap j) := by
  constructor
  · exact fun h => ⟨h _, h _⟩
  · rintro ⟨h1, h2⟩ l
    cases j <;> cases l <;> assumption

/-- Two pairs are isomorphic exactly when their components are. -/
theorem pair_nonempty_iso_iff (F G : Discrete WalkingPair ⥤ C) :
    Nonempty (F ≅ G) ↔ ∀ l : WalkingPair, Nonempty (F.obj ⟨l⟩ ≅ G.obj ⟨l⟩) :=
  ⟨fun ⟨e⟩ l => ⟨e.app ⟨l⟩⟩, fun h => ⟨Discrete.natIso fun l => (h l.as).some⟩⟩

/-- Two morphisms of pairs are equal when their components at an index and at the other index
are equal. -/
theorem pair_hom_ext_at (j : WalkingPair) {F G : Discrete WalkingPair ⥤ C} {α β : F ⟶ G}
    (h1 : α.app ⟨j⟩ = β.app ⟨j⟩)
    (h2 : α.app ⟨WalkingPair.swap j⟩ = β.app ⟨WalkingPair.swap j⟩) : α = β := by
  cases j
  · exact pair_hom_ext h1 h2
  · exact pair_hom_ext h2 h1

variable [HasZeroMorphisms C]

/-- Every morphism between the components at an index of two pairs is the component of a
morphism of pairs. -/
theorem pair_exists_app_eq (j : WalkingPair) {F G : Discrete WalkingPair ⥤ C}
    (h : F.obj ⟨j⟩ ⟶ G.obj ⟨j⟩) : ∃ α : F ⟶ G, α.app ⟨j⟩ = h := by
  cases j
  · exact ⟨mapPair h 0, rfl⟩
  · exact ⟨mapPair 0 h, rfl⟩

/-- A pair is a zero object when its components at an index and at the other index are. -/
theorem pair_isZero_iff_at (j : WalkingPair) (F : Discrete WalkingPair ⥤ C) :
    IsZero F ↔ IsZero (F.obj ⟨j⟩) ∧ IsZero (F.obj ⟨WalkingPair.swap j⟩) := by
  rw [pair_isZero_iff]
  cases j
  · exact Iff.rfl
  · exact and_comm

/-- Let `m : A ⟶ F` and `m' : B ⟶ F` be morphisms of pairs, the component of `A` at the other
index being zero and the component of `m'` at `j` an isomorphism.  Then `m` factors through
`m'`. -/
theorem pair_exists_comp_eq (j : WalkingPair) {A B F : Discrete WalkingPair ⥤ C} (m : A ⟶ F)
    (m' : B ⟶ F) (hA : IsZero (A.obj ⟨WalkingPair.swap j⟩)) [IsIso (m'.app ⟨j⟩)] :
    ∃ α : A ⟶ B, α ≫ m' = m := by
  obtain ⟨α, hα⟩ := pair_exists_app_eq j (F := A) (G := B) (m.app ⟨j⟩ ≫ inv (m'.app ⟨j⟩))
  refine ⟨α, pair_hom_ext_at j ?_ (hA.eq_of_src _ _)⟩
  rw [NatTrans.comp_app, hα, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

omit [HasZeroMorphisms C] in
/-- A morphism of pairs whose source has a zero component at the other index is a monomorphism
when its component at the index `j` is. -/
theorem pair_mono_of_isZero (j : WalkingPair) {A F : Discrete WalkingPair ⥤ C} (m : A ⟶ F)
    (hA : IsZero (A.obj ⟨WalkingPair.swap j⟩)) [Mono (m.app ⟨j⟩)] : Mono m := by
  have h : ∀ l : WalkingPair, Mono (m.app ⟨l⟩) :=
    (pair_forall_iff j _).2 ⟨inferInstance, ⟨fun g h _ => hA.eq_of_tgt g h⟩⟩
  have : ∀ X : Discrete WalkingPair, Mono (m.app X) := fun ⟨l⟩ => h l
  exact NatTrans.mono_of_mono_app m

/-- Two subobjects of a pair that both have a zero component at the other index, and whose
inclusions are isomorphisms at the index `j`, are equal. -/
theorem pairSubobject_eq_of_support (j : WalkingPair) {F : Discrete WalkingPair ⥤ C}
    (S T : Subobject F)
    (hS : IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    (hT : IsZero ((T : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    [IsIso (S.arrow.app ⟨j⟩)] [IsIso (T.arrow.app ⟨j⟩)] : S = T := by
  obtain ⟨α, hα⟩ := pair_exists_comp_eq j S.arrow T.arrow hS
  obtain ⟨β, hβ⟩ := pair_exists_comp_eq j T.arrow S.arrow hT
  exact le_antisymm (Subobject.le_of_comm α hα) (Subobject.le_of_comm β hβ)

omit [HasZeroMorphisms C] in
/-- A subobject of a pair cannot have a zero component at the other index and an inclusion
that is an isomorphism at the index for both indices, unless a component of the pair is
zero. -/
theorem pairSubobject_support_unique {F : Discrete WalkingPair ⥤ C}
    (hF : ∀ l, ¬ IsZero (F.obj ⟨l⟩)) (S : Subobject F) {j j' : WalkingPair}
    (hj : IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    [IsIso (S.arrow.app ⟨j'⟩)] : j' ≠ WalkingPair.swap j := by
  rintro rfl
  exact hF _ (hj.of_iso (asIso (S.arrow.app ⟨WalkingPair.swap j⟩)).symm)

section ZeroObject

variable [HasZeroObject C]

open ZeroObject

/-- The pair with the object `X` at the index `j` and a zero object at the other index. -/
noncomputable def pairAt : WalkingPair → C → (Discrete WalkingPair ⥤ C)
  | .left, X => pair X 0
  | .right, X => pair 0 X

/-- The component at `j` of the pair with `X` at the index `j` is `X`. -/
noncomputable def pairAtIso : (j : WalkingPair) → (X : C) → ((pairAt j X).obj ⟨j⟩ ≅ X)
  | .left, X => Iso.refl X
  | .right, X => Iso.refl X

omit [HasZeroMorphisms C] in
/-- The component of the pair `pairAt j X` at the index other than `j` is a zero object. -/
theorem pairAt_isZero_swap (j : WalkingPair) (X : C) :
    IsZero ((pairAt j X).obj ⟨WalkingPair.swap j⟩) := by
  cases j <;> exact isZero_zero C

/-- Every pair has a subobject with a zero component at the other index whose inclusion is an
isomorphism at the index `j`. -/
theorem pairSubobject_exists_support (j : WalkingPair) (F : Discrete WalkingPair ⥤ C) :
    ∃ S : Subobject F, IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩) ∧
      IsIso (S.arrow.app ⟨j⟩) := by
  obtain ⟨α, hα⟩ := pair_exists_app_eq j (F := pairAt j (F.obj ⟨j⟩)) (G := F)
    (pairAtIso j _).hom
  have hi : IsIso (α.app ⟨j⟩) := by rw [hα]; infer_instance
  have := pair_mono_of_isZero j α (pairAt_isZero_swap j _)
  refine ⟨Subobject.mk α,
    (pairAt_isZero_swap j _).of_iso ((Subobject.underlyingIso α).app ⟨WalkingPair.swap j⟩), ?_⟩
  rw [← Subobject.underlyingIso_hom_comp_eq_mk α, NatTrans.comp_app]
  infer_instance

end ZeroObject

end Pair

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A pair with a simple component at an index and a zero component at the other index is
simple. -/
theorem pair_simple_of_simple_at (j : WalkingPair) {F : Discrete WalkingPair ⥤ C}
    (h : Simple (F.obj ⟨j⟩)) (hz : IsZero (F.obj ⟨WalkingPair.swap j⟩)) : Simple F := by
  cases j
  · exact pair_simple_of_simple_left h hz
  · exact pair_simple_of_simple_right hz h

/-- The component at an index of a simple pair whose component at the other index is zero is
simple. -/
theorem pair_simple_at_of_simple (j : WalkingPair) {F : Discrete WalkingPair ⥤ C}
    (hF : Simple F) (hz : IsZero (F.obj ⟨WalkingPair.swap j⟩)) : Simple (F.obj ⟨j⟩) := by
  cases j
  · exact pair_simple_left_of_simple hF hz
  · exact pair_simple_right_of_simple hF hz

/-- A pair is simple exactly when its component at some index is simple and its component at
the other index is zero. -/
theorem pair_simple_iff_exists (F : Discrete WalkingPair ⥤ C) :
    Simple F ↔ ∃ j, Simple (F.obj ⟨j⟩) ∧ IsZero (F.obj ⟨WalkingPair.swap j⟩) := by
  rw [pair_simple_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨WalkingPair.left, h1, h2⟩
    · exact ⟨WalkingPair.right, h2, h1⟩
  · rintro ⟨j, h1, h2⟩
    cases j
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩

/-- In a pair with simple components, a subobject whose underlying pair is simple has a zero
component at the other index and an inclusion that is an isomorphism at the index, for some
index. -/
theorem pairSubobject_exists_support_of_simple {F : Discrete WalkingPair ⥤ C}
    (hF : ∀ l, Simple (F.obj ⟨l⟩)) (S : Subobject F)
    [hS : Simple (S : Discrete WalkingPair ⥤ C)] :
    ∃ j, IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩) ∧
      IsIso (S.arrow.app ⟨j⟩) := by
  obtain ⟨j, h1, h2⟩ := (pair_simple_iff_exists _).1 hS
  refine ⟨j, h2, ?_⟩
  have hm : Mono (S.arrow.app ⟨j⟩) := by
    have := (pair_mono_iff S.arrow).1 inferInstance
    cases j
    · exact this.1
    · exact this.2
  have := hF j
  exact isIso_of_mono_of_nonzero fun h0 =>
    Simple.not_isZero _ (IsZero.of_mono_eq_zero (S.arrow.app ⟨j⟩) h0)

/-- In a pair with simple components, the inclusion of a subobject whose underlying pair is
simple with a zero component at the other index is an isomorphism at the index. -/
theorem pairSubobject_isIso_app_of_simple {F : Discrete WalkingPair ⥤ C}
    (hF : ∀ l, Simple (F.obj ⟨l⟩)) (S : Subobject F)
    [hS : Simple (S : Discrete WalkingPair ⥤ C)] {j : WalkingPair}
    (hz : IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩)) :
    IsIso (S.arrow.app ⟨j⟩) := by
  obtain ⟨j', h1, h2⟩ := pairSubobject_exists_support_of_simple hF S
  have hj : j' = j := by
    by_contra hne
    have hsw : WalkingPair.swap j = j' := by
      cases j <;> cases j' <;> first | rfl | exact absurd rfl hne
    subst hsw
    exact Simple.not_isZero _ ((pair_isZero_iff_at _ _).2 ⟨hz, h1⟩)
  subst hj
  exact h2

end Abelian

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Endomorphisms in two linear categories of which one is a given multiple of the identity
exactly when the other one is have the same scalar. -/
theorem endScalar_eq_of_forall_iff' {D : Type*} [Category D] [Preadditive D] [Linear k D]
    {X : C} {Y : D} {f : X ⟶ X} {g : Y ⟶ Y} (h : ∀ a : k, a • 𝟙 X = f ↔ a • 𝟙 Y = g) :
    endScalar k f = endScalar k g := by
  have hiff : (∃! a : k, a • 𝟙 X = f) ↔ ∃! a : k, a • 𝟙 Y = g := existsUnique_congr h
  unfold endScalar
  by_cases hf : ∃! a : k, a • 𝟙 X = f
  · have hg := hiff.1 hf
    rw [dif_pos hf, dif_pos hg]
    exact hg.unique ((h _).1 hf.choose_spec.1) hg.choose_spec.1
  · rw [dif_neg hf, dif_neg fun hg => hf (hiff.2 hg)]

/-- An endomorphism of a pair whose component at the other index is zero is a given multiple
of the identity exactly when its component at the index is. -/
theorem pair_smul_id_eq_iff (j : WalkingPair) {Y : Discrete WalkingPair ⥤ C}
    (hz : IsZero (Y.obj ⟨WalkingPair.swap j⟩)) (g : Y ⟶ Y) (a : k) :
    a • 𝟙 Y = g ↔ a • 𝟙 (Y.obj ⟨j⟩) = g.app ⟨j⟩ :=
  ⟨fun h => by rw [← h]; rfl, fun h => pair_hom_ext_at j h (hz.eq_of_src _ _)⟩

/-- The scalar of an endomorphism of a pair whose component at the other index is zero is the
scalar of its component at the index. -/
theorem pair_endScalar_eq (j : WalkingPair) {Y : Discrete WalkingPair ⥤ C}
    (hz : IsZero (Y.obj ⟨WalkingPair.swap j⟩)) (g : Y ⟶ Y) :
    endScalar k g = endScalar k (g.app ⟨j⟩) :=
  endScalar_eq_of_forall_iff' k (pair_smul_id_eq_iff k j hz g)

/-- The endomorphisms of a pair whose component at the other index is zero are the scalars
exactly when those of its component at the index are. -/
theorem pair_bijective_algebraMap_end_iff (j : WalkingPair) {Y : Discrete WalkingPair ⥤ C}
    (hz : IsZero (Y.obj ⟨WalkingPair.swap j⟩)) :
    Function.Bijective (algebraMap k (End Y)) ↔
      Function.Bijective (algebraMap k (End (Y.obj ⟨j⟩))) := by
  have hφ : Function.Bijective fun g : End Y => (g.app ⟨j⟩ : End (Y.obj ⟨j⟩)) :=
    ⟨fun g g' h => pair_hom_ext_at j h (hz.eq_of_src _ _), fun h => pair_exists_app_eq j h⟩
  have hc : (fun g : End Y => (g.app ⟨j⟩ : End (Y.obj ⟨j⟩))) ∘ algebraMap k (End Y) =
      algebraMap k (End (Y.obj ⟨j⟩)) := by
    funext a
    rw [Function.comp_apply, algebraMap_end_apply, algebraMap_end_apply]
    rfl
  rw [← hc]
  exact (Function.Bijective.of_comp_iff' hφ _).symm

end Scalar

section Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- A subobject of the unit pair with a zero component at the other index, whose inclusion is
an isomorphism at the index `j`, preserves exactly the pairs with a zero component at the
other index. -/
theorem pairUnitSubobject_nonempty_tensor_iso_iff (j : WalkingPair)
    (S : Subobject (𝟙_ (Discrete WalkingPair ⥤ C)))
    (hz : IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    [IsIso (S.arrow.app ⟨j⟩)] (X : Discrete WalkingPair ⥤ C) :
    Nonempty ((S : Discrete WalkingPair ⥤ C) ⊗ X ≅ X) ↔
      IsZero (X.obj ⟨WalkingPair.swap j⟩) := by
  constructor
  · rintro ⟨e⟩
    exact (isZero_tensorObj_of_isZero_left hz _).of_iso (e.app ⟨WalkingPair.swap j⟩).symm
  · intro hX
    rw [pair_nonempty_iso_iff, pair_forall_iff j]
    exact ⟨⟨whiskerRightIso (asIso (S.arrow.app ⟨j⟩)) (X.obj ⟨j⟩) ≪≫ λ_ (X.obj ⟨j⟩)⟩,
      ⟨(isZero_tensorObj_of_isZero_left hz _).iso hX⟩⟩

variable (k : Type w) [Field k] [Linear k C]

omit [MonoidalPreadditive C] in
/-- On a subobject of the unit pair with a zero component at the other index, whose inclusion
is an isomorphism at the index `j`, an endomorphism `f` of the unit pair acts by the scalar
`a` exactly when the component of `f` at `j` is `a • 𝟙`. -/
theorem pairUnitSubobject_arrow_comp_eq_smul_iff (j : WalkingPair)
    (S : Subobject (𝟙_ (Discrete WalkingPair ⥤ C)))
    (hz : IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    [IsIso (S.arrow.app ⟨j⟩)] (f : 𝟙_ (Discrete WalkingPair ⥤ C) ⟶ 𝟙_ (Discrete WalkingPair ⥤ C))
    (a : k) : S.arrow ≫ f = a • S.arrow ↔ a • 𝟙 (𝟙_ C) = f.app ⟨j⟩ := by
  have h2 : S.arrow.app ⟨j⟩ ≫ (a • 𝟙 (𝟙_ C)) = a • S.arrow.app ⟨j⟩ := by
    rw [Linear.comp_smul]
    exact congrArg (a • ·) (Category.comp_id _)
  constructor
  · intro h
    have h1 : S.arrow.app ⟨j⟩ ≫ f.app ⟨j⟩ = S.arrow.app ⟨j⟩ ≫ (a • 𝟙 (𝟙_ C)) :=
      (congrArg (fun α => α.app ⟨j⟩) h).trans h2.symm
    exact ((cancel_epi (S.arrow.app ⟨j⟩)).1 h1).symm
  · intro h
    refine pair_hom_ext_at j ?_ (hz.eq_of_src _ _)
    rw [NatTrans.comp_app, ← h]
    exact h2

omit [MonoidalPreadditive C] in
/-- On a subobject of the unit pair with simple underlying pair and a zero component at the
other index, whose inclusion is an isomorphism at the index `j`, the choice of a scalar by
which an endomorphism `f` of the unit pair acts, `0` when there is none, is the scalar of the
component of `f` at `j`. -/
theorem pairUnitSubobject_dite_choose_eq_endScalar (j : WalkingPair)
    (S : Subobject (𝟙_ (Discrete WalkingPair ⥤ C))) [Simple (S : Discrete WalkingPair ⥤ C)]
    (hz : IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    [IsIso (S.arrow.app ⟨j⟩)] (f : 𝟙_ (Discrete WalkingPair ⥤ C) ⟶ 𝟙_ (Discrete WalkingPair ⥤ C))
    {d : Decidable (∃ a : k, S.arrow ≫ f = a • S.arrow)} :
    (if h : ∃ a : k, S.arrow ≫ f = a • S.arrow then h.choose else 0) =
      endScalar k (f.app ⟨j⟩) := by
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h0
    have hu : IsZero (𝟙_ C) := (IsZero.iff_id_eq_zero _).2 h0
    exact Simple.not_isZero (S : Discrete WalkingPair ⥤ C) ((pair_isZero_iff_at j _).2
      ⟨hu.of_iso (asIso (S.arrow.app ⟨j⟩)), hz⟩)
  by_cases h : ∃ a : k, a • 𝟙 (𝟙_ C) = f.app ⟨j⟩
  · obtain ⟨a, ha⟩ := h
    rw [subobject_dite_choose_eq k S ((pairUnitSubobject_arrow_comp_eq_smul_iff k j S hz f a).2 ha),
      ← ha]
    exact (endScalar_smul_id k h1 a).symm
  · rw [dif_neg fun ⟨a, ha⟩ => h ⟨a, (pairUnitSubobject_arrow_comp_eq_smul_iff k j S hz f a).1 ha⟩]
    unfold endScalar
    rw [dif_neg fun hu => h hu.exists]

end Monoidal

section Classes

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The pair with a simple object at an index and a zero object at the other index is
simple. -/
theorem pairAt_simple (j : WalkingPair) (X : C) [Simple X] : Simple (pairAt j X) :=
  pair_simple_of_simple_at j (Simple.of_iso (pairAtIso j X)) (pairAt_isZero_swap j X)

/-- The class of the simple pair with a representative of the class `a` at the index `j` and a
zero object at the other index. -/
noncomputable def pairClass (j : WalkingPair) (a : SimpleClass C) :
    SimpleClass (Discrete WalkingPair ⥤ C) :=
  haveI := pairAt_simple j a.out
  SimpleClass.mk (pairAt j a.out)

/-- The component at `j` of the chosen representative of the class `pairClass j a` is isomorphic to
the chosen representative of `a`. -/
theorem pairClass_out_iso (j : WalkingPair) (a : SimpleClass C) :
    Nonempty ((pairClass j a).out.obj ⟨j⟩ ≅ a.out) := by
  have := pairAt_simple j a.out
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (pairAt j a.out)
  exact ⟨e.app ⟨j⟩ ≪≫ pairAtIso j a.out⟩

/-- The component at the index other than `j` of the chosen representative of the class `pairClass j
a` is a zero object. -/
theorem pairClass_out_isZero (j : WalkingPair) (a : SimpleClass C) :
    IsZero ((pairClass j a).out.obj ⟨WalkingPair.swap j⟩) := by
  have := pairAt_simple j a.out
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (pairAt j a.out)
  exact (pairAt_isZero_swap j a.out).of_iso (e.app ⟨WalkingPair.swap j⟩)

/-- The classes of simple pairs whose representative has a zero component at the other index
are the classes of the pairs with a simple object at the index `j`, one for each class of
simple objects. -/
theorem pairClass_bijOn (j : WalkingPair) :
    Set.BijOn (pairClass (C := C) j) Set.univ
      {i | IsZero (i.out.obj ⟨WalkingPair.swap j⟩)} := by
  refine ⟨fun a _ => pairClass_out_isZero j a, fun a _ b _ h => ?_, fun i hi => ?_⟩
  · obtain ⟨e⟩ := pairClass_out_iso j a
    obtain ⟨e'⟩ := pairClass_out_iso j b
    exact SimpleClass.eq_of_nonempty_out_iso
      ⟨e.symm ≪≫ eqToIso (by rw [h]) ≪≫ e'⟩
  · have hs : Simple (i.out.obj ⟨j⟩) := pair_simple_at_of_simple j inferInstance hi
    refine ⟨SimpleClass.mk (i.out.obj ⟨j⟩), Set.mem_univ _, ?_⟩
    obtain ⟨e⟩ := pairClass_out_iso j (SimpleClass.mk (i.out.obj ⟨j⟩))
    obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso (i.out.obj ⟨j⟩)
    refine SimpleClass.eq_of_nonempty_out_iso ?_
    rw [pair_nonempty_iso_iff, pair_forall_iff j]
    exact ⟨⟨e ≪≫ e'⟩, ⟨(pairClass_out_isZero j _).iso hi⟩⟩

end Classes

section Sums

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]

open Classical in
/-- Let `S` be a subobject of the unit pair with simple underlying pair and a zero component
at the other index, whose inclusion is an isomorphism at the index `j`, let `Q` be the set of
the classes of simple pairs that `S` preserves, and `d i` the scalar by which the dimension
of the class `i`, for the componentwise automorphism of a family `θ`, acts on `S`.  A sum
over `Q` of a function `F` of the twist and of `d` is the sum over all classes of simple
objects of `F` of the twist and the dimension for `θ j`. -/
theorem pairUnitSubobject_finsum_mem_eq {M : Type*} [AddCommMonoid M]
    (θ : WalkingPair → (𝟭 C ≅ 𝟭 C)) (j : WalkingPair)
    (S : Subobject (𝟙_ (Discrete WalkingPair ⥤ C))) [Simple (S : Discrete WalkingPair ⥤ C)]
    (hz : IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    [IsIso (S.arrow.app ⟨j⟩)] (F : k → k → M)
    (Q : Set (SimpleClass (Discrete WalkingPair ⥤ C)))
    (hQ : ∀ i, i ∈ Q ↔ Nonempty ((S : Discrete WalkingPair ⥤ C) ⊗ i.out ≅ i.out))
    (d : SimpleClass (Discrete WalkingPair ⥤ C) → k)
    (hd : ∀ i, d i =
      if h : ∃ a : k, S.arrow ≫ ribbonDim (familyTwist θ) i.out = a • S.arrow then h.choose
      else 0) :
    ∑ᶠ i ∈ Q, F (twistScalar k (familyTwist θ) i.out) (d i) =
      ∑ᶠ a : SimpleClass C, F (twistScalar k (θ j) a.out) (ribbonScalarDim k (θ j) a.out) := by
  have hQ' : Q = {i | IsZero (i.out.obj ⟨WalkingPair.swap j⟩)} :=
    Set.ext fun i => (hQ i).trans (pairUnitSubobject_nonempty_tensor_iso_iff j S hz i.out)
  rw [hQ']
  refine ((finsum_mem_univ _).symm.trans
    (finsum_mem_eq_of_bijOn (pairClass (C := C) j) (pairClass_bijOn j) fun a _ => ?_)).symm
  obtain ⟨e⟩ := pairClass_out_iso j a
  have hz' := pairClass_out_isZero j a
  rw [hd, pairUnitSubobject_dite_choose_eq_endScalar k j S hz, ribbonDim_familyTwist_app,
    ribbonDim_eq_of_iso (θ j) e]
  congr 1
  unfold twistScalar
  rw [pair_endScalar_eq k j hz', familyTwist_hom_app_app]
  exact (endScalar_app_eq_of_iso k (θ j).hom e).symm

open Classical in
/-- Let `S` be a subobject of the unit pair with simple underlying pair and a zero component
at the other index, whose inclusion is an isomorphism at the index `j`, let `Q` be the set of
the classes of simple pairs that `S` preserves, and `N` the matrix indexed by `Q` of the
scalars by which the traces of the double braidings, for the componentwise automorphism of a
family `θ`, act on `S`.  Then `Q` is finite with `N` non-degenerate exactly when there are
finitely many classes of simple objects and the S-matrix for `θ j` is non-degenerate. -/
theorem pairUnitSubobject_nondegenerate_iff (θ : WalkingPair → (𝟭 C ≅ 𝟭 C)) (j : WalkingPair)
    (S : Subobject (𝟙_ (Discrete WalkingPair ⥤ C))) [Simple (S : Discrete WalkingPair ⥤ C)]
    (hz : IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩))
    [IsIso (S.arrow.app ⟨j⟩)] (Q : Set (SimpleClass (Discrete WalkingPair ⥤ C)))
    (hQ : ∀ i, i ∈ Q ↔ Nonempty ((S : Discrete WalkingPair ⥤ C) ⊗ i.out ≅ i.out))
    (N : Matrix Q Q k)
    (hN : ∀ i i' : Q, N i i' =
      if h : ∃ a : k, S.arrow ≫ sPairing (familyTwist θ) i.1.out i'.1.out = a • S.arrow
      then h.choose else 0) :
    (∃ _ : Finite Q, N.Nondegenerate) ↔
      ∃ _ : Finite (SimpleClass C), (sMatrix k (θ j)).Nondegenerate := by
  have hQ' : ∀ i, i ∈ Q ↔ IsZero (i.out.obj ⟨WalkingPair.swap j⟩) :=
    fun i => (hQ i).trans (pairUnitSubobject_nonempty_tensor_iso_iff j S hz i.out)
  have hb := pairClass_bijOn (C := C) j
  let e : SimpleClass C ≃ Q := Equiv.ofBijective
    (fun a => ⟨pairClass j a, (hQ' _).2 (pairClass_out_isZero j a)⟩)
    ⟨fun a b h => hb.injOn (Set.mem_univ a) (Set.mem_univ b) (congrArg Subtype.val h),
      fun i => by
        obtain ⟨a, -, ha⟩ := hb.surjOn ((hQ' i.1).1 i.2)
        exact ⟨a, Subtype.ext ha⟩⟩
  have he : ∀ a, (e a).1 = pairClass j a := fun a => rfl
  have hM : N.submatrix e e = sMatrix k (θ j) := by
    ext a b
    obtain ⟨ea⟩ := pairClass_out_iso j a
    obtain ⟨eb⟩ := pairClass_out_iso j b
    rw [Matrix.submatrix_apply, hN, pairUnitSubobject_dite_choose_eq_endScalar k j S hz,
      sPairing_familyTwist_app, he, he, sPairing_congr (θ j) ea eb]
    rfl
  constructor
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite (SimpleClass C) := Finite.of_equiv _ e.symm
    refine ⟨hfin', ?_⟩
    rw [← hM]
    exact (Matrix.nondegenerate_submatrix_equiv_iff e _).2 hnd
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite Q := Finite.of_equiv _ e
    refine ⟨hfin', ?_⟩
    rw [← hM] at hnd
    exact (Matrix.nondegenerate_submatrix_equiv_iff e _).1 hnd

end Sums

section Modular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- For a fusion category `C` whose category of pairs is a multifusion category, and a family
`θ` of automorphisms of its identity functor, the category of pairs with the componentwise
automorphism is a multifusion category with a ribbon structure in which every subobject of
the unit pair with simple underlying pair has the scalars as its only endomorphisms and
satisfies a condition `R` exactly when `C` is a modular category with each `θ j`; here `R` is
any condition that, for a subobject with a zero component at the other index and an inclusion
that is an isomorphism at the index `j`, is equivalent to the non-degeneracy of the S-matrix
for `θ j`. -/
theorem pairUnitSubobject_forall_iff_isModular [IsFusion k C]
    (hmf : IsMultifusion k (Discrete WalkingPair ⥤ C)) (θ : WalkingPair → (𝟭 C ≅ 𝟭 C))
    (R : Subobject (𝟙_ (Discrete WalkingPair ⥤ C)) → Prop)
    (hR : ∀ (j : WalkingPair) (S : Subobject (𝟙_ (Discrete WalkingPair ⥤ C))),
      Simple (S : Discrete WalkingPair ⥤ C) →
      IsZero ((S : Discrete WalkingPair ⥤ C).obj ⟨WalkingPair.swap j⟩) →
      IsIso (S.arrow.app ⟨j⟩) →
      (R S ↔ ∃ _ : Finite (SimpleClass C), (sMatrix k (θ j)).Nondegenerate)) :
    (IsMultifusion k (Discrete WalkingPair ⥤ C) ∧ IsRibbon (familyTwist θ) ∧
      ∀ S : Subobject (𝟙_ (Discrete WalkingPair ⥤ C)), Simple (S : Discrete WalkingPair ⥤ C) →
        Function.Bijective (algebraMap k (End (S : Discrete WalkingPair ⥤ C))) ∧ R S) ↔
      ∀ j, IsModular k (θ j) := by
  have hfus : IsFusion k C := inferInstance
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hF : ∀ l : WalkingPair, Simple ((𝟙_ (Discrete WalkingPair ⥤ C)).obj ⟨l⟩) := fun _ => hu
  constructor
  · rintro ⟨-, hrib, h⟩ j
    obtain ⟨S, hz, hi⟩ := pairSubobject_exists_support j (𝟙_ (Discrete WalkingPair ⥤ C))
    have hS : Simple (S : Discrete WalkingPair ⥤ C) :=
      pair_simple_of_simple_at j (Simple.of_iso (asIso (S.arrow.app ⟨j⟩))) hz
    exact ⟨⟨hfus, (isRibbon_familyTwist_iff θ).1 hrib j⟩, (hR j S hS hz hi).1 (h S hS).2⟩
  · intro h
    refine ⟨hmf, isRibbon_familyTwist fun j => (h j).1.2, fun S hS => ?_⟩
    obtain ⟨j, hz, hi⟩ := pairSubobject_exists_support_of_simple hF S
    exact ⟨(pair_bijective_algebraMap_end_iff k j hz).2
      (bijective_algebraMap_end_of_iso hfus.unit_end (asIso (S.arrow.app ⟨j⟩)).symm),
      (hR j S hS hz hi).2 (h j).2⟩

end Modular

end TensorCat
