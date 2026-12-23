/-
Local modules for the reverse braiding.
-/
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.Lemmas.TensorCat.RevBraidedAlgebra
import Canon.Lemmas.TensorCat.Functor

/-!
# Local modules over an algebra, for the reverse braiding

An algebra `A` of a braided monoidal category `C` is an algebra `RevBraided.of A` of `C` with the
reverse braiding, commutative if `A` is, and a module is local for one braiding exactly when it
is for the other. On local modules the two left actions agree, so the two tensor products over
`A` agree: the functor `TensorCat.LocalMod.toRev` is a monoidal equivalence, braided when its
source carries the reverse braiding.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C]

namespace LocalMod

open RevBraided

variable [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

omit [MonObj A] in
/-- Locality of an action for the inverse braidings is locality for the braidings. -/
theorem local_inv_iff {X : C} (f : X ⊗ A ⟶ X) :
    (β_ A X).inv ≫ (β_ X A).inv ≫ f = f ↔ (β_ X A).hom ≫ (β_ A X).hom ≫ f = f := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, eq_comm]

omit [BraidedCategory C] [MonObj A] in
/-- The identity intertwines an action with itself. -/
theorem id_intertwines {X : C} (f : X ⊗ A ⟶ X) : f ≫ 𝟙 X = 𝟙 X ▷ A ≫ f := by simp

/-- The functor that reads a local module as a local module for the reverse braiding. -/
def toRev (A : C) [MonObj A] : LocalMod A ⥤ LocalMod (of A) where
  obj M :=
    { X := M.X
      act := M.act
      act_one := M.act_one
      act_mul := M.act_mul
      act_local := (local_inv_iff M.act).2 M.act_local }
  map f := ⟨f.1, f.2⟩

/-- The functor to the reversed category is faithful. -/
instance toRev_faithful : (toRev A).Faithful where
  map_injective h := Subtype.ext (congrArg Subtype.val h)

/-- The functor to the reversed category is full. -/
instance toRev_full : (toRev A).Full where
  map_surjective f := ⟨⟨f.1, f.2⟩, rfl⟩

/-- The functor to the reversed category is essentially surjective. -/
instance toRev_essSurj : (toRev A).EssSurj where
  mem_essImage N :=
    ⟨{ X := N.X
       act := N.act
       act_one := N.act_one
       act_mul := N.act_mul
       act_local := (local_inv_iff (C := RevBraided C) (A := of A) N.act).2 N.act_local },
      ⟨isoMk (Iso.refl _) (id_intertwines (C := RevBraided C) (A := of A) N.act)⟩⟩

/-- Reading local modules for the reverse braiding is an equivalence of categories. -/
instance toRev_isEquivalence : (toRev A).IsEquivalence where

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The functor to the reversed category is additive. -/
instance toRev_additive : (toRev A).Additive where
  map_add := rfl

/-- The functor to the reversed category is linear. -/
instance toRev_linear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    (toRev A).Linear k where
  map_smul _ _ := rfl

end Linear

variable [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- On a local module the left action for the reverse braiding is the left action. -/
theorem toRev_lact (N : LocalMod A) :
    (β_ N.X A).inv ≫ N.act = (β_ A N.X).hom ≫ N.act :=
  (lact_eq_inv N).symm

/-- The underlying object of the tensor product of two local modules for the reverse braiding. -/
noncomputable abbrev revTensorX (M N : LocalMod A) : C :=
  ((toRev A).obj M ⊗ (toRev A).obj N).X

/-- The projection onto the tensor product for the reverse braiding. -/
noncomputable def revπ (M N : LocalMod A) : M.X ⊗ N.X ⟶ revTensorX M N :=
  tensorπ ((toRev A).obj M) ((toRev A).obj N)

/-- The projection onto the reversed product is an epimorphism. -/
instance epi_revπ (M N : LocalMod A) : Epi (revπ M N) :=
  epi_tensorπ ((toRev A).obj M) ((toRev A).obj N)

/-- The projection onto the reversed product stays an epimorphism after whiskering on the right. -/
instance epi_revπ_whiskerRight (M N : LocalMod A) (Z : C) : Epi (revπ M N ▷ Z) :=
  epi_tensorπ_whiskerRight ((toRev A).obj M) ((toRev A).obj N) (RevBraided.of Z)

/-- The projection for the reverse braiding does not see on which factor `A` acts. -/
theorem revπ_condition (M N : LocalMod A) :
    M.act ▷ N.X ≫ revπ M N =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ revπ M N := by
  rw [← toRev_lact]
  exact tensorπ_condition ((toRev A).obj M) ((toRev A).obj N)

/-- The morphism out of the tensor product for the reverse braiding induced by one out of
`M ⊗ N` that does not see on which factor `A` acts. -/
noncomputable def revDesc {M N : LocalMod A} {Z : C} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f) :
    revTensorX M N ⟶ Z :=
  tensorDesc (M := (toRev A).obj M) (N := (toRev A).obj N) (Z := RevBraided.of Z) f
    (h.trans (congrArg (fun t => (α_ M.X A N.X).hom ≫ M.X ◁ t ≫ f) (toRev_lact N).symm))

/-- The induced morphism restricts to the given one. -/
@[reassoc]
theorem revπ_desc {M N : LocalMod A} {Z : C} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f) :
    revπ M N ≫ revDesc f h = f :=
  tensorπ_desc (M := (toRev A).obj M) (N := (toRev A).obj N) (Z := RevBraided.of Z) f _

/-- The isomorphism of the underlying objects of the two tensor products. -/
noncomputable def revTensorXIso (M N : LocalMod A) : revTensorX M N ≅ (M ⊗ N).X where
  hom := revDesc (tensorπ M N) (tensorπ_condition M N)
  inv := tensorDesc (revπ M N) (revπ_condition M N)
  hom_inv_id := by
    rw [← cancel_epi (revπ M N), revπ_desc_assoc, tensorπ_desc, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi (tensorπ M N), tensorπ_desc_assoc, revπ_desc, Category.comp_id]

/-- The comparison of the underlying objects is induced by the identity of `M ⊗ N`. -/
@[reassoc]
theorem revπ_revTensorXIso (M N : LocalMod A) :
    revπ M N ≫ (revTensorXIso M N).hom = tensorπ M N :=
  revπ_desc (tensorπ M N) (tensorπ_condition M N)

/-- The comparison of the two tensor products commutes with the actions. -/
theorem revTensorXIso_act (M N : LocalMod A) :
    ((toRev A).obj M ⊗ (toRev A).obj N).act ≫ (revTensorXIso M N).hom =
      (revTensorXIso M N).hom ▷ A ≫ (M ⊗ N).act := by
  have key : ∀ f : revTensorX M N ⊗ A ⟶ revTensorX M N,
      revπ M N ▷ A ≫ f = (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ revπ M N →
      f ≫ (revTensorXIso M N).hom = (revTensorXIso M N).hom ▷ A ≫ (M ⊗ N).act := by
    intro f h
    rw [← cancel_epi (revπ M N ▷ A), reassoc_of% h, revπ_revTensorXIso,
      ← comp_whiskerRight_assoc, revπ_revTensorXIso, tensorπ_act]
  exact key _ (tensorπ_act ((toRev A).obj M) ((toRev A).obj N))

/-- The tensor product over `A` is the same for the two braidings. -/
noncomputable def toRevTensorIso (M N : LocalMod A) :
    (toRev A).obj M ⊗ (toRev A).obj N ≅ (toRev A).obj (M ⊗ N) :=
  isoMk (revTensorXIso M N) (revTensorXIso_act M N)

/-- The isomorphism of the two tensor products is induced by the identity of `M ⊗ N`. -/
@[reassoc]
theorem tensorπ_toRevTensorIso (M N : LocalMod A) :
    tensorπ ((toRev A).obj M) ((toRev A).obj N) ≫ (toRevTensorIso M N).hom.1 = tensorπ M N :=
  revπ_desc (tensorπ M N) (tensorπ_condition M N)

/-- The comparison of the two tensor products carries the inverse braiding to the braiding for
the reverse braiding. -/
theorem toRev_braided (M N : LocalMod A) :
    (revTensorXIso M N).hom ≫ (β_ N M).inv.1 =
      (β_ ((toRev A).obj M) ((toRev A).obj N)).hom.1 ≫ (revTensorXIso N M).hom := by
  have key : ∀ f : revTensorX M N ⟶ revTensorX N M,
      revπ M N ≫ f = (β_ N.X M.X).inv ≫ revπ N M →
      (revTensorXIso M N).hom ≫ (β_ N M).inv.1 = f ≫ (revTensorXIso N M).hom := by
    intro f h
    rw [← cancel_epi (revπ M N), revπ_revTensorXIso_assoc, reassoc_of% h, revπ_revTensorXIso]
    exact tensorπ_desc _ (braid_inv_condition N M)
  exact key _ (tensorπ_braiding ((toRev A).obj M) ((toRev A).obj N))

/-- Reading local modules for the reverse braiding is monoidal. -/
noncomputable instance toRevMonoidal : (toRev A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (Iso.refl _) (by
        change μ[A] ≫ 𝟙 A = 𝟙 A ▷ A ≫ μ[A]
        simp)
      μIso := toRevTensorIso
      μIso_hom_natural_left := fun {M M'} f N => by
        apply hom_ext
        rw [← cancel_epi (tensorπ ((toRev A).obj M) ((toRev A).obj N)), comp_val, comp_val,
          tensorπ_whiskerRight_assoc, tensorπ_toRevTensorIso, tensorπ_toRevTensorIso_assoc]
        exact (tensorπ_whiskerRight f N).symm
      μIso_hom_natural_right := fun {N N'} M f => by
        apply hom_ext
        rw [← cancel_epi (tensorπ ((toRev A).obj M) ((toRev A).obj N)), comp_val, comp_val,
          tensorπ_whiskerLeft_assoc, tensorπ_toRevTensorIso, tensorπ_toRevTensorIso_assoc]
        exact (tensorπ_whiskerLeft M f).symm
      associativity := fun M N K => by
        apply hom_ext
        rw [← cancel_epi (tensorπ ((toRev A).obj M ⊗ (toRev A).obj N) ((toRev A).obj K)),
          ← cancel_epi (tensorπ ((toRev A).obj M) ((toRev A).obj N) ▷ ((toRev A).obj K).X)]
        simp only [comp_val]
        rw [tensorπ_whiskerRight_assoc, ← comp_whiskerRight_assoc, tensorπ_toRevTensorIso,
          tensorπ_toRevTensorIso_assoc, tensorπ_associator_assoc, tensorπ_whiskerLeft_assoc,
          ← whiskerLeft_comp_assoc, tensorπ_toRevTensorIso, tensorπ_toRevTensorIso]
        exact tensorπ_associator M N K
      left_unitality := fun M => by
        apply hom_ext
        rw [← cancel_epi (tensorπ (𝟙_ (LocalMod (of A))) ((toRev A).obj M)), tensorπ_leftUnitor]
        simp only [comp_val]
        rw [tensorπ_whiskerRight_assoc, tensorπ_toRevTensorIso_assoc]
        refine ((congrArg (fun t => 𝟙 A ▷ M.X ≫ t) ((tensorπ_leftUnitor M).trans
          (toRev_lact M).symm)).trans ?_).symm
        simp
        rfl
      right_unitality := fun M => by
        apply hom_ext
        rw [← cancel_epi (tensorπ ((toRev A).obj M) (𝟙_ (LocalMod (of A)))), tensorπ_rightUnitor]
        simp only [comp_val]
        rw [tensorπ_whiskerLeft_assoc, tensorπ_toRevTensorIso_assoc]
        refine ((congrArg (fun t => M.X ◁ 𝟙 A ≫ t) (tensorπ_rightUnitor M)).trans ?_).symm
        simp
        rfl }

/-- Reading local modules for the reverse braiding is braided from the reverse braiding of local
modules. -/
@[instance_reducible]
noncomputable def toRevBraided :
    @Functor.Braided (LocalMod A) _ _ (reverseBraiding (LocalMod A))
      (LocalMod (of A)) _ _ _ (toRev A) :=
  @Functor.Braided.mk (LocalMod A) _ _ (reverseBraiding (LocalMod A))
    (LocalMod (of A)) _ _ _ (toRev A) toRevMonoidal
    (fun M N => hom_ext (toRev_braided M N))

/-- The local modules with the reverse braiding are braided equivalent to the local modules over
the same algebra of the category with the reverse braiding. -/
theorem isBraidedEquivalent_toRev (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] :
    IsBraidedEquivalent k (RevBraided (LocalMod A)) (LocalMod (of A)) := by
  let F : RevBraided (LocalMod A) ⥤ LocalMod (of A) := toRev A
  have : F.Additive := toRev_additive (A := A)
  have : F.Linear k := toRev_linear (A := A) k
  have : F.IsEquivalence := toRev_isEquivalence (A := A)
  let _ : F.Braided := toRevBraided
  exact ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩

end LocalMod

end TensorCat
