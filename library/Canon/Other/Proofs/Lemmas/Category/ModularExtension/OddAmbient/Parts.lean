import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Canon.Other.Proofs.Lemmas.Category.SubcategoryPart

/-!
# The even part of an object of an odd ambient

The objects coming from `B` form a tensor subcategory of an odd ambient. The projection to the
part lying in it is natural, self-adjoint and commutes with products with objects of it.

## Main definitions

* `Canon.OddAmbient.even`: the tensor subcategory of objects coming from `B`.
* `Canon.OddAmbient.evenProj`: the projection to the part coming from `B`.
* `Canon.OddAmbient.oddProj`: the complementary projection.
* `Canon.OddAmbient.IsOdd`: the objects made of the orbit of the odd object.
* `Canon.OddAmbient.inExtension`: the objects of the extension.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

instance : IsSemisimpleCategory A.carrier :=
  IsMultifusionCategory.toIsSemisimpleCategory ℂ

instance : A.incl.essImage.IsStableUnderRetracts where
  of_retract {X Y} r h := by
    obtain ⟨b, ⟨e⟩⟩ := h
    obtain ⟨p, hp⟩ := A.incl.map_surjective (e.hom ≫ r.r ≫ r.i ≫ e.inv)
    have hpp : p ≫ p = p := A.incl.map_injective (by simp [hp])
    obtain ⟨c, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split b p hpp
    refine ⟨c, ⟨A.incl.map i ≫ e.hom ≫ r.r, r.i ≫ e.inv ≫ A.incl.map q, ?_, ?_⟩⟩
    · calc (A.incl.map i ≫ e.hom ≫ r.r) ≫ r.i ≫ e.inv ≫ A.incl.map q
          = A.incl.map i ≫ A.incl.map p ≫ A.incl.map q := by simp [hp]
        _ = 𝟙 _ := by
            rw [← hqi, ← A.incl.map_comp, ← A.incl.map_comp]
            simp [hiq]
    · calc (r.i ≫ e.inv ≫ A.incl.map q) ≫ A.incl.map i ≫ e.hom ≫ r.r
          = r.i ≫ e.inv ≫ A.incl.map p ≫ e.hom ≫ r.r := by
            rw [← hqi]; simp
        _ = 𝟙 _ := by simp [hp]

instance : A.incl.essImage.IsClosedUnderFiniteProducts :=
  ⟨fun J _ => ⟨fun Y ⟨p, hp⟩ => by
    have := Abelian.hasFiniteBiproducts (C := A.carrier)
    have := Abelian.hasFiniteBiproducts (C := B)
    have := Fintype.ofFinite J
    choose X hX using hp
    let e := IsLimit.conePointsIsoOfNatIso p.isLimit
      (biproduct.isLimit fun j => p.diag.obj ⟨j⟩) Discrete.natIsoFunctor
    refine ⟨⨁ fun j : J => X ⟨j⟩, ⟨?_ ≪≫ e.symm⟩⟩
    exact (isBilimitOfPreserves A.incl (biproduct.isBilimit _)).isColimit.coconePointUniqueUpToIso
      (biproduct.isColimit _) ≪≫ biproduct.mapIso fun j => (hX ⟨j⟩).some⟩⟩

instance : A.incl.essImage.IsMonoidal where
  prop_unit := ⟨𝟙_ B, ⟨(Functor.Monoidal.εIso A.incl).symm⟩⟩
  prop_tensor := fun _ _ ⟨b, ⟨e⟩⟩ ⟨c, ⟨e'⟩⟩ =>
    ⟨b ⊗ c, ⟨(Functor.Monoidal.μIso A.incl b c).symm ≪≫ (e ⊗ᵢ e')⟩⟩

variable [RigidCategory B]

/-- The objects coming from `B`, as a tensor subcategory. -/
def even : TensorSubcategory A.carrier :=
  have hr : ∀ X, A.incl.essImage X → A.incl.essImage Xᘁ := fun X ⟨b, ⟨e⟩⟩ =>
    letI := mapExactPairing A.incl b bᘁ
    ⟨bᘁ, ⟨rightDualIso this HasRightDual.exact ≪≫ (rightDualMapIso e).symm⟩⟩
  TensorSubcategory.ofRetracts A.incl.essImage hr fun X h =>
    A.incl.essImage.prop_of_iso
      (leftDualIso (BraidedCategory.exactPairing_swap X Xᘁ) HasLeftDual.exact) (hr X h)

theorem even_prop_iff (X : A.carrier) : A.even.prop X ↔ A.incl.essImage X :=
  Iff.rfl

theorem even_prop_obj (b : B) : A.even.prop (A.incl.obj b) :=
  A.incl.obj_mem_essImage b

/-- The projection of an object to its part coming from `B`. -/
def evenProj (X : A.carrier) : X ⟶ X :=
  A.even.partπ X ≫ A.even.partι X

/-- The projection of an object along its part coming from `B`. -/
def oddProj (X : A.carrier) : X ⟶ X :=
  𝟙 X - A.evenProj X

@[reassoc]
theorem comp_evenProj {W X : A.carrier} (hW : A.even.prop W) (f : W ⟶ X) :
    f ≫ A.evenProj X = f :=
  A.even.comp_part hW f

@[reassoc]
theorem evenProj_comp {W X : A.carrier} (hW : A.even.prop W) (f : X ⟶ W) :
    A.evenProj X ≫ f = f := by
  simpa [evenProj] using A.even.part_comp hW f

theorem evenProj_of_prop {X : A.carrier} (hX : A.even.prop X) : A.evenProj X = 𝟙 X := by
  simpa using A.comp_evenProj hX (𝟙 X)

@[reassoc (attr := simp)]
theorem evenProj_idem (X : A.carrier) : A.evenProj X ≫ A.evenProj X = A.evenProj X := by
  simp [evenProj]

@[reassoc]
theorem evenProj_naturality {X Y : A.carrier} (f : X ⟶ Y) :
    A.evenProj X ≫ f = f ≫ A.evenProj Y := by
  have h1 : A.evenProj X ≫ f = A.evenProj X ≫ f ≫ A.evenProj Y := by
    simpa [evenProj] using
      congrArg (A.even.partπ X ≫ ·)
        (A.comp_evenProj (A.even.part_prop X) (A.even.partι X ≫ f)).symm
  have h2 : f ≫ A.evenProj Y = A.evenProj X ≫ f ≫ A.evenProj Y := by
    simpa [evenProj] using
      congrArg (· ≫ A.even.partι Y)
        (A.evenProj_comp (A.even.part_prop Y) (f ≫ A.even.partπ Y)).symm
  exact h1.trans h2.symm

/-- The projection to the even part is self-adjoint. -/
theorem dagger_evenProj (X : A.carrier) : A.unitary.dagger (A.evenProj X) = A.evenProj X := by
  have h : A.evenProj X ≫ A.unitary.dagger (A.even.partι X) =
      A.unitary.dagger (A.even.partι X) :=
    A.evenProj_comp (A.even.part_prop X) _
  have h' : A.evenProj X ≫ A.unitary.dagger (A.evenProj X) = A.unitary.dagger (A.evenProj X) := by
    conv_lhs => arg 2; rw [evenProj, A.unitary.dagger_comp]
    conv_rhs => rw [evenProj, A.unitary.dagger_comp]
    rw [← Category.assoc, h]
  have h'' := congrArg A.unitary.dagger h'
  rw [A.unitary.dagger_comp, A.unitary.dagger_dagger] at h''
  exact h'.symm.trans h''

theorem whiskerLeft_evenProj {Z : A.carrier} (hZ : A.even.prop Z) (X : A.carrier) :
    Z ◁ A.evenProj X = A.evenProj (Z ⊗ X) := by
  have h1 : Z ◁ A.evenProj X ≫ A.evenProj (Z ⊗ X) = Z ◁ A.evenProj X := by
    rw [evenProj, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      A.comp_evenProj (A.even.prop_tensor _ _ hZ (A.even.part_prop X))]
  have h2 : Z ◁ A.evenProj X ≫ A.evenProj (Z ⊗ X) = A.evenProj (Z ⊗ X) := by
    rw [evenProj, evenProj, ← Category.assoc (Z ◁ _),
      A.even.whiskerLeft_part_comp hZ (A.even.part_prop _)]
  exact h1.symm.trans h2

theorem whiskerRight_evenProj {Z : A.carrier} (hZ : A.even.prop Z) (X : A.carrier) :
    A.evenProj X ▷ Z = A.evenProj (X ⊗ Z) := by
  have h1 : A.evenProj X ▷ Z ≫ A.evenProj (X ⊗ Z) = A.evenProj X ▷ Z := by
    rw [evenProj, comp_whiskerRight, Category.assoc,
      A.comp_evenProj (A.even.prop_tensor _ _ (A.even.part_prop X) hZ)]
  have h2 : A.evenProj X ▷ Z ≫ A.evenProj (X ⊗ Z) = A.evenProj (X ⊗ Z) := by
    rw [evenProj, evenProj, ← Category.assoc (_ ▷ Z),
      A.even.whiskerRight_part_comp hZ (A.even.part_prop _)]
  exact h1.symm.trans h2

/-- An object is odd if each of its simple constituents occurs in the product of an object of `B`
with the odd object. -/
def IsOdd (X : A.carrier) : Prop :=
  ∀ (S : A.carrier) [Simple S] (f : S ⟶ X), f ≠ 0 →
    ∃ (b : B) (g : S ⟶ A.incl.obj b ⊗ A.odd), g ≠ 0

/-- The objects of the extension: each simple constituent comes from `B` or is odd. -/
def inExtension : ObjectProperty A.carrier := fun X =>
  ∀ (S : A.carrier) [Simple S] (f : S ⟶ X), f ≠ 0 → A.even.prop S ∨ A.IsOdd S

end OddAmbient

end Canon

end
