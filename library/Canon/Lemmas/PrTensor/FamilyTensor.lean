/-
Families of objects of a tensor category with the tensor product computed degree by degree,
and functors of two variables on families.
-/
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.Family
import Canon.PrTensor.Basic
import Canon.PrTensor.DeligneKelly
import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Families in a tensor category

For a type `I` and a monoidal category `A`, the families `Discrete I ⥤ A` of objects of `A`
indexed by `I` carry Mathlib's monoidal structure of a functor category: the tensor product,
the unit and, for a braided `A`, the braiding are computed degree by degree. This is the
product of copies of `A` indexed by `I`.

* `PrTensorLemmas.isPrTensor_discrete_functor`: the families in a tensor category in the
  presentable setting, with pullbacks, form a tensor category in the presentable setting.
* `PrTensorLemmas.exists_end_unit_discrete_functor_ne_smul`: the unit object of the families
  indexed by a type with two distinct elements has an endomorphism that is not a scalar.
* `PrTensorLemmas.familyProd F I`: for a functor of two variables `F : A × B ⥤ P`, the
  functor of two variables `((X i), b) ↦ (F (X i, b))` on families. It is monoidal when `F`
  is (`PrTensorLemmas.familyProdMonoidal`), braided for the componentwise braiding when `F` is
  (`PrTensorLemmas.isProdBraided_familyProd`), and its curried form is isomorphic to the
  functor obtained from the curried form of `F` by composing with the families in the first
  variable (`PrTensorLemmas.curryFamilyProdIso`).
* `PrTensorLemmas.isDeligneKellyProduct_of_iso`: exhibiting a Deligne–Kelly product is
  invariant under isomorphism of functors of two variables.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe w v₁ v₂ v₃ u₁ u₂ u₃ u

section IsPrTensor

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A]

/-- The tensor product of functors into a monoidal category with additive tensor product,
computed objectwise, is additive in each variable. -/
theorem monoidalPreadditive_functor (C : Type*) [Category* C] [MonoidalPreadditive A] :
    MonoidalPreadditive (C ⥤ A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros; ext x; exact MonoidalPreadditive.whiskerLeft_zero
  · intros; ext x; exact MonoidalPreadditive.zero_whiskerRight
  · intros; ext x; exact MonoidalPreadditive.whiskerLeft_add _ _
  · intros; ext x; exact MonoidalPreadditive.add_whiskerRight _ _

/-- The tensor product of functors into a monoidal category with linear tensor product,
computed objectwise, is linear in each variable. -/
theorem monoidalLinear_functor (C : Type*) [Category* C] [MonoidalPreadditive A]
    [MonoidalLinear k A] :
    letI := monoidalPreadditive_functor A C
    MonoidalLinear k (C ⥤ A) := by
  let _ := monoidalPreadditive_functor A C
  refine ⟨?_, ?_⟩
  · intros; ext x; exact MonoidalLinear.whiskerLeft_smul _ _ _
  · intros; ext x; exact MonoidalLinear.smul_whiskerRight _ _ _

/-- The families, indexed by a small type, of objects of a tensor category in the presentable
setting with pullbacks form, with the tensor product computed degree by degree, a tensor
category in the presentable setting. -/
theorem isPrTensor_discrete_functor (I : Type u) [h : IsPrTensor k A] [HasPullbacks A] :
    IsPrTensor k (Discrete I ⥤ A) := by
  have := h.locallyPresentable
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  have hc : HasColimitsOfSize.{u, u} A := by
    obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (C := A)
    infer_instance
  refine ⟨isLocallyPresentable_discrete_functor I A, monoidalPreadditive_functor A _,
    monoidalLinear_functor k A _, fun X => ?_, fun X => ?_⟩
  · refine preservesColimits_of_evaluation _ fun i => ?_
    have := h.preservesColimits_tensorLeft (X.obj i)
    let e : (evaluation (Discrete I) A).obj i ⋙ tensorLeft (X.obj i) ≅
        tensorLeft X ⋙ (evaluation (Discrete I) A).obj i :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp)
    exact preservesColimits_of_natIso e
  · refine preservesColimits_of_evaluation _ fun i => ?_
    have := h.preservesColimits_tensorRight (X.obj i)
    let e : (evaluation (Discrete I) A).obj i ⋙ tensorRight (X.obj i) ≅
        tensorRight X ⋙ (evaluation (Discrete I) A).obj i :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp)
    exact preservesColimits_of_natIso e

/-- The unit object of the families indexed by a type with two distinct elements is not
simple when the unit object of `A` is not zero: the endomorphism that is the identity in one
degree and zero in the others is not a scalar multiple of the identity. -/
theorem exists_end_unit_discrete_functor_ne_smul {I : Type w} {i j : I} (hij : i ≠ j)
    (h : 𝟙 (𝟙_ A) ≠ 0) :
    ∃ f : 𝟙_ (Discrete I ⥤ A) ⟶ 𝟙_ (Discrete I ⥤ A), ∀ c : k, f ≠ c • 𝟙 _ := by
  classical
  refine ⟨Discrete.natTrans fun x => if x.as = i then 𝟙 (𝟙_ A) else 0, fun c hc => ?_⟩
  have h₁ := congrArg (fun t => NatTrans.app t (Discrete.mk i)) hc
  have h₂ := congrArg (fun t => NatTrans.app t (Discrete.mk j)) hc
  simp only [Discrete.natTrans_app, if_true] at h₁ h₂
  rw [if_neg (Ne.symm hij)] at h₂
  have h₃ : c • 𝟙 (𝟙_ A) = 0 := h₂.symm
  exact h (h₁.trans h₃)

end IsPrTensor

section FamilyProd

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {P : Type u₃} [Category.{v₃} P]

/-- For a functor of two variables `F : A × B ⥤ P` and a type `I`, the functor of two
variables that sends a family `(X i)` of objects of `A` indexed by `I` and an object `b` of
`B` to the family `(F (X i, b))`. -/
@[simps]
def familyProd (F : A × B ⥤ P) (I : Type w) : (Discrete I ⥤ A) × B ⥤ Discrete I ⥤ P where
  obj p :=
    { obj := fun i => F.obj (p.1.obj i, p.2)
      map := fun f => F.map (Prod.mkHom (p.1.map f) (𝟙 p.2))
      map_id := fun i => by
        rw [p.1.map_id]
        exact F.map_id _
      map_comp := fun f g => by
        rw [← F.map_comp]
        congr 1
        ext <;> simp }
  map φ :=
    { app := fun i => F.map (Prod.mkHom (φ.1.app i) φ.2)
      naturality := fun i j f => by
        dsimp only
        rw [← F.map_comp, ← F.map_comp]
        congr 1
        ext <;> simp }
  map_id p := by
    ext i
    exact F.map_id _
  map_comp φ ψ := by
    ext i
    dsimp only [NatTrans.comp_app]
    rw [← F.map_comp]
    rfl

/-- The functor on families, in curried form, is the functor obtained from the curried form
of `F` by composing in the first variable. -/
def curryFamilyProdIso (F : A × B ⥤ P) (I : Type w) :
    Functor.curry.obj (familyProd F I) ≅
      ((Functor.curry.obj F).flip ⋙ Functor.whiskeringRight (Discrete I) A P).flip :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun b => NatIso.ofComponents
    (fun i => Iso.refl _) (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun g => by
      ext i
      exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun φ => by
      ext b i
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory P]

open Functor.LaxMonoidal in
/-- When `F` is monoidal for the componentwise tensor product of `A × B`, the functor on
families is monoidal for the tensor products computed degree by degree, with the unit
morphism and the tensorator of `F` in each degree. -/
@[instance_reducible]
noncomputable def familyProdMonoidal (F : A × B ⥤ P) [F.Monoidal] (I : Type w) :
    (familyProd F I).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := NatIso.ofComponents (fun _ => Functor.Monoidal.εIso F) (fun f => by
        change 𝟙 _ ≫ ε F = ε F ≫ F.map (𝟙 _)
        rw [F.map_id, Category.id_comp, Category.comp_id])
      μIso := fun p q => NatIso.ofComponents
        (fun i => Functor.Monoidal.μIso F (p.1.obj i, p.2) (q.1.obj i, q.2)) (fun {i j} f => by
          have h := μ_natural F (X := (p.1.obj i, p.2)) (Y := (p.1.obj j, p.2))
            (X' := (q.1.obj i, q.2)) (Y' := (q.1.obj j, q.2)) (Prod.mkHom (p.1.map f) (𝟙 p.2))
            (Prod.mkHom (q.1.map f) (𝟙 q.2))
          have e : (Prod.mkHom (p.1.map f) (𝟙 p.2) ⊗ₘ Prod.mkHom (q.1.map f) (𝟙 q.2) :
              ((p.1.obj i, p.2) ⊗ (q.1.obj i, q.2) : A × B) ⟶
                (p.1.obj j, p.2) ⊗ (q.1.obj j, q.2)) =
              Prod.mkHom ((p.1 ⊗ q.1).map f) (𝟙 (p.2 ⊗ q.2)) := by
            ext
            · rfl
            · exact id_tensorHom_id _ _
          rw [e] at h
          exact h)
      μIso_hom_natural_left := fun {X Y} f p => by
        ext i
        exact μ_natural_left F (X := (X.1.obj i, X.2)) (Y := (Y.1.obj i, Y.2))
          (Prod.mkHom (f.1.app i) f.2) (p.1.obj i, p.2)
      μIso_hom_natural_right := fun {X Y} p f => by
        ext i
        exact μ_natural_right F (X := (X.1.obj i, X.2)) (Y := (Y.1.obj i, Y.2))
          (p.1.obj i, p.2) (Prod.mkHom (f.1.app i) f.2)
      associativity := fun p q r => by
        ext i
        exact Functor.LaxMonoidal.associativity F (p.1.obj i, p.2) (q.1.obj i, q.2)
          (r.1.obj i, r.2)
      left_unitality := fun p => by
        ext i
        exact Functor.LaxMonoidal.left_unitality F (p.1.obj i, p.2)
      right_unitality := fun p => by
        ext i
        exact Functor.LaxMonoidal.right_unitality F (p.1.obj i, p.2) }

attribute [local instance] familyProdMonoidal

open Functor.LaxMonoidal in
/-- The tensorator of the functor on families is the tensorator of `F` in each degree. -/
@[simp]
theorem familyProd_μ_app (F : A × B ⥤ P) [F.Monoidal] (I : Type w)
    (p q : (Discrete I ⥤ A) × B) (i : Discrete I) :
    (μ (familyProd F I) p q).app i = μ F (p.1.obj i, p.2) (q.1.obj i, q.2) :=
  rfl

open Functor.LaxMonoidal in
/-- The unit morphism of the functor on families is the unit morphism of `F` in each
degree. -/
@[simp]
theorem familyProd_ε_app (F : A × B ⥤ P) [F.Monoidal] (I : Type w) (i : Discrete I) :
    (ε (familyProd F I)).app i = ε F :=
  rfl

/-- When `F` carries the pairs of braidings of `A` and of `B` to the braiding of `P`, the
functor on families does so for the braidings computed degree by degree. -/
theorem isProdBraided_familyProd [BraidedCategory A] [BraidedCategory B] [BraidedCategory P]
    (F : A × B ⥤ P) [F.Monoidal] (hF : TensorCat.IsProdBraided F) (I : Type w) :
    TensorCat.IsProdBraided (familyProd F I) := by
  intro X X' Y Y'
  ext i
  exact hF (X.obj i) (X'.obj i) Y Y'

end FamilyProd

section OfIso

variable (k : Type u) [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- A functor of two variables isomorphic to a cocontinuous bilinear functor is cocontinuous
bilinear. -/
theorem isCocontinuousBilinear_of_iso {T T' : M ⥤ N ⥤ P} (e : T ≅ T')
    (h : IsCocontinuousBilinear k T) : IsCocontinuousBilinear k T' :=
  ⟨fun X => isCocontinuousLinear_of_iso k (e.app X) (h.1 X),
    fun Y => isCocontinuousLinear_of_iso k (((flipFunctor M N P).mapIso e).app Y) (h.2 Y)⟩

/-- A functor of two variables isomorphic to one that exhibits a Deligne–Kelly product
exhibits a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_of_iso {T T' : M ⥤ N ⥤ P} (e : T ≅ T')
    (h : IsDeligneKellyProduct k T) : IsDeligneKellyProduct k T' where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear := isCocontinuousBilinear_of_iso k e h.isCocontinuousBilinear
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    let i : postcompBilinear k L T h.isCocontinuousBilinear ≅
        postcompBilinear k L T' (isCocontinuousBilinear_of_iso k e h.isCocontinuousBilinear) :=
      NatIso.ofComponents (fun G => ObjectProperty.isoMk _
        (Functor.isoWhiskerRight e ((Functor.whiskeringRight N P L).obj G.obj)))
        (fun {G G'} φ => InducedCategory.hom_ext (by
          ext m n
          exact (φ.hom.naturality ((e.hom.app m).app n)).symm))
    exact Functor.isEquivalence_of_iso i

end OfIso

end PrTensorLemmas
