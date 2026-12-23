import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModule
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.ModuleCat
import Canon.Other.Proofs.Lemmas.Category.Monoidal.DescentCenter
import Canon.Other.Proofs.Lemmas.Category.SplitSimpleFamily.Extension
import Canon.Other.Proofs.Lemmas.Category.VectCopower

/-!
# Vector spaces in the centre of a tensor category

Vector spaces map to the Drinfeld centre of every tensor category by a cocontinuous linear
monoidal functor carrying the line to the unit. It carries the symmetry to the braiding, and its
image centralizes every object of the centre.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w u

variable {k : Type w} [Field k]

/-- The line is the only simple vector space. -/
theorem VectorSpaces.isSplitSimpleFamily_line :
    IsSplitSimpleFamily k fun _ : Unit ↦ 𝟙_ (ModuleCat.{w} k) where
  simple _ := simple_self
  hasScalarEnd _ := ⟨⟨fun a b h ↦ by
      simpa using congr(($h).hom (1 : k)),
    fun f ↦ ⟨f.hom (1 : k), ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩⟩⟩
  hom_eq_zero i j h := absurd (Subsingleton.elim i j) h
  exists_iso S _ := ⟨(), nonempty_iso_self S⟩

attribute [local instance] unitPointMonoidal

/-- Cocontinuous linear functors out of vector spaces are given at the line. -/
theorem extendsAlong_line (E : TensorCat.{w, w, u} k) :
    ExtendsAlong (Discrete.functor fun _ : PUnit.{1} ↦ 𝟙_ (ModuleCat.{w} k)) (fun _ _ _ ↦ False)
      (fun G : ModuleCat.{w} k ⥤ E.carrier ↦ IsCocontinuousLinear k G) where
  exists_natIso hG hG' θ _ :=
    ⟨CocontinuousModule.extendIso hG hG' (θ.app ⟨.unit⟩),
      fun ⟨⟨⟩⟩ ↦ CocontinuousModule.extend_app_line hG hG' _⟩
  app_eq hG _ f g hf hg hfg p :=
    congr_app (CocontinuousModule.natTrans_ext hG
      (η := { app := f, naturality := fun _ _ u ↦ hf u })
      (θ := { app := g, naturality := fun _ _ u ↦ hg u }) (hfg ⟨.unit⟩)) p
  comp_tensorLeft e _ hG := hG.comp (E.isCocontinuousLinear_tensorLeft e)
  comp_tensorRight e _ hG := hG.comp (E.isCocontinuousLinear_tensorRight e)
  tensorLeft_comp p _ hG := ((BraidedTensorCat.vect k).isCocontinuousLinear_tensorLeft p).comp hG
  tensorRight_comp p _ hG := ((BraidedTensorCat.vect k).isCocontinuousLinear_tensorRight p).comp hG

/-- Vector spaces map to the centre of a tensor category, the line to the unit, carrying the
symmetry to the braiding and centralizing the whole centre. -/
theorem TensorCat.exists_scalars_centerFunctor (E : TensorCat.{w, w, u} k) :
    ∃ (R : ModuleCat.{w} k ⥤ DrinfeldCenter E.carrier) (_ : R.Monoidal),
      IsCocontinuousLinear k (R ⋙ DrinfeldCenter.forget E.carrier) ∧
      (∀ V W, μ R V W ≫ R.map (β_ W V).inv = (β_ (R.obj V) (R.obj W)).hom ≫ μ R W V) ∧
      ∀ (Z : DrinfeldCenter E.carrier) V,
        (β_ Z (R.obj V)).hom ≫ (β_ (R.obj V) Z).hom = 𝟙 _ := by
  have := E.isLocallyPresentable
  have := hasColimitsOfSize_of_isLocallyPresentable E.carrier
  obtain ⟨G, hG, hG'⟩ :=
    (VectorSpaces.isSplitSimpleFamily_line (k := k)).exists_cocontinuousLinear
      fun _ : Unit ↦ 𝟙_ E.carrier
  let F : Discrete PUnit.{1} ⥤ DrinfeldCenter E.carrier := Discrete.functor fun _ ↦ 𝟙_ _
  let box : Discrete PUnit.{1} ⥤ ModuleCat.{w} k := Discrete.functor fun _ ↦ 𝟙_ _
  let a : box ⋙ G ≅ F ⋙ DrinfeldCenter.forget E.carrier :=
    NatIso.ofComponents (fun _ ↦ (hG' ()).some) fun {X Y} f ↦ by
      obtain rfl : X = Y := Subsingleton.elim _ _
      obtain rfl : f = 𝟙 X := Subsingleton.elim _ _
      simp
  obtain ⟨R, _, θ, hθ, hR⟩ := (extendsAlong_line E).exists_centerFunctor (F := F) hG a
    (fun _ _ _ _ h ↦ h.elim) (fun _ _ _ _ h ↦ h.elim) (fun _ _ _ _ h ↦ h.elim)
  have := hθ
  refine ⟨R, ‹_›, hR, fun V W ↦ ?_, fun Z V ↦ ?_⟩
  · rw [show (β_ W V).inv = (β_ V W).hom from
      (cancel_mono (β_ W V).hom).1 (by rw [Iso.inv_hom_id, SymmetricCategory.symmetry])]
    exact (extendsAlong_line E).map_braiding (F := F)
      (fun x y ↦ eqToHom (Subsingleton.elim _ _))
      (fun x y ↦ by
        obtain rfl : x = ⟨.unit⟩ := Subsingleton.elim _ _
        obtain rfl : y = ⟨.unit⟩ := Subsingleton.elim _ _
        change (λ_ (𝟙_ _)).hom ≫ _ = (β_ (𝟙_ _) (𝟙_ _)).hom ≫ (λ_ (𝟙_ _)).hom
        simp [unitors_equal, unitors_inv_equal])
      (fun x y ↦ by
        obtain rfl : x = ⟨.unit⟩ := Subsingleton.elim _ _
        obtain rfl : y = ⟨.unit⟩ := Subsingleton.elim _ _
        change (λ_ (𝟙_ _)).hom ≫ _ = (β_ (𝟙_ _) (𝟙_ _)).hom ≫ (λ_ (𝟙_ _)).hom
        simp [F, unitors_equal, unitors_inv_equal])
      θ hR V W
  · refine DrinfeldCenter.hom_ext ((extendsAlong_line E).app_eq
      ((extendsAlong_line E).comp_tensorLeft Z.1 hR)
      ((extendsAlong_line E).comp_tensorLeft Z.1 hR)
      (fun V ↦ ((β_ Z (R.obj V)).hom ≫ (β_ (R.obj V) Z).hom).f) (fun V ↦ 𝟙 _)
      (fun {V V'} f ↦ congrArg (fun m ↦ m.f)
        (show Z ◁ R.map f ≫ _ ≫ _ = (_ ≫ _) ≫ Z ◁ R.map f by simp))
      (fun f ↦ (Category.comp_id _).trans (Category.id_comp _).symm) (fun x ↦ ?_) V)
    have key : ∀ {X : DrinfeldCenter E.carrier} (_ : X ≅ 𝟙_ _),
        (β_ Z X).hom ≫ (β_ X Z).hom = 𝟙 _ := fun {X} e ↦ by
      rw [← cancel_mono (Z ◁ e.hom), Category.assoc, ← BraidedCategory.braiding_naturality_left,
        ← BraidedCategory.braiding_naturality_right_assoc]
      simp
    exact congrArg (fun m ↦ m.f) (key (θ.app x))

end Canon
