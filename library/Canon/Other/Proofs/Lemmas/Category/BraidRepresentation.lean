import Canon.Other.Proofs.Category.Fusion.PropertyF
import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Braid.Artin.InvolutionQuotient
import Mathlib.CategoryTheory.Conj

/-!
# Properties of the braid group representations on tensor powers

Symmetric categories have finite braid group images, braided monoidal functors intertwine the
representations, and for semisimple linear categories property F agrees with finiteness of the
braid group images.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable [BraidedCategory C]

@[simp]
theorem tensorPowBraidRep_σ (X : C) {n : ℕ} (i : Fin (n - 1)) :
    tensorPowBraidRep X n (BraidGroup.σ i) = tensorPowBraiding X n i :=
  BraidGroup.lift_σ _ _ _ i

variable (k : Type*) [Semiring k] [Preadditive C] [Linear k C]

@[simp]
theorem homBraidRep_apply (X : C) (n : ℕ) (s : C) (b : BraidGroup n) (f : tensorPow X n ⟶ s) :
    homBraidRep k X n s b f = (tensorPowBraidRep X n b).inv ≫ f :=
  rfl

end

theorem tensorPowBraiding_mul_self [SymmetricCategory C] (X : C) :
    ∀ n i : ℕ, tensorPowBraiding X n i * tensorPowBraiding X n i = 1
  | 0, _ => mul_one _
  | 1, 0 => mul_one _
  | n + 2, 0 => by
    ext
    show (tensorPowBraiding X (n + 2) 0).hom ≫ (tensorPowBraiding X (n + 2) 0).hom = 𝟙 _
    simp [tensorPowBraiding, headBraiding, ← comp_whiskerRight_assoc]
  | n + 1, i + 1 => by
    have := congrArg ((tensorLeft X).mapAut _) (tensorPowBraiding_mul_self X n i)
    simp only [map_mul, map_one] at this
    exact this

/-- In a symmetric category every braid group acts through a finite group. -/
theorem hasFiniteBraidGroupImages_of_symmetric [SymmetricCategory C] :
    HasFiniteBraidGroupImages C :=
  fun X n => BraidGroup.finite_range_of_map_σ_mul_self _ fun i => by
    rw [tensorPowBraidRep_σ, tensorPowBraiding_mul_self]

variable [BraidedCategory C]

section Linear

variable (k : Type*) [Semiring k] [Preadditive C] [Linear k C]

theorem hasPropertyF_of_hasFiniteBraidGroupImages (h : HasFiniteBraidGroupImages C) :
    HasPropertyF C k := fun X n s _ => by
  have := h X n
  refine (Set.finite_range fun g : (tensorPowBraidRep X n).range =>
    Linear.leftComp k s g.1.inv).subset ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨⟨_, b, rfl⟩, rfl⟩

/-- In a semisimple category property F gives finite braid group images. -/
theorem hasFiniteBraidGroupImages_of_hasPropertyF [IsSemisimpleCategory C]
    (h : HasPropertyF C k) : HasFiniteBraidGroupImages C := fun X n => by
  obtain ⟨N, f, hf, c, ⟨hc⟩, ⟨e⟩⟩ :=
    IsSemisimpleCategory.isSemisimpleObject (tensorPow X n)
  have : ∀ j, Finite (Set.range (homBraidRep k X n (f j))) :=
    fun j => (h X n (f j) (hf j)).to_subtype
  let Φ (g : (tensorPowBraidRep X n).range) :
      (j : Fin N) → Set.range (homBraidRep k X n (f j)) := fun j =>
    ⟨Linear.leftComp k (f j) g.1.inv, g.2.choose, by
      ext φ
      simp [homBraidRep_apply, g.2.choose_spec]⟩
  refine Finite.of_injective Φ fun g₁ g₂ hg => ?_
  have key : g₁.1.inv ≫ e.hom = g₂.1.inv ≫ e.hom := hc.isLimit.hom_ext fun j => by
    have := congrArg (fun T => T.1 (e.hom ≫ c.π j.as)) (congrFun hg j.as)
    simpa [Φ, Category.assoc] using this
  exact Subtype.ext (Iso.symm_bijective.injective (Iso.ext ((cancel_mono e.hom).1 key)))

theorem hasPropertyF_iff_hasFiniteBraidGroupImages [IsSemisimpleCategory C] :
    HasPropertyF C k ↔ HasFiniteBraidGroupImages C :=
  ⟨hasFiniteBraidGroupImages_of_hasPropertyF k, hasPropertyF_of_hasFiniteBraidGroupImages k⟩

end Linear

section Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided]

/-- The comparison between the image of a tensor power and the tensor power of the image. -/
def mapTensorPowIso (X : C) : ∀ n, F.obj (tensorPow X n) ≅ tensorPow (F.obj X) n
  | 0 => (εIso F).symm
  | n + 1 => (μIso F X (tensorPow X n)).symm ≪≫ whiskerLeftIso (F.obj X) (mapTensorPowIso X n)

theorem map_headBraiding (X Y : C) :
    F.map (headBraiding X Y).hom ≫ δ F X (X ⊗ Y) ≫ F.obj X ◁ δ F X Y =
      δ F X (X ⊗ Y) ≫ F.obj X ◁ δ F X Y ≫ (headBraiding (F.obj X) (F.obj Y)).hom := by
  simp only [headBraiding, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Functor.map_comp,
    Category.assoc, Functor.OplaxMonoidal.associativity_inv_assoc,
      ← Functor.OplaxMonoidal.associativity]
  rw [← δ_natural_left_assoc, ← comp_whiskerRight_assoc, Functor.map_braiding]
  simp

theorem map_tensorPowBraiding (X : C) : ∀ n i : ℕ,
    F.map (tensorPowBraiding X n i).hom ≫ (mapTensorPowIso F X n).hom =
      (mapTensorPowIso F X n).hom ≫ (tensorPowBraiding (F.obj X) n i).hom
  | 0, _ => by
    show F.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    simp
  | 1, 0 => by
    show F.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    simp
  | n + 2, 0 => by
    show F.map (headBraiding X (tensorPow X n)).hom ≫ δ F X (X ⊗ tensorPow X n) ≫
        F.obj X ◁ (δ F X (tensorPow X n) ≫ F.obj X ◁ (mapTensorPowIso F X n).hom) =
      (δ F X (X ⊗ tensorPow X n) ≫
        F.obj X ◁ (δ F X (tensorPow X n) ≫ F.obj X ◁ (mapTensorPowIso F X n).hom)) ≫
          (headBraiding (F.obj X) (tensorPow (F.obj X) n)).hom
    simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (map_headBraiding F X (tensorPow X n)), headBraiding_naturality]
  | n + 1, i + 1 => by
    show F.map (X ◁ (tensorPowBraiding X n i).hom) ≫
        δ F X (tensorPow X n) ≫ F.obj X ◁ (mapTensorPowIso F X n).hom =
      (δ F X (tensorPow X n) ≫ F.obj X ◁ (mapTensorPowIso F X n).hom) ≫
        F.obj X ◁ (tensorPowBraiding (F.obj X) n i).hom
    rw [Category.assoc, ← whiskerLeft_comp, ← map_tensorPowBraiding X n i, whiskerLeft_comp,
      δ_natural_right_assoc]

theorem map_tensorPowBraidRep (X : C) (n : ℕ) (b : BraidGroup n) :
    (mapTensorPowIso F X n).conjAut (F.mapAut _ (tensorPowBraidRep X n b)) =
      tensorPowBraidRep (F.obj X) n b := by
  have : (mapTensorPowIso F X n).conjAut.toMonoidHom.comp
      ((F.mapAut _).comp (tensorPowBraidRep X n)) = tensorPowBraidRep (F.obj X) n := by
    ext i
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, tensorPowBraidRep_σ,
      Iso.conjAut_apply, Iso.trans_hom, Iso.symm_hom]
    change (mapTensorPowIso F X n).inv ≫ F.map (tensorPowBraiding X n i).hom ≫
      (mapTensorPowIso F X n).hom = _
    simp [map_tensorPowBraiding]
  exact DFunLike.congr_fun this b

/-- Finiteness of braid group images descends along faithful braided functors. -/
theorem hasFiniteBraidGroupImages_of_faithful [F.Faithful] (h : HasFiniteBraidGroupImages D) :
    HasFiniteBraidGroupImages C := fun X n => by
  have := h (F.obj X) n
  let g : (tensorPowBraidRep X n).range → (tensorPowBraidRep (F.obj X) n).range := fun a =>
    ⟨(mapTensorPowIso F X n).conjAut (F.mapAut _ a.1), a.2.choose, by
      rw [← map_tensorPowBraidRep, a.2.choose_spec]⟩
  refine Finite.of_injective g fun a₁ a₂ e => Subtype.ext ?_
  have e' := (mapTensorPowIso F X n).conjAut.injective (congrArg Subtype.val e)
  exact Iso.ext (F.map_injective (congrArg Iso.hom e'))

end Functor

end Canon
