/-
The centre acts fully on an invertible bimodule category.
-/
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralFactors
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv
import Canon.Lemmas.TensorCat.Picard.InvertibleSemisimple

/-!
# The centre acts fully on an invertible bimodule category

Let `M` and `N` be bimodule categories over a fusion category `C` with `M ⊠_C N` and `N ⊠_C M`
both the regular bimodule category. A bimodule transformation between the actions of two
central objects on `M` induces one on `C`, which is given by a morphism of the centre; since
`- ⊠ n` is faithful for a suitable `n`, the same morphism gives the transformation on `M`.

* `TensorCat.FinBimodCat.exists_actCenterMap_regular`,
  `TensorCat.FinBimodCat.exists_actCenterRightMap_regular`: the transformations on `C`.
* `TensorCat.FinBimodCat.Composite.exists_faithful_left`,
  `TensorCat.FinBimodCat.Composite.exists_faithful_right`: multiplication by some object is
  faithful.
* `TensorCat.FinBimodCat.IsInvertible.exists_actCenterMap`,
  `TensorCat.FinBimodCat.IsInvertible.exists_actCenterRightMap`: the transformations on `M`.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.LaxRightLinear

universe w v u

variable {k : Type w} [Field k]

section Regular

variable {C : FinTensorCat.{w, v, u} k}

/-- Transformations between the left actions of central objects on `C` come from the centre. -/
theorem exists_actCenterMap_regular {z z' : Center C.carrier}
    (γ : (regular C).actCenterObj z ⟶ (regular C).actCenterObj z') :
    ∃ f : z ⟶ z', (regular C).actCenterMap f = γ := by
  have : ∀ X : C.carrier, PreservesFiniteColimits (tensorLeft X) := fun X =>
    (C.tensor_bilinear.1 X).2.2
  obtain ⟨f, hf⟩ := (RegularEnd.ofCenter (C := C.carrier) k).map_surjective
    (⟨γ.1, fun c m => γ.2.1 c m, fun m d => γ.2.2 m d⟩ :
      RegularEnd.centerMul k z ⟶ RegularEnd.centerMul k z')
  exact ⟨f, BimoduleFunctor.hom_ext (congrArg Subtype.val hf)⟩

/-- Transformations between the right actions of central objects on `C` come from the centre. -/
theorem exists_actCenterRightMap_regular {z z' : Center C.carrier}
    (γ : (regular C).actCenterRightObj z ⟶ (regular C).actCenterRightObj z') :
    ∃ f : z ⟶ z', (regular C).actCenterRightMap f = γ := by
  let η : ∀ m : C.carrier, m ⊗ z.1 ⟶ m ⊗ z'.1 := fun m => γ.1.app m
  have hnat : ∀ {m m' : C.carrier} (g : m ⟶ m'), g ▷ z.1 ≫ η m' = η m ≫ g ▷ z'.1 :=
    fun g => γ.1.naturality g
  have hl : ∀ c m : C.carrier, (α_ c m z.1).hom ≫ c ◁ η m = η (c ⊗ m) ≫ (α_ c m z'.1).hom :=
    fun c m => γ.2.1 c m
  have hr : ∀ m d : C.carrier,
      ((α_ m d z.1).hom ≫ m ◁ (z.2.β d).inv ≫ (α_ m z.1 d).inv) ≫ η m ▷ d =
        η (m ⊗ d) ≫ (α_ m d z'.1).hom ≫ m ◁ (z'.2.β d).inv ≫ (α_ m z'.1 d).inv :=
    fun m d => γ.2.2 m d
  let f : z.1 ⟶ z'.1 := (λ_ z.1).inv ≫ η (𝟙_ C.carrier) ≫ (λ_ z'.1).hom
  have hη : ∀ m : C.carrier, η m = m ◁ f := fun m => by
    rw [← cancel_epi ((ρ_ m).hom ▷ z.1), hnat, ← cancel_mono ((ρ_ m).inv ▷ z'.1)]
    have h := hl m (𝟙_ C.carrier)
    rw [← Iso.comp_inv_eq] at h
    have t : (ρ_ m).hom ▷ z.1 ≫ m ◁ (λ_ z.1).inv = (α_ m (𝟙_ C.carrier) z.1).hom := by
      simp [← MonoidalCategory.triangle]
    simp [f, ← h, reassoc_of% t]
  have hc : ∀ d : C.carrier, (z.2.β d).inv ≫ f ▷ d = d ◁ f ≫ (z'.2.β d).inv := fun d => by
    have h := hr (𝟙_ C.carrier) d
    rw [hη, hη, MonoidalCategory.tensor_whiskerLeft] at h
    refine (whiskerLeft_iff _ _).1 ?_
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      ← cancel_mono (α_ _ z'.1 d).inv, ← cancel_epi (α_ _ d z.1).hom]
    simpa using h
  refine ⟨⟨f, fun d => ?_⟩, BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => (hη m).symm))⟩
  rw [← cancel_epi (z.2.β d).inv, reassoc_of% (hc d), Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

end Regular

section Invertible

variable {C : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C C}

omit [Field k] in
/-- A morphism is determined by its image under the action of an object with a map to the unit
that splits. -/
theorem eq_of_actionHomLeft_split {A X : Type*} [Category* A] [MonoidalCategory A]
    [Category* X] [MonoidalRightAction A X] {q : A} (π : q ⟶ 𝟙_ A) [IsSplitEpi π] {x y : X}
    {f g : x ⟶ y} (h : f ⊵ᵣ q = g ⊵ᵣ q) : f = g := by
  have h' := congrArg (fun t => t ≫ y ⊴ᵣ π) h
  simp only [← MonoidalRightAction.action_exchange] at h'
  have hs : IsSplitEpi (x ⊴ᵣ π) :=
    IsSplitEpi.mk' ⟨x ⊴ᵣ section_ π, by
      rw [← MonoidalRightAction.actionHomRight_comp, IsSplitEpi.id,
        MonoidalRightAction.actionHomRight_id]⟩
  have h₁ := (cancel_epi _).1 h'
  simpa using h₁

omit [Field k] in
/-- The same for an action on the left. -/
theorem eq_of_actionHomRight_split {A X : Type*} [Category* A] [MonoidalCategory A]
    [Category* X] [MonoidalLeftAction A X] {q : A} (π : q ⟶ 𝟙_ A) [IsSplitEpi π] {x y : X}
    {f g : x ⟶ y} (h : q ⊴ₗ f = q ⊴ₗ g) : f = g := by
  have h' := congrArg (fun t => t ≫ π ⊵ₗ y) h
  simp only [MonoidalLeftAction.action_exchange] at h'
  have hs : IsSplitEpi (π ⊵ₗ x) :=
    IsSplitEpi.mk' ⟨section_ π ⊵ₗ x, by
      rw [← MonoidalLeftAction.comp_actionHomLeft, IsSplitEpi.id,
        MonoidalLeftAction.id_actionHomLeft]⟩
  simpa using (cancel_epi _).1 h'

namespace Composite

variable [IsFusion k C.carrier] (cP : Composite M N (regular C))
  (cQ : Composite N M (regular C))

include cQ in
/-- Multiplication by some object of the inverse is faithful on the right. -/
theorem exists_faithful_left : ∃ n : N.carrier, (cP.functor.functor.flip.obj n).Faithful := by
  obtain ⟨a, -, ⟨-, -, -, -, e, he, -⟩, -, -⟩ := exists_isAssociator cP (leftUnit M) cQ
    (rightUnit M)
  obtain ⟨W, Y, π₀, hπ⟩ := cQ.exists_epi_pure (𝟙_ C.carrier : (regular C).carrier)
  let q : C.carrier := (cQ.functor.functor.obj W).obj Y
  let π : q ⟶ 𝟙_ C.carrier := π₀
  have : Epi π := hπ
  have : IsSplitEpi π := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k π
  refine ⟨W, ⟨fun {m m'} f g h => eq_of_actionHomLeft_split π ?_⟩⟩
  have hf := he f (𝟙 W) (𝟙 Y)
  have hg := he g (𝟙 W) (𝟙 Y)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, NatTrans.id_app] at hf hg
  refine (cancel_epi (e m W Y).hom).1 (hf.symm.trans (Eq.trans ?_ hg))
  exact congrArg (fun t => a.toFunctor.map (((leftUnit M).functor.functor.map t).app Y) ≫ _) h

include cP cQ in
/-- Multiplication by some object of the inverse is faithful on the left. -/
theorem exists_faithful_right : ∃ n : N.carrier, (cQ.functor.functor.obj n).Faithful := by
  obtain ⟨a, a', ⟨-, -, -, -, e, he, -⟩, ⟨i⟩, -⟩ := exists_isAssociator cP (leftUnit M) cQ
    (rightUnit M)
  obtain ⟨Y, W, π₀, hπ⟩ := cP.exists_epi_pure (𝟙_ C.carrier : (regular C).carrier)
  let q : C.carrier := (cP.functor.functor.obj Y).obj W
  let π : q ⟶ 𝟙_ C.carrier := π₀
  have : Epi π := hπ
  have : IsSplitEpi π := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k π
  refine ⟨W, ⟨fun {m m'} f g h => eq_of_actionHomRight_split π ?_⟩⟩
  have hf := he (𝟙 Y) (𝟙 W) f
  have hg := he (𝟙 Y) (𝟙 W) g
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, NatTrans.id_app] at hf hg
  have h' := congrArg (fun t => (e Y W m).hom ≫ ((rightUnit M).functor.functor.obj Y).map t) h
  have ha := (cancel_mono (e Y W m').hom).1 (hf.trans (h'.trans hg.symm))
  have hi : ∀ {x y : M.carrier} (t : x ⟶ y),
      a'.toFunctor.map (a.toFunctor.map t) ≫ i.hom.1.app y = i.hom.1.app x ≫ t :=
    fun t => i.hom.1.naturality t
  have : IsIso (i.hom.1.app (q ⊙ₗ m)) :=
    ⟨i.inv.1.app (q ⊙ₗ m), congrArg (fun η => η.1.app (q ⊙ₗ m)) i.hom_inv_id,
      congrArg (fun η => η.1.app (q ⊙ₗ m)) i.inv_hom_id⟩
  exact (@cancel_epi _ _ _ _ _ (i.hom.1.app (q ⊙ₗ m)) inferInstance _ _).1 ((hi _).symm.trans
    ((congrArg (fun t => a'.toFunctor.map t ≫ _) ha).trans (hi _)))

end Composite

namespace IsInvertible

variable [IsFusion k C.carrier] (hM : M.IsInvertible)

include hM in
/-- Transformations between the left actions of central objects on an invertible bimodule
category come from the centre. -/
theorem exists_actCenterMap {z z' : Center C.carrier}
    (η : M.actCenterObj z ⟶ M.actCenterObj z') : ∃ f : z ⟶ z', M.actCenterMap f = η := by
  obtain ⟨N, ⟨cP⟩, ⟨cQ⟩⟩ := hM
  obtain ⟨n, hn⟩ := cP.exists_faithful_left cQ
  obtain ⟨γ, hγ⟩ := (cP.isInducedIso_actCenter z).exists_hom (cP.isInducedIso_actCenter z') η
    (𝟙 (𝟙 N))
  obtain ⟨f, hf⟩ := exists_actCenterMap_regular γ
  refine ⟨f, BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => hn.map_injective ?_))⟩
  refine (cancel_epi (cP.actCenterComparison z m n).hom).1 ?_
  refine Eq.trans (μₗ_naturality_left (cP.functor.functor.flip.obj n) f.f m).symm ?_
  refine (congrArg (fun t => t.1.app ((cP.functor.functor.obj m).obj n) ≫
    (cP.actCenterComparison z' m n).hom) hf).trans ((hγ m n).trans ?_)
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id _))

include hM in
/-- Transformations between the right actions of central objects on an invertible bimodule
category come from the centre. -/
theorem exists_actCenterRightMap {z z' : Center C.carrier}
    (η : M.actCenterRightObj z ⟶ M.actCenterRightObj z') :
    ∃ f : z ⟶ z', M.actCenterRightMap f = η := by
  obtain ⟨N, ⟨cP⟩, ⟨cQ⟩⟩ := hM
  obtain ⟨n, hn⟩ := cP.exists_faithful_right cQ
  obtain ⟨γ, hγ⟩ := (cQ.isInducedIso_actCenterRight z).exists_hom
    (cQ.isInducedIso_actCenterRight z') (𝟙 (𝟙 N)) η
  obtain ⟨f, hf⟩ := exists_actCenterRightMap_regular γ
  refine ⟨f, BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => hn.map_injective ?_))⟩
  refine (cancel_epi (cQ.actCenterRightComparison z n m).hom).1 ?_
  refine Eq.trans (μᵣ_naturality_right (cQ.functor.functor.obj n) m f.f).symm ?_
  refine (congrArg (fun t => t.1.app ((cQ.functor.functor.obj n).obj m) ≫
    (cQ.actCenterRightComparison z' n m).hom) hf).trans ((hγ n m).trans ?_)
  exact congrArg (_ ≫ ·) (cQ.map_id_app_comp _)

end IsInvertible

end Invertible

end TensorCat.FinBimodCat
