/-
Natural transformations out of a cocontinuous functor on a locally presentable category form a
small type, and pointwise colimits of module functors are module functors.
-/
import Canon.CategoryTheory.Monoidal.Module.Transformation
import Canon.PrTensor.DeligneKelly
import Canon.TensorCat.BimoduleBalanced
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Lemmas on functors between module categories

* `Published5.small_natTrans`: the natural transformations `F ⟶ G` form a small type when `F`
  preserves small colimits and its source is locally presentable.
* `Published5.exists_leftLinear_of_isColimit`: a pointwise colimit of module functors is a
  module functor, in such a way that the legs of the colimit cocone are module transformations.
* `Published5.isLeftModuleTransformation_of_isColimit`: a natural transformation out of a
  pointwise colimit of module functors is a module transformation when its restrictions along
  the legs are.
-/

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- If `M` is locally presentable and `F : M ⥤ N` preserves small colimits, then the natural
transformations `F ⟶ G` form a small type: such a transformation is determined by its components
on a small set of objects of which every object is a colimit. -/
theorem small_natTrans {M : Type u₁} [Category.{v₁} M] [IsLocallyPresentable.{w} M]
    {N : Type u₂} [Category.{v₂} N] [LocallySmall.{w} N] (F G : M ⥤ N)
    [PreservesColimitsOfSize.{w, w} F] : Small.{w} (F ⟶ G) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} M
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator M κ
  refine small_of_injective (β := ∀ X : Subtype P, F.obj X.1 ⟶ G.obj X.1)
    (f := fun η X => η.app X.1) fun η θ h => ?_
  ext X
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
  refine (isColimitOfPreserves F p.isColimit).hom_ext fun j => ?_
  have hj := congrFun h ⟨_, p.prop_diag_obj j⟩
  simpa using hj =≫ G.map (p.ι.app j)

section PointwiseColimit

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
variable {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
variable {J : Type u₄} [Category.{v₄} J] {K : J ⥤ M ⥤ N} [∀ j, (K.obj j).LeftLinear C]
  {t : Cocone K} (ht : ∀ m : M, IsColimit (((evaluation M N).obj m).mapCocone t))

section Lineator

variable (hK : ∀ {i j : J} (f : i ⟶ j), (K.map f).IsLeftModuleTransformation C)
  [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)]

/-- The isomorphism `Q (c ⊙ₗ m) ≅ c ⊙ₗ Q m` for a pointwise colimit `Q` of module functors,
when the functor `c ⊙ₗ -` preserves the colimit. -/
noncomputable def colimitLineator (c : C) (m : M) :
    t.pt.obj (c ⊙ₗ m) ≅ c ⊙ₗ t.pt.obj m :=
  IsColimit.coconePointsIsoOfNatIso (ht (c ⊙ₗ m))
    (isColimitOfPreserves (actionLeft N c) (ht m))
    (NatIso.ofComponents (fun j => (Functor.LeftLinear.μₗIso (K.obj j) c m).symm)
      fun f => (hK f c m).symm)

/-- The isomorphism `Q (c ⊙ₗ m) ≅ c ⊙ₗ Q m` for a pointwise colimit `Q` of module functors, on the
legs of the colimit cocone. -/
theorem ι_colimitLineator (j : J) (c : C) (m : M) :
    (t.ι.app j).app (c ⊙ₗ m) ≫ (colimitLineator ht hK c m).hom =
      δₗ (K.obj j) c m ≫ c ⊴ₗ (t.ι.app j).app m :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom (ht (c ⊙ₗ m))
    (isColimitOfPreserves (actionLeft N c) (ht m)) _ j

include ht hK in
/-- A pointwise colimit of module functors is a module functor, and the legs of the colimit
cocone are module transformations, when the functors `c ⊙ₗ -` preserve the colimit. -/
theorem exists_leftLinear_of_isColimit :
    ∃ _ : t.pt.LeftLinear C, ∀ j,
      NatTrans.IsLeftModuleTransformation C (F := K.obj j) (G := t.pt) (t.ι.app j) := by
  refine ⟨TensorCat.leftLinearOfLineator t.pt (colimitLineator ht hK) (fun {c c'} f m => ?_)
    (fun c {m m'} f => ?_) (fun c c' m => ?_) (fun m => ?_), fun j c m =>
      (ι_colimitLineator ht hK j c m).symm⟩
  · refine (ht (c ⊙ₗ m)).hom_ext fun j => ?_
    have h := ι_colimitLineator ht hK j
    dsimp at h ⊢
    rw [← NatTrans.naturality_assoc, h, reassoc_of% (h c m), δₗ_naturality_left_assoc,
      ← action_exchange]
  · refine (ht (c ⊙ₗ m)).hom_ext fun j => ?_
    have h := ι_colimitLineator ht hK j
    dsimp at h ⊢
    rw [← NatTrans.naturality_assoc, h, reassoc_of% (h c m), δₗ_naturality_right_assoc,
      ← actionHomRight_comp, ← actionHomRight_comp, NatTrans.naturality]
  · refine (ht ((c ⊗ c') ⊙ₗ m)).hom_ext fun j => ?_
    have h := ι_colimitLineator ht hK j
    dsimp at h ⊢
    rw [reassoc_of% (h (c ⊗ c') m), ← NatTrans.naturality_assoc, reassoc_of% (h c (c' ⊙ₗ m)),
      ← actionHomRight_comp, h c' m]
    simp
  · refine (ht (𝟙_ C ⊙ₗ m)).hom_ext fun j => ?_
    have h := ι_colimitLineator ht hK j
    dsimp at h ⊢
    rw [reassoc_of% (h (𝟙_ C) m), ← NatTrans.naturality]
    simp

end Lineator

include ht in
/-- A natural transformation from a pointwise colimit of module functors to a module functor is
a module transformation as soon as its restrictions along the legs of the colimit are. -/
theorem isLeftModuleTransformation_of_isColimit [t.pt.LeftLinear C]
    (hι : ∀ j, NatTrans.IsLeftModuleTransformation C (F := K.obj j) (G := t.pt) (t.ι.app j))
    {G : M ⥤ N} [G.LeftLinear C] (η : t.pt ⟶ G)
    (hη : ∀ j, NatTrans.IsLeftModuleTransformation C (F := K.obj j) (t.ι.app j ≫ η)) :
    η.IsLeftModuleTransformation C := by
  intro c m
  refine (ht (c ⊙ₗ m)).hom_ext fun j => ?_
  have h := hη j c m
  have h' := hι j c m
  dsimp at h h' ⊢
  rw [← reassoc_of% h', ← actionHomRight_comp, h, Category.assoc]

end PointwiseColimit

/-- A small colimit of cocontinuous linear functors, formed in the category of all functors, is
a cocontinuous linear functor. -/
theorem isCocontinuousLinear_colimit {k : Type w} [Field k] {M : Type (w + 1)}
    [Category.{w} M] [Preadditive M] [Linear k M] {N : Type (w + 1)} [Category.{w} N]
    [Preadditive N] [Linear k N] [HasColimitsOfSize.{w, w} N] {J : Type w} [SmallCategory J]
    (K : J ⥤ M ⥤ N) (hK : ∀ j, PrTensor.IsCocontinuousLinear k (K.obj j)) :
    PrTensor.IsCocontinuousLinear k (colimit K) := by
  have hι (j : J) {m m' : M} (f : m ⟶ m') :
      (colimit.ι K j).app m ≫ (colimit K).map f = (K.obj j).map f ≫ (colimit.ι K j).app m' :=
    ((colimit.ι K j).naturality f).symm
  have hext {m : M} {n : N} {f g : (colimit K).obj m ⟶ n}
      (h : ∀ j, (colimit.ι K j).app m ≫ f = (colimit.ι K j).app m ≫ g) : f = g :=
    (isColimitOfPreserves ((evaluation M N).obj m) (colimit.isColimit K)).hom_ext h
  refine ⟨⟨fun {m m' f g} => hext fun j => ?_⟩, ⟨fun {m m'} f r => hext fun j => ?_⟩, ?_⟩
  · have := (hK j).1
    rw [hι, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hι, hι]
  · have := (hK j).2.1
    rw [hι, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, hι]
  · have : PreservesColimitsOfSize.{w, w} K.flip :=
      preservesColimits_of_evaluation _ fun j =>
        have := (hK j).2.2
        preservesColimits_of_natIso (flipCompEvaluation K j).symm
    exact preservesColimits_of_natIso (colimitIsoFlipCompColim K).symm

end Published5
