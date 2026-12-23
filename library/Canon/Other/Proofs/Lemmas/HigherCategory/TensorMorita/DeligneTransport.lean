import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.PairBase
import Canon.Other.Proofs.Lemmas.Category.Monoidal.Descent
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.DeligneDerivation
import Mathlib.CategoryTheory.Equivalence

/-!
# Two Deligne products of finite tensor categories

Natural transformations and functors out of a Deligne product are determined by their values on
pairs. Two Deligne products, each with a monoidal functor of pairs to it, are therefore related by
a monoidal equivalence which carries one functor of pairs to the other.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w

variable {k : Type w} [Field k] {C D P P' : FiniteTensorCat.{w, w, w + 1} k}
  (box : C.carrier × D.carrierᴹᵒᵖ ⥤ P.carrier) (box' : C.carrier × D.carrierᴹᵒᵖ ⥤ P'.carrier)

theorem FiniteTensorCat.isRightExactLinear_tensorRight (X : P.carrier) :
    IsRightExactLinear k (tensorRight X) :=
  ⟨inferInstanceAs (tensorRight X).Additive, inferInstanceAs ((tensorRight X).Linear k),
    inferInstanceAs (PreservesFiniteColimits (tensorRight X))⟩

theorem FiniteTensorCat.isRightExactLinear_tensorLeft (X : P.carrier) :
    IsRightExactLinear k (tensorLeft X) :=
  ⟨inferInstanceAs (tensorLeft X).Additive, inferInstanceAs ((tensorLeft X).Linear k),
    inferInstanceAs (PreservesFiniteColimits (tensorLeft X))⟩

section Extension

variable (h : IsDeligneProduct k
    (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box)))
  {A : Type (w + 1)} [Category.{w} A] [Abelian A] [Linear k A] {G G' : P.carrier ⥤ A}
include h

/-- Natural families on a Deligne product that agree on pairs are equal. -/
theorem app_eq_of_isDeligneProduct (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (f g : ∀ p, G.obj p ⟶ G'.obj p)
    (hf : ∀ {p p'} (u : p ⟶ p'), G.map u ≫ f p' = f p ≫ G'.map u)
    (hg : ∀ {p p'} (u : p ⟶ p'), G.map u ≫ g p' = g p ≫ G'.map u)
    (hfg : ∀ x, f (box.obj x) = g (box.obj x)) (p : P.carrier) : f p = g p :=
  congr_app (natTrans_ext_of_isDeligneProduct box h hG hG'
    (α := { app := f, naturality := fun _ _ u => hf u })
    (β := { app := g, naturality := fun _ _ u => hg u })
    fun c d => hfg (c, MonoidalOpposite.mop d)) p

/-- A natural transformation on pairs extends to the Deligne product. -/
theorem exists_natTrans_of_isDeligneProduct (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G') (θ : box ⋙ G ⟶ box ⋙ G') :
    ∃ η : G ⟶ G', ∀ x, η.app (box.obj x) = θ.app x := by
  obtain ⟨η, hη⟩ := (h.map_bijective A G G' hG hG').2
    { app := fun c =>
        { app := fun d => θ.app (c, MonoidalOpposite.mop d)
          naturality := fun d d' g => θ.naturality ((𝟙 c, g.mop) :
            (c, MonoidalOpposite.mop d) ⟶ (c, MonoidalOpposite.mop d')) }
      naturality := fun c c' f => NatTrans.ext (funext fun d => θ.naturality
        ((f, 𝟙 (MonoidalOpposite.mop d)) :
          (c, MonoidalOpposite.mop d) ⟶ (c', MonoidalOpposite.mop d))) }
  exact ⟨η, fun x => congr_app (congr_app hη x.1) x.2.unmop⟩

/-- A natural isomorphism on pairs extends to the Deligne product. -/
theorem exists_natIso_of_isDeligneProduct (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G') (θ : box ⋙ G ≅ box ⋙ G') :
    ∃ η : G ≅ G', ∀ x, η.hom.app (box.obj x) = θ.hom.app x := by
  obtain ⟨η, hη⟩ := exists_natTrans_of_isDeligneProduct box h hG hG' θ.hom
  obtain ⟨η', hη'⟩ := exists_natTrans_of_isDeligneProduct box h hG' hG θ.inv
  refine ⟨⟨η, η', ?_, ?_⟩, hη⟩
  · refine natTrans_ext_of_isDeligneProduct box h hG hG fun c d => ?_
    rw [NatTrans.comp_app, hη, hη', Iso.hom_inv_id_app]
    rfl
  · refine natTrans_ext_of_isDeligneProduct box h hG' hG' fun c d => ?_
    rw [NatTrans.comp_app, hη, hη', Iso.inv_hom_id_app]
    rfl

end Extension

/-- Any two Deligne products are equivalent by a functor that identifies the pairs. -/
theorem exists_equivalence_of_isDeligneProduct
    (h : IsDeligneProduct k
      (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box)))
    (h' : IsDeligneProduct k
      (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box'))) :
    ∃ G : P'.carrier ⥤ P.carrier,
      G.IsEquivalence ∧ IsRightExactLinear k G ∧ Nonempty (box' ⋙ G ≅ box) := by
  obtain ⟨G, hG, ⟨α⟩⟩ :=
    exists_extension_of_isPairBilinear h' h.isRightExactBilinear
  obtain ⟨H, hH, ⟨β⟩⟩ :=
    exists_extension_of_isPairBilinear h h'.isRightExactBilinear
  obtain ⟨η, -⟩ := exists_natIso_of_isDeligneProduct box' h'
    (G := 𝟭 P'.carrier) (G' := G ⋙ H) ⟨inferInstance, inferInstance, inferInstance⟩ (hG.comp hH)
    (box'.rightUnitor ≪≫ β.symm ≪≫ Functor.isoWhiskerRight α.symm H ≪≫ Functor.associator _ _ _)
  obtain ⟨ε, -⟩ := exists_natIso_of_isDeligneProduct box h
    (G := H ⋙ G) (G' := 𝟭 P.carrier) (hH.comp hG) ⟨inferInstance, inferInstance, inferInstance⟩
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight β G ≪≫ α ≪≫ box.rightUnitor.symm)
  exact ⟨G, (CategoryTheory.Equivalence.mk G H η ε).isEquivalence_functor, hG, ⟨α⟩⟩

variable [box.Monoidal] [box'.Monoidal]

/-- A right exact linear functor between Deligne products that identifies the monoidal functors
of pairs is monoidal, compatibly with the identification. -/
theorem exists_monoidal_of_isDeligneProduct
    (h' : IsDeligneProduct k
      (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box')))
    {G : P'.carrier ⥤ P.carrier} (hG : IsRightExactLinear k G) (α : box' ⋙ G ≅ box) :
    ∃ _ : G.Monoidal,
      (∀ x y, μ G (box'.obj x) (box'.obj y) ≫ G.map (μ box' x y) ≫ α.hom.app (x ⊗ y) =
        (α.hom.app x ⊗ₘ α.hom.app y) ≫ μ box x y) ∧
      ε G ≫ G.map (ε box') ≫ α.hom.app (𝟙_ _) = ε box := by
  have hS : ExtendsAlong box' (fun _ _ _ ↦ False) (fun F : P'.carrier ⥤ P.carrier ↦
      IsRightExactLinear k F) :=
    { exists_natIso := fun hF hF' θ _ ↦ exists_natIso_of_isDeligneProduct box' h' hF hF' θ
      app_eq := fun hF hF' f g hf hg hfg p ↦
        app_eq_of_isDeligneProduct box' h' hF hF' f g hf hg hfg p
      comp_tensorLeft := fun X _ hF ↦ hF.comp (FiniteTensorCat.isRightExactLinear_tensorLeft X)
      comp_tensorRight := fun X _ hF ↦ hF.comp (FiniteTensorCat.isRightExactLinear_tensorRight X)
      tensorLeft_comp := fun X _ hF ↦ (FiniteTensorCat.isRightExactLinear_tensorLeft X).comp hF
      tensorRight_comp := fun X _ hF ↦ (FiniteTensorCat.isRightExactLinear_tensorRight X).comp hF }
  exact hS.exists_monoidal hG α (fun _ _ _ _ h ↦ h.elim) (fun _ _ _ _ h ↦ h.elim)

end Canon
