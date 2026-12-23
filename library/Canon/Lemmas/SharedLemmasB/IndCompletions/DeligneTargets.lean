/-
Deligne tensor products of finite linear abelian categories are universal for all finitely
cocomplete targets.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyGenerators
import Canon.Lemmas.HigherFusion.GappedBoundary.FiniteModulesDeligneKelly
import Canon.Lemmas.TensorCat.Finite.DeligneHom
import Canon.Lemmas.TensorCat.RelativeDeligneUnit

/-!
# Two universal properties of a product of finite linear abelian categories

`TensorCat.IsDeligneTensorProduct` tests a functor of two variables on abelian targets and on all
natural transformations, `TensorCat.IsDeligneKellyProduct` on finitely cocomplete targets and on
natural isomorphisms.

* `isEquivalence_of_isDeligneKellyProduct`: for a Deligne–Kelly product all natural transformations
  are as good as the isomorphisms.
* `isEquivalence_postcompBilinear`: a Deligne tensor product of finite linear abelian categories is
  universal for every finitely cocomplete target.
* `isDeligneKellyProduct_iff`: for finite linear abelian categories the two notions agree.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits TensorProduct TensorCat FiniteModules

namespace SharedLemmasB.IndCompletions

variable {k : Type w} [Field k]

section Kelly

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- Composition with a Deligne–Kelly product is an equivalence of the categories of functors with
all natural transformations. -/
theorem isEquivalence_of_isDeligneKellyProduct {T : M ⥤ N ⥤ P}
    (h : TensorCat.IsDeligneKellyProduct k T) (L : Type u) [Category.{v} L] [Preadditive L]
    [Linear k L] [HasFiniteColimits L] : (postcompBilinear k L T h.rexBifunctor).IsEquivalence := by
  have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := L)
  refine
    { faithful := ⟨fun {F G} η η' e => ObjectProperty.hom_ext _ ?_⟩
      full := ⟨fun {F G} β => ?_⟩
      essSurj := ⟨fun F => ?_⟩ }
  · exact HigherFusion.natTrans_ext_of_isDeligneKellyProduct h F.property G.property fun m n =>
      congrArg (fun t => (t.hom.app m).app n) e
  · obtain ⟨η, hη⟩ :=
      HigherFusion.exists_natTrans_of_isDeligneKellyProduct h F.property G.property β.hom
    refine ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ ?_⟩
    ext m n
    exact hη m n
  · obtain ⟨G, hG, ⟨e⟩⟩ :=
      HigherFusion.exists_factorization_of_isDeligneKellyProduct h F.obj F.property
    exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

end Kelly

variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- A Deligne tensor product of finite linear abelian categories is universal for every finitely
cocomplete linear target. -/
theorem isEquivalence_postcompBilinear {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T)
    (L : Type (w + 1)) [Category.{w} L] [Preadditive L] [Linear k L] [HasFiniteColimits L] :
    (postcompBilinear k L T h.isRightExactBilinear).IsEquivalence := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, h₁, h₂, he, ⟨θ⟩⟩ := h.exists_equivalence_fgModuleCat
  have hT := isRightExactBilinear_tensorFunctor k (A := A) (B := B)
  have := isEquivalence_of_isDeligneKellyProduct
    (HigherFusion.isDeligneKellyProduct_tensorFunctor k A B) L
  have := restrictBilinear_isEquivalence e₁.functor h₁ e₂.functor h₂ L
  have := precompRightExactLinear_isEquivalence e.functor he L
  have := Functor.isEquivalence_of_iso
    (postcompBilinearRestrictIso _ hT e₁.functor h₁ e₂.functor h₂ L).symm
  have := Functor.isEquivalence_of_iso
    (postcompBilinearCompIso _ (hT.precomp h₁ h₂) e.functor he L).symm
  exact Functor.isEquivalence_of_iso
    (postcompBilinearIsoOfIso θ ((hT.precomp h₁ h₂).postcomp he) h.isRightExactBilinear L)

/-- For finite linear abelian categories the Deligne–Kelly products are the Deligne tensor
products. -/
theorem isDeligneKellyProduct_iff {T : M ⥤ N ⥤ P} :
    TensorCat.IsDeligneKellyProduct k T ↔ IsDeligneTensorProduct k T := by
  have key : ∀ {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q] {S : M ⥤ N ⥤ Q},
      IsDeligneTensorProduct k S → TensorCat.IsDeligneKellyProduct k S := fun {Q} _ _ _ {S} h =>
    { hasFiniteColimits := by
        obtain ⟨a, ha⟩ := h.abelian
        infer_instance
      rexBifunctor := h.isRightExactBilinear
      isEquivalence := fun L _ _ _ _ =>
        have := isEquivalence_postcompBilinear h L
        (postcompBilinear k L S h.isRightExactBilinear).asEquivalence.core.isEquivalence_functor }
  refine ⟨fun h => ?_, key⟩
  obtain ⟨Q, _, _, _, S, -, hS⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k M N
  have := h.hasFiniteColimits
  have := (key hS).hasFiniteColimits
  obtain ⟨G, hG, ⟨e⟩⟩ :=
    HigherFusion.exists_factorization_of_isDeligneKellyProduct (key hS) T h.rexBifunctor
  have hL : ∀ (L : Type (w + 1)) [Category.{w} L] [Preadditive L] [Linear k L]
      [HasFiniteColimits L], (precompRightExactLinear G hG L).IsEquivalence := fun L _ _ _ _ => by
    have := isEquivalence_postcompBilinear hS L
    have := isEquivalence_of_isDeligneKellyProduct h L
    have := Functor.isEquivalence_of_iso
      (postcompBilinearIsoOfIso e (hS.isRightExactBilinear.postcomp hG) h.rexBifunctor L).symm
    have := Functor.isEquivalence_of_iso
      (postcompBilinearCompIso _ hS.isRightExactBilinear G hG L)
    exact Functor.isEquivalence_of_comp_right _ (postcompBilinear k L S hS.isRightExactBilinear)
  have := hL Q
  have := hL P
  have := isEquivalence_of_precompRightExactLinear G hG inferInstance inferInstance inferInstance
  exact (hS.postcomp_of_isEquivalence G hG).of_iso e

end SharedLemmasB.IndCompletions
