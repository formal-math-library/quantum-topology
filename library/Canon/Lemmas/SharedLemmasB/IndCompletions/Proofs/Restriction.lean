/-
A Deligne–Kelly product of ind-completions restricts to one of the completed categories.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Generation
import Canon.Lemmas.SharedLemmasB.IndCompletions.Products
import Canon.Lemmas.SharedLemmasB.IndCompletions.Proofs.Universal
import Canon.Lemmas.SharedLemmasB.Proofs.FinitelyPresentableProduct
import Canon.Lemmas.FoamCategories.Indization.Linear
import Canon.Lemmas.PrTensor.IndObjects

/-!
# Products of ind-completions and of the completed categories

Let `M`, `N` and `P` be the ind-completions of linear categories `M₀`, `N₀` and `P₀` with finite
colimits, and let `U : M × N → P` extend `T : M₀ × N₀ → P₀`.

* `isEquivalence_postcompBilinear_iff_of_extends`: for a cocomplete target the universal properties
  of `U` and `T` agree.
* `isDeligneKellyProduct_of_indCompletion`: when `U` is a product of presentable categories, `T` is
  a product of finitely cocomplete categories.
* `isDeligneKellyProduct_indCompletion_iff`: `U` is a product exactly when `T` is one.
-/

universe u

open CategoryTheory CategoryTheory.Limits PrTensor TensorCat

namespace SharedLemmasB.IndCompletions

/-- An ind-completion followed by an equivalence is an ind-completion. -/
theorem isIndCompletion_comp_equivalence {P₀ : Type (u + 1)} [Category.{u} P₀] {P : Type (u + 1)}
    [Category.{u} P] {K : P₀ ⥤ P} (hK : IsIndCompletion K) {P' : Type (u + 1)} [Category.{u} P']
    (E : P ≌ P') : IsIndCompletion (K ⋙ E.functor) := by
  have := hK.full
  have := hK.faithful
  have := hK.hasFilteredColimits
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := PrTensorLemmas.indCompletion_of_equivalence (K ⋙ E.functor) K
    E.symm (Functor.isoWhiskerLeft K E.unitIso.symm ≪≫ K.rightUnitor) hK.isFinitelyPresentable_obj
    hK.exists_isColimit
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

variable {k : Type u} [Field k]
variable {M₀ : Type (u + 1)} [Category.{u} M₀] [Preadditive M₀] [Linear k M₀]
variable {N₀ : Type (u + 1)} [Category.{u} N₀] [Preadditive N₀] [Linear k N₀]
variable {P₀ : Type (u + 1)} [Category.{u} P₀] [Preadditive P₀] [Linear k P₀]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N] [IsLocallyPresentable.{u} P]
variable {I : M₀ ⥤ M} {J : N₀ ⥤ N} {K : P₀ ⥤ P}
variable [HasFiniteColimits M₀] [HasFiniteColimits N₀] [HasFiniteColimits P₀]

/-- For a cocomplete target the universal property of a functor of two variables on ind-completions
is that of the functor which it extends. -/
theorem isEquivalence_postcompBilinear_iff_of_extends (hI : IsIndCompletion I)
    (hI' : IsRightExactLinear k I) (hJ : IsIndCompletion J) (hJ' : IsRightExactLinear k J)
    (hK : IsIndCompletion K) (hK' : IsRightExactLinear k K) {T : M₀ ⥤ N₀ ⥤ P₀}
    (hT : IsRightExactBilinear k T) {U : M ⥤ N ⥤ P} (hU : IsCocontinuousBilinear k U)
    (e : I ⋙ U ⋙ (Functor.whiskeringLeft N₀ N P).obj J ≅
      T ⋙ (Functor.whiskeringRight N₀ P₀ P).obj K)
    (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] [HasColimitsOfSize.{u, u} L] :
    (PrTensor.postcompBilinear k L U hU).IsEquivalence ↔
      (TensorCat.postcompBilinear k L T hT).IsEquivalence := by
  have := isEquivalence_restrictCocontinuous (L := L) hK hK'
  have := isEquivalence_restrictCocontinuousBilinear (L := L) hI hI' hJ hJ'
  let i := postcompRestrictIso L hT hU hI' hJ' hK' e
  constructor
  · intro h
    have := Functor.isEquivalence_of_iso i
    exact Functor.isEquivalence_of_comp_left (restrictCocontinuous L hK') _
  · intro h
    have := Functor.isEquivalence_of_iso i.symm
    exact Functor.isEquivalence_of_comp_right _ (restrictCocontinuousBilinear L hI' hJ')

/-- A product of presentable categories that extends a functor of two variables between categories
with finite colimits makes it a product of finitely cocomplete categories. -/
theorem isDeligneKellyProduct_of_indCompletion (hI : IsIndCompletion I)
    (hI' : IsRightExactLinear k I) (hJ : IsIndCompletion J) (hJ' : IsRightExactLinear k J)
    (hK : IsIndCompletion K) (hK' : IsRightExactLinear k K) {T : M₀ ⥤ N₀ ⥤ P₀} {U : M ⥤ N ⥤ P}
    (hU : PrTensor.IsDeligneKellyProduct k U)
    (e : I ⋙ U ⋙ (Functor.whiskeringLeft N₀ N P).obj J ≅
      T ⋙ (Functor.whiskeringRight N₀ P₀ P).obj K) : TensorCat.IsDeligneKellyProduct k T := by
  have := hK.full
  have := hK.faithful
  have := hK'.1
  have := hK'.2.1
  have := hK'.2.2
  have hF := hU.isCocontinuousBilinear.isRightExactBilinear.precomp hI' hJ'
  have hT : IsRightExactBilinear k T :=
    ⟨fun m => isRightExactLinear_of_comp K (IsRightExactLinear.of_iso (e.app m) (hF.1 m)),
      fun n => isRightExactLinear_of_comp K (IsRightExactLinear.of_iso
        (((flipFunctor M₀ N₀ P).mapIso e).app n) (hF.2 n))⟩
  obtain ⟨P', _, _, _, V, hV, _, hL, G, _, hG, hG'⟩ := exists_universal k hI hJ
  obtain ⟨E, hE, ⟨a⟩⟩ := exists_equivalence hU.isCocontinuousBilinear hV (hU.isEquivalence P)
    (hU.isEquivalence P') (hL P) (hL P')
  have hKE := isIndCompletion_comp_equivalence hK E
  have hKE' : IsRightExactLinear k (K ⋙ E.functor) := hK'.comp hE.isRightExactLinear
  let e' : I ⋙ V ⋙ (Functor.whiskeringLeft N₀ N P').obj J ≅
      T ⋙ (Functor.whiskeringRight N₀ P₀ P').obj (K ⋙ E.functor) :=
    Functor.isoWhiskerLeft I (Functor.isoWhiskerRight a.symm _) ≪≫
      Functor.isoWhiskerRight e ((Functor.whiskeringRight N₀ P P').obj E.functor)
  refine ⟨inferInstance, hT, fun A _ _ _ _ => ?_⟩
  let _ := FoamCat.Indization.preadditive (A := A)
  let _ := FoamCat.Indization.linear (k := k) (A := A)
  have := FoamCat.Indization.yoneda_additive (A := A)
  have := FoamCat.Indization.yoneda_linear (k := k) (A := A)
  have := hKE'.2.2
  have := isEquivalence_postcompBilinear_of_embedding (k := k) (Ind.yoneda (C := A)) hT
    ((isEquivalence_postcompBilinear_iff_of_extends hI hI' hJ hJ' hKE hKE' hT hV e' (Ind A)).1
      (hL (Ind A)))
    fun S _ hS h => prop_of_isStrongGenerator hKE hG S hS fun X hX => by
      obtain ⟨m, n, ⟨b⟩⟩ := hG' X hX
      exact ⟨_, h m n, ⟨((e'.app m).app n).symm ≪≫ b⟩⟩
  exact (TensorCat.postcompBilinear k A T hT).asEquivalence.core.isEquivalence_functor

/-- **Products and ind-completion.** A cocontinuous bilinear functor on ind-completions is a product
of presentable categories exactly when the functor that it extends is a product of finitely
cocomplete categories. -/
theorem isDeligneKellyProduct_indCompletion_iff (hI : IsIndCompletion I)
    (hI' : IsRightExactLinear k I) (hJ : IsIndCompletion J) (hJ' : IsRightExactLinear k J)
    (hK : IsIndCompletion K) (hK' : IsRightExactLinear k K) {T : M₀ ⥤ N₀ ⥤ P₀} {U : M ⥤ N ⥤ P}
    (hU : IsCocontinuousBilinear k U)
    (e : I ⋙ U ⋙ (Functor.whiskeringLeft N₀ N P).obj J ≅
      T ⋙ (Functor.whiskeringRight N₀ P₀ P).obj K) :
    PrTensor.IsDeligneKellyProduct k U ↔ TensorCat.IsDeligneKellyProduct k T :=
  ⟨fun h => isDeligneKellyProduct_of_indCompletion hI hI' hJ hJ' hK hK' h e,
    fun h => isDeligneKellyProduct_of_restriction hI hI' hJ hJ' hK hK' h hU e⟩

end SharedLemmasB.IndCompletions
