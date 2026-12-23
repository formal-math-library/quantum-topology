/-
Transformations between induced functors are given by transformations into translates.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.ActionFamilyComp
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.BalancedTransform
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.CorepresentsExists
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndHom
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.InducedHom
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.ProductHomBijective
import Canon.Lemmas.TensorCat.KongZheng.General.ConjCoend

/-!
# Morphisms between induced functors

Let `c` and `c'` present `P` and `P'` as composites over a finite tensor category `B`, and let
`H`, `H' : P ⟶ P'` be induced by `(F, G)` and `(F', G')`.

* `TensorCat.FinBimodCat.IsUniversalTranslate`: a translate through which every transformation
  of a central object factors uniquely.
* `TensorCat.FinBimodCat.Composite.IsInducedIso.existsUnique_transform`: for universal `τ`,
  every morphism `H ⟶ H'` comes from exactly one transformation `F ⟶ F' ≫ (- ⊙ᵣ J)`.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, max u v} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  {c : Composite M N P} {c' : Composite M' N' P'}
  {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}

/-- A transformation `τ : G ≫ (J ⊙ₗ -) ⟶ G'` through which every such transformation factors
uniquely. -/
def IsUniversalTranslate {J : Center B.carrier} (τ : G ≫ N'.actCenterObj J ⟶ G') : Prop :=
  ∀ (Y : Center B.carrier) (t : G ≫ N'.actCenterObj Y ⟶ G'),
    ∃! φ : Y ⟶ J, ∀ n : N.carrier, φ.f ⊵ₗ G.toFunctor.obj n ≫ τ.1.app n = t.1.app n

namespace Composite.IsInducedIso

variable {e : ∀ (m : M.carrier) (n : N.carrier),
    H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
  {e' : ∀ (m : M.carrier) (n : N.carrier),
    H'.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F'.toFunctor.obj m)).obj (G'.toFunctor.obj n)}
  {J : Center B.carrier}

/-- **Morphisms of induced functors** are transformations into the universal translate. -/
theorem existsUnique_transform (he : c.IsInducedIso c' F G H e)
    (he' : c.IsInducedIso c' F' G' H' e') {τ : G ≫ N'.actCenterObj J ⟶ G'}
    (hτ : IsUniversalTranslate τ) (γ : H ⟶ H') :
    ∃! α : F ⟶ F' ≫ M'.actCenterRightObj J, ∀ (m : M.carrier) (n : N.carrier),
      c'.functor.transform F.toFunctor F'.toFunctor G.toFunctor G'.toFunctor
          (fun m => α.1.app m) (fun n => τ.1.app n) m n =
        (e m n).inv ≫ γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom := by
  obtain ⟨_⟩ := B.rigid
  have hfinM : ∀ x y : M'.carrier, Module.Finite k (x ⟶ y) :=
    IsLocallyFinite.finite_hom (k := k)
  have : HasFiniteColimits M'.carrier := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := M'.carrier)
    infer_instance
  have : HasFiniteColimits N'.carrier := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := N'.carrier)
    infer_instance
  have hfinN : ∀ x y : N'.carrier, Module.Finite k (x ⟶ y) :=
    IsLocallyFinite.finite_hom (k := k)
  obtain ⟨v, ⟨⟨hv, hvl⟩, hvh⟩, hu⟩ := c'.functor.existsUnique_bimoduleFamily
    (f := F.toFunctor) (f' := F'.toFunctor) (g := G.toFunctor) (g' := G'.toFunctor)
    (fun a a' _ _ h => c'.isRelativeDeligneProduct.bijective_homMap ⟨inferInstance⟩
      M'.rightAction_bilinear N'.leftAction_bilinear a a' h)
    (fun b b' => (nonempty_internalHom_of_isFiniteAbelian hfinN N'.leftAction_bilinear b b').some)
    (fun a a' => exists_corepresents hfinM (M'.rightAction_bilinear.2 a) a')
    (fun Ω => (nonempty_conjCoend k Ω).some)
    (τ := fun n => τ.1.app n)
    (fun Y φ φ' h => by
      obtain ⟨ψ, -, hψ⟩ := hτ Y (exists_hom_of_actionFamily
        (IsActionFamily.comp G.toFunctor G'.toFunctor φ' (isActionFamily_app τ))
        (IsRightCompatible.comp G.toFunctor G'.toFunctor φ' (isRightCompatible_app τ))).choose
      have hc := (exists_hom_of_actionFamily
        (IsActionFamily.comp G.toFunctor G'.toFunctor φ' (isActionFamily_app τ))
        (IsRightCompatible.comp G.toFunctor G'.toFunctor φ'
          (isRightCompatible_app τ))).choose_spec
      exact (hψ φ fun n => by rw [h, hc]).trans (hψ φ' fun n => by rw [hc]).symm)
    c'.isBimoduleBalanced (he.isBalancedFamily_conj he' γ) (he.isOuterCompatible_conj he' γ)
    F.middle F'.middle
    (fun Y t ht hr => by
      obtain ⟨η, hη⟩ := exists_hom_of_actionFamily ht hr
      obtain ⟨φ, hφ, -⟩ := hτ Y η
      exact ⟨φ, fun n => (hφ n).trans (hη n)⟩)
  obtain ⟨α, hα⟩ := exists_hom_of_moduleFamily hv hvl
  refine ⟨α, fun m n => ?_, fun β hβ => BimoduleFunctor.hom_ext ?_⟩
  · rw [show (fun m => α.1.app m) = v from funext hα]
    exact congrFun (congrFun hvh m) n
  · ext m
    rw [hα]
    exact congrFun (hu _ ⟨⟨isModuleFamily_app β, isLeftCompatible_app β⟩,
      funext fun m => funext fun n => hβ m n⟩) m

end Composite.IsInducedIso

end TensorCat.FinBimodCat
