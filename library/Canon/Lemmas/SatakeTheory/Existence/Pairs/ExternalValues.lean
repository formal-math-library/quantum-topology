import Canon.Lemmas.SatakeTheory.Existence.Pairs.ExternalProduct

/-!
# Values of external products

The external product of two objects over one label given by two vertices is given by their pair.

## Main results

* `SatakeTheory.PairOver.exists_iso`: pairs of isomorphic objects are isomorphic.
* `SatakeTheory.OneLabelFunctor.exists_iso_external`: the values of external products.
-/

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Functor MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad SSet
  Simplicial Opposite Limits
open LanglandsTheory.UnitAssociative (steps)
open SSet.ArrowVertex (pullbackMk fst_pullbackMk snd_pullbackMk)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

section PairOver

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒜 : Type u₃}
  [Category.{v₃} 𝒜] {ℬ : Type u₄} [Category.{v₄} ℬ] {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ} {A : 𝒜 ⥤ 𝒮}
  {B : ℬ ⥤ 𝒮} {R : 𝒮} {a a' : 𝒜} {b b' : ℬ}

/-- **Pairs of isomorphic objects are isomorphic.** -/
theorem PairOver.exists_iso (h : IsPullbackFunctor Φ Ψ B A) (x : PairOver Φ Ψ A B R a b)
    (y : PairOver Φ Ψ A B R a' b') {e₁ : a ≅ a'} {e₂ : b ≅ b'} (h₁ : A.IsHomLift (𝟙 R) e₁.hom)
    (h₂ : B.IsHomLift (𝟙 R) e₂.hom) : ∃ i : x.obj ≅ y.obj, (Ψ ⋙ B).IsHomLift (𝟙 R) i.hom :=
  ⟨⟨map h x y (𝟙 R) h₁ h₂, map h y x (𝟙 R) (u₁ := e₁.inv) (u₂ := e₂.inv) inferInstance
    inferInstance, hom_ext h (by simp) (by simp), hom_ext h (by simp) (by simp)⟩,
    isHomLift_map h _ h₁ h₂⟩

end PairOver

namespace OneLabelFunctor

variable {A B M : SSet.{w}} {p : A ⟶ nerve FactorisationOperad.{w}}
  {q : B ⟶ nerve FactorisationOperad.{w}} {m : M ⟶ nerve FactorisationOperad.{w}}
  [Quasicategory A] [Quasicategory B] [Quasicategory M] [Quasicategory (pullback p q)]
  {Φ : pullback p q ⟶ M} (hΦ : Φ ≫ m = pullback.snd p q ≫ q)
  (hpq : IsCoCartesianFibration (pullback.snd p q ≫ q))
  (hk : ∀ e, IsCoCartesianEdge (pullback.snd p q ≫ q) e → IsCoCartesianEdge m (Φ.app _ e))
  (hp : HasTuples (indexFunctor p)) (hq : HasTuples (indexFunctor q))
  (hm : HasTuples (indexFunctor m))
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F : OneLabelFunctor C (indexFunctor p)}
  {G : OneLabelFunctor D (indexFunctor q)}

/-- **The external product of objects given by vertices** is given by their pair. -/
theorem exists_iso_external {V : C × D} {x : A _⦋0⦌} {y : B _⦋0⦌}
    (e₁ : F.toFunctor.obj V.1 ≅ HomotopyCategory.mk x)
    (h₁ : (indexFunctor p).IsHomLift (𝟙 (steps 1)) e₁.hom)
    (e₂ : G.toFunctor.obj V.2 ≅ HomotopyCategory.mk y)
    (h₂ : (indexFunctor q).IsHomLift (𝟙 (steps 1)) e₂.hom) :
    ∃ z, (pullback.fst p q).app _ z = x ∧ (pullback.snd p q).app _ z = y ∧
      ∃ i : (external hΦ hpq hk hp hq hm F G).toFunctor.obj V ≅ HomotopyCategory.mk (Φ.app _ z),
        (indexFunctor m).IsHomLift (𝟙 (steps 1)) i.hom := by
  have h := isPullbackFunctor_fibreProduct p q
  have hx := IsHomLift.codomain_eq (indexFunctor p) (𝟙 (steps 1)) e₁.hom
  have hy := IsHomLift.codomain_eq (indexFunctor q) (𝟙 (steps 1)) e₂.hom
  obtain ⟨z, rfl, rfl⟩ : ∃ z, (pullback.fst p q).app _ z = x ∧ (pullback.snd p q).app _ z = y :=
    have hxy := nerveEquiv.injective (hx.trans hy.symm)
    ⟨pullbackMk x y hxy, fst_pullbackMk x y hxy, snd_pullbackMk x y hxy⟩
  obtain ⟨i, hi⟩ := PairOver.exists_iso h (prodObj h F G V)
    (PairOver.self h (c := HomotopyCategory.mk z) hy) h₁ h₂
  refine ⟨z, rfl, rfl, (mapHomotopyCategory ((truncation 2).map Φ)).mapIso i, ?_⟩
  have : (mapHomotopyCategory ((truncation 2).map Φ) ⋙ indexFunctor m).IsHomLift (𝟙 (steps 1))
      i.hom := by
    rwa [mapHomotopyCategory_comp_indexFunctor, hΦ, ← mapHomotopyCategory_comp_indexFunctor]
  exact isHomLift_map_of_comp (mapHomotopyCategory ((truncation 2).map Φ)) (indexFunctor m) _ i.hom

end OneLabelFunctor

end SatakeTheory
