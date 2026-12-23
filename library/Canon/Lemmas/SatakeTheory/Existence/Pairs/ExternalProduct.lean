import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap
import Canon.Lemmas.SatakeTheory.Existence.Pairs.FibreProduct
import Canon.Lemmas.SatakeTheory.Existence.Pairs.PairTuples

/-!
# External products of monoidal functors to the objects over one label

Let a map over the operators of the factorisation operad from the fibre product of two families to
a third, such as the external product of sheaves, keep coCartesian edges.  Two monoidal functors to
the objects over one label of the first families give one on the product of their sources to those
of the third.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsExchangedBy.map`: convolutions of images in both orders.
* `SatakeTheory.OneLabelFunctor.external`: the external product.
* `SatakeTheory.OneLabelFunctor.IsExchangedBy.external`: its convolutions in both orders.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Functor MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad SSet
  Simplicial Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

/-- **The convolutions of images in both orders** are compared by the same map. -/
theorem IsExchangedBy.map {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂}
    [Category.{v₂} 𝒳] {𝒴 : Type u₃} [Category.{v₃} 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
    {Q : 𝒴 ⥤ FactorisationOperad.{w}} {T : 𝒳 ⥤ 𝒴} (hT : T ⋙ Q = P)
    (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒳), KeepsAt P Q T f x)
    (hP : HasTuples P) (hQ : HasTuples Q) {F : OneLabelFunctor C P} {V W : C} {c : V ⊗ W ⟶ W ⊗ V}
    (hc : F.IsExchangedBy c) : (F.map hT hk hP hQ).IsExchangedBy c := by
  intro s h₁ h₂
  obtain ⟨t, -, t₁, t₂⟩ := exists_swap (F := F) hP V W
  obtain rfl : s = T.map t := F.map_pair_ext hk hQ
    (h₁.trans ((congrArg T.map t₁).symm.trans (T.map_comp _ _)))
    (h₂.trans ((congrArg T.map t₂).symm.trans (T.map_comp _ _)))
  obtain ⟨J, J', a, a', ρ, δ, ha, ha', hρ, hδ, e₁, e₂, e₃⟩ := hc t t₁ t₂
  refine ⟨T.obj J, T.obj J', T.map a, T.map a', T.map ρ, T.map δ, hk _ _ a ha, hk _ _ a' ha',
    hk _ _ ρ hρ, hk _ _ δ hδ, ?_, ?_, ?_⟩
  · exact (T.map_comp _ _).symm.trans ((congrArg T.map e₁).trans (T.map_comp _ _))
  · exact (T.map_comp _ _).symm.trans (congrArg T.map e₂)
  · refine Eq.trans ?_ ((congrArg T.map e₃).trans (T.map_comp _ _))
    exact (congrArg (T.map a' ≫ ·) (T.map_comp _ _).symm).trans (T.map_comp _ _).symm

variable {A B M : SSet.{w}} {p : A ⟶ nerve FactorisationOperad.{w}}
  {q : B ⟶ nerve FactorisationOperad.{w}} {m : M ⟶ nerve FactorisationOperad.{w}}
  [Quasicategory A] [Quasicategory B] [Quasicategory M] [Quasicategory (pullback p q)]
  {Φ : pullback p q ⟶ M} (hΦ : Φ ≫ m = pullback.snd p q ≫ q)
  (hpq : IsCoCartesianFibration (pullback.snd p q ≫ q))
  (hk : ∀ e, IsCoCartesianEdge (pullback.snd p q ≫ q) e → IsCoCartesianEdge m (Φ.app _ e))
  (hp : HasTuples (indexFunctor p)) (hq : HasTuples (indexFunctor q))
  (hm : HasTuples (indexFunctor m))
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : OneLabelFunctor C (indexFunctor p))
  (G : OneLabelFunctor D (indexFunctor q))

/-- **The external product** of two monoidal functors to the objects over one label. -/
def external : OneLabelFunctor (C × D) (indexFunctor m) :=
  (prod (isPullbackFunctor_fibreProduct p q) (mapHomotopyCategory_comp_indexFunctor q _) F G).map
    ((mapHomotopyCategory_comp_indexFunctor m Φ).trans (congrArg _ hΦ))
    (fun _ _ _ x => KeepsTransports.keepsAt hpq hΦ (fun e _ he => hk e he) x)
    (hp.of_isPullbackFunctor hq (isPullbackFunctor_fibreProduct p q)
      (mapHomotopyCategory_comp_indexFunctor q _)) hm

variable {F G}

/-- **The convolutions of external products in both orders** are compared by pairs of maps. -/
theorem IsExchangedBy.external {V W : C × D} {c : V ⊗ W ⟶ W ⊗ V} (h₁ : F.IsExchangedBy c.1)
    (h₂ : G.IsExchangedBy c.2) : (external hΦ hpq hk hp hq hm F G).IsExchangedBy c :=
  IsExchangedBy.map _ _ _ _ (h₁.prod _ _ h₂)

end SatakeTheory.OneLabelFunctor
