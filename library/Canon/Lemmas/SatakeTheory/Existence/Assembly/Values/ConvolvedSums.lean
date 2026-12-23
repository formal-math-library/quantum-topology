import Canon.Lemmas.SatakeTheory.Existence.KeptSums
import Canon.Lemmas.SatakeTheory.Existence.OneLabelFunctor
import Canon.Lemmas.SatakeTheory.Existence.StepTuples

/-!
# Convolutions of sums of values

If a functor keeps sums and the convolutions of the values of a monoidal functor, it keeps the
convolutions of their sums.

## Main results

* `SatakeTheory.OneLabelFunctor.keepsAt_convolveSteps`
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Functor MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {𝒴 : Type u₃} [Category.{v₃} 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {Q : 𝒴 ⥤ FactorisationOperad.{w}} {S : 𝒳 ⥤ 𝒴}

/-- **Convolutions of sums of values are kept** when those of the values are. -/
theorem keepsAt_convolveSteps (r : OneLabelFunctor C P) (hP : HasTuples P) (hQ : HasTuples Q)
    (hS : S ⋙ Q = P) (hk : ∀ (a : Fin 2) (x : 𝒳), KeepsAt P Q S (singleStep a) x) {Λ : Type*}
    {V : Λ → C} {K : 𝒳} {κ : ∀ l, r.toFunctor.obj (V l) ⟶ K}
    (hκ : ∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) (hs : KeepsSums P κ)
    (hs' : KeepsSums Q fun l => S.map (κ l))
    (hj : ∀ ⦃G : (Fin 2 → Λ) → 𝒳⦄ ⦃y : 𝒳⦄ (j : ∀ l, G l ⟶ y),
      (∀ l, P.IsHomLift (𝟙 (steps 1)) (j l)) → IsSumOver P (steps 1) j →
        IsSumOver Q (steps 1) fun l => S.map (j l))
    (h : ∀ l l', KeepsAt P Q S (convolveSteps 1) (r.pair (V l) (V l'))) {x : 𝒳}
    (m : Fin 2 → (x ⟶ K)) (hm : ∀ a, P.IsStronglyCocartesian (singleStep a) (m a)) :
    KeepsAt P Q S (convolveSteps 1) x := by
  have hx : P.obj x = steps 2 := IsHomLift.domain_eq P (singleStep (0 : Fin 2)) (m 0)
  have hK : P.obj K = steps 1 := IsHomLift.codomain_eq P (singleStep (0 : Fin 2)) (m 0)
  let e (z : Fin 2 → Λ) : ∀ a, r.pair (V (z 0)) (V (z 1)) ⟶ r.toFunctor.obj (V (z a)) :=
    Fin.cons (r.fst _ _) (Fin.cons (r.snd _ _) finZeroElim)
  have he : ∀ z a, P.IsStronglyCocartesian (singleStep a) (e z a) := fun z => Fin.forall_fin_two.2
    ⟨firstSteps_one ▸ r.isStronglyCocartesian_fst _ _,
      lastSteps_one ▸ r.isStronglyCocartesian_snd _ _⟩
  choose t ht using fun z => (hP.hasStepTuples.existsUnique_lift m hx hm (𝟙 (steps 2))
    (IsHomLift.domain_eq P (singleStep (0 : Fin 2)) (e z 0)) (fun a => e z a ≫ κ (z a))
    fun a => isHomLift_comp (he z a).toIsHomLift (hκ _) (by simp)).exists
  have hSκ : ∀ {R T : FactorisationOperad.{w}} (f : R ⟶ T) {a b : 𝒳} (φ : a ⟶ b),
      P.IsHomLift f φ → Q.IsHomLift f (S.map φ) := fun f a b φ hφ => by
    subst hS
    exact isHomLift_map_of_comp S Q f φ
  refine KeepsAt.of_isSumOver (fun _ => Option.some_ne_none _) hS
    (fun _ _ f x hx => hP.hasImages f x hx) (fun _ _ f x hx => hQ.hasImages f x hx)
    (fun z => (ht z).1)
    (hs.isSumOver_tuple hP.hasStepTuples hK hκ hx m hm e he t (fun z => (ht z).1) fun z => (ht z).2)
    (hs'.isSumOver_tuple hQ.hasStepTuples (congrArg (fun G : 𝒳 ⥤ _ => G.obj K) hS |>.trans hK)
      (fun l => hSκ _ _ (hκ l)) (congrArg (fun G : 𝒳 ⥤ _ => G.obj x) hS |>.trans hx)
      (fun a => S.map (m a)) (fun a => hk a _ _ (hm a)) (fun z a => S.map (e z a))
      (fun z a => hk a _ _ (he z a)) (fun z => S.map (t z)) (fun z => hSκ _ _ (ht z).1)
      fun z a => ?_) hj fun z => h _ _
  rw [← S.map_comp, (ht z).2, S.map_comp]

end SatakeTheory.OneLabelFunctor
