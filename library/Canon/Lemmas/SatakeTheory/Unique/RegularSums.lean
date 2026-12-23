import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap
import Canon.Lemmas.SatakeTheory.Existence.TupleSums
import Canon.Lemmas.SatakeTheory.Unique.RegularGenerators

/-!
# Images of regular objects

A functor over the operators of the factorisation operad that keeps universal arrows carries
sections with exterior products as values to such sections, and maps from the values of a one-label
functor to an algebra to such maps.  They are again the regular object of the image when the sum of
the generators is kept in the members of tuples.

## Main results

* `SatakeTheory.IsExteriorSection.map`, `SatakeTheory.OneLabelFunctor.IsCone.map`: images.
* `SatakeTheory.OneLabelFunctor.IsCone.isRegularCone_of_keepsSums`: sums kept in tuples are regular.
-/

universe w v u v₁ u₁ v₂ u₂ t

open CategoryTheory Functor Limits MonoidalCategory Opposite InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {H : FactorisationOperad.{w} ⥤ 𝒳}

section Map

variable {𝒴 : Type u₂} [Category.{v₂} 𝒴] {Q : 𝒴 ⥤ FactorisationOperad.{w}} {T : 𝒳 ⥤ 𝒴}
  (hT : T ⋙ Q = P) (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒳), KeepsAt P Q T f x)

include hT hk

/-- **Images of sections** with exterior products as values. -/
theorem IsExteriorSection.map (hH : IsExteriorSection P H) : IsExteriorSection Q (H ⋙ T) where
  isHomLift_map f := by
    subst hT
    have := hH.isHomLift_map f
    exact isHomLift_map_of_comp T Q f (H.map f)
  isStronglyCocartesian_step i := hk _ _ _ (hH.isStronglyCocartesian_step i)
  isStronglyCocartesian_join hX := hk _ _ _ (hH.isStronglyCocartesian_join hX)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {F : OneLabelFunctor C P}
  {D : Cᵒᵖ ⥤ Type t} {m : ∀ {V W : C}, D.obj (op V) → D.obj (op W) → D.obj (op (V ⊗ W))}
  {κ : ∀ {V : C}, D.obj (op V) → (F.toFunctor.obj V ⟶ H.obj (steps 1))}

/-- **Images of maps** from the values of a functor to an algebra. -/
theorem OneLabelFunctor.IsCone.map (hκ : F.IsCone m H κ) (hH : IsExteriorSection P H)
    (hP : HasTuples P) (hQ : HasTuples Q) :
    (F.map hT hk hP hQ).IsCone m (H ⋙ T) fun {V} ξ => T.map (κ (V := V) ξ) where
  isHomLift ξ := by
    subst hT
    have := hκ.isHomLift ξ
    exact isHomLift_map_of_comp T Q _ (κ ξ)
  map_comp f ξ := (T.map_comp _ _).symm.trans (congrArg T.map (hκ.map_comp f ξ))
  pair_comp {V W} ξ η s hs h₀ h₁ := by
    have hκξ := hκ.isHomLift ξ
    have hκη := hκ.isHomLift η
    have hl₀ : P.IsHomLift (singleStep 0) (F.fst V W) :=
      firstSteps_one ▸ (F.isStronglyCocartesian_fst V W).toIsHomLift
    have hl₁ : P.IsHomLift (singleStep 1) (F.snd V W) :=
      lastSteps_one ▸ (F.isStronglyCocartesian_snd V W).toIsHomLift
    obtain ⟨t, ⟨ht, hti⟩, -⟩ := hH.existsUnique_steps hP.hasMembers (𝟙 (steps 2))
      (IsHomLift.domain_eq P (singleStep 0) (F.fst V W))
      (Fin.cons (F.fst V W ≫ κ ξ) (Fin.cons (F.snd V W ≫ κ η) finZeroElim))
      (Fin.forall_fin_two.2 ⟨inferInstanceAs (P.IsHomLift (𝟙 _ ≫ singleStep 0) (F.fst V W ≫ κ ξ)),
        inferInstanceAs (P.IsHomLift (𝟙 _ ≫ singleStep 1) (F.snd V W ≫ κ η))⟩)
    have t₀ : t ≫ H.map (singleStep 0) = F.fst V W ≫ κ ξ := hti 0
    have t₁ : t ≫ H.map (singleStep 1) = F.snd V W ≫ κ η := hti 1
    have hH' := hH.map hT hk
    have hi := fun i : Fin 2 => hH'.isHomLift_map (singleStep i)
    have ht' : Q.IsHomLift (𝟙 (steps 2)) (T.map t) := by
      subst hT
      exact isHomLift_map_of_comp T Q _ t
    have e : s = T.map t := (hH'.existsUnique_steps hQ.hasMembers (𝟙 (steps 2))
      (IsHomLift.domain_eq Q (𝟙 (steps 2)) s) (fun i => s ≫ (H ⋙ T).map (singleStep i))
      fun i => inferInstance).unique ⟨hs, fun _ => rfl⟩ ⟨ht', Fin.forall_fin_two.2
        ⟨(T.map_comp _ _).symm.trans ((congrArg T.map t₀).trans ((T.map_comp _ _).trans h₀.symm)),
          (T.map_comp _ _).symm.trans ((congrArg T.map t₁).trans ((T.map_comp _ _).trans
            h₁.symm))⟩⟩
    subst e
    refine (T.map_comp _ _).symm.trans ((congrArg T.map (hκ.pair_comp ξ η t t₀ t₁)).trans
      (T.map_comp _ _))

end Map

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {F : OneLabelFunctor C P}
  {D : Cᵒᵖ ⥤ Type t} {m : ∀ {V W : C}, D.obj (op V) → D.obj (op W) → D.obj (op (V ⊗ W))}
  {κ : ∀ {V : C}, D.obj (op V) → (F.toFunctor.obj V ⟶ H.obj (steps 1))}

/-- **A sum of the values at generators that is kept in tuples** is the regular object. -/
theorem OneLabelFunctor.IsCone.isRegularCone_of_keepsSums (hκ : F.IsCone m H κ)
    (hH : IsExteriorSection P H) (hP : HasTuples P) [PreservesFiniteCoproducts F.toFiber]
    {B : Type*} {V : B → C} {ξ : ∀ b, D.obj (op (V b))} (hξ : IsGenerated ξ)
    (hs : KeepsSums P fun b => κ (ξ b)) : F.IsRegularCone m H κ := by
  have hκl := fun b => hκ.isHomLift (ξ b)
  have hi := fun {p : ℕ} (i : Fin p) => hH.isStronglyCocartesian_step i
  have hK : P.obj (H.obj (steps 1)) = steps 1 :=
    IsHomLift.codomain_eq P (singleStep (0 : Fin 2)) (H.map (singleStep (0 : Fin 2)))
  refine hκ.isRegularCone hξ (fun {z} hz d hd => hs.isSumOver hK hκl (𝟙 (steps 1))
    (fun _ => Option.some_ne_none _) hz d hd) fun {z} χ χ' hχ hχ' h => ?_
  have h₀ := fun {V W : C} => firstSteps_one ▸ F.isStronglyCocartesian_fst V W
  have h₁ := fun {V W : C} => lastSteps_one ▸ F.isStronglyCocartesian_snd V W
  let e (x : Fin 2 → B) : ∀ a, F.pair (V (x 0)) (V (x 1)) ⟶ F.toFunctor.obj (V (x a)) :=
    Fin.cons (F.fst _ _) (Fin.cons (F.snd _ _) finZeroElim)
  have he : ∀ x a, P.IsStronglyCocartesian (singleStep a) (e x a) := fun x =>
    Fin.forall_fin_two.2 ⟨h₀, h₁⟩
  choose t ht _ using fun x : Fin 2 → B => hH.existsUnique_steps hP.hasMembers (𝟙 (steps 2))
    (IsHomLift.domain_eq P (singleStep 0) (e x 0)) (fun a => e x a ≫ κ (ξ (x a))) fun a => by
      have := he x a
      infer_instance
  have hz : P.obj z = steps 1 := IsHomLift.codomain_eq P convolvePair χ
  refine (hs.isSumOver_tuple hP.hasStepTuples hK hκl
    (IsHomLift.domain_eq P (singleStep (0 : Fin 2)) (H.map (singleStep (0 : Fin 2))))
    (fun a => H.map (singleStep a)) hi e he t (fun x => (ht x).1) (fun x => (ht x).2) convolvePair
    (fun _ => Option.some_ne_none _) hz (fun x => t x ≫ χ') fun x => ?_).unique ⟨hχ, fun x => ?_⟩
      ⟨hχ', fun x => rfl⟩
  · have := (ht x).1
    exact Category.id_comp convolvePair ▸ (inferInstance : P.IsHomLift (𝟙 _ ≫ convolvePair) _)
  · exact h (x 0) (x 1) (t x) (ht x).1 ((ht x).2 0) ((ht x).2 1)

end SatakeTheory

end
