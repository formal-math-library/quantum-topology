import Canon.Lemmas.SatakeTheory.Unique.RegularSums
import Canon.Lemmas.SatakeTheory.Unique.SumSections

/-!
# Images of sections with sums as values at one label

A functor over the operators of the factorisation operad that keeps universal arrows and the sums in
the members of tuples carries sections with sums as values at one label to such sections.  A sum of
values of a monoidal functor that has the unit as a summand is a retract of its convolution with
itself.

## Main results

* `SatakeTheory.IsSumSection.map`: images of sections.
* `SatakeTheory.OneLabelFunctor.exists_isSplitOver`: sums with the unit as a summand.
-/

universe w v u v₁ u₁ v₂ u₂ t

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {𝒴 : Type u₂}
  [Category.{v₂} 𝒴] {Q : 𝒴 ⥤ FactorisationOperad.{w}} {T : 𝒳 ⥤ 𝒴} (hT : T ⋙ Q = P)

include hT

/-- Split arrows have split images under functors that keep universal arrows. -/
theorem IsSplitOver.map {X Y : FactorisationOperad.{w}} {f : X ⟶ Y} {x z : 𝒳}
    (hk : KeepsAt P Q T f x) {ψ : x ⟶ z} (h : IsSplitOver P f ψ) : IsSplitOver Q f (T.map ψ) := by
  obtain ⟨y, φ, μ, σ, hφ, hμ, hσ, rfl, e⟩ := h
  subst hT
  exact ⟨_, T.map φ, T.map μ, T.map σ, hk φ hφ, isHomLift_map_of_comp T Q _ μ,
    isHomLift_map_of_comp T Q _ σ, (T.map_comp φ μ).symm,
    (T.map_comp σ μ).symm.trans ((congrArg T.map e).trans (T.map_id z))⟩

variable (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒳), KeepsAt P Q T f x)
  {𝓡 : MorphismProperty FactorisationOperad.{w}} {𝒱 : ObjectProperty 𝒳} {𝒲 : ObjectProperty 𝒴}
  {H : FactorisationOperad.{w} ⥤ 𝒳}

include hk

/-- **Images of sections** with sums as values at one label, under functors that keep universal
arrows and sums in tuples. -/
theorem IsSumSection.map (hH : IsSumSection.{w, v, u, t} P 𝓡 𝒱 H) (h𝒱 : ∀ D, 𝒱 D → 𝒲 (T.obj D))
    (hs : ∀ {Λ : Type t} {E : Λ → 𝒳} {K : 𝒳} (κ : ∀ l, E l ⟶ K),
      (∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) → KeepsSums P κ → KeepsSums Q fun l => T.map (κ l)) :
    IsSumSection.{w, v₂, u₂, t} Q 𝓡 𝒲 (H ⋙ T) where
  toIsExteriorSection := hH.toIsExteriorSection.map hT hk
  isStronglyCocartesian r hr hU := hk _ _ _ (hH.isStronglyCocartesian r hr hU)
  exists_split := by
    obtain ⟨ψ, h⟩ := hH.exists_split
    exact ⟨T.map ψ, h.map hT (hk _ _)⟩
  exists_sum := by
    obtain ⟨Λ, E, κ, hΛ, hE, hκ, h⟩ := hH.exists_sum
    refine ⟨Λ, _, fun l => T.map (κ l), hΛ, fun l => h𝒱 _ (hE l), fun l => ?_, hs κ hκ h⟩
    subst hT
    have := hκ l
    exact isHomLift_map_of_comp T Q _ (κ l)

omit hT hk

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (F : OneLabelFunctor C P)

open MonoidalCategory

attribute [local instance] OneLabelFunctor.isHomLift_map OneLabelFunctor.isStronglyCocartesian_fst
  OneLabelFunctor.isStronglyCocartesian_snd OneLabelFunctor.isStronglyCocartesian_mul

/-- **A sum of values with the unit as a summand** is a retract of the convolution of two copies of
it. -/
theorem OneLabelFunctor.exists_isSplitOver (hP : HasTuples P) {Λ : Type*} {V : Λ → C} {K Z : 𝒳}
    {κ : ∀ l, F.toFunctor.obj (V l) ⟶ K} (hκ : ∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l))
    (hs : KeepsSums P κ) (f : ∀ l, V l ⟶ 𝟙_ C) (o : Λ) [IsIso (f o)] (m : Fin 2 → (Z ⟶ K))
    (hm : ∀ a, P.IsStronglyCocartesian (singleStep a) (m a)) :
    ∃ ψ : Z ⟶ K, IsSplitOver P convolvePair ψ := by
  have hP' := hP.hasStepTuples
  have hK : P.obj K = steps 1 := IsHomLift.codomain_eq P (singleStep (0 : Fin 2)) (m 0)
  have hZ : P.obj Z = steps 2 := IsHomLift.domain_eq P (singleStep (0 : Fin 2)) (m 0)
  let e (x : Fin 2 → Λ) : ∀ a, F.pair (V (x 0)) (V (x 1)) ⟶ F.toFunctor.obj (V (x a)) :=
    Fin.cons (F.fst _ _) (Fin.cons (F.snd _ _) finZeroElim)
  have he : ∀ x a, P.IsStronglyCocartesian (singleStep a) (e x a) := fun x =>
    Fin.forall_fin_two.2 ⟨firstSteps_one ▸ F.isStronglyCocartesian_fst _ _,
      lastSteps_one ▸ F.isStronglyCocartesian_snd _ _⟩
  choose t ht _ using fun x : Fin 2 → Λ => hP'.existsUnique_lift m hZ hm (𝟙 (steps 2))
    (IsHomLift.domain_eq P (singleStep 0) (e x 0)) (fun a => e x a ≫ κ (x a)) fun a => by
      have := he x a
      infer_instance
  have ht₁ := fun x => (ht x).1
  have hF := fun {V W : C} (u : V ⟶ W) => F.isHomLift_map u
  -- the projection to one copy
  obtain ⟨ψ, ⟨hψ, hg⟩, -⟩ := hs.isSumOver_tuple hP' hK hκ hZ m hm e he t ht₁ (fun x => (ht x).2)
    convolvePair (fun _ => Option.some_ne_none _) hK
    (fun x => F.mul _ _ ≫ F.toFunctor.map (f (x 0) ▷ V (x 1) ≫ (λ_ _).hom) ≫ κ (x 1)) fun x =>
      isHomLift_comp_id (F.isStronglyCocartesian_mul _ _).toIsHomLift
        (isHomLift_comp_id (hF _) (hκ _))
  obtain ⟨y, φ, hφ⟩ := hP'.exists_lift convolvePair hZ
  obtain ⟨μ, hμ, rfl⟩ := exists_fac (g := 𝟙 (steps 1)) hφ hψ (Category.comp_id _).symm
  have hy := IsHomLift.codomain_eq P convolvePair φ
  -- the inclusion of the copy at the unit
  let x (l : Λ) : Fin 2 → Λ := Fin.cons o (Fin.cons l finZeroElim)
  choose χ hχ eχ using fun l => exists_fac (g := 𝟙 (steps 1))
    (F.isStronglyCocartesian_mul (V o) (V l))
    (isHomLift_comp (ht₁ (x l)) hφ.toIsHomLift (Category.id_comp _).symm) (Category.comp_id _).symm
  have hsum := hs.isSumOver hK hκ
  have h₁ : ∀ a, Hom.index (𝟙 (steps.{w} 1)) a ≠ none := fun _ => Option.some_ne_none _
  obtain ⟨σ, ⟨hσ, eσ⟩, -⟩ := hsum (𝟙 _) h₁ hy
    (fun l => F.toFunctor.map ((λ_ _).inv ≫ inv (f o) ▷ V l) ≫ χ l) fun l =>
      isHomLift_comp_id (hF _) (hχ l)
  refine ⟨φ ≫ μ, y, φ, μ, σ, hφ, hμ, hσ, rfl, (hsum (𝟙 _) h₁ hK κ hκ).unique
    ⟨isHomLift_comp_id hσ hμ, fun l => ?_⟩ ⟨IsHomLift.id hK, fun l => Category.comp_id _⟩⟩
  have h : χ l ≫ μ = F.toFunctor.map (f o ▷ V l ≫ (λ_ _).hom) ≫ κ l :=
    eq_of_fac (F.isStronglyCocartesian_mul (V o) (V l)) (isHomLift_comp_id (hχ l) hμ)
      (isHomLift_comp_id (hF _) (hκ l)) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ μ) (eχ l)).trans ((Category.assoc _ _ _).trans (hg (x l)))))
  rw [reassoc_of% eσ, h, ← F.toFunctor.map_comp_assoc]
  simp

end SatakeTheory
