import Canon.Lemmas.SatakeTheory.Existence.Duals.JoinsOfSums
import Canon.Lemmas.SatakeTheory.Existence.FullTuples
import Canon.Lemmas.SatakeTheory.Existence.KeepsAt
import Canon.Lemmas.SatakeTheory.Existence.Strata.FullStrata
import Canon.Lemmas.SatakeTheory.Existence.Strata.OfAlgebra

/-!
# Algebras that are sums of values after a pullback

Let a functor `Φ` over the tuples keep universal arrows, and let rigidity of joins of values of a
functor of one label be pulled back along it.  A commutative algebra over one label extends to all
tuples when `Φ` takes it to a sum of values.

## Main results

* `SatakeTheory.Stratification.Realisation.stepImages_map`: universal images after the functor.
* `SatakeTheory.StepAlgebra.exists_isStratified_of_map`: the functor on all tuples.
-/

universe t w v₁ u₁ v₂ u₂ v₃ u₃ v' u' v'' u''

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad Functor
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

variable {𝒳 : Type u₁} [Category.{v₁} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {𝒴 : Type u₂}
  [Category.{v₂} 𝒴] {Q : 𝒴 ⥤ FactorisationOperad.{w}} {Φ : 𝒳 ⥤ 𝒴}
  (hk : ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) (x : 𝒳), KeepsAt P Q Φ f x)
  {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}
  {𝒯' : FactorisationOperad.{w} → Type u''} [∀ X, Category.{v''} (𝒯' X)]
  [∀ X, HasZeroObject (𝒯' X)] [∀ X, HasShift (𝒯' X) ℤ] [∀ X, Preadditive (𝒯' X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯' X) n).Additive] [∀ X, Pretriangulated (𝒯' X)]
  {T' : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯' X ⥤ 𝒯' Y} {h' : HasColourStrata T'}
  (M : h.stratification.Realisation P) (M' : h'.stratification.Realisation Q)
  {G : ∀ X, 𝒯 X ⥤ 𝒯' X}
  (hG : ∀ X A, ∃ e : Φ.obj ((M.incl X).obj A) ≅ (M'.incl X).obj ((G X).obj A),
    Q.IsHomLift (𝟙 X) e.hom)

include hk hG

namespace Stratification.Realisation

/-- The functor takes universal images to universal images. -/
theorem stepImages_map {Z : ℕ → 𝒳} {X : FactorisationOperad.{w}} {A : 𝒯 X}
    (hA : M.stepImages Z X A) : M'.stepImages (fun m => Φ.obj (Z m)) X ((G X).obj A) := by
  obtain ⟨m, g, φ, hφ⟩ := hA
  obtain ⟨e, he⟩ := hG X A
  have := hk g _ φ hφ
  exact ⟨m, g, Φ.map φ ≫ e.hom, isStronglyCocartesian_comp_isIso g (Φ.map φ) e.hom⟩

/-- An object whose transport is a universal image has a transport that is one after the functor. -/
theorem stepImages_map_transport {Z : ℕ → 𝒳} {X U : FactorisationOperad.{w}} {N : 𝒯 X} {r : X ⟶ U}
    (hN : M.stepImages Z U ((T r).obj N)) :
    M'.stepImages (fun m => Φ.obj (Z m)) U ((T' r).obj ((G X).obj N)) := by
  obtain ⟨m, g, φ, hφ⟩ := stepImages_map hk M M' hG hN
  obtain ⟨e, he⟩ := hG X N
  obtain ⟨e', he'⟩ := hG U ((T r).obj N)
  let p : (M.incl X).obj N ⟶ (M.incl U).obj ((T r).obj N) := (M.push r).app N
  have := hk r _ p (M.isStronglyCocartesian r N)
  have h₁ := isStronglyCocartesian_comp (.of_isIso Q (𝟙 X) e.inv)
    (isStronglyCocartesian_comp_isIso r (Φ.map p) e'.hom) (Category.id_comp r).symm
  obtain ⟨i, -⟩ := M'.exists_iso_of_isStronglyCocartesian _ h₁ ((M'.push r).app _)
    (M'.isStronglyCocartesian r _)
  have := M'.isHomLift i.hom
  exact ⟨m, g, φ ≫ (M'.incl U).map i.hom,
    isStronglyCocartesian_comp_isIso g φ ((M'.incl U).map i.hom)⟩

end Stratification.Realisation

variable (hΦ : Φ ⋙ Q = P) {A : StepAlgebra P} (hP : HasTuples P) (hQ : HasTuples Q)
  (hA : ∀ {p : ℕ} (i : Fin p), P.IsStronglyCocartesian (singleStep i) (A.member i))
  (hm : IsSplitOver P convolvePair A.mul) {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C]
  {F : OneLabelFunctor C Q} {Λ : Type t} {V : Λ → C}
  {κ : ∀ l, F.toFunctor.obj (V l) ⟶ Φ.obj A.obj} (hκ : ∀ l, Q.IsHomLift (𝟙 (steps 1)) (κ l))
  (hs : KeepsSums Q κ) {𝒬 : ObjectProperty 𝒴} (h𝒬 : IsTupleClass Q 𝒬)
  (h𝒬' : IsStrataClass T' fun X => 𝒬.inverseImage (M'.incl X)) (hA𝒬 : 𝒬 (Φ.obj A.obj))

include hΦ hP hQ hA hm hκ hs h𝒬 h𝒬' hA𝒬 in
/-- **Commutative algebras that are sums of values after a pullback** extend to all tuples. -/
theorem StepAlgebra.exists_isStratified_of_map (E : A.Exchange)
    (hr : h.stratification.IsRigid
      (fun X => ObjectProperty.inverseImage (fun J => 𝒬 ((M'.incl X).obj J) ∧
        F.IsCoveredByJoins M' J) (G X))
      fun X => ObjectProperty.inverseImage (fun N => 𝒬 ((M'.incl X).obj N) ∧
        OneLabelFunctor.HasStrataIn M' (OneLabelFunctor.IsMadeFromJoins.{t} F M') N) (G X)) :
    ∃ (S : FactorisationOperad.{w} ⥤ 𝒳) (i : ∀ p, A.tuple p ≅ S.obj (steps p)),
      (∀ p, P.IsHomLift (𝟙 (steps p)) (i p).hom) ∧ (∀ {p q : ℕ} (g : steps p ⟶ steps q),
        (i p).hom ≫ S.map g = A.map g ≫ (i q).hom) ∧ M.IsStratified
          (fun X => ObjectProperty.inverseImage (fun N => 𝒬 ((M'.incl X).obj N) ∧
            OneLabelFunctor.HasStrataIn M' (OneLabelFunctor.IsMadeFromJoins.{t} F M') N) (G X)) S := by
  have hT (p : ℕ) : Q.obj (Φ.obj (A.tuple p)) = steps p :=
    (Functor.congr_obj hΦ (A.tuple p)).trans (A.obj_tuple p)
  have hm' {p} (i : Fin p) := hk _ _ _ (hA i)
  have hK : Q.obj (Φ.obj A.obj) = steps 1 := (Functor.congr_obj hΦ A.obj).trans
    (IsHomLift.codomain_eq P convolvePair A.mul)
  have h𝒬T {X} {B : 𝒯' X} (hB : M'.stepImages (fun m => Φ.obj (A.tuple m)) X B) :
      𝒬 ((M'.incl X).obj B) := by
    obtain ⟨m, g, a, ha⟩ := hB
    exact h𝒬.image ha (h𝒬.tuple (hT m) (fun b => positionMap_steps b ▸ hm' b) fun _ => hA𝒬)
  refine A.exists_isStratified hP hA hm E M hr (fun X B hB => ?_) fun {X N} hN => ?_
  · have hB' := Stratification.Realisation.stepImages_map hk M M' hG hB
    obtain ⟨m, g, a, ha⟩ := id hB'
    exact ⟨h𝒬T hB', OneLabelFunctor.isCoveredByJoins_of_keepsSums hQ hκ hs hK (hT m) hm' ha⟩
  · have key {U} (r : X ⟶ U) (hr : IsUnaryMap r) (hU : ∃ c, IsSeparateAt U c) :=
      Stratification.Realisation.stepImages_map_transport hk M M' hG (hN r hr hU)
    refine ⟨h𝒬'.of_strata fun r hr hU => h𝒬T (key r hr hU), fun {U r} hr hU => ?_⟩
    obtain ⟨m, g, a, ha⟩ := key r hr hU
    obtain ⟨c, hc, -⟩ := hU
    obtain ⟨d, rfl⟩ := exists_eq_single hc
    exact OneLabelFunctor.isMadeFromJoins_incl_iff.2
      (OneLabelFunctor.madeFrom_valueJoins_of_keepsSums hQ hκ hs hK (hT m) hm' ha)

end SatakeTheory
