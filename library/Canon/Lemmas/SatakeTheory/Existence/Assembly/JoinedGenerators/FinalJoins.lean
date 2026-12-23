import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlong
import Canon.Lemmas.SatakeTheory.Existence.FinalTuples
import Canon.Lemmas.SatakeTheory.Existence.TupleSums

/-!
# Final arrows to joins

Over the operators of the factorisation operad, let `u` be a direct summand of `w` over one step and
let a functor `T` carry `u` to a value of a functor `F`, so that the inclusion gives a final arrow
to `T w`.  If the joins of copies of `u` and `w` have the same property, then the value of `T` at a
join of copies of `w` has a final arrow from the join of the values of `F`.

## Main definitions and results

* `SatakeTheory.IsJoinOf`: joins of copies of an object.
* `SatakeTheory.exists_isFinalFrom_join`: final arrows to joins.
-/

universe w

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

variable {𝒳 𝒴 ℳ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* ℳ]
  (P : 𝒳 ⥤ FactorisationOperad.{w}) {Q : 𝒴 ⥤ FactorisationOperad.{w}}
  {M : ℳ ⥤ FactorisationOperad.{w}} {F : 𝒴 ⥤ ℳ} {T : 𝒳 ⥤ ℳ} {n : ℕ}
  {d : FactorisationColour.{w}} (f : steps n ⟶ single d)

/-- An object over one colour is the join of copies of an object over one step. -/
def IsJoinOf (u z : 𝒳) : Prop :=
  ∃ (y : 𝒳) (m : Fin n → (y ⟶ u)) (φ : y ⟶ z),
    (∀ a, P.IsStronglyCocartesian (singleStep a) (m a)) ∧ P.IsStronglyCocartesian f φ

variable {P f}
  (hP : HasTuples P) (hQ : HasTuples Q) (hM : HasTuples M) (hF : F ⋙ M = Q) (hT : T ⋙ M = P)
  (hk : ∀ ⦃X Y : FactorisationOperad.{w}⦄ (f : X ⟶ Y) a, KeepsAt Q M F f a)

include hP in
/-- Tuples of direct summands are direct summands. -/
theorem exists_tuple_retract {u w x : 𝒳} (r : Retract u w) (hi : P.IsHomLift (𝟙 (steps 1)) r.i)
    (hr : P.IsHomLift (𝟙 (steps 1)) r.r) (m : Fin n → (x ⟶ w))
    (hm : ∀ a, P.IsStronglyCocartesian (singleStep a) (m a)) (hx : P.obj x = steps n) :
    ∃ (z : 𝒳) (e : Fin n → (z ⟶ u)) (s : Retract z x), P.obj z = steps n ∧
      (∀ a, P.IsStronglyCocartesian (singleStep a) (e a)) ∧ P.IsHomLift (𝟙 (steps n)) s.i ∧
        P.IsHomLift (𝟙 (steps n)) s.r ∧ ∀ a, s.i ≫ m a = e a ≫ r.i := by
  have hS := hP.hasStepTuples
  obtain ⟨z, e, hz, he⟩ := hS.exists_tuple (fun _ : Fin n => u) fun _ =>
    IsHomLift.domain_eq P (𝟙 (steps 1)) r.i
  obtain ⟨j, ⟨hj, hjm⟩, -⟩ := hS.existsUnique_lift m hx hm (𝟙 (steps n)) hz (fun a => e a ≫ r.i)
    fun a => by
      rw [Category.id_comp]
      exact isHomLift_comp_of_id_right (f := singleStep a) (e a) r.i
  obtain ⟨s, ⟨hs, hse⟩, -⟩ := hS.existsUnique_lift e hz he (𝟙 (steps n)) hx (fun a => m a ≫ r.r)
    fun a => by
      rw [Category.id_comp]
      exact isHomLift_comp_of_id_right (f := singleStep a) (m a) r.r
  refine ⟨z, e, ⟨j, s, ?_⟩, hz, he, hj, hs, hjm⟩
  refine (hS.existsUnique_lift e hz he (𝟙 (steps n)) hz e fun a => by
    rw [Category.id_comp]
    exact (he a).toIsHomLift).unique ⟨isHomLift_id_comp j s, fun a => ?_⟩
      ⟨IsHomLift.id hz, fun a => Category.id_comp _⟩
  rw [Category.assoc, hse, reassoc_of% hjm, r.retract, Category.comp_id]

include hP hQ hM hF hT hk

/-- **Final arrows to joins.** -/
theorem exists_isFinalFrom_join (hks : ∀ (a : Fin n) x, KeepsAt P M T (singleStep a) x)
    (hkf : ∀ x, KeepsAt P M T f x) {u w : 𝒳} (r : Retract u w)
    (hi : P.IsHomLift (𝟙 (steps 1)) r.i) (hr : P.IsHomLift (𝟙 (steps 1)) r.r) {a₀ : 𝒴}
    (θ : F.obj a₀ ≅ T.obj u) (hθ : M.IsHomLift (𝟙 (steps 1)) θ.hom)
    (h₁ : IsFinalFrom Q M F (steps 1) (θ.hom ≫ T.map r.i))
    (h₂ : ∀ ⦃z x : 𝒳⦄ (s : Retract z x), IsJoinOf P f u z → IsJoinOf P f w x →
      P.IsHomLift (𝟙 (single d)) s.i → P.IsHomLift (𝟙 (single d)) s.r →
        ∀ ⦃b : 𝒴⦄ (η : F.obj b ≅ T.obj z), M.IsHomLift (𝟙 (single d)) η.hom →
          IsFinalFrom Q M F (single d) (η.hom ≫ T.map s.i))
    {x x' : 𝒳} (m : Fin n → (x ⟶ w)) (hm : ∀ a, P.IsStronglyCocartesian (singleStep a) (m a))
    (hx : P.obj x = steps n) (φ : x ⟶ x') (hφ : P.IsStronglyCocartesian f φ) :
    ∃ (b b' : 𝒴) (γ : b ⟶ b') (c : F.obj b ⟶ T.obj x) (c' : F.obj b' ⟶ T.obj x'),
      Q.IsStronglyCocartesian f γ ∧ IsFinalFrom Q M F (steps n) c ∧
        IsFinalFrom Q M F (single d) c' ∧ F.map γ ≫ c' = c ≫ T.map φ := by
  subst hT hF
  -- the tuple of copies of the direct summand and its join
  obtain ⟨z, e, j, hz, he, hji, hjr, hjm⟩ := exists_tuple_retract hP r hi hr m hm hx
  obtain ⟨z', ψ, hψ⟩ := hP.hasImages f z hz
  obtain ⟨i', hi', hψi⟩ := exists_fac (g := 𝟙 (single d)) hψ
    (isHomLift_comp_of_id_left (f := f) j.i φ) (Category.comp_id f).symm
  obtain ⟨r', hr', hφr⟩ := exists_fac (g := 𝟙 (single d)) hφ
    (isHomLift_comp_of_id_left (f := f) j.r ψ) (Category.comp_id f).symm
  have hz' := IsHomLift.codomain_eq (T ⋙ M) f ψ
  let s : Retract z' x' := ⟨i', r', eq_of_fac hψ (isHomLift_id_comp i' r') (IsHomLift.id hz') (by
    rw [reassoc_of% hψi, hφr, ← Category.assoc, j.retract, Category.id_comp, Category.comp_id])⟩
  -- the tuple of copies of the value and its join
  obtain ⟨b, q, hb, hq⟩ := hQ.hasStepTuples.exists_tuple (fun _ : Fin n => a₀) fun _ =>
    IsHomLift.domain_eq M (𝟙 (steps 1)) θ.hom
  obtain ⟨b', γ, hγ⟩ := hQ.hasImages f b hb
  obtain ⟨η, hη, hηe⟩ := hM.hasStepTuples.exists_iso (fun a => F.map (q a) ≫ θ.hom)
    (fun a => T.map (e a)) hb hz (fun a => by
      have := hk _ _ _ (hq a)
      exact isStronglyCocartesian_comp_isIso _ _ _) fun a => hks a _ _ (he a)
  have hFγ := hk _ _ _ hγ
  have hψT := hkf _ _ hψ
  have : M.IsStronglyCocartesian f (η.hom ≫ T.map ψ) := by
    simpa using (inferInstance : M.IsStronglyCocartesian (𝟙 (steps n) ≫ f) (η.hom ≫ T.map ψ))
  obtain ⟨η', hη', hηγ⟩ := Functor.exists_iso_of_isStronglyCocartesian (π := M) (f := f) (F.map γ)
    (η.hom ≫ T.map ψ)
  refine ⟨b, b', γ, η.hom ≫ T.map j.i, η'.hom ≫ T.map s.i, hγ, ?_,
    h₂ s ⟨z, e, ψ, he, hψ⟩ ⟨x, m, φ, hm, hφ⟩ hi' hr' η' hη', ?_⟩
  · have key : ∀ a : Fin n, singleStep.{w} a = positionMap (steps n) a := fun a =>
      selectSteps_eq_positionMap _
    have hc := isHomLift_map_of_comp T M (𝟙 (steps n)) j.i
    refine isFinalFrom_of_members (X := steps n) hQ hM rfl hk (isHomLift_id_comp _ _)
      (A := fun _ => a₀) (Y := fun _ => T.obj w) q (fun a => T.map (m a)) (fun a => key a ▸ hq a)
      (fun a => key a ▸ hks a x _ (hm a)) (m := fun _ => θ.hom ≫ T.map r.i) (fun _ => h₁)
      fun a => ?_
    rw [Category.assoc, ← T.map_comp, hjm, T.map_comp, ← reassoc_of% hηe a]
  · rw [reassoc_of% hηγ, ← T.map_comp, hψi, T.map_comp, Category.assoc]

end SatakeTheory
