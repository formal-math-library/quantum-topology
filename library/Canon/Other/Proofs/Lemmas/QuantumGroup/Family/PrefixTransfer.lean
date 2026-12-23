import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.PrefixBaseChange

/-!
# Specialisation of full twists on coloured singular vectors

Extension of scalars carries full twists and projections on colours to those of the extensions.
So if the full twist acts by a scalar on the coloured singular vectors of one weight after an
injective extension of scalars, it does so after every extension in which the singular vectors
are those of the family.

## Main definitions

* `Canon.WeightRepresentation.baseChangeEndHom`: extension of scalars on endomorphisms, through an
  isomorphism.

## Main results

* `Canon.WeightRepresentation.baseChangePower_prefixTwist`, `baseChangePower_prefixColour`
* `Canon.WeightRepresentation.prefixTwist_eq_smul_of_baseChange`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon

universe u v w

namespace WeightRepresentation

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (T : Type u) [CommRing T] [Algebra S T]

/-- Extension of scalars on endomorphisms, through an isomorphism of the extension. -/
def baseChangeEndHom {V : WeightRepresentation R q}
    {V' : WeightRepresentation R (baseParameter T q)} (e : V.baseChange T ≅ V') :
    CategoryTheory.End V →* CategoryTheory.End V' where
  toFun f := e.inv ≫ mapBaseChange T f ≫ e.hom
  map_one' := by
    rw [CategoryTheory.End.one_def, mapBaseChange_id, Category.id_comp, Iso.inv_hom_id]
    rfl
  map_mul' f g := by
    simp only [CategoryTheory.End.mul_def, mapBaseChange_comp, Category.assoc,
      Iso.hom_inv_id_assoc]

/-- The value of `baseChangeEndHom` as an intertwining. -/
theorem baseChangeEndHom_iff {V : WeightRepresentation R q}
    {V' : WeightRepresentation R (baseParameter T q)} (e : V.baseChange T ≅ V')
    (f : CategoryTheory.End V) (f' : CategoryTheory.End V') :
    baseChangeEndHom T e f = f' ↔ mapBaseChange T f ≫ e.hom = e.hom ≫ f' :=
  e.inv_comp_eq

variable {Y L Z : WeightRepresentation R q}

/-- Extension of scalars carries full twists to those of the extensions. -/
theorem baseChangePower_prefixTwist (c : Y.tensor Y ⟶ Y.tensor Y) (N m : ℕ) :
    mapBaseChange T (prefixTwist c N m) ≫ (baseChangePower T Y N).hom =
      (baseChangePower T Y N).hom ≫ prefixTwist (baseChangePair T c) N m := by
  refine (baseChangeEndHom_iff T _ _ _).1 ?_
  rw [prefixTwist, prefixTwist, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ =>
    (map_doubleCrossing (pairSeq c N) (baseChangeEndHom T (baseChangePower T Y N)) i fun j _ =>
      ((baseChangeEndHom_iff T _ _ _).2 (baseChangePower_pairSeq T c N j)).symm).symm

/-- Extension of scalars carries projections on colours to those of the extensions. -/
theorem baseChangePower_prefixColour {C : Type*} (g : C → (Y ⟶ Y)) (N : ℕ) {m : ℕ}
    (r : Fin m → C) :
    mapBaseChange T (prefixColour g N r) ≫ (baseChangePower T Y N).hom =
      (baseChangePower T Y N).hom ≫ prefixColour (fun a => mapBaseChange T (g a)) N r := by
  refine (baseChangeEndHom_iff T _ _ _).1 ?_
  rw [prefixColour, prefixColour, map_list_prod, List.map_ofFn]
  refine congrArg _ (congrArg _ (funext fun j => (baseChangeEndHom_iff T _ _ _).2 ?_))
  simp only [singleSeq]
  split_ifs with h
  · exact baseChangePower_powerSingle T _ N j h
  · exact (congrArg (· ≫ _) (mapBaseChange_id T _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Extension of scalars carries the inclusion of coloured vectors to that of the extensions. -/
theorem baseChangePower_prefixColour_prefixIncl {C : Type*} (iL : L ⟶ Y) (iZ : Z ⟶ Y)
    (g : C → (Z ⟶ Z)) {m : ℕ} (r : Fin m → C) :
    mapBaseChange T
        ((tensorLeftHom L _ (prefixColour g m r) : L.tensor (Z.tensorPower m) ⟶ _) ≫
          prefixIncl iL iZ m) ≫ (baseChangePower T Y (m + 1)).hom =
      (baseChangeTensorPower T L Z m).hom ≫
        ((tensorLeftHom (L.baseChange T) _ (prefixColour (fun a => mapBaseChange T (g a)) m r) :
            (L.baseChange T).tensor ((Z.baseChange T).tensorPower m) ⟶ _) ≫
          prefixIncl (mapBaseChange T iL) (mapBaseChange T iZ) m) := by
  rw [mapBaseChange_comp, Category.assoc, baseChangePower_prefixIncl]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (baseChangeTensorPower_tensorHom T
    (baseChangePower_prefixColour T g m r))).trans (Category.assoc _ _ _))

section Transfer

variable (K : Type u) [CommRing K] [Algebra S K] {V U : WeightRepresentation R q}
  {ν : X} {h : V ⟶ U} {f : CategoryTheory.End U} {a : S}

/-- An eigenvalue identity on the singular vectors of one weight after an injective extension of
scalars holds at every extension where the singular vectors are those of the family. -/
theorem eqOn_singular_smul_of_baseChange (hT : Function.Injective (algebraMap S T))
    {V₁ U₁ : WeightRepresentation R (baseParameter T q)}
    (eV : V.baseChange T ≅ V₁) (eU : U.baseChange T ≅ U₁) {h₁ : V₁ ⟶ U₁}
    {f₁ : CategoryTheory.End U₁} (hh₁ : mapBaseChange T h ≫ eU.hom = eV.hom ≫ h₁)
    (hf₁ : mapBaseChange T f ≫ eU.hom = eU.hom ≫ f₁)
    (heq : ∀ y ∈ singular V₁ ν,
      f₁.toLinearMap (h₁.toLinearMap y) = algebraMap S T a • h₁.toLinearMap y)
    (hν : singular (V.baseChange K) ν = (singular V ν).baseChange K)
    {V₂ U₂ : WeightRepresentation R (baseParameter K q)}
    (eV' : V.baseChange K ≅ V₂) (eU' : U.baseChange K ≅ U₂) {h₂ : V₂ ⟶ U₂}
    {f₂ : CategoryTheory.End U₂} (hh₂ : mapBaseChange K h ≫ eU'.hom = eV'.hom ≫ h₂)
    (hf₂ : mapBaseChange K f ≫ eU'.hom = eU'.hom ≫ f₂) :
    ∀ y ∈ singular V₂ ν, f₂.toLinearMap (h₂.toLinearMap y) = algebraMap S K a •
      h₂.toLinearMap y := by
  have base : ∀ x ∈ singular V ν,
      (f.toLinearMap ∘ₗ h.toLinearMap) x = (a • h.toLinearMap) x := by
    refine V.eqOn_singular_of_baseChange T hT fun y hy => ?_
    refine Function.LeftInverse.injective (g := eU.inv.toLinearMap)
      (fun z => congrArg (fun m => m.toLinearMap z) eU.hom_inv_id) ?_
    have e₁ := congrArg (fun m => m.toLinearMap y) hh₁
    have e₂ := congrArg (fun m => m.toLinearMap ((mapBaseChange T h).toLinearMap y)) hf₁
    simp only [comp_toLinearMap, LinearMap.comp_apply] at e₁ e₂
    change eU.hom.toLinearMap ((f.toLinearMap ∘ₗ h.toLinearMap).baseChange T y) =
      eU.hom.toLinearMap ((a • h.toLinearMap).baseChange T y)
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.baseChange_smul,
      LinearMap.smul_apply, ← algebraMap_smul T a, map_smul]
    change eU.hom.toLinearMap ((mapBaseChange T f).toLinearMap
      ((mapBaseChange T h).toLinearMap y)) = _
    rw [e₂, e₁]
    refine (heq _ (singularMap eV.hom ν ⟨y, hy⟩).2).trans ?_
    exact congrArg _ e₁.symm
  intro y hy
  obtain ⟨y, rfl⟩ : ∃ z, eV'.hom.toLinearMap z = y :=
    ⟨eV'.inv.toLinearMap y, congrArg (fun m => m.toLinearMap y) eV'.inv_hom_id⟩
  have hy' : y ∈ singular (V.baseChange K) ν := by
    have := (singularMap eV'.inv ν ⟨_, hy⟩).2
    rwa [singularMap_apply, show eV'.inv.toLinearMap (eV'.hom.toLinearMap y) = y from
      congrArg (fun m => m.toLinearMap y) eV'.hom_inv_id] at this
  have e := V.baseChange_eqOn_singular K hν base y hy'
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.baseChange_smul,
    LinearMap.smul_apply, ← algebraMap_smul K a] at e
  have e₁ := congrArg (fun m => m.toLinearMap y) hh₂
  have e₂ := congrArg (fun m => m.toLinearMap ((mapBaseChange K h).toLinearMap y)) hf₂
  simp only [comp_toLinearMap, LinearMap.comp_apply] at e₁ e₂
  rw [← e₁, ← e₂]
  exact (congrArg eU'.hom.toLinearMap e).trans (map_smul _ _ _)

end Transfer

/-- The full twist acts by a scalar on coloured singular vectors at an extension where the
singular vectors are those of the family, if it does after an injective extension. -/
theorem prefixTwist_eq_smul_of_baseChange (hT : Function.Injective (algebraMap S T))
    (K : Type u) [CommRing K] [Algebra S K] {C : Type*} (iL : L ⟶ Y) (iZ : Z ⟶ Y)
    (c : Y.tensor Y ⟶ Y.tensor Y) (g : C → (Z ⟶ Z)) {m : ℕ} (r : Fin m → C) {ν : X} (a : S)
    (heq : ∀ y ∈ singular ((L.baseChange T).tensor ((Z.baseChange T).tensorPower m)) ν,
      (prefixTwist (baseChangePair T c) (m + 1) (m + 1)).toLinearMap
          ((prefixIncl (mapBaseChange T iL) (mapBaseChange T iZ) m).toLinearMap
            ((tensorLeftHom (L.baseChange T) _
              (prefixColour (fun a => mapBaseChange T (g a)) m r)).toLinearMap y)) =
        algebraMap S T a • (prefixIncl (mapBaseChange T iL) (mapBaseChange T iZ) m).toLinearMap
            ((tensorLeftHom (L.baseChange T) _
              (prefixColour (fun a => mapBaseChange T (g a)) m r)).toLinearMap y))
    (hν : singular ((L.tensor (Z.tensorPower m)).baseChange K) ν =
      (singular (L.tensor (Z.tensorPower m)) ν).baseChange K) :
    ∀ y ∈ singular ((L.baseChange K).tensor ((Z.baseChange K).tensorPower m)) ν,
      (prefixTwist (baseChangePair K c) (m + 1) (m + 1)).toLinearMap
          ((prefixIncl (mapBaseChange K iL) (mapBaseChange K iZ) m).toLinearMap
            ((tensorLeftHom (L.baseChange K) _
              (prefixColour (fun a => mapBaseChange K (g a)) m r)).toLinearMap y)) =
        algebraMap S K a • (prefixIncl (mapBaseChange K iL) (mapBaseChange K iZ) m).toLinearMap
            ((tensorLeftHom (L.baseChange K) _
              (prefixColour (fun a => mapBaseChange K (g a)) m r)).toLinearMap y) :=
  eqOn_singular_smul_of_baseChange T K hT (baseChangeTensorPower T L Z m)
    (baseChangePower T Y (m + 1)) (baseChangePower_prefixColour_prefixIncl T iL iZ g r)
    (baseChangePower_prefixTwist T c (m + 1) (m + 1)) heq hν (baseChangeTensorPower K L Z m)
    (baseChangePower K Y (m + 1)) (baseChangePower_prefixColour_prefixIncl K iL iZ g r)
    (baseChangePower_prefixTwist K c (m + 1) (m + 1))

end WeightRepresentation

end Canon
