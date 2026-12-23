import Canon.Lemmas.MainEquivalence.Reducible.FormSquares
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.NamedCounits

/-!
# Values of forms on exterior products

A form on an exterior product over a prestack has a value at a point `x` of the curve.  This is a
form on the product of the values, over the local systems.

## Main definitions and results

* `MainEquivalence.formAt`: the value of a form.
* `MainEquivalence.valueForm`: the value of a form on an exterior product.
* `MainEquivalence.map_comp_valueForm`: values of forms on two inverse images in a row.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsStatement LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {BG BL BM V : Prestack k}

/-- The value at `x` of a form. -/
def formAt {W : Prestack k} (h : BM ⟶ W) {O : ColoursQCoh hm W}
    (e : (pullbackColourMap hm h).obj O ⟶ 𝟙_ _) :
    (pullbackColourMap hm (localSystemsMap X h)).obj
      ((pullbackColourMap hm (evaluationAt x W)).obj O) ⟶ 𝟙_ _ :=
  (evaluationIso x h).inv.app O ≫ imageForm (.refl _) e

/-- The value at `x` of a form on an exterior product. -/
def valueForm (a : BM ⟶ BL) (b : BM ⟶ BG) {χ : ColoursQCoh hm BL} {𝒱 : ColoursQCoh hm BG}
    (e : (pullbackColourMap hm a).obj χ ⊗ (pullbackColourMap hm b).obj 𝒱 ⟶ 𝟙_ _) :
    (pullbackColourMap hm (localSystemsMap X a)).obj
        ((pullbackColourMap hm (evaluationAt x BL)).obj χ) ⊗
      (pullbackColourMap hm (localSystemsMap X b)).obj
        ((pullbackColourMap hm (evaluationAt x BG)).obj 𝒱) ⟶ 𝟙_ _ :=
  (exteriorIso (evaluationIso x b) (evaluationIso x a) χ 𝒱).inv ≫
    (pullbackColourMap hm (evaluationAt x BM)).map e ≫ Functor.OplaxMonoidal.η _

/-- **Values of forms** on two inverse images in a row. -/
theorem map_comp_valueForm {h : BM ⟶ prod BG BL} {a : BM ⟶ BL} (ha : h ≫ prod.snd BG BL = a)
    {b : BM ⟶ BG} (hb : h ≫ prod.fst BG BL = b)
    -- two maps of local systems in a row
    {i : V ⟶ localSystems X (prod BG BL)} {s : localSystems X BM ⟶ V}
    (hs : s ≫ i = localSystemsMap X h) {q : V ⟶ localSystems X BG}
    (hq : i ≫ localSystemsMap X (prod.fst BG BL) = q) (hq' : s ≫ q = localSystemsMap X b)
    {r : V ⟶ localSystems X BL} (hr : i ≫ localSystemsMap X (prod.snd BG BL) = r)
    (hr' : s ≫ r = localSystemsMap X a)
    -- the forms
    {χ : ColoursQCoh hm BL} {𝒱 : ColoursQCoh hm BG}
    {𝓜 𝓡 : ColoursQCoh hm (localSystems X (prod BG BL))}
    {f : 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod BG BL))).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj χ ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj 𝒱) ⟶ 𝓡}
    {γ : (pullbackColourMap hm i).obj 𝓡 ⟶ 𝟙_ _}
    {ψ : (pullbackColourMap hm (localSystemsMap X h)).obj 𝓜 ⟶ 𝟙_ _}
    {e : (pullbackColourMap hm h).obj ((pullbackColourMap hm (prod.snd BG BL)).obj χ ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj 𝒱) ⟶ 𝟙_ _}
    (hf : (pullbackColourMap hm (localSystemsMap X h)).map f ≫
        imageForm (pullbackColourMapOfEq hm hs) γ =
      δ (pullbackColourMap hm (localSystemsMap X h)) _ _ ≫ (ψ ⊗ₘ formAt x h e) ≫ (λ_ _).hom) :
    let I := pullbackColourMap hm i
    let S := pullbackColourMap hm s
    S.map (I.map f ≫ γ) ≫ Functor.OplaxMonoidal.η S =
      unitMap (I ⋙ S) ((pullbackColourMapOfEq hm hs).inv.app 𝓜 ≫ ψ) _ ≫
        (I ⋙ S).map (exteriorIso (evaluationIso x (prod.fst BG BL))
          (evaluationIso x (prod.snd BG BL)) χ 𝒱).hom ≫
        (boxIso
          (compositeIso (pullbackColourMapOfEq hm hr).symm (pullbackColourMapOfEq hm hr').symm)
          (compositeIso (pullbackColourMapOfEq hm hq).symm (pullbackColourMapOfEq hm hq').symm)
            _ _).hom ≫
        valueForm x a b ((boxIso (pullbackColourMapOfEq hm ha).symm
          (pullbackColourMapOfEq hm hb).symm χ 𝒱).inv ≫ e) := by
  have hE {Y Z : Prestack k} (g : Y ⟶ Z) := exists_evaluationIso_app (hm := hm) x g
  have h₁ := comp_compositeIso_of_eqToHom (κ := pullbackColourMapOfEq hm hs)
    (e := evaluationIso x h) (ω := evaluationIso x (prod.fst BG BL)) (ω₁ := evaluationIso x b)
    (κ₀ := pullbackColourMapOfEq hm hb) (κ₁ := pullbackColourMapOfEq hm hq)
    (κ₂ := pullbackColourMapOfEq hm hq') (exists_pullbackColourMapOfEq_app hm hs) (hE h) (hE _)
    (hE b) (exists_pullbackColourMapOfEq_app hm hb) (exists_pullbackColourMapOfEq_app hm hq)
    (exists_pullbackColourMapOfEq_app hm hq') 𝒱
  have h₂ := comp_compositeIso_of_eqToHom (κ := pullbackColourMapOfEq hm hs)
    (e := evaluationIso x h) (ω := evaluationIso x (prod.snd BG BL)) (ω₁ := evaluationIso x a)
    (κ₀ := pullbackColourMapOfEq hm ha) (κ₁ := pullbackColourMapOfEq hm hr)
    (κ₂ := pullbackColourMapOfEq hm hr') (exists_pullbackColourMapOfEq_app hm hs) (hE h) (hE _)
    (hE a) (exists_pullbackColourMapOfEq_app hm ha) (exists_pullbackColourMapOfEq_app hm hr)
    (exists_pullbackColourMapOfEq_app hm hr') χ
  exact map_comp_eq_unitMap_of_forms (pullbackColourMapOfEq hm hs) (evaluationIso x h)
    (evaluationIso x (prod.fst BG BL)) (evaluationIso x (prod.snd BG BL))
    (compositeIso (pullbackColourMapOfEq hm hq).symm (pullbackColourMapOfEq hm hq').symm)
    (compositeIso (pullbackColourMapOfEq hm hr).symm (pullbackColourMapOfEq hm hr').symm)
    (pullbackColourMapOfEq hm hb).symm (pullbackColourMapOfEq hm ha).symm (evaluationIso x b)
    (evaluationIso x a) h₁ h₂ (ξ := formAt x h e) rfl hf

end MainEquivalence

end
