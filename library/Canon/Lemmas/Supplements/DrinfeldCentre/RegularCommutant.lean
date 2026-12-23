/-
A linear monoidal bicategory is the commutant of the endofunctors of its regular module.
-/
import Canon.Lemmas.Supplements.DrinfeldCentre.NaturalInverse
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.DoubleCommutant

/-!
# The regular module of a linear monoidal bicategory

Let `C` be a linear monoidal bicategory and let it act on itself.  Then the action is a monoidal
equivalence from `C` to the endofunctors of `C` that commute with the endofunctors of the regular
module.

* `Supplements.isEquivalence_of_tensorAbsorption`: a monoidal homomorphism that absorbs an object
  equivalent to the unit is an equivalence.
* `Supplements.isEquivalence_commHomomorphism_regular`: the monoidal equivalence.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Supplements

section Absorption

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {MB' : MonoidalBicategory B'}

/-- An equivalence with the unit, next to an object, is an equivalence. -/
theorem isEquivalence_toObject {S : TensorAssociator B} (U : TensorUnit S) {p : B} {l : p ⟶ U.unit}
    (hl : Bicategory.IsEquivalence l) (c : B) : Bicategory.IsEquivalence (toObject U l c) :=
  (SymBicatGeneral.isEquivalence_tensorHom S (isEquivalence_id c) hl).comp
    ⟨U.rInvApp c, ⟨(U.rUnitIso c).symm⟩, ⟨U.rCounitIso c⟩⟩

/-- **A monoidal homomorphism that absorbs an object equivalent to the unit is an equivalence.** -/
theorem isEquivalence_of_tensorAbsorption (H : MonoidalHomomorphism MB MB') (Ξ : B' ⥤ᵖ B) {y : B}
    {l : y ⟶ MB.tensorUnit.unit} (hl : Bicategory.IsEquivalence l)
    (a : ∀ T, H.obj (Ξ.obj T) ⟶ MB'.tensorObj T (H.obj y))
    (ha : ∀ T, Bicategory.IsEquivalence (a T))
    (n : ∀ {S T : B'} (t : S ⟶ T), H.map (Ξ.map t) ≫ a T ≅ a S ≫ MB'.tensorHom t (𝟙 (H.obj y)))
    (hn : ∀ {S T : B'} {t t' : S ⟶ T} (γ : t ⟶ t'), LegsComm (n t) (n t') (H.map₂ (Ξ.map₂ γ))
      (MB'.tensor.map₂ (γ ×ₘ 𝟙 (𝟙 (H.obj y)))))
    (x : ∀ c, MB.tensorObj c y ⟶ Ξ.obj (H.obj c)) (hx : ∀ c, Bicategory.IsEquivalence (x c))
    (m : ∀ {c d : B} (f : c ⟶ d), MB.tensorHom f (𝟙 y) ≫ x d ≅ x c ≫ Ξ.map (H.map f))
    (hm : ∀ {c d : B} {f g : c ⟶ d} (η : f ⟶ g), LegsComm (m f) (m g)
      (MB.tensor.map₂ (η ×ₘ 𝟙 (𝟙 y))) (Ξ.map₂ (H.map₂ η))) : H.toPseudofunctor.IsEquivalence := by
  have hxe := hx
  choose x' hx' using hx
  let η (c : B) : 𝟙 _ ≅ x c ≫ x' c := (hx' c).1.some
  let m' {c d : B} (f : c ⟶ d) : Ξ.map (H.map f) ≫ x' d ≅ x' c ≫ MB.tensorHom f (𝟙 y) :=
    inverseSquare (hxe c) (η c) (η d) (m f)
  let u := imageToUnit H l
  have hu : Bicategory.IsEquivalence u :=
    (SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor hl).comp
      ⟨H.ι.hom, ⟨H.ι.counit.symm⟩, ⟨H.ι.unit.symm⟩⟩
  refine isEquivalence_of_naturalInverse H.toPseudofunctor Ξ
    (κ := fun c => x' c ≫ toObject MB.tensorUnit l c) (fun c => ?_)
    (fun f => pasteNat (m' f) (toObjectNat MB.tensorUnit l (Iso.refl (𝟙 y)) f))
    (fun {c d f g} γ => ?_) (lam := fun T => a T ≫ toObject MB'.tensorUnit u T) (fun T => ?_)
    (fun t => pasteNat (n t) (toObjectNat MB'.tensorUnit u (Iso.refl (𝟙 _)) t)) fun γ => ?_
  · exact IsEquivalence.comp ⟨x c, ⟨(hx' c).2.some.symm⟩, ⟨(η c).symm⟩⟩
      (isEquivalence_toObject MB.tensorUnit hl c)
  · exact (IsInverseSquare.legs (hxe c) (isInverseSquare_inverseSquare (hxe c) (η c) (η d) (m f))
      (isInverseSquare_inverseSquare (hxe c) (η c) (η d) (m g)) (hm γ)).pasteNat
        (toObjectNat_legs MB.tensorUnit l (Iso.refl _) γ)
  · exact (ha T).comp (isEquivalence_toObject MB'.tensorUnit hu T)
  · exact (hn γ).pasteNat (toObjectNat_legs MB'.tensorUnit u (Iso.refl _) γ)

end Absorption

variable (k : Type w) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] (MC : MonoidalBicategory C)
  [(ModuleTwoCategory.regular MC).IsLinear k]

/-- **A monoidal bicategory with linear 2-morphisms is the commutant of the endofunctors of its
regular module.** -/
theorem isEquivalence_commHomomorphism_regular :
    (commHomomorphism k (ModuleTwoCategory.regular MC)).toPseudofunctor.IsEquivalence := by
  let G := ModuleTwoFunctor.id (ModuleTwoCategory.regular MC)
  have hG : G.toPseudofunctor.IsLinear k := isLinear_id k
  let m := MC.tensorUnit.unit
  exact isEquivalence_of_tensorAbsorption (commHomomorphism k (ModuleTwoCategory.regular MC))
    (valueFunctor k G m) (l := 𝟙 m) (isEquivalence_id m) (absorb hG · m)
    (isEquivalence_absorb hG · m) (absorbNat hG · m) (absorbNat_legs hG m) (G.χApp · m)
    (G.isEquivalence_χApp · m) (FarTopology.Fusion.passNat G · m) (legsComm_passNat_map₂ G · m)

end Supplements

end
