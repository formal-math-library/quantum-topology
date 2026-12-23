import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Retract

/-!
# Objects induced along a functor

An object of a monoidal category is induced along a functor `E` if tensoring with it is `E`
followed by its right adjoint, as for the image of the unit under the right adjoint of a monoidal
functor with the projection formula.  Let `F` be a functor with `E ∘ F` the identity.  If the unit
is a direct summand of an induced object `C`, then `C ⊗ F b` receives a final arrow from `F b`.

## Main definitions and results

* `SatakeTheory.IsInducedAlong E C`: induced objects.
* `SatakeTheory.IsInducedAlong.comp`: composites.
* `SatakeTheory.IsInducedAlong.nonempty_iso`: products with an induced object.
* `SatakeTheory.IsInducedAlong.bijective_comp`: final arrows.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory

namespace SatakeTheory

variable {𝒞 : Type u₁} {𝒟 : Type u₂} {ℰ : Type u₃} [Category.{v₁} 𝒞] [Category.{v₂} 𝒟]
  [Category.{v₃} ℰ]

/-- Let `E` have a right adjoint `Γ` and a right inverse `F`, and let the monad of the adjunction
have a natural map to the identity.  An arrow from `F b` to its image under the monad with this
retraction is final among arrows from values of `F`. -/
theorem bijective_comp_of_retraction {E : 𝒞 ⥤ 𝒟} {Γ : 𝒟 ⥤ 𝒞} (adj : E ⊣ Γ) {F : 𝒟 ⥤ 𝒞}
    (e : F ⋙ E ≅ 𝟭 𝒟) (v : E ⋙ Γ ⟶ 𝟭 𝒞) {b : 𝒟} {u : F.obj b ⟶ Γ.obj (E.obj (F.obj b))}
    (huv : u ≫ v.app (F.obj b) = 𝟙 _) (a : 𝒟) :
    Function.Bijective fun ψ : a ⟶ b => F.map ψ ≫ u := by
  have : (F ⋙ E).Full := .of_iso e.symm
  have : (F ⋙ E).Faithful := .of_iso e.symm
  obtain ⟨ι, hι⟩ := (F ⋙ E).map_surjective ((adj.homEquiv _ _).symm u)
  have hη : ∀ {a b : 𝒟} (ψ : a ⟶ b), F.map ψ ≫ adj.unit.app (F.obj b) =
      adj.homEquiv _ _ ((F ⋙ E).map ψ) := fun ψ => by
    rw [adj.homEquiv_unit]
    exact adj.unit.naturality (F.map ψ)
  have hu : u = F.map ι ≫ adj.unit.app (F.obj b) := by
    rw [hη, hι, Equiv.apply_symm_apply]
  -- the endomorphism `ι` is invertible, as the natural endomorphisms of the identity commute
  let z : 𝟭 𝒞 ⟶ 𝟭 𝒞 := adj.unit ≫ v
  have h₁ : F.map ι ≫ z.app (F.obj b) = 𝟙 _ := by
    rw [← huv, hu, Category.assoc]
    rfl
  have h₂ : z.app (F.obj b) ≫ F.map ι = 𝟙 _ := (z.naturality (F.map ι)).symm.trans h₁
  have : IsIso (F.map ι) := ⟨_, h₁, h₂⟩
  have : IsIso ((F ⋙ E).map ι) := inferInstanceAs (IsIso (E.map (F.map ι)))
  have : IsIso ι := isIso_of_reflects_iso ι (F ⋙ E)
  have key : (fun ψ : a ⟶ b => F.map ψ ≫ u) =
      (adj.homEquiv _ _ ∘ (F ⋙ E).map) ∘ fun ψ : a ⟶ b => ψ ≫ ι := by
    funext ψ
    rw [hu, ← Category.assoc, ← F.map_comp, hη]
    rfl
  rw [key]
  exact ((adj.homEquiv _ _).bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful (F ⋙ E)).map_bijective _ _)).comp
      (asIso ι).homToEquiv.bijective

variable [MonoidalCategory 𝒞]

/-- Tensoring with the object is the functor followed by its right adjoint. -/
def IsInducedAlong (E : 𝒞 ⥤ 𝒟) (C : 𝒞) : Prop :=
  ∃ (Γ : 𝒟 ⥤ 𝒞) (_ : E ⊣ Γ), Nonempty (tensorLeft C ≅ E ⋙ Γ)

/-- Along an equivalence the unit is induced. -/
theorem isInducedAlong_unit (E : 𝒞 ⥤ 𝒟) [E.IsEquivalence] : IsInducedAlong E (𝟙_ 𝒞) :=
  ⟨E.inv, E.asEquivalence.toAdjunction, ⟨leftUnitorNatIso 𝒞 ≪≫ E.asEquivalence.unitIso⟩⟩

namespace IsInducedAlong

variable {E : 𝒞 ⥤ 𝒟} {C : 𝒞} (h : IsInducedAlong E C)
include h

theorem of_iso {E' : 𝒞 ⥤ 𝒟} {C' : 𝒞} (e : E ≅ E') (i : C ≅ C') : IsInducedAlong E' C' := by
  obtain ⟨Γ, adj, ⟨φ⟩⟩ := h
  exact ⟨Γ, adj.ofNatIsoLeft e,
    ⟨((tensoringLeft 𝒞).mapIso i).symm ≪≫ φ ≪≫ Functor.isoWhiskerRight e Γ⟩⟩

/-- **Induced objects along composites.** -/
theorem comp [MonoidalCategory 𝒟] [E.Monoidal] {E' : 𝒟 ⥤ ℰ} {B : 𝒞}
    (h' : IsInducedAlong E' (E.obj B)) : IsInducedAlong (E ⋙ E') (C ⊗ B) := by
  obtain ⟨Γ, adj, ⟨φ⟩⟩ := h
  obtain ⟨Γ', adj', ⟨φ'⟩⟩ := h'
  exact ⟨Γ' ⋙ Γ, adj.comp adj', ⟨tensorLeftTensor C B ≪≫ Functor.isoWhiskerLeft (tensorLeft B) φ ≪≫
    Functor.isoWhiskerRight ((Functor.Monoidal.commTensorLeft E B).symm ≪≫
      Functor.isoWhiskerLeft E φ') Γ⟩⟩

/-- Products with an induced object are known from the images. -/
theorem nonempty_iso {N N' : 𝒞} (e : E.obj N ≅ E.obj N') : Nonempty (C ⊗ N ≅ C ⊗ N') := by
  obtain ⟨Γ, -, ⟨φ⟩⟩ := h
  exact ⟨φ.app N ≪≫ Γ.mapIso e ≪≫ (φ.app N').symm⟩

/-- **Final arrows to products with an induced object.**  If the unit `Z` is a direct summand of the
induced object `C`, then the inclusion of a value of `F` into its product with `C` is final among
arrows from values of `F`. -/
theorem bijective_comp {F : 𝒟 ⥤ 𝒞} (e : F ⋙ E ≅ 𝟭 𝒟) {Z N : 𝒞} (r : Retract Z C) (z : Z ≅ 𝟙_ 𝒞)
    {b : 𝒟} (η : F.obj b ≅ Z ⊗ N) (a : 𝒟) :
    Function.Bijective fun ψ : a ⟶ b => F.map ψ ≫ η.hom ≫ r.i ▷ N := by
  obtain ⟨Γ, adj, ⟨φ⟩⟩ := h
  let ξ : F.obj b ≅ N := η ≪≫ whiskerRightIso z N ≪≫ λ_ N
  let ρ : C ⟶ 𝟙_ 𝒞 := r.r ≫ z.hom
  let v : E ⋙ Γ ⟶ 𝟭 𝒞 := φ.inv ≫ (tensoringLeft 𝒞).map ρ ≫ (leftUnitorNatIso 𝒞).hom
  let i : C ⊗ N ≅ Γ.obj (E.obj (F.obj b)) := whiskerLeftIso C ξ.symm ≪≫ φ.app (F.obj b)
  have hρ : r.i ≫ ρ = z.hom := r.retract_assoc z.hom
  have key := bijective_comp_of_retraction adj e v (u := (η.hom ≫ r.i ▷ N) ≫ i.hom) (by
    have hi : i.hom ≫ v.app (F.obj b) = ρ ▷ N ≫ (λ_ N).hom ≫ ξ.inv := by
      simp [i, v, whisker_exchange_assoc]
    rw [Category.assoc, hi, Category.assoc, ← comp_whiskerRight_assoc, hρ]
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ξ.inv) (Category.assoc _ _ _)).trans ξ.hom_inv_id))) a
  refine (Function.Bijective.of_comp_iff' i.homToEquiv.bijective _).1 ?_
  exact (congrArg Function.Bijective (funext fun ψ => (Category.assoc _ _ _).symm)).mp key

end IsInducedAlong

end SatakeTheory
