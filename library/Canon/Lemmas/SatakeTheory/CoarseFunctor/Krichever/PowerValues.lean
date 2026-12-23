import Canon.BraidRep.Basic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarValues
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Values of sections in several variables and tensor powers of colours

In a closed monoidal category the sections with poles in several variables are given by maps from
tensor powers of the colour.  Their coefficients are the composites with products of the
coefficients of the colour.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.unitPow`: products of maps from the unit.
* `SatakeTheory.CoarseFunctor.PolarColours.exists_powerEquiv`: the maps from tensor powers.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidRep Opposite

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D : Type v} [Category.{w} D] [MonoidalCategory D]

/-- The product of maps from the unit to an object, as a map to its tensor power. -/
def unitPow {A : D} : (l : ℕ) → (Fin l → (𝟙_ D ⟶ A)) → (𝟙_ D ⟶ tensorPow A l)
  | 0, _ => 𝟙 _
  | l + 1, a => (λ_ (𝟙_ D)).inv ≫ (a 0 ⊗ₘ unitPow l (Fin.tail a))

variable [BraidedCategory D]

/-- Maps from a product in two variables, in the other order. -/
def swapVariables (A B Y N : D) : (B ⊗ A ⊗ Y ⟶ N) ≃ ((A ⊗ B) ⊗ Y ⟶ N) :=
  ((α_ B A Y).symm ≪≫ whiskerRightIso (β_ B A) Y).homFromEquiv

/-- Coordinates along a product of maps from the unit. -/
theorem coordAt_swapVariables {A B Y N : D} (a : 𝟙_ D ⟶ A) (b : 𝟙_ D ⟶ B) (g : B ⊗ A ⊗ Y ⟶ N) :
    coordAt ((λ_ (𝟙_ D)).inv ≫ (a ⊗ₘ b)) (swapVariables A B Y N g) = coordAt a (coordAt b g) := by
  have h₁ : ((λ_ (𝟙_ D)).inv ≫ (a ⊗ₘ b)) ≫ (β_ B A).inv = (λ_ (𝟙_ D)).inv ≫ (b ⊗ₘ a) := by
    rw [Iso.comp_inv_eq, Category.assoc, BraidedCategory.braiding_naturality]
    simp [unitors_inv_equal]
  have h₂ : swapVariables A B Y N g = (β_ B A).inv ▷ Y ≫ (α_ _ _ _).hom ≫ g :=
    Category.assoc _ _ _
  rw [h₂, ← coordAt_comp, h₁, coordAt_coordAt]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Preadditive D] [Linear k D]

namespace PolarColours

variable (C : PolarColours k H D) {d : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin d) k V)
  (m l : ℕ)

/-- The coefficients of maps from a tensor power of a colour. -/
def powCoeffs (N : D) :
    (tensorPow (C.obj V m) l ⟶ N) →+ ((Fin l → Fin d × ℤ) → (𝟙_ D ⟶ N)) :=
  AddMonoidHom.pi fun p => AddMonoidHom.mk'
    (unitPow l (fun a => C.coef V m (p a).2 (b.coord (p a).1)) ≫ ·) (Preadditive.comp_add _ _ _ _)

variable [MonoidalPreadditive D] [MonoidalClosed D] [MonoidalLinear k D] {S : ObjectProperty D}
  (hS : ∀ V n N, S N → S ((C.functors.obj V n).obj N))

/-- **Sections in several variables** of an object are maps from tensor powers of the colour, with
the same coefficients. -/
theorem exists_powerEquiv (N : S.FullSubcategory) :
    ∃ e : (tensorPow (C.obj V m) l ⟶ N.obj) ≃+
        (𝟙_ D ⟶ (((C.functors.restrict S hS).power V l fun _ => m).obj N).obj),
      ∀ g, (C.functors.restrict S hS).valueCoeffs b (S.ι ⋙ preadditiveCoyoneda.obj (op (𝟙_ D))) l
        (fun _ => m) N (e g) = C.powCoeffs b m l N.obj g := by
  let P := C.functors.restrict S hS
  let A := C.obj V m
  suffices ∃ e : ∀ Y, (tensorPow A l ⊗ Y ⟶ N.obj) ≃+ (Y ⟶ ((P.power V l fun _ => m).obj N).obj),
      ∀ Y g p, e Y g ≫ ((P.powerCoef b l (fun _ => m) p).app N).hom =
        coordAt (unitPow l (fun a => C.coef V m (p a).2 (b.coord (p a).1))) g by
    obtain ⟨e, he⟩ := this
    refine ⟨(AddEquiv.mk' (ρ_ _).symm.homFromEquiv fun _ _ =>
      Preadditive.comp_add _ _ _ _ _ _).trans (e (𝟙_ D)), fun g => funext fun p =>
        (he _ _ p).trans ?_⟩
    change (λ_ _).inv ≫ _ ▷ _ ≫ (ρ_ _).hom ≫ g = _ ≫ g
    rw [unitors_inv_equal, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  induction l with
  | zero =>
    refine ⟨fun Y => AddEquiv.mk' (λ_ Y).homFromEquiv fun _ _ =>
      Preadditive.comp_add _ _ _ _ _ _, fun Y g p => (Category.comp_id _).trans ?_⟩
    exact congrArg ((λ_ Y).inv ≫ ·)
      ((congrArg (· ≫ g) (id_whiskerRight (𝟙_ D) Y)).trans (Category.id_comp g)).symm
  | succ l ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨fun Y => ((AddEquiv.mk' (swapVariables A (tensorPow A l) Y N.obj) fun _ _ =>
        Preadditive.comp_add _ _ _ _ _ _).symm.trans (e (A ⊗ Y))).trans
      ((ihom.adjunction A).homAddEquiv Y _), fun Y g p => ?_⟩
    obtain ⟨g, rfl⟩ := (swapVariables A (tensorPow A l) Y N.obj).surjective g
    refine Eq.trans ?_ (coordAt_swapVariables _ _ _).symm
    refine Eq.trans ?_ (congrArg (coordAt _) (he (A ⊗ Y) g (Fin.tail p)))
    let f := (ihom.adjunction A).homEquiv Y _ (e (A ⊗ Y) g)
    let c := ((P.powerCoef b l (fun _ => m) (Fin.tail p)).app N).hom
    have hg : (ihom.adjunction A).homEquiv Y _ (e (A ⊗ Y)
        ((swapVariables A (tensorPow A l) Y N.obj).symm (swapVariables _ _ _ _ g))) = f := by
      rw [Equiv.symm_apply_apply]
    refine (congrArg (· ≫ _) hg).trans ((Category.assoc f _ c).symm.trans
      ((congrArg (· ≫ c) ((comp_evalAt_app _ f).trans (congrArg _
        (((ihom.adjunction A).homEquiv Y _).symm_apply_apply _)))).trans ?_))
    simp only [coordAt, Category.assoc]
    rfl

end PolarColours

end SatakeTheory.CoarseFunctor

end
