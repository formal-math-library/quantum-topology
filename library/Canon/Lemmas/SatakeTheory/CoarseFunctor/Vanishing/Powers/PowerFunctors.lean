import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.InternalHom
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.MonoidalPowers
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Internal homomorphisms from symmetric and exterior powers

The functor of internal homomorphisms from a symmetric or an exterior power of an object is a direct
summand of an iterate of the functor of internal homomorphisms from the object, so it inherits
properties that are kept by composition and direct summands, such as preserving colimits.

## Main results

* `SatakeTheory.CoarseFunctor.prop_ihom_charPow`: properties of these functors.
* `SatakeTheory.CoarseFunctor.preservesColimitsOfShape_ihom_charPow`: they preserve colimits.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A direct summand of a functor preserves the colimits that the functor preserves. -/
theorem preservesColimitsOfShape_of_retract {C D J : Type*} [Category* C] [Category* D]
    [Category* J] {F G : C ⥤ D} (h : Retract F G) [PreservesColimitsOfShape J G] :
    PreservesColimitsOfShape J F := by
  refine ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
  have hir (X : C) : h.i.app X ≫ h.r.app X = 𝟙 _ := NatTrans.congr_app h.retract X
  have hi (j : J) : F.map (c.ι.app j) ≫ h.i.app c.pt = h.i.app _ ≫ G.map (c.ι.app j) :=
    h.i.naturality (c.ι.app j)
  have hr (j : J) : G.map (c.ι.app j) ≫ h.r.app c.pt = h.r.app _ ≫ F.map (c.ι.app j) :=
    h.r.naturality (c.ι.app j)
  let t (s : Cocone (K ⋙ F)) : Cocone (K ⋙ G) :=
    (Cocone.precompose (Functor.whiskerLeft K h.r)).obj s
  let hG := isColimitOfPreserves G hc
  have hf (s : Cocone (K ⋙ F)) (j : J) : G.map (c.ι.app j) ≫ hG.desc (t s) =
      h.r.app _ ≫ s.ι.app j := hG.fac (t s) j
  exact
    { desc s := h.i.app c.pt ≫ hG.desc (t s)
      fac s j := by
        change F.map (c.ι.app j) ≫ _ = _
        rw [reassoc_of% hi, hf, reassoc_of% hir]
      uniq s m hm := by
        rw [← hG.uniq (t s) (h.r.app c.pt ≫ m) fun j => ?_, reassoc_of% hir]
        change G.map (c.ι.app j) ≫ _ = _
        rw [reassoc_of% hr]
        exact congrArg _ (hm j) }

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalClosed D] [Preadditive D] [Linear ℚ D] [IsIdempotentComplete D]

/-- A property of functors that is kept by composition and direct summands holds for internal
homomorphisms from the powers of an object if it holds for those from the object. -/
theorem prop_ihom_charPow {Q : ObjectProperty (D ⥤ D)} [Q.IsStableUnderRetracts] (h1 : Q (𝟭 D))
    (hQ : ∀ F G, Q F → Q G → Q (F ⋙ G)) {C : D} (hC : Q (ihom C)) (χ : ℤˣ →* ℤˣ) (n : ℕ) :
    Q (ihom (charPow χ C n)) := by
  have h (n : ℕ) : Q (ihom (tensorPow C n)) := by
    induction n with
    | zero => exact Q.prop_of_iso MonoidalClosed.unitNatIso h1
    | succ n ih => exact Q.prop_of_iso (ihomTensor C (tensorPow C n)).symm (hQ _ _ hC ih)
  let r : Retract (charPow χ C n) (tensorPow C n) :=
    ⟨charPow.ι χ C n, charPow.π χ C n, charPow.ι_π χ C n⟩
  exact Q.prop_of_retract (r.op.map MonoidalClosed.internalHom) (h n)

/-- Internal homomorphisms from the powers of an object preserve the colimits that those from the
object preserve. -/
instance preservesColimitsOfShape_ihom_charPow {C : D} {J : Type*} [Category* J]
    [PreservesColimitsOfShape J (ihom C)] (χ : ℤˣ →* ℤˣ) (n : ℕ) :
    PreservesColimitsOfShape J (ihom (charPow χ C n)) := by
  have : ObjectProperty.IsStableUnderRetracts fun G : D ⥤ D => PreservesColimitsOfShape J G :=
    ⟨fun h _ => preservesColimitsOfShape_of_retract h⟩
  exact prop_ihom_charPow (Q := fun G => PreservesColimitsOfShape J G) inferInstance
    (fun _ _ _ _ => inferInstance) inferInstance χ n

/-- The powers of order `0` kill only zero objects. -/
theorem isZero_of_isZero_ihom_charPow_zero {χ : ℤˣ →* ℤˣ} {C X : D}
    (h : IsZero ((ihom (charPow χ C 0)).obj X)) : IsZero X :=
  h.of_iso ((MonoidalClosed.unitNatIso (C := D)).app X ≪≫
    (MonoidalClosed.internalHom.mapIso (charPowIso χ C 0).op).app X)

/-- An object is killed by its powers of order `1` only if it is killed by the object. -/
theorem isZero_ihom_of_charPow_one {χ : ℤˣ →* ℤˣ} {C X : D}
    (h : IsZero ((ihom (charPow χ C 1)).obj X)) : IsZero ((ihom C).obj X) :=
  h.of_iso ((MonoidalClosed.internalHom.mapIso (charPowIso χ C 1 ≪≫ ρ_ C).op).app X)

end SatakeTheory.CoarseFunctor

end
