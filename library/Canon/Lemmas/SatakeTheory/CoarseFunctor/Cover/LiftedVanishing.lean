import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.LiftedBounds

/-!
# Lifts of internal homomorphisms keep bounds

Let a finite family of coordinates be given, and a functor `N` along which internal homomorphisms
from an object lift, for maps from products of powers of the members with objects that detect zero.
The lifts keep the objects whose values are killed by a symmetric or an exterior power of a member.

## Main results

* `SatakeTheory.CoarseFunctor.CoordinateFamily.isZero_ihomPow_right`
-/

universe v v' u u'

open CategoryTheory Limits MonoidalCategory BraidRep

namespace SatakeTheory.CoarseFunctor

/-- The objects killed by a list of functors are closed under summands. -/
instance isStableUnderRetracts_killedBy {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {ι : Type*} (W : ι → C ⥤ C) (l : List ι) : (killedBy W l).IsStableUnderRetracts := by
  induction l with
  | nil => exact ⟨fun {X Y} r hY => (IsZero.iff_id_eq_zero X).2 (by
      have h : r.i = 0 := IsZero.eq_of_tgt hY _ _
      rw [← r.retract, h, zero_comp])⟩
  | cons i l ih => exact ⟨fun r hY => (killedBy W l).prop_of_retract (r.map (W i)) hY⟩

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D] [MonoidalPreadditive D]
  [MonoidalClosed D] {ι : Type*} [DecidableEq ι] (F : CoordinateFamily D ι) {C : Type u'}
  [Category.{v'} C] [Preadditive C] [HasBinaryBiproducts C] {N : C ⥤ D} [N.Additive] {K : D}
  {κ : Type*} {E : κ → D}

/-- **Lifts of internal homomorphisms keep bounds.** -/
theorem CoordinateFamily.isZero_ihomPow_right
    (hE : ∀ Y : D, (∀ i (n : ℤ) (f : (E i)⟦n⟧ ⟶ Y), f = 0) → IsZero Y)
    {H : HomLift (fun j : (κ × ℤ) × ℕ × Finset ι =>
      (E j.1.1)⟦j.1.2⟧ ⊗ tensorPow (F.obj j.2.2) j.2.1) N K}
    (hH : ∀ j σ, H.NaturalAlong j ((E j.1.1)⟦j.1.2⟧ ◁ (permPow (F.obj j.2.2) j.2.1 σ).hom))
    {a : (ℤˣ →* ℤˣ) × ℕ × Finset ι} {X : C} (h : IsZero ((F.ihomPow a).obj (N.obj X))) :
    IsZero ((F.ihomPow a).obj (N.obj (H.right.obj X))) := by
  refine (isZero_ihom_iff_of_detect hE).2 fun i n f =>
    ((H.extendPow hH).homEquiv (a.1, (i, n), a.2) X).injective ?_
  let s : K ⊗ (E i)⟦n⟧ ⊗ charPow a.1 (F.obj a.2.2) a.2.1 ≅ _ := (α_ _ _ _).symm ≪≫ β_ _ _
  exact (cancel_epi s.inv).1 (isZero_ihom_iff.1 h _ _ _)

end SatakeTheory.CoarseFunctor
