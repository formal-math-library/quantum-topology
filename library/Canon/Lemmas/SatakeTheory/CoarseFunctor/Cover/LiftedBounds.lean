import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Coordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.LiftedHom

/-!
# Objects with bounds that are not sharp

Let a finite family of coordinates be given, and a functor `N` along which internal homomorphisms
from the tensor powers of the largest member lift, for maps from products of powers of the members
with compact objects that detect zero.  The values of `N` that are killed by an exterior power of
the largest and a symmetric power of the smallest member are built from objects killed by a member.
If the exponents are small, this holds for all such objects.  If they are not, the adjoints of the
lifts lower them.

## Main results

* `SatakeTheory.CoarseFunctor.CoordinateFamily.prop_of_lift`
-/

universe w v v' u u'

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated Triangulated CompactLocalizing

namespace SatakeTheory.CoarseFunctor

section Detect

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [MonoidalCategory D] {κ : Type*} {E : κ → D}

/-- Internal homomorphisms vanish if there are no maps from the products with objects that detect
zero. -/
theorem isZero_ihom_iff_of_detect [HasZeroMorphisms D] [BraidedCategory D] [MonoidalClosed D]
    (hE : ∀ Y : D, (∀ i (n : ℤ) (f : (E i)⟦n⟧ ⟶ Y), f = 0) → IsZero Y) {A Y : D} :
    IsZero ((ihom A).obj Y) ↔ ∀ i (n : ℤ) (f : (E i)⟦n⟧ ⊗ A ⟶ Y), f = 0 := by
  refine ⟨fun h i n f => ?_, fun h => hE _ fun i n f => ?_⟩
  · rw [← cancel_epi (β_ A _).hom]
    exact isZero_ihom_iff.1 h _ _ _
  · have h₁ := h _ _ ((β_ _ _).hom ≫ MonoidalClosed.uncurry f)
    have h₂ := (cancel_epi (β_ _ A).hom).1 (h₁.trans comp_zero.symm)
    rw [← MonoidalClosed.curry_uncurry f, h₂, MonoidalClosed.curry_eq, Functor.map_zero, comp_zero]

end Detect

namespace CoordinateFamily

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{w} D] [MonoidalCategory D] [SymmetricCategory D] [Linear ℚ D]
  [IsIdempotentComplete D] [MonoidalPreadditive D] [MonoidalClosed D]
  [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]
  [∀ M : D, (ihom M).CommShift ℤ] [∀ M : D, (ihom M).IsTriangulated]
  {ι : Type*} [DecidableEq ι] [Fintype ι] (F : CoordinateFamily D ι)
  [∀ I, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (ihom (F.obj I))]
  (hF : ∀ {i : ι} {I : Finset ι} (_ : i ∉ I),
    IsSymExact (F.coeff (Finset.mem_insert_self i I)) (F.res (Finset.subset_insert i I)))
  {C : Type u'} [Category.{v'} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] {N : C ⥤ D} [N.CommShift ℤ] [N.IsTriangulated]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) N] {κ : Type*} {E : κ → D}
  (hEc : ∀ i (n : ℤ), finitelySupported.{w} D ((E i)⟦n⟧))
  (hE : ∀ Y : D, (∀ i (n : ℤ) (f : (E i)⟦n⟧ ⟶ Y), f = 0) → IsZero Y)

include hF hEc hE in
/-- **Bounds of any size.**  Let internal homomorphisms from the tensor powers of the largest member
of the family lift along `N`, with the permutations of the factors, for maps from the products of
compact objects that detect zero with tensor powers of the members.  Then the values of `N` that are
killed by an exterior power of the largest and a symmetric power of the smallest member have each
triangulated property of the objects killed by a member. -/
theorem prop_of_lift {H : ∀ n, HomLift (fun j : (κ × ℤ) × ℕ × Finset ι =>
      (E j.1.1)⟦j.1.2⟧ ⊗ tensorPow (F.obj j.2.2) j.2.1) N (tensorPow (F.obj Finset.univ) n)}
    (hH : ∀ n, (H n).LiftsPerm)
    (hH' : ∀ n j σ, (H n).NaturalAlong j ((E j.1.1)⟦j.1.2⟧ ◁ (permPow (F.obj j.2.2) j.2.1 σ).hom))
    (hleft : ∀ n a X, IsZero ((F.ihomPow a).obj (N.obj X)) →
      IsZero ((F.ihomPow a).obj (N.obj ((H n).left.obj X))))
    (U P : ObjectProperty D) [U.IsTriangulated] [U.IsClosedUnderIsomorphisms]
    [U.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (hU : ∀ I X, U X → U ((ihom (F.obj I)).obj X)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : ∀ I X, U X → IsZero ((ihom (F.obj I)).obj X) → P X) (hN : ∀ X, U (N.obj X)) {r s : ℕ}
    {X : C} (hr : IsZero ((ihom (altPow (F.obj Finset.univ) (r + 1))).obj (N.obj X)))
    (hs : IsZero ((ihom (symPow (F.obj ∅) (s + 1))).obj (N.obj X))) : P (N.obj X) := by
  induction hn : r + s generalizing r s X with
  | zero => exact F.prop_of_bounds hF hr hs (by omega) U P hU hP (hN X)
  | succ n ih =>
    by_cases hrs : r + s ≤ Fintype.card ι
    · exact F.prop_of_bounds hF hr hs hrs U P hU hP (hN X)
    have hc {A : D} (B : D) {Y : D} (h : IsZero ((ihom A).obj Y)) :
        IsZero ((ihom A).obj ((ihom B).obj Y)) :=
      ((ihom B).map_isZero h).of_iso ((ihomComm B A).app Y)
    let R : ObjectProperty D := killedBy F.ihomPow [(MonoidHom.id _, r + 1, Finset.univ)] ⊓
      killedBy F.ihomPow [(1, s + 1, ∅)]
    let Q : ObjectProperty D := killedBy F.ihomPow [(1, s, ∅)] ⊓ R
    let V : Set ((ℤˣ →* ℤˣ) × ℕ × Finset ι) :=
      {(1, s, ∅), (MonoidHom.id _, r + 1, Finset.univ), (1, s + 1, ∅)}
    have hQ (Y : D) : Q Y ↔ ∀ a ∈ V, IsZero ((F.ihomPow a).obj Y) := by
      simp only [V, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
      rfl
    refine prop_of_surjective_map (N ⋙ ihom (altPow (F.obj Finset.univ) r)) (P.inverseImage N)
      (Q.inverseImage N) (R.inverseImage N) (fun Y hY => ?_) (fun Y hY => hY.2)
      (fun Y hY hW => ?_) hEc hE (fun Y hY => ?_) X ⟨hr, hs⟩
    · obtain _ | s := s
      · exact P.prop_of_isZero (isZero_of_isZero_ihom_charPow_zero hY.1)
      · exact ih hY.2.1 hY.1 (by omega)
    · obtain _ | r := r
      · exact P.prop_of_isZero (isZero_of_isZero_ihom_charPow_zero hW)
      · exact ih hW hY.2 (by omega)
    · have h₀ : Q ((ihom (altPow (F.obj Finset.univ) r)).obj (N.obj Y)) :=
        ⟨(F.isZero_of_bounds hF hY.1 hY.2 (by omega)).of_iso ((ihomComm _ _).app _), hc _ hY.1,
          hc _ hY.2⟩
      have h₁ : ((H r).extendPow (hH' r)).LiftsPerm := (hH r).extend _ _
      obtain ⟨Z, c, hZ, hZc⟩ := h₁.exists_surjective (χ := MonoidHom.id _) (X := Y) Q
        (V := {j | (j.1, j.2.2) ∈ V})
        (fun j hj => ⟨(j.1, (j.2.1.1, j.2.1.2 + -1), j.2.2), hj,
          ⟨(((tensorRight _).commShiftIso (-1 : ℤ)).app _).symm ≪≫
            whiskerRightIso ((shiftFunctorAdd D _ (-1)).app _).symm _⟩⟩)
        (fun Y => (hQ Y).trans ⟨fun h j hj => (isZero_ihom_iff_of_detect hE).1 (h _ hj) _ _,
          fun h a ha => (isZero_ihom_iff_of_detect hE).2 fun i n => h (a.1, (i, n), a.2) ha⟩)
        (fun Z hZ => (hQ _).2 fun a ha => hleft r a Z ((hQ _).1 hZ a ha)) fun j hj f => by
          have h₂ := (isZero_ihom_iff_of_detect hE).1 ((hQ _).1 h₀ _ hj) _ _
            (MonoidalClosed.curry f)
          rw [← MonoidalClosed.uncurry_curry f, h₂, MonoidalClosed.uncurry_eq,
            MonoidalPreadditive.whiskerLeft_zero, zero_comp]
      refine ⟨Z, c, hZ, fun i n f => ?_⟩
      let e : (E i)⟦n⟧ ⊗ charPow 1 (F.obj ∅) 0 ≅ (E i)⟦n⟧ :=
        whiskerLeftIso _ (charPowIso 1 _ 0) ≪≫ ρ_ _
      obtain ⟨g, hg⟩ := hZc (1, (i, n), 0, ∅) (MonoidalClosed.uncurry (e.hom ≫ f))
      refine ⟨e.inv ≫ MonoidalClosed.curry g, (cancel_epi e.hom).1 ?_⟩
      rw [Category.assoc, e.hom_inv_id_assoc]
      exact (MonoidalClosed.curry_natural_right _ _).symm.trans
        ((congrArg _ hg).trans (MonoidalClosed.curry_uncurry _))

end CoordinateFamily

end SatakeTheory.CoarseFunctor
