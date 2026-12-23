import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.FamilyBounds

/-!
# Bounds on the powers of coordinates for the values of a functor

Let `N` be a functor with values in a closed symmetric monoidal category, and let a family of
coordinates be given in this category.  If a power of the map from the largest member to the
smallest one kills the morphisms to the values of `N`, with parameters in a class of objects that is
closed under tensor products, then it kills the morphisms to internal homomorphisms from this class
to the values of `N`.  So the powers of the members of the family are bounded on the values of `N`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.homRetracts`: the retracts of these internal homomorphisms.
* `SatakeTheory.CoarseFunctor.comp_eq_zero_of_homRetracts`: morphisms that vanish.
* `SatakeTheory.CoarseFunctor.CoordinateFamily.exists_bounds_obj`: the bounds.
-/

universe v v' u u'

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated

namespace SatakeTheory.CoarseFunctor

section Retracts

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  [MonoidalClosed D] (G : ObjectProperty D) (N : C ⥤ D)

/-- The retracts of internal homomorphisms from a class of objects to the values of a functor. -/
def homRetracts : ObjectProperty D :=
  fun Y => ∃ Z X, G Z ∧ Nonempty (Retract Y ((ihom Z).obj (N.obj X)))

instance : (homRetracts G N).IsStableUnderRetracts where
  of_retract r := fun ⟨Z, X, hZ, ⟨s⟩⟩ => ⟨Z, X, hZ, ⟨r.trans s⟩⟩

instance [HasShift C ℤ] [HasShift D ℤ] [N.CommShift ℤ] [∀ Z : D, (ihom Z).CommShift ℤ] :
    (homRetracts G N).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ ⟨Z, X, hZ, ⟨r⟩⟩ => ⟨Z, X⟦n⟧, hZ,
    ⟨(r.map (shiftFunctor D n)).trans (.ofIso (((ihom Z).commShiftIso n).symm.app _ ≪≫
      (ihom Z).mapIso ((N.commShiftIso n).symm.app X)))⟩⟩⟩

variable {G N}

theorem homRetracts_obj (hG : G (𝟙_ D)) (X : C) : homRetracts G N (N.obj X) :=
  ⟨_, X, hG, ⟨.ofIso (MonoidalClosed.unitNatIso.app _)⟩⟩

/-- Internal homomorphisms from a class that is closed under tensor products keep these retracts. -/
theorem homRetracts_ihom (hG : ∀ A B, G A → G B → G (A ⊗ B)) {A Y : D} (hA : G A)
    (hY : homRetracts G N Y) : homRetracts G N ((ihom A).obj Y) := by
  obtain ⟨Z, X, hZ, ⟨r⟩⟩ := hY
  exact ⟨Z ⊗ A, X, hG _ _ hZ hA, ⟨(r.map (ihom A)).trans (.ofIso ((ihomTensor Z A).symm.app _))⟩⟩

/-- **Morphisms to internal homomorphisms** from a class of objects to values of `N` vanish after
composition with `τ` if this holds for the morphisms to values of `N` with parameters in the
class. -/
theorem comp_eq_zero_of_homRetracts [BraidedCategory D] [HasZeroMorphisms D] {K K' : D} {τ : K' ⟶ K}
    (h : ∀ Z, G Z → ∀ X (f : K ⊗ Z ⟶ N.obj X), τ ▷ Z ≫ f = 0) {Y : D} (hY : homRetracts G N Y)
    (f : K ⟶ Y) : τ ≫ f = 0 := by
  obtain ⟨Z, X, hZ, ⟨r⟩⟩ := hY
  have h₁ : τ ≫ f ≫ r.i = 0 := by
    have h₂ : Z ◁ τ ≫ MonoidalClosed.uncurry (f ≫ r.i) = 0 := by
      rw [← cancel_epi (β_ K' Z).hom, ← BraidedCategory.braiding_naturality_left_assoc, h Z hZ,
        comp_zero]
    rw [← MonoidalClosed.curry_uncurry (f ≫ r.i), ← MonoidalClosed.curry_natural_left, h₂,
      MonoidalClosed.curry_eq, Functor.map_zero, comp_zero]
  rw [← Category.comp_id f, ← r.retract, ← Category.assoc f, ← Category.assoc τ, h₁, zero_comp]

end Retracts

namespace CoordinateFamily

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] {D : Type u'} [Category.{v'} D] [HasShift D ℤ]
  [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [MonoidalCategory D] [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D]
  [MonoidalPreadditive D] [MonoidalClosed D] [∀ M : D, (tensorRight M).CommShift ℤ]
  [∀ M : D, (tensorRight M).IsTriangulated] [∀ M : D, (ihom M).CommShift ℤ] {ι : Type*}
  [DecidableEq ι] [Fintype ι]
  {F : CoordinateFamily D ι} {N : C ⥤ D} [N.CommShift ℤ] {G : ObjectProperty D} [G.IsMonoidal]

/-- **Bounds on the powers of a family** for the values of a functor, if a power of the map from the
largest to the smallest member kills the morphisms to these values with parameters in a class. -/
theorem exists_bounds_obj (hid : ∀ I, F.res (Finset.Subset.refl I) = 𝟙 _)
    (hcomp : ∀ {I J K : Finset ι} (h : I ⊆ J) (h' : J ⊆ K), F.res h' ≫ F.res h = F.res (h.trans h'))
    (hN : ∀ a b, NoNegativeMaps (tensorPow (F.obj Finset.univ) a) (tensorPow (F.obj ∅) b))
    (hD : ∀ {i : ι} {I : Finset ι} (_ : i ∉ I) (K : D),
      (∀ Y, HasSection (F.coeff (Finset.mem_insert_self i I)) Y → ∀ f : K ⟶ Y, f = 0) → IsZero K)
    (hF : ∀ I, G (F.obj I)) (hG : ∀ Y, (∀ Z, G Z → ∀ f : Z ⟶ Y, f = 0) → IsZero Y) {w : ℕ}
    (hw : ∀ Z, G Z → ∀ X (f : tensorPow (F.obj ∅) (w + 1) ⊗ Z ⟶ N.obj X),
      tensorPowMap (F.res (Finset.empty_subset Finset.univ)) (w + 1) ▷ Z ≫ f = 0) :
    ∃ r s, ∀ X, IsZero ((ihom (altPow (F.obj Finset.univ) (r + 1))).obj (N.obj X)) ∧
      IsZero ((ihom (symPow (F.obj ∅) (s + 1))).obj (N.obj X)) := by
  have hP (Z : D) (hZ : G Z) (Y : D) (hY : homRetracts G N Y) : homRetracts G N ((ihom Z).obj Y) :=
    homRetracts_ihom (fun _ _ => G.prop_tensor) hZ hY
  have hw' (Y : D) (hY : homRetracts G N Y) := comp_eq_zero_of_homRetracts hw hY
  obtain ⟨r, hr⟩ := F.exists_isZero_altPow hid hcomp hN hD hF hG hP hw'
  obtain ⟨s, hs⟩ := F.exists_isZero_symPow hid hcomp hN hD hF hG hP hw'
  exact ⟨r, s, fun X =>
    ⟨hr _ (homRetracts_obj G.prop_unit X), hs _ (homRetracts_obj G.prop_unit X)⟩⟩

end CoordinateFamily

end SatakeTheory.CoarseFunctor
