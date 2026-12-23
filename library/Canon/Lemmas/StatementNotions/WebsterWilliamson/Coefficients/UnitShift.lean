import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ConstantSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ExtensionOrder

/-!
# Iterated extensions with twists

In an iterated extension from open substacks the twists and shifts can be collected.

## Main definitions and results

* `WebsterWilliamson.unitShift`: the twist by a unit, followed by the shift by one.
* `WebsterWilliamson.nonempty_foldr_unitShift_iso`: the twists and shifts can be collected.
-/

open CategoryTheory DerivedCategory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

/-- Iterated functors preserve isomorphisms. -/
theorem nonempty_foldr_mapIso {D ι : Type*} [Category* D] (G : ι → D ⥤ D) (L : List ι) {X Y : D}
    (e : X ≅ Y) : Nonempty (L.foldr (fun a ↦ (G a).obj) X ≅ L.foldr (fun a ↦ (G a).obj) Y) := by
  induction L with
  | nil => exact ⟨e⟩
  | cons a L h => exact h.map (G a).mapIso

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {A O : Type} [CommRing A] [CommRing O] [Algebra A O] [Module.Finite A O]
  [Module.Projective A O] [HasFrobeniusForm A O] (v u : Oˣ)

variable (S F) in
/-- The twist by a unit `v`, followed by the shift by one. -/
abbrev unitShift (v : Oˣ) : Plus (WeilSheaf S F O) ⥤ Plus (WeilSheaf S F O) :=
  (unitTwist S F v).rightDerivedFunctorPlus ⋙ shiftFunctor _ (1 : ℤ)

instance : (unitTwist S F v).IsEquivalence :=
  (unitTwistEquivalence S F v).isEquivalence_functor

variable (S F A) in
/-- The twist of a twisted extension of scalars. -/
def twistedExtensionTwistIso : (twistedExtension S F A u).mapDerivedPlus ⋙
    (unitTwist S F v).mapDerivedPlus ≅ (twistedExtension S F A (u * v)).mapDerivedPlus :=
  let T := twistedExtension S F A u
  have : PreservesFiniteLimits (T ⋙ unitTwist S F v) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (T ⋙ unitTwist S F v) := comp_preservesFiniteColimits _ _
  (T.mapDerivedPlusComp (unitTwist S F v)).symm ≪≫ NatIso.mapDerivedPlus
    (Functor.isoWhiskerLeft (scalarExtension S F A O) (unitTwistComp S F u v))

/-- The twist with its shift of a twisted extension of scalars. -/
theorem nonempty_unitShift_twistedExtension_iso (n : ℤ) (X : Plus (WeilSheaf S F A)) :
    Nonempty ((unitShift S F v).obj (((twistedExtension S F A u).mapDerivedPlus.obj X)⟦n⟧) ≅
      ((twistedExtension S F A (u * v)).mapDerivedPlus.obj X)⟦n + 1⟧) := by
  let W : WeilSheaf S F O ⥤ WeilSheaf S F O := unitTwist S F v
  exact ⟨(shiftFunctor _ (1 : ℤ)).mapIso ((rightDerivedExactIso W).app _ ≪≫
    (W.mapDerivedPlus.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso
      ((twistedExtensionTwistIso S F A v u).app X)) ≪≫ (shiftFunctorAdd _ n 1).symm.app _⟩

/-- The twists and shifts in an iterated extension of a twisted extension of scalars. -/
theorem nonempty_foldr_unitShift_iso {ι : Type*} (c : ι → SemiInvariant S) (s : ι → Bool)
    (L : List ι) (X : Plus (WeilSheaf S F A)) :
    Nonempty (L.foldr (fun a ↦ (unitShift S F v ⋙ extension F O (c a).openPart (s a)).obj)
        ((twistedExtension S F A u).mapDerivedPlus.obj X) ≅
      ((twistedExtension S F A (u * v ^ L.length)).mapDerivedPlus.obj
        (L.foldr (fun a ↦ (extension F A (c a).openPart (s a)).obj) X))⟦(L.length : ℤ)⟧) := by
  induction L with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, pow_zero, mul_one]
    exact ⟨((shiftFunctorZero _ ℤ).app _).symm⟩
  | cons a L h =>
    obtain ⟨e⟩ := h
    let Y := L.foldr (fun a ↦ (extension F A (c a).openPart (s a)).obj) X
    obtain ⟨e'⟩ := nonempty_unitShift_twistedExtension_iso v (u * v ^ L.length) L.length Y
    rw [mul_assoc, ← pow_succ] at e'
    obtain ⟨e''⟩ := nonempty_extension_twistedExtension_iso F A (u * v ^ (L.length + 1)) (c a) (s a)
    exact ⟨(extension F O (c a).openPart (s a)).mapIso ((unitShift S F v).mapIso e ≪≫ e') ≪≫
      ((extension F O (c a).openPart (s a)).commShiftIso (L.length + 1 : ℤ)).app _ ≪≫
        (shiftFunctor _ (L.length + 1 : ℤ)).mapIso (e''.symm.app Y)⟩

/-- A twisted extension of scalars commutes with the iterated extensions from open substacks. -/
theorem nonempty_foldr_twistedExtension_iso {ι : Type*} (c : ι → SemiInvariant S) (s : ι → Bool)
    (L : List ι) (X : Plus (WeilSheaf S F A)) :
    Nonempty ((twistedExtension S F A u).mapDerivedPlus.obj
        (L.foldr (fun a ↦ (extension F A (c a).openPart (s a)).obj) X) ≅
      L.foldr (fun a ↦ (extension F O (c a).openPart (s a)).obj)
        ((twistedExtension S F A u).mapDerivedPlus.obj X)) := by
  induction L with
  | nil => exact ⟨Iso.refl _⟩
  | cons a L h =>
    obtain ⟨e⟩ := h
    obtain ⟨e'⟩ := nonempty_extension_twistedExtension_iso F A u (c a) (s a)
    exact ⟨e'.app _ ≪≫ (extension F O (c a).openPart (s a)).mapIso e⟩

variable (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- The extension of scalars of an iterated extension of the constant sheaf. -/
theorem nonempty_foldr_constantSheaf_iso {ι : Type*} (c : ι → SemiInvariant S) (s : ι → Bool)
    (L : List ι) :
    Nonempty ((twistedExtension S F ℤ_[ℓ] v).mapDerivedPlus.obj
        (L.foldr (fun a ↦ (extension F ℤ_[ℓ] (c a).openPart (s a)).obj)
          ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ 0))) ≅
      L.foldr (fun a ↦ (extension F O (c a).openPart (s a)).obj) ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v) ∅))) := by
  obtain ⟨e⟩ := nonempty_mapDerivedPlus_constantSheaf_iso (S := S) F ℓ v ∅ 0 (v := v) (by simp)
  obtain ⟨e'⟩ := nonempty_foldr_mapIso (fun a ↦ extension F O (c a).openPart (s a)) L e
  obtain ⟨f⟩ := nonempty_foldr_twistedExtension_iso v c s L
    ((Plus.singleFunctor _ 0).obj (constantSheaf (S := S) F ℓ ∅ 0))
  exact ⟨f ≪≫ e'⟩

/-- The twist of an iterated extension of the constant sheaf. -/
theorem nonempty_foldr_unitTwist_iso {ι : Type*} (c : ι → SemiInvariant S) (s : ι → Bool)
    (L : List ι) :
    Nonempty ((unitTwist S F v).mapDerivedPlus.obj
        (L.foldr (fun a ↦ (extension F O (c a).openPart (s a)).obj)
          ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))) ≅
      L.foldr (fun a ↦ (extension F O (c a).openPart (s a)).obj) ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v) ∅))) := by
  obtain ⟨e⟩ := nonempty_foldr_constantSheaf_iso (1 : Oˣ) ℓ c s L (F := F)
  obtain ⟨e'⟩ := nonempty_foldr_constantSheaf_iso (1 * v) ℓ c s L (F := F)
  rw [map_one] at e
  rw [one_mul] at e'
  exact ⟨(unitTwist S F v).mapDerivedPlus.mapIso e.symm ≪≫
    (twistedExtensionTwistIso S F ℤ_[ℓ] v 1).app _ ≪≫ eqToIso (by rw [one_mul]) ≪≫ e'⟩

/-- The twists and shifts in an iterated extension of the constant sheaf can be collected. -/
theorem nonempty_foldr_unitShift_constantSheaf_iso {ι : Type*} (c : ι → SemiInvariant S)
    (s : ι → Bool) (L : List ι) :
    Nonempty (L.foldr (fun a ↦ (unitShift S F v ⋙ extension F O (c a).openPart (s a)).obj)
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅)) ≅
      (L.foldr (fun a ↦ (extension F O (c a).openPart (s a)).obj)
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
          (scalarAut _ (v ^ L.length)) ∅)))⟦(L.length : ℤ)⟧) := by
  obtain ⟨e₀⟩ := nonempty_mapDerivedPlus_constantSheaf_iso (S := S) F ℓ (1 : Oˣ) ∅ 0 (v := 1)
    (by simp)
  rw [map_one] at e₀
  obtain ⟨e⟩ :=
    nonempty_foldr_mapIso (fun a ↦ unitShift S F v ⋙ extension F O (c a).openPart (s a)) L e₀
  obtain ⟨e'⟩ := nonempty_foldr_unitShift_iso v 1 c s L
    ((Plus.singleFunctor _ 0).obj (constantSheaf (S := S) F ℓ ∅ 0))
  obtain ⟨f⟩ := nonempty_foldr_constantSheaf_iso (v ^ L.length) ℓ c s L (S := S) (F := F)
  rw [one_mul] at e'
  exact ⟨e.symm ≪≫ e' ≪≫ (shiftFunctor _ (L.length : ℤ)).mapIso f⟩

end WebsterWilliamson
