import Canon.Lemmas.StatementNotions.WebsterWilliamson.IntegralBraidSheaf
import Canon.StatementNotions.WebsterWilliamson.Charts.BraidSheaf

/-!
# The order of the crossings

In the sheaf of a closed braid the half twists can be collected, and the crossings can be treated in
any order.

## Main results

* `WebsterWilliamson.nonempty_foldr_twistShift_iso_of_perm`, `exists_braidSheaf_iso_of_perm`: the
  crossings in any order.
* `WebsterWilliamson.exists_braidSheaf_iso`: the sheaf as an extension of scalars from the
  `ℓ`-adic integers.
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

/-- An object isomorphic to an object of a full subcategory, after a functor. -/
theorem exists_obj_iso {C D : Type*} [Category* C] [Category* D] {P : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms] (G : P.FullSubcategory ⥤ D) {X Y : C} (hX : P X) (e : X ≅ Y) :
    ∃ hY : P Y, Nonempty (G.obj ⟨X, hX⟩ ≅ G.obj ⟨Y, hY⟩) :=
  ⟨P.prop_of_iso e hX, ⟨G.mapIso (ObjectProperty.isoMk _ e)⟩⟩

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The crossings of an iterated extension of the constant sheaf can be treated in any order. -/
theorem nonempty_foldr_extension_iso_of_perm [Algebra.IsAlgebraic k F] [IsAlgClosed F] {O : Type}
    [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
    [HasFrobeniusForm ℤ_[ℓ] O] (u : Oˣ) {L L' : List (Fin w.length)} (h : L.Perm L')
    (hL : L.Nodup) :
    Nonempty ((twistedExtension _ F ℤ_[ℓ] u).mapDerivedPlus.obj
        (L.foldr (fun a ↦ (extension F ℤ_[ℓ] (braidStack.letter w k a).openPart (w.get a).2).obj)
          ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ 0))) ≅
      L'.foldr (fun a ↦ (extension F O (braidStack.letter w k a).openPart (w.get a).2).obj)
        ((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅))) := by
  obtain ⟨e⟩ := nonempty_foldr_iso_of_perm (F := F) (ℓ := ℓ) (s := fun a ↦ (w.get a).2)
    (fun Z a ha (p : Chart (braidStack w k) F) ↦ braidStack.isSmoothCoordinate_letter p Z ha) h hL 0
  obtain ⟨e'⟩ := nonempty_foldr_constantSheaf_iso u ℓ (braidStack.letter w k)
    (fun a ↦ (w.get a).2) L' (F := F)
  exact ⟨(twistedExtension _ F ℤ_[ℓ] u).mapDerivedPlus.mapIso e ≪≫ e'⟩

variable [IsAlgClosure k F] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] (r : SquareRoot E k)

/-- The complex of a closed braid is an iterated extension of the constant sheaf on which the
Frobenius automorphism acts by `r ^ (-m)`, where `m` is the number of the crossings. The order of
the crossings does not matter. -/
theorem nonempty_foldr_twistShift_iso_of_perm {L : List (Fin w.length)}
    (hL : (List.finRange w.length).Perm L) :
    Nonempty ((List.finRange w.length).foldr
        (fun a ↦ (twistShift _ F r 1 ⋙
          extension F _ (braidStack.letter w k a).openPart (w.get a).2).obj)
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ _) 1 ∅)) ≅
      (L.foldr (fun a ↦ (extension F _ (braidStack.letter w k a).openPart (w.get a).2).obj)
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ _)
          (scalarAut _ (r.1 ^ (-w.length : ℤ))) ∅)))⟦(w.length : ℤ)⟧) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨e₁⟩ := nonempty_foldr_unitShift_constantSheaf_iso (F := F) (r.1 ^ (-1 : ℤ)) ℓ
    (braidStack.letter w k) (fun a ↦ (w.get a).2) (List.finRange w.length)
  obtain ⟨e₂⟩ := nonempty_foldr_extension_iso_of_perm (k := k) (F := F) (ℓ := ℓ)
    ((r.1 ^ (-1 : ℤ)) ^ (List.finRange w.length).length) (.refl _) (List.nodup_finRange w.length)
  obtain ⟨e₃⟩ := nonempty_foldr_extension_iso_of_perm (k := k) (F := F) (ℓ := ℓ)
    ((r.1 ^ (-1 : ℤ)) ^ (List.finRange w.length).length) hL (List.nodup_finRange w.length)
  have h : (r.1 ^ (-1 : ℤ)) ^ (List.finRange w.length).length = r.1 ^ (-w.length : ℤ) := by
    rw [List.length_finRange, ← zpow_natCast, ← zpow_mul, neg_one_mul]
  rw [h] at e₁ e₂ e₃
  rw [List.length_finRange] at e₁
  exact ⟨e₁ ≪≫ (shiftFunctor _ (w.length : ℤ)).mapIso (e₂.symm ≪≫ e₃)⟩

/-- The sheaf of a closed braid, with the crossings in any order. -/
theorem exists_braidSheaf_iso_of_perm {L : List (Fin w.length)}
    (hL : (List.finRange w.length).Perm L) :
    ∃ h, Nonempty (braidSheaf w F r ≅ (ofLattice _ _ _).obj
      ⟨(L.foldr (fun a ↦ (extension F _ (braidStack.letter w k a).openPart (w.get a).2).obj)
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ _)
          (scalarAut _ (r.1 ^ (-w.length : ℤ))) ∅)))⟦(w.length : ℤ)⟧, h⟩) :=
  exists_obj_iso _ _ (nonempty_foldr_twistShift_iso_of_perm r hL).some

/-- The complex of a closed braid is an extension of scalars from the `ℓ`-adic integers. -/
theorem nonempty_foldr_twistShift_iso :
    Nonempty ((List.finRange w.length).foldr
        (fun a ↦ (twistShift _ F r 1 ⋙
          extension F _ (braidStack.letter w k a).openPart (w.get a).2).obj)
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ _) 1 ∅)) ≅
      (twistedExtension _ F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.obj
        (integralBraidSheaf w F ℓ)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hw := List.filter_append_perm (fun a ↦ (w.get a).2) (List.finRange w.length)
  obtain ⟨e⟩ := nonempty_foldr_twistShift_iso_of_perm (F := F) (w := w) r (.refl _)
  obtain ⟨e'⟩ := nonempty_foldr_extension_iso_of_perm (k := k) (F := F) (ℓ := ℓ)
    (r.1 ^ (-w.length : ℤ)) hw (hw.nodup_iff.2 (List.nodup_finRange _))
  exact ⟨e ≪≫ (shiftFunctor _ (w.length : ℤ)).mapIso e'.symm ≪≫
    ((twistedExtension _ F ℤ_[ℓ] _).mapDerivedPlus.commShiftIso (w.length : ℤ)).symm.app _⟩

/-- The sheaf of a closed braid is an extension of scalars from the `ℓ`-adic integers. -/
theorem exists_braidSheaf_iso :
    ∃ h, Nonempty (braidSheaf w F r ≅ (ofLattice _ _ _).obj
      ⟨(twistedExtension _ F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.obj
        (integralBraidSheaf w F ℓ), h⟩) :=
  exists_obj_iso _ _ (nonempty_foldr_twistShift_iso r).some

end WebsterWilliamson
