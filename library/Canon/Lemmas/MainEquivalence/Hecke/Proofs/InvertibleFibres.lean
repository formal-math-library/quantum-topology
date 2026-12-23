import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.InvertibleCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints

/-!
# Invertible sheaves under the left adjoint of a Langlands functor

Shifts of sheaves are products with a sheaf. Under the left adjoint of a Langlands functor, products
with the inverse of an invertible sheaf at a point of the curve are equivalences of half-twisted
crystals.

## Main results

* `SatakeTheory.MainEquivalence.exists_tensorLeft_iso_shift`: shifts.
* `SatakeTheory.MainEquivalence.exists_inverse_evaluation`: fibres at a point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement MonoidalCategory SSet
  SatakeTheory.CoarseFunctor SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- **Products with a sheaf** are products with its class. -/
theorem nonempty_tensorLeft_comp_ofSheafColours_iso {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} (V : sheafColours Y) :
    Nonempty (tensorLeft V ⋙ ofSheafColours Y ≅ ofSheafColours Y ⋙ tensorClass (toSkeleton V)) := by
  have := quasicategory_dgAlgebra k
  have : (toSheafColours Y).IsEquivalence := isEquivalence_toSheafColours Y
  let E := (toSheafColours Y).asEquivalence
  obtain ⟨i⟩ := nonempty_tensorClass_comp_toColours_iso
    (hm := isCoCartesianFamily_moduleFamilyProj k) V rfl
  let i : tensorClass (toSkeleton V) ⋙ E.functor ≅ E.functor ⋙ tensorLeft V := i
  exact ⟨Functor.isoWhiskerRight E.counitIso.symm (tensorLeft V ⋙ E.inverse) ≪≫
    Functor.isoWhiskerLeft E.inverse (Functor.isoWhiskerRight i.symm E.inverse ≪≫
      Functor.isoWhiskerLeft (tensorClass (toSkeleton V)) E.unitIso.symm)⟩

/-- **Shifts are products** with a sheaf. -/
theorem exists_tensorLeft_iso_shift {k : Type u} [Field k] [CharZero k] (Y : Prestack k) (n : ℤ) :
    ∃ V : sheafColours Y,
      Nonempty (tensorLeft V ⋙ ofSheafColours Y ≅ ofSheafColours Y ⋙ shiftFunctor _ n) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨u, hu⟩ := exists_shift_iso_tensorClass k n
  obtain ⟨V, hV⟩ := (pullbackClass (toPoint Y) u).exists_rep
  obtain ⟨i⟩ := hu Y
  obtain ⟨j⟩ := nonempty_tensorLeft_comp_ofSheafColours_iso V
  rw [show toSkeleton V = _ from hV] at j
  exact ⟨V, ⟨j ≪≫ Functor.isoWhiskerLeft _ i.symm⟩⟩

/-- **Products with an inverse of an invertible sheaf at a point** are equivalences of half-twisted
crystals, under the left adjoint of a Langlands functor. -/
theorem exists_inverse_evaluation {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c) (x : point k ⟶ schemeDeRham X)
    {o : sheafColours BG} (ho : IsUnit (toSkeleton o)) :
    ∃ (Q : sheafColours (localSystems X BG)) (W : HoHalfTwisted L ⥤ HoHalfTwisted L),
      Nonempty ((colourPullback (evaluationAt x BG)).obj o ⊗ Q ≅ 𝟙_ _) ∧ W.IsEquivalence ∧
        Nonempty (tensorLeft Q ⋙ ofSheafColours _ ⋙ e ≅ (ofSheafColours _ ⋙ e) ⋙ W) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hl, hg⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨ξ, hξ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨a, ha⟩ := exists_isColourValue hS.1 (hg L ξ hξ) hl
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG ξ hξ) 0
  have : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨z, p, hz, hp⟩ := exists_withConstant_entryPoint (X := X) (ι := Labels.{u} 0) x
  obtain ⟨O, hO⟩ :=
    exists_sheafClass_eq (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (toSkeleton o))
  let A := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
    (actionAtPoint a p O)
  have : A.IsEquivalence := isEquivalence_hoActionAtPoint hG (hS := hS) ha _ (hO ▸ ho.map _)
  obtain ⟨w⟩ := nonempty_actionAtPoint_comp_tensor_iso hG hGd hη hS hc ha (hp _) hO
  rw [hz] at w
  let E := colourPullback (evaluationAt x BG)
  obtain ⟨o', ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff o).1 ho
  obtain ⟨_, -⟩ := ExactPairing.exists_of_tensorIso e₁.symm e₂
  have : ExactPairing (E.obj o) (E.obj o') := Functor.Monoidal.mapExactPairing _ o o'
  have : (toSheafColours (localSystems X BG)).IsEquivalence := isEquivalence_toSheafColours _
  let adj₁ : ofSheafColours (localSystems X BG) ⋙ e ⊣ StableHomotopy.map
      (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c ⋙ toSheafColours _ :=
    (toSheafColours (localSystems X BG)).asEquivalence.symm.toAdjunction.comp adj
  exact ⟨E.obj o', A.inv, ⟨Functor.Monoidal.μIso E o o' ≪≫ E.mapIso e₁ ≪≫
    (Functor.Monoidal.εIso E).symm⟩, inferInstance,
      ⟨adj₁.compInvIso (W := A) (tensorLeftAdjunction (E.obj o) (E.obj o')) w⟩⟩

end SatakeTheory.MainEquivalence

end
