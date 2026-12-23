import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.KilledMembers
import Canon.Lemmas.MainEquivalence.Connected.JoinedByCurve
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.VacuumIdempotents
import Canon.Lemmas.MainEquivalence.GenusOne.Proofs.ReducibleClasses
import Canon.Lemmas.MainEquivalence.LocalSystems.IrreducibleFamilies
import Canon.Lemmas.MainEquivalence.Slice.MixedFamilies

/-!
# Idempotents of the vacuum object at reducible local systems

Let the left adjoint of a Langlands functor be fully faithful at the reducible local systems and at
those with a reducible one in their class.  Then an idempotent endomorphism of the vacuum object
that is not zero lives at a local system over the ground field, and if it lives at an irreducible
local system with a reducible one in its class, it also lives at a reducible one.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_not_isKilledAt`
* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_reducible_not_isKilledAt`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]

theorem IsClosedPoint.isField {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    (hA : IsClosedPoint A) : IsField A.toBunPoint.algebra :=
  (RingEquiv.ofBijective _ hA).toMulEquiv.symm.isField (Field.toIsField k)

variable [IsAlgClosed k]

/-- A family has a member over the ground field. -/
theorem exists_isClosedPoint_hom (C : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))))
    [Algebra.FiniteType k C.toBunPoint.algebra] [Nontrivial C.toBunPoint.algebra] :
    ∃ A, IsClosedPoint A ∧ Nonempty (C ⟶ A) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal C.toBunPoint.algebra
  obtain ⟨A, m, -, -, hA⟩ := exists_hom_of_isMaximal M
  exact ⟨A, hA, ⟨m⟩⟩

namespace LanglandsDatum

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hGd : HopfAlgebra.IsReductive k Hd)
  {D : LanglandsDatum X P Pd}
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} (hf : IsLocalSystemDictionary D.η f)
  (hfin : ∀ C : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), C.IsIrreducible →
    Algebra.Smooth k C.toBunPoint.algebra →
      ∀ (Q : StableHomotopy (isStableCategory_qcoh _) ⥤ D.Sheaves)
        (_ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f C)) ⊣ Q) (i : ℤ),
        IsFiniteFrom (Q ⋙ D.e) (D.vacuum⟦i⟧) (hoObj (structureSheaf _)))
  (hred : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
    IsField A.toBunPoint.algebra → ¬ A.IsIrreducible → HasUnitAt D.e f A)
  {p : D.vacuum ⟶ D.vacuum} (hp : p ≫ p = p)

include hGd hf hfin hred hp in
/-- **An idempotent of the vacuum object that is not zero** lives at a local system over the ground
field. -/
theorem exists_not_isKilledAt (h : p ≠ 0) :
    ∃ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsClosedPoint A ∧ ¬ D.IsKilledAt f p A := by
  by_contra! h'
  refine h (D.eq_zero_of_isKilledAt hGd hp hf fun A hA => ?_)
  by_cases hA' : A.IsIrreducible
  · obtain ⟨C, _, hC, ⟨m⟩⟩ := LocalSystemPoint.exists_finiteType_of_isIrreducible hGd hA hA'
    exact isKilledAt_of_closedPoints hGd hp (fun B ⟨m⟩ => hfin B (hC.of_hom m))
      (fun B _ hB => h' B hB) hA m
  · obtain ⟨C, _, _, ⟨m⟩, hC⟩ := LocalSystemPoint.exists_isDomain_hom hGd hA hA'
    obtain ⟨B, hB, ⟨n⟩⟩ := exists_isClosedPoint_hom C
    have := hA.nontrivial
    have := hB.isField.nontrivial
    exact .of_members hGd (fun B hB hm => hred B hB (hC B hB hm)) n m hp (h' B hB)

variable (hmix : ∀ A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
  IsClosedPoint A → A.IsIrreducible → IsClosedPoint B → ¬ B.IsIrreducible →
    A.toBunPoint.SameClass B.toBunPoint → HasUnitAt D.e f A)

include hGd hfin hmix

omit [Algebra.FiniteType k Hd] in
/-- The left adjoint is fully faithful at all members of a family of irreducible local systems in a
class with a reducible one. -/
theorem hasUnitAt_of_isIrreducible_hom
    {A B C : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    [Algebra.FiniteType k C.toBunPoint.algebra] (hC : C.IsIrreducible) (hB : IsClosedPoint B)
    (hB' : ¬ B.IsIrreducible)
    (h : ∀ E : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), IsClosedPoint E →
      Nonempty (C ⟶ E) → E.toBunPoint.SameClass B.toBunPoint) (hA : IsField A.toBunPoint.algebra)
    (m : C ⟶ A) : HasUnitAt D.e f A := by
  obtain ⟨_, _, _⟩ := exists_isLocalizing_unitBijective hGd D.isClassifyingStack
    D.preservesSmallColimits D.adj
  exact pointImages_le_of_closedPoints hGd D.isClassifyingStack D.e
    (fun A ⟨m⟩ => hfin A (hC.of_hom m))
    (fun E hm hE => hmix E B hE (hC.of_hom hm.some) hB hB' (h E hE hm)) hA m

include hred

omit [Algebra.FiniteType k Hd] in
/-- The left adjoint is fully faithful at all members of a family over a domain with a reducible
member. -/
theorem hasUnitAt_of_hom {A B C : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    [IsDomain C.toBunPoint.algebra] [Algebra.FiniteType k C.toBunPoint.algebra]
    (hB : IsClosedPoint B) (hB' : ¬ B.IsIrreducible) (n : C ⟶ B) (hA : IsField A.toBunPoint.algebra)
    (m : C ⟶ A) : HasUnitAt D.e f A := by
  by_cases hA' : A.IsIrreducible
  · obtain ⟨C', _, hC', ⟨i⟩, ⟨m'⟩⟩ := LocalSystemPoint.exists_isIrreducible_hom hGd hA m hA'
    exact hasUnitAt_of_isIrreducible_hom hGd hfin hmix hC' hB hB' (fun E hE ⟨j⟩ =>
      BunPoint.Joined.sameClass ⟨hE, hB, C.toBunPoint, inferInstance, inferInstance,
        ⟨(i ≫ j).toBunHom⟩, ⟨n.toBunHom⟩⟩) hA m'
  · exact hred A hA hA'

include hp in
/-- **An idempotent of the vacuum object that lives at an irreducible local system** also lives at a
reducible one, if there is one in its class. -/
theorem exists_reducible_not_isKilledAt (hdual : P.IsDual Pd)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
    {A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    (hA' : A.IsIrreducible) (hB : IsClosedPoint B) (hB' : ¬ B.IsIrreducible)
    (h : A.toBunPoint.SameClass B.toBunPoint) (hk : ¬ D.IsKilledAt f p A) :
    ∃ E : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsClosedPoint E ∧ ¬ E.IsIrreducible ∧ ¬ D.IsKilledAt f p E := by
  have := _root_.MainEquivalence.isKilling_of_closure_positiveCoroots hGd hdual hP
  have hX := two_le_curveGenus hGd hA hB h hA' hB'
  obtain ⟨C, E, E', _, _, ⟨hE, hr, ⟨n⟩⟩, ⟨hE', hi, ⟨n'⟩⟩, hBE⟩ :=
    exists_isDomain_of_not_isIrreducible hGd hdual hP hX hB hB'
  have hEE : E'.toBunPoint.SameClass E.toBunPoint := BunPoint.Joined.sameClass
    ⟨hE', hE, C.toBunPoint, inferInstance, inferInstance, ⟨n'.toBunHom⟩, ⟨n.toBunHom⟩⟩
  refine ⟨E, hE, hr, fun h₀ => hk ?_⟩
  have hE₀ : Nontrivial E.toBunPoint.algebra := (IsClosedPoint.isField hE).nontrivial
  have h₁ := h₀.of_members hGd
    (fun F hF ⟨m⟩ => hasUnitAt_of_hom hGd hfin hred hmix hE hr n hF m) n n' hp
  obtain ⟨-, -, C₂, -, -, _, _, -, hC₂, ⟨m₁⟩, ⟨m₂⟩⟩ := LocalSystemPoint.joinedByCurve hGd hX hE' hA
    hi hA' ((hEE.trans hBE.symm).trans h.symm)
  have hE₁ : Nontrivial E'.toBunPoint.algebra := (IsClosedPoint.isField hE').nontrivial
  exact h₁.of_members hGd (fun F hF ⟨m⟩ => hasUnitAt_of_isIrreducible_hom hGd hfin hmix hC₂ hE hr
    (fun G hG ⟨j⟩ => (BunPoint.Joined.sameClass ⟨hG, hE', C₂.toBunPoint, inferInstance,
      inferInstance, ⟨j.toBunHom⟩, ⟨m₁.toBunHom⟩⟩).trans hEE) hF m) m₁ m₂ hp

end LanglandsDatum

end SatakeTheory.MainEquivalence

end
