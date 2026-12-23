import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.TensorBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.BoundedClasses
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.JoinConnectivity
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalRetracts

/-!
# Shifts of perverse crystals

The crystals with a perverse shift are closed under finite sums, and under tensor products with
invertible crystals that are bounded at field points together with their inverses.

## Main results

* `MainEquivalence.hasPerverseShift_of_isColimit`: sums.
* `MainEquivalence.hasPerverseShift_of_mul`: tensor products with invertible crystals.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory LanglandsStatement SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Z : ClassicalPrestack k} {s : ℤ}

variable (Z s) in
/-- The crystals whose shift by `-s` is perverse. -/
def HasPerverseShift : ObjectProperty (StableHomotopy (isStableCategory_qcoh Z.deRham)) :=
  fun M => ∃ N, IsShift _ (-s) M.as.as N ∧ IsPerverse Z N

/-- A crystal isomorphic to one with a perverse shift has one. -/
theorem HasPerverseShift.of_retract {M N : StableHomotopy (isStableCategory_qcoh Z.deRham)}
    (r : Retract M N) (h : HasPerverseShift Z s N) : HasPerverseShift Z s M := by
  obtain ⟨N', hN', hP⟩ := h
  obtain ⟨M', hM', ⟨r'⟩⟩ := exists_isShift_retract (F := M.as.as) (G := N.as.as) r hN'
  exact ⟨M', hM', isPerverse_of_retract r' hP⟩

/-- **Sums of crystals with perverse shifts.** -/
theorem hasPerverseShift_of_isColimit {J : Type u} {D : Type*} [Category* D]
    (F : D ⥤ StableHomotopy (isStableCategory_qcoh Z.deRham))
    [PreservesColimitsOfShape (Discrete J) F] {B : Discrete J ⥤ D} {c : Cocone B}
    (hc : IsColimit c) (h : ∀ j, HasPerverseShift Z s (F.obj (B.obj j))) :
    HasPerverseShift Z s (F.obj c.pt) := by
  have h' j := exists_isShift_isPerverse_iff.1 (h j)
  refine exists_isShift_isPerverse_iff.2 ⟨chartBounded.of_isColimit F hc fun j => (h' j).1,
    fun K hK => ⟨fun f g => (isColimitOfPreserves F hc).hom_ext fun j => ?_⟩⟩
  exact ((h' j).2 K hK).elim _ _

/-- **Finite sums of crystals with perverse shifts.** -/
theorem hasPerverseShift_of_cofan {D : Type*} [Category* D]
    (F : D ⥤ StableHomotopy (isStableCategory_qcoh Z.deRham)) [PreservesFiniteCoproducts F] {m : ℕ}
    {S : Fin m → D} {c : Cofan S} (hc : IsColimit c)
    (h : ∀ j, HasPerverseShift Z s (F.obj (S j))) : HasPerverseShift Z s (F.obj c.pt) := by
  let e : Discrete (ULift.{u} (Fin m)) ≌ Discrete (Fin m) := Discrete.equivalence Equiv.ulift
  have := preservesColimitsOfShape_of_equiv e.symm F
  exact hasPerverseShift_of_isColimit F ((IsColimit.whiskerEquivalenceEquiv e) hc) fun j => h _

/-- **Tensor products with invertible crystals** keep perverse shifts. -/
theorem hasPerverseShift_of_mul {M N : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    {l l' : SheafClasses Z.deRham} (h : l * l' = 1) (hl : l ∈ boundedClasses Z.deRham)
    (hl' : l' ∈ boundedClasses Z.deRham) (hN : sheafClass N = l * sheafClass M)
    (hM : HasPerverseShift Z s (hoObj M)) : HasPerverseShift Z s (hoObj N) := by
  obtain ⟨h₁, h₂⟩ := exists_isShift_isPerverse_iff.1 hM
  refine exists_isShift_isPerverse_iff.2 ⟨?_, fun K hK => ?_⟩
  · obtain ⟨L, hL, rfl⟩ := hl
    change HasChartBound Z s N
    simpa using hasChartBound_of_sheafClass_eq_mul h₁ hL (hN.trans (mul_comm _ _))
  · obtain ⟨K', hK'⟩ := exists_sheafClass_eq (sheafClass K * l')
    have hb : HasChartBound Z (s - 1) K' := by
      obtain ⟨L, hL, rfl⟩ := hl'
      simpa using hasChartBound_of_sheafClass_eq_mul hK hL hK'
    have hs : Subsingleton (hoObj M ⟶ hoObj K') := h₂ K' hb
    let u : (SheafClasses Z.deRham)ˣ := ⟨l', l, (mul_comm _ _).trans h, h⟩
    obtain ⟨i⟩ := nonempty_tensorClass_obj_iso (c := l') (a := N) (x := M)
      (by rw [hN, mul_right_comm, h, one_mul])
    obtain ⟨j⟩ := nonempty_tensorClass_obj_iso (c := l') (a := K) (x := K') hK'
    have := isEquivalence_tensorClass u
    have he := ((Functor.FullyFaithful.ofFullyFaithful
      (tensorClass (u : SheafClasses Z.deRham))).homEquiv.trans (i.homCongr j)).injective
    exact ⟨fun f g => he (hs.elim _ _)⟩

end MainEquivalence

end
