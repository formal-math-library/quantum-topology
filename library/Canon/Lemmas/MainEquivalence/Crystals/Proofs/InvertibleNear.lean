import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ConnectiveNear
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection

/-!
# Invertible sheaves near a prime of a dg point

The value of an invertible sheaf at a point over a field has homology in one degree. At a dg point
over an algebra with Noetherian homology in degree zero and no other homology a shift of the sheaf
is therefore connective near each prime, as is its inverse, and then it is trivial near the prime.

## Main results

* `SatakeTheory.MainEquivalence.exists_units_shift_iso_tensorClass`: shifts are tensor products.
* `SatakeTheory.MainEquivalence.exists_shift_forall_connective`: connective near a prime.
* `SatakeTheory.MainEquivalence.exists_forall_value_iso_unit`: trivial near a prime.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.PerfectStacks DerivedGeometry.Prestack SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {Y : Prestack k}

/-- Tensor products determine classes. -/
theorem eq_of_tensorClass_iso {c d : SheafClasses Y} (e : tensorClass c ≅ tensorClass d) :
    c = d := by
  obtain ⟨q, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨q', rfl⟩ := exists_sheafClass_eq d
  obtain ⟨i⟩ := nonempty_tensorClass_obj_iso (a := structureSheaf Y) (x := q)
    (c := sheafClass q) (by rw [sheafClass_structureSheaf, one_mul])
  obtain ⟨i'⟩ := nonempty_tensorClass_obj_iso (a := structureSheaf Y) (x := q')
    (c := sheafClass q') (by rw [sheafClass_structureSheaf, one_mul])
  exact sheafClass_eq_iff.2 ⟨i.symm ≪≫ e.app _ ≪≫ i'⟩

variable (Y) in
/-- **Shifts are tensor products** with invertible classes. -/
theorem exists_units_shift_iso_tensorClass (n : ℤ) : ∃ u : (SheafClasses Y)ˣ,
    Nonempty (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n ≅
      tensorClass (u : SheafClasses Y)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨u, hu⟩ := SatakeTheory.CoarseFunctor.exists_shift_iso_tensorClass k n
  obtain ⟨v, hv⟩ := SatakeTheory.CoarseFunctor.exists_shift_iso_tensorClass k (-n)
  obtain ⟨i⟩ := hu Y
  obtain ⟨j⟩ := hv Y
  obtain ⟨l⟩ := nonempty_tensorClass_mul_iso (pullbackClass (Prestack.toPoint Y) u)
    (pullbackClass (Prestack.toPoint Y) v)
  obtain ⟨o⟩ := nonempty_tensorClass_one_iso (Y := Y)
  refine ⟨Units.mkOfMulEqOne _ _ (eq_of_tensorClass_iso (l.symm ≪≫ ?_ ≪≫ o.symm)), ⟨i⟩⟩
  exact Functor.isoWhiskerRight i.symm _ ≪≫ Functor.isoWhiskerLeft _ j.symm ≪≫
    shiftFunctorCompIsoId (StableHomotopy (isStableCategory_qcoh Y)) n (-n) (add_neg_cancel n)

attribute [local instance] DivisionRing.toRatAlgebra

variable {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) {q q' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

include hy in
/-- **Near each prime of a dg point an invertible sheaf is connective** together with its inverse,
up to a shift. -/
theorem exists_shift_forall_connective [IsNoetherianRing R.1.zeroHomology]
    (hR : ∀ n ≠ 0, Subsingleton (R.1.homologyModule n)) (p : Ideal R.1.zeroHomology) [p.IsPrime]
    {c : SheafClasses Y} (hc : IsUnit c) :
    ∃ (n : ℤ) (q q' : (QCoh Y : SSet.{u + 1}) _⦋0⦌), sheafClass q * sheafClass q' = 1 ∧
      Nonempty (tensorClass c ≅
        shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n ⋙ tensorClass (sheafClass q)) ∧
      ∃ a ∉ p, ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
        CommDGAlgCat.IsFlatMap φ → IsUnit (CommDGAlgCat.zeroHomologyMap φ a) →
          ∀ s ∈ ({q, q'} : Set _), ∀ m < 0, ((moduleOf R ((Prestack.pointValue hy).app _
            s)).baseChange φ.hom).toDGModule.HomologyVanishes m := by
  have := quasicategory_dgAlgebra k
  obtain ⟨K, f, hK, hf⟩ := exists_field_forall_connective R hR p
  obtain ⟨ε, hε, he⟩ := exists_edge_of_algebraEdge f hy
  let z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ := (dgPoints Y : SSet.{u + 1}).δ 0 ε
  have hz : (dgPoints.algebra Y).app _ z = algebraVertex K := by
    rw [SSet.δ_naturality_apply, he]
    exact (algebraEdge f).tgt_eq
  obtain ⟨v, rfl⟩ := hc
  obtain ⟨b, hb⟩ := exists_sheafClass_eq (v : SheafClasses Y)
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((Prestack.pointValue hz).app _ b)
  obtain ⟨n, hn⟩ := exists_not_homologyVanishes_value hz hK (hb ▸ v.isUnit) hM
  obtain ⟨u, ⟨i⟩⟩ := exists_units_shift_iso_tensorClass Y n
  obtain ⟨q, hq⟩ := exists_sheafClass_eq ((u⁻¹ * v : (SheafClasses Y)ˣ) : SheafClasses Y)
  obtain ⟨q', hq'⟩ := exists_sheafClass_eq ((v⁻¹ * u : (SheafClasses Y)ˣ) : SheafClasses Y)
  have h : sheafClass q * sheafClass q' = 1 := by
    rw [hq, hq', ← Units.val_mul, Units.val_eq_one]
    group
  have huv : (u : SheafClasses Y) * sheafClass q = v := by
    rw [hq, ← Units.val_mul, mul_inv_cancel_left]
  refine ⟨n, q, q', h, ?_, ?_⟩
  · obtain ⟨l⟩ := nonempty_tensorClass_mul_iso (u : SheafClasses Y) (sheafClass q)
    exact ⟨eqToIso (congrArg tensorClass huv.symm) ≪≫ l.symm ≪≫ Functor.isoWhiskerRight i.symm _⟩
  have h₀ : ¬∀ a, ((valueTuple Y q z).obj a).toDGModule.HomologyVanishes 0 := fun h₀ => by
    obtain ⟨j⟩ := nonempty_tensorClass_obj_iso (a := q) (x := b) (c := (u : SheafClasses Y))
      (by rw [hb, mul_comm, huv])
    have hS := isStableCategory_qcoh Y
    let := suspensionHasShift hS
    let Q : hoFunctor.obj (QCoh Y : SSet.{u + 1}) := hoObj q
    have h₁ := (LanglandsSpectral.homologyVanishes_valueTuple_shift_iff (suspensionShiftIso hS) Q z
      n n).2 (by rw [sub_self]; exact h₀)
    have e : Q⟦n⟧ ≅ hoObj b := i.app (hoObj q) ≪≫ j
    rw [valueTuple_eq_pointValue hz (Q⟦n⟧).as.as] at h₁
    have h₂ : (moduleOf K ((Prestack.pointValue hz).app _ b)).toDGModule.HomologyVanishes n :=
      homologyVanishes_moduleOf_of_iso ((valueFunctor hz).mapIso e) (h₁ 0)
    rw [hM, moduleOf_moduleObject] at h₂
    exact hn h₂
  have key (s) (hs : s ∈ ({q, q'} : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌))) : ∃ a ∉ p,
      ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
        CommDGAlgCat.IsFlatMap φ → IsUnit (CommDGAlgCat.zeroHomologyMap φ a) →
          ∀ m < 0, ((moduleOf R ((Prestack.pointValue hy).app _ s)).baseChange
            φ.hom).toDGModule.HomologyVanishes m := by
    obtain ⟨M, hM⟩ := exists_eq_moduleObject ((Prestack.pointValue hy).app _ s)
    have hs' : IsUnit (sheafClass s) := by
      rcases hs with rfl | rfl
      exacts [hq ▸ Units.isUnit _, hq' ▸ Units.isUnit _]
    rw [hM, moduleOf_moduleObject]
    refine hf M (isRetractOfFinite_value hy (isDualisable_of_isUnit_sheafClass hs') hM)
      fun m hm => ?_
    have hv : valueTuple Y s ((dgPoints Y : SSet.{u + 1}).δ 1 ε) = oneTuple R M := by
      rw [hε, valueTuple_eq_pointValue hy s, hM, moduleOf_moduleObject]
    refine (forall_homologyVanishes_valueTuple_iff s f he hv m).1 ?_
    have h' := homologyVanishes_value_of_mul_eq_one hz hK h h₀ hm.ne
    rcases hs with rfl | rfl
    exacts [h'.1, h'.2]
  obtain ⟨a, ha, h₁⟩ := key q (by simp)
  obtain ⟨a', ha', h₂⟩ := key q' (by simp)
  refine ⟨a * a', fun h => (‹p.IsPrime›.mem_or_mem h).elim ha ha', fun S φ hφ hu => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  rintro s (rfl | rfl)
  exacts [h₁ S φ hφ hu.1, h₂ S φ hφ hu.2]

/-- **Inverse sheaves that are connective at a dg point are trivial near each prime.** -/
theorem exists_forall_value_iso_unit (h : sheafClass q * sheafClass q' = 1)
    (hq : ∀ m < 0, (moduleOf R ((Prestack.pointValue hy).app _ q)).toDGModule.HomologyVanishes m)
    (hq' : ∀ m < 0, (moduleOf R ((Prestack.pointValue hy).app _ q')).toDGModule.HomologyVanishes m)
    (p : Ideal R.1.zeroHomology) [p.IsPrime] :
    ∃ a ∉ p, ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      IsUnit (CommDGAlgCat.zeroHomologyMap φ a) →
        Nonempty ((hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj
          ((valueFunctor hy).obj (hoObj q)) ≅ hoObj (DerivedGeometry.unitObject S)) := by
  obtain ⟨M, N, hM, hN, ⟨e⟩⟩ := exists_pairTensor_value hy (x := q) (y := q')
    (t := structureSheaf Y) ((sheafClass_structureSheaf Y).trans h.symm)
  rw [hM, moduleOf_moduleObject] at hq
  rw [hN, moduleOf_moduleObject] at hq'
  rw [pointValue_structureSheaf hy] at e
  let K := underlyingToColours (modTensorCategory R)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨j⟩ := nonempty_unitShift_iso_unit R
  obtain ⟨a, ha, h'⟩ := exists_forall_baseChange_iso_unit hq hq' (Iso.refl _) (Iso.refl _)
    ((pairTensorIso M N).symm ≪≫ eqToIso (colour_moduleObject _).symm ≪≫
      K.mapIso (e.symm ≪≫ unitShiftZeroIso) ≪≫ eqToIso (colour_moduleObject _) ≪≫ j) p
  refine ⟨a, ha, fun S φ hu => (h' S φ hu).map fun i =>
    (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.mapIso ?_ ≪≫ i⟩
  exact eqToIso (congrArg hoObj hM) ≪≫ K.asEquivalence.unitIso.app _ ≪≫
    K.inv.mapIso (eqToIso (colour_moduleObject M))

end SatakeTheory.MainEquivalence
