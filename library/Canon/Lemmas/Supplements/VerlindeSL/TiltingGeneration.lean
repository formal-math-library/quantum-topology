/-
Generation of the tilting comodules of `O_q(SL_n)` by the vector comodule.
-/
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.Supplements.VerlindeSL.TiltingClosure
import Canon.Lemmas.KazhdanWenzl.WordSemisimple
import Canon.Lemmas.VerlindeSL.TiltingModules.Generation
import Canon.Lemmas.VerlindeSL.TiltingModules.Transfer

/-!
# Tilting comodules from tensor powers of the vector comodule

* `Supplements.VerlindeSL.isTiltingComodule_iff_forall`: when the order of `q ^ 2` is infinite or
  at least `n`, the tilting comodules of `O_q(SL_n)` are obtained from the vector comodule by tensor
  products, direct sums and direct summands.
* `Supplements.VerlindeSL.isTiltingComodule_of_not_isOfFinOrder`: when `q` is not a root of unity,
  every finite-dimensional comodule of `O_q(SL_n)` is tilting.
-/

open CategoryTheory Limits MonoidalCategory QuantumGroup VerlindeSL

namespace Supplements.VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- Let the order of `q ^ 2` be infinite or at least `n ≥ 1`. The tilting comodules of `O_q(SL_n)`
are the smallest class of comodules that contains the vector comodule and is closed under tensor
products, direct sums and direct summands. -/
theorem isTiltingComodule_iff_forall (hn : n ≠ 0) (hq : orderOf (q ^ 2) = 0 ∨ n ≤ orderOf (q ^ 2))
    (X : FDComod ℂ (OqSL ℂ q n).1) :
    IsTiltingComodule X ↔ ∀ P : ObjectProperty (FDComod ℂ (OqSL ℂ q n).1), P.IsMonoidal →
      P.IsStableUnderRetracts → (∀ (Y Z : FDComod ℂ (OqSL ℂ q n).1) (b : BinaryBicone Y Z),
        b.IsBilimit → P Y → P Z → P b.pt) → P (OqSL.vectorComodule q n) → P X := by
  refine ⟨fun hX P _ _ hP hV => ?_, fun h => h _ (isMonoidal_isTiltingComodule q n)
    (isStableUnderRetracts_isTiltingComodule q n) (fun _ _ b hb => isTiltingComodule_pt b hb)
    (isTiltingComodule_vectorComodule q n)⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := ObjectProperty.isMonoidal_map (toRep q n) P
  have := ObjectProperty.isStableUnderRetracts_map (toRep q n) P
  exact ObjectProperty.prop_of_map _ (prop_of_isTilting hq ⟨_, hV, ⟨toRepVector q n⟩⟩
    (fun M N => ObjectProperty.map_pt _ P hP (Hopf.FDRep.prodBicone M N)
      (Hopf.FDRep.prodBiconeIsBilimit M N)) ((isTiltingComodule_iff X).1 hX))

/-- A class of objects closed under direct sums of two objects and direct summands contains the
finite direct sums of its objects. -/
theorem prop_pt_of_forall {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (P : ObjectProperty C) [P.IsStableUnderRetracts]
    (hP : ∀ (Y Z : C) (b : BinaryBicone Y Z), b.IsBilimit → P Y → P Z → P b.pt) {Z : C} (hZ : P Z)
    {m : ℕ} {S : Fin m → C} (b : Bicone S) (hb : b.IsBilimit) (hS : ∀ i, P (S i)) : P b.pt := by
  classical
  have key (s : Finset (Fin m)) : ∃ Y, P Y ∧ ∃ (f : b.pt ⟶ Y) (g : Y ⟶ b.pt),
      f ≫ g = ∑ i ∈ s, b.π i ≫ b.ι i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Z, hZ, 0, 0, by simp⟩
    | insert i s hi ih =>
      obtain ⟨Y, hY, f, g, hfg⟩ := ih
      exact ⟨Y ⊞ S i, hP _ _ _ (BinaryBiproduct.isBilimit Y (S i)) hY (hS i),
        biprod.lift f (b.π i), biprod.desc g (b.ι i), by
          rw [biprod.lift_desc, hfg, Finset.sum_insert hi, add_comm]⟩
  obtain ⟨Y, hY, f, g, hfg⟩ := key Finset.univ
  exact P.prop_of_retract ⟨f, g, hfg.trans (IsBilimit.total hb)⟩ hY

/-- When `q` is not a root of unity, every finite-dimensional comodule of `O_q(SL_n)` is a tilting
comodule: it is a direct sum of direct summands of tensor powers of the vector comodule. -/
theorem isTiltingComodule_of_not_isOfFinOrder (hq : ¬ IsOfFinOrder q)
    (X : FDComod ℂ (OqSL ℂ q n).1) : IsTiltingComodule X := by
  have ht := HeckeAlgebraB.ContentRep.admissible_sq_of_not_isOfFinOrder q hq
  have := OqSL.isSemisimple_fdComod q n ht
  have hM := isMonoidal_isTiltingComodule q n
  have hR := isStableUnderRetracts_isTiltingComodule q n
  have hw (m : ℕ) : IsTiltingComodule (KazhdanWenzl.lpow (OqSL.vectorComodule q n) m) := by
    induction m with
    | zero => exact hM.prop_unit
    | succ m ih => exact hM.prop_tensor _ _ ih (isTiltingComodule_vectorComodule q n)
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject X
  refine ObjectProperty.prop_of_iso _ e.symm (prop_pt_of_forall _
    (fun _ _ b hb => isTiltingComodule_pt b hb) hM.prop_unit b hb fun i => ?_)
  obtain ⟨l, ⟨r⟩⟩ := OqSL.exists_retract_lpow_vectorComodule q n ht (S i) (hS i)
  exact hR.of_retract r (hw l)

end Supplements.VerlindeSL
