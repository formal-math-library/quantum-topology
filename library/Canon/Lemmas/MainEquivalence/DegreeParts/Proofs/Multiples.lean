import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Lemmas.DerivedGeometry.QCohSigns
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration

/-!
# Multiples of the identity of a sheaf

Over a field of characteristic zero the non-zero multiples of the identity of a quasi-coherent sheaf
on a prestack are invertible.

See more: Lurie, *Higher Algebra*, Section 7.1.

## Main results

* `SatakeTheory.MainEquivalence.isIso_nsmul_id`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Non-zero multiples of the identity of a module are invertible. -/
theorem isIso_nsmul_id_modules {v : (DGAlgebra k) _⦋0⦌}
    [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))] {n : ℕ} (hn : n ≠ 0)
    (M : hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) : IsIso (n • 𝟙 M) := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have := quasicategory_moduleCategory R
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_hoFunctor (isStableCategory_moduleCategory R)
  let _ : Algebra k R.1.zeroHomology :=
    inferInstanceAs (Algebra k (CommDGAlgCat.zeroCycles R.1 ⧸ CommDGAlgCat.zeroBoundaries R.1))
  have h : IsUnit (n : R.1.zeroHomology) := by
    rw [← map_natCast (algebraMap k _)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn)).map _
  obtain ⟨u, hu⟩ := h.map (scalarCenter R)
  have e : n • 𝟙 M = u.1.app M := by
    rw [hu, map_natCast, ← nsmul_one]
    exact (NatTrans.app_nsmul (F := 𝟭 _) (G := 𝟭 _) M (𝟙 _) n).symm
  refine ⟨(u⁻¹ : (CatCenter _)ˣ).1.app M, ?_, ?_⟩
  · rw [e, ← CatCenter.mul_app, u.mul_inv]
    rfl
  · rw [e, ← CatCenter.mul_app, u.inv_mul]
    rfl

/-- **Non-zero multiples of the identity of a sheaf** are invertible. -/
theorem isIso_nsmul_id (Y : Prestack k)
    [Preadditive (hoFunctor.obj (Prestack.QCoh Y : SSet.{u + 1}))] {n : ℕ} (hn : n ≠ 0)
    (M : hoFunctor.obj (Prestack.QCoh Y : SSet.{u + 1})) : IsIso (n • 𝟙 M) :=
  Prestack.isIso_of_forall_evaluation Y _ fun y => by
    have hM := isStableCategory_underlying_modProj (v := (Prestack.dgPoints.algebra Y).app _ y)
    let _ := hoPreadditive hM
    have := Prestack.additive_hoFunctor_map_underlyingEvaluation Y y
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact isIso_nsmul_id_modules hn _

end SatakeTheory.MainEquivalence

end
