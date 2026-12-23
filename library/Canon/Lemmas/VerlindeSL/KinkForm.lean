/-
The kink form of quantum `SL_n` and the antipode.
-/
import Canon.Lemmas.Comodule.RFormDual
import Canon.Lemmas.KazhdanWenzl.WordComodule
import Canon.Lemmas.QuantumMatrix.OqSLCoeff
import Canon.Lemmas.QuantumMatrix.RFormKink

/-!
# The kink form is invariant under the antipode

For a scalar `c` with `c ^ n * q = 1`, the kink form of the r-form of `O_q(SL_n)` and of the pivot
is the same scalar on the vector comodule and on its dual. So it is invariant under the antipode
(`VerlindeSL.kinkForm_antipode`).
-/

open QuantumGroup FDComod

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- The monomials of the words of one length, numbered, form a matrix of coefficients. -/
theorem isComatrix_mono (m : ℕ) : IsComatrix (k := ℂ) fun i j =>
    OqSL.mono q n ((Fintype.equivFin (Fin m → Fin n)).symm i)
      ((Fintype.equivFin (Fin m → Fin n)).symm j) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [OqSL.comul_mono]
    exact (Equiv.sum_comp (Fintype.equivFin (Fin m → Fin n)).symm _).symm
  · rw [OqSL.counit_mono]
    simp

/-- The kink form is invariant under the antipode. -/
theorem kinkForm_antipode (a : (OqSL ℂ q n).1) :
    (OqSL.rForm hc).kinkForm (pivot q n) (HopfAlgebra.antipode ℂ a) =
      (OqSL.rForm hc).kinkForm (pivot q n) a := by
  have hmono : ∀ (m : ℕ) (I J : Fin m → Fin n),
      (OqSL.rForm hc).kinkForm (pivot q n) (HopfAlgebra.antipode ℂ (OqSL.mono q n I J)) =
        (OqSL.rForm hc).kinkForm (pivot q n) (OqSL.mono q n I J) := by
    intro m
    induction m with
    | zero =>
      intro I J
      rw [OqSL.mono_zero, HopfAlgebra.antipode_one]
    | succ m ih =>
      intro I J
      have h := (OqSL.rForm hc).kinkForm_antipode_mul (pivot q n) antipode_antipode_hitL_pivot
        isComatrix_x (isComatrix_mono m)
        (fun i j => by rw [kinkForm_antipode_x, kinkForm_x]; exact if_congr eq_comm rfl rfl)
        (fun _ _ => ih _ _) (I 0) (J 0) (Fintype.equivFin _ (Fin.tail I))
        (Fintype.equivFin _ (Fin.tail J))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← OqSL.mono_cons, Fin.cons_self_tail,
        Fin.cons_self_tail] at h
  have ha : a ∈ ⨆ m, OqSL.wordSpan ℂ q n m := by
    rw [OqSL.iSup_wordSpan]
    trivial
  induction ha using Submodule.iSup_induction' with
  | mem m x hx =>
    rw [OqSL.wordSpan_eq_span_mono] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact hmono m p.1 p.2
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul t x _ hx => rw [map_smul, map_smul, map_smul, hx]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

end VerlindeSL
