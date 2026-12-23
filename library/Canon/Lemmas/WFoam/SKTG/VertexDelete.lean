import Canon.Lemmas.WFoam.Translate.CompatibleEquations
import Canon.Lemmas.KashiwaraVergne.LieShuffle

/-!
# A vertex series with one strand deleted

There is no tangential derivation of one letter besides zero, and a unitary series `e^b e^{uD}`
is fixed by its automorphism. So a unitary vertex series becomes `1` when one of its two strands
is deleted. This is why a graph with one end stuck on at a vertex leaves no trace of the value of
the vertex (Bar-Natan–Dancso II, proof of Theorem 4.27).

## Main results

* `WFoamB.StrandWords.cableSeries_single_eq_one`.
-/

open GradedCompletion (component exp)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {K : Type*} [Field K] [CharZero K]

/-- The tangential derivations of one letter are zero. -/
theorem eq_zero_of_mem_tder_one {a : Fin 1 → Ass K (Fin 1)} (ha : a ∈ tder K 1) : a = 0 := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨hl, h1⟩ := mem_tder_iff.1 ha 0
  refine KV.Ass.ext fun w => ?_
  have hw : w = List.replicate w.length 0 :=
    List.eq_replicate_iff.2 ⟨rfl, fun x _ => Subsingleton.elim x (0 : Fin 1)⟩
  rw [hw, Pi.zero_apply, map_zero]
  match w.length with
  | 0 => exact coeff_nil_of_mem_lie hl
  | 1 => exact h1
  | d + 2 =>
    have h := mem_lie_iff_sum_coeff_shuffles.1 hl (List.replicate (d + 1) 0) [0]
    rw [KV.shuffles_replicate_singleton, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, if_neg (List.cons_ne_nil _ _), if_neg (by simp), add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (by omega))

/-- **A vertex series with one strand deleted is `1`.** -/
theorem cableSeries_single_eq_one {V : ArrowAlgebra.Series K 2} {u : tder K 2}
    (hV : IsVertexTangentialAut V u) (hU : V * adjointSeries K V = 1) (j : Fin 2) :
    ArrowAlgebra.cableSeries K ![j] V = 1 := by
  have ha : ins ![some 1, some 0] (u : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 := ins_mem_tder _ u.2
  have h := (isTanAutSeries_of_isVertexTangentialAut hV hU).cableSeries ha ![j]
  rw [eq_zero_of_mem_tder_one (ins_mem_tder _ ha)] at h
  have h1 : IsTanAutSeries (exp (treeSeries (0 : Fin 1 → Ass K (Fin 1)))) (tanExp 0) :=
    isTanAutSeries_exp_treeSeries (zero_mem _) jac_zero
  rw [(h.eq_iff h1).2 rfl]
  simp [GradedCompletion.exp_zero]

end StrandWords

end WFoamB
