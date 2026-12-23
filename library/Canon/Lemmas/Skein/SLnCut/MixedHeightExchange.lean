/-
Exchanging the heights of two strands of opposite directions at a cut.
-/
import Canon.Lemmas.Skein.SLnCut.MixedExchange
import Canon.Lemmas.Skein.SLnCut.DoubleBase

/-!
# The exchange of heights of two opposite strands at a cut

Two strands of opposite directions cross a cut at two heights.  On one side they are in negative
order and on the other in positive order; the sum over the states does not change when the heights
are exchanged, since the weights of the expansion are symmetric.

## Main results

* `Skein.WallTangle.IsDoubleBase.sum_mk_plugTwo_swap_mixed`: the two sums agree.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

noncomputable section

namespace Skein

namespace WallTangle

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ}

/-- The product of opposite wall constants does not depend on the state. -/
theorem wallConst_mul_rev (v : Rˣ) (a b : Fin n) :
    SLnSkein.wallConst v a * SLnSkein.wallConst v a.rev =
      SLnSkein.wallConst v b * SLnSkein.wallConst v b.rev := by
  have h : ∀ c : Fin n, SLnSkein.wallConst v c * SLnSkein.wallConst v c.rev =
      v ^ (n - 1) * v ^ (n - 1) * (-SLnSkein.qParam n v) ^ (n - 1) := fun c => by
    simp only [SLnSkein.wallConst, Fin.val_rev]
    rw [mul_mul_mul_comm, ← pow_add (-SLnSkein.qParam n v),
      show n - 1 - c.val + (n - 1 - (n - (c.val + 1))) = n - 1 by omega]
  rw [h, h]

/-- A sum over two states weighted by a trivial arc runs over conjugate states. -/
theorem sum_capWeight_smul {M : Type*} [AddCommGroup M] [Module R M]
    (F : (Fin 2 → Fin n) → M) :
    (∑ st, capWeight v (st 0) (st 1) • F st) =
        ∑ a : Fin n, (SLnSkein.wallConst v a : R) • F ![a, a.rev] ∧
      (∑ st, capWeight v (st 1) (st 0) • F st) =
        ∑ a : Fin n, (SLnSkein.wallConst v a.rev : R) • F ![a, a.rev] := by
  classical
  have hsum : ∀ G : (Fin 2 → Fin n) → M, (∑ st, G st) = ∑ a, ∑ b, G ![a, b] := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ _ fun st => by
      congr 1
      ext i
      fin_cases i <;> rfl
  constructor <;> rw [hsum] <;> refine Finset.sum_congr rfl fun a _ => ?_ <;>
    rw [Finset.sum_eq_single a.rev _ fun h => absurd (Finset.mem_univ _) h]
  · simp [capWeight]
  · intro b _ hb
    show capWeight v a b • _ = 0
    rw [capWeight, if_neg fun he => hb (by rw [he, Fin.rev_rev]), zero_smul]
  · simp [capWeight]
  · intro b _ hb
    show capWeight v b a • _ = 0
    rw [capWeight, if_neg fun he => hb he, zero_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ ψ' : EuclideanHalfSpace 2 → S} {f f' : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc loc' : Fin 2 → Fin nE × Bool} {δ δ' line line' : Fin 2 → ℝ}

/-- **The exchange of heights of two opposite strands at a cut**: the sum over the states of the
webs with level legs on both sides is unchanged when the two heights are exchanged. -/
theorem IsDoubleBase.sum_mk_plugTwo_swap_mixed
    (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (s : Fin nE → Bool → Fin n) {a a' h : Fin 2 → ℝ}
    (hl : ∀ i, |line i| ≤ 2) (hl' : ∀ i, |line' i| ≤ 2) (ha : ∀ i, |a i| ≤ 3)
    (ha' : ∀ i, |a' i| ≤ 3) (hh : ∀ i, |h i| ≤ 3) (hij : line 0 < line 1) (hij' : line' 1 < line' 0)
    (hlt : h 0 < h 1) (hside : (loc 0).2 ≠ (loc 1).2) (hside' : (loc' 0).2 ≠ (loc' 1).2)
    (hT : ∀ st, IsTangle (fun i => (loc i).2) line
      (levelTangle (fun i => (loc i).2) line a h (st : Fin 2 → Fin n)))
    (hT' : ∀ st, IsTangle (fun i => (loc' i).2) line'
      (levelTangle (fun i => (loc' i).2) line' a' h (st : Fin 2 → Fin n)))
    (hU : ∀ st, IsTangle (fun i => (loc i).2) line
      (levelTangle (fun i => (loc i).2) line a (h ∘ Equiv.swap 0 1) (st : Fin 2 → Fin n)))
    (hU' : ∀ st, IsTangle (fun i => (loc' i).2) line'
      (levelTangle (fun i => (loc' i).2) line' a' (h ∘ Equiv.swap 0 1) (st : Fin 2 → Fin n))) :
    ∑ st, StatedSLnSkein.mk o R v (hD.plugTwo s (hT st) (hT' st)) =
      ∑ st, StatedSLnSkein.mk o R v (hD.plugTwo s (hU st) (hU' st)) := by
  let P : (Fin 2 → Fin n) → (Fin 2 → Fin n) → StatedSLnSkein n o R v := fun st t =>
    StatedSLnSkein.mk o R v (hD.plugTwo s (hT st) (hU' t))
  have hswap' : (h ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap 0 1 = h := by
    ext l
    simp
  have hR : ∀ st, StatedSLnSkein.mk o R v (hD.plugTwo s (hT st) (hT' st)) =
      SLnSkein.negSwap v (st 1) (Fin.rev (st 0)) • P st st + capWeight v (st 0) (st 1) •
        ∑ x : Fin n, ((((SLnSkein.wallConst v x.rev)⁻¹ : Rˣ) : R) * SLnSkein.negStay v (st 1) x) •
          P st ![x.rev, x] := by
    intro st
    have h1 := (hD.isBase_plug (hT st)).mk_plug_level_mixed (R := R) (v := v) (a := a') (h := h)
      (st := st) (i := (1 : Fin 2)) (j := (0 : Fin 2))
      (plugState s loc (levelTangle (fun i => (loc i).2) line a h st)) hl' ha' hh hij'
      hside'.symm hlt (hT' st) (fun g => Equiv.swap_comm (0 : Fin 2) 1 ▸ hU' g)
    simp only [Equiv.swap_comm (1 : Fin 2) 0] at h1
    have e : ∀ x : Fin n, Function.update (Function.update st 1 x) 0 x.rev = ![x.rev, x] :=
      fun x => by
        ext i
        fin_cases i <;> simp
    simp only [e] at h1
    exact h1
  have hL : ∀ st, StatedSLnSkein.mk o R v (hD.plugTwo s (hU st) (hU' st)) =
      SLnSkein.negSwap v (st 0) (Fin.rev (st 1)) • P st st + capWeight v (st 1) (st 0) •
        ∑ x : Fin n, ((((SLnSkein.wallConst v x.rev)⁻¹ : Rˣ) : R) * SLnSkein.negStay v (st 0) x) •
          P ![x, x.rev] st := by
    intro st
    have h1 := (hD.symm.isBase_plug (hU' st)).mk_plug_level_mixed (R := R) (v := v) (a := a)
      (h := h ∘ Equiv.swap 0 1) (st := st) (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (plugState s loc' (levelTangle (fun i => (loc' i).2) line' a' (h ∘ Equiv.swap 0 1) st))
      hl ha (fun i => hh _) hij hside (by simpa using hlt) (hU st)
    simp only [hswap'] at h1
    have h2 := h1 hT
    have e : ∀ x : Fin n, Function.update (Function.update st 0 x) 1 x.rev = ![x, x.rev] :=
      fun x => by
        ext i
        fin_cases i <;> simp
    simp only [e] at h2
    rw [hD.plugTwo_comm (hU st) (hU' st)]
    simp only [P, hD.plugTwo_comm]
    exact h2
  rw [Finset.sum_congr rfl fun st _ => hR st, Finset.sum_congr rfl fun st _ => hL st,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun st _ => ?_
    congr 1
    simp only [SLnSkein.negSwap]
    congr 1
    exact if_congr ⟨fun he => by rw [he, Fin.rev_rev], fun he => by rw [he, Fin.rev_rev]⟩ rfl rfl
  rw [(sum_capWeight_smul _).1, (sum_capWeight_smul _).2]
  simp only [Finset.smul_sum, smul_smul, Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun x => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  congr 1
  have hc : (SLnSkein.wallConst v a : R) * (((SLnSkein.wallConst v x.rev)⁻¹ : Rˣ) : R) =
      (SLnSkein.wallConst v x : R) * (((SLnSkein.wallConst v a.rev)⁻¹ : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    have h := wallConst_mul_rev v a x
    rw [eq_comm, mul_inv_eq_iff_eq_mul, mul_right_comm, eq_comm, mul_inv_eq_iff_eq_mul]
    exact h
  have hns : SLnSkein.negStay v a.rev x = SLnSkein.negStay v x.rev a := by
    simp only [SLnSkein.negStay]
    congr 1
    refine if_congr ?_ rfl rfl
    conv_rhs => rw [← Fin.rev_lt_rev, Fin.rev_rev]
  rw [hns, ← mul_assoc, ← mul_assoc, hc]

end WallTangle

end Skein
