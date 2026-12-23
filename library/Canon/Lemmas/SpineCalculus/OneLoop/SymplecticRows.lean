/-
Symplectic relations and non-degeneracy of the gluing matrices with one loop for each cusp.
-/
import Canon.KnotResurgence.OneLoopInvariant
import Canon.Lemmas.SpineCalculus.NeumannZagier.EdgeRowRank
import Canon.Lemmas.SpineCalculus.OneLoop.Choi
import Canon.Lemmas.ThreeDIndex.BasicEdges
import Canon.Lemmas.ThreeDIndex.PeripheralBasis

/-!
# The gluing matrices with one loop for each cusp

The loops of different cusps pair to zero, and a loop whose flux is not a boundary pairs
non-trivially with a cycle on its own cusp.  So, if the kept edge rows are independent, the
matrices `A = G - G'`, `B = G'' - G'` of the one-loop invariant have `A Bᵀ` symmetric and `(A | B)`
of full rank, and by Choi's lemma the matrix of the one-loop invariant is regular at shapes of
positive imaginary part.

## Main results

* `SpineCalculus.OneLoop.gluingMatrix_mul_transpose_comm`: `A Bᵀ = B Aᵀ`.
* `SpineCalculus.OneLoop.eq_zero_of_vecMul_gluingMatrix`: the rows of `(A | B)` are independent.
* `SpineCalculus.OneLoop.det_gluingMatrix_ne_zero`: its determinant is not zero for
  `0 < (z t).im`.
-/

noncomputable section

open Finset Matrix TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {ι : Type*}

/-- A loop runs on one cusp. -/
theorem exists_cuspAt_step_eq (L : T.CuspLoop) :
    ∃ h, ∀ i, T.cuspAt (L.step i).1 ((L.step i).2 0) = h := by
  refine ⟨T.cuspAt (L.step 0).1 ((L.step 0).2 0), fun i => ?_⟩
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← Fin.coeSucc_eq_succ, L.vertex_step_succ,
      congrArg Prod.fst (L.tet_step_succ i.castSucc)]
    refine Eq.trans ?_ ih
    set t := (L.step i.castSucc).1
    set π := (L.step i.castSucc).2
    have hab : π 0 ≠ π 3 := π.injective.ne (by decide)
    obtain ⟨f, s, hf⟩ := T.exists_side_eq (t, π 3)
    obtain ⟨h1, h2⟩ : (T.side (f, s)).1 = t ∧ (T.side (f, s)).2 = π 3 := by simp [hf]
    rw [← h1, ← h2]
    cases s
    · rw [neighbourSide_side_false, gluingPerm_side_false]
      exact cuspAt_perm (h2 ▸ hab)
    · rw [neighbourSide_side_true, gluingPerm_side_true]
      have ha : (T.perm f).symm (π 0) ≠ (T.side (f, false)).2 := fun e =>
        hab (by rw [← h2, ← T.perm_apex, ← e, Equiv.apply_symm_apply])
      conv_rhs => rw [← Equiv.apply_symm_apply (T.perm f) (π 0), cuspAt_perm ha]

/-- The weights of a loop vanish off its cusp. -/
theorem loopWeight_eq_zero {L : T.CuspLoop} {h : T.Cusp}
    (hL : ∀ i, T.cuspAt (L.step i).1 ((L.step i).2 0) = h) {t : T.Tet} {a : Fin 4}
    (ha : T.cuspAt t a ≠ h) (c : Fin 4) : loopWeight L t a c = 0 :=
  sum_eq_zero fun i _ => if_neg fun e => ha (by rw [← e.1, ← e.2.1]; exact hL i)

/-- The flux of corner weights restricted to a cusp is the restriction of their flux. -/
theorem sideFlux_onCusp (h : T.Cusp) (w : T.Tet → Fin 4 → Fin 4 → ℤ) :
    T.sideFlux (onCusp h w) = onCusp h (T.sideFlux w) := by
  funext t a b
  simp only [sideFlux, onCusp]
  by_cases ha : T.cuspAt t a = h <;> simp [ha]

/-- Loops on different cusps pair to zero. -/
theorem shapePairing_cornerCount_eq_zero (hO : T.IsOrientedIdeal) {L L' : T.CuspLoop}
    {h h' : T.Cusp} (hne : h ≠ h') (hL : ∀ i, T.cuspAt (L.step i).1 ((L.step i).2 0) = h)
    (hL' : ∀ i, T.cuspAt (L'.step i).1 ((L'.step i).2 0) = h') :
    shapePairing L.cornerCount L'.cornerCount = 0 := by
  rw [← turningRow_loopWeight, ← turningRow_loopWeight,
    shapePairing_turningRow_turningRow hO.2 (NeumannZagier.sideFlux_loopWeight_mem L)
      (NeumannZagier.sideFlux_loopWeight_mem L'), neg_eq_zero]
  refine sum_eq_zero fun t _ => sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases ha : T.cuspAt t a = h
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun π _ => ?_)
    simp [loopWeight_eq_zero hL' (ha ▸ hne)]
  · exact mul_eq_zero_of_left (loopWeight_eq_zero hL ha b) _

/-- A loop with non-zero class pairs non-trivially with a cycle on its cusp. -/
theorem exists_onCusp_shapePairing_ne_zero (hO : T.IsOrientedIdeal) {L : T.CuspLoop} {h : T.Cusp}
    (hL : ∀ i, T.cuspAt (L.step i).1 ((L.step i).2 0) = h) (hess : loopClass L ≠ 0) :
    ∃ w, T.sideFlux (onCusp h w) ∈ T.peripheralCycles ∧
      shapePairing L.cornerCount (turningRow (onCusp h w)) ≠ 0 := by
  obtain ⟨w, hw, hne⟩ := NeumannZagier.exists_shapePairing_cornerCount_ne_zero hO L hess
  have hw' : T.sideFlux (onCusp h w) ∈ T.peripheralCycles := by
    rw [sideFlux_onCusp]
    exact ((mem_cuspCycles_iff hO.1 (h := h)).1 (onCusp_mem_cuspCycles hO.1 hw h)).1
  refine ⟨w, hw', ?_⟩
  convert hne using 1
  have hLw := NeumannZagier.sideFlux_loopWeight_mem L
  rw [← turningRow_loopWeight, shapePairing_turningRow_turningRow hO.2 hLw hw',
    shapePairing_turningRow_turningRow hO.2 hLw hw]
  refine congrArg _ (sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
  by_cases ha : T.cuspAt t a = h
  · rw [sideFlux_onCusp, onCusp, if_pos ha]
  · rw [loopWeight_eq_zero hL ha, zero_mul, zero_mul]

variable (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop)

/-- The row of a kept tetrahedron is that of its edge. -/
theorem gluingMatrix_of_notMem {i : T.Tet} (hi : ∀ k, r k ≠ i) :
    (fun t j => T.gluingMatrix e r L j i t) = fun t j => (T.edgeCount (e i) t j : ℤ) := by
  funext t j
  rw [gluingMatrix, Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi k hk]

/-- The row of a chosen tetrahedron is that of its loop. -/
theorem gluingMatrix_apply_embedding (k : ι) :
    (fun t j => T.gluingMatrix e r L j (r k) t) = (L k).cornerCount := by
  funext t j
  rw [gluingMatrix, r.injective.extend_apply]

/-- **`A Bᵀ` is symmetric** for loops on different cusps. -/
theorem gluingMatrix_mul_transpose_comm (hO : T.IsOrientedIdeal) {c : ι → T.Cusp}
    (hc : Function.Injective c) (hL : ∀ k i, T.cuspAt ((L k).step i).1 (((L k).step i).2 0) = c k) :
    (T.gluingMatrix e r L 0 - T.gluingMatrix e r L 1) *
        (T.gluingMatrix e r L 2 - T.gluingMatrix e r L 1)ᵀ =
      (T.gluingMatrix e r L 2 - T.gluingMatrix e r L 1) *
        (T.gluingMatrix e r L 0 - T.gluingMatrix e r L 1)ᵀ := by
  ext i k
  refine sub_eq_zero.1 ?_
  rw [mul_apply, mul_apply, ← sum_sub_distrib]
  show shapePairing (fun t j => T.gluingMatrix e r L j i t)
    (fun t j => T.gluingMatrix e r L j k t) = 0
  have hmem := fun l => NeumannZagier.sideFlux_loopWeight_mem (L l)
  by_cases hi : ∃ l, r l = i <;> by_cases hk : ∃ l, r l = k
  · obtain ⟨l, rfl⟩ := hi
    obtain ⟨m, rfl⟩ := hk
    rw [gluingMatrix_apply_embedding, gluingMatrix_apply_embedding]
    rcases eq_or_ne l m with rfl | hlm
    · exact shapePairing_self _
    · exact shapePairing_cornerCount_eq_zero hO (hc.ne hlm) (hL l) (hL m)
  · obtain ⟨l, rfl⟩ := hi
    rw [gluingMatrix_apply_embedding, gluingMatrix_of_notMem e r L (not_exists.1 hk),
      shapePairing_swap, ← turningRow_loopWeight,
      shapePairing_edgeCount_turningRow _ (hmem l), neg_zero]
  · obtain ⟨l, rfl⟩ := hk
    rw [gluingMatrix_apply_embedding, gluingMatrix_of_notMem e r L (not_exists.1 hi),
      ← turningRow_loopWeight, shapePairing_edgeCount_turningRow _ (hmem l)]
  · rw [gluingMatrix_of_notMem e r L (not_exists.1 hi),
      gluingMatrix_of_notMem e r L (not_exists.1 hk), shapePairing_edgeCount hO]

open Classical in
/-- The edges whose rows are kept. -/
def keptEdges [Fintype ι] : Finset T.Edge :=
  (univ \ univ.map r).map e.toEmbedding

/-- **The rows of `(A | B)` are independent** when the kept edge rows are and every loop has a
non-zero class on its own cusp. -/
theorem eq_zero_of_vecMul_gluingMatrix [Fintype ι] (hO : T.IsOrientedIdeal) {c : ι → T.Cusp}
    (hc : Function.Injective c) (hL : ∀ k i, T.cuspAt ((L k).step i).1 (((L k).step i).2 0) = c k)
    (hess : ∀ k, loopClass (L k) ≠ 0)
    (hkept : LinearIndependent ℤ fun f : {f // f ∈ keptEdges e r} =>
      T.edgeEquationRow (fun _ => 1) f.1)
    (v : T.Tet → ℤ) (hA : v ᵥ* (T.gluingMatrix e r L 0 - T.gluingMatrix e r L 1) = 0)
    (hB : v ᵥ* (T.gluingMatrix e r L 2 - T.gluingMatrix e r L 1) = 0) : v = 0 := by
  classical
  let X (i : T.Tet) (t : T.Tet) (j : Fin 3) : ℤ := T.gluingMatrix e r L j i t
  have hA' : ∀ t, ∑ i, v i * (X i t 0 - X i t 1) = 0 := fun t => congrFun hA t
  have hB' : ∀ t, ∑ i, v i * (X i t 2 - X i t 1) = 0 := fun t => congrFun hB t
  have hzero : ∀ y, ∑ i, v i * shapePairing (X i) y = 0 := fun y => by
    simp only [shapePairing, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    simp only [mul_sub (v _), ← mul_assoc, sum_sub_distrib, ← sum_mul]
    have hA0 := hA' t
    have hB0 := hB' t
    simp only [mul_sub, sum_sub_distrib] at hA0 hB0
    rw [hA0, hB0, zero_mul, zero_mul, sub_zero]
  have hr : ∀ k, v (r k) = 0 := fun k => by
    obtain ⟨w, hw, hne⟩ := exists_onCusp_shapePairing_ne_zero hO (hL k) (hess k)
    have h := hzero (turningRow (onCusp (c k) w))
    rw [Fintype.sum_eq_single (r k) fun i hi => ?_] at h
    · rw [show X (r k) = (L k).cornerCount from gluingMatrix_apply_embedding e r L k] at h
      exact (mul_eq_zero.1 h).resolve_right hne
    · by_cases hl : ∃ l, r l = i
      · obtain ⟨l, rfl⟩ := hl
        refine mul_eq_zero_of_right _ ?_
        rw [show X (r l) = (L l).cornerCount from gluingMatrix_apply_embedding e r L l,
          ← turningRow_loopWeight, shapePairing_turningRow_turningRow hO.2
            (NeumannZagier.sideFlux_loopWeight_mem (L l)) hw, neg_eq_zero]
        refine sum_eq_zero fun t _ => sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
        by_cases ha : T.cuspAt t a = c l
        · have hne' : c l ≠ c k := hc.ne fun e => hi (congrArg r e)
          rw [sideFlux_onCusp, onCusp, if_neg (ha ▸ hne'), mul_zero]
        · rw [loopWeight_eq_zero (hL l) ha, zero_mul]
      · refine mul_eq_zero_of_right _ ?_
        rw [show X i = _ from gluingMatrix_of_notMem e r L (not_exists.1 hl),
          shapePairing_edgeCount_turningRow _ hw]
  have hrel : ∑ f : {f // f ∈ keptEdges e r},
      v (e.symm f.1) • T.edgeEquationRow (fun _ => 1) f.1 = 0 := by
    rw [Finset.sum_coe_sort (keptEdges e r) fun f => v (e.symm f) • T.edgeEquationRow
        (fun _ => 1) f,
      keptEdges, sum_map]
    funext t
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply]
    have hX : ∀ i ∈ univ \ univ.map r, v i • T.edgeEquationRow (fun _ => 1) (e i) t =
        (v i * (X i t 0 - X i t 1), v i * (X i t 2 - X i t 1)) := fun i hi => by
      have hi' : ∀ k, r k ≠ i := fun k hk => by simp [← hk] at hi
      rw [show X i = _ from gluingMatrix_of_notMem e r L hi']
      rfl
    rw [sum_congr rfl hX, sum_subset (subset_univ _) fun i _ hi => ?_]
    · exact Prod.ext ((Prod.fst_sum ..).trans (hA' t)) ((Prod.snd_sum ..).trans (hB' t))
    · obtain ⟨k, rfl⟩ : ∃ k, r k = i := by simpa using hi
      simp [hr]
  funext i
  by_cases hi : ∃ k, r k = i
  · obtain ⟨k, rfl⟩ := hi
    exact hr k
  · have h := Fintype.linearIndependent_iff.1 hkept (fun f => v (e.symm f.1)) hrel
      ⟨e i, mem_map_of_mem _ (by simpa using hi)⟩
    simpa using h

open Classical in
/-- **The matrix of the one-loop invariant is regular at positively oriented shapes**, for loops of
non-zero class on different cusps and independent kept edge rows. -/
theorem det_gluingMatrix_ne_zero [Fintype ι] (hO : T.IsOrientedIdeal) {c : ι → T.Cusp}
    (hc : Function.Injective c) (hL : ∀ k i, T.cuspAt ((L k).step i).1 (((L k).step i).2 0) = c k)
    (hess : ∀ k, loopClass (L k) ≠ 0)
    (hkept : LinearIndependent ℤ fun f : {f // f ∈ keptEdges e r} =>
      T.edgeEquationRow (fun _ => 1) f.1)
    {z : T.Tet → ℂ} (hz : ∀ t, 0 < (z t).im) :
    ((T.gluingMatrix e r L 2 - T.gluingMatrix e r L 1).map (Int.cast : ℤ → ℂ) *
          diagonal (fun t => (z t)⁻¹) +
        (T.gluingMatrix e r L 0 - T.gluingMatrix e r L 1).map (Int.cast : ℤ → ℂ) *
          diagonal (fun t => 1 - 1 / z t)).det ≠ 0 :=
  det_ne_zero_of_im_pos _ _ (gluingMatrix_mul_transpose_comm e r L hO hc hL)
    (eq_zero_of_vecMul_gluingMatrix e r L hO hc hL hess hkept) z hz

/-- With one cusp all edge rows but one are independent. -/
theorem linearIndependent_keptEdges_of_isOneCusped [Fintype ι] [Nonempty ι] (hT : T.IsOneCusped) :
    LinearIndependent ℤ fun f : {f // f ∈ keptEdges e r} =>
      T.edgeEquationRow (fun _ => 1) f.1 := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg f => ?_
  let k : T.Edge → ℤ := fun x => if hx : x ∈ keptEdges e r then g ⟨x, hx⟩ else 0
  have hk : k ∈ T.redundantWeights := by
    refine (T.sum_smul_edgeEquationRow_eq_zero_iff (fun _ => 1) k).1 ?_
    rw [← sum_subset (subset_univ (keptEdges e r)) fun x _ hx => by simp [k, hx],
      ← Finset.sum_coe_sort]
    simpa [k] using hg
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h := NeumannZagier.redundantWeights_eq_const
    (NeumannZagier.subsingleton_vertexClass hT) hk f.1 (e (r i))
  have hi : e (r i) ∉ keptEdges e r := by simp [keptEdges]
  simpa [k, hi] using h

end SpineCalculus.OneLoop

end
