/-
The pairing of a cusp loop with the chain of translations.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.ChainPairing
import Canon.Lemmas.SpineCalculus.OneLoop.EdgeChains

/-!
# Loops against translations

The chain of translations at a cusp has twice the side vectors as flux, so it is a cycle, and a
loop pairs with it to twice the translation of the loop if it runs on that cusp and to zero
otherwise.

## Main results

* `SpineCalculus.OneLoop.VertexLift.cornerBoundary_translationChain`: it is a cycle.
* `SpineCalculus.OneLoop.VertexLift.chainPairing_loopCrossings_translationChain`: the pairing.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The sum of the determinants, shifted to the first side of each wedge. -/
theorem sum_wedgeDet_eq {R : Type*} [CommRing R] (g g' : T.Tet → Fin 4 → Fin 4 → R) :
    ∑ s : T.Wedge, wedgeDet g g' s = ∑ s : T.Wedge, g s.1 (s.2.1 0) (s.2.1 1) *
      (g' s.1 (s.2.1 0) (s.2.1 2) - g' s.1 (s.2.1 0) (s.2.1 3)) := by
  simp only [wedgeDet, sum_sub_distrib, mul_sub]
  congr 1
  · exact Fintype.sum_equiv turnWedge _ _ fun s => by simp [turnWedge, Perm.mul_apply]
  · exact Fintype.sum_equiv (turnWedge.trans turnWedge) _ _ fun s => by
      simp [turnWedge, Perm.mul_apply]

open Classical in
/-- One side picks one wedge. -/
theorem sum_wedge_ite_side {R : Type*} [CommRing R] (t : T.Tet) (π : Perm (Fin 4))
    (hπ : Perm.sign π = 1) (F : T.Wedge → R) :
    ∑ s : T.Wedge, (if (s.1, s.2.1 0, s.2.1 1) = (t, π 0, π 1) then 1 else 0) * F s =
      F (t, ⟨π, hπ⟩) := by
  rw [Finset.sum_eq_single (t, ⟨π, hπ⟩)]
  · simp
  · intro s _ hs
    rw [if_neg, zero_mul]
    intro he
    simp only [Prod.mk.injEq] at he
    exact hs (Prod.ext he.1 (Subtype.ext
      (eq_of_sign_eq_one _ _ s.2.2 hπ he.2.1 he.2.2)))
  · simp

/-- The steps of a loop stay on one cusp. -/
theorem cuspAt_step (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    T.cuspAt (L.step i).1 ((L.step i).2 0) = T.cuspAt (L.step 0).1 ((L.step 0).2 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have e : (L.step (j.castSucc + 1)).1 = (T.neighbourSide (L.step j.castSucc).1
        ((L.step j.castSucc).2 3)).1 := (congrArg Prod.fst (L.tet_step_succ j.castSucc))
    rw [← ih, show j.succ = j.castSucc + 1 from (Fin.coeSucc_eq_succ).symm, e,
      L.vertex_step_succ, T.cuspAt_neighbourSide
        ((L.step j.castSucc).2.injective.ne (by decide : (0 : Fin 4) ≠ 3))]

namespace VertexLift

variable (V : VertexLift T)

/-- A side vector sees only the vertices of one tetrahedron. -/
theorem translationTerm_support (s : T.Wedge) {x : FaceCorner T}
    (hx : cornerCusp x ≠ T.cuspAt s.1 (s.2.1 0)) : V.translationTerm s x = 0 := by
  classical
  simp only [translationTerm, Pi.smul_apply, crossOut_apply, sideDelta, Prod.mk.injEq]
  rw [if_neg fun e => hx (by rw [e.1, e.2.1]; rfl),
    if_neg fun e => hx (by rw [e.1, e.2.1]; exact (cuspAt_perm x.2).symm)]
  simp

/-- The chain of translations at a cusp lies there. -/
theorem translationChain_eq_zero_of_cusp {k : T.Cusp} {x : FaceCorner T}
    (hx : cornerCusp x ≠ k) : V.translationChain k x = 0 := by
  classical
  rw [translationChain, Finset.sum_apply]
  exact sum_eq_zero fun s hs => V.translationTerm_support s (by
    rw [(mem_filter.1 hs).2]; exact hx)

open Classical in
/-- **The flux of the translations** is twice the side vectors. -/
theorem chainFlux_translationChain (h : T.IsOrientedIdeal) (k : T.Cusp) (t : T.Tet)
    (π : Perm (Fin 4)) (hπ : Perm.sign π = 1) :
    chainFlux (V.translationChain k) t (π 0) (π 1) =
      if T.cuspAt t (π 0) = k then 2 * sideVec (V.vec t (π 0)) (V.vec t (π 3)) (V.vec t (π 2))
      else 0 := by
  let coef : T.Wedge → ℂ := fun s => if T.cuspAt s.1 (s.2.1 0) = k then
    sideVec (V.vec s.1 (s.2.1 0)) (V.vec s.1 (s.2.1 1)) (V.vec s.1 (s.2.1 3)) else 0
  have sw : swap (1 : Fin 4) 3 0 = 0 ∧ swap (1 : Fin 4) 3 1 = 3 ∧ swap (1 : Fin 4) 3 2 = 2 ∧
      swap (1 : Fin 4) 3 3 = 1 := by decide
  let τ : T.Wedge → T.Wedge := fun s => ((T.neighbourSide s.1 (s.2.1 2)).1,
    ⟨T.gluingPerm s.1 (s.2.1 2) * s.2.1 * swap 1 3, by
      rw [Perm.sign_mul, Perm.sign_mul, s.2.2, h.sign_gluingPerm, Perm.sign_swap (by decide)]
      rfl⟩)
  have hτ : Function.Involutive τ := fun s => by
    have e2 : (τ s).2.1 2 = (T.neighbourSide s.1 (s.2.1 2)).2 := by
      simp [τ, Perm.mul_apply, sw, T.gluingPerm_apply_self]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (T.neighbourSide (τ s).1 ((τ s).2.1 2)).1 = s.1
      rw [e2]; exact congrArg Prod.fst (T.neighbourSide_neighbourSide _ _)
    · show T.gluingPerm (τ s).1 ((τ s).2.1 2) * (τ s).2.1 * swap 1 3 = s.2.1
      rw [e2, show (τ s).1 = (T.neighbourSide s.1 (s.2.1 2)).1 from rfl,
        T.gluingPerm_neighbourSide, ← Perm.inv_def]
      simp only [τ, mul_assoc, inv_mul_cancel_left]
      rw [show swap (1 : Fin 4) 3 * swap 1 3 = 1 by decide, mul_one]
  have hcoef : ∀ s, coef (τ s) = -coef s := fun s => by
    have d := fun i j (hij : i ≠ j) => s.2.1.injective.ne hij
    simp only [coef, τ, Perm.mul_apply, sw, T.cuspAt_neighbourSide (d 0 2 (by decide))]
    split_ifs
    · rw [V.sideVec_neighbour (d 0 2 (by decide)) (d 3 2 (by decide)) (d 1 2 (by decide)),
        sideVec_swap]
    · simp
  have hside : ∀ s, chainFlux (crossOut T ℂ s.1 (s.2.1 2) (s.2.1 0)) t (π 0) (π 1) =
      (if (t, π 0, π 1) = (s.1, s.2.1 0, s.2.1 2) then 1 else 0) -
        if (t, π 0, π 1) = ((τ s).1, (τ s).2.1 0, (τ s).2.1 2) then 1 else 0 := fun s => by
    rw [chainFlux_crossOut (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 2))]
    simp [τ, Perm.mul_apply, sw, T.gluingPerm_apply_self]
  let w : T.Wedge := (t, ⟨π * turnCycle * turnCycle, by
    rw [Perm.sign_mul, Perm.sign_mul, hπ]; decide⟩)
  have hw : ∀ s : T.Wedge, (t, π 0, π 1) = (s.1, s.2.1 0, s.2.1 2) ↔ s = w := fun s => by
    have hex : ∀ (π σ : Perm (Fin 4)), Perm.sign π = 1 → Perm.sign σ = 1 → π 0 = σ 0 →
        π 1 = σ 2 → σ 1 = π 3 := by decide +kernel
    refine ⟨fun he => ?_, fun he => by subst he; simp [w, Perm.mul_apply]⟩
    simp only [Prod.mk.injEq] at he
    refine Prod.ext he.1.symm (Subtype.ext (eq_of_sign_eq_one _ _ s.2.2 w.2.2 ?_ ?_))
    · simp [w, Perm.mul_apply, he.2.1]
    · simp [w, Perm.mul_apply, hex π s.2.1 hπ s.2.2 he.2.1 he.2.2]
  have e : V.translationChain k =
      ∑ s, coef s • crossOut T ℂ s.1 (s.2.1 2) (s.2.1 0) := by
    rw [translationChain, Finset.sum_filter]
    exact sum_congr rfl fun s _ => by simp [coef, translationTerm, ite_smul]
  rw [e]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hside, mul_sub,
    sum_sub_distrib]
  rw [show ∑ s, coef s * (if (t, π 0, π 1) = ((τ s).1, (τ s).2.1 0, (τ s).2.1 2) then 1 else 0) =
      ∑ s, -coef s * (if (t, π 0, π 1) = (s.1, s.2.1 0, s.2.1 2) then 1 else 0) from
    Fintype.sum_equiv (Function.Involutive.toPerm τ hτ) _ _ fun s => by
      simp [hcoef]]
  simp only [hw, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, coef, w,
    Perm.mul_apply, turnCycle_zero, turnCycle_one, turnCycle_two, turnCycle_three]
  split_ifs <;> ring

open Classical in
/-- The fluxes of the translations through all three sides at a vertex. -/
theorem chainFlux_translationChain_three (h : T.IsOrientedIdeal) (k : T.Cusp) (t : T.Tet)
    (π : Perm (Fin 4)) (hπ : Perm.sign π = 1) :
    (chainFlux (V.translationChain k) t (π 0) (π 2) =
      if T.cuspAt t (π 0) = k then 2 * sideVec (V.vec t (π 0)) (V.vec t (π 1)) (V.vec t (π 3))
      else 0) ∧
    (chainFlux (V.translationChain k) t (π 0) (π 3) =
      if T.cuspAt t (π 0) = k then 2 * sideVec (V.vec t (π 0)) (V.vec t (π 2)) (V.vec t (π 1))
      else 0) := by
  have hc : Perm.sign turnCycle = 1 := by decide
  constructor
  · simpa [Perm.mul_apply] using V.chainFlux_translationChain h k t (π * turnCycle)
      (by simp [hπ, hc])
  · simpa [Perm.mul_apply] using V.chainFlux_translationChain h k t (π * turnCycle * turnCycle)
      (by simp [hπ, hc])

/-- **The translations at a cusp are a cycle.** -/
theorem cornerBoundary_translationChain (h : T.IsOrientedIdeal) (k : T.Cusp) :
    cornerBoundary T ℂ (V.translationChain k) = 0 := by
  classical
  funext ⟨t, a⟩
  obtain ⟨c, hc⟩ := exists_ne a
  obtain ⟨π, hπ, rfl, -⟩ := exists_even_ordering a c hc.symm
  rw [← neg_inj, ← sum_chainFlux, ← Equiv.sum_comp π, Fin.sum_univ_four, chainFlux_self,
    V.chainFlux_translationChain h k t π hπ, (V.chainFlux_translationChain_three h k t π hπ).1,
    (V.chainFlux_translationChain_three h k t π hπ).2, Pi.zero_apply, neg_zero, zero_add]
  split_ifs
  · have d := fun i (hi : (0 : Fin 4) ≠ i) => V.brk_ne_zero t _ _ (π.injective.ne hi)
    have e := sideVec_add (d 1 (by decide)) (d 3 (by decide)) (d 2 (by decide))
    rw [sideVec_swap (V.vec t (π 0)) (V.vec t (π 1)) (V.vec t (π 2))]
    linear_combination 2 * e
  · simp

open Classical in
/-- **The pairing of a loop with the translations**: twice the translation along its steps on that
cusp. -/
theorem chainPairing_loopCrossings_translationChain (h : T.IsOrientedIdeal) (L : T.CuspLoop)
    (k : T.Cusp) :
    chainPairing (loopCrossings T ℂ L) (V.translationChain k) =
      if T.cuspAt (L.step 0).1 ((L.step 0).2 0) = k then 2 * V.translation L else 0 := by
  have hflux : chainFlux (loopCrossings T ℂ L) = fun t a b => ∑ i,
      ((if (t, a, b) = exitSide L i then (1 : ℂ) else 0) -
        if (t, a, b) = entrySide L i then 1 else 0) := by
    funext t a b
    rw [← intCast_loopCrossings, ← intCast_chainFlux, chainFlux_loopCrossings, loopFlux,
      Int.cast_sum]
    exact sum_congr rfl fun i _ => by simp [apply_ite (Int.cast : ℤ → ℂ), eq_comm]
  set g' := chainFlux (V.translationChain k) with hg'
  let D : T.Wedge → ℂ := fun s => g' s.1 (s.2.1 0) (s.2.1 2) - g' s.1 (s.2.1 0) (s.2.1 3)
  rw [chainPairing_apply, sum_wedgeDet_eq, hflux]
  simp only [sum_mul, sub_mul]
  rw [sum_comm]
  have hturn : Perm.sign turnCycle = 1 := by decide
  have sw13 : swap (1 : Fin 4) 3 0 = 0 ∧ swap (1 : Fin 4) 3 1 = 3 ∧ swap (1 : Fin 4) 3 2 = 2 ∧
      swap (1 : Fin 4) 3 3 = 1 := by decide
  have sw12 : swap (1 : Fin 4) 2 0 = 0 ∧ swap (1 : Fin 4) 2 1 = 2 ∧ swap (1 : Fin 4) 2 2 = 1 ∧
      swap (1 : Fin 4) 2 3 = 3 := by decide
  have hstep : ∀ i, ∑ s : T.Wedge,
      ((if (s.1, s.2.1 0, s.2.1 1) = exitSide L i then (1 : ℂ) else 0) * D s -
        (if (s.1, s.2.1 0, s.2.1 1) = entrySide L i then 1 else 0) * D s) =
      if T.cuspAt (L.step 0).1 ((L.step 0).2 0) = k then 6 * sideVec
        (V.vec (L.step i).1 ((L.step i).2 0)) (V.vec (L.step i).1 ((L.step i).2 3))
        (V.vec (L.step i).1 ((L.step i).2 2)) else 0 := by
    intro i
    rw [← cuspAt_step L i, sum_sub_distrib]
    simp only [exitSide, entrySide]
    set t := (L.step i).1
    set π := (L.step i).2
    have hb := fun j (hj : (0 : Fin 4) ≠ j) => V.brk_ne_zero t _ _ (π.injective.ne hj)
    have hadd := sideVec_add (hb 3 (by decide)) (hb 1 (by decide)) (hb 2 (by decide))
    rcases Int.units_eq_one_or (Perm.sign π) with hs | hs
    · have h1 := sum_wedge_ite_side t (π * turnCycle * turnCycle) (by simp [hs, hturn]) D
      have h2 := sum_wedge_ite_side t (π * turnCycle) (by simp [hs, hturn]) D
      simp only [Perm.mul_apply, turnCycle_zero, turnCycle_one, turnCycle_two] at h1 h2
      refine Eq.trans (congrArg₂ (· - ·) (Eq.trans (sum_congr rfl fun s _ => by congr) h1)
        (Eq.trans (sum_congr rfl fun s _ => by congr) h2)) ?_
      simp only [D, Perm.mul_apply, turnCycle_zero, turnCycle_two, turnCycle_three, turnCycle_one,
        hg', V.chainFlux_translationChain h k t π hs,
        (V.chainFlux_translationChain_three h k t π hs).1,
        (V.chainFlux_translationChain_three h k t π hs).2]
      split_ifs
      · rw [sideVec_swap (V.vec t (π 0)) (V.vec t (π 1)) (V.vec t (π 2)),
          sideVec_swap (V.vec t (π 0)) (V.vec t (π 3)) (V.vec t (π 1))]
        linear_combination 2 * hadd
      · simp
    · have h1 := sum_wedge_ite_side t (π * swap 1 3)
        (by rw [Perm.sign_mul, hs, Perm.sign_swap (by decide)]; rfl) D
      have h2 := sum_wedge_ite_side t (π * swap 1 2)
        (by rw [Perm.sign_mul, hs, Perm.sign_swap (by decide)]; rfl) D
      simp only [Perm.mul_apply, sw13, sw12] at h1 h2
      refine Eq.trans (congrArg₂ (· - ·) (Eq.trans (sum_congr rfl fun s _ => by congr) h1)
        (Eq.trans (sum_congr rfl fun s _ => by congr) h2)) ?_
      have hπ' : Perm.sign (π * swap 2 3) = 1 := by
        rw [Perm.sign_mul, hs, Perm.sign_swap (by decide)]; rfl
      have sw : swap (2 : Fin 4) 3 0 = 0 ∧ swap (2 : Fin 4) 3 1 = 1 ∧ swap (2 : Fin 4) 3 2 = 3 ∧
          swap (2 : Fin 4) 3 3 = 2 := by decide
      have f1 := V.chainFlux_translationChain h k t (π * swap 2 3) hπ'
      obtain ⟨f2, f3⟩ := V.chainFlux_translationChain_three h k t (π * swap 2 3) hπ'
      simp only [Perm.mul_apply, sw] at f1 f2 f3
      simp only [D, Perm.mul_apply, sw13, sw12, hg', f1, f2, f3]
      split_ifs
      · rw [sideVec_swap (V.vec t (π 0)) (V.vec t (π 3)) (V.vec t (π 2))]
        linear_combination 2 * hadd
      · simp
  rw [sum_congr rfl fun i _ => hstep i]
  split_ifs
  · rw [translation, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · simp

end VertexLift

end SpineCalculus.OneLoop

end
