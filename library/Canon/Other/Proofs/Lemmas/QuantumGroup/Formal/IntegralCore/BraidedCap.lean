import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Antipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.CapPairs

/-!
# Closing pairs of legs of the braided core by caps

A cap run from right to left multiplies the left leg by the antipode of the right one. On a
transmuted tensor the tails of the two legs cancel, and a power of the braided core on twice as
many legs goes into the plain one.

## Main definitions

* `Canon.FormalQuantumGroup.capValue`: the value on two homogeneous legs.

## Main results

* `Canon.FormalQuantumGroup.capPairs_braidedBasis`: the tails cancel.
* `Canon.FormalQuantumGroup.capPairs_mem_braidedCore`: the plain core receives the braided one.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w) {m : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- A product of operators that each multiply in their own leg on both sides, at `1`. -/
theorem prod_map_apply_one (f : Fin m → Module.End (PowerSeries ℂ) (RootPower D.a d m))
    (u v : Fin m → FormalQuantumGroup D.a d)
    (hf : ∀ i z, f i z = rootLeg D.a d i (u i) * (z * rootLeg D.a d i (v i))) :
    ∀ {L : List (Fin m)}, L.Nodup →
      (L.map f).prod 1 = (L.map fun i ↦ rootLeg D.a d i (u i * v i)).prod := by
  intro L hL
  induction L with
  | nil => simp
  | cons i L ih =>
    have hc : Commute (rootLeg D.a d i (v i))
        (L.map fun j ↦ rootLeg D.a d j (u j * v j)).prod := by
      refine Commute.list_prod_right _ _ fun z hz ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      have hij : i ≠ j := fun e ↦ (List.nodup_cons.1 hL).1 (e ▸ hj)
      have := commute_rootPlace (a := D.a) (d := d) (σ := singleLeg i) (τ := singleLeg j) hij
        (rootLeg D.a d 0 (v i)) (rootLeg D.a d 0 (u j * v j))
      rwa [rootPlace_rootLeg, rootPlace_rootLeg] at this
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [ih (List.nodup_cons.1 hL).2, hf, ← hc.eq, map_mul, mul_assoc]

variable {ι : Type*} (e : ι → FormalQuantumGroup D.a d) (wt : ι → I →₀ ℤ)

/-- The value of a cap on two homogeneous elements of the family: `e_J K_{wt L} S(e_L)`. -/
def capValue (J L : ι) : FormalQuantumGroup D.a d :=
  e J * K D.a d (wt L) * (antipodeHom h.symmetric (fun _ _ hij ↦ D.a_nonpos hij) (e L)).unop

/-- The left leg of the pair `a`. -/
def pairLeft (a : Fin m) : Fin (m * 2) := ⟨(a : ℕ) * 2 + 0, by omega⟩

/-- The right leg of the pair `a`. -/
def pairRight (a : Fin m) : Fin (m * 2) := ⟨(a : ℕ) * 2 + 1, by omega⟩

/-- On a transmuted tensor the tails cancel at each cap. -/
theorem capPairs_braidedBasis (J : Fin (m * 2) → ι) :
    capPairs h (braidedBasis e wt J) =
      legTensor D.a d m
        fun a ↦ rootLeg D.a d 0 (capValue h e wt (J (pairLeft a)) (J (pairRight a))) := by
  set act := legAction h (σ := fun i : Fin (m * 2) ↦ (⟨(i : ℕ) / 2, by omega⟩ : Fin m))
    (side := fun i ↦ decide ((i : ℕ) % 2 = 1)) (fun _ _ hij ↦ half_ne_or_parity_ne hij) with hact
  set t : Fin (m * 2) → I →₀ ℤ := fun i ↦ ∑ j ∈ Finset.Ioi i, wt (J j) with ht
  set x : Fin (m * 2) → FormalQuantumGroup D.a d := fun i ↦ e (J i) * K D.a d (t i) with hx
  set S := fun y ↦ (antipodeHom h.symmetric (fun _ _ hij ↦ D.a_nonpos hij) y).unop with hS
  have key : ∀ a z, (act (rootLeg D.a d (pairLeft a) (x (pairLeft a))) *
      act (rootLeg D.a d (pairRight a) (x (pairRight a)))) z =
        rootLeg D.a d a (x (pairLeft a)) * (z * rootLeg D.a d a (S (x (pairRight a)))) := by
    intro a z
    obtain ⟨u, hu⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) (x (pairRight a))
    rw [Module.End.mul_apply, ← hu, hact,
      legAction_rootLeg_left h _ (i := pairLeft a) (by simp [pairLeft])]
    erw [legAction_rootLeg_right h _ (i := pairRight a) (by simp [pairRight, Nat.add_mod]) u z]
    have hl : (⟨(pairLeft a : ℕ) / 2, by omega⟩ : Fin m) = a := Fin.ext (by simp [pairLeft])
    have hr : (⟨(pairRight a : ℕ) / 2, by omega⟩ : Fin m) = a :=
      Fin.ext (by simp [pairRight]; omega)
    rw [hl, hr]
    rfl
  have hpair : ∀ a : Fin m, x (pairLeft a) * S (x (pairRight a)) =
      capValue h e wt (J (pairLeft a)) (J (pairRight a)) := fun a ↦ by
    have htail : t (pairLeft a) = wt (J (pairRight a)) + t (pairRight a) := by
      rw [ht]
      simp only
      rw [← Finset.sum_insert (f := fun j ↦ wt (J j)) (a := pairRight a) (by simp)]
      refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, pairLeft, pairRight]
      omega
    simp only [hS, hx, map_mul, MulOpposite.unop_mul, antipodeHom_K, capValue]
    rw [htail, ← K_mul_K]
    simp only [mul_assoc]
    rw [← mul_assoc (K D.a d (t (pairRight a))) (K D.a d (-t (pairRight a))), K_mul_K,
      add_neg_cancel, K_zero_eq_one, one_mul]
  change act (braidedBasis e wt J) 1 = _
  rw [braidedBasis, transmutedTensor_apply, legTensor_apply, legTensor_apply, map_list_prod,
    List.map_ofFn,
    List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  have hop : ∀ (a : Fin m), (List.ofFn fun j : Fin 2 ↦ act (rootPlace D.a d
      (singleLeg (⟨(a : ℕ) * 2 + j, by omega⟩ : Fin (m * 2)))
      (rootLeg D.a d 0 (e (J ⟨(a : ℕ) * 2 + j, by omega⟩)) *
        weightTail D.a d (wt ∘ J) ⟨(a : ℕ) * 2 + j, by omega⟩))).prod =
      act (rootLeg D.a d (pairLeft a) (x (pairLeft a))) *
        act (rootLeg D.a d (pairRight a) (x (pairRight a))) := fun a ↦ by
    simp [List.ofFn_succ, weightTail, ← map_mul, rootPlace_rootLeg, pairLeft, pairRight, hx, ht]
  have := prod_map_apply_one
    (fun a ↦ act (rootLeg D.a d (pairLeft a) (x (pairLeft a))) *
      act (rootLeg D.a d (pairRight a) (x (pairRight a))))
    (fun a ↦ x (pairLeft a)) (fun a ↦ S (x (pairRight a))) key (List.nodup_finRange m)
  simp only [← List.ofFn_eq_map, hpair] at this
  simp only [Function.comp_def, rootPlace_rootLeg]
  refine Eq.trans ?_ this
  congr 3
  exact funext hop

variable {e wt} {s : ι → PowerSeries ℂ}

/-- The scaling factors of the pairs. -/
theorem prod_pairs (J : Fin (m * 2) → ι) :
    ∏ i, s (J i) = ∏ a, (s (J (pairLeft a)) * s (J (pairRight a))) := by
  rw [← List.prod_ofFn, List.ofFn_mul, List.prod_flatten, List.map_ofFn, ← List.prod_ofFn]
  simp [List.ofFn_succ, Function.comp_def, pairLeft, pairRight]

/-- The caps take the braided core on twice as many legs into the plain core, when the values on
two legs lie in both plain lattices. -/
theorem capPairs_mem_braidedCore
    (h1 : ∀ J L, rootLeg D.a d 0 (capValue h e wt J L) ∈
      weightSpan e (0 : ι → I →₀ ℤ) 0)
    (h2 : ∀ J L, (s J * s L) • rootLeg D.a d 0 (capValue h e wt J L) ∈
      weightLattice e (0 : ι → I →₀ ℤ) s 0)
    {x : RootPower D.a d (m * 2)} (hx : x ∈ braidedCore e wt s (m * 2)) :
    capPairs h x ∈ braidedCore e (0 : ι → I →₀ ℤ) s m := by
  refine map_mem_integralPart (capPairs h) (fun J ↦ ?_) (fun J ↦ ?_) hx <;>
    rw [capPairs_braidedBasis]
  · rw [← transmutedTensor_zero]
    exact transmutedTensor_mem_parameterSpan fun a ↦ h1 _ _
  · rw [← transmutedTensor_zero, prod_pairs, ← MultilinearMap.map_smul_univ]
    exact transmutedTensor_mem_dilatation fun a ↦ h2 _ _

end Canon.FormalQuantumGroup

end
