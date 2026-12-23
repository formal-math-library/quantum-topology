/-
The twist of an inverse of the cup product matrix makes cocycles with boundary cap exact.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Duality.CupMatrix
import Canon.Lemmas.TopologicalTheories.Rho.Duality.RatTwist
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains

/-!
# Injectivity of the twisted cap product on a nerve

Let a local rational matrix `χ` from the dual complex of a nerve to the complex be a left inverse
of the cup product matrix of a chain, up to a local homotopy and an error in the top
degree.  Twisted by a pair cocycle these identities say: if the cup product with a twisted cocycle
of the nerve is a boundary in the dual complex, then the round trip of the cocycle
is a coboundary.

## Main results

* `FarTopology.Rank.exists_tupleCobdry_eq_roundTrip`: the injectivity.
-/

open Finsupp Matrix TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open FarTopology.Rho.Duality AlgebraicTopology
open FarTopology.Rho (ratTwist ratTwist_add ratTwist_sub ratTwist_mul)

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [MetricSpace X] {ε ρ : ℝ} {N : Nerve X ε} {m : ℕ} {Γ : Type} [Group Γ]
  {c : X → X → Γ}

/-- A twisted matrix applied to a vector of one degree. -/
theorem ratTwist_mulVec_single (A : Matrix (Idx N m) (Idx N m) ℚ) (q : Fin (m + 2))
    (u : N.Tuple q → MonoidAlgebra ℂ Γ) (i : Idx N m) :
    (ratTwist c (idxPos N m) A *ᵥ fun j =>
        Pi.single (M := fun l : Fin (m + 2) => N.Tuple l → MonoidAlgebra ℂ Γ) q u j.1 j.2) i =
      ∑ w, MonoidAlgebra.single (c (idxPos N m i) (N.tuplePos w)) ((A i ⟨q, w⟩ : ℚ) : ℂ) * u w := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single q (fun l _ hl => Finset.sum_eq_zero fun w _ => by
    simp [Pi.single_eq_of_ne hl]) (by simp)]
  simp [ratTwist, twist, idxPos]

omit Γ c in
/-- The coboundary of a nerve raises the degree by one. -/
theorem coboundary_apply_eq_zero {i j : Idx N m} (h : (i.1 : ℕ) ≠ j.1 + 1) :
    coboundary N m i j = 0 := by
  simp [coboundary, assemble, upFam_of_ne _ h]

/-- The twisted coboundary of the nerve through the matrix of the boundary. -/
theorem tupleCobdry_apply {k : ℕ} (φ : N.Tuple k → MonoidAlgebra ℂ Γ) (w : N.Tuple (k + 1)) :
    N.tupleCobdry (groupAlgebraAct Γ) c φ w =
      ∑ x, MonoidAlgebra.single (c (N.tuplePos w) (N.tuplePos x))
        ((opBlock (N.tupleBdry k) w x : ℚ) : ℂ) * φ x := by
  rw [Nerve.tupleCobdry, pullback_eq_twist_mulVec c _ _ fun g r => rfl]
  simp [Matrix.mulVec, dotProduct, twist, opBlock]

/-- **Injectivity on the nerve.** -/
theorem exists_tupleCobdry_eq_roundTrip (hε : 0 ≤ ε) (hc : IsLocalCocycle ρ c) {p q : ℕ}
    (hm : m = p + q + 1) (z : singularChain X m) {r : ℝ} (hr : 0 ≤ r) (hρ : r + 5 * ε ≤ ρ)
    {χ H E : Matrix (Idx N m) (Idx N m) ℚ}
    (hχ : IsLocal (idxPos N m) (idxPos N m) r χ) (hH : IsLocal (idxPos N m) (idxPos N m) r H)
    (hdχ : coboundary N m * χ = χ * (coboundary N m)ᵀ)
    (hinv : χ * cupMatrix N z - roundTrip N m = coboundary N m * H + H * coboundary N m + E)
    (hE : ∀ i j, (j.1 : ℕ) ≠ m + 1 → E i j = 0)
    {u : N.Tuple (q + 1) → MonoidAlgebra ℂ Γ} (hu : N.tupleCobdry (groupAlgebraAct Γ) c u = 0)
    (C : N.Tuple (p + 1) → MonoidAlgebra ℂ Γ)
    (hcap : ∀ v : N.Tuple p,
      ∑ w, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
          ((cupBlock N (smallCycle N z) (N.toTuples p) (N.toTuples (q + 1)) v w : ℚ) : ℂ) * u w =
        ∑ x, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos x))
          ((opBlock (N.tupleBdry p) x v : ℚ) : ℂ) * C x) :
    ∃ F : N.Tuple q → MonoidAlgebra ℂ Γ, N.tupleCobdry (groupAlgebraAct Γ) c F =
      pullback (groupAlgebraAct Γ) c N.tuplePos N.tuplePos
        (N.toTuples (q + 1) ∘ₗ N.ofTuples (q + 1)) u := by
  classical
  set d := coboundary N m with hd
  let kp : Fin (m + 2) := ⟨p, by omega⟩
  let kq : Fin (m + 2) := ⟨q, by omega⟩
  let kp' : Fin (m + 2) := ⟨p + 1, by omega⟩
  let kq' : Fin (m + 2) := ⟨q + 1, by omega⟩
  let kq'' : Fin (m + 2) := ⟨q + 1 + 1, by omega⟩
  set U : Idx N m → MonoidAlgebra ℂ Γ := fun j =>
    Pi.single (M := fun l : Fin (m + 2) => N.Tuple l → MonoidAlgebra ℂ Γ) kq' u j.1 j.2 with hU
  set C' : Idx N m → MonoidAlgebra ℂ Γ := fun j =>
    Pi.single (M := fun l : Fin (m + 2) => N.Tuple l → MonoidAlgebra ℂ Γ) kp'
      (fun x => (cupSign p : ℂ) • C x) j.1 j.2 with hC'
  have hd' : IsLocal (idxPos N m) (idxPos N m) ε d := isLocal_coboundary N m
  have hdT : IsLocal (idxPos N m) (idxPos N m) ε dᵀ := fun i j h => by
    rw [dist_comm]; exact hd' j i h
  have hPU : ratTwist c (idxPos N m) (cupMatrix N z) *ᵥ U = ratTwist c (idxPos N m) dᵀ *ᵥ C' := by
    funext ⟨k, v⟩
    rw [hU, hC', ratTwist_mulVec_single, ratTwist_mulVec_single]
    by_cases hk : (k : ℕ) = p
    · obtain rfl : k = kp := Fin.ext hk
      simp only [mul_smul_comm, ← Finset.smul_sum]
      have e : ∀ x, dᵀ ⟨kp, v⟩ ⟨kp', x⟩ = opBlock (N.tupleBdry p) x v := fun x => by
        simp [hd, coboundary, assemble, upFam, kp, kp']
      simp only [e]
      erw [← hcap v, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul]
      simp [cupMatrix, assemble, cupFam, idxPos, kp, kq', hm, add_assoc]
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> intro w _
      · have h0 : coboundary N m ⟨kp', w⟩ ⟨k, v⟩ = 0 :=
          coboundary_apply_eq_zero (by show p + 1 ≠ k + 1; omega)
        simp [hd, h0]
      · have h0 : cupMatrix N z ⟨k, v⟩ ⟨kq', w⟩ = 0 := by
          simp [cupMatrix, assemble, cupFam, kq', show (k : ℕ) + (q + 1) ≠ m by omega]
        simp [h0]
  have hdU : ratTwist c (idxPos N m) d *ᵥ U = 0 := by
    funext ⟨k, v⟩
    rw [hU, ratTwist_mulVec_single]
    by_cases hk : (k : ℕ) = q + 1 + 1
    · obtain rfl : k = kq'' := Fin.ext hk
      refine Eq.trans ?_ (congrFun hu v)
      rw [tupleCobdry_apply]
      exact Finset.sum_congr rfl fun w _ => by
        simp [hd, coboundary, assemble, upFam, idxPos, kq', kq'']
    · refine Finset.sum_eq_zero fun w _ => ?_
      have h0 : coboundary N m ⟨k, v⟩ ⟨kq', w⟩ = 0 := coboundary_apply_eq_zero hk
      simp [hd, h0]
  have hEU : ratTwist c (idxPos N m) E *ᵥ U = 0 := by
    funext i
    rw [hU, ratTwist_mulVec_single]
    exact Finset.sum_eq_zero fun w _ => by
      simp [hE i ⟨kq', w⟩ (by show q + 1 ≠ m + 1; omega)]
  have htU : ratTwist c (idxPos N m) (roundTrip N m) *ᵥ U =
      ratTwist c (idxPos N m) d *ᵥ
        (ratTwist c (idxPos N m) χ *ᵥ C' - ratTwist c (idxPos N m) H *ᵥ U) := by
    have h1 := congrArg (fun A => ratTwist c (idxPos N m) A *ᵥ U) hinv
    have h2 := congrArg (fun A => ratTwist c (idxPos N m) A *ᵥ C') hdχ
    simp only [ratTwist_sub, ratTwist_add,
      ratTwist_mul hc hχ (isLocal_cupMatrix N z) hr (by positivity) hρ,
      ratTwist_mul hc hd' hH hε hr (by linarith), ratTwist_mul hc hH hd' hr hε (by linarith),
      ratTwist_mul hc hd' hχ hε hr (by linarith), ratTwist_mul hc hχ hdT hr hε (by linarith),
      Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hPU, hdU, hEU,
      Matrix.mulVec_zero, add_zero] at h1 h2
    rw [Matrix.mulVec_sub, h2, ← h1]
    abel
  refine ⟨fun x => (ratTwist c (idxPos N m) χ *ᵥ C' - ratTwist c (idxPos N m) H *ᵥ U) ⟨kq, x⟩, ?_⟩
  set G := ratTwist c (idxPos N m) χ *ᵥ C' - ratTwist c (idxPos N m) H *ᵥ U
  funext w
  have h := congrFun htU ⟨kq', w⟩
  rw [hU, ratTwist_mulVec_single] at h
  rw [pullback_eq_twist_mulVec c _ _ fun g r => rfl, tupleCobdry_apply]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single kq]
    · exact Finset.sum_congr rfl fun x _ => by
        simp [hd, ratTwist, twist, coboundary, assemble, upFam, idxPos, kq, kq']
    · intro k _ hk
      refine Finset.sum_eq_zero fun x _ => ?_
      have hk' : (k : ℕ) ≠ q := fun h => hk (Fin.ext h)
      have h0 : coboundary N m ⟨kq', w⟩ ⟨k, x⟩ = 0 :=
        coboundary_apply_eq_zero (by show q + 1 ≠ k + 1; omega)
      simp [hd, ratTwist, twist, h0]
    · simp
  · simp [Matrix.mulVec, dotProduct, twist, roundTrip, assemble, diagFam, opBlock, idxPos, kq']

end FarTopology.Rank

end
