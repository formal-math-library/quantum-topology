/-
Surjectivity of the twisted cap product on the complex of a nerve.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Duality.NerveInjectivity
import Canon.Lemmas.TopologicalTheories.Rho.Duality.Homotopic

/-!
# Surjectivity of the twisted cap product on a nerve

Let a local rational matrix `χ` from the dual complex of a nerve to the complex be a right inverse
of the cup product matrix `Q` of a chain, up to a local homotopy and an error in the top degree.
Twisted by a pair cocycle these identities say that the round trip of a cycle of the dual complex
differs by a boundary from the cup product with a twisted cocycle of the nerve.

## Main results

* `TopManifold.EquivariantHomology.exists_tupleCocycle`: the twisted cocycle.
-/

open Finsupp Matrix TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open FarTopology.Rho.Duality FarTopology.Rank
open FarTopology.Rho (ratTwist ratTwist_add ratTwist_sub ratTwist_mul)

noncomputable section

namespace TopManifold.EquivariantHomology

variable {X : Type} [MetricSpace X] {ε ρ : ℝ} {N : Nerve X ε} {m : ℕ} {Γ : Type} [Group Γ]
  {c : X → X → Γ}

/-- **Surjectivity on the nerve.** -/
theorem exists_tupleCocycle (hε : 0 ≤ ε) (hc : IsLocalCocycle ρ c) {p q : ℕ}
    (hm : m = p + 1 + q) {r : ℝ} (hr : 0 ≤ r) (hρ : r + 5 * ε ≤ ρ)
    {Q χ H E : Matrix (Idx N m) (Idx N m) ℚ} (hQ : IsLocal (idxPos N m) (idxPos N m) (5 * ε) Q)
    (hχ : IsLocal (idxPos N m) (idxPos N m) r χ) (hH : IsLocal (idxPos N m) (idxPos N m) r H)
    (hdeg : ∀ i j, χ i j ≠ 0 → (i.1 : ℕ) + j.1 = m)
    (hdχ : coboundary N m * χ = χ * (coboundary N m)ᵀ)
    (hinv : Q * χ - (roundTrip N m)ᵀ =
      (coboundary N m)ᵀ * H + H * (coboundary N m)ᵀ + E)
    (hE : ∀ i j, (j.1 : ℕ) ≠ m + 1 → E i j = 0) {Y : N.Tuple (p + 1) → MonoidAlgebra ℂ Γ}
    (hY : ∀ v : N.Tuple p, ∑ w, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
      ((opBlock (N.tupleBdry p) w v : ℚ) : ℂ) * Y w = 0) :
    ∃ (u : N.Tuple q → MonoidAlgebra ℂ Γ) (G : N.Tuple (p + 2) → MonoidAlgebra ℂ Γ),
      N.tupleCobdry (groupAlgebraAct Γ) c u = 0 ∧ ∀ v : N.Tuple (p + 1),
        ∑ w, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
            ((Q ⟨⟨p + 1, by omega⟩, v⟩ ⟨⟨q, by omega⟩, w⟩ : ℚ) : ℂ) * u w =
          ∑ w, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
              ((opBlock (N.toTuples (p + 1) ∘ₗ N.ofTuples (p + 1)) w v : ℚ) : ℂ) * Y w +
            ∑ x, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos x))
              ((opBlock (N.tupleBdry (p + 1)) x v : ℚ) : ℂ) * G x := by
  classical
  set d := coboundary N m with hd
  let kp₀ : Fin (m + 2) := ⟨p, by omega⟩
  let kp : Fin (m + 2) := ⟨p + 1, by omega⟩
  let kp' : Fin (m + 2) := ⟨p + 2, by omega⟩
  let kq : Fin (m + 2) := ⟨q, by omega⟩
  let kq' : Fin (m + 2) := ⟨q + 1, by omega⟩
  set U : Idx N m → MonoidAlgebra ℂ Γ := fun j =>
    Pi.single (M := fun l : Fin (m + 2) => N.Tuple l → MonoidAlgebra ℂ Γ) kp Y j.1 j.2 with hU
  have hd' : IsLocal (idxPos N m) (idxPos N m) ε d := isLocal_coboundary N m
  have hdT : IsLocal (idxPos N m) (idxPos N m) ε dᵀ := isLocal_transpose hd'
  have hdU : ratTwist c (idxPos N m) dᵀ *ᵥ U = 0 := by
    funext ⟨k, v⟩
    rw [hU, ratTwist_mulVec_single]
    by_cases hk : (k : ℕ) = p
    · obtain rfl : k = kp₀ := Fin.ext hk
      refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (hY v)
      simp [hd, coboundary, assemble, upFam, idxPos, kp₀, kp]
    · refine Finset.sum_eq_zero fun w _ => ?_
      have h0 : coboundary N m ⟨kp, w⟩ ⟨k, v⟩ = 0 :=
        coboundary_apply_eq_zero (by show p + 1 ≠ k + 1; omega)
      simp [hd, h0]
  have hEU : ratTwist c (idxPos N m) E *ᵥ U = 0 := by
    funext i
    rw [hU, ratTwist_mulVec_single]
    exact Finset.sum_eq_zero fun w _ => by
      simp [hE i ⟨kp, w⟩ (by show p + 1 ≠ m + 1; omega)]
  set W := ratTwist c (idxPos N m) χ *ᵥ U with hW
  have hW0 : ∀ (k : Fin (m + 2)) (v : N.Tuple k), (k : ℕ) ≠ q → W ⟨k, v⟩ = 0 := fun k v hk => by
    rw [hW, hU, ratTwist_mulVec_single]
    refine Finset.sum_eq_zero fun w _ => ?_
    have h0 : χ ⟨k, v⟩ ⟨kp, w⟩ = 0 := by_contra fun h => hk (by
      have := hdeg _ _ h
      change (k : ℕ) + (p + 1) = m at this
      omega)
    simp [h0]
  have hdW : ratTwist c (idxPos N m) d *ᵥ W = 0 := by
    have h := congrArg (fun A => ratTwist c (idxPos N m) A *ᵥ U) hdχ
    simpa only [ratTwist_mul hc hd' hχ hε hr (by linarith),
      ratTwist_mul hc hχ hdT hr hε (by linarith), ← Matrix.mulVec_mulVec, hdU,
      Matrix.mulVec_zero] using h
  have hQW : ratTwist c (idxPos N m) Q *ᵥ W = ratTwist c (idxPos N m) (roundTrip N m)ᵀ *ᵥ U +
      ratTwist c (idxPos N m) dᵀ *ᵥ (ratTwist c (idxPos N m) H *ᵥ U) := by
    have h := congrArg (fun A => ratTwist c (idxPos N m) A *ᵥ U) hinv
    simp only [ratTwist_sub, ratTwist_add,
      ratTwist_mul hc hQ hχ (by positivity) hr (by linarith),
      ratTwist_mul hc hdT hH hε hr (by linarith), ratTwist_mul hc hH hdT hr hε (by linarith),
      Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hdU, hEU, Matrix.mulVec_zero,
      add_zero] at h
    rw [← h]
    abel
  refine ⟨fun w => W ⟨kq, w⟩, fun x => (ratTwist c (idxPos N m) H *ᵥ U) ⟨kp', x⟩, ?_, fun v => ?_⟩
  · funext w
    have h := congrFun hdW ⟨kq', w⟩
    rw [tupleCobdry_apply]
    refine Eq.trans ?_ h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single kq]
    · exact Finset.sum_congr rfl fun x _ => by
        simp [hd, ratTwist, twist, coboundary, assemble, upFam, idxPos, kq, kq']
    · intro k _ hk
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hW0 k x fun h => hk (Fin.ext h), mul_zero]
    · simp
  · have h := congrFun hQW ⟨kp, v⟩
    rw [Pi.add_apply] at h
    refine Eq.trans ?_ (h.trans (congrArg₂ (· + ·) ?_ ?_))
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single kq]
      · exact Finset.sum_congr rfl fun x _ => by simp [ratTwist, twist, idxPos, kq, kp]
      · intro k _ hk
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hW0 k x fun h => hk (Fin.ext h), mul_zero]
      · simp
    · rw [hU, ratTwist_mulVec_single]
      exact Finset.sum_congr rfl fun x _ => by
        simp [roundTrip, assemble, diagFam, idxPos, kp]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single kp']
      · exact Finset.sum_congr rfl fun x _ => by
          simp [hd, ratTwist, twist, coboundary, assemble, upFam, idxPos, kp, kp']
      · intro k _ hk
        refine Finset.sum_eq_zero fun x _ => ?_
        have hk' : (k : ℕ) ≠ p + 2 := fun h => hk (Fin.ext h)
        have h0 : coboundary N m ⟨k, x⟩ ⟨kp, v⟩ = 0 :=
          coboundary_apply_eq_zero (by show (k : ℕ) ≠ p + 1 + 1; omega)
        simp [hd, ratTwist, twist, h0]
      · simp

end TopManifold.EquivariantHomology

end
