/-
Surjectivity of the twisted cap product on a nerve, with coefficients in a ring.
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

* `TopManifold.EquivariantHomology.exists_tupleCocycle_extend`: the twisted cocycle.
-/

open Finsupp Matrix TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open FarTopology.Rho.Duality FarTopology.Rank
open FarTopology.Rho (ratTwist ratTwist_add ratTwist_sub ratTwist_mul)

noncomputable section

namespace TopManifold.EquivariantHomology

variable {X : Type} [MetricSpace X] {ε ρ : ℝ} {N : Nerve X ε} {m : ℕ} {Γ : Type} [Group Γ]
  {c : X → X → Γ} {S : Type} [Ring S] (ι : MonoidAlgebra ℂ Γ →+* S)

/-- The twist of a rational matrix, over the ring `S`. -/
def extendTwist (c : X → X → Γ) (A : Matrix (Idx N m) (Idx N m) ℚ) :
    Matrix (Idx N m) (Idx N m) S :=
  (ratTwist c (idxPos N m) A).map ι

/-- Twisting is additive. -/
theorem extendTwist_add (A B : Matrix (Idx N m) (Idx N m) ℚ) :
    extendTwist ι c (A + B) = extendTwist ι c A + extendTwist ι c B := by
  rw [extendTwist, ratTwist_add, Matrix.map_add _ (map_add ι)]
  rfl

/-- Twisting respects differences. -/
theorem extendTwist_sub (A B : Matrix (Idx N m) (Idx N m) ℚ) :
    extendTwist ι c (A - B) = extendTwist ι c A - extendTwist ι c B :=
  eq_sub_of_add_eq (by rw [← extendTwist_add, sub_add_cancel])

/-- The twist of a product of local matrices. -/
theorem extendTwist_mul (hc : IsLocalCocycle ρ c) {A B : Matrix (Idx N m) (Idx N m) ℚ} {r s : ℝ}
    (hA : IsLocal (idxPos N m) (idxPos N m) r A) (hB : IsLocal (idxPos N m) (idxPos N m) s B)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hρ : r + s ≤ ρ) :
    extendTwist ι c (A * B) = extendTwist ι c A * extendTwist ι c B := by
  rw [extendTwist, ratTwist_mul hc hA hB hr hs hρ, Matrix.map_mul]
  rfl

/-- The twist on a vector in one degree. -/
theorem extendTwist_mulVec_single (A : Matrix (Idx N m) (Idx N m) ℚ) (q : Fin (m + 2))
    (u : N.Tuple q → S) (i : Idx N m) :
    (extendTwist ι c A *ᵥ fun j =>
        Pi.single (M := fun l : Fin (m + 2) => N.Tuple l → S) q u j.1 j.2) i =
      ∑ w, ι (MonoidAlgebra.single (c (idxPos N m i) (N.tuplePos w)) ((A i ⟨q, w⟩ : ℚ) : ℂ)) *
        u w := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single q (fun l _ hl => Finset.sum_eq_zero fun w _ => by
    simp [Pi.single_eq_of_ne hl]) (by simp)]
  simp [extendTwist, ratTwist, twist, idxPos]

/-- **Surjectivity on the nerve.** -/
theorem exists_tupleCocycle_extend (hε : 0 ≤ ε) (hc : IsLocalCocycle ρ c) {p q : ℕ}
    (hm : m = p + 1 + q) {r : ℝ} (hr : 0 ≤ r) (hρ : r + 5 * ε ≤ ρ)
    {Q χ H E : Matrix (Idx N m) (Idx N m) ℚ} (hQ : IsLocal (idxPos N m) (idxPos N m) (5 * ε) Q)
    (hχ : IsLocal (idxPos N m) (idxPos N m) r χ) (hH : IsLocal (idxPos N m) (idxPos N m) r H)
    (hdeg : ∀ i j, χ i j ≠ 0 → (i.1 : ℕ) + j.1 = m)
    (hdχ : coboundary N m * χ = χ * (coboundary N m)ᵀ)
    (hinv : Q * χ - (roundTrip N m)ᵀ =
      (coboundary N m)ᵀ * H + H * (coboundary N m)ᵀ + E)
    (hE : ∀ i j, (j.1 : ℕ) ≠ m + 1 → E i j = 0) {Y : N.Tuple (p + 1) → S}
    (hY : ∀ v : N.Tuple p, ∑ w, ι (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
      ((opBlock (N.tupleBdry p) w v : ℚ) : ℂ)) * Y w = 0) :
    ∃ (u : N.Tuple q → S) (G : N.Tuple (p + 2) → S),
      (∀ v : N.Tuple (q + 1), ∑ w, ι (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
        ((opBlock (N.tupleBdry q) v w : ℚ) : ℂ)) * u w = 0) ∧ ∀ v : N.Tuple (p + 1),
        ∑ w, ι (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
            ((Q ⟨⟨p + 1, by omega⟩, v⟩ ⟨⟨q, by omega⟩, w⟩ : ℚ) : ℂ)) * u w =
          ∑ w, ι (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
              ((opBlock (N.toTuples (p + 1) ∘ₗ N.ofTuples (p + 1)) w v : ℚ) : ℂ)) * Y w +
            ∑ x, ι (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos x))
              ((opBlock (N.tupleBdry (p + 1)) x v : ℚ) : ℂ)) * G x := by
  classical
  set d := coboundary N m with hd
  let kp₀ : Fin (m + 2) := ⟨p, by omega⟩
  let kp : Fin (m + 2) := ⟨p + 1, by omega⟩
  let kp' : Fin (m + 2) := ⟨p + 2, by omega⟩
  let kq : Fin (m + 2) := ⟨q, by omega⟩
  let kq' : Fin (m + 2) := ⟨q + 1, by omega⟩
  set U : Idx N m → S := fun j =>
    Pi.single (M := fun l : Fin (m + 2) => N.Tuple l → S) kp Y j.1 j.2 with hU
  have hd' : IsLocal (idxPos N m) (idxPos N m) ε d := isLocal_coboundary N m
  have hdT : IsLocal (idxPos N m) (idxPos N m) ε dᵀ := isLocal_transpose hd'
  have hdU : extendTwist ι c dᵀ *ᵥ U = 0 := by
    funext ⟨k, v⟩
    rw [hU, extendTwist_mulVec_single]
    by_cases hk : (k : ℕ) = p
    · obtain rfl : k = kp₀ := Fin.ext hk
      refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (hY v)
      simp [hd, coboundary, assemble, upFam, idxPos, kp₀, kp]
    · refine Finset.sum_eq_zero fun w _ => ?_
      have h0 : coboundary N m ⟨kp, w⟩ ⟨k, v⟩ = 0 :=
        coboundary_apply_eq_zero (by show p + 1 ≠ k + 1; omega)
      simp [hd, h0]
  have hEU : extendTwist ι c E *ᵥ U = 0 := by
    funext i
    rw [hU, extendTwist_mulVec_single]
    exact Finset.sum_eq_zero fun w _ => by
      simp [hE i ⟨kp, w⟩ (by show p + 1 ≠ m + 1; omega)]
  set W := extendTwist ι c χ *ᵥ U with hW
  have hW0 : ∀ (k : Fin (m + 2)) (v : N.Tuple k), (k : ℕ) ≠ q → W ⟨k, v⟩ = 0 := fun k v hk => by
    rw [hW, hU, extendTwist_mulVec_single]
    refine Finset.sum_eq_zero fun w _ => ?_
    have h0 : χ ⟨k, v⟩ ⟨kp, w⟩ = 0 := by_contra fun h => hk (by
      have := hdeg _ _ h
      change (k : ℕ) + (p + 1) = m at this
      omega)
    simp [h0]
  have hdW : extendTwist ι c d *ᵥ W = 0 := by
    have h := congrArg (fun A => extendTwist ι c A *ᵥ U) hdχ
    simpa only [extendTwist_mul ι hc hd' hχ hε hr (by linarith),
      extendTwist_mul ι hc hχ hdT hr hε (by linarith), ← Matrix.mulVec_mulVec, hdU,
      Matrix.mulVec_zero] using h
  have hQW : extendTwist ι c Q *ᵥ W = extendTwist ι c (roundTrip N m)ᵀ *ᵥ U +
      extendTwist ι c dᵀ *ᵥ (extendTwist ι c H *ᵥ U) := by
    have h := congrArg (fun A => extendTwist ι c A *ᵥ U) hinv
    simp only [extendTwist_sub, extendTwist_add,
      extendTwist_mul ι hc hQ hχ (by positivity) hr (by linarith),
      extendTwist_mul ι hc hdT hH hε hr (by linarith),
      extendTwist_mul ι hc hH hdT hr hε (by linarith), Matrix.sub_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, hdU, hEU, Matrix.mulVec_zero, add_zero] at h
    rw [← h]
    abel
  refine ⟨fun w => W ⟨kq, w⟩, fun x => (extendTwist ι c H *ᵥ U) ⟨kp', x⟩, ?_, fun v => ?_⟩
  · intro w
    refine Eq.trans ?_ (congrFun hdW ⟨kq', w⟩)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single kq]
    · exact Finset.sum_congr rfl fun x _ => by
        simp [hd, extendTwist, ratTwist, twist, coboundary, assemble, upFam, idxPos, kq, kq']
    · intro k _ hk
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hW0 k x fun h => hk (Fin.ext h), mul_zero]
    · simp
  · have h := congrFun hQW ⟨kp, v⟩
    rw [Pi.add_apply] at h
    refine Eq.trans ?_ (h.trans (congrArg₂ (· + ·) ?_ ?_))
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single kq]
      · exact Finset.sum_congr rfl fun x _ => by simp [extendTwist, ratTwist, twist, idxPos, kq, kp]
      · intro k _ hk
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hW0 k x fun h => hk (Fin.ext h), mul_zero]
      · simp
    · rw [hU, extendTwist_mulVec_single]
      exact Finset.sum_congr rfl fun x _ => by
        simp [roundTrip, assemble, diagFam, idxPos, kp]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single kp']
      · exact Finset.sum_congr rfl fun x _ => by
          simp [hd, extendTwist, ratTwist, twist, coboundary, assemble, upFam, idxPos, kp, kp']
      · intro k _ hk
        refine Finset.sum_eq_zero fun x _ => ?_
        have hk' : (k : ℕ) ≠ p + 2 := fun h => hk (Fin.ext h)
        have h0 : coboundary N m ⟨k, x⟩ ⟨kp, v⟩ = 0 :=
          coboundary_apply_eq_zero (by show (k : ℕ) ≠ p + 1 + 1; omega)
        simp [hd, extendTwist, ratTwist, twist, h0]
      · simp

end TopManifold.EquivariantHomology

end
