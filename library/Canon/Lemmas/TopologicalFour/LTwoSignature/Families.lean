/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Local
import Canon.Lemmas.TopologicalFour.LTwoSignature.MatrixSignature
import Canon.Lemmas.TopologicalFour.LTwoSignature.PolyTorsionFree
import Canon.Lemmas.TopologicalFour.LTwoSignature.SignatureExtension

/-!
# Signatures of forms of finite rank

A hermitian pairing of some classes with values in `ℂ[Γ]` has rank at most `N` if any `N + 1`
classes have linearly dependent rows. Over a group with Følner sets whose group algebra has no
zero divisors such a pairing has a stable `L²`-signature: a maximal independent family has the
signature of every longer one. If the rank is at most `2 r` and there are `r` independent isotropic
classes, the signature is zero.

## Main results

* `TopologicalFour.LTwo.exists_stable_isL2Signature`.
* `TopologicalFour.LTwo.stable_isL2Signature_zero_of_isotropic`.
-/

noncomputable section

namespace TopologicalFour.LTwo

variable {Γ : Type} [Group Γ] {α : Type*} {B : α → α → MonoidAlgebra ℂ Γ}

/-- The rows of the classes in the family are linearly independent on the left. -/
def RowsIndependent (B : α → α → MonoidAlgebra ℂ Γ) {m : ℕ} (x : Fin m → α) : Prop :=
  ∀ c : Fin m → MonoidAlgebra ℂ Γ, (∀ z, ∑ i, c i * B (x i) z = 0) → c = 0

/-- An independent family of a pairing of bounded rank extends to a maximal one. -/
theorem exists_maximal_extension {N : ℕ} (hN : ∀ x : Fin (N + 1) → α, ¬RowsIndependent B x)
    {m : ℕ} (hm : m ≤ N) (x : Fin m → α) (hx : RowsIndependent B x) :
    ∃ (k : ℕ) (h : m ≤ k) (y : Fin k → α), k ≤ N ∧ RowsIndependent B y ∧
      (∀ i, y (Fin.castLE h i) = x i) ∧
      ∀ z, ¬RowsIndependent B (Fin.snoc y z : Fin (k + 1) → α) := by
  induction hd : N - m generalizing m with
  | zero =>
    obtain rfl : m = N := by omega
    exact ⟨m, le_rfl, x, le_rfl, hx, fun i => rfl, fun z => hN _⟩
  | succ d ih =>
    by_cases h : ∃ z, RowsIndependent B (Fin.snoc x z : Fin (m + 1) → α)
    · obtain ⟨z, hz⟩ := h
      obtain ⟨k, hk, y, hkN, hy, hyx, hmax⟩ := ih (by omega) _ hz (by omega)
      refine ⟨k, (Nat.le_succ m).trans hk, y, hkN, hy, fun i => ?_, hmax⟩
      exact (hyx i.castSucc).trans (Fin.snoc_castSucc _ _ _)
    · exact ⟨m, le_rfl, x, hm, hx, fun i => rfl, not_exists.1 h⟩

/-- Every row is, up to a nonzero factor, a combination of those of a maximal independent
family. -/
theorem exists_mul_eq_sum {k : ℕ} {y : Fin k → α} (hy : RowsIndependent B y) {z : α}
    (hz : ¬RowsIndependent B (Fin.snoc y z : Fin (k + 1) → α)) :
    ∃ r ≠ 0, ∃ d : Fin k → MonoidAlgebra ℂ Γ, ∀ w, r * B z w = ∑ i, d i * B (y i) w := by
  simp only [RowsIndependent, not_forall] at hz
  obtain ⟨c, hc, hc0⟩ := hz
  have hc' : ∀ w, ∑ i : Fin k, c i.castSucc * B (y i) w + c (Fin.last k) * B z w = 0 := fun w => by
    have := hc w
    rwa [Fin.sum_univ_castSucc, Fin.snoc_last, Finset.sum_congr rfl fun i _ => by
      rw [Fin.snoc_castSucc]] at this
  refine ⟨c (Fin.last k), fun h => hc0 (funext (Fin.lastCases h fun i => ?_)),
    fun i => -c i.castSucc, fun w => ?_⟩
  · refine congrFun (hy (fun i => c i.castSucc) fun w => ?_) i
    have := hc' w
    rwa [h, zero_mul, add_zero] at this
  · rw [eq_neg_of_add_eq_zero_right (hc' w)]
    simp [Finset.sum_neg_distrib]

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

/-- A maximal independent family has the signature of every longer family. -/
theorem isL2Signature_append (hΓ : HasFolnerSets Γ)
    (hB : ∀ x y, B x y = GroupRing.adjointElement (B y x)) {k : ℕ} {y : Fin k → α}
    (hy : RowsIndependent B y)
    (hmax : ∀ z, ¬RowsIndependent B (Fin.snoc y z : Fin (k + 1) → α)) {s : ℝ}
    (hs : GroupRing.IsL2Signature (fun i j => B (y i) (y j)) s) {l : ℕ} (ψ : Fin l → α) :
    GroupRing.IsL2Signature
      (fun i j => B (Fin.append y ψ i) (Fin.append y ψ j)) s := by
  choose r hr d hd using fun j => exists_mul_eq_sum hy (hmax (ψ j))
  refine isL2Signature_of_spanning hΓ (fun i j => hB _ _) r
    (fun j b hb => (mul_eq_zero.1 hb).resolve_right (hr j)) d (fun j m => ?_) ?_
  · simp only [Fin.append_right, Fin.append_left]
    exact hd j _
  · simpa only [Fin.append_left] using hs

/-- A hermitian pairing of finite rank has a stable `L²`-signature. -/
theorem exists_stable_isL2Signature (hΓ : HasFolnerSets Γ)
    (hB : ∀ x y, B x y = GroupRing.adjointElement (B y x)) {N : ℕ}
    (hN : ∀ x : Fin (N + 1) → α, ¬RowsIndependent B x) :
    ∃ (k : ℕ) (y : Fin k → α) (s : ℝ), ∀ (l : ℕ) (ψ : Fin l → α),
      GroupRing.IsL2Signature (fun i j => B (Fin.append y ψ i) (Fin.append y ψ j)) s := by
  obtain ⟨k, -, y, -, hy, -, hmax⟩ :=
    exists_maximal_extension hN (Nat.zero_le N) (Fin.elim0) fun c _ => funext fun i => i.elim0
  obtain ⟨s, hs⟩ := exists_isL2Signature (A := fun i j => B (y i) (y j)) fun i j => hB _ _
  exact ⟨k, y, s, fun l ψ => isL2Signature_append hΓ hB hy hmax hs ψ⟩

/-- A hermitian pairing of rank at most `2 r` with `r` independent isotropic classes has stable
`L²`-signature zero. -/
theorem stable_isL2Signature_zero_of_isotropic (hΓ : HasFolnerSets Γ)
    (hB : ∀ x y, B x y = GroupRing.adjointElement (B y x)) {r : ℕ}
    (hrank : ∀ x : Fin (2 * r + 1) → α, ¬RowsIndependent B x)
    (L : Fin r → α) (hL : RowsIndependent B L) (hiso : ∀ i j, B (L i) (L j) = 0) :
    ∃ (k : ℕ) (y : Fin k → α), ∀ (l : ℕ) (ψ : Fin l → α),
      GroupRing.IsL2Signature (fun i j => B (Fin.append y ψ i) (Fin.append y ψ j)) 0 := by
  classical
  obtain ⟨k, hrk, y, hk, hy, hyL, hmax⟩ := exists_maximal_extension hrank (by omega) L hL
  set G : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) := fun i j => B (y i) (y j)
  -- the rows stay independent on the family itself
  have hG : ∀ c, Matrix.vecMul c G = 0 → c = 0 := fun c hc => hy c fun z => by
    obtain ⟨a, ha, d, hd⟩ := exists_mul_eq_sum hy (hmax z)
    refine (mul_eq_zero.1 (?_ : (∑ i, c i * B (y i) z) * GroupRing.adjointElement a = 0))
      |>.resolve_right fun h0 => ha ?_
    · let := groupStarRing Γ
      have hstar : ∀ x : MonoidAlgebra ℂ Γ, star x = GroupRing.adjointElement x := fun _ => rfl
      have h1 : ∀ i, B (y i) z * GroupRing.adjointElement a =
          ∑ m, G i m * GroupRing.adjointElement (d m) := fun i => by
        have h2 := congrArg star (hd (y i))
        rw [star_mul, star_sum] at h2
        simp only [hstar, ← hB] at h2
        refine h2.trans (Finset.sum_congr rfl fun m _ => ?_)
        rw [← hstar, star_mul, hstar, hstar, ← hB]
      simp only [Finset.sum_mul, mul_assoc, h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [show ∑ i, c i * G i m = 0 from congrFun hc m, zero_mul]
    · let := groupStarRing Γ
      exact star_eq_zero.1 (show star a = 0 from h0)
  -- so an isotropic half leaves no room for more
  have hk2 : k = 2 * r := by
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := exists_vecMul_eq_zero hΓ (ι := Fin r) (κ := Fin (k - r))
      (by simp; omega) fun i j => G (Fin.castLE hrk i) ⟨r + j, by have := j.2; omega⟩
    refine hx ?_
    let c : Fin k → MonoidAlgebra ℂ Γ := fun i => if h : (i : ℕ) < r then x ⟨i, h⟩ else 0
    have hc : c = 0 := hG c <| funext fun m => by
      have hsum : Matrix.vecMul c G m = ∑ i : Fin r, x i * G (Fin.castLE hrk i) m := by
        simp only [Matrix.vecMul, dotProduct]
        refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hrk)))
          fun i _ hi => ?_).symm.trans ?_
        · simp only [c]
          rw [dif_neg fun h => hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩), zero_mul]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [c]
      rw [hsum, Pi.zero_apply]
      by_cases hm : (m : ℕ) < r
      · refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : y m = L ⟨m, hm⟩ := hyL ⟨m, hm⟩
        simp [G, hyL, h1, hiso]
      · have hmr : (m : ℕ) - r < k - r := by omega
        have h2 := congrFun hx0 ⟨(m : ℕ) - r, hmr⟩
        have h3 : (⟨r + ((m : ℕ) - r), by omega⟩ : Fin k) = m :=
          Fin.ext (show r + ((m : ℕ) - r) = m by omega)
        simpa [Matrix.vecMul, dotProduct, h3] using h2
    funext i
    simpa [c] using congrFun hc (Fin.castLE hrk i)
  refine ⟨k, y, fun l ψ => isL2Signature_append hΓ hB hy hmax ?_ ψ⟩
  refine isL2Signature_zero_of_vanishes_on_half (fun i j => hB _ _)
    (s := Finset.univ.map (Fin.castLEEmb hrk)) ?_ (by simp [hk2])
    (regularOperator_injective hΓ G hG)
  intro i hi j hj
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
  simp [hyL, hiso]

end TopologicalFour.LTwo

end
