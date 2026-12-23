import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplex
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Acyclic faces in three degrees

A complex of faces in three consecutive degrees is acyclic when no chain of the top degree is a
cycle, no function on the bottom degree vanishes on all boundaries, and the outer degrees have
together as many faces as the middle one. A function that satisfies along the steps of a closed
zigzag linear relations whose products differ vanishes along it.

## Main results

* `Canon.BasedChainComplex.isAcyclic_ofFaces_of_three_degrees`
* `Canon.eq_zero_of_zigzag`
-/

noncomputable section

open Finset Module Matrix

namespace Canon

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {F : Type*} [Field F]

/-- A complex of faces in degrees `n`, `n + 1`, `n + 2` with no cycle at the top, no cocycle at the
bottom and a vanishing alternating count is acyclic. -/
theorem BasedChainComplex.isAcyclic_ofFaces_of_three_degrees {a : σ → σ → F}
    (ha : IsSquareZero deg a) (n : ℕ) (hdeg : ∀ s, n ≤ deg s ∧ deg s ≤ n + 2)
    (htop : ∀ x : σ → F, (∀ s, x s ≠ 0 → deg s = n + 2) →
      (∀ r, deg r = n + 1 → ∑ s, a r s * x s = 0) → x = 0)
    (hbot : ∀ φ : σ → F, (∀ r, φ r ≠ 0 → deg r = n) →
      (∀ s, deg s = n + 1 → ∑ r, φ r * a r s = 0) → φ = 0)
    (hcount : ∑ s, (-1 : ℤ) ^ deg s = 0) :
    (ofFaces deg a ha).IsAcyclic := by
  classical
  set D := ofFaces deg a ha
  have hrk : ∀ i, (i < n ∨ n + 2 < i) → D.rank i = 0 := fun i hi =>
    Fintype.card_eq_zero_iff.2 ⟨fun s => by have := hdeg s.1; have := s.2; omega⟩
  have hbr : ∀ i, D.boundaryRank i = (D.differential i).rank := fun i => rfl
  -- a function on one degree as a function on all faces
  let ext : ∀ i, (Fin (Fintype.card {s // deg s = i}) → F) → σ → F := fun i y s =>
    if h : deg s = i then y ((faceEquiv deg i).symm ⟨s, h⟩) else 0
  have hsum : ∀ i (y : Fin (Fintype.card {s // deg s = i}) → F) (G : σ → F),
      ∑ s, ext i y s * G s = ∑ k, y k * G (faceEquiv deg i k) := fun i y G => by
    refine Eq.trans ?_ ((faceEquiv deg i).symm.sum_comp fun k => y k * G (faceEquiv deg i k))
    refine Eq.trans (sum_filter_of_ne (p := fun s => deg s = i) fun s _ h0 =>
      of_not_not fun hs => h0 (by simp [ext, hs])).symm ?_
    rw [Finset.sum_subtype (p := fun s => deg s = i) _ (fun s => by simp)]
    exact sum_congr rfl fun s _ => by simp [ext, s.2]
  have hval : ∀ i (y : Fin (Fintype.card {s // deg s = i}) → F) k,
      ext i y (faceEquiv deg i k).1 = y k := fun i y k => by
    simp [ext, (faceEquiv deg i k).2]
  have hsupp : ∀ i (y : Fin (Fintype.card {s // deg s = i}) → F) s,
      ext i y s ≠ 0 → deg s = i := fun i y s h =>
    of_not_not fun hs => h (dif_neg hs)
  have hinj : Function.Injective (D.differential (n + 1)).mulVec := by
    intro x x' hxx
    rw [← sub_eq_zero]
    set y := x - x'
    have hy : D.differential (n + 1) *ᵥ y = 0 := by rw [mulVec_sub, hxx, sub_self]
    have h0 := htop (ext (n + 2) y) (hsupp (n + 2) y) fun r hr => by
      refine (sum_congr rfl fun s _ => mul_comm (a r s) _).trans ((hsum (n + 2) y _).trans ?_)
      have h := congrFun hy ((faceEquiv deg (n + 1)).symm ⟨r, hr⟩)
      simp only [mulVec, dotProduct] at h
      refine Eq.trans (sum_congr rfl fun k _ => ?_) h
      exact (mul_comm _ _).trans (congrArg (a · _ * y k)
        (congrArg Subtype.val ((faceEquiv deg (n + 1)).apply_symm_apply ⟨r, hr⟩)).symm)
    funext k
    rw [← hval (n + 2) y k, h0, Pi.zero_apply, Pi.zero_apply]
  have hinj' : Function.Injective (D.differential n)ᵀ.mulVec := by
    intro x x' hxx
    rw [← sub_eq_zero]
    set y := x - x'
    have hy : (D.differential n)ᵀ *ᵥ y = 0 := by rw [mulVec_sub, hxx, sub_self]
    have h0 := hbot (ext n y) (hsupp n y) fun s hs => by
      refine (hsum n y _).trans ?_
      have h := congrFun hy ((faceEquiv deg (n + 1)).symm ⟨s, hs⟩)
      simp only [mulVec, dotProduct] at h
      refine Eq.trans (sum_congr rfl fun k _ => ?_) h
      exact (mul_comm _ _).trans (congrArg (a _ · * y k)
        (congrArg Subtype.val ((faceEquiv deg (n + 1)).apply_symm_apply ⟨s, hs⟩)).symm)
    funext k
    rw [← hval n y k, h0, Pi.zero_apply, Pi.zero_apply]
  have hfull : ∀ {l m : ℕ} (A : Matrix (Fin l) (Fin m) F), Function.Injective A.mulVec →
      A.rank = m := fun {l m} A hA => by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (by simpa [Matrix.coe_mulVecLin] using hA),
      finrank_fin_fun]
  have hB₁ : D.boundaryRank (n + 1) = D.rank (n + 2) := by rw [hbr]; exact hfull _ hinj
  have hB₀ : D.boundaryRank n = D.rank n := by
    rw [hbr, ← Matrix.rank_transpose]; exact hfull _ hinj'
  have hB : ∀ i, (i < n ∨ n + 1 < i) → D.boundaryRank i = 0 := fun i hi => by
    rw [hbr]
    rcases hi with hi | hi
    · exact Nat.le_zero.1 ((Matrix.rank_le_card_height _).trans_eq
        (by rw [Fintype.card_fin, hrk i (.inl hi)]))
    · exact Nat.le_zero.1 ((Matrix.rank_le_card_width _).trans_eq
        (by rw [Fintype.card_fin, hrk (i + 1) (.inr (by omega))]))
  have hprev : ∀ i, i ≤ n → D.prevRank i = 0 := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact hB i (.inl (by omega))
  have hχ : (D.rank n : ℤ) + D.rank (n + 2) = D.rank (n + 1) := by
    have h : ∑ s, (-1 : ℤ) ^ deg s =
        ∑ i ∈ ({n, n + 1, n + 2} : Finset ℕ), (-1 : ℤ) ^ i * D.rank i := by
      rw [← sum_fiberwise_of_maps_to (g := deg) (t := ({n, n + 1, n + 2} : Finset ℕ))
        fun s _ => by have := hdeg s; simp; omega]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, nsmul_eq_mul,
        mul_comm]
      congr 2
      exact (Fintype.card_subtype _).symm
    rw [hcount, sum_insert (by simp), sum_insert (by simp), sum_singleton] at h
    rw [show (-1 : ℤ) ^ (n + 2) = (-1) ^ n by rw [pow_add, neg_one_sq, mul_one],
      show (-1 : ℤ) ^ (n + 1) = -(-1) ^ n by rw [pow_succ, mul_neg_one]] at h
    rcases neg_one_pow_eq_or ℤ n with e | e <;> rw [e] at h <;> linarith
  intro i
  refine (finrank_zero_iff (R := F) (M := D.Homology i)).mp ?_
  have h := D.rank_eq i
  show D.betti i = 0
  rcases (by omega : i < n ∨ i = n ∨ i = n + 1 ∨ i = n + 2 ∨ n + 2 < i) with hi | rfl |
      rfl | rfl | hi
  · rw [hrk i (.inl hi)] at h; omega
  · rw [hB₀, hprev i le_rfl] at h; omega
  · rw [hB₁, show D.prevRank (n + 1) = D.boundaryRank n from rfl, hB₀] at h; omega
  · rw [hB _ (.inr (by omega)), show D.prevRank (n + 2) = D.boundaryRank (n + 1) from rfl, hB₁]
      at h
    omega
  · rw [hrk i (.inr hi)] at h; omega

/-- Linear relations along a closed zigzag `x 0 — y 1 — x 1 — y 2 — ⋯` with different products of
the two coefficients force all values to vanish. -/
theorem eq_zero_of_zigzag {k : ℕ} (hk : 0 < k) (x y : ℕ → F) (hx : Function.Periodic x k)
    (hy : Function.Periodic y k) (l r : ℕ → Fˣ) (hl : ∀ i < k, x i = l i * y i)
    (hr : ∀ i < k, x i = r i * y (i + 1))
    (hne : ∏ i ∈ range k, l i ≠ ∏ i ∈ range k, r i) :
    (∀ i, x i = 0) ∧ ∀ i, y i = 0 := by
  have key : ∀ j, j ≤ k → (∏ i ∈ range j, (r i : F)) * y j = (∏ i ∈ range j, (l i : F)) * y 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < k := hj
      rw [prod_range_succ, prod_range_succ, mul_assoc, ← hr j hj', hl j hj', ← mul_assoc,
        mul_comm _ (l j : F), mul_assoc, ih hj'.le]
      ring
  have hk' := key k le_rfl
  rw [show y k = y 0 by simpa using hy 0, ← sub_eq_zero, ← sub_mul, mul_eq_zero] at hk'
  have h0 : y 0 = 0 := hk'.resolve_left fun e => hne (Units.ext (by
    push_cast
    exact (sub_eq_zero.1 e).symm))
  have hy' : ∀ i, y i = 0 := fun i => by
    rw [← hy.map_mod_nat i]
    have := key (i % k) (Nat.mod_lt _ hk).le
    rw [h0, mul_zero, mul_eq_zero] at this
    exact this.resolve_left (prod_ne_zero_iff.2 fun j _ => (r j).ne_zero)
  refine ⟨fun i => ?_, hy'⟩
  rw [← hx.map_mod_nat i, hl _ (Nat.mod_lt _ hk), hy', mul_zero]

end Canon

end
