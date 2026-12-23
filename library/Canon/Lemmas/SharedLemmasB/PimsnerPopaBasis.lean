import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.TowerVertical

/-!
# Dual bases in a Jones tower and Pimsner–Popa bases

In a Jones tower `T 0 ⊆ T 1 ⊆ ⋯` with Jones projections `e`, dual bases of a level over the
level below are given by the relation `∑ k, a k * e (i + 1) * b k = 1`
(`Subfactor.Tower.IsBasisPairAt`). For factors `N ⊆ M` of type II₁ a Pimsner–Popa basis is given
by the expansion `x = ∑ k, b k * E (star (b k) * x)` (`Subfactor.IsPimsnerPopaBasis`). The two
agree: a family is a Pimsner–Popa basis exactly when it and its adjoints are dual bases.

## Main results

* `SharedLemmasB.isBasisPairAt_iff_forall_sum_eq`: the relation with the Jones projection is the
  expansion of every element of the upper level.
* `SharedLemmasB.isBasisPairAt_iff_isPimsnerPopaBasis`: the agreement with Pimsner–Popa bases.
-/

open Subfactor Subfactor.Tower

namespace SharedLemmasB

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- Families `a`, `b` in `T (i + 1)` are dual bases over `T i` exactly when every element `x` of
`T (i + 1)` is `∑ k, a k * E (b k * x)`, for the conditional expectation `E` of `T (i + 1)` onto
`T i` that preserves the trace. -/
theorem isBasisPairAt_iff_forall_sum_eq (h : IsAlgebraicJonesTower T e tr) {i n : ℕ}
    {a b : Fin n → B} :
    IsBasisPairAt T e i a b ↔ (∀ k, a k ∈ T (i + 1)) ∧ (∀ k, b k ∈ T (i + 1)) ∧
      ∀ x ∈ T (i + 1), ∑ k, a k * cexp T tr i (b k * x) = x := by
  refine ⟨fun hab => ⟨hab.1, hab.2.1, fun x hx => hab.sum_mul_cexp h hx⟩,
    fun ⟨ha, hb, hab⟩ => ⟨ha, hb, ?_⟩⟩
  have key : ∀ z ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (i + 1), ∃ y ∈ T (i + 1), z = x * e (i + 1) * y},
      (∑ k, a k * e (i + 1) * b k) * z = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      have h1 : ∀ k, a k * e (i + 1) * b k * (x * e (i + 1) * y) =
          a k * cexp T tr i (b k * x) * (e (i + 1) * y) := fun k => by
        calc a k * e (i + 1) * b k * (x * e (i + 1) * y)
            = a k * (e (i + 1) * (b k * x) * e (i + 1)) * y := by simp only [mul_assoc]
          _ = a k * cexp T tr i (b k * x) * (e (i + 1) * y) := by
              rw [e_mul_mul_e_eq_cexp h (mul_mem (hb k) hx)]
              simp only [mul_assoc]
      rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ => h1 k, ← Finset.sum_mul, hab x hx,
        mul_assoc]
    | zero => rw [mul_zero]
    | add z w _ _ hz hw => rw [mul_add, hz, hw]
    | smul c z _ hz => rw [mul_smul_comm, hz]
  have h1 := key 1 (by rw [h.span_eq i]; exact one_mem (T (i + 2)))
  rwa [mul_one] at h1

/-- **Dual bases in a Jones tower are Pimsner–Popa bases.** Let the levels `T i ⊆ T (i + 1) ⊆ ⋯`
of a tower be the Jones tower of an inclusion `N ⊆ M` of factors of type II₁ of finite index, by
the isomorphism `ι` of `M` with `T (i + 1)` that carries `N` to `T i` and the trace `τ` of `M` to
`tr`, and let `E` be the conditional expectation of `M` onto `N` that preserves `τ`. A family `b`
in `M` is a Pimsner–Popa basis of `M` over `N` exactly when its image and the adjoints of its
image are dual bases of `T (i + 1)` over `T i`. -/
theorem isBasisPairAt_iff_isPimsnerPopaBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {i n : ℕ}
    (hT : IsJonesTower N M (fun j => T (i + j)) (fun j => if j = 0 then 0 else e (i + j)) tr)
    (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T (i + 1))
    (hN : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ T i ↔ (x : H →L[ℂ] H) ∈ N)
    (hτ : ∀ x : M.toStarSubalgebra, tr (ι x) = τ x)
    (hE : IsConditionalExpectation N M τ E) (b : Fin n → M.toStarSubalgebra) :
    IsBasisPairAt T e i (fun k => (ι (b k) : B)) (fun k => star (ι (b k) : B)) ↔
      IsPimsnerPopaBasis N M τ E fun k => (b k : H →L[ℂ] H) := by
  obtain ⟨-, ⟨hNM, hEN, -, -, -, hEmul, -⟩, hEτ⟩ := id hE
  have h := hT.isAlgebraic
  let F : M.toStarSubalgebra → M.toStarSubalgebra := fun x => ⟨E x, hNM (hEN x x.2)⟩
  have hF : ∀ x : M.toStarSubalgebra, cexp (fun j => T (i + j)) tr 0 (ι x) = ι (F x) := fun x => by
    refine cexp_eq h (ι x).2 ((hN (F x)).2 (hEN x x.2)) fun z hz => ?_
    obtain ⟨y, hy⟩ := ι.surjective ⟨z, h.mono 0 hz⟩
    have hyz : (ι y : B) = z := congrArg Subtype.val hy
    have hyN : (y : H →L[ℂ] H) ∈ N := (hN y).1 (by rwa [hyz])
    have h1 : ∀ w : M.toStarSubalgebra, tr ((ι w : B) * z) = τ (w * y) := fun w => by
      have h2 := hτ (w * y)
      rw [map_mul] at h2
      rw [← hyz]
      exact h2
    rw [h1, h1, ← hEτ _ (mul_mem x.2 y.2)]
    have h2 := hEmul 1 (one_mem N) x x.2 y hyN
    rw [one_mul, one_mul] at h2
    rw [h2]
  have hsum : ∀ x : M.toStarSubalgebra,
      ∑ k, (ι (b k) : B) * cexp (fun j => T (i + j)) tr 0 (star (ι (b k) : B) * ι x) =
        ι (∑ k, b k * F (star (b k) * x)) := fun x => by
    have h1 : ∀ k, star (ι (b k) : B) * ι x = ι (star (b k) * x) := fun k => by
      rw [map_mul, map_star]
      rfl
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1, hF, map_mul]
    rfl
  refine (isBasisPairAt_iff_forall_sum_eq h (i := 0)).trans ⟨?_, ?_⟩
  · rintro ⟨-, -, hx⟩
    refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hE, fun k => (b k).2, fun x hxM => ?_⟩
    have h1 := hx (ι ⟨x, hxM⟩) (ι ⟨x, hxM⟩).2
    rw [hsum] at h1
    have h2 := congrArg Subtype.val (ι.injective (Subtype.ext h1))
    rw [AddSubmonoidClass.coe_finsetSum] at h2
    exact h2
  · rintro ⟨-, -, -, -, -, -, hx⟩
    refine ⟨fun k => (ι (b k)).2, fun k => star_mem (ι (b k)).2, fun y hy => ?_⟩
    obtain ⟨x, hxy⟩ := ι.surjective ⟨y, hy⟩
    obtain rfl : (ι x : B) = y := congrArg Subtype.val hxy
    rw [hsum]
    congr 2
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hx x x.2

end SharedLemmasB
