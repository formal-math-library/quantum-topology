/-
A rational matrix which vanishes on a subspace of half the dimension.
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A criterion for a large isotropic subspace

Let `S` be a rational matrix with `J = S - Sᵀ` invertible, and let `N = J⁻¹ S`, so that
`S x' = Sᵀ x` for `x = N v` and `x' = N v - v`.  For a knot this relation says that the curves `x`
and `x'` on two neighbouring lifts of a Seifert surface bound a surface in the infinite cyclic
covering.  Let `P` be a subspace which contains `x` whenever it contains `x'`, and conversely, and
which contains its orthogonal `Y` for the form `J`.  If for each `y ∈ P` the number `x ⬝ᵥ J y` is
the jump at `0` of functionals which otherwise agree along the relation, a power of `N (N - 1)` maps
`P` to `Y`.  Then a largest `N`-invariant isotropic subspace that contains `Y` is its own
orthogonal, and `S` vanishes on it.

## Main results

* `MixedLemmas.HalfSolvable.exists_isotropic_of_pow_mem`: the subspace for a bilinear form with an
  endomorphism `N` whose adjoint is `1 - N`.
* `MixedLemmas.HalfSolvable.exists_isotropic_of_functionals`: the criterion for matrices.
-/

open Filter Module
open scoped Matrix

namespace MixedLemmas.HalfSolvable

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Let `N` be an endomorphism with adjoint `1 - N` for a nondegenerate form, and `Y` an invariant
isotropic subspace such that powers of `N (N - 1)` carry the vectors orthogonal to `Y` into `Y`.
Then there is an invariant isotropic subspace of at least half the dimension. -/
theorem exists_isotropic_of_pow_mem {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate)
    (hr : B.IsRefl) {N : End F V} (hN : ∀ x y, B (N x) y = B x (y - N y)) {Y : Submodule F V}
    (hY : Y ≤ B.orthogonal Y) (hNY : Y ≤ Y.comap N)
    (h : ∀ z ∈ B.orthogonal Y, ∃ n, ((N * (N - 1)) ^ n : End F V) z ∈ Y) :
    ∃ K : Submodule F V, K ≤ K.comap N ∧ K ≤ B.orthogonal K ∧ finrank F V ≤ 2 * finrank F K := by
  obtain ⟨K, hYK, ⟨hNK, hK⟩, hmax⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun K : Submodule F V => K ≤ K.comap N ∧ K ≤ B.orthogonal K) Y ⟨hNY, hY⟩
  have hNo : ∀ w ∈ B.orthogonal K, N w ∈ B.orthogonal K := fun w hw x hx => by
    have h1 : B (x - N x) w = 0 := hw _ (K.sub_mem hx (hNK hx))
    rw [map_sub, LinearMap.sub_apply, hN, map_sub] at h1
    simpa using h1
  -- `N` and `1 - N` are injective modulo `K`
  have key : ∀ M : End F V, Commute M N → (∀ x y, B (M x) y = B x (y - M y)) →
      (∀ x ∈ K, M x ∈ K) → ∀ w ∈ B.orthogonal K, M w ∈ K → w ∈ K := by
    intro M hMN hM hMK w hw hwK
    refine hmax (y := B.orthogonal K ⊓ K.comap M) ⟨fun x hx => ⟨hNo x hx.1, ?_⟩,
      fun y hy x hx => ?_⟩ (le_inf hK hMK) ⟨hw, hwK⟩
    · have h1 := hNK hx.2
      rwa [Submodule.mem_comap, ← End.mul_apply, ← hMN.eq] at h1
    · have h1 := hM x y
      rw [hy.1 _ hx.2, map_sub, hr _ _ (hx.1 _ hy.2), sub_zero] at h1
      exact h1.symm
  have hpow : ∀ n, ∀ z ∈ B.orthogonal K, ((N * (N - 1)) ^ n : End F V) z ∈ K → z ∈ K := by
    intro n
    induction n with
    | zero => exact fun z _ hz => hz
    | succ n ih =>
      intro z hz hzK
      have h1 := (B.orthogonal K).sub_mem (hNo z hz) hz
      rw [pow_succ] at hzK
      refine key (1 - N) ((Commute.one_left N).sub_left (Commute.refl N)) (fun x y => ?_)
        (fun x hx => K.sub_mem hx (hNK hx)) z hz ?_
      · simp [hN]
      · rw [← neg_sub, LinearMap.neg_apply, K.neg_mem_iff]
        exact key N (Commute.refl N) hN hNK _ h1 (ih _ (hNo _ h1) hzK)
  have h1 : B.orthogonal K ≤ K := fun z hz => by
    obtain ⟨n, hn⟩ := h z (B.orthogonal_le hYK hz)
    exact hpow n z hz (hYK hn)
  have h2 := Submodule.finrank_mono h1
  rw [LinearMap.BilinForm.finrank_orthogonal hB] at h2
  exact ⟨K, hNK, hK, by omega⟩

/-- If every vector of a subspace lies in almost all `Q i`, almost all `Q i` contain it. -/
theorem eventually_le_of_forall_mem {ι : Type*} {l : Filter ι} {P : Submodule F V}
    {Q : ι → Submodule F V} (h : ∀ x ∈ P, ∀ᶠ i in l, x ∈ Q i) : ∀ᶠ i in l, P ≤ Q i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian P
  filter_upwards [(eventually_all_finset s).2 fun x hx => h x (Submodule.subset_span hx)] with i hi
  exact Submodule.span_le.2 hi

/-- A subspace which contains its preimage under an endomorphism is invariant. -/
theorem le_comap_of_comap_le {N : End F V} {P : Submodule F V} (h : P.comap N ≤ P) :
    P ≤ P.comap N := by
  refine (Submodule.eq_of_le_of_finrank_le h ?_).ge
  have h1 := (P.mkQ ∘ₗ N).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← P.finrank_quotient_add_finrank] at h1
  have h2 := (LinearMap.range (P.mkQ ∘ₗ N)).finrank_le
  omega

/-- Let `φ k` be functionals of which only finitely many are nonzero at a given vector, with
`φ k (N x) = φ (k - 1) (N x - x)` for `k ≠ 0`.  On the image of a high power of `N (N - 1)` this
holds for `k = 0` too, since both sides vanish. -/
theorem eventually_apply_pow_eq {N : End F V} {φ : ℤ → Dual F V}
    (hfin : ∀ x, {k | φ k x ≠ 0}.Finite)
    (h : ∀ k ≠ 0, ∀ x, φ k (N x) = φ (k - 1) ((N - 1) x)) :
    ∀ᶠ n in atTop, ∀ x, φ 0 (N (((N * (N - 1)) ^ n : End F V) x)) =
      φ (-1) ((N - 1) (((N * (N - 1)) ^ n : End F V) x)) := by
  have h0 : ∀ᶠ k in cofinite, (⊤ : Submodule F V) ≤ LinearMap.ker (φ k) :=
    eventually_le_of_forall_mem fun x _ => by simpa [Filter.eventually_cofinite] using hfin x
  have hc : Commute N (N - 1) := (Commute.refl N).sub_right (Commute.one_right N)
  have h1 : ∀ (n : ℕ) x, φ 0 (((N - 1) ^ n : End F V) x) = φ n ((N ^ n : End F V) x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ, End.mul_apply, ih, pow_succ', End.mul_apply, h _ (by positivity),
        ← End.mul_apply, ← End.mul_apply, (hc.pow_left n).eq]
      simp
  have h2 : ∀ (n : ℕ) x, φ (-1) ((N ^ n : End F V) x) =
      φ (-1 - n) (((N - 1) ^ n : End F V) x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ, End.mul_apply, ih, pow_succ', End.mul_apply, ← End.mul_apply,
        ← (hc.pow_right n).eq, End.mul_apply, h _ (by omega)]
      congr 2
      push_cast
      ring
  have h3 := Nat.cast_injective.tendsto_cofinite.eventually h0
  have h4 := (show Function.Injective fun n : ℕ => (-1 - n : ℤ) from fun a b hab => by
    simpa using hab).tendsto_cofinite.eventually h0
  rw [Nat.cofinite_eq_atTop] at h3 h4
  filter_upwards [h3, h4] with n hn hn' x
  rw [← End.mul_apply, ← End.mul_apply, hc.mul_pow, ← mul_assoc, ← mul_assoc, ← pow_succ',
    ← (hc.pow_left n).eq, (hc.pow_pow (n + 1) n).eq, mul_assoc, End.mul_apply, End.mul_apply, h1,
    h2]
  exact (hn trivial).trans (hn' trivial).symm

/-- **The criterion.**  Let `S` be a rational matrix with `J = S - Sᵀ` invertible and `P` a subspace
such that `x ∈ P` if and only if `x' ∈ P` whenever `S x' = Sᵀ x`, and which contains its orthogonal
for `J`.  If for each `y ∈ P` the number `x ⬝ᵥ J y` is the jump at `0` of functionals `φ k`, only
finitely many of them nonzero at each `x ∈ P`, which otherwise agree along the relation, then `S`
vanishes on a subspace of at least half the dimension. -/
theorem exists_isotropic_of_functionals {r : ℕ} {S : Matrix (Fin r) (Fin r) ℚ}
    (hS : (S - Sᵀ).det ≠ 0) {P : Submodule ℚ (Fin r → ℚ)}
    (hP : ∀ x x', S *ᵥ x' = Sᵀ *ᵥ x → (x ∈ P ↔ x' ∈ P))
    (hP' : ∀ v, (∀ x ∈ P, v ⬝ᵥ x = 0) → ∃ w ∈ P, (S - Sᵀ) *ᵥ w = v)
    (hφ : ∀ y ∈ P, ∃ φ : ℤ → Dual ℚ (Fin r → ℚ), (∀ x ∈ P, {k | φ k x ≠ 0}.Finite) ∧
      ∀ x ∈ P, ∀ x' ∈ P, S *ᵥ x' = Sᵀ *ᵥ x → ∀ k,
        φ k x - φ (k - 1) x' = if k = 0 then -(x ⬝ᵥ (S - Sᵀ) *ᵥ y) else 0) :
    ∃ K : Submodule ℚ (Fin r → ℚ), r ≤ 2 * finrank ℚ K ∧
      ∀ x ∈ K, ∀ y ∈ K, x ⬝ᵥ S *ᵥ y = 0 := by
  set J := S - Sᵀ with hJ
  let B := J.toBilin'
  have hBa : ∀ x y, B x y = x ⬝ᵥ J *ᵥ y := Matrix.toBilin'_apply' J
  have hB : B.Nondegenerate := (Matrix.nondegenerate_of_det_ne_zero hS).toBilin'
  have hr : ∀ x y, B x y = -B y x := fun x y => by
    rw [hBa, hBa, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hJ,
      Matrix.transpose_sub, Matrix.transpose_transpose, ← neg_sub, Matrix.neg_mulVec,
      dotProduct_neg]
  have hr' : B.IsRefl := fun x y h => by rw [hr, h, neg_zero]
  -- the endomorphism
  let N : End ℚ (Fin r → ℚ) := (J⁻¹ * S).mulVecLin
  have hJN : ∀ x, J *ᵥ N x = S *ᵥ x := fun x => by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hS)]
  have hN : ∀ x y, B (N x) y = B x (y - N y) := fun x y => by
    rw [hr, hBa, hBa, hJN, Matrix.mulVec_sub, hJN, hJ, Matrix.sub_mulVec, sub_sub_cancel_left,
      dotProduct_neg, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm x]
  have hpair : ∀ x, S *ᵥ (N - 1) x = Sᵀ *ᵥ N x := fun x => by
    have h1 := hJN x
    rw [hJ, Matrix.sub_mulVec] at h1
    rw [LinearMap.sub_apply, End.one_apply, Matrix.mulVec_sub, ← h1, sub_sub_cancel]
  have hPN : P ≤ P.comap N := le_comap_of_comap_le fun x hx => by
    simpa using P.sub_mem hx ((hP _ _ (hpair x)).1 hx)
  have hY : B.orthogonal P ≤ P := fun w hw => by
    obtain ⟨w', hw', h1⟩ := hP' (J *ᵥ w) fun x hx => by
      rw [dotProduct_comm, ← hBa]
      exact hw x hx
    rwa [← Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hS)) h1]
  have hNY : B.orthogonal P ≤ (B.orthogonal P).comap N := fun y hy x hx => by
    have h1 := hN x y
    rw [hy _ (hPN hx), map_sub, hy x hx, zero_sub, zero_eq_neg] at h1
    exact h1
  -- a power of `N (N - 1)` carries `P` into its orthogonal
  let ν : End ℚ P := N.restrict hPN
  have hν : ∀ n (x : P), P.subtype (((ν * (ν - 1)) ^ n : End ℚ P) x) =
      ((N * (N - 1)) ^ n : End ℚ (Fin r → ℚ)) x := fun n x => by
    rw [End.pow_apply, End.pow_apply]
    exact Function.Semiconj.iterate_right (f := P.subtype) (fun _ => rfl) n x
  obtain ⟨n, hn⟩ := (eventually_le_of_forall_mem (l := atTop) (P := P) (Q := fun n =>
      B.orthogonal (P.map (N * (N * (N - 1)) ^ n : End ℚ (Fin r → ℚ)))) fun y hy => by
    obtain ⟨φ, hfin, h1⟩ := hφ y hy
    have h2 : ∀ k (x : P), φ k (ν x) - φ (k - 1) ((ν - 1) x) = if k = 0 then -(B (ν x) y) else 0 :=
      fun k x => by
        rw [hBa]
        exact h1 _ (hPN x.2) _ (P.sub_mem (hPN x.2) x.2) (hpair x) k
    filter_upwards [eventually_apply_pow_eq (N := ν) (φ := fun k => φ k ∘ₗ P.subtype)
      (fun x => hfin x x.2) fun k hk x => sub_eq_zero.1 ((h2 k x).trans (if_neg hk))] with n hn
    rintro _ ⟨x, hx, rfl⟩
    have h3 : B (N (P.subtype _)) y = 0 :=
      neg_eq_zero.1 ((h2 0 _).symm.trans (sub_eq_zero.2 (hn ⟨x, hx⟩)))
    rwa [hν] at h3).exists
  obtain ⟨K, hK, hK', hK''⟩ := exists_isotropic_of_pow_mem hB hr' hN
    (hY.trans (B.le_orthogonal_orthogonal hr')) hNY fun z hz => ⟨n + 1, by
      rw [B.orthogonal_orthogonal hB hr'] at hz
      have h1 : (N * (N * (N - 1)) ^ n : End ℚ (Fin r → ℚ)) z ∈ B.orthogonal P := fun y hy =>
        hr' _ _ (hn hy _ ⟨z, hz, rfl⟩)
      simpa [pow_succ'] using (B.orthogonal P).sub_mem (hNY h1) h1⟩
  refine ⟨K, by simpa using hK'', fun x hx y hy => ?_⟩
  rw [← hJN, ← hBa]
  exact hK' (hK hy) x hx

end MixedLemmas.HalfSolvable
