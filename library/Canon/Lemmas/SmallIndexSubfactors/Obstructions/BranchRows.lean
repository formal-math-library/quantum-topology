import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.Chain
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleOverlaps
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Block
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointInequality
import Canon.Lemmas.Subfactor.Gap.ChainTrace
import Canon.Lemmas.Subfactor.Gap.ChainWeight
import Canon.Lemmas.Subfactor.Gap.TpoAlgebra

/-!
# The rows of the square at a branch point

Let both principal graphs of a λ-lattice be chains up to depth `n - 1` with three simple branches
at depth `n`. In the square at the branch point the Wenzl corners of the branches of one graph are
orthogonal, and compressed to their sum the corners of the other graph and the projection `ν e n`
add up to one. So the overlaps are the squared moduli of three orthonormal rows of `ℂ⁴`.

## Main results

* `SmallIndexSubfactors.exists_overlap_vector`: the components of a minimal projection along
  orthogonal minimal projections that all meet a given one.
* `SmallIndexSubfactors.exists_rows_of_square`: the rows, in a trace algebra.
* `SmallIndexSubfactors.exists_rows_of_branches`: the rows at a branch point of a lattice.
-/

open LambdaLattice Subfactor.Gap GapArithmetic
open scoped ComplexConjugate

namespace SmallIndexSubfactors

section Algebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {B : StarSubalgebra ℂ A}

/-- Let minimal projections `r i` all meet a minimal projection `E` and one of them meet the
minimal projection `X`. Then `X` has components `ξ i` along the `r i`, measured against those of
`E`. -/
theorem exists_overlap_vector {ι : Type*} {r : ι → A} {E X : A}
    (hr : ∀ i, IsMinimalProjection B (r i)) (hE : IsMinimalProjection B E)
    (hX : IsMinimalProjection B X) {e : ι → ℝ} (he : ∀ i, 0 < e i)
    (hrE : ∀ i, r i * E * r i = (e i : ℂ) • r i) (hEr : ∀ i, E * r i * E = (e i : ℂ) • E)
    {i₀ : ι} {s : ℝ} (hs : 0 < s) (hXr : X * r i₀ * X = (s : ℂ) • X) :
    ∃ ξ : ι → ℂ, ∀ i k, r i * X * r k =
      (ξ i * conj (ξ k) / ((√(e i) * √(e k) : ℝ) : ℂ)) • (r i * E * r k) := by
  have hps := fun i => (hr i).2.1.isSelfAdjoint.star_eq
  have hk : ∀ i, (e i : ℂ) * e i₀ ≠ 0 := fun i =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (he i).ne') (Complex.ofReal_ne_zero.2 (he i₀).ne')
  have hzz : ∀ i, star (r i * E * r i₀) * (r i * E * r i₀) = ((e i : ℂ) * e i₀) • r i₀ := fun i =>
    star_mul_self_of_compress (hr i).2.1 (hr i₀).2.1 hE.2.1 (hEr i) (hrE i₀)
  choose G hG using fun i =>
    exists_mul_mul_eq_smul (hr i) (hr i₀).1 (hr i₀).2.1 hE.1 hX.1 (hk i) (hzz i)
  refine ⟨fun i => G i * ((√(e i) * √(e i₀) / √s : ℝ) : ℂ), fun i k => ?_⟩
  have hG' : r i₀ * X * r k = conj (G k) • (r i₀ * E * r k) := by
    have := congrArg star (hG k)
    rwa [star_smul, star_mul, star_mul, star_mul, star_mul, hps, hps,
      hX.2.1.isSelfAdjoint.star_eq, hE.2.1.isSelfAdjoint.star_eq, ← mul_assoc, ← mul_assoc]
      at this
  have h1 : (s : ℂ) • (r i * X * r k) = (G i * conj (G k) * e i₀) • (r i * E * r k) := by
    calc (s : ℂ) • (r i * X * r k) = r i * X * r i₀ * (r i₀ * X * r k) := by
          rw [← smul_mul_assoc, ← mul_smul_comm, ← hXr]
          simp only [mul_assoc]
          rw [← mul_assoc (r i₀) (r i₀), (hr i₀).2.1.isIdempotentElem.eq]
      _ = (G i * conj (G k)) • (r i * E * (r i₀ * (r i₀ * E * r k))) := by
          rw [hG i, hG', smul_mul_smul_comm]
          simp only [mul_assoc]
      _ = (G i * conj (G k)) • (r i * (E * r i₀ * E) * r k) := by
          simp only [mul_assoc]
          rw [← mul_assoc (r i₀) (r i₀), (hr i₀).2.1.isIdempotentElem.eq]
      _ = (G i * conj (G k) * e i₀) • (r i * E * r k) := by
          rw [hEr, mul_smul_comm, smul_mul_assoc, smul_smul]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [← inv_smul_smul₀ hs' (r i * X * r k), h1, smul_smul]
  congr 1
  have hsq : (√s : ℂ) * √s = s := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]
  have hsq' : (√(e i₀) : ℂ) * √(e i₀) = e i₀ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (he i₀).le]
  have hi : (√(e i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (he i)).ne'
  have hk' : (√(e k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (he k)).ne'
  have h0 : (√s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hs).ne'
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  rw [← hsq, ← hsq']
  field_simp

/-- **The rows of a square, in a trace algebra.** Minimal projections of one trace, `r i`
orthogonal, whose compressions to the sum of the `r i` of the `X j` and of `κ E` add up to one,
give three orthonormal rows of `ℂ⁴` with the squared moduli of the overlaps. -/
theorem exists_rows_of_square (tr : A →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x))
    {r X : Fin 3 → A} {E : A} (hr : ∀ i, IsMinimalProjection B (r i))
    (hX : ∀ j, IsMinimalProjection B (X j)) (hE : IsMinimalProjection B E) {m κ : ℝ}
    (hm : m ≠ 0) (tr_r : ∀ i, tr (r i) = m) (tr_X : ∀ j, tr (X j) = m) (tr_E : tr E = m)
    (hκ : 0 < κ) {e : Fin 3 → ℝ} (hepos : ∀ i, 0 < e i)
    (he : ∀ i, tr (r i * E) = (e i : ℂ) * m) (horth : ∀ i k, i ≠ k → r i * r k = 0)
    {o : Fin 3 → Fin 3 → ℝ} (ho : ∀ i j, tr (r i * X j) = (o i j : ℂ) * m) {i₀ : Fin 3}
    (ho₀ : ∀ j, 0 < o i₀ j)
    (hS : (∑ i, r i) * (∑ j, X j + (κ : ℂ) • E) * (∑ i, r i) = ∑ i, r i) :
    ∃ M : Fin 3 → Fin 4 → ℂ, (∀ i k, ∑ j, M i j * conj (M k j) = if i = k then 1 else 0) ∧
      (∀ i, M i 0 = (√(κ * e i) : ℝ)) ∧ ∀ i j, Complex.normSq (M i j.succ) = o i j := by
  have sw : ∀ {p q : A} {k : ℂ}, tr (p * q) = k * m → tr (q * p) = k * m := fun h =>
    (htr _ _).trans h

  have hrE := fun i => mul_mul_eq_smul_of_tr tr htr hm (hr i) (tr_r i) hE.1 (he i)
  have hEr := fun i => mul_mul_eq_smul_of_tr tr htr hm hE tr_E (hr i).1 (sw (he i))
  choose ξ hξ using fun j => exists_overlap_vector hr hE (hX j) hepos hrE hEr (ho₀ j)
    (mul_mul_eq_smul_of_tr tr htr hm (hX j) (tr_X j) (hr i₀).1 (sw (ho i₀ j)))
  have sq : ∀ i, (√(e i) : ℂ) * √(e i) = e i := fun i => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hepos i).le]
  have se : ∀ i, (√(e i) : ℂ) ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hepos i)).ne'
  have r0 : ∀ i, r i ≠ 0 := fun i => (hr i).2.2.1
  -- the squared moduli of the components
  have hn : ∀ i j (c : ℝ), tr (r i * X j) = (c : ℂ) * m → Complex.normSq (ξ j i) = c := by
    intro i j c h
    have h1 := mul_mul_eq_smul_of_tr tr htr hm (hr i) (tr_r i) (hX j).1 h
    rw [hξ j i i, hrE, smul_smul] at h1
    have h2 := smul_left_injective ℂ (r0 i) h1
    rw [Complex.ofReal_mul, sq, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (hepos i).ne'),
      Complex.mul_conj] at h2
    exact_mod_cast h2
  -- the rows
  have hne : ∀ i k, r i * E * r k ≠ 0 := fun i k h0 => by
    have h := star_mul_self_of_compress (hr i).2.1 (hr k).2.1 hE.2.1 (hEr i) (hrE k)
    rw [h0, mul_zero, eq_comm, smul_eq_zero] at h
    exact h.elim (mul_ne_zero (Complex.ofReal_ne_zero.2 (hepos i).ne')
      (Complex.ofReal_ne_zero.2 (hepos k).ne')) (r0 k)
  have hrows : ∀ i k, ∑ j, ξ j i * conj (ξ j k) + (κ : ℂ) * (√(e i) * √(e k)) =
      if i = k then 1 else 0 := by
    intro i k
    have hP : ∀ i, r i * ∑ l, r l = r i ∧ (∑ l, r l) * r i = r i := fun i => by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i
        (fun l _ hl => horth i l hl.symm) (fun h => absurd (Finset.mem_univ i) h),
        Finset.sum_eq_single i (fun l _ hl => horth l i hl)
          (fun h => absurd (Finset.mem_univ i) h), (hr i).2.1.isIdempotentElem.eq]
      exact ⟨rfl, rfl⟩
    have h := congrArg (fun y => r i * y * r k) hS
    simp only [← mul_assoc, (hP i).1] at h
    rw [mul_assoc _ (∑ l, r l) (r k), (hP k).2, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc] at h
    simp only [hξ] at h
    rw [← Finset.sum_smul, ← add_smul] at h
    have hc : ∑ j, ξ j i * conj (ξ j k) / ((√(e i) * √(e k) : ℝ) : ℂ) + (κ : ℂ) =
        (∑ j, ξ j i * conj (ξ j k) + (κ : ℂ) * (√(e i) * √(e k))) / (√(e i) * √(e k)) := by
      rw [add_div, mul_div_assoc, div_self (mul_ne_zero (se i) (se k)), mul_one, Finset.sum_div]
      push_cast
      rfl
    rw [hc] at h
    split_ifs with hik
    · subst hik
      rw [hrE, smul_smul, (hr i).2.1.isIdempotentElem.eq] at h
      have h2 := smul_left_injective ℂ (r0 i) (h.trans (one_smul ℂ (r i)).symm)
      rw [sq] at h2 ⊢
      rwa [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (hepos i).ne')] at h2
    · rw [horth i k hik, smul_eq_zero] at h
      have h2 := h.resolve_right (hne i k)
      rw [div_eq_zero_iff] at h2
      exact h2.resolve_right (mul_ne_zero (se i) (se k))
  refine ⟨fun i => Fin.cons ((√κ : ℂ) * √(e i)) fun j => ξ j i, fun i k => ?_, fun i => ?_,
    fun i j => ?_⟩
  · have hκ' : (√κ : ℂ) * √κ = κ := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hκ.le]
    rw [← hrows i k, Fin.sum_univ_succ (n := 3)]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, Complex.conj_ofReal, ← hκ']
    ring
  · simp only [Fin.cons_zero, Real.sqrt_mul hκ.le, Complex.ofReal_mul]
  · simp only [Fin.cons_succ, hn i j _ (ho i j)]

end Algebra

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The trace of the product of a Wenzl corner with its Jones projection. -/
theorem tr_wenzl_mul_e {k : ℕ} {ν r : 𝔄} (hk : 1 ≤ k) (hν : L.IsChainTop (k - 1) ν)
    (hν0 : ν ≠ 0) (hr : r ∈ L.alg 0 k) (hrp : IsStarProjection r) (hr0 : r ≠ 0)
    (hrJ : ∀ j ∈ L.basicIdeal (k - 1), r * j = 0) :
    L.tr (L.wenzl k ν r * (ν * L.e k)) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr r := by
  have he := (L.e_isStarProjection k hk).isIdempotentElem.eq
  obtain ⟨s, hs, hsν⟩ := L.exists_tr_eq_pos hν.proj hν0
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hνk : ν ∈ L.alg 0 k := L.mem_alg_zero_of_le (by omega) hν.mem
  have hπν : L.wenzl k ν r * ν = L.wenzl k ν r := by
    rw [wenzl, smul_mul_assoc, mul_assoc _ r ν, hν.mul_eq_of_forall hrJ]
  have h : L.tr (L.e k * L.wenzl k ν r * L.e k) = L.tr (L.wenzl k ν r * L.e k) := by
    rw [L.tr_mul_comm, ← mul_assoc, he, L.tr_mul_comm]
  rw [← mul_assoc, hπν, ← h, hν.e_mul_wenzl_mul_e hk hr hrp hr0 hrJ, map_smul,
    L.tr_mul_e hk hνk, smul_eq_mul, hsν]
  field_simp

/-- A projection below another one of the same trace is equal to it. -/
theorem eq_of_tr_eq_of_mul_eq {s π : 𝔄} (hs : IsStarProjection s) (hπ : IsStarProjection π)
    (h : s * π = π) (htr : L.tr π = L.tr s) : π = s := by
  have hd := hπ.sub_of_mul_eq_right hs h
  refine (sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self ?_)).symm
  rw [hd.isSelfAdjoint.star_eq, hd.isIdempotentElem.eq, map_sub, htr, sub_self]


/-- **The rows at a branch point.** Branches of weights `w i` of both graphs behind chains that
end with weight `v` after `u`, the parts off the ideal pairing to `δ i j`, give three orthonormal
rows with squared moduli `u w i / v ^ 2` and `(w i w j - v δ i j) / v ^ 2`. -/
theorem exists_rows_of_branches {k : ℕ} {u v : ℝ} {W : Fin 3 → ℝ} {δ : Fin 3 → Fin 3 → ℝ}
    (hu0 : 0 < u) (hv0 : 0 < v) (hW0 : ∀ i, 0 < W i) {i₀ : Fin 3} (hδ : ∀ j, δ i₀ j = 0)
    {ν F : 𝔄} (hν : L.IsChainTop (k + 2 - 1) ν)
    (hνm : IsMinimalProjection (L.alg 0 (k + 1)) ν)
    (hFd : L.IsDualChainTop (k + 2 - 1) F) {p s : Fin 3 → 𝔄}
    (pair : ∀ i j, IsBranchPair L (k + 2) ν F (p i) (s j))
    (hporth : ∀ i l, i ≠ l → p i * p l = 0)
    (tν : L.tr ν = ((v / L.modulus ^ (k + 1) : ℝ) : ℂ))
    (tF : L.tr F = ((v / L.modulus ^ (k + 1) : ℝ) : ℂ))
    (tp : ∀ i, L.tr (p i) = ((W i / L.modulus ^ (k + 2) : ℝ) : ℂ))
    (ts : ∀ i, L.tr (s i) = ((W i / L.modulus ^ (k + 2) : ℝ) : ℂ))
    (hoff : ∀ i j, L.tr ((p i - L.wenzl (k + 2) ν (p i)) * (s j - L.wenzl 1 ν (s j))) =
      ((δ i j / L.modulus ^ (k + 3) : ℝ) : ℂ))
    (hsum : ∑ j, s j = F - ((u * L.modulus / v : ℝ) : ℂ) • (F * L.e (k + 2) * F)) :
    ∃ M : Fin 3 → Fin 4 → ℂ, (∀ i l, ∑ j, M i j * conj (M l j) = if i = l then 1 else 0) ∧
      (∀ i, M i 0 = ((√u * √(W i) / v : ℝ) : ℂ)) ∧
      ∀ i j, Complex.normSq (M i j.succ) = (W i * W j - v * δ i j) / v ^ 2 := by
  classical
  have hd := L.modulus_pos
  set d := L.modulus with hddef
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  set π : Fin 3 → 𝔄 := fun i => L.wenzl (k + 2) ν (p i) with hπdef
  set ρ : Fin 3 → 𝔄 := fun j => L.wenzl 1 ν (s j) with hρdef
  have hW : ∀ i, L.IsWenzlCorner (k + 2 + 1) ν (p i) (π i) := fun i =>
    (pair i 0).wenzlCorner (n := k + 2) (by omega)
  have hW' : ∀ j, L.IsWenzlCorner (k + 2 + 1) ν (s j) (ρ j) := fun j =>
    (pair 0 j).wenzlCorner_left (n := k + 2) (by omega)
  set m : ℝ := v / d ^ (k + 3) with hmdef
  have hm0 : 0 < m := by positivity
  have tm : (L.modulus : ℂ)⁻¹ ^ 2 * L.tr ν = (m : ℂ) := by
    rw [tν, hmdef, ← hddef]
    push_cast
    field_simp
    ring
  have hover : ∀ i j,
      L.tr (π i * ρ j) = (((W i * W j - v * δ i j) / v ^ 2 : ℝ) : ℂ) * m := by
    intro i j
    rw [show L.tr (π i * ρ j) = _ from tr_wenzl_mul_wenzl (by omega) (pair i j), hoff, tp, ts, tF,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      hmdef]
    congr 1
    field_simp
    ring
  -- the row of the chain
  have he : ∀ i, L.tr (π i * (ν * L.e (k + 2))) = ((W i / (d * v) : ℝ) : ℂ) * m := by
    intro i
    rw [tr_wenzl_mul_e L (by omega) hν hνm.2.2.1 (pair i 0).r_mem (pair i 0).r_proj
      (pair i 0).r_ne ((pair i 0).r_mul_pred (by omega)), tp, hmdef, ← hddef]
    have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv0.ne'
    push_cast
    field_simp
    ring
  have horth : ∀ i l, i ≠ l → π i * π l = 0 := fun i l hil => by
    calc π i * π l = π i * p i * (p l * π l) := by rw [(hW i).mul_right, (hW l).mul_left]
      _ = π i * (p i * p l) * π l := by simp only [mul_assoc]
      _ = 0 := by rw [hporth i l hil, mul_zero, zero_mul]
  have hmid : ∀ i j, π i * ρ j = π i * s j := fun i j => by
    have := congrArg star ((pair i j).s_sub_mul (by omega) _ (hW i).mem_ideal)
    rw [star_mul, (hW i).minimal.2.1.isSelfAdjoint.star_eq, star_sub,
      (pair i j).s_proj.isSelfAdjoint.star_eq, (hW' j).minimal.2.1.isSelfAdjoint.star_eq,
      star_zero, mul_sub, sub_eq_zero] at this
    exact this.symm
  have hS : (∑ i, π i) * (∑ j, ρ j + ((u * d / v : ℝ) : ℂ) • (ν * L.e (k + 2))) * (∑ i, π i) =
      ∑ i, π i := by
    have hPρ : (∑ i, π i) * ∑ j, ρ j = (∑ i, π i) * ∑ j, s j := by
      simp only [Finset.sum_mul, Finset.mul_sum, hmid]
    have hπF : ∀ i, π i * F = π i := fun i => by
      rw [← (hW i).mul_right, mul_assoc, ((pair i 0).below (by omega)).1]
    have hπν : ∀ i, π i * ν = π i := fun i => by
      rw [← (hW i).mul_right, mul_assoc, hν.mul_eq_of_forall ((pair i 0).r_mul_pred (by omega))]
    have hTF : (∑ i, π i) * F = ∑ i, π i := by simp only [Finset.sum_mul, hπF]
    have hTν : (∑ i, π i) * ν = ∑ i, π i := by simp only [Finset.sum_mul, hπν]
    have hTs : star (∑ i, π i) = ∑ i, π i := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ => (hW i).minimal.2.1.isSelfAdjoint.star_eq
    have hFT : F * (∑ i, π i) = ∑ i, π i := by
      have := congrArg star hTF
      rwa [star_mul, hTs, hFd.proj.isSelfAdjoint.star_eq] at this
    have hTT : (∑ i, π i) * (∑ i, π i) = ∑ i, π i := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_eq_single i
        (fun l _ hl => horth l i hl) (fun h => absurd (Finset.mem_univ i) h)).trans
        (hW i).minimal.2.1.isIdempotentElem.eq
    have e : (∑ i, π i) * (F * L.e (k + 2) * F) * (∑ i, π i) =
        (∑ i, π i) * (ν * L.e (k + 2)) * (∑ i, π i) := by
      calc (∑ i, π i) * (F * L.e (k + 2) * F) * (∑ i, π i)
          = (∑ i, π i) * F * L.e (k + 2) * (F * ∑ i, π i) := by simp only [mul_assoc]
        _ = _ := by rw [hTF, hFT, ← mul_assoc (∑ i, π i) ν, hTν]
    rw [mul_add, hPρ, hsum, mul_sub, hTF, add_mul, sub_mul, hTT, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, e, sub_add_cancel]
  have tE : L.tr (ν * L.e (k + 2)) = (m : ℂ) := by
    rw [L.tr_mul_e (by omega) (L.mem_alg_zero_of_le (by omega) hνm.1), ← tm]
  obtain ⟨M, hM, hM0, hMs⟩ := exists_rows_of_square L.tr L.tr_mul_comm
    (fun i => (hW i).minimal) (fun j => (hW' j).minimal)
    (L.isMinimalProjection_mul_e (k + 1) hνm) hm0.ne' (fun i => (hW i).tr_eq.trans tm)
    (fun j => (hW' j).tr_eq.trans tm) tE (κ := u * d / v) (by positivity)
    (e := fun i => W i / (d * v)) (fun i => div_pos (hW0 i) (by positivity)) he horth hover
    (i₀ := i₀) (fun j => by rw [hδ, mul_zero, sub_zero]; have := hW0 i₀; have := hW0 j; positivity)
    hS
  refine ⟨M, hM, fun i => ?_, hMs⟩
  have hW := hW0 i
  rw [hM0, show u * d / v * (W i / (d * v)) = (√u * √(W i) / v) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt hu0.le, Real.sq_sqrt hW.le]
    field_simp, Real.sqrt_sq (by positivity)]

/-- The branches of the dual graph add up to the end of its chain less the Wenzl corner. -/
theorem sum_coe_branches (g₂ : L.dual.wgraph.IsGraded L.modulus) {k : ℕ}
    {c₂ : ℕ → L.dual.PrincipalVertex} (hc₂ : L.dual.wgraph.IsChainOf (k + 2) c₂) {ι : Type*}
    [Fintype ι] {Q : ι → L.dual.PrincipalVertex} (hQ : Function.Injective Q)
    (hlev : ∀ w, L.dual.wgraph.depth w = k + 1 + 1 ↔ ∃ i, Q i = w)
    (hadj : ∀ i, L.dual.wgraph.adj (c₂ (k + 1)) (Q i) = 1) :
    ∑ j, ((Q j).2.out.1 : 𝔄) = ((c₂ (k + 1)).2.out.1 : 𝔄) -
      ((cheb L.modulus k * L.modulus / cheb L.modulus (k + 1) : ℝ) : ℂ) •
        (((c₂ (k + 1)).2.out.1 : 𝔄) * L.e (k + 2) * ((c₂ (k + 1)).2.out.1 : 𝔄)) := by
  have hfQ := isBranchFamily_out (L := L.dual) hc₂ hQ hlev hadj
  have hF₀ : L.dual.IsChainTop (k + 1 - 1) (c₂ k).2.out.1 :=
    L.dual.isChainTop_of_isChainOf hc₂ (by omega)
  have hF : L.dual.IsChainTop (k + 1) (c₂ (k + 1)).2.out.1 :=
    L.dual.isChainTop_of_isChainOf hc₂ (by omega)
  have hF0 := (L.dual.isMinimalProjection_out (c₂ (k + 1)) (hc₂.1 (k + 1) (by omega)).1).1.2.2.1
  have h := GHJ.eq_sub_wenzl (L := L.dual) (k := k + 1) (by omega) hF₀ hF hF0
    hfQ.one_sub_sum_mem fun j hj => by
      rw [Finset.mul_sum, Finset.sum_eq_zero fun i _ => hfQ.ideal_mul i j hj]
  have h' := (map_sum L.dualCarrier.subtype (fun i => (Q i).2.out.1)
    Finset.univ).symm.trans (congrArg Subtype.val h)
  refine h'.trans ?_
  change ((c₂ (k + 1)).2.out.1 : 𝔄) - (L.tr ((c₂ k).2.out.1 : 𝔄) /
      L.tr ((c₂ (k + 1)).2.out.1 : 𝔄)) • (((c₂ (k + 1)).2.out.1 : 𝔄) *
        ((L.dual.e (k + 1) : L.dualCarrier) : 𝔄) * ((c₂ (k + 1)).2.out.1 : 𝔄)) = _
  rw [show ((L.dual.e (k + 1) : L.dualCarrier) : 𝔄) = L.e (k + 2) from L.dual_e (by omega),
    L.tr_coe_out_of_isChainOf g₂ hc₂ (by omega : k + 1 < k + 2),
    L.tr_coe_out_of_isChainOf g₂ hc₂ (by omega : k < k + 2), ← Complex.ofReal_div]
  congr 3
  have hd := L.modulus_pos
  field_simp
  ring

end SmallIndexSubfactors
