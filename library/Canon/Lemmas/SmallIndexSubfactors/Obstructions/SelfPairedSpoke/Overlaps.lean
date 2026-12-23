import Canon.Lemmas.LambdaLattice.JonesProjections
import Canon.Lemmas.Subfactor.Gap.DualIdeal
import Canon.Lemmas.Subfactor.Gap.ForkOfChain
import Canon.Lemmas.Subfactor.Gap.LevelCount
import Canon.Lemmas.Subfactor.Gap.ForkWenzl
import Canon.Lemmas.Subfactor.Gap.SquareTrace
import Canon.Lemmas.Subfactor.Gap.WenzlLeft
import Canon.Lemmas.Subfactor.Gap.WenzlRight

/-!
# Overlaps and cells of the corners at a branch point

At a branch point of level `n` of a λ-lattice let `r` be a branch of the principal graph, in
`A 0 n`, and `s` one of the dual graph, in `A 1 (n + 1)`, with Wenzl corners `π` and `π'` in
`A 0 (n + 1)`. Then `tr (π * π')` is `tr r * tr s / tr F` less the trace of the product of the
two parts off the ideal, and the cell `tr (s * e 1 ⋯ e n * r)` of the one-click rotation has
squared absolute value `tr (π * π')` times `tr r / tr ν` times the trace of `s` against one
element of the Temperley-Lieb algebra that depends on neither branch.

The parts off the ideal of two branches of either graph are matched when the algebra off the
ideal is the pair of lines through those of the first.

## Main results

* `SmallIndexSubfactors.tr_wenzl_mul_wenzl`: the overlap of two corners.
* `SmallIndexSubfactors.tr_cell_mul_conj`: the squared absolute value of a cell.
* `SmallIndexSubfactors.exists_tr_cell_mul_conj`: it is `C * tr r * tr s` times the overlap, with
  one `C` for all pairs of branches.
* `SmallIndexSubfactors.exists_perm_of_absorbing_pair`: the matching of the parts off the ideal.
* `SmallIndexSubfactors.exists_mul_sub_wenzl_eq_smul`: a branch with one neighbour above leaves a
  part off the ideal that absorbs the next algebra.
-/

open Module
open scoped ComplexConjugate

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

omit [StarRing 𝔄] [StarModule ℂ 𝔄] in
/-- If `x` kills `j` and `y` kills `i`, a tracial value of `(i + x) * (j + y)` is that of
`i * j` plus that of `x * y`. -/
private theorem tr_mul_split (tr : 𝔄 →ₗ[ℂ] ℂ) (htr : ∀ a b, tr (a * b) = tr (b * a))
    {r s i j : 𝔄} (h₁ : (r - i) * j = 0) (h₂ : (s - j) * i = 0) :
    tr (r * s) = tr (i * j) + tr ((r - i) * (s - j)) := by
  have h : r * s = i * j + i * (s - j) + (r - i) * (s - j) + (r - i) * j := by noncomm_ring
  rw [h, h₁, add_zero, map_add, map_add, htr i (s - j), h₂, map_zero, add_zero]

/-- The data of a branch `r` of the graph and a branch `s` of the dual graph at level `n`. -/
structure IsBranchPair (L : LambdaLattice 𝔄) (n : ℕ) (ν F r s : 𝔄) : Prop where
  /-- The chain of the graph ends with `ν`. -/
  top : L.IsChainTop (n - 1) ν
  /-- The chain of the dual graph ends with `F`. -/
  dual_top : L.IsDualChainTop (n - 1) F
  /-- `r` lies in `A 0 n`. -/
  r_mem : r ∈ L.alg 0 n
  /-- `r` is a projection. -/
  r_proj : IsStarProjection r
  /-- `r` is not zero. -/
  r_ne : r ≠ 0
  /-- `r` kills the ideal of `A 0 n`. -/
  r_mul : ∀ j ∈ L.basicIdeal n, r * j = 0
  /-- `A 0 n` multiplies `r` into its line. -/
  mul_r : ∀ x ∈ L.alg 0 n, ∃ c : ℂ, x * r = c • r
  /-- `s` lies in `A 1 (n + 1)`. -/
  s_mem : s ∈ L.alg 1 (n + 1)
  /-- `s` is a projection. -/
  s_proj : IsStarProjection s
  /-- `s` is not zero. -/
  s_ne : s ≠ 0
  /-- `s` kills the ideal of the dual lattice. -/
  s_mul : ∀ j ∈ L.dualIdeal n, s * j = 0
  /-- `A 1 (n + 1)` multiplies `s` into its line. -/
  mul_s : ∀ x ∈ L.alg 1 (n + 1), ∃ c : ℂ, x * s = c • s

namespace IsBranchPair

variable {n : ℕ} {ν F r s : 𝔄} (h : IsBranchPair L n ν F r s)
include h

/-- The branch kills the ideal one level down. -/
theorem r_mul_pred (hn : 2 ≤ n) : ∀ j ∈ L.basicIdeal (n - 1), r * j = 0 := fun j hj => by
  have := L.basicIdeal_le_succ (n - 1) hj
  rw [show n - 1 + 1 = n by omega] at this
  exact h.r_mul j this

/-- The corner of the branch of the graph. -/
theorem wenzlCorner (hn : 2 ≤ n) : L.IsWenzlCorner (n + 1) ν r (L.wenzl n ν r) :=
  h.top.isWenzlCorner (by omega) h.r_mem h.r_proj h.r_ne (h.r_mul_pred hn)

/-- The corner of the branch of the dual graph. -/
theorem wenzlCorner_left (hn : 2 ≤ n) : L.IsWenzlCorner (n + 1) ν s (L.wenzl 1 ν s) :=
  h.top.isWenzlCorner_left hn h.s_mem h.s_proj h.s_ne h.s_mul

/-- The part of `r` off the ideal kills it. -/
theorem r_sub_mul (hn : 2 ≤ n) : ∀ j ∈ L.basicIdeal (n + 1), (r - L.wenzl n ν r) * j = 0 :=
  h.top.sub_wenzl_mul (by omega) h.r_mem h.r_proj h.r_ne (h.r_mul_pred hn) h.mul_r

/-- The part of `s` off the ideal kills it. -/
theorem s_sub_mul (hn : 2 ≤ n) : ∀ j ∈ L.basicIdeal (n + 1), (s - L.wenzl 1 ν s) * j = 0 :=
  h.top.sub_wenzl_left_mul hn h.s_mem h.s_proj h.s_ne h.s_mul h.mul_s

/-- Both branches lie below the end of the dual chain. -/
theorem below (hn : 2 ≤ n) : r * F = r ∧ F * s = s ∧ s * F = s := by
  have hF := h.dual_top.one_sub_mem
  have h1 : (1 : 𝔄) - F ∈ L.basicIdeal n := by
    have := L.dualIdeal_le_basicIdeal_succ (n - 1) hF
    rwa [show n - 1 + 1 = n by omega] at this
  have h2 : (1 : 𝔄) - F ∈ L.dualIdeal n := by
    have := Submodule.map_mono (f := L.dualCarrier.subtype.toAlgHom.toLinearMap)
      (L.dual.basicIdeal_le_succ (n - 1)) hF
    rwa [show n - 1 + 1 = n by omega] at this
  have hr := h.r_mul _ h1
  have hs := h.s_mul _ h2
  rw [mul_sub, mul_one, sub_eq_zero] at hr hs
  refine ⟨hr.symm, ?_, hs.symm⟩
  have := congrArg star hs.symm
  rwa [star_mul, h.s_proj.isSelfAdjoint.star_eq, h.dual_top.proj.isSelfAdjoint.star_eq] at this

end IsBranchPair

/-- **The overlap of two corners.** -/
theorem tr_wenzl_mul_wenzl {n : ℕ} (hn : 2 ≤ n) {ν F r s : 𝔄} (h : IsBranchPair L n ν F r s) :
    L.tr (L.wenzl n ν r * L.wenzl 1 ν s) =
      L.tr r * L.tr s / L.tr F - L.tr ((r - L.wenzl n ν r) * (s - L.wenzl 1 ν s)) := by
  obtain ⟨hrF, hFs, hsF⟩ := h.below hn
  have h1 := tr_mul_split L.tr L.tr_mul_comm
    (h.r_sub_mul hn _ (h.wenzlCorner_left hn).mem_ideal)
    (h.s_sub_mul hn _ (h.wenzlCorner hn).mem_ideal)
  rw [h.dual_top.tr_mul L (by omega) h.r_mem h.s_mem hrF hFs hsF] at h1
  exact eq_sub_of_add_eq h1.symm

/-- For minimal projections `p`, `q` of equal nonzero trace, `tr (p * z * q)` times its conjugate
is `tr (p * q)` times the squared length of `p * z * q`. -/
private theorem tr_mul_conj_of_minimal {B : StarSubalgebra ℂ 𝔄} {p q z : 𝔄}
    (hp : IsMinimalProjection B p) (hq : IsMinimalProjection B q) (hz : z ∈ B)
    (ht : L.tr p = L.tr q) :
    L.tr (p * z * q) * conj (L.tr (p * z * q)) =
      L.tr (p * q) * L.tr (p * z * q * star z) := by
  obtain ⟨hpB, hpp, hp0, hpmin⟩ := hp
  obtain ⟨hqB, hqp, hq0, hqmin⟩ := hq
  obtain ⟨t, ht0, htp⟩ := L.exists_tr_eq_pos hpp hp0
  obtain ⟨c, hc⟩ := hpmin (z * q) (mul_mem hz hqB)
  obtain ⟨a, ha⟩ := hpmin (z * q * star z) (mul_mem (mul_mem hz hqB) (star_mem hz))
  obtain ⟨b, hb⟩ := hqmin p hpB
  have hps := hpp.isSelfAdjoint.star_eq
  have hqs := hqp.isSelfAdjoint.star_eq
  have e1 : L.tr (p * z * q) = c * t := by
    have := congrArg L.tr hc
    rw [map_smul, smul_eq_mul, htp, L.tr_mul_comm, ← mul_assoc, hpp.isIdempotentElem.eq,
      ← mul_assoc] at this
    exact this
  have e2 : L.tr (p * z * q * star z) = a * t := by
    have := congrArg L.tr ha
    rw [map_smul, smul_eq_mul, htp, L.tr_mul_comm, ← mul_assoc, hpp.isIdempotentElem.eq] at this
    simpa only [mul_assoc] using this
  have e3 : L.tr (p * q) = b * t := by
    have := congrArg L.tr hb
    rw [map_smul, smul_eq_mul, ← ht, htp, L.tr_mul_comm, ← mul_assoc, hqp.isIdempotentElem.eq,
      L.tr_mul_comm] at this
    exact this
  have hc' := congrArg star hc
  rw [star_mul, star_mul, star_mul, star_smul, hps, hqs] at hc'
  have e4 : (c * star c) • p = (b * a) • p := by
    calc (c * star c) • p = p * (z * q) * p * (p * (q * star z * p)) := by
          rw [hc, hc', smul_mul_smul_comm, hpp.isIdempotentElem.eq]
      _ = p * z * (q * (p * p) * q) * star z * p := by simp only [mul_assoc]
      _ = (b * a) • p := by
          rw [hpp.isIdempotentElem.eq, hb, mul_smul_comm,
            smul_mul_assoc, smul_mul_assoc, mul_smul, ← ha]
          simp only [mul_assoc]
  have e5 : c * star c = b * a := smul_left_injective ℂ hp0 e4
  rw [e1, e2, e3, map_mul, Complex.conj_ofReal]
  rw [← Complex.star_def] at *
  linear_combination (t : ℂ) ^ 2 * e5

/-- **The squared absolute value of a cell.** -/
theorem tr_cell_mul_conj {n : ℕ} (hn : 2 ≤ n) {ν F r s : 𝔄} (h : IsBranchPair L n ν F r s) :
    L.tr (s * L.asc 0 n * r) * conj (L.tr (s * L.asc 0 n * r)) =
      L.tr (L.wenzl n ν r * L.wenzl 1 ν s) *
        (L.tr r / L.tr ν *
          L.tr (s * (L.asc 0 (n - 1) * (ν * L.e n) * star (L.asc 0 (n - 1))))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set π := L.wenzl (m + 1) ν r with hπ
  set π' := L.wenzl 1 ν s with hπ'
  set W := L.asc 0 (m + 1) with hWdef
  have hWm : W ∈ L.alg 0 (m + 1 + 1) := L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem 0 (m + 1))
  have hWI : W ∈ L.basicIdeal (m + 1 + 1) :=
    Submodule.subset_span ⟨L.asc 0 m, L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem 0 m),
      1, one_mem _, by rw [mul_one, hWdef, L.asc_succ, Nat.zero_add, Nat.add_sub_cancel]⟩
  have WP := h.wenzlCorner hn
  have WQ := h.wenzlCorner_left hn
  have hs : s * W = π' * W := by
    have := h.s_sub_mul hn W hWI
    rwa [sub_mul, sub_eq_zero] at this
  have hr : W * r = W * π := by
    have := congrArg star (h.r_sub_mul hn _ (L.star_mem_basicIdeal hWI))
    rw [star_mul, star_star, star_sub, h.r_proj.isSelfAdjoint.star_eq,
      WP.minimal.2.1.isSelfAdjoint.star_eq, star_zero, mul_sub, sub_eq_zero] at this
    exact this
  have hv : s * W * r = π' * W * π := by rw [hs, mul_assoc, hr, ← mul_assoc]
  have hvv : π' * W * π * star W = s * W * π * star W := by rw [hs]
  have hX : L.tr (π' * W * π * star W) = L.tr (s * (W * r * star W)) := by
    rw [hvv, mul_assoc s W π, ← hr, ← mul_assoc, ← mul_assoc, mul_assoc s W r, mul_assoc]
  rw [hv, tr_mul_conj_of_minimal (L := L) WQ.minimal WP.minimal hWm
    (by rw [WQ.tr_eq, WP.tr_eq]), L.tr_mul_comm π' π, hX]
  congr 1
  have hc := h.top.e_mul_mul_e (by omega) h.r_mem h.r_proj (h.r_mul_pred hn)
  have hW : W = L.asc 0 m * L.e (m + 1) := by rw [hWdef, L.asc_succ, Nat.zero_add]
  rw [hW, star_mul, (L.e_isStarProjection (m + 1) (by omega)).isSelfAdjoint.star_eq,
    show L.asc 0 m * L.e (m + 1) * r * (L.e (m + 1) * star (L.asc 0 m)) =
      L.asc 0 m * (L.e (m + 1) * r * L.e (m + 1)) * star (L.asc 0 m) by simp only [mul_assoc],
    hc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul,
    Nat.add_sub_cancel]

/-- The element that weighs the cells pairs with each dual branch in proportion to its trace. -/
private theorem exists_tr_mul_eq_mul_tr {m : ℕ} {ν : 𝔄} (hν : L.IsChainTop (m + 1) ν) :
    ∃ K : ℂ, ∀ s ∈ L.alg 1 (m + 3), IsStarProjection s → s ≠ 0 →
      (∀ j ∈ L.dualIdeal (m + 2), s * j = 0) →
      L.tr (s * (L.asc 0 (m + 1) * (ν * L.e (m + 2)) * star (L.asc 0 (m + 1)))) = K * L.tr s := by
  set Y : 𝔄 := L.asc 1 m * (ν * L.e (m + 2)) * star (L.asc 1 m) with hY
  refine ⟨L.tr (L.shift ν * L.e 1 * Y) / L.tr ν, fun s hs hsp hs0 hsJ => ?_⟩
  have hsν : s * L.shift ν = s := by
    have h1 := hsJ _ (L.shift_mem_dualIdeal hν.one_sub_mem)
    have h2 : L.shift (1 - ν) = 1 - L.shift ν := eq_sub_of_add_eq
      (by rw [← shift_add, sub_add_cancel, shift_one])
    rwa [h2, mul_sub, mul_one, sub_eq_zero, eq_comm] at h1
  have hFp : IsStarProjection (L.shift ν) :=
    ⟨show L.shift ν * L.shift ν = L.shift ν by rw [← shift_mul, hν.proj.isIdempotentElem.eq],
      show star (L.shift ν) = L.shift ν by rw [← shift_star, hν.proj.isSelfAdjoint.star_eq]⟩
  have hνs : L.shift ν * s = s := by
    have := congrArg star hsν
    rwa [star_mul, hsp.isSelfAdjoint.star_eq, hFp.isSelfAdjoint.star_eq] at this
  have hFmem : L.shift ν ∈ L.alg 2 (m + 3) := by
    have := shift_mem hν.mem
    rwa [show m + 1 + 2 = m + 3 by omega] at this
  have hF : IsMinimalProjection (L.alg 2 (m + 3)) (L.shift ν) := by
    refine ⟨hFmem, hFp, fun h0 => hs0 (by rw [← hsν, h0, mul_zero]), fun y hy => ?_⟩
    obtain ⟨y₀, hy₀, rfl⟩ := exists_shift_eq
      (show y ∈ L.alg (0 + 2) (m + 1 + 2) by rwa [show m + 1 + 2 = m + 3 by omega, Nat.zero_add])
    obtain ⟨c, hc⟩ := hν.dec y₀ hy₀
    refine ⟨c, ?_⟩
    have h3 : ν * y₀ * ν = c • ν := by
      rw [show y₀ = (y₀ - c • 1) + c • 1 by abel, mul_add, hν.mul_eq_zero _ hc, zero_add,
        mul_smul_comm, mul_one, smul_mul_assoc, hν.proj.isIdempotentElem.eq]
    rw [← shift_mul, ← shift_mul, h3, shift_smul]
  have he := L.e_one_mul_mul_e_one_of_isMinimalProjection (by omega) hF hs hνs hsν
  rw [tr_shift] at he
  have hX : L.tr (s * (L.asc 0 (m + 1) * (ν * L.e (m + 2)) * star (L.asc 0 (m + 1)))) =
      L.tr (L.e 1 * s * L.e 1 * Y) := by
    rw [L.asc_succ' 0 m, star_mul, (L.e_isStarProjection (0 + 1) le_rfl).isSelfAdjoint.star_eq,
      show s * (L.e (0 + 1) * L.asc (0 + 1) m * (ν * L.e (m + 2)) *
          (star (L.asc (0 + 1) m) * L.e (0 + 1))) = s * L.e 1 * Y * L.e 1 by
        rw [hY, Nat.zero_add]; simp only [mul_assoc],
      L.tr_mul_comm]
    simp only [← mul_assoc]
  rw [hX, he, smul_mul_assoc, map_smul, smul_eq_mul]
  ring

/-- **One constant for all cells.** The squared absolute value of the cell of a pair of branches
is `C * tr r * tr s` times the overlap of their corners. -/
theorem exists_tr_cell_mul_conj {n : ℕ} (hn : 2 ≤ n) {ν F : 𝔄} (hν : L.IsChainTop (n - 1) ν) :
    ∃ C : ℂ, ∀ r s, IsBranchPair L n ν F r s →
      L.tr (s * L.asc 0 n * r) * conj (L.tr (s * L.asc 0 n * r)) =
        C * (L.tr r * L.tr s) * L.tr (L.wenzl n ν r * L.wenzl 1 ν s) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨K, hK⟩ := exists_tr_mul_eq_mul_tr (L := L) (m := m) hν
  refine ⟨K / L.tr ν, fun r s h => ?_⟩
  rw [tr_cell_mul_conj hn h, show m + 2 - 1 = m + 1 by omega,
    hK s h.s_mem h.s_proj h.s_ne h.s_mul]
  ring

/-- **The parts off the ideal are matched.** If `x 0`, `x 1` are projections that `B` multiplies
into their lines, with complement killed by `y 0` and `y 1`, two nonzero orthogonal projections,
then `y` is `x` up to order. -/
theorem exists_perm_of_absorbing_pair {B : StarSubalgebra ℂ 𝔄} {x y : Fin 2 → 𝔄}
    (hxB : ∀ i, ∀ z ∈ B, ∃ c : ℂ, z * x i = c • x i) (hy : ∀ j, IsStarProjection (y j))
    (hyB : ∀ j, y j ∈ B) (hyy : y 0 * y 1 = 0) (hker : ∀ j, y j * (1 - (x 0 + x 1)) = 0)
    (hy0 : ∀ j, y j ≠ 0) :
    y 0 = x 0 ∧ y 1 = x 1 ∨ y 0 = x 1 ∧ y 1 = x 0 := by
  have key : ∀ j i, y j * x i = 0 ∨ y j * x i = x i := fun j i => by
    obtain ⟨c, hc⟩ := hxB i (y j) (hyB j)
    have h1 : (c * c - c) • x i = 0 := by
      rw [sub_smul, mul_smul, ← hc, ← mul_smul_comm, ← hc, ← mul_assoc,
        (hy j).isIdempotentElem.eq, sub_self]
    rcases smul_eq_zero.1 h1 with h | h
    · rcases mul_eq_zero.1 (show c * (c - 1) = 0 by linear_combination h) with h' | h'
      · exact .inl (by rw [hc, h', zero_smul])
      · exact .inr (by rw [hc, sub_eq_zero.1 h', one_smul])
    · exact .inl (by rw [hc, h, smul_zero])
  have hyy' : y 1 * y 0 = 0 := by
    have := congrArg star hyy
    rwa [star_mul, star_zero, (hy 0).isSelfAdjoint.star_eq, (hy 1).isSelfAdjoint.star_eq] at this
  have hker' : ∀ j, y j * (x 0 + x 1) = y j := fun j => by
    have hs := hker j
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hs
  have one : ∀ j, y j = x 0 ∨ y j = x 1 := fun j => by
    have hs := hker' j
    rw [mul_add] at hs
    rcases key j 0 with h0 | h0 <;> rcases key j 1 with h1 | h1 <;> rw [h0, h1] at hs
    · exact absurd (by rw [← hs, add_zero]) (hy0 j)
    · exact .inr (by rw [← hs, zero_add])
    · exact .inl (by rw [← hs, add_zero])
    · -- then the other projection is killed by the sum
      obtain ⟨l, hl⟩ : ∃ l, y l * y j = 0 := by
        fin_cases j
        · exact ⟨1, hyy'⟩
        · exact ⟨0, hyy⟩
      exact absurd (by rw [← hker' l, hs]; exact hl) (hy0 l)
  have hne : y 0 ≠ y 1 := fun h => by
    rw [← h, (hy 0).isIdempotentElem.eq] at hyy
    exact hy0 0 hyy
  rcases one 0 with h0 | h0 <;> rcases one 1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact .inl ⟨h0, h1⟩
  · exact .inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) hne

/-- **The part off the ideal of a branch with one neighbour above.** Let the vertices `P u` of
depth `n` exhaust `A 0 n` off the ideal, and let `P i` have one edge to the vertex `X` of depth
`n + 1` and none to the others, the other `P u` none to `X`. If `x`, a projection below the
representative of `P i` that kills the ideal of `A 0 (n + 1)`, has the trace of that of `X`, then
`A 0 (n + 1)` multiplies `x` into its line. -/
theorem exists_mul_sub_wenzl_eq_smul {n : ℕ} {ι : Type*} [Fintype ι] {P : ι → L.PrincipalVertex}
    (hP : ∀ u, (P u).1 = n) (hone : 1 - ∑ u, (P u).2.out.1 ∈ L.basicIdeal n) {i : ι}
    {X : L.PrincipalVertex} (hiX : L.principalGraph.adj (P i) X = 1)
    (huX : ∀ u, u ≠ i → L.principalGraph.adj (P u) X = 0)
    (hiW : ∀ W : L.PrincipalVertex, W.1 = n + 1 → L.principalGraph.adj (P i) W ≠ 0 → W = X)
    {x : 𝔄} (hxm : x ∈ L.alg 0 (n + 1)) (hxp : IsStarProjection x)
    (hPx : (P i).2.out.1 * x = x) (hxI : ∀ j ∈ L.basicIdeal (n + 1), x * j = 0)
    (hx0 : x ≠ 0) (htr : L.tr x = L.tr X.2.out.1) :
    ∀ z ∈ L.alg 0 (n + 1), ∃ c : ℂ, z * x = c • x := by
  have hnot : x ∉ L.basicIdeal (n + 1) := fun h => hx0 (by
    rw [← hxp.isIdempotentElem.eq, hxI x h])
  obtain ⟨q, hq, hxq, hqI⟩ : ∃ q, IsMinimalProjection (L.alg 0 (n + 1)) q ∧ x * q = q ∧
      q ∉ L.basicIdeal (n + 1) := by
    by_contra h
    push Not at h
    exact hnot (L.mem_basicIdeal_of_forall_minimal hxm hxp fun q h1 h2 => h q h1 h2)
  have hqp := hq.2.1
  set W : L.PrincipalVertex := ⟨n + 1, Quot.mk _ ⟨q, hq, hqI⟩⟩ with hW
  have heq : ProjectionEquiv (L.alg 0 (n + 1)) q W.2.out.1 :=
    L.projectionEquiv_out (n + 1) ⟨q, hq, hqI⟩
  have hfin : ∀ u, L.principalGraph.adj (P u) W =
      finrank ℂ (L.corner (n + 1) (P u).2.out.1 q) := fun u => by
    rw [L.adj_eq_finrank_corner (hP u) rfl,
      L.finrank_corner_eq_of_projectionEquiv_right (n + 1) _ hqp
        (L.isMinimalProjection_out W rfl).1.2.1 heq]
  have := fun a => L.finiteDimensional_corner (n + 1) a q
  have hPq : (P i).2.out.1 * q = q := by rw [← hxq, ← mul_assoc, hPx]
  have hqmem : q ∈ L.corner (n + 1) (P i).2.out.1 q :=
    (L.mem_corner (n + 1)).2 ⟨q, hq.1, by rw [hPq, hqp.isIdempotentElem.eq]⟩
  have hWX : W = X := hiW W rfl fun h0 => by
    rw [hfin, Submodule.finrank_eq_zero] at h0
    rw [h0, Submodule.mem_bot] at hqmem
    exact hq.2.2.1 hqmem
  have hqx : x = q := by
    have hd := hqp.sub_of_mul_eq_right hxp hxq
    refine sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self ?_)
    rw [hd.isSelfAdjoint.star_eq, hd.isIdempotentElem.eq, map_sub, htr, ← hWX]
    obtain ⟨v, -, h1, h2⟩ := heq
    rw [← h2, ← h1, L.tr_mul_comm, sub_self]
  subst hqx
  intro z hz
  have hside : ∀ u, ∃ c : ℂ, (P u).2.out.1 * z * x = c • x := by
    intro u
    have hmem : (P u).2.out.1 * z * x ∈ L.corner (n + 1) (P u).2.out.1 x :=
      (L.mem_corner (n + 1)).2 ⟨z, hz, rfl⟩
    by_cases hu : u = i
    · subst hu
      have h1 : finrank ℂ (L.corner (n + 1) (P u).2.out.1 x) = 1 := by rw [← hfin, hWX, hiX]
      have hne : (⟨x, hqmem⟩ : L.corner (n + 1) (P u).2.out.1 x) ≠ 0 :=
        fun h0 => hx0 (congrArg Subtype.val h0)
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h1 ⟨_, hmem⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    · refine ⟨0, ?_⟩
      have h0 : finrank ℂ (L.corner (n + 1) (P u).2.out.1 x) = 0 := by
        rw [← hfin, hWX, huX u hu]
      rw [Submodule.finrank_eq_zero] at h0
      rw [h0, Submodule.mem_bot] at hmem
      rw [zero_smul, hmem]
  choose c hc using hside
  refine ⟨∑ u, c u, ?_⟩
  have hj : (1 - ∑ u, (P u).2.out.1) * z * x = 0 :=
    L.mul_eq_zero_of_mem_basicIdeal (L.mul_mem_basicIdeal' hz
      (L.basicIdeal_le_succ n hone)) hq hqI
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero, Finset.sum_mul, Finset.sum_mul] at hj
  rw [hj, Finset.sum_smul]
  exact Finset.sum_congr rfl fun u _ => hc u

end SmallIndexSubfactors
