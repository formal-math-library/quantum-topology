import Canon.Lemmas.LambdaLattice.Shift
import Canon.Lemmas.Subfactor.Gap.Branch
import Canon.Lemmas.Subfactor.Gap.Dual
import Canon.Lemmas.Subfactor.Gap.DualGraph
import Canon.Lemmas.Subfactor.Gap.Lattice
import Canon.Lemmas.Subfactor.Gap.LevelCount

/-!
# The edges between the principal graphs of a λ-lattice and of its dual

The inclusions `A 1 (k + 1) ≤ A 0 (k + 1)` of a λ-lattice join a vertex of depth `k` of the
principal graph of the dual lattice to vertices of depth `k - 1` and `k + 1` of the principal
graph of the lattice. In the four-partite graph of Ocneanu these are the edges of the twisted
copies of the principal graphs.

## Main results

* `SmallIndexSubfactors.neighbourProjection`: the minimal projection of `A 0 (k + 1)` that
  stands for a vertex of depth `k + 1` or `k - 1`.
* `SmallIndexSubfactors.twistedAdj`: the numbers of these edges.
* `SmallIndexSubfactors.e_mul_e_mul_mul_eq_zero`: the representative of a vertex of depth `n` of the
  dual graph kills `e j * e n * A 0 (n + 1)` for `j + 2 ≤ n`.
* `SmallIndexSubfactors.exists_vertex_of_coe_mul_eq`: the minimal projections of
  `A 0 (k + 1)` below such a representative belong to vertices of depths `k + 1` and `k - 1`.
-/

open Module

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The minimal projection of `A 0 (k + 1)` that stands for a vertex `x` of depth `k + 1` or
`k - 1`: the representative of `x`, multiplied by `e k` in the second case. -/
noncomputable def neighbourProjection (k : ℕ) (x : L.PrincipalVertex) : 𝔄 :=
  if x.1 = k + 1 then x.2.out.1 else x.2.out.1 * L.e k

/-- A vertex one level higher stands for its own representative. -/
theorem neighbourProjection_of_succ {k : ℕ} {x : L.PrincipalVertex} (hx : x.1 = k + 1) :
    neighbourProjection L k x = x.2.out.1 :=
  if_pos hx

/-- A vertex one level lower stands for its representative multiplied by `e k`. -/
theorem neighbourProjection_of_pred {k : ℕ} {x : L.PrincipalVertex} (hx : k = x.1 + 1) :
    neighbourProjection L k x = x.2.out.1 * L.e k :=
  if_neg (by omega)

/-- These projections are minimal in `A 0 (k + 1)`. -/
theorem isMinimalProjection_neighbourProjection {k : ℕ} {x : L.PrincipalVertex}
    (hx : x.1 = k + 1 ∨ k = x.1 + 1) :
    IsMinimalProjection (L.alg 0 (k + 1)) (neighbourProjection L k x) := by
  rcases hx with h | h
  · rw [neighbourProjection_of_succ L h]
    exact (L.isMinimalProjection_out x h).1
  · rw [neighbourProjection_of_pred L h]
    exact L.isMinimalProjection_out_mul_e x h

/-- Different vertices stand for inequivalent projections. -/
theorem eq_of_projectionEquiv_neighbourProjection {k : ℕ} {x y : L.PrincipalVertex}
    (hx : x.1 = k + 1 ∨ k = x.1 + 1) (hy : y.1 = k + 1 ∨ k = y.1 + 1)
    (h : ProjectionEquiv (L.alg 0 (k + 1)) (neighbourProjection L k x)
      (neighbourProjection L k y)) : x = y := by
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2
  · rw [neighbourProjection_of_succ L h1, neighbourProjection_of_succ L h2] at h
    exact L.eq_of_projectionEquiv_out h1 h2 h
  · rw [neighbourProjection_of_succ L h1, neighbourProjection_of_pred L h2] at h
    exact absurd h (L.not_projectionEquiv_out_mul_e h1 h2)
  · rw [neighbourProjection_of_pred L h1, neighbourProjection_of_succ L h2] at h
    exact absurd h.symm (L.not_projectionEquiv_out_mul_e h2 h1)
  · rw [neighbourProjection_of_pred L h1, neighbourProjection_of_pred L h2] at h
    exact L.eq_of_projectionEquiv_out_mul_e h1 h2 h

/-- The number of edges between a vertex `v` of the principal graph of the dual lattice and a
vertex `w` of the principal graph of the lattice that the inclusion of `A 1 (v.1 + 1)` in
`A 0 (v.1 + 1)` gives: the dimension of `p * A 0 (v.1 + 1) * q`, for the representative `p` of
`v` and the representative `q` of `w`, multiplied by `e v.1` if `w` lies one level below `v`. -/
noncomputable def twistedAdj (v : L.dual.PrincipalVertex) (w : L.PrincipalVertex) : ℕ :=
  if w.1 = v.1 + 1 then
    finrank ℂ (L.corner w.1 ((v.2.out.1 : L.dualCarrier) : 𝔄) w.2.out.1)
  else if v.1 = w.1 + 1 then
    finrank ℂ (L.corner (v.1 + 1) ((v.2.out.1 : L.dualCarrier) : 𝔄) (w.2.out.1 * L.e v.1))
  else 0

/-- The edges to a vertex one level higher. -/
theorem twistedAdj_eq_of_succ {v : L.dual.PrincipalVertex} {w : L.PrincipalVertex} {k : ℕ}
    (hv : v.1 = k) (hw : w.1 = k + 1) :
    twistedAdj L v w =
      finrank ℂ (L.corner (k + 1) ((v.2.out.1 : L.dualCarrier) : 𝔄) w.2.out.1) := by
  rw [twistedAdj, if_pos (by omega)]
  exact congrArg (fun l => finrank ℂ (L.corner l ((v.2.out.1 : L.dualCarrier) : 𝔄) w.2.out.1)) hw

/-- The edges to a vertex one level lower. -/
theorem twistedAdj_eq_of_pred {v : L.dual.PrincipalVertex} {w : L.PrincipalVertex} {k : ℕ}
    (hv : v.1 = k + 1) (hw : w.1 = k) :
    twistedAdj L v w = finrank ℂ
      (L.corner (k + 2) ((v.2.out.1 : L.dualCarrier) : 𝔄) (w.2.out.1 * L.e (k + 1))) := by
  rw [twistedAdj, if_neg (by omega), if_pos (by omega)]
  exact congrArg (fun l => finrank ℂ
    (L.corner (l + 1) ((v.2.out.1 : L.dualCarrier) : 𝔄) (w.2.out.1 * L.e l))) hv

/-- These edges join vertices whose depths differ by one. -/
theorem twistedAdj_eq_zero {v : L.dual.PrincipalVertex} {w : L.PrincipalVertex}
    (h₁ : w.1 ≠ v.1 + 1) (h₂ : v.1 ≠ w.1 + 1) : twistedAdj L v w = 0 := by
  rw [twistedAdj, if_neg h₁, if_neg h₂]

/-- A vertex joined to `v` by a nonzero number of these edges lies one level above or below. -/
theorem fst_eq_of_twistedAdj_ne_zero {v : L.dual.PrincipalVertex} {w : L.PrincipalVertex}
    (h : twistedAdj L v w ≠ 0) : w.1 = v.1 + 1 ∨ v.1 = w.1 + 1 := by
  by_contra hc
  rw [not_or] at hc
  exact h (twistedAdj_eq_zero L hc.1 hc.2)

/-- The representative of a vertex of depth `k` of the dual graph is a projection of
`A 1 (k + 1)`. -/
theorem coe_out_mem_and_isStarProjection (v : L.dual.PrincipalVertex) {k : ℕ} (hv : v.1 = k) :
    ((v.2.out.1 : L.dualCarrier) : 𝔄) ∈ L.alg 1 (k + 1) ∧
      IsStarProjection ((v.2.out.1 : L.dualCarrier) : 𝔄) := by
  obtain ⟨⟨hB, hp, -, -⟩, -⟩ := L.dual.isMinimalProjection_out v hv
  exact ⟨hB, L.isStarProjection_coe_dualCarrier_iff.2 hp⟩

/-- The representative `p` of a vertex of depth `n` of the dual graph satisfies
`e j * e n * z * p = 0` for all `z` in `A 0 (n + 1)` when `1 ≤ j` and `j + 2 ≤ n`. -/
theorem e_mul_e_mul_mul_eq_zero (v : L.dual.PrincipalVertex) {n : ℕ} (hv : v.1 = n) {j : ℕ}
    (hj : 1 ≤ j) (hjn : j + 2 ≤ n) {z : 𝔄} (hz : z ∈ L.alg 0 (n + 1)) :
    L.e j * L.e n * z * ((v.2.out.1 : L.dualCarrier) : 𝔄) = 0 := by
  induction j, hj using Nat.le_induction generalizing z with
  | base =>
    obtain ⟨a, ha, hae⟩ := L.exists_mem_mul_e_eq' (i := 0) (m := n) (by omega) (star_mem hz)
    have he := L.e_isStarProjection 1 le_rfl
    have h1z : L.e 1 * z = L.e 1 * star a := by
      have := congrArg star hae
      rwa [star_mul, star_mul, star_star, he.isSelfAdjoint.star_eq, eq_comm] at this
    have hsa : star a ∈ L.alg 1 (n + 1) := star_mem ha
    obtain ⟨hp, hpI⟩ := L.dual.isMinimalProjection_out v hv
    obtain ⟨a', ha', hcoe⟩ := L.exists_dualCarrier_eq (i := 0) (j := n) hsa
    have hmem : L.dual.e (n - 1) * a' ∈ L.dual.basicIdeal n :=
      Submodule.subset_span ⟨1, one_mem _, a', ha', by rw [one_mul]⟩
    have h0 := congrArg Subtype.val (L.dual.mul_eq_zero_of_mem_basicIdeal hmem hp hpI)
    have h0' : L.e n * star a * ((v.2.out.1 : L.dualCarrier) : 𝔄) = 0 := by
      rw [← hcoe]
      have he' : ((L.dual.e (n - 1) : L.dualCarrier) : 𝔄) = L.e n := by
        rw [L.dual_e (by omega), Nat.sub_add_cancel (by omega)]
      rw [← he']
      exact h0
    calc L.e 1 * L.e n * z * ((v.2.out.1 : L.dualCarrier) : 𝔄)
        = L.e n * (L.e 1 * z) * ((v.2.out.1 : L.dualCarrier) : 𝔄) := by
          rw [L.e_mul_comm 1 n le_rfl (by omega), mul_assoc (L.e n)]
      _ = L.e n * (L.e 1 * star a) * ((v.2.out.1 : L.dualCarrier) : 𝔄) := by rw [h1z]
      _ = L.e 1 * (L.e n * star a * ((v.2.out.1 : L.dualCarrier) : 𝔄)) := by
          rw [← mul_assoc (L.e n), ← L.e_mul_comm 1 n le_rfl (by omega)]
          simp only [mul_assoc]
      _ = 0 := by rw [h0', mul_zero]
  | succ j hj ih =>
    have hd : ((L.modulus : ℂ) ^ 2) • (L.e (j + 1) * L.e j * L.e (j + 1)) = L.e (j + 1) := by
      rw [L.e_succ_mul_e_mul_e_succ j hj, smul_smul, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')), one_smul]
    have hcomm : L.e (j + 1) * L.e n = L.e n * L.e (j + 1) :=
      L.e_mul_comm (j + 1) n (by omega) (by omega)
    have hz' : L.e (j + 1) * z ∈ L.alg 0 (n + 1) :=
      mul_mem (L.mem_alg_zero_of_le (by omega) (L.e_succ_mem_alg_zero j)) hz
    have h0 := ih (by omega) hz'
    calc L.e (j + 1) * L.e n * z * ((v.2.out.1 : L.dualCarrier) : 𝔄)
        = ((L.modulus : ℂ) ^ 2) • (L.e (j + 1) * L.e j * L.e (j + 1) * L.e n * z *
            ((v.2.out.1 : L.dualCarrier) : 𝔄)) := by
          conv_lhs => rw [← hd]
          simp only [smul_mul_assoc]
      _ = ((L.modulus : ℂ) ^ 2) • (L.e (j + 1) *
            (L.e j * L.e n * (L.e (j + 1) * z) * ((v.2.out.1 : L.dualCarrier) : 𝔄))) := by
          rw [mul_assoc (L.e (j + 1) * L.e j), hcomm]
          simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, smul_zero]

/-- The product of an element of the ideal of `A 0 k` generated by `e (k - 1)` with `e (k + 1)`
and an element of `A 0 (k + 2)` is killed by the representative of a vertex of depth `k + 1` of
the dual graph. -/
theorem basicIdeal_mul_e_mul_mul_eq_zero (v : L.dual.PrincipalVertex) {k : ℕ} (hv : v.1 = k + 1)
    {r z : 𝔄} (hr : r ∈ L.basicIdeal k) (hz : z ∈ L.alg 0 (k + 2)) :
    r * L.e (k + 1) * z * ((v.2.out.1 : L.dualCarrier) : 𝔄) = 0 := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨x, -, y, hy, rfl⟩ := hr
    rcases Nat.eq_zero_or_pos (k - 1) with hk | hk
    · rw [hk, L.e_zero]
      simp only [mul_zero, zero_mul]
    · have h0 := e_mul_e_mul_mul_eq_zero L v hv (j := k - 1) hk (by omega)
        (mul_mem (L.mem_alg_zero_of_le (by omega) hy) hz)
      calc x * L.e (k - 1) * y * L.e (k + 1) * z * ((v.2.out.1 : L.dualCarrier) : 𝔄)
          = x * (L.e (k - 1) * (L.e (k + 1) * y) * z * ((v.2.out.1 : L.dualCarrier) : 𝔄)) := by
            rw [L.e_succ_mul_comm k hy]
            simp only [mul_assoc]
        _ = x * (L.e (k - 1) * L.e (k + 1) * (y * z) * ((v.2.out.1 : L.dualCarrier) : 𝔄)) := by
            simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
  | zero => simp only [zero_mul]
  | add a b _ _ ha hb => simp only [add_mul, ha, hb, add_zero]
  | smul c a _ ha => simp only [smul_mul_assoc, ha, smul_zero]

/-- Every minimal projection of `A 0 (k + 1)` below the representative of a vertex of depth `k`
of the dual graph is equivalent to the representative of a vertex of depth `k + 1`, or to that of
a vertex of depth `k - 1` multiplied by `e k`. -/
theorem exists_vertex_of_coe_mul_eq (v : L.dual.PrincipalVertex) {k : ℕ} (hv : v.1 = k) {r : 𝔄}
    (hr : IsMinimalProjection (L.alg 0 (k + 1)) r)
    (hpr : ((v.2.out.1 : L.dualCarrier) : 𝔄) * r = r) :
    (∃ w : L.PrincipalVertex, w.1 = k + 1 ∧
        ProjectionEquiv (L.alg 0 (k + 1)) r w.2.out.1) ∨
      ∃ w : L.PrincipalVertex, k = w.1 + 1 ∧
        ProjectionEquiv (L.alg 0 (k + 1)) r (w.2.out.1 * L.e k) := by
  by_cases hrJ : r ∈ L.basicIdeal (k + 1)
  swap
  · exact Or.inl (L.exists_vertex_projectionEquiv hr hrJ)
  right
  rcases k with _ | k
  · exfalso
    rw [L.basicIdeal_zero_add_one, Submodule.mem_bot] at hrJ
    exact hr.2.2.1 hrJ
  obtain ⟨r₀, hr₀, hequiv⟩ := L.exists_projectionEquiv_mul_e k hr hrJ
  have hr₀I : r₀ ∉ L.basicIdeal k := by
    intro hJ
    obtain ⟨u, hu, h1, h2⟩ := id hequiv
    have hur : u * r = u := L.mul_eq_self_of_star_mul_self hr.2.1 h1
    have hgu : r₀ * L.e (k + 1) * u = u :=
      L.mul_eq_self_of_mul_star_self (L.isStarProjection_mul_e k hr₀.1 hr₀.2.1) h2
    have hp := (coe_out_mem_and_isStarProjection L v hv).2
    have hrp : r * ((v.2.out.1 : L.dualCarrier) : 𝔄) = r := by
      have := congrArg star hpr
      rwa [star_mul, hr.2.1.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq] at this
    have hup : u * ((v.2.out.1 : L.dualCarrier) : 𝔄) = u := by rw [← hur, mul_assoc, hrp]
    have hu0 : u = 0 := by
      rw [← hup, ← hgu]
      exact basicIdeal_mul_e_mul_mul_eq_zero L v hv hJ hu
    exact hr.2.2.1 (by rw [← h1, hu0, mul_zero])
  obtain ⟨w, hw, hw'⟩ := L.exists_vertex_projectionEquiv hr₀ hr₀I
  have hwm := (L.isMinimalProjection_out w hw).1
  refine ⟨w, by rw [hw], ?_⟩
  exact hequiv.trans hr.2.1.isIdempotentElem
    (L.isStarProjection_mul_e k hwm.1 hwm.2.1).isIdempotentElem (hw'.mul_e L k)

end SmallIndexSubfactors
