/-
The quantum dimension of the simple highest weight modules of quantum `sl₂`.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.Sl2BlockCard

/-!
# The quantum dimension of the simple modules of quantum `sl₂`

In a sum of highest weight modules of quantum `sl₂`, at a parameter `s` that is not a root of
unity, the trace of `K_{-2ρ}` on the block of colour `μ` is
`v ^ (-μ) + v ^ (-μ + 2) + ⋯ + v ^ μ` with `v = s ^ 2`: the quantum dimension `[μ + 1]` of the
simple module of highest weight `μ`.
-/

namespace QuantumInvariant

open QuantumGroup CartanDatum

/-- In a sum of highest weight modules of quantum `sl₂`, at a parameter that is not a root of
unity, the trace of `K_{-2ρ}` on the block of the colour `μ` is the sum of the `v ^ (2 k - μ)`
for `k = 0, …, μ`, where `v = s ^ 2`: the quantum dimension `[μ + 1]` of `V_μ`. -/
theorem IsLinkValue.IsHighestWeightSum.sum_K_neg_twoRho_sl2 {K : Type*} [Field K] {s : Kˣ}
    (hs : ¬ IsOfFinOrder s) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K] Matrix ι ι K}
    {col : ι → Fin 1 → ℤ} (h : IsLinkValue.IsHighestWeightSum (typeA 1) s ρ col) (a : ι) :
    (∑ b, if col a = col b then
        ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho)) b b
      else 0) =
      ∑ k ∈ Finset.range ((col a 0).toNat + 1),
        ((s ^ (2 * (2 * (k : ℤ) - col a 0)) : Kˣ) : K) := by
  classical
  obtain ⟨n, y, hn, hysupp, hywt, hli, -⟩ := h.exists_string_sl2 hs a
  have hcard := h.card_sl2 hs a
  rw [hn, Int.toNat_natCast] at hcard
  rw [hn, Int.toNat_natCast]
  set T : Matrix ι ι K :=
    ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho))
  -- the matrix of `K_{-2ρ}` on the block, and its trace
  set TB : Matrix {b // col b = col a} {b // col b = col a} K :=
    T.submatrix Subtype.val Subtype.val
  have hL : (∑ b, if col a = col b then T b b else 0) = TB.trace := by
    have h1 : TB.trace = ∑ b : {b // col b = col a}, T b b := rfl
    have h2 : ∑ b ∈ Finset.univ.filter (fun b => col b = col a), T b b =
        ∑ b : {b // col b = col a}, T b b := Finset.sum_subtype _ (by simp) _
    rw [h1, ← h2, Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ => by simp only [eq_comm]
  -- the string, restricted to the block
  set y' : Fin (n + 1) → {b // col b = col a} → K := fun k b => y k b
  have hext : ∀ k, Function.ExtendByZero.linearMap K Subtype.val (y' k) = y k := by
    intro k
    funext b
    by_cases hb : col b = col a
    · exact Subtype.val_injective.extend_apply (y' k) 0 ⟨b, hb⟩
    · rw [hysupp k b hb]
      exact Function.extend_apply' (f := Subtype.val) (y' k) (0 : ι → K) b
        (by rintro ⟨c, hc⟩; exact hb (hc ▸ c.2))
  have hli' : LinearIndependent K y' := by
    refine LinearIndependent.of_comp (Function.ExtendByZero.linearMap K Subtype.val) ?_
    have hcomp : (Function.ExtendByZero.linearMap K Subtype.val) ∘ y' = y := funext hext
    rw [hcomp]
    exact hli
  -- the eigenvalues of `K_{-2ρ}` on the string
  have hexp : ∀ k : Fin (n + 1),
      (s ^ (typeA 1).index) ^ (∑ i, (-(typeA 1).twoRho) i * (((typeA 1).d i : ℤ) *
        (col a - ((k : ℕ) : ℤ) • (typeA 1).simpleRoot 0) i)) =
      s ^ (2 * (2 * ((k : ℕ) : ℤ) - (n : ℤ))) := by
    intro k
    have hd : (typeA 1).d 0 = 1 := rfl
    rw [index_typeA_one, Fin.sum_univ_one]
    simp only [Finsupp.coe_neg, Pi.neg_apply, twoRho_typeA_one, hd, Pi.sub_apply, Pi.smul_apply,
      CartanDatum.simpleRoot, (typeA 1).cartan_diag, hn, smul_eq_mul, Nat.cast_one]
    rw [← zpow_mul]
    congr 1
    ring
  have heig : ∀ k, TB.mulVec (y' k) =
      ((s ^ (2 * (2 * ((k : ℕ) : ℤ) - (n : ℤ))) : Kˣ) : K) • y' k := by
    intro k
    have h1 := K_mulVec_of_mem_weightVectors (hywt k) (-(typeA 1).twoRho)
    rw [hexp k] at h1
    funext b
    have h2 := congrFun h1 b
    have h3 : ∑ b' ∈ Finset.univ.filter (fun b => col b = col a), T b b' * y k b' =
        ∑ b' : {b // col b = col a}, T b b' * y k b' := Finset.sum_subtype _ (by simp) _
    calc TB.mulVec (y' k) b = ∑ b' : {b // col b = col a}, T b b' * y k b' := rfl
      _ = ∑ b' ∈ Finset.univ.filter (fun b => col b = col a), T b b' * y k b' :=
        h3.symm
      _ = ∑ b', T b b' * y k b' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b' _ => ?_
        split_ifs with hb'
        · rfl
        · rw [hysupp k b' hb', mul_zero]
      _ = (((s ^ (2 * (2 * ((k : ℕ) : ℤ) - (n : ℤ))) : Kˣ) : K) • y' k) b := h2
  -- the trace in the basis of the string
  have hfin : Fintype.card (Fin (n + 1)) = Module.finrank K ({b // col b = col a} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, hcard, Fintype.card_fin]
  set bas := basisOfLinearIndependentOfCardEqFinrank hli' hfin with hbas
  have hbas_apply : ∀ k, bas k = y' k := fun k => by
    rw [hbas, coe_basisOfLinearIndependentOfCardEqFinrank]
  have htr : TB.trace =
      ∑ k : Fin (n + 1), ((s ^ (2 * (2 * ((k : ℕ) : ℤ) - (n : ℤ))) : Kˣ) : K) := by
    rw [← Matrix.trace_toLin'_eq TB, LinearMap.trace_eq_matrix_trace K bas, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hbas_apply, Matrix.toLin'_apply, heig,
      map_smul, ← hbas_apply, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  rw [hL, htr, Finset.sum_range]

end QuantumInvariant
