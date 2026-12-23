/-
The skew derivations of the positive part of a quantum group are skew derivations: product
rules, and the kernels are subalgebras.
-/
import Canon.Lemmas.QuantumGroup.PBW.Lowering

/-!
# Product rules for the skew derivations of the positive part

Let `U = U_q(𝔤)` for a root datum `R`, with `q` no root of unity, and assume that the kernel of
`x ↦ x⁺ = Words.eval E x` is the radical of the form on words (hypothesis `hker`).  The operators
`Uq.derRU j`, `Uq.derLU j` of `Canon.Lemmas.QuantumGroup.PBW.Positive` satisfy on the positive
part `U⁺` the rules

* `derR j (u v) = u · derR j v + derR j u · K_j v K_j⁻¹` (`Uq.derRU_mul`),
* `derL j (u v) = derL j u · v + K_j u K_j⁻¹ · derL j v` (`Uq.derLU_mul`),

and kill the unit (`Uq.derRU_one'`, `Uq.derLU_one`).  Hence their kernels in `U⁺` contain `1` and
are stable under multiplication (`Uq.one_mem_kerR`, `Uq.mul_mem_kerR`, `Uq.one_mem_kerL`,
`Uq.mul_mem_kerL`).
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}

omit [DecidableEq I] in
/-- The product of the generators `E i` along a word lies in the positive part. -/
theorem prod_map_E_mem_posSub (w : List I) : (w.map (E k q R)).prod ∈ posSub q R :=
  ⟨Finsupp.single w 1, by rw [Words.eval_single, one_smul]⟩

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hker : ∀ x : List I →₀ k, Words.eval (k := k) (E k q R) x = 0 ↔ x ∈ Words.radical q C)
include hq hker

/-- The skew derivations `derR j` kill the unit. -/
theorem derRU_one' (j : I) : derRU q R j (1 : Uq k q R) = 0 := by
  have h := derRU_eval hq hker j (Finsupp.single [] (1 : k))
  rw [Words.eval_single, List.map_nil, List.prod_nil, one_smul] at h
  rw [h, Words.derR_single, Words.derRWord, smul_zero, map_zero]

/-- The skew derivations `derL j` kill the unit. -/
theorem derLU_one (j : I) : derLU q R j (1 : Uq k q R) = 0 := by
  have h := derLU_eval hq hker j (Finsupp.single [] (1 : k))
  rw [Words.eval_single, List.map_nil, List.prod_nil, one_smul] at h
  rw [h, Words.derL_single, Words.derLWord, smul_zero, map_zero]

/-- The product rule `derR j (u v) = u · derR j v + derR j u · K_j v K_j⁻¹` on the positive
part. -/
theorem derRU_mul (j : I) {u v : Uq k q R} (hu : u ∈ posSub q R) (hv : v ∈ posSub q R) :
    derRU q R j (u * v) = u * derRU q R j v + derRU q R j u * conjK q R (R.root j) v := by
  obtain ⟨x, rfl⟩ := hu
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, zero_mul, add_zero]
  | add x y hx hy =>
    rw [map_add, add_mul, map_add, hx, hy, map_add, add_mul, add_mul]
    abel
  | single w c =>
    rw [Words.eval_single, smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, smul_mul_assoc,
      ← smul_add]
    congr 1
    induction w with
    | nil =>
      rw [List.map_nil, List.prod_nil, one_mul, one_mul, derRU_one' hq hker, zero_mul, add_zero]
    | cons i w ih =>
      have hw := prod_map_E_mem_posSub (k := k) (q := q) (R := R) w
      rw [List.map_cons, List.prod_cons, mul_assoc,
        derRU_E_mul hq hker j i (mul_mem_posSub hw hv), ih, derRU_E_mul hq hker j i hw, map_mul,
        add_mul, mul_add, mul_assoc, mul_assoc]
      split_ifs
      · abel
      · rw [zero_mul]; abel

/-- The product rule `derL j (u v) = derL j u · v + K_j u K_j⁻¹ · derL j v` on the positive
part. -/
theorem derLU_mul (j : I) {u v : Uq k q R} (hu : u ∈ posSub q R) (hv : v ∈ posSub q R) :
    derLU q R j (u * v) = derLU q R j u * v + conjK q R (R.root j) u * derLU q R j v := by
  obtain ⟨x, rfl⟩ := hu
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, zero_mul, add_zero]
  | add x y hx hy =>
    rw [map_add, add_mul, map_add, hx, hy, map_add, map_add, add_mul, add_mul]
    abel
  | single w c =>
    rw [Words.eval_single, smul_mul_assoc, map_smul, map_smul, map_smul, smul_mul_assoc,
      smul_mul_assoc, ← smul_add]
    congr 1
    induction w with
    | nil =>
      rw [List.map_nil, List.prod_nil, one_mul, derLU_one hq hker, zero_mul, zero_add, map_one,
        one_mul]
    | cons i w ih =>
      have hw := prod_map_E_mem_posSub (k := k) (q := q) (R := R) w
      have hp : R.pairing i (R.root j) = C.pairing j i := R.pairing_root j i
      rw [List.map_cons, List.prod_cons, mul_assoc,
        derLU_E_mul hq hker j i (mul_mem_posSub hw hv), ih, derLU_E_mul hq hker j i hw, map_mul,
        conjK_E, hp, add_mul, mul_add, smul_add]
      simp only [smul_mul_assoc, mul_assoc]
      split_ifs
      · abel
      · rw [zero_mul]; abel

/-- The unit lies in the kernel of `derR i`. -/
theorem one_mem_kerR (i : I) : (1 : Uq k q R) ∈ kerR q R i :=
  ⟨one_mem_posSub, derRU_one' hq hker i⟩

/-- The kernel of `derR i` in the positive part is stable under multiplication. -/
theorem mul_mem_kerR (i : I) {u v : Uq k q R} (hu : u ∈ kerR q R i) (hv : v ∈ kerR q R i) :
    u * v ∈ kerR q R i := by
  have hu2 : derRU q R i u = 0 := hu.2
  have hv2 : derRU q R i v = 0 := hv.2
  refine ⟨mul_mem_posSub hu.1 hv.1, ?_⟩
  show derRU q R i (u * v) = 0
  rw [derRU_mul hq hker i hu.1 hv.1, hu2, hv2, mul_zero, zero_mul, add_zero]

/-- The unit lies in the kernel of `derL i`. -/
theorem one_mem_kerL (i : I) : (1 : Uq k q R) ∈ kerL q R i :=
  ⟨one_mem_posSub, derLU_one hq hker i⟩

/-- The kernel of `derL i` in the positive part is stable under multiplication. -/
theorem mul_mem_kerL (i : I) {u v : Uq k q R} (hu : u ∈ kerL q R i) (hv : v ∈ kerL q R i) :
    u * v ∈ kerL q R i := by
  have hu2 : derLU q R i u = 0 := hu.2
  have hv2 : derLU q R i v = 0 := hv.2
  refine ⟨mul_mem_posSub hu.1 hv.1, ?_⟩
  show derLU q R i (u * v) = 0
  rw [derLU_mul hq hker i hu.1 hv.1, hu2, hv2, mul_zero, zero_mul, add_zero]

end Uq

end QuantumGroup
