import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The coloured sum of a plumbing tree as a quadratic exponential sum

For a tree `G` with weights `m` and a level `k`, the sum over colours `n ∈ {1, …, k-1}ⱽ` of
`∏_v [n_v]^(2 - deg v) ζ^(m_v (n_v² - 1)/4) · ∏_{edges vw} [n_v n_w]`, `ζ = exp (2πi/k)`, is a
multiple of the sum of `e(μMμ/4k) ∏_v (e(μ_v/2k) - e(-μ_v/2k))^(2 - deg v)` over the `μ` modulo
`2k` with no coordinate divisible by `k`: each colour is replaced by a colour with a sign, and
the sign vectors map two to one onto the signs of the edges, as `G` is a tree.

## Main results

* `SimpleGraph.IsTree.sum_signs`: summing over sign vectors a product over the edges.
* `Plumbing.colourSum_eq`: the coloured sum of a plumbing tree.
-/

noncomputable section

open Finset Matrix Complex

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A product over the ordered pairs of neighbours, as a product over the edges. -/
theorem prod_neighborFinset_eq_prod_edgeFinset {M : Type*} [CommMonoid M] (h : V → V → M) :
    ∏ v, ∏ w ∈ G.neighborFinset v, h v w =
      ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u w => h u w * h w u, fun _ _ => mul_comm _ _⟩ e := by
  have hdarts : ∏ v, ∏ w ∈ G.neighborFinset v, h v w = ∏ d : G.Dart, h d.fst d.snd := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x hx => ⟨(x.1, x.2), by simpa using hx⟩) (fun _ _ => mem_univ _)
      (fun x _ y _ hxy => ?_) (fun d _ => ⟨⟨d.fst, d.snd⟩, by simp [d.adj], rfl⟩)
      fun _ _ => rfl
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    simp only [Dart.ext_iff, Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    rfl
  rw [hdarts, ← prod_fiberwise_of_maps_to (g := fun d : G.Dart => d.edge)
    (t := G.edgeFinset) fun d _ => mem_edgeFinset.2 d.edge_mem]
  refine prod_congr rfl fun e he => ?_
  induction e using Sym2.inductionOn with
  | hf u w =>
    rw [show s(u, w) = (⟨(u, w), mem_edgeFinset.1 he⟩ : G.Dart).edge from rfl, Dart.edge_fiber,
      prod_pair (Dart.symm_ne _).symm]
    rfl

/-- A sum over the ordered pairs of neighbours, as a sum over the edges. -/
theorem sum_neighborFinset_eq_sum_edgeFinset {M : Type*} [AddCommMonoid M] (h : V → V → M) :
    ∑ v, ∑ w ∈ G.neighborFinset v, h v w =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u w => h u w + h w u, fun _ _ => add_comm _ _⟩ e := by
  apply Multiplicative.ofAdd.injective
  simp only [ofAdd_sum]
  rw [prod_neighborFinset_eq_prod_edgeFinset G fun u w => Multiplicative.ofAdd (h u w)]
  refine prod_congr rfl fun e _ => ?_
  induction e using Sym2.inductionOn with
  | hf u w => rfl

variable {G}

/-- For a tree, the sum over sign vectors of a product over the edges of a function of the
product of the two signs at the ends is twice the product over the edges of the sum of its two
values: a sign vector is its sign at one vertex and the signs of the edges. -/
theorem IsTree.sum_signs (hG : G.IsTree) {R : Type*} [CommSemiring R]
    (g : Sym2 V → ℤˣ → R) :
    ∑ σ : V → ℤˣ, ∏ e ∈ G.edgeFinset,
        g e (Sym2.lift ⟨fun u w => σ u * σ w, fun _ _ => mul_comm _ _⟩ e) =
      2 * ∏ e ∈ G.edgeFinset, (g e 1 + g e (-1)) := by
  classical
  obtain ⟨r⟩ := hG.connected.nonempty
  let τ : (V → ℤˣ) → Sym2 V → ℤˣ := fun σ =>
    Sym2.lift ⟨fun u w => σ u * σ w, fun _ _ => mul_comm _ _⟩
  let Φ : (V → ℤˣ) → ℤˣ × (G.edgeSet → ℤˣ) := fun σ => (σ r, fun e => τ σ e)
  have hinj : Function.Injective Φ := fun σ σ' h => funext fun v => by
    obtain ⟨p⟩ := hG.connected.preconnected r v
    have hr : σ r = σ' r := congrArg Prod.fst h
    have hτ : ∀ {u w}, G.Adj u w → σ u * σ w = σ' u * σ' w := fun {u w} ha =>
      congrFun (congrArg Prod.snd h) ⟨s(u, w), ha⟩
    clear h
    induction p with
    | nil => exact hr
    | cons ha p ih =>
      refine ih ?_
      have := hτ ha
      rw [hr] at this
      exact mul_left_cancel this
  have hcard : Fintype.card (V → ℤˣ) = Fintype.card (ℤˣ × (G.edgeSet → ℤˣ)) := by
    simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_units_int]
    rw [← hG.card_edgeFinset, pow_succ', edgeFinset, Set.toFinset_card]
  have hbij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  have hprod : ∀ F : Sym2 V → R, ∏ e ∈ G.edgeFinset, F e = ∏ e : G.edgeSet, F e := fun F =>
    Finset.prod_subtype _ (fun e => mem_edgeFinset) F
  calc ∑ σ : V → ℤˣ, ∏ e ∈ G.edgeFinset, g e (τ σ e)
      = ∑ σ : V → ℤˣ, ∏ e : G.edgeSet, g e ((Φ σ).2 e) := sum_congr rfl fun σ _ => hprod _
    _ = ∑ x : ℤˣ × (G.edgeSet → ℤˣ), ∏ e : G.edgeSet, g e (x.2 e) :=
      hbij.sum_comp fun x : ℤˣ × (G.edgeSet → ℤˣ) => ∏ e : G.edgeSet, g e (x.2 e)
    _ = 2 * ∑ t : G.edgeSet → ℤˣ, ∏ e : G.edgeSet, g e (t e) := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [sum_const, card_univ, Fintype.card_units_int, nsmul_eq_mul,
        Nat.cast_ofNat]
    _ = 2 * ∏ e ∈ G.edgeFinset, (g e 1 + g e (-1)) := by
      rw [hprod, ← Fintype.prod_sum]
      congr 1
      refine prod_congr rfl fun e _ => ?_
      rw [show (univ : Finset ℤˣ) = {1, -1} from rfl, sum_pair (by decide)]

end SimpleGraph

namespace Plumbing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The numerator `e(j/2k) - e(-j/2k)` of the quantum integer `[j]` at `ζ = exp (2πi/k)`. -/
def quantumSine (k : ℕ) (j : ℤ) : ℂ :=
  cexp (Real.pi * I * j / k) - cexp (-(Real.pi * I * j / k))

/-- The numerator of the quantum integer is odd. -/
theorem quantumSine_neg (k : ℕ) (j : ℤ) : quantumSine k (-j) = -quantumSine k j := by
  simp only [quantumSine, Int.cast_neg, mul_neg, neg_div, neg_neg, neg_sub]

/-- The numerator of the quantum integer has period `2k`. -/
theorem quantumSine_add_mul {k : ℕ} (hk : k ≠ 0) (j x : ℤ) :
    quantumSine k (j + 2 * k * x) = quantumSine k j := by
  have h : ∀ z : ℤ, cexp ((z : ℂ) * (2 * Real.pi * I)) = 1 := fun z =>
    Complex.exp_int_mul_two_pi_mul_I z
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  simp only [quantumSine]
  rw [show Real.pi * I * ((j + 2 * k * x : ℤ) : ℂ) / k =
      Real.pi * I * j / k + (x : ℂ) * (2 * Real.pi * I) by push_cast; field_simp,
    Complex.exp_add, h, mul_one, neg_add, Complex.exp_add,
    show -((x : ℂ) * (2 * Real.pi * I)) = ((-x : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
    h, mul_one]

/-- The numerator of the quantum integer vanishes at the multiples of `k`. -/
theorem quantumSine_eq_zero_iff {k : ℕ} (hk : k ≠ 0) (j : ℤ) :
    quantumSine k j = 0 ↔ (k : ℤ) ∣ j := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [quantumSine, sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h : (2 * (Real.pi * I)) * ((j : ℂ) / k) = (2 * (Real.pi * I)) * z := by
      linear_combination hz
    have h' := mul_left_cancel₀ (mul_ne_zero two_ne_zero
      (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)) h
    rw [div_eq_iff hk'] at h'
    exact_mod_cast h'.trans (mul_comm _ _)
  · rintro ⟨z, rfl⟩
    exact ⟨z, by push_cast; field_simp; ring⟩

/-- The numerator of the quantum integer `[1]` is not zero for `k ≥ 2`. -/
theorem quantumSine_one_ne_zero {k : ℕ} (hk : 2 ≤ k) : quantumSine k 1 ≠ 0 := fun h => by
  have := Int.le_of_dvd one_pos ((quantumSine_eq_zero_iff (by omega) 1).1 h)
  omega

section Tree

variable (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℤ)

/-- The quadratic form of the plumbing matrix: the weighted squares plus twice the edge terms. -/
theorem dotProduct_plumbingMatrix (μ : V → ℤ) :
    μ ⬝ᵥ (diagonal m + G.adjMatrix ℤ) *ᵥ μ =
      ∑ v, m v * μ v ^ 2 +
        2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u w => μ u * μ w, fun _ _ => mul_comm _ _⟩ e := by
  rw [add_mulVec, dotProduct_add]
  congr 1
  · simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun v _ => by ring
  · have h := G.sum_neighborFinset_eq_sum_edgeFinset fun u w => μ u * μ w
    simp only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply, mul_sum]
    rw [h]
    refine sum_congr rfl fun e _ => ?_
    induction e using Sym2.inductionOn with
    | hf u w => simp only [Sym2.lift_mk]; ring

/-- The summand `e(μMμ/4k) ∏_v (e(μ_v/2k) - e(-μ_v/2k))^(2 - deg v)` has period `2k`. -/
theorem quadraticTerm_add_mul {k : ℕ} (hk : k ≠ 0) (μ x : V → ℤ) :
    cexp (2 * Real.pi * I *
        ((((μ + (2 * k : ℤ) • x) ⬝ᵥ (diagonal m + G.adjMatrix ℤ) *ᵥ
          (μ + (2 * k : ℤ) • x) : ℤ) : ℂ) / (4 * k))) *
        ∏ v, quantumSine k ((μ + (2 * k : ℤ) • x) v) ^ (2 - (G.degree v : ℤ)) =
      cexp (2 * Real.pi * I * (((μ ⬝ᵥ (diagonal m + G.adjMatrix ℤ) *ᵥ μ : ℤ) : ℂ) / (4 * k))) *
        ∏ v, quantumSine k (μ v) ^ (2 - (G.degree v : ℤ)) := by
  set M := diagonal m + G.adjMatrix ℤ with hMdef
  have hM : M.IsSymm := (isSymm_diagonal m).add (G.isSymm_adjMatrix)
  have hsym : x ⬝ᵥ M *ᵥ μ = μ ⬝ᵥ M *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  congr 1
  · rw [show 2 * Real.pi * I *
        ((((μ + (2 * k : ℤ) • x) ⬝ᵥ M *ᵥ (μ + (2 * k : ℤ) • x) : ℤ) : ℂ) / (4 * k)) =
        2 * Real.pi * I * (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k)) +
          ((μ ⬝ᵥ M *ᵥ x + k * (x ⬝ᵥ M *ᵥ x) : ℤ) : ℂ) * (2 * Real.pi * I) by
        simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hsym]
        push_cast
        field_simp
        ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · exact prod_congr rfl fun v _ => by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, quantumSine_add_mul hk]

variable {G}

/-- **The coloured sum of a plumbing tree**: the sum over colours in `{1, …, k-1}` equals
`e(-∑ m/4k) / (2 (e(1/2k) - e(-1/2k))^(s+1))` times the sum over the vectors modulo `2k` with no
coordinate divisible by `k`. -/
theorem colourSum_eq (hG : G.IsTree) {k : ℕ} (hk : 2 ≤ k) :
    ∑ n ∈ Fintype.piFinset fun _ : V => Finset.Ico (1 : ℤ) k,
        (∏ v, (quantumSine k (n v) / quantumSine k 1) ^ (2 - (G.degree v : ℤ)) *
            cexp (2 * Real.pi * I / k * ((m v : ℂ) * ((n v : ℂ) ^ 2 - 1) / 4))) *
          ∏ e ∈ G.edgeFinset, Sym2.lift
            ⟨fun u w => quantumSine k (n u * n w) / quantumSine k 1,
              fun u w => by simp only [mul_comm (n u)]⟩ e =
      cexp (2 * Real.pi * I * (-(∑ v, (m v : ℂ)) / (4 * k))) /
          (2 * quantumSine k 1 ^ (Fintype.card V + 1)) *
        ∑ μ ∈ Fintype.piFinset fun _ : V =>
            (Finset.Ico (0 : ℤ) (2 * k)).filter fun j => ¬(k : ℤ) ∣ j,
          cexp (2 * Real.pi * I *
              (((μ ⬝ᵥ (diagonal m + G.adjMatrix ℤ) *ᵥ μ : ℤ) : ℂ) / (4 * k))) *
            ∏ v, quantumSine k (μ v) ^ (2 - (G.degree v : ℤ)) := by
  classical
  set D := quantumSine k 1 with hDdef
  have hD : D ≠ 0 := quantumSine_one_ne_zero hk
  have hk0 : k ≠ 0 := by omega
  set M := diagonal m + G.adjMatrix ℤ with hMdef
  set F : (V → ℤ) → ℂ := fun μ =>
    cexp (2 * Real.pi * I * (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k))) *
      ∏ v, quantumSine k (μ v) ^ (2 - (G.degree v : ℤ)) with hF
  set N := Fintype.piFinset fun _ : V => Finset.Ico (1 : ℤ) k with hN
  have hmem : ∀ {n : V → ℤ}, n ∈ N → ∀ v, 1 ≤ n v ∧ n v < k := fun {n} hn v =>
    Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hn v)
  -- the residues are the signed colours
  have hres : ∑ μ ∈ Fintype.piFinset fun _ : V =>
      (Finset.Ico (0 : ℤ) (2 * k)).filter fun j => ¬(k : ℤ) ∣ j, F μ =
      ∑ n ∈ N, ∑ σ : V → ℤˣ, F fun v => (σ v : ℤ) * n v := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij' (fun p v => ((p.2 v : ℤ) * p.1 v) % (2 * k))
      (fun μ => (fun v => if μ v < k then μ v else 2 * k - μ v,
        fun v => if μ v < k then 1 else -1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, σ⟩ hp
      refine Fintype.mem_piFinset.2 fun v => Finset.mem_filter.2 ⟨Finset.mem_Ico.2
        ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, fun hdvd => ?_⟩
      have hn : 1 ≤ n v ∧ n v < k := hmem (Finset.mem_product.1 hp).1 v
      rw [← dvd_iff_dvd_of_dvd_sub
        ((dvd_mul_left (k : ℤ) 2).trans (Int.dvd_self_sub_emod)),
        Units.dvd_mul_left] at hdvd
      dsimp only at hdvd
      exact absurd (Int.le_of_dvd (by omega) hdvd) (by omega)
    · intro μ hμ
      refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun v => ?_, mem_univ _⟩
      obtain ⟨h, hndvd⟩ := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hμ v)
      have h0 : μ v ≠ 0 := fun h' => hndvd (h' ▸ dvd_zero _)
      have h1 : μ v ≠ k := fun h' => hndvd (h' ▸ dvd_rfl)
      rw [Finset.mem_Ico] at h ⊢
      dsimp only
      split_ifs <;> omega
    · rintro ⟨n, σ⟩ hp
      refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;>
        · have hn : 1 ≤ n v ∧ n v < k := hmem (Finset.mem_product.1 hp).1 v
          dsimp only
          rcases Int.units_eq_one_or (σ v) with h | h
          · simp only [h, Units.val_one, one_mul]
            rw [Int.emod_eq_of_lt (by omega) (by omega), if_pos (by omega)]
          · simp only [h, Units.val_neg, Units.val_one, neg_mul, one_mul]
            rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega),
              if_neg (by omega)]
            try omega
    · intro μ hμ
      funext v
      obtain ⟨h, -⟩ := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hμ v)
      rw [Finset.mem_Ico] at h
      dsimp only
      split_ifs with hlt
      · rw [Units.val_one, one_mul, Int.emod_eq_of_lt h.1 h.2]
      · rw [Units.val_neg, Units.val_one, neg_mul, one_mul, neg_sub, Int.sub_emod_right,
          Int.emod_eq_of_lt h.1 h.2]
    · rintro ⟨n, σ⟩ _
      rw [hF]
      refine Eq.trans (congrArg F (funext fun v => ?_))
        (quadraticTerm_add_mul G m hk0 _ fun v => ((σ v : ℤ) * n v) / (2 * k))
      exact (Int.emod_add_mul_ediv _ _).symm
  -- the sum over the signs
  have hsigns : ∀ n : V → ℤ, ∑ σ : V → ℤˣ, F (fun v => (σ v : ℤ) * n v) =
      2 * ((∏ v, quantumSine k (n v) ^ (2 - (G.degree v : ℤ)) *
          cexp (2 * Real.pi * I / k * ((m v : ℂ) * (n v : ℂ) ^ 2 / 4))) *
        ∏ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun u w => quantumSine k (n u * n w), fun u w => by simp only [mul_comm (n u)]⟩ e) := by
    intro n
    let g : Sym2 V → ℤˣ → ℂ := fun e t => Sym2.lift
      ⟨fun u w => ((t : ℤ) : ℂ) * cexp (((t : ℤ) : ℂ) * (Real.pi * I * (n u * n w : ℤ) / k)),
        fun u w => by simp only [mul_comm (n u)]⟩ e
    have hg : ∀ e, g e 1 + g e (-1) = Sym2.lift
        ⟨fun u w => quantumSine k (n u * n w), fun u w => by simp only [mul_comm (n u)]⟩ e :=
      fun e => by
        induction e using Sym2.inductionOn with
        | hf u w => simp [g, quantumSine, sub_eq_add_neg]
    rw [← prod_congr rfl fun e _ => hg e, mul_left_comm 2, ← hG.sum_signs g, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    set τ : Sym2 V → ℤˣ := Sym2.lift ⟨fun u w => σ u * σ w, fun _ _ => mul_comm _ _⟩ with hτ
    have hpow : ∀ v, quantumSine k ((σ v : ℤ) * n v) ^ (2 - (G.degree v : ℤ)) =
        ((σ v : ℤ) : ℂ) ^ G.degree v * quantumSine k (n v) ^ (2 - (G.degree v : ℤ)) := fun v => by
      rcases Int.units_eq_one_or (σ v) with h | h <;>
        simp only [h, Units.val_one, Units.val_neg, one_mul, neg_mul, Int.cast_one, one_pow,
          Int.cast_neg, quantumSine_neg]
      rw [neg_eq_neg_one_mul, mul_zpow, zpow_sub₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast]
      rcases neg_one_pow_eq_or ℂ (G.degree v) with hd | hd <;> norm_num [hd]
    have hdeg : ∏ v, ((σ v : ℤ) : ℂ) ^ G.degree v =
        ∏ e ∈ G.edgeFinset, ((τ e : ℤ) : ℂ) := by
      have h := G.prod_neighborFinset_eq_prod_edgeFinset fun u _ => ((σ u : ℤ) : ℂ)
      simp only [prod_const, SimpleGraph.card_neighborFinset_eq_degree] at h
      rw [h]
      refine prod_congr rfl fun e _ => ?_
      induction e using Sym2.inductionOn with
      | hf u w => simp [τ]
    have hexp : cexp (2 * Real.pi * I *
        ((((fun v => (σ v : ℤ) * n v) ⬝ᵥ M *ᵥ fun v => (σ v : ℤ) * n v : ℤ) : ℂ) / (4 * k))) =
        (∏ v, cexp (2 * Real.pi * I / k * ((m v : ℂ) * (n v : ℂ) ^ 2 / 4))) *
          ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u w =>
            cexp ((((σ u * σ w : ℤˣ) : ℤ) : ℂ) * (Real.pi * I * (n u * n w : ℤ) / k)),
            fun u w => by simp only [mul_comm (σ u), mul_comm (n u)]⟩ e := by
      rw [hMdef, dotProduct_plumbingMatrix, ← Complex.exp_sum]
      push_cast
      rw [add_div, mul_add, Complex.exp_add]
      congr 1
      · rw [Finset.sum_div, mul_sum]
        refine congrArg cexp (sum_congr rfl fun v _ => ?_)
        rcases Int.units_eq_one_or (σ v) with h | h <;> simp [h] <;> ring
      · rw [mul_div_assoc', mul_comm (2 : ℂ) (∑ _ ∈ _, _), ← mul_assoc, mul_sum, sum_mul, sum_div,
          Complex.exp_sum]
        refine prod_congr rfl fun e _ => ?_
        induction e using Sym2.inductionOn with
        | hf u w =>
          simp only [Sym2.lift_mk]
          congr 1
          push_cast
          ring
    rw [hF]
    simp only
    rw [prod_congr rfl fun v _ => hpow v, prod_mul_distrib, hdeg, hexp, prod_mul_distrib]
    have hsplit : ∏ e ∈ G.edgeFinset, g e (τ e) =
        (∏ e ∈ G.edgeFinset, ((τ e : ℤ) : ℂ)) *
          ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u w =>
            cexp ((((σ u * σ w : ℤˣ) : ℤ) : ℂ) * (Real.pi * I * (n u * n w : ℤ) / k)),
            fun u w => by simp only [mul_comm (σ u), mul_comm (n u)]⟩ e := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun e _ => ?_
      induction e using Sym2.inductionOn with
      | hf u w => simp [g, τ]
    rw [hsplit]
    ring
  -- the normalising powers
  have hzp : ∀ (s : Finset V) (z : V → ℤ), ∏ v ∈ s, D ^ z v = D ^ ∑ v ∈ s, z v := fun s z => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, sum_insert ha, zpow_add₀ hD, ih]
  have hDpow : (∏ v, D ^ (2 - (G.degree v : ℤ))) * D ^ G.edgeFinset.card =
      D ^ (Fintype.card V + 1) := by
    have hd := G.sum_degrees_eq_twice_card_edges
    have he := hG.card_edgeFinset
    rw [hzp, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hD]
    congr 1
    rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_sum, hd, nsmul_eq_mul]
    push_cast
    omega
  have hterm : ∀ n : V → ℤ,
      (∏ v, (quantumSine k (n v) / D) ^ (2 - (G.degree v : ℤ)) *
          cexp (2 * Real.pi * I / k * ((m v : ℂ) * ((n v : ℂ) ^ 2 - 1) / 4))) *
        ∏ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun u w => quantumSine k (n u * n w) / D, fun u w => by simp only [mul_comm (n u)]⟩ e =
      cexp (2 * Real.pi * I * (-(∑ v, (m v : ℂ)) / (4 * k))) / (2 * D ^ (Fintype.card V + 1)) *
        ∑ σ : V → ℤˣ, F (fun v => (σ v : ℤ) * n v) := by
    intro n
    have he : ∀ e, Sym2.lift
        ⟨fun u w => quantumSine k (n u * n w) / D, fun u w => by simp only [mul_comm (n u)]⟩ e =
        Sym2.lift ⟨fun u w => quantumSine k (n u * n w), fun u w => by simp only [mul_comm (n u)]⟩ e /
          D := fun e => by
      induction e using Sym2.inductionOn with
      | hf u w => rfl
    have hexp : ∏ v, cexp (2 * Real.pi * I / k * ((m v : ℂ) * ((n v : ℂ) ^ 2 - 1) / 4)) =
        (∏ v, cexp (2 * Real.pi * I / k * ((m v : ℂ) * (n v : ℂ) ^ 2 / 4))) *
          cexp (2 * Real.pi * I * (-(∑ v, (m v : ℂ)) / (4 * k))) := by
      rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      rw [← sum_neg_distrib, Finset.sum_div, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    simp only [div_zpow, prod_mul_distrib, prod_div_distrib, prod_congr rfl fun e _ => he e,
      prod_const, hexp, hsigns]
    rw [← hDpow]
    ring
  rw [hres, mul_sum]
  exact sum_congr rfl fun n _ => hterm n

end Tree

end Plumbing

end
