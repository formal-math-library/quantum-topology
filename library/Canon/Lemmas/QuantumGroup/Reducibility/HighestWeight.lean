/-
Highest weight vectors for operators satisfying the relations of a quantised enveloping algebra.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.Commutation
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Highest weight vectors

Let `e f : I → End V` and `g : Λ → End V` be operators on a vector space that satisfy the
relations of `U_q(𝔤)` other than the Serre relations, and let `v` be a joint eigenvector of the
`g (root i)` that is killed by all `e i` (a highest weight vector).  We study the vectors
`f_{j₁} ⋯ f_{jₙ} v`:

* `g_apply_prod_f`, `g_root_apply_prod_f`: they are eigenvectors of the `g μ`;
* `e_apply_prod_f_mem`: their span is stable under the `e i`;
* `casimir_apply_prod_f`: an operator `Ω` with `Ω f_i = f_i Ω g_i ^ 2` and `Ω v = v` multiplies
  them by the scalar `casEig`;
* `casEig_eq_zpow`, `casExp_pos`, `casExp_add_pos`: when the eigenvalues of `v` are, up to
  sign, powers of the `q_i`, that scalar is a power of `q` whose exponent `casExp` satisfies two
  positivity properties; they are the arithmetic heart of complete reducibility.
-/

namespace QuantumGroup

namespace Words

open Triangular

section operators

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ} {V : Type*} [AddCommGroup V] [Module k V]
  {e f : I → Module.End k V} {g : Λ → Module.End k V}

/-- On an eigenvector of `g μ`, the operator `g (-μ)` acts by the inverse scalar. -/
theorem g_neg_apply (h : IsPreRep (preDatum q R) e f g) {μ : Λ} {v : V} {c : k}
    (hv : g μ v = c • v) : g (-μ) v = c⁻¹ • v := by
  have h1 : g (-μ) (g μ v) = v := by
    rw [← Module.End.mul_apply, g_neg_mul_g h, Module.End.one_apply]
  rw [hv, map_smul] at h1
  by_cases hc : c = 0
  · have hv0 : v = 0 := by rw [← h1, hc, zero_smul]
    rw [hv0, map_zero, smul_zero]
  · calc g (-μ) v = c⁻¹ • c • g (-μ) v := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • v := by rw [h1]

/-- A word in the `f`s applied to an eigenvector of `g μ` is an eigenvector of `g μ`. -/
theorem g_apply_prod_f (h : IsPreRep (preDatum q R) e f g) (μ : Λ) (w : List I) {v : V} {c : k}
    (hv : g μ v = c • v) :
    g μ ((w.map f).prod v) =
      (((q ^ (-(w.map fun j => R.pairing j μ).sum) : kˣ) : k) * c) • (w.map f).prod v := by
  rw [← Module.End.mul_apply, g_mul_prod_f h, LinearMap.smul_apply, Module.End.mul_apply, hv,
    map_smul, smul_smul]

/-- A word in the `f`s applied to an eigenvector of `g_i` is an eigenvector of `g_i`; the
eigenvalue is multiplied by `q ^ (-(α_i | ν))`. -/
theorem g_root_apply_prod_f (h : IsPreRep (preDatum q R) e f g) (i : I) (w : List I) {v : V}
    {c : k} (hv : g (R.root i) v = c • v) :
    g (R.root i) ((w.map f).prod v) = (((q ^ (-pair C i w) : kˣ) : k) * c) • (w.map f).prod v := by
  rw [g_apply_prod_f h _ w hv, sum_pairing_root]

/-- The span of the words in the `f`s applied to a highest weight vector is stable under the
`e i`. -/
theorem e_apply_prod_f_mem (h : IsPreRep (preDatum q R) e f g) {v : V} {c : I → k}
    (hv : ∀ i, g (R.root i) v = c i • v) (he : ∀ i, e i v = 0) (i : I) (w : List I) :
    e i ((w.map f).prod v) ∈ Submodule.span k (Set.range fun w : List I => (w.map f).prod v) := by
  classical
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, Module.End.one_apply, he i]
    exact Submodule.zero_mem _
  | cons j w ih =>
    have hf : ∀ x ∈ Submodule.span k (Set.range fun w : List I => (w.map f).prod v),
        f j x ∈ Submodule.span k (Set.range fun w : List I => (w.map f).prod v) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w', rfl⟩ := hx
        exact Submodule.subset_span ⟨j :: w', by
          simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    have h1 : e i ((List.map f (j :: w)).prod v) =
        f j (e i ((w.map f).prod v)) + (e i * f j - f j * e i) ((w.map f).prod v) := by
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.sub_apply]
      abel
    rw [h1, e_mul_f_sub_ite h]
    refine Submodule.add_mem _ (hf _ ih) ?_
    split_ifs with hji
    · subst hji
      have hw := g_root_apply_prod_f h j w (hv j)
      rw [LinearMap.smul_apply, LinearMap.sub_apply, hw, g_neg_apply h hw]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)))
    · rw [LinearMap.zero_apply]
      exact Submodule.zero_mem _

/-- The scalar by which the Casimir operator acts on a word in the `f`s applied to a highest
weight vector with eigenvalues `c`. -/
noncomputable def casEig (q : kˣ) (C : CartanDatum I) (c : I → k) : List I → k
  | [] => 1
  | j :: w => (((q ^ (-pair C j w) : kˣ) : k) * c j) ^ 2 * casEig q C c w

/-- An operator `Ω` with `Ω f_i = f_i Ω g_i ^ 2` that fixes a joint eigenvector `v` of the `g_i`
acts on the words in the `f`s applied to `v` by the scalars `casEig`. -/
theorem casimir_apply_prod_f (h : IsPreRep (preDatum q R) e f g) {Ω : Module.End k V}
    (hΩ : ∀ i, Ω * f i = f i * Ω * (g (R.root i) * g (R.root i))) {v : V} {c : I → k}
    (hv : ∀ i, g (R.root i) v = c i • v) (hΩv : Ω v = v) (w : List I) :
    Ω ((w.map f).prod v) = casEig q C c w • (w.map f).prod v := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, Module.End.one_apply, hΩv, casEig, one_smul]
  | cons j w ih =>
    have hw := g_root_apply_prod_f h j w (hv j)
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ← Module.End.mul_apply Ω, hΩ j,
      Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, hw, map_smul, hw, smul_smul,
      map_smul, ih, map_smul, map_smul, smul_smul, casEig]
    congr 1
    ring

end operators

section exponent

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The exponent of the power of `q` by which the Casimir operator acts on a word in the `f`s
applied to a highest weight vector of weight `m`. -/
def casExp (C : CartanDatum I) (m : I → ℤ) : List I → ℤ
  | [] => 0
  | j :: w => 2 * ((C.d j : ℤ) * m j - pair C j w) + casExp C m w

/-- If the squares of the eigenvalues `c i` are the powers `q ^ (2 d_i m_i)`, the Casimir scalar
is `q ^ casExp`. -/
theorem casEig_eq_zpow {c : I → k} {m : I → ℤ}
    (hc : ∀ j, c j ^ 2 = ((q ^ (2 * ((C.d j : ℤ) * m j)) : kˣ) : k)) (w : List I) :
    casEig q C c w = ((q ^ casExp C m w : kˣ) : k) := by
  induction w with
  | nil => rw [casEig, casExp, zpow_zero, Units.val_one]
  | cons j w ih =>
    rw [casEig, casExp, ih, mul_pow, hc j, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 2
    push_cast
    ring

/-- Auxiliary form of `casExp_eq`, with the ambient word kept fixed. -/
theorem sum_map_pair_cons (F : I → ℤ) (i : I) (w w' : List I) :
    (w.map fun j => F j - pair C j (i :: w')).sum =
      (w.map fun j => F j - pair C j w').sum - pair C i w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, pair_cons, pair_cons,
      pairing_comm C a i]
    ring

/-- A closed formula for the exponent of the Casimir scalar. -/
theorem casExp_eq (m : I → ℤ) (w : List I) :
    casExp C m w =
      (w.map fun j => 2 * ((C.d j : ℤ) * m j) + 2 * (C.d j : ℤ) - pair C j w).sum := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hii : C.pairing i i = 2 * (C.d i : ℤ) := by
      unfold CartanDatum.pairing
      rw [C.cartan_diag, mul_comm]
    rw [casExp, ih, List.map_cons, List.sum_cons, sum_map_pair_cons, pair_cons, hii]
    ring

/-- The exponent of the Casimir scalar is positive on a nonempty word if the highest weight is
dominant and the weight of the word is dominant on its letters. -/
theorem casExp_pos {m : I → ℤ} {w : List I} (hm : ∀ j, 0 ≤ m j)
    (hμ : ∀ j ∈ w, 0 ≤ (C.d j : ℤ) * m j - pair C j w) (hw : w ≠ []) : 0 < casExp C m w := by
  rw [casExp_eq]
  refine List.sum_pos _ ?_ (by simpa using hw)
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have h1 := hμ j hj
  have h2 : 0 ≤ (C.d j : ℤ) * m j := mul_nonneg (Int.natCast_nonneg _) (hm j)
  have h3 : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  linarith

/-- Auxiliary computation for `casExp_add_pos`, with the ambient word kept fixed. -/
theorem sum_map_sub_pair_eq {m μ : I → ℤ} {i : I} {w₀ : List I}
    (hw : ∀ j, (C.d j : ℤ) * m j - pair C j w₀ = (C.d j : ℤ) * μ j + C.pairing j i)
    (w : List I) :
    (w.map fun j => 2 * ((C.d j : ℤ) * m j) + 2 * (C.d j : ℤ) - pair C j w₀).sum =
      (w.map fun j => 2 * ((C.d j : ℤ) * μ j) + 2 * (C.d j : ℤ)).sum + 2 * pair C i w +
        (w.map fun j => pair C j w₀).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, pair_cons, pairing_comm C i a]
    linarith [hw a]

/-- The sum of the pairings of the letters of a word with a longer word. -/
theorem sum_map_pair_cons' (i : I) (w w₀ : List I) :
    (w.map fun j => pair C j (i :: w₀)).sum = pair C i w + (w.map fun j => pair C j w₀).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, pair_cons, pair_cons,
      pairing_comm C a i]
    ring

/-- The second positivity property of the exponent of the Casimir scalar: if the weight of the
word `w` below the highest weight `m` is `μ + α_i` with `μ` dominant, and the square length of
the weight `i + w` is nonnegative, then `casExp m w + 2 d_i μ_i + 4 d_i` is positive. -/
theorem casExp_add_pos {m μ : I → ℤ} {i : I} {w : List I}
    (hpos : 0 ≤ ((i :: w).map fun j => pair C j (i :: w)).sum) (hμ : ∀ j, 0 ≤ μ j)
    (hw : ∀ j, (C.d j : ℤ) * m j - pair C j w = (C.d j : ℤ) * μ j + C.pairing j i) :
    0 < casExp C m w + 2 * ((C.d i : ℤ) * μ i) + 4 * (C.d i : ℤ) := by
  have hii : C.pairing i i = 2 * (C.d i : ℤ) := by
    unfold CartanDatum.pairing
    rw [C.cartan_diag, mul_comm]
  rw [List.map_cons, List.sum_cons, sum_map_pair_cons', pair_cons, hii] at hpos
  rw [casExp_eq, sum_map_sub_pair_eq hw]
  have h1 : 0 ≤ (w.map fun j => 2 * ((C.d j : ℤ) * μ j) + 2 * (C.d j : ℤ)).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    have h2 : 0 ≤ (C.d j : ℤ) * μ j := mul_nonneg (Int.natCast_nonneg _) (hμ j)
    have h3 : (0 : ℤ) ≤ C.d j := Int.natCast_nonneg _
    linarith
  have h2 : 0 ≤ (C.d i : ℤ) * μ i := mul_nonneg (Int.natCast_nonneg _) (hμ i)
  have h3 : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  linarith

end exponent

end Words

end QuantumGroup
