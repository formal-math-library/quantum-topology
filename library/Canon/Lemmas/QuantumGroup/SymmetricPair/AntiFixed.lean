/-
Anti-fixed weights of an admissible pair.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.CorootSum
import Canon.Lemmas.QuantumGroup.SymmetricPair.LongestWord

/-!
# Fixed weights outside `X`

For an admissible pair, the support of a non-negative weight outside `X` that is fixed by `w_X` is
orthogonal to `X` (`CartanDatum.cartan_eq_zero_of_wordProd_eq_self`), and there are no `i ∉ X`,
`j ∈ X` with `τ i = i` and `w_X (2 α_i + α_(τ j)) = 2 α_i + α_j`, by the parity condition on
`α_i (2 ρ_X^∨)` (`CartanDatum.IsFormAdmissiblePair.false_of_wordProd_two`).
-/

namespace QuantumGroup.CartanDatum

open Finsupp

variable {I : Type*} (C : CartanDatum I)

/-- A word fixes a simple root orthogonal to its letters. -/
theorem wordProd_single_of_orthogonal {w : List I} {i : I} (h : ∀ a ∈ w, C.cartan a i = 0) :
    C.wordProd w (single i 1) = single i 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordProd_cons, AddMonoidHom.comp_apply, ih fun x hx => h x (List.mem_cons_of_mem _ hx),
      rootLatticeReflection_single, h a (List.mem_cons_self ..), mul_zero, single_zero, sub_zero]

/-- The support of a non-negative weight outside `X` fixed by `w_X` is orthogonal to `X`. -/
theorem cartan_eq_zero_of_wordProd_eq_self {X : Set I} {τ : Equiv.Perm I} {w : List I}
    (hτX : ∀ a, τ a ∈ X ↔ a ∈ X)
    (hwα : ∀ a ∈ X, C.wordProd w (single a 1) = -single (τ a) 1) {v : I →₀ ℤ}
    (hv : C.wordProd w v = v) (hv0 : ∀ l, 0 ≤ v l) (hvX : ∀ l ∈ X, v l = 0) {a l : I}
    (ha : a ∈ X) (hl : v l ≠ 0) : C.cartan a l = 0 := by
  have hsum : ∀ b : I, C.simpleCoroot b v = ∑ m ∈ v.support, v m * C.cartan b m := fun b => by
    conv_lhs => rw [← v.sum_single]
    rw [Finsupp.sum, map_sum]
    simp [simpleCoroot_single]
  have hle : ∀ b ∈ X, ∀ m ∈ v.support, v m * C.cartan b m ≤ 0 := fun b hb m hm =>
    mul_nonpos_of_nonneg_of_nonpos (hv0 m) (C.cartan_nonpos b m fun hbm =>
      Finsupp.mem_support_iff.mp hm (hbm ▸ hvX b hb))
  have h := C.latticeForm_wordProd w (single a 1) v
  rw [hwα a ha, hv, map_neg, AddMonoidHom.neg_apply, latticeForm_single_left,
    latticeForm_single_left, one_mul, one_mul] at h
  have h1 : C.simpleCoroot a v ≤ 0 := by
    rw [hsum]; exact Finset.sum_nonpos (hle a ha)
  have h2 : C.simpleCoroot (τ a) v ≤ 0 := by
    rw [hsum]; exact Finset.sum_nonpos (hle _ ((hτX a).mpr ha))
  have h3 : C.simpleCoroot a v = 0 := by
    have := C.d_pos a
    have := C.d_pos (τ a)
    nlinarith
  rw [hsum, Finset.sum_eq_zero_iff_of_nonpos (hle a ha)] at h3
  exact (mul_eq_zero.mp (h3 l (Finsupp.mem_support_iff.mpr hl))).resolve_left hl

/-- For a vertex `j` of `X` orthogonal to the other letters of a word, the coroot sum at a vertex
`i` orthogonal to these letters with `a j i = -1` has the parity of the multiplicity of `j`. -/
theorem even_corootSum_iff [Fintype I] [DecidableEq I] {u : List I} {i j : I}
    (hi : ∀ a ∈ u, a ≠ j → C.cartan a i = 0) (hj : ∀ a ∈ u, a ≠ j → C.cartan a j = 0)
    (hji : C.cartan j i = -1) :
    Even (C.corootSum u j) ∧ (Even (C.corootSum u i) ↔ Even (u.count j)) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    obtain ⟨h1, h2⟩ := ih (fun b hb => hi b (List.mem_cons_of_mem _ hb))
      fun b hb => hj b (List.mem_cons_of_mem _ hb)
    rw [corootSum_cons, corootSum_cons]
    by_cases ha : a = j
    · subst ha
      rw [C.cartan_diag, hji, List.count_cons_self]
      obtain ⟨e, he⟩ := h1
      refine ⟨⟨1 - e, by rw [he]; ring⟩, ?_⟩
      rw [Nat.even_add_one, ← h2, he]
      simp [Int.even_add, Int.even_sub]
    · rw [hi a (List.mem_cons_self ..) ha, hj a (List.mem_cons_self ..) ha,
        List.count_cons_of_ne ha]
      simpa using ⟨h1, h2⟩

/-- A word sends a simple root `α_j` orthogonal to the other letters to `± α_j`. -/
theorem wordProd_single_eq_neg_one_pow [DecidableEq I] {u : List I} {j : I}
    (hj : ∀ a ∈ u, a ≠ j → C.cartan a j = 0) :
    C.wordProd u (single j 1) = single j ((-1) ^ u.count j) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [wordProd_cons, AddMonoidHom.comp_apply, ih fun b hb => hj b (List.mem_cons_of_mem _ hb),
      rootLatticeReflection_single]
    by_cases ha : a = j
    · subst ha
      rw [C.cartan_diag, List.count_cons_self, ← single_sub, pow_succ]
      congr 1; ring
    · rw [hj a (List.mem_cons_self ..) ha, mul_zero, single_zero, sub_zero,
        List.count_cons_of_ne ha]

/-- There are no `i ∉ X`, `j ∈ X` with `τ i = i` and `w_X (2 α_i + α_(τ j)) = 2 α_i + α_j`. -/
theorem IsFormAdmissiblePair.false_of_wordProd_two [Fintype I] [DecidableEq I] {X : Set I}
    {τ : Equiv.Perm I} {w : List I} (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) {i j : I} (hi : i ∉ X) (hj : j ∈ X) (hti : τ i = i)
    (hv : C.wordProd w (single i 2 + single (τ j) 1) = single i 2 + single j 1) : False := by
  have hwα := hadm.wordProd_single w hw
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  rw [map_add, hwα _ ((hadm.apply_mem_iff j).mpr hj), hadm.involutive j] at hv
  have hwi : C.wordProd w (single i 1) = single i 1 + single j 1 := by
    have h2 : C.wordProd w (single i 2) = C.wordProd w (single i 1) + C.wordProd w (single i 1) := by
      rw [← map_add, ← single_add]; norm_num
    rw [h2] at hv
    ext l
    have := DFunLike.congr_fun hv l
    simp only [Finsupp.add_apply, Finsupp.neg_apply] at this ⊢
    have h3 : single i (2 : ℤ) l = 2 * single i (1 : ℤ) l := by
      by_cases hl : l = i <;> simp [hl]
    omega
  -- pair `w α_i` with the simple roots of `X`
  have hpair' : ∀ a ∈ X, 2 * C.cartan a i + C.cartan a j = 0 := by
    intro a ha
    have h := C.latticeForm_wordProd w (single (τ a) 1) (single i 1)
    rw [hwα _ ((hadm.apply_mem_iff a).mpr ha), hadm.involutive a, hwi, map_neg,
      AddMonoidHom.neg_apply, latticeForm_single_left, latticeForm_single_left, map_add,
      simpleCoroot_single, simpleCoroot_single, simpleCoroot_single] at h
    simp only [one_mul] at h
    have hc : C.cartan (τ a) i = C.cartan a i := by
      have := hadm.isFormAutomorphism.cartan_apply a i
      rwa [hti] at this
    rw [hc, show (C.d (τ a) : ℤ) = C.d a from by
      exact_mod_cast hadm.isFormAutomorphism.d_apply a] at h
    have := C.d_pos a
    have h0 : (C.d a : ℤ) * (2 * C.cartan a i + C.cartan a j) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (by omega)
  have hji : C.cartan j i = -1 := by
    have := hpair' j hj
    rw [C.cartan_diag] at this
    omega
  have horth : ∀ a ∈ w, a ≠ j → C.cartan a i = 0 ∧ C.cartan a j = 0 := by
    intro a ha hne
    have := hpair' a (hw.1 a ha)
    have := C.cartan_nonpos a i fun h => hi (h ▸ hw.1 a ha)
    have := C.cartan_nonpos a j hne
    omega
  have hτj : τ j = j := by
    by_contra hne
    have := hpair' (τ j) ((hadm.apply_mem_iff j).mpr hj)
    have h1 := C.cartan_nonpos (τ j) j hne
    have h2 := hadm.isFormAutomorphism.cartan_apply j i
    rw [hti, hji] at h2
    omega
  have hodd : ¬ Even (w.count j) := by
    intro hev
    have h := hwα j hj
    rw [C.wordProd_single_eq_neg_one_pow (fun a ha hne => (horth a ha hne).2), hev.neg_one_pow,
      hτj] at h
    have := DFunLike.congr_fun h j
    simp at this
  exact hodd ((C.even_corootSum_iff (fun a ha hne => (horth a ha hne).1)
    (fun a ha hne => (horth a ha hne).2) hji).2.mp (hadm.even_corootSum w hw i hi hti))

end QuantumGroup.CartanDatum
