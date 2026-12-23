import Canon.Lemmas.Subfactor.TowerStrands

/-!
# The rotation of the relative commutants of a Jones tower

For the levels `T 0 ⊆ T 1 ⊆ ⋯` of a Jones tower with Markov constant `τ`, the rotation of
`(T 0)' ∩ T k` by two strings is
`x ↦ τ⁻ᵏ⁻¹ • E_k (e k * ⋯ * e 1 * E_(k+1) (e (k + 1) * ⋯ * e 2 * shift x))`, where `E_k` is
the conditional expectation onto `T k`. In the pictures of planar algebras it leads the first two
strings of a box around the box. It is the element of the list of slices in which the box is
surrounded by two caps and two cups.

## Main definitions

* `Subfactor.Tower.rot T e tr k`: the rotation of `(T 0)' ∩ T k` by two strings.

## Main results

* `Subfactor.Tower.rot_eq_sum`: the rotation in terms of dual bases.
* `Subfactor.Tower.eval_twoClick`: the element of a box with two strings led around it.
-/

open PlanarAlgebraB

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- The rotation of `(T 0)' ∩ T k` by two strings, as a function on the ambient algebra. -/
noncomputable def rot (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (k : ℕ)
    (x : B) : B :=
  (tr (e 1))⁻¹ ^ (k + 1) •
    cexp T tr k (down e 1 k * cexp T tr (k + 1) (down e 2 k * shift T e tr x))

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}

/-- The descending word `e (k + 1) * ⋯ * e 2` lies in `T (k + 2)`. -/
private theorem down_two_mem (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    down e 2 k ∈ T (k + 2) := by
  have := down_mem h (show 1 ≤ 2 by norm_num) k
  rwa [Nat.add_comm 2 k] at this

/-- The rotation in terms of dual bases `a`, `b` of `T 1` over `T 0`:
`rot x = τ⁻ᵏ • ∑ j, E_k (v * a j * x * v) * b j` with `v = e k * ⋯ * e 1`. -/
theorem rot_eq_sum (h : IsAlgebraicJonesTower T e tr) {n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPair T e a b) {k : ℕ} (hk : 1 ≤ k) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    rot T e tr k x =
      (tr (e 1))⁻¹ ^ k • ∑ j, cexp T tr k (down e 1 k * a j * x * down e 1 k) * b j := by
  obtain ⟨hxk, -⟩ := mem_relativeCommutant_iff.1 hx
  have hτ : tr (e 1) ≠ 0 := h.tau_ne_zero
  have ha : ∀ j, a j ∈ T 1 := hab.1
  have hb : ∀ j, b j ∈ T 1 := hab.2.1
  have h1k : T 1 ≤ T k := h.mono_le hk
  have hk1 : T k ≤ T (k + 1) := h.mono k
  have hV : down e 1 k ∈ T (k + 1) := down_one_mem h k
  have hE : ∀ z, e (k + 1) * (e (k + 1) * z) = e (k + 1) * z := fun z => by
    rw [← mul_assoc, h.e_mul_self k]
  have hxe : ∀ z, e (k + 1) * (x * z) = x * (e (k + 1) * z) := fun z => by
    rw [← mul_assoc, h.e_commute k hxk, mul_assoc]
  have hdu : ∀ z, down e 2 k * (up e 1 (k + 1) * z) = tr (e 1) ^ k • (e (k + 1) * z) := by
    intro z
    have := down_succ_mul_up h (le_refl 1) k
    rw [Nat.add_comm 1 k] at this
    rw [← mul_assoc, this, smul_mul_assoc]
  have hd1 : down e 1 (k + 1) = e (k + 1) * down e 1 k := by
    have := down_succ_right e 1 k
    rwa [Nat.add_comm 1 k] at this
  -- the product under the inner expectation
  have key1 : down e 2 k * shift T e tr x =
      ∑ j, a j * x * e (k + 1) * (down e 1 k * b j) := by
    rw [shift_eq_sum h hab hx, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomm : ∀ z, down e 2 k * (a j * z) = a j * (down e 2 k * z) := fun z => by
      rw [← mul_assoc, down_mul_comm_of_mem h (show 1 + 1 ≤ 2 by norm_num) k (ha j), mul_assoc]
    simp only [mul_assoc]
    rw [hcomm, hdu, hd1]
    simp only [mul_assoc]
    rw [hxe, hE, mul_smul_comm, smul_smul, ← mul_pow, inv_mul_cancel₀ hτ, one_pow, one_smul]
  -- the inner expectation
  have key2 : cexp T tr (k + 1) (down e 2 k * shift T e tr x) =
      ∑ j, tr (e 1) • (a j * x * (down e 1 k * b j)) := by
    rw [key1, cexp_sum h]
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact cexp_mul_e_mul h (mul_mem (hk1 (h1k (ha j))) (hk1 hxk))
        (mul_mem hV (hk1 (h1k (hb j))))
    · intro j _
      exact mul_mem (mul_mem (mul_mem (h.mono (k + 1) (hk1 (h1k (ha j))))
        (h.mono (k + 1) (hk1 hxk))) (h.e_mem k))
        (h.mono (k + 1) (mul_mem hV (hk1 (h1k (hb j)))))
  -- the outer expectation
  have key3 : cexp T tr k (down e 1 k * cexp T tr (k + 1) (down e 2 k * shift T e tr x)) =
      tr (e 1) • ∑ j, cexp T tr k (down e 1 k * a j * x * down e 1 k) * b j := by
    rw [key2, Finset.mul_sum, cexp_sum h, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hm : down e 1 k * a j * x * down e 1 k ∈ T (k + 1) :=
        mul_mem (mul_mem (mul_mem hV (hk1 (h1k (ha j)))) (hk1 hxk)) hV
      rw [mul_smul_comm, cexp_smul h]
      · congr 1
        rw [← cexp_mul_right h (h1k (hb j)) hm]
        simp only [mul_assoc]
      · simp only [← mul_assoc]
        exact mul_mem hm (hk1 (h1k (hb j)))
    · intro j _
      rw [mul_smul_comm]
      refine (T (k + 1)).smul_mem ?_ _
      exact mul_mem hV (mul_mem (mul_mem (hk1 (h1k (ha j))) (hk1 hxk))
        (mul_mem hV (hk1 (h1k (hb j)))))
  rw [rot, key3, smul_smul, pow_succ, mul_assoc, inv_mul_cancel₀ hτ, mul_one]

/-- The rotation maps `(T 0)' ∩ T k` into itself. -/
theorem rot_mem (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    rot T e tr k x ∈ relativeCommutant (T 0) (T k) := by
  obtain ⟨hy2, hyc⟩ := mem_relativeCommutant_iff.1 (shift_mem h hx)
  have h0k : T 0 ≤ T k := h.mono_le (Nat.zero_le k)
  have hk1 : T k ≤ T (k + 1) := h.mono k
  have hV : down e 1 k ∈ T (k + 1) := down_one_mem h k
  have hW : down e 2 k ∈ T (k + 2) := down_two_mem h k
  have hZ : down e 2 k * shift T e tr x ∈ T (k + 1 + 1) := mul_mem hW hy2
  have hg : cexp T tr (k + 1) (down e 2 k * shift T e tr x) ∈ T (k + 1) := cexp_mem T tr _ _
  refine mem_relativeCommutant_iff.2 ⟨(T k).smul_mem (cexp_mem T tr k _) _, fun s hs => ?_⟩
  have hs2 : s ∈ T 2 := h.mono_le (Nat.zero_le 2) hs
  have hsV : down e 1 k * s = s * down e 1 k :=
    down_mul_comm_of_mem h (show 0 + 1 ≤ 1 by norm_num) k hs
  have hsW : down e 2 k * s = s * down e 2 k :=
    down_mul_comm_of_mem h (show 0 + 1 ≤ 2 by norm_num) k hs
  -- `s` passes through the inner expectation
  have h1 : s * cexp T tr (k + 1) (down e 2 k * shift T e tr x) =
      cexp T tr (k + 1) (down e 2 k * shift T e tr x) * s := by
    rw [← cexp_mul_left h (hk1 (h0k hs)) hZ, ← cexp_mul_right h (hk1 (h0k hs)) hZ]
    congr 1
    rw [← mul_assoc, ← hsW, mul_assoc, hyc s hs2, mul_assoc]
  rw [rot, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [← cexp_mul_left h (h0k hs) (mul_mem hV hg), ← cexp_mul_right h (h0k hs) (mul_mem hV hg)]
  congr 1
  rw [← mul_assoc, ← hsV, mul_assoc, h1, mul_assoc]

/-! ### The box with two strings led around it -/

/-- The element of a cup with `i` strings on its left below a row of `c` strings, written out. -/
private theorem sliceEl_cup (N c i : ℕ) :
    sliceEl T e tr δ N c (Slice.cup i) =
      (δ : ℂ) ^ (c - 2 - i) • (up e (i + 1) (c - 1 - i) * padTo e c N) := rfl

/-- The element of two caps, a box and two cups is the product of the elements of the five
slices and the completion of the last row. -/
private theorem eval_five (N c p₁ p₂ p₃ p₄ p₅ : ℕ) {k : ℕ} (x : Label T k) (hk : k ≤ c + 4) :
    eval T e tr δ N c
        [Slice.cap p₁, Slice.cap p₂, Slice.box p₃ x, Slice.cup p₄, Slice.cup p₅] =
      sliceEl T e tr δ N c (Slice.cap p₁) * (sliceEl T e tr δ N (c + 2) (Slice.cap p₂) *
        (sliceEl T e tr δ N (c + 4) (Slice.box p₃ x) *
          (sliceEl T e tr δ N (c + 4) (Slice.cup p₄) *
            (sliceEl T e tr δ N (c + 2) (Slice.cup p₅) * padTo e c N)))) := by
  have hrow : c + 4 - k + k = c + 4 := Nat.sub_add_cancel hk
  show sliceEl T e tr δ N c (Slice.cap p₁) * (sliceEl T e tr δ N (c + 2) (Slice.cap p₂) *
        (sliceEl T e tr δ N (c + 4) (Slice.box p₃ x) *
          (sliceEl T e tr δ N (c + 4 - k + k) (Slice.cup p₄) *
            (sliceEl T e tr δ N (c + 4 - k + k - 2 + 0) (Slice.cup p₅) *
              padTo e (c + 4 - k + k - 2 + 0 - 2 + 0) N)))) = _
  rw [hrow]
  rfl

/-- The base case of `eval_twoClick`: no string on the left of the box, and a row of `k`
strings. -/
private theorem eval_twoClick_base (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N k : ℕ} (x : Label T k) (hN : k + 4 ≤ N) :
    eval T e tr δ N k
        [Slice.cap 0, Slice.cap 1, Slice.box 2 x, Slice.cup (k + 1), Slice.cup k] =
      rot T e tr k x * padTo e k N := by
  obtain ⟨hy2, -⟩ := mem_relativeCommutant_iff.1 (shift_mem h x.2)
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  -- the levels
  have h13 : T (k + 1) ≤ T (k + 4) := h.mono_le (by omega)
  have h23 : T (k + 2) ≤ T (k + 4) := h.mono_le (by omega)
  have h12 : T (k + 1) ≤ T (k + 2) := h.mono (k + 1)
  have he1 : e (k + 1) ∈ T (k + 2) := h.e_mem k
  have he2 : e (k + 2) ∈ T (k + 3) := h.e_mem (k + 1)
  have he3 : e (k + 3) ∈ T (k + 4) := h.e_mem (k + 2)
  have he2' : e (k + 2) ∈ T (k + 4) := h.mono (k + 3) he2
  have hV : down e 1 k ∈ T (k + 1) := down_one_mem h k
  have hW : down e 2 k ∈ T (k + 2) := down_two_mem h k
  have hZ : down e 2 k * shift T e tr (x : B) ∈ T (k + 1 + 1) := mul_mem hW hy2
  have hg : cexp T tr (k + 1) (down e 2 k * shift T e tr (x : B)) ∈ T (k + 1) :=
    cexp_mem T tr _ _
  have hVg : down e 1 k * cexp T tr (k + 1) (down e 2 k * shift T e tr (x : B)) ∈ T (k + 1) :=
    mul_mem hV hg
  -- the words
  have hd1 : down e 1 (k + 1) = e (k + 1) * down e 1 k := by
    have := down_succ_right e 1 k
    rwa [Nat.add_comm 1 k] at this
  have hd2 : down e 2 (k + 2) = e (k + 3) * (e (k + 2) * down e 2 k) := by
    have h1 : down e 2 (k + 1 + 1) = e (2 + (k + 1)) * down e 2 (k + 1) :=
      down_succ_right e 2 (k + 1)
    have h2 : down e 2 (k + 1) = e (2 + k) * down e 2 k := down_succ_right e 2 k
    rw [show 2 + (k + 1) = k + 3 by omega] at h1
    rw [show 2 + k = k + 2 by omega] at h2
    exact h1.trans (by rw [h2])
  have hD1 : down e 1 (k + 1) ∈ T (k + 4) := by
    rw [hd1]
    exact mul_mem (h23 he1) (h13 hV)
  have hD2 : down e 2 (k + 2) ∈ T (k + 4) := by
    rw [hd2]
    exact mul_mem he3 (mul_mem he2' (h23 hW))
  -- the completions of the rows
  have hp2 : padTo e (k + 2) N = e (k + 3) * padTo e (k + 4) N :=
    padTo_eq_e_mul e (show k + 2 + 2 ≤ N by omega)
  have hp0 : padTo e k N = e (k + 1) * (e (k + 3) * padTo e (k + 4) N) := by
    rw [← hp2]
    exact padTo_eq_e_mul e (show k + 2 ≤ N by omega)
  have hPP : padTo e (k + 4) N * padTo e (k + 4) N = padTo e (k + 4) N :=
    padTo_mul_self h (k + 4) N
  have hPc : ∀ {z : B}, z ∈ T (k + 4) → padTo e (k + 4) N * z = z * padTo e (k + 4) N :=
    fun hz => padTo_mul_comm_of_mem h (k + 4) N hz
  -- the five slices
  have hS1 : sliceEl T e tr δ N k (Slice.cap 0) =
      (δ : ℂ) ^ (k + 1) • (down e 1 (k + 1) * e (k + 3) * padTo e (k + 4) N) := by
    rw [mul_assoc, ← hp2]
    rfl
  have hS2 : sliceEl T e tr δ N (k + 2) (Slice.cap 1) =
      (δ : ℂ) ^ (k + 2) • (down e 2 (k + 2) * padTo e (k + 4) N) := rfl
  have hS3 : sliceEl T e tr δ N (k + 4) (Slice.box 2 x) =
      shift T e tr (x : B) * padTo e (k + 4) N := rfl
  have hS4 : sliceEl T e tr δ N (k + 4) (Slice.cup (k + 1)) =
      (δ : ℂ) • (e (k + 2) * e (k + 3) * padTo e (k + 4) N) := by
    rw [sliceEl_cup, show k + 4 - 2 - (k + 1) = 1 by omega, show k + 4 - 1 - (k + 1) = 2 by omega,
      pow_one]
    simp [up]
  have hS5 : sliceEl T e tr δ N (k + 2) (Slice.cup k) =
      e (k + 1) * e (k + 3) * padTo e (k + 4) N := by
    rw [sliceEl_cup, show k + 2 - 2 - k = 0 by omega, show k + 2 - 1 - k = 1 by omega, pow_zero,
      one_smul, hp2, ← mul_assoc]
    simp [up]
  -- relations between the projections
  have hE1 : ∀ z, e (k + 1) * (e (k + 1) * z) = e (k + 1) * z := fun z => by
    rw [← mul_assoc, h.e_mul_self k]
  have hE3 : e (k + 3) * e (k + 3) = e (k + 3) := h.e_mul_self (k + 2)
  have hE3' : ∀ z, e (k + 3) * (e (k + 3) * z) = e (k + 3) * z := fun z => by
    rw [← mul_assoc, hE3]
  have h31 : ∀ z, e (k + 3) * (e (k + 1) * z) = e (k + 1) * (e (k + 3) * z) := fun z => by
    rw [← mul_assoc, ← h.e_mul_comm (show 1 ≤ k + 1 by omega) (show k + 1 + 2 ≤ k + 3 by omega),
      mul_assoc]
  have h323 : ∀ z, e (k + 3) * (e (k + 2) * (e (k + 3) * z)) = tr (e 1) • (e (k + 3) * z) :=
    fun z => by
      rw [← mul_assoc, ← mul_assoc, h.e_succ_mul_e_mul_e_succ (k + 1), smul_mul_assoc]
  have h3g : ∀ z, e (k + 3) * (cexp T tr (k + 1) (down e 2 k * shift T e tr (x : B)) * z) =
      cexp T tr (k + 1) (down e 2 k * shift T e tr (x : B)) * (e (k + 3) * z) := fun z => by
    rw [← mul_assoc, h.e_commute (k + 2) (h12 hg), mul_assoc]
  have h2Z : ∀ z, e (k + 2) * (down e 2 k * (shift T e tr (x : B) * (e (k + 2) * z))) =
      cexp T tr (k + 1) (down e 2 k * shift T e tr (x : B)) * (e (k + 2) * z) := fun z => by
    have := e_mul_mul_e_eq_cexp h hZ
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (e (k + 2)), this, mul_assoc]
  have h1V : ∀ z, e (k + 1) * (down e 1 k *
        (cexp T tr (k + 1) (down e 2 k * shift T e tr (x : B)) * (e (k + 1) * z))) =
      cexp T tr k (down e 1 k * cexp T tr (k + 1) (down e 2 k * shift T e tr (x : B))) *
        (e (k + 1) * z) := fun z => by
    have := e_mul_mul_e_eq_cexp h hVg
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (e (k + 1)), this, mul_assoc]
  -- the product of the five slices without the completions
  have core : down e 1 (k + 1) * e (k + 3) * (down e 2 (k + 2) * (shift T e tr (x : B) *
        (e (k + 2) * e (k + 3) * (e (k + 1) * e (k + 3) * (e (k + 1) * e (k + 3)))))) =
      tr (e 1) • (cexp T tr k (down e 1 k *
        cexp T tr (k + 1) (down e 2 k * shift T e tr (x : B))) * (e (k + 1) * e (k + 3))) := by
    rw [hd1, hd2]
    simp only [mul_assoc]
    rw [hE3', h2Z, h3g, h323, h31, hE3', h31, hE1, hE3]
    simp only [mul_smul_comm]
    rw [h1V]
  -- the completions are absorbed
  have m6 : e (k + 1) * e (k + 3) ∈ T (k + 4) := mul_mem (h23 he1) he3
  have m5 : e (k + 1) * e (k + 3) * (e (k + 1) * e (k + 3)) ∈ T (k + 4) := mul_mem m6 m6
  have m4 : e (k + 2) * e (k + 3) * (e (k + 1) * e (k + 3) * (e (k + 1) * e (k + 3))) ∈
      T (k + 4) := mul_mem (mul_mem he2' he3) m5
  have m3 : shift T e tr (x : B) * (e (k + 2) * e (k + 3) *
      (e (k + 1) * e (k + 3) * (e (k + 1) * e (k + 3)))) ∈ T (k + 4) := mul_mem (h23 hy2) m4
  have m2 : down e 2 (k + 2) * (shift T e tr (x : B) * (e (k + 2) * e (k + 3) *
      (e (k + 1) * e (k + 3) * (e (k + 1) * e (k + 3))))) ∈ T (k + 4) := mul_mem hD2 m3
  rw [eval_five N k 0 1 2 (k + 1) k x (by omega), hS1, hS2, hS3, hS4, hS5, hp0]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← mul_assoc (e (k + 1)) (e (k + 3)) (padTo e (k + 4) N),
    mul_mul_mul_of_comm hPP (hPc m6), mul_mul_mul_of_comm hPP (hPc m5),
    mul_mul_mul_of_comm hPP (hPc m4), mul_mul_mul_of_comm hPP (hPc m3),
    mul_mul_mul_of_comm hPP (hPc m2), core, rot, smul_mul_assoc, smul_mul_assoc, smul_smul,
    mul_assoc _ (e (k + 1) * e (k + 3))]
  congr 1
  rw [hτ]
  field_simp
  ring

/-- `eval_twoClick` when the row is completed to at least ten more strings: the base case moved
to the right by locality. -/
private theorem eval_twoClick_of_le (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N c i k : ℕ} (x : Label T k)
    (hi : Even i) (hik : i + k ≤ c) (hN : Even (N + c)) (hN' : c + 10 ≤ N) :
    eval T e tr δ N c [Slice.cap i, Slice.cap (i + 1), Slice.box (i + 2) x,
        Slice.cup (i + k + 1), Slice.cup (i + k)] =
      shiftBy T e tr i (rot T e tr k x) * padTo e c N := by
  have hw : Valid false k
      [(Slice.cap 0 : Slice (Label T)), Slice.cap 1, Slice.box 2 x, Slice.cup (k + 1),
        Slice.cup k] k := by
    refine ⟨Nat.zero_le k, ?_, ⟨?_, rfl⟩, ?_, ?_, ?_⟩
    · show 1 ≤ k - 0 + 2
      omega
    · show 2 + k ≤ k - 0 + 2 - 0 + 2
      omega
    · show k + 1 + 2 ≤ k - 0 + 2 - 0 + 2 - k + k
      omega
    · show k + 2 ≤ k - 0 + 2 - 0 + 2 - k + k - 2 + 0
      omega
    · show k - 0 + 2 - 0 + 2 - k + k - 2 + 0 - 2 + 0 = k
      omega
  have hbase := eval_twoClick_base h hδ hτ x (show k + 4 ≤ k + 10 by omega)
  exact eval_map_shift_eq h hδ hτ hi hw (N₀ := k + 10) ⟨k + 5, by omega⟩
    (show k + 2 * 5 ≤ k + 10 by omega) (rot_mem h x.2) hbase hik hN
    (show c + 2 * 5 ≤ N by omega)

/-- The element of a box with its first two strings led around it: two caps above the box, on
its left, and two cups below it, on its right, give the rotation of the label. -/
theorem eval_twoClick (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N c i k : ℕ} (x : Label T k)
    (hi : Even i) (hik : i + k ≤ c) (hN : Even (N + c)) (hN' : c + 4 ≤ N) :
    eval T e tr δ N c [Slice.cap i, Slice.cap (i + 1), Slice.box (i + 2) x,
        Slice.cup (i + k + 1), Slice.cup (i + k)] =
      shiftBy T e tr i (rot T e tr k x) * padTo e c N := by
  -- the five slices fit
  have hf1 : (Slice.cap i : Slice (Label T)).Fits false c := show i ≤ c by omega
  have hf2 : (Slice.cap (i + 1) : Slice (Label T)).Fits false (c + 2) :=
    show i + 1 ≤ c + 2 by omega
  have hf3 : (Slice.box (i + 2) x : Slice (Label T)).Fits false (c + 4) :=
    ⟨show i + 2 + k ≤ c + 4 by omega, (shade_false_eq_false_iff (i + 2)).2 (hi.add even_two)⟩
  have hf4 : (Slice.cup (i + k + 1) : Slice (Label T)).Fits false (c + 4) :=
    show i + k + 1 + 2 ≤ c + 4 by omega
  have hf5 : (Slice.cup (i + k) : Slice (Label T)).Fits false (c + 2) :=
    show i + k + 2 ≤ c + 2 by omega
  -- stabilisation of this list of slices, from `c + 4` strings on
  have hstab : ∀ M, c + 4 ≤ M → Even (M + c) →
      (eval T e tr δ M c [Slice.cap i, Slice.cap (i + 1), Slice.box (i + 2) x,
          Slice.cup (i + k + 1), Slice.cup (i + k)] ∈ T M) ∧
      padTo e c M ∈ T M ∧
      eval T e tr δ (M + 2) c [Slice.cap i, Slice.cap (i + 1), Slice.box (i + 2) x,
          Slice.cup (i + k + 1), Slice.cup (i + k)] =
        eval T e tr δ M c [Slice.cap i, Slice.cap (i + 1), Slice.box (i + 2) x,
          Slice.cup (i + k + 1), Slice.cup (i + k)] * e (M + 1) ∧
      padTo e c (M + 2) = padTo e c M * e (M + 1) := by
    intro M hM hMc
    obtain ⟨m, hm⟩ := hMc
    have hM0 : Even (M + c) := ⟨m, hm⟩
    have hM2 : Even (M + (c + 2)) := ⟨m + 1, by omega⟩
    have hM4 : Even (M + (c + 4)) := ⟨m + 2, by omega⟩
    have hEE : e (M + 1) * e (M + 1) = e (M + 1) := h.e_mul_self M
    have hEc : ∀ {z : B}, z ∈ T M → e (M + 1) * z = z * e (M + 1) := fun hz => h.e_commute M hz
    have hp : padTo e c M ∈ T M := padTo_mem h hM0 (by omega)
    have hp' : padTo e c (M + 2) = padTo e c M * e (M + 1) := padTo_add_two e hM0 (by omega)
    have a1 := sliceEl_add_two (e := e) (tr := tr) (δ := δ) hf1 hM0 (by omega)
      (show c - 0 + 2 ≤ M by omega)
    have a2 := sliceEl_add_two (e := e) (tr := tr) (δ := δ) hf2 hM2 (by omega)
      (show c + 2 - 0 + 2 ≤ M by omega)
    have a3 := sliceEl_add_two (e := e) (tr := tr) (δ := δ) hf3 hM4 (by omega)
      (show c + 4 - k + k ≤ M by omega)
    have a4 := sliceEl_add_two (e := e) (tr := tr) (δ := δ) hf4 hM4 (by omega)
      (show c + 4 - 2 + 0 ≤ M by omega)
    have a5 := sliceEl_add_two (e := e) (tr := tr) (δ := δ) hf5 hM2 (by omega)
      (show c + 2 - 2 + 0 ≤ M by omega)
    have b1 := (mem_relativeCommutant_iff.1 (sliceEl_mem (δ := δ) h hf1 hM0 (by omega)
      (show c - 0 + 2 ≤ M by omega))).1
    have b2 := (mem_relativeCommutant_iff.1 (sliceEl_mem (δ := δ) h hf2 hM2 (by omega)
      (show c + 2 - 0 + 2 ≤ M by omega))).1
    have b3 := (mem_relativeCommutant_iff.1 (sliceEl_mem (δ := δ) h hf3 hM4 (by omega)
      (show c + 4 - k + k ≤ M by omega))).1
    have b4 := (mem_relativeCommutant_iff.1 (sliceEl_mem (δ := δ) h hf4 hM4 (by omega)
      (show c + 4 - 2 + 0 ≤ M by omega))).1
    have b5 := (mem_relativeCommutant_iff.1 (sliceEl_mem (δ := δ) h hf5 hM2 (by omega)
      (show c + 2 - 2 + 0 ≤ M by omega))).1
    have c5 := mul_mem b5 hp
    have c4 := mul_mem b4 c5
    have c3 := mul_mem b3 c4
    have c2 := mul_mem b2 c3
    refine ⟨?_, hp, ?_, hp'⟩
    · rw [eval_five M c i (i + 1) (i + 2) (i + k + 1) (i + k) x (by omega)]
      exact mul_mem b1 c2
    · rw [eval_five (M + 2) c i (i + 1) (i + 2) (i + k + 1) (i + k) x (by omega),
        eval_five M c i (i + 1) (i + 2) (i + k + 1) (i + k) x (by omega), a1, a2, a3, a4, a5, hp',
        mul_mul_mul_of_comm hEE (hEc hp), mul_mul_mul_of_comm hEE (hEc c5),
        mul_mul_mul_of_comm hEE (hEc c4), mul_mul_mul_of_comm hEE (hEc c3),
        mul_mul_mul_of_comm hEE (hEc c2)]
  obtain ⟨n, hn⟩ := hN
  obtain ⟨hm0, hq0, hs0, hr0⟩ := hstab N hN' ⟨n, hn⟩
  obtain ⟨-, -, hs2, hr2⟩ := hstab (N + 2) (by omega) ⟨n + 1, by omega⟩
  obtain ⟨-, -, hs4, hr4⟩ := hstab (N + 4) (by omega) ⟨n + 2, by omega⟩
  have hbig := eval_twoClick_of_le h hδ hτ x hi hik (N := N + 6) ⟨n + 3, by omega⟩ (by omega)
  rw [show N + 6 = N + 4 + 2 from rfl, hs4, hr4, show N + 4 = N + 2 + 2 from rfl, hs2, hr2, hs0,
    hr0] at hbig
  -- the element of the shifted rotation
  have hY : shiftBy T e tr i (rot T e tr k x) ∈ T N := by
    have := (mem_relativeCommutant_iff.1 (shiftBy_mem h hi (Nat.zero_le k) (rot_mem h x.2))).1
    exact h.mono_le (by omega) this
  have hYp : shiftBy T e tr i (rot T e tr k x) * padTo e c N ∈ T N := mul_mem hY hq0
  -- cancel the three Jones projections
  have hsub : (eval T e tr δ N c [Slice.cap i, Slice.cap (i + 1), Slice.box (i + 2) x,
        Slice.cup (i + k + 1), Slice.cup (i + k)] -
      shiftBy T e tr i (rot T e tr k x) * padTo e c N) * e (N + 1) * e (N + 2 + 1) *
        e (N + 2 + 2 + 1) = 0 := by
    rw [sub_mul, sub_mul, sub_mul, sub_eq_zero, hbig]
    simp only [mul_assoc]
  have hD := sub_mem hm0 hYp
  have hD1 := mul_mem (h.mono (N + 1) (h.mono N hD)) (h.e_mem N)
  have hD2 := mul_mem (h.mono (N + 2 + 1) (h.mono (N + 2) hD1)) (h.e_mem (N + 2))
  have z3 := h.eq_zero_of_mul_e (N + 2 + 2) (h.mono (N + 2 + 2) hD2) hsub
  have z2 := h.eq_zero_of_mul_e (N + 2) (h.mono (N + 2) hD1) z3
  have z1 := h.eq_zero_of_mul_e N (h.mono N hD) z2
  exact sub_eq_zero.1 z1

end Tower

end Subfactor
