/-
The coaction of `O_{q²}(SL(2))` on the stated skein algebra of the bigon at its right edge.
-/
import Canon.Skein.Bigon
import Canon.Skein.StatedAlgebra
import Canon.QuantumGroup.OqSL2
import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.BigonRightRelators
import Canon.Lemmas.Skein.BigonRightWordBasic
import Canon.Lemmas.Skein.StatedInsertion

/-!
# The coaction of `O_{q²}(SL(2))` at the right edge of the bigon

A stated tangle `T` of the bigon has a word `μ` of states on its right edge, read upwards, and
every word `s` of the same length can be put in its place, which gives a stated tangle `T[s]`
(`Skein.Bigon.IsRightRelabel`).  Formula (37) of Costantino and Lê,

  `Δ_r [T] = ∑ₛ [T[s]] ⊗ x_{s μ}`,

where `x_{s μ}` is the word `OqSL2.signWord s μ` in the generators of `O_{q²}(SL(2))`, the
letter of a higher end first, defines a linear map from the stated skein algebra of the bigon
to its tensor product with `O_{q²}(SL(2))`.  This file proves it by the universal property of
the stated skein module (`Skein.StatedSkein.exists_lift`): a relator away from the right edge
is relabelled to a relator of the same kind; a trivial arc at the right edge inserts two
letters in the word, and the four sums over the two new states are the quantum determinant
relations `Aᵗ C A = C`, with `C` the matrix of the values of the trivial arcs; a state exchange
at the right edge is the commutation relations of the generators.

## Main definitions

* `Skein.Bigon.signWords n`: the finite set of the words of signs of length `n`.
* `Skein.Bigon.listWord R q s μ`: the word in the generators attached to two words of signs.
* `Skein.Bigon.arcValue r b b'`: the value of a trivial arc with the states `b`, `b'`.
* `Skein.Bigon.rightCoactionSum R r μ Ts`: the sum of formula (37).

## Main statements

* `Skein.Bigon.arcValue_smul_signGen`: the quantum determinant relations as trivial arc
  relations.
* `Skein.Bigon.IsRightRelabel.exists_relabel`: relabelling twice is relabelling once.
* `Skein.Bigon.rightCoactionSum_insertTwo_of_arc`,
  `Skein.Bigon.rightCoactionSum_insertTwo_of_exchange`: the two boundary relations at the right
  edge.
* `Skein.Bigon.exists_rightCoaction_of_relabel`: the coaction, from the properties of the
  relabelling of the right edge.
* `Skein.Bigon.exists_rightCoaction`: the coaction at the right edge.
* `Skein.Bigon.exists_rightCoaction_arcs`: its values on parallel arcs.
-/

open scoped Manifold ContDiff TensorProduct
open Set QuantumGroup

noncomputable section

namespace Skein.Bigon

/-! ### Words of signs -/

/-- The words of signs of length `n`, as a finite set of lists. -/
def signWords (n : ℕ) : Finset (List ℤˣ) :=
  (Finset.univ : Finset (Fin n → ℤˣ)).image List.ofFn

/-- A word belongs to the words of length `n` exactly when its length is `n`. -/
theorem mem_signWords {n : ℕ} {s : List ℤˣ} : s ∈ signWords n ↔ s.length = n := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.2 ⟨fun i => s.get i, Finset.mem_univ _, List.ofFn_get s⟩

/-- A sum over the words of length `n` is a sum over the sequences of length `n`. -/
theorem sum_signWords {M : Type*} [AddCommMonoid M] (n : ℕ) (F : List ℤˣ → M) :
    ∑ s ∈ signWords n, F s = ∑ s : Fin n → ℤˣ, F (List.ofFn s) :=
  Finset.sum_image fun _ _ _ _ h => List.ofFn_injective h

/-- A sum over the two signs. -/
theorem sum_sign {M : Type*} [AddCommMonoid M] (F : ℤˣ → M) : ∑ b : ℤˣ, F b = F 1 + F (-1) := by
  have h : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [h, Finset.sum_pair (by decide)]

/-- The first `k` letters of a word with two letters inserted at the place `k`. -/
theorem take_insertTwo {α : Type*} (s : List α) {k : ℕ} (hk : k ≤ s.length) (b' b : α) :
    (s.take k ++ b' :: b :: s.drop k).take k = s.take k :=
  List.take_left' (by rw [List.length_take]; omega)

/-- The letters after the two letters inserted at the place `k`. -/
theorem drop_insertTwo {α : Type*} (s : List α) {k : ℕ} (hk : k ≤ s.length) (b' b : α) :
    (s.take k ++ b' :: b :: s.drop k).drop (k + 2) = s.drop k := by
  have h1 : (s.take k).length = k := by rw [List.length_take]; omega
  rw [← List.drop_drop, List.drop_left' h1]
  rfl

/-- The two letters inserted at the place `k`. -/
theorem getD_insertTwo {α : Type*} (s : List α) {k : ℕ} (hk : k ≤ s.length) (b' b d : α) :
    (s.take k ++ b' :: b :: s.drop k).getD k d = b' ∧
      (s.take k ++ b' :: b :: s.drop k).getD (k + 1) d = b := by
  have h1 : (s.take k).length = k := by rw [List.length_take]; omega
  constructor
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [h1]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [h1]

/-- A word is its first `k` letters, the next two letters and the rest. -/
theorem insertTwo_getD {α : Type*} (s : List α) {k : ℕ} (hk : k + 2 ≤ s.length) (d : α) :
    s.take k ++ s.getD k d :: s.getD (k + 1) d :: s.drop (k + 2) = s := by
  have h0 : k < s.length := by omega
  have h1 : k + 1 < s.length := by omega
  rw [List.getD_eq_getElem _ _ h0, List.getD_eq_getElem _ _ h1]
  conv_rhs => rw [← List.take_append_drop k s]
  congr 1
  rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1]

/-- A word of length `n + 2` is a word of length `n` with two letters inserted at the place
`k`. -/
theorem sum_signWords_add_two {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k ≤ n)
    (F : List ℤˣ → M) :
    ∑ s ∈ signWords (n + 2), F s =
      ∑ s ∈ signWords n, ∑ b' : ℤˣ, ∑ b : ℤˣ, F (s.take k ++ b' :: b :: s.drop k) := by
  symm
  calc ∑ s ∈ signWords n, ∑ b' : ℤˣ, ∑ b : ℤˣ, F (s.take k ++ b' :: b :: s.drop k)
      = ∑ x ∈ signWords n ×ˢ (Finset.univ : Finset (ℤˣ × ℤˣ)),
          F (x.1.take k ++ x.2.1 :: x.2.2 :: x.1.drop k) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = ∑ s ∈ signWords (n + 2), F s := by
        refine Finset.sum_nbij' (fun x => x.1.take k ++ x.2.1 :: x.2.2 :: x.1.drop k)
          (fun s => (s.take k ++ s.drop (k + 2), s.getD k 1, s.getD (k + 1) 1)) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨s, b', b⟩ hx
          have hs : s.length = n := mem_signWords.1 (Finset.mem_product.1 hx).1
          refine mem_signWords.2 ?_
          simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
          omega
        · intro s hs
          have hs : s.length = n + 2 := mem_signWords.1 hs
          refine Finset.mem_product.2 ⟨mem_signWords.2 ?_, Finset.mem_univ _⟩
          simp only [List.length_append, List.length_take, List.length_drop]
          omega
        · rintro ⟨s, b', b⟩ hx
          have hs : s.length = n := mem_signWords.1 (Finset.mem_product.1 hx).1
          have hks : k ≤ s.length := by omega
          simp only [take_insertTwo s hks, drop_insertTwo s hks, (getD_insertTwo s hks b' b 1).1,
            (getD_insertTwo s hks b' b 1).2, List.take_append_drop]
        · intro s hs
          have hs : s.length = n + 2 := mem_signWords.1 hs
          have h1 : (s.take k).length = k := by rw [List.length_take]; omega
          simp only [List.take_left' h1, List.drop_left' h1]
          exact insertTwo_getD s (by omega) 1
        · intro x _
          rfl


section listWord

variable {R : Type*} [CommRing R] {q : Rˣ}

/-! ### Words in the generators of `O_q(SL(2))` indexed by two words of signs -/

/-- The word in the generators of `O_q(SL(2))` attached to two words of signs: the product of
the generators `signGen (s j) (μ j)`, the later letters first. -/
def listWord (R : Type*) [CommRing R] (q : Rˣ) (s μ : List ℤˣ) : OqSL2 R q :=
  (List.zipWith OqSL2.signGen s μ).reverse.prod

/-- The word of two words with first letters `b`, `u`: the generator `(b, u)` comes last. -/
theorem listWord_cons (b u : ℤˣ) (s μ : List ℤˣ) :
    listWord R q (b :: s) (u :: μ) = listWord R q s μ * OqSL2.signGen b u := by
  simp [listWord]

/-- The word of two concatenations, the first parts of the same length: the word of the
second parts times the word of the first parts. -/
theorem listWord_append {s₁ μ₁ : List ℤˣ} (h : s₁.length = μ₁.length) (s₂ μ₂ : List ℤˣ) :
    listWord R q (s₁ ++ s₂) (μ₁ ++ μ₂) = listWord R q s₂ μ₂ * listWord R q s₁ μ₁ := by
  simp [listWord, List.zipWith_append h]

/-- The word of two sequences of signs is the word of their lists. -/
theorem listWord_ofFn {n : ℕ} (s μ : Fin n → ℤˣ) :
    listWord R q (List.ofFn s) (List.ofFn μ) = OqSL2.signWord s μ := by
  have h : List.zipWith OqSL2.signGen (List.ofFn s) (List.ofFn μ) =
      List.ofFn fun j => (OqSL2.signGen (s j) (μ j) : OqSL2 R q) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp
  rw [listWord, h, OqSL2.signWord]

/-- A word splits at the place `k`. -/
theorem listWord_eq_drop_mul_take {s μ : List ℤˣ} (h : s.length = μ.length) (k : ℕ) :
    listWord R q s μ = listWord R q (s.drop k) (μ.drop k) * listWord R q (s.take k) (μ.take k) := by
  conv_lhs => rw [← List.take_append_drop k s, ← List.take_append_drop k μ]
  exact listWord_append (by simp [h]) _ _

/-- The word of two words with two letters inserted at the place `k`. -/
theorem listWord_insertTwo {s μ : List ℤˣ} (h : s.length = μ.length) (k : ℕ) (b' b l u : ℤˣ) :
    listWord R q (s.take k ++ b' :: b :: s.drop k) (μ.take k ++ l :: u :: μ.drop k) =
      listWord R q (s.drop k) (μ.drop k) * (OqSL2.signGen b u * OqSL2.signGen b' l) *
        listWord R q (s.take k) (μ.take k) := by
  rw [listWord_append (by simp [h]), listWord_cons, listWord_cons, mul_assoc (listWord R q _ _)]


end listWord

section relations

variable {R : Type*} [CommRing R] {r : Rˣ}

/-! ### The relations of `O_{q²}(SL(2))` in the form of the boundary relations -/

/-- The value of a trivial arc at the boundary whose higher end has the state `b` and whose
lower end has the state `b'`: `r⁻¹` for the states `+`, `-`, `-r⁻⁵` for the states `-`, `+`,
and `0` for two equal states. -/
def arcValue (r : Rˣ) (b b' : ℤˣ) : R :=
  if b = 1 then (if b' = 1 then 0 else ((r⁻¹ : Rˣ) : R))
  else if b' = 1 then -(((r⁻¹ : Rˣ) : R) ^ 5) else 0

/-- A trivial arc with the states `+`, `+` has the value `0`. -/
theorem arcValue_one_one : arcValue r 1 1 = 0 := by simp [arcValue]

/-- A trivial arc with the state `+` on the higher and `-` on the lower end has the value
`r⁻¹`. -/
theorem arcValue_one_neg_one : arcValue r 1 (-1) = ((r⁻¹ : Rˣ) : R) := by
  have h : ¬ ((-1 : ℤˣ) = 1) := by decide
  simp [arcValue, h]

/-- A trivial arc with the state `-` on the higher and `+` on the lower end has the value
`-r⁻⁵`. -/
theorem arcValue_neg_one_one : arcValue r (-1) 1 = -(((r⁻¹ : Rˣ) : R) ^ 5) := by
  have h : ¬ ((-1 : ℤˣ) = 1) := by decide
  simp [arcValue, h]

/-- A trivial arc with the states `-`, `-` has the value `0`. -/
theorem arcValue_neg_one_neg_one : arcValue r (-1) (-1) = 0 := by
  have h : ¬ ((-1 : ℤˣ) = 1) := by decide
  simp [arcValue, h]

/-- `r⁻⁵ r⁴ = r⁻¹` in the ring. -/
theorem val_inv_pow_five_mul (r : Rˣ) :
    ((r⁻¹ : Rˣ) : R) ^ 5 * ((r ^ 4 : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  group

/-- `r⁻¹ (r⁴)⁻¹ = r⁻⁵` in the ring. -/
theorem val_inv_mul_inv_pow_four (r : Rˣ) :
    ((r⁻¹ : Rˣ) : R) * (((r ^ 4)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 5 := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  group

/-- **The quantum determinant relations as trivial arc relations.**  In `O_{q²}(SL(2))`, with
`C` the matrix of the values of the trivial arcs, `Aᵗ C A = C`: the sum over the states `b`,
`b'` of the value of the arc with the states `b`, `b'` times the product of the generators
`(b, u)` and `(b', l)` is the value of the arc with the states `u`, `l`. -/
theorem arcValue_smul_signGen (u l : ℤˣ) :
    arcValue r 1 (-1) • (OqSL2.signGen 1 u * OqSL2.signGen (-1) l : OqSL2 R (r ^ 4)) +
      arcValue r (-1) 1 • (OqSL2.signGen (-1) u * OqSL2.signGen 1 l : OqSL2 R (r ^ 4)) =
      arcValue r u l • (1 : OqSL2 R (r ^ 4)) := by
  have hca : (OqSL2.c * OqSL2.a : OqSL2 R (r ^ 4)) =
      ((r ^ 4 : Rˣ) : R) • (OqSL2.a * OqSL2.c) := OqSL2.c_mul_a
  have hdb : (OqSL2.d * OqSL2.b : OqSL2 R (r ^ 4)) =
      ((r ^ 4 : Rˣ) : R) • (OqSL2.b * OqSL2.d) := OqSL2.d_mul_b
  have hbc : (OqSL2.b * OqSL2.c : OqSL2 R (r ^ 4)) = OqSL2.c * OqSL2.b := OqSL2.b_mul_c
  have had : (OqSL2.a * OqSL2.d : OqSL2 R (r ^ 4)) =
      1 + (((r ^ 4)⁻¹ : Rˣ) : R) • (OqSL2.c * OqSL2.b) := by
    have h := OqSL2.a_mul_d_sub (R := R) (q := r ^ 4)
    rw [hbc, sub_eq_iff_eq_add] at h
    exact h
  have hda : (OqSL2.d * OqSL2.a : OqSL2 R (r ^ 4)) =
      1 + ((r ^ 4 : Rˣ) : R) • (OqSL2.c * OqSL2.b) := by
    have h := OqSL2.d_mul_a_sub (R := R) (q := r ^ 4)
    rw [sub_eq_iff_eq_add] at h
    exact h
  rw [arcValue_one_neg_one, arcValue_neg_one_one]
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or l with rfl | rfl
  · rw [arcValue_one_one, OqSL2.signGen_one_one, OqSL2.signGen_neg_one_one, hca, smul_smul,
      neg_mul, val_inv_pow_five_mul]
    simp
  · rw [arcValue_one_neg_one, OqSL2.signGen_one_one, OqSL2.signGen_neg_one_neg_one,
      OqSL2.signGen_neg_one_one, OqSL2.signGen_one_neg_one, had, smul_add, smul_smul,
      val_inv_mul_inv_pow_four]
    simp
  · rw [arcValue_neg_one_one, OqSL2.signGen_one_neg_one, OqSL2.signGen_neg_one_one,
      OqSL2.signGen_neg_one_neg_one, OqSL2.signGen_one_one, hbc, hda, smul_add, smul_smul,
      neg_mul, val_inv_pow_five_mul]
    simp
  · rw [arcValue_neg_one_neg_one, OqSL2.signGen_one_neg_one, OqSL2.signGen_neg_one_neg_one, hdb,
      smul_smul, neg_mul, val_inv_pow_five_mul]
    simp


end relations

section bilinear

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- The bilinear map `(x, y) ↦ x ⊗ (hi * y * lo)`. -/
def tmulMid {K : Type*} [AddCommGroup K] [Module R K] {A : Type*} [Ring A] [Algebra R A]
    (hi lo : A) : K →ₗ[R] A →ₗ[R] K ⊗[R] A :=
  (TensorProduct.mk R K A).compl₂ ((LinearMap.mulLeft R hi).comp (LinearMap.mulRight R lo))

/-- The value of the bilinear map `(x, y) ↦ x ⊗ (hi * y * lo)`. -/
theorem tmulMid_apply {K : Type*} [AddCommGroup K] [Module R K] {A : Type*} [Ring A]
    [Algebra R A] (hi lo : A) (x : K) (y : A) :
    tmulMid (R := R) hi lo x y = x ⊗ₜ[R] (hi * y * lo) := by
  simp [tmulMid, mul_assoc]

/-- **The state exchange at the right edge and the commutation relations.**  For a bilinear
map `B`, elements `a`, `b`, `c`, `d` that satisfy the relations of `O_q(SL(2))` and four
elements `x` with `x₊₋ = q x₋₊ + ρ y`: the sum with the letters `(b, -)`, `(b', +)` is `q` times
the sum with the letters `(b, +)`, `(b', -)` plus `ρ` times the term of `y`. -/
theorem exchange_aux {K A M : Type*} [AddCommGroup K] [Module R K] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] (B : K →ₗ[R] A →ₗ[R] M) (a b c d : A) (qv qi ρ : R)
    (hq : qv * qi = 1) (hba : b * a = qv • (a * b)) (hdc : d * c = qv • (c * d))
    (hbc : b * c = c * b) (had : a * d = 1 + qi • (c * b)) (hda : d * a = 1 + qv • (c * b))
    (xpp xpm xmp xmm y : K) (hx : xpm = qv • xmp + ρ • y) :
    B xpp (b * a) + B xpm (d * a) + (B xmp (b * c) + B xmm (d * c)) =
      qv • (B xpp (a * b) + B xpm (c * b) + (B xmp (a * d) + B xmm (c * d))) + ρ • B y 1 := by
  rw [hba, hdc, hbc, had, hda, hx]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
    hq, one_smul]
  module


end bilinear

/-! ### Relabelling twice -/

/-- The word on the right edge after a replacement is the new word. -/
theorem rightWord_relabelRight {m : ℕ} (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (σ : Fin m → Bool → ℤˣ) {s : List ℤˣ} (hs : s.length = (rightEnds a).length) :
    rightWord a (relabelRight a σ s) = s := by
  unfold rightWord
  refine List.ext_getElem (by rw [List.length_map, hs]) fun i h₁ h₂ => ?_
  rw [List.getElem_map]
  have hi : i < (rightEnds a).length := by rwa [List.length_map] at h₁
  rw [relabelRight_of_isRightEnd σ s (mem_rightEnds.1 (List.getElem_mem hi)),
    nodup_rightEnds.idxOf_getElem i hi, List.getD_eq_getElem _ _ h₂]

/-- Replacing the word on the right edge twice is replacing it once, by the second word. -/
theorem relabelRight_relabelRight {m : ℕ} (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (σ : Fin m → Bool → ℤˣ) (s s' : List ℤˣ) :
    relabelRight a (relabelRight a σ s) s' = relabelRight a σ s' := by
  classical
  funext j b
  unfold relabelRight
  split_ifs <;> rfl

/-- The new word of a relabelling has the length of the word on the right edge. -/
theorem IsRightRelabel.length_eq
    {T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)} {μ s : List ℤˣ}
    (h : IsRightRelabel T T' μ s) : s.length = μ.length := by
  obtain ⟨n, m, c, a, σ, -, -, -, hs, -⟩ := h
  exact hs

/-- A relabelled tangle has the new word on the right edge, and every word of the same length
can be put in its place: the result is the first tangle relabelled by that word. -/
theorem IsRightRelabel.exists_relabel
    {T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)} {μ s : List ℤˣ}
    (h : IsRightRelabel T T' μ s) (s' : List ℤˣ) (hs' : s'.length = s.length) :
    ∃ T'', IsRightRelabel T' T'' s s' ∧ IsRightRelabel T T'' μ s' := by
  obtain ⟨n, m, c, a, σ, hpar, hT, hμ, hs, hT'⟩ := h
  have hlen : s.length = (rightEnds a).length := by rw [hs, hμ, rightWord, List.length_map]
  refine ⟨⟨(bandSystemSet c a, bandEnds a (relabelRight a σ s')),
    ⟨n, m, c, a, _, hpar, rfl, rfl⟩⟩, ⟨n, m, c, a, relabelRight a σ s, hpar, hT',
    (rightWord_relabelRight a σ hlen).symm, hs', ?_⟩, ⟨n, m, c, a, σ, hpar, hT, hμ,
    hs'.trans hs, rfl⟩⟩
  rw [relabelRight_relabelRight]


/-! ### The sum of formula (37) -/

section sum

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The sum of formula (37) of Costantino and Lê for a word `μ` on the right edge and a family
`Ts` of stated tangles indexed by words: the sum over the words `s` of the length of `μ` of the
class of `Ts s` tensor the word of `s` and `μ` in the generators of `O_{q²}(SL(2))`. -/
def rightCoactionSum (μ : List ℤˣ)
    (Ts : List ℤˣ → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) :
    StatedSkein orientation R r ⊗[R] OqSL2 R (r ^ 4) :=
  ∑ s ∈ signWords μ.length,
    StatedSkein.mk orientation R r (Ts s) ⊗ₜ[R] listWord R (r ^ 4) s μ

variable {R r}

/-- The sum depends only on the classes of the tangles indexed by the words of the length
of `μ`. -/
theorem rightCoactionSum_congr {μ : List ℤˣ}
    {Ts Ts' : List ℤˣ → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (h : ∀ s, s.length = μ.length →
      StatedSkein.mk orientation R r (Ts s) = StatedSkein.mk orientation R r (Ts' s)) :
    rightCoactionSum R r μ Ts = rightCoactionSum R r μ Ts' :=
  Finset.sum_congr rfl fun s hs => by rw [h s (mem_signWords.1 hs)]

/-- If the class of each `Ts s` is `α` times the class of `Ta s`, the sum for `Ts` is `α` times
the sum for `Ta`. -/
theorem rightCoactionSum_eq_smul {μ : List ℤˣ}
    {Ts Ta : List ℤˣ → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)} (α : R)
    (h : ∀ s, s.length = μ.length →
      StatedSkein.mk orientation R r (Ts s) = α • StatedSkein.mk orientation R r (Ta s)) :
    rightCoactionSum R r μ Ts = α • rightCoactionSum R r μ Ta := by
  unfold rightCoactionSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [h s (mem_signWords.1 hs), TensorProduct.smul_tmul']

/-- If the class of each `Ts s` is a combination of the classes of `Ta s` and `Tb s`, the sum
for `Ts` is the same combination of the sums for `Ta` and `Tb`. -/
theorem rightCoactionSum_eq_smul_add_smul {μ : List ℤˣ}
    {Ts Ta Tb : List ℤˣ → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (α β : R)
    (h : ∀ s, s.length = μ.length →
      StatedSkein.mk orientation R r (Ts s) = α • StatedSkein.mk orientation R r (Ta s) +
        β • StatedSkein.mk orientation R r (Tb s)) :
    rightCoactionSum R r μ Ts = α • rightCoactionSum R r μ Ta + β • rightCoactionSum R r μ Tb := by
  unfold rightCoactionSum
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [h s (mem_signWords.1 hs), TensorProduct.add_tmul, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul']

/-- The length of a word with two letters inserted. -/
theorem length_insertTwo {α : Type*} (μ : List α) {k : ℕ} (hk : k ≤ μ.length) (l u : α) :
    (μ.take k ++ l :: u :: μ.drop k).length = μ.length + 2 := by
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-- The sum for a word with two letters `l`, `u` inserted at the place `k`. -/
theorem rightCoactionSum_insertTwo {μ : List ℤˣ} {k : ℕ} (hk : k ≤ μ.length) (l u : ℤˣ)
    (Ts : List ℤˣ → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) :
    rightCoactionSum R r (μ.take k ++ l :: u :: μ.drop k) Ts =
      ∑ s ∈ signWords μ.length, ∑ b' : ℤˣ, ∑ b : ℤˣ,
        tmulMid (R := R) (listWord R (r ^ 4) (s.drop k) (μ.drop k))
          (listWord R (r ^ 4) (s.take k) (μ.take k))
          (StatedSkein.mk orientation R r (Ts (s.take k ++ b' :: b :: s.drop k)))
          (OqSL2.signGen b u * OqSL2.signGen b' l) := by
  unfold rightCoactionSum
  rw [length_insertTwo μ hk, sum_signWords_add_two hk]
  refine Finset.sum_congr rfl fun s hs => ?_
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  rw [tmulMid_apply, listWord_insertTwo (mem_signWords.1 hs)]

/-- The sum, with each word cut at the place `k`. -/
theorem rightCoactionSum_eq_sum_tmulMid (μ : List ℤˣ) (k : ℕ)
    (Ts : List ℤˣ → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) :
    rightCoactionSum R r μ Ts =
      ∑ s ∈ signWords μ.length,
        tmulMid (R := R) (listWord R (r ^ 4) (s.drop k) (μ.drop k))
          (listWord R (r ^ 4) (s.take k) (μ.take k))
          (StatedSkein.mk orientation R r (Ts s)) 1 := by
  unfold rightCoactionSum
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [tmulMid_apply, mul_one, ← listWord_eq_drop_mul_take (mem_signWords.1 hs)]

/-- A bilinear map applied to two multiples of `x` and two elements `g₁`, `g₂` whose combination
is a multiple of `1`. -/
theorem arc_aux {K A M : Type*} [AddCommGroup K] [Module R K] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] (B : K →ₗ[R] A →ₗ[R] M) (x : K) (g₁ g₂ : A) (c₁ c₂ c : R)
    (hg : c₁ • g₁ + c₂ • g₂ = c • 1) : B (c₂ • x) g₂ + B (c₁ • x) g₁ = c • B x 1 := by
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ← map_smul, ← map_smul,
    ← map_add, add_comm, hg, map_smul]

/-- **A trivial arc at the right edge.**  If the tangle `Ts' s'`, for `s'` the word `s` with
the letters `b'`, `b` inserted at the place `k`, is `Ts s` with a trivial arc with the states
`b`, `b'`, then the sum for a word `μ` with the letters `l`, `u` inserted at the place `k` is
the value of the arc with the states `u`, `l` times the sum for `μ`. -/
theorem rightCoactionSum_insertTwo_of_arc {μ : List ℤˣ} {k : ℕ} (hk : k ≤ μ.length) (l u : ℤˣ)
    {Ts Ts' : List ℤˣ → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (h : ∀ s, s.length = μ.length → ∀ b b' : ℤˣ,
      StatedSkein.mk orientation R r (Ts' (s.take k ++ b' :: b :: s.drop k)) =
        arcValue r b b' • StatedSkein.mk orientation R r (Ts s)) :
    rightCoactionSum R r (μ.take k ++ l :: u :: μ.drop k) Ts' =
      arcValue r u l • rightCoactionSum R r μ Ts := by
  rw [rightCoactionSum_insertTwo hk, rightCoactionSum_eq_sum_tmulMid μ k Ts, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := mem_signWords.1 hs
  simp only [sum_sign]
  rw [h s hs' 1 1, h s hs' (-1) 1, h s hs' 1 (-1), h s hs' (-1) (-1)]
  simp only [arcValue_one_one, arcValue_neg_one_neg_one, zero_smul, map_zero,
    LinearMap.zero_apply, zero_add, add_zero]
  exact arc_aux _ _ _ _ _ _ _ (arcValue_smul_signGen u l)

/-- **A state exchange at the right edge.**  If, for every word `s`, the tangle `T₁s` of `s`
with the letters `+`, `-` inserted at the place `k` is `q²` times the tangle `T₁s` of `s` with
the letters `-`, `+` inserted plus `r⁻¹` times the tangle `T₃s s`, then the sums for a word `μ`
with the letters `+`, `-`, respectively `-`, `+`, inserted at the place `k` and for `μ` satisfy
the same relation: these are the commutation relations of the generators of
`O_{q²}(SL(2))`. -/
theorem rightCoactionSum_insertTwo_of_exchange {μ : List ℤˣ} {k : ℕ} (hk : k ≤ μ.length)
    {T₁s T₃s : List ℤˣ → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (h : ∀ s, s.length = μ.length →
      StatedSkein.mk orientation R r (T₁s (s.take k ++ 1 :: -1 :: s.drop k)) =
        ((r ^ 4 : Rˣ) : R) •
            StatedSkein.mk orientation R r (T₁s (s.take k ++ -1 :: 1 :: s.drop k)) +
          ((r⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r (T₃s s)) :
    rightCoactionSum R r (μ.take k ++ 1 :: -1 :: μ.drop k) T₁s =
      ((r ^ 4 : Rˣ) : R) • rightCoactionSum R r (μ.take k ++ -1 :: 1 :: μ.drop k) T₁s +
        ((r⁻¹ : Rˣ) : R) • rightCoactionSum R r μ T₃s := by
  have hba : (OqSL2.b * OqSL2.a : OqSL2 R (r ^ 4)) =
      ((r ^ 4 : Rˣ) : R) • (OqSL2.a * OqSL2.b) := OqSL2.b_mul_a
  have hdc : (OqSL2.d * OqSL2.c : OqSL2 R (r ^ 4)) =
      ((r ^ 4 : Rˣ) : R) • (OqSL2.c * OqSL2.d) := OqSL2.d_mul_c
  have hbc : (OqSL2.b * OqSL2.c : OqSL2 R (r ^ 4)) = OqSL2.c * OqSL2.b := OqSL2.b_mul_c
  have had : (OqSL2.a * OqSL2.d : OqSL2 R (r ^ 4)) =
      1 + (((r ^ 4)⁻¹ : Rˣ) : R) • (OqSL2.c * OqSL2.b) := by
    have h := OqSL2.a_mul_d_sub (R := R) (q := r ^ 4)
    rw [hbc, sub_eq_iff_eq_add] at h
    exact h
  have hda : (OqSL2.d * OqSL2.a : OqSL2 R (r ^ 4)) =
      1 + ((r ^ 4 : Rˣ) : R) • (OqSL2.c * OqSL2.b) := by
    have h := OqSL2.d_mul_a_sub (R := R) (q := r ^ 4)
    rw [sub_eq_iff_eq_add] at h
    exact h
  rw [rightCoactionSum_insertTwo hk, rightCoactionSum_insertTwo hk,
    rightCoactionSum_eq_sum_tmulMid μ k T₃s, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [sum_sign, OqSL2.signGen_one_one, OqSL2.signGen_one_neg_one,
    OqSL2.signGen_neg_one_one, OqSL2.signGen_neg_one_neg_one]
  exact exchange_aux _ OqSL2.a OqSL2.b OqSL2.c OqSL2.d _ _ _ (Units.mul_inv (r ^ 4)) hba hdc hbc
    had hda _ _ _ _ _ (h s (mem_signWords.1 hs))

end sum

/-! ### The coaction -/

/-- The value of a trivial arc at the boundary, for all four pairs of states. -/
theorem mk_trivialArcUnion_eq_arcValue {R : Type*} [CommRing R] {r : Rˣ}
    (hC0 : ∀ T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      StatedTangle.IsTrivialArcUnion orientation (-1) 1 T T' →
        StatedSkein.mk orientation R r T' =
          -(((r⁻¹ : Rˣ) : R) ^ 5 • StatedSkein.mk orientation R r T))
    {T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)} {b b' : ℤˣ}
    (h : StatedTangle.IsTrivialArcUnion orientation b b' T T') :
    StatedSkein.mk orientation R r T' = arcValue r b b' • StatedSkein.mk orientation R r T := by
  rcases Int.units_eq_one_or b with rfl | rfl <;> rcases Int.units_eq_one_or b' with rfl | rfl
  · rw [arcValue_one_one, zero_smul]
    exact StatedSkein.mk_trivialArc_eq_zero (Or.inl h)
  · rw [arcValue_one_neg_one]
    exact StatedSkein.mk_trivialArc h
  · rw [arcValue_neg_one_one, neg_smul]
    exact hC0 T T' h
  · rw [arcValue_neg_one_neg_one, zero_smul]
    exact StatedSkein.mk_trivialArc_eq_zero (Or.inr h)

/-- **The coaction at the right edge, from the properties of the relabelling.**  Formula (37)
of Costantino and Lê defines a linear map on the stated skein algebra of the bigon, given: the
word on the right edge and its replacement exist and are unique, they are compatible with
isotopy and with the five relators, and a trivial arc with the states `-`, `+` has the value
`-r⁻⁵`. -/
theorem exists_rightCoaction_of_relabel (R : Type*) [CommRing R] (r : Rˣ)
    (hex : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      ∃ μ : List ℤˣ, ∀ s : List ℤˣ, s.length = μ.length → ∃ T', IsRightRelabel T T' μ s)
    (huniq : ∀ (T T₁ T₂ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (μ₁ μ₂ s₁ s₂ : List ℤˣ), IsRightRelabel T T₁ μ₁ s₁ → IsRightRelabel T T₂ μ₂ s₂ →
        μ₁ = μ₂ ∧ (s₁ = s₂ → T₁ = T₂))
    (hisoB : ∀ (T T' T₁ T₁' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (μ μ' s s' : List ℤˣ), T.IsotopicB T' → IsRightRelabel T T₁ μ s →
        IsRightRelabel T' T₁' μ' s' → μ = μ' ∧ (s = s' → T₁.IsotopicB T₁'))
    (hskeinB : ∀ (Tp TA TB Tp' TA' TB' :
        StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) (μ s : List ℤˣ),
      StatedTangle.IsSkeinTriple orientation Tp TA TB → IsRightRelabel Tp Tp' μ s →
        IsRightRelabel TA TA' μ s → IsRightRelabel TB TB' μ s →
        StatedTangle.IsSkeinTriple orientation Tp' TA' TB')
    (hskeinW : ∀ (Tp TA TB Tp' TA' TB' :
        StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (μp μA μB sp sA sB : List ℤˣ), StatedTangle.IsSkeinTriple orientation Tp TA TB →
        IsRightRelabel Tp Tp' μp sp → IsRightRelabel TA TA' μA sA →
        IsRightRelabel TB TB' μB sB → μp = μA ∧ μp = μB)
    (hloopB : ∀ (T T' T₁ T₁' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (μ μ' s s' : List ℤˣ), StatedTangle.IsTrivialLoopUnion orientation T T' →
        IsRightRelabel T T₁ μ s → IsRightRelabel T' T₁' μ' s' →
        μ = μ' ∧ (s = s' → StatedTangle.IsTrivialLoopUnion orientation T₁ T₁'))
    (harcB : ∀ (T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (u l : ℤˣ) (μ μ' : List ℤˣ), StatedTangle.IsTrivialArcUnion orientation u l T T' →
      ∀ T₀ T₀' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
        IsRightRelabel T T₀ μ μ → IsRightRelabel T' T₀' μ' μ' →
        (μ' = μ ∧ ∀ (s : List ℤˣ) T₁ T₁', IsRightRelabel T T₁ μ s → IsRightRelabel T' T₁' μ s →
          StatedTangle.IsTrivialArcUnion orientation u l T₁ T₁') ∨
        ∃ k ≤ μ.length, μ' = μ.take k ++ l :: u :: μ.drop k ∧
          ∀ (s : List ℤˣ) (b b' : ℤˣ) T₁ T₁', IsRightRelabel T T₁ μ s →
            IsRightRelabel T' T₁' μ' (s.take k ++ b' :: b :: s.drop k) →
            StatedTangle.IsTrivialArcUnion orientation b b' T₁ T₁')
    (hexchB : ∀ (T₁ T₂ T₃ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (u l : ℤˣ) (μ₁ μ₃ : List ℤˣ), StatedTangle.IsStateExchange orientation u l T₁ T₂ T₃ →
      ∀ T₁₀ T₃₀ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
        IsRightRelabel T₁ T₁₀ μ₁ μ₁ → IsRightRelabel T₃ T₃₀ μ₃ μ₃ →
        (μ₁ = μ₃ ∧ IsRightRelabel T₂ T₂ μ₁ μ₁ ∧
          ∀ (s : List ℤˣ) T₁' T₂' T₃', IsRightRelabel T₁ T₁' μ₁ s →
            IsRightRelabel T₂ T₂' μ₁ s → IsRightRelabel T₃ T₃' μ₃ s →
            StatedTangle.IsStateExchange orientation u l T₁' T₂' T₃') ∨
        ∃ k ≤ μ₃.length, μ₁ = μ₃.take k ++ l :: u :: μ₃.drop k ∧
          IsRightRelabel T₁ T₂ μ₁ (μ₃.take k ++ u :: l :: μ₃.drop k) ∧
          ∀ (s : List ℤˣ) (b b' : ℤˣ) T₁' T₂' T₃',
            IsRightRelabel T₁ T₁' μ₁ (s.take k ++ b' :: b :: s.drop k) →
            IsRightRelabel T₁ T₂' μ₁ (s.take k ++ b :: b' :: s.drop k) →
            IsRightRelabel T₃ T₃' μ₃ s →
            StatedTangle.IsStateExchange orientation b b' T₁' T₂' T₃')
    (hC0 : ∀ T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      StatedTangle.IsTrivialArcUnion orientation (-1) 1 T T' →
        StatedSkein.mk orientation R r T' =
          -(((r⁻¹ : Rˣ) : R) ^ 5 • StatedSkein.mk orientation R r T)) :
    ∃ Δr : StatedSkein orientation R r →ₗ[R] StatedSkein orientation R r ⊗[R] OqSL2 R (r ^ 4),
      ∀ (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) (n : ℕ)
        (μ : Fin n → ℤˣ)
        (Ts : (Fin n → ℤˣ) → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)),
        (∀ s, IsRightRelabel T (Ts s) (List.ofFn μ) (List.ofFn s)) →
        Δr (StatedSkein.mk orientation R r T) =
          ∑ s : Fin n → ℤˣ, StatedSkein.mk orientation R r (Ts s) ⊗ₜ[R] OqSL2.signWord s μ := by
  classical
  choose word hword using hex
  -- the relabelled tangle
  let relab : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → List ℤˣ →
      StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
    fun T s => if h : s.length = (word T).length then (hword T s h).choose else T
  have hrelab : ∀ T s, s.length = (word T).length → IsRightRelabel T (relab T s) (word T) s := by
    intro T s h
    simp only [relab, dif_pos h]
    exact (hword T s h).choose_spec
  have hself : ∀ T, IsRightRelabel T (relab T (word T)) (word T) (word T) :=
    fun T => hrelab T _ rfl
  have key : ∀ T T' μ s, IsRightRelabel T T' μ s → word T = μ ∧ relab T s = T' := by
    intro T T' μ s h
    have h1 : word T = μ := (huniq T _ _ _ _ _ _ (hself T) h).1
    have h2 : s.length = (word T).length := by rw [h1]; exact h.length_eq
    exact ⟨h1, (huniq T _ _ _ _ _ _ (hrelab T s h2) h).2 rfl⟩
  let f : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) →
      StatedSkein orientation R r ⊗[R] OqSL2 R (r ^ 4) :=
    fun T => rightCoactionSum R r (word T) (relab T)
  have hiso : ∀ T T', T.IsotopicB T' → f T = f T' := by
    intro T T' hT
    have hw : word T = word T' := (hisoB _ _ _ _ _ _ _ _ hT (hself T) (hself T')).1
    change rightCoactionSum R r (word T) (relab T) = rightCoactionSum R r (word T') (relab T')
    rw [← hw]
    refine rightCoactionSum_congr fun s hs => StatedSkein.mk_eq_of_isotopic ?_
    exact (hisoB _ _ _ _ _ _ _ _ hT (hrelab T s hs) (hrelab T' s (hw ▸ hs))).2 rfl
  have hskein : ∀ Tp T0 Ti, StatedTangle.IsSkeinTriple orientation Tp T0 Ti →
      f Tp = ((r ^ 2 : Rˣ) : R) • f T0 + (((r ^ 2)⁻¹ : Rˣ) : R) • f Ti := by
    intro Tp T0 Ti h
    obtain ⟨h0, hi⟩ := hskeinW _ _ _ _ _ _ _ _ _ _ _ _ h (hself Tp) (hself T0) (hself Ti)
    change rightCoactionSum R r (word Tp) (relab Tp) =
      _ • rightCoactionSum R r (word T0) (relab T0) + _ • rightCoactionSum R r (word Ti) (relab Ti)
    rw [← h0, ← hi]
    refine rightCoactionSum_eq_smul_add_smul _ _ fun s hs => StatedSkein.mk_skein ?_
    exact hskeinB _ _ _ _ _ _ _ _ h (hrelab Tp s hs) (h0 ▸ hrelab T0 s (h0 ▸ hs))
      (hi ▸ hrelab Ti s (hi ▸ hs))
  have hloop : ∀ T T', StatedTangle.IsTrivialLoopUnion orientation T T' →
      f T' = -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • f T) := by
    intro T T' h
    have hw : word T = word T' := (hloopB _ _ _ _ _ _ _ _ h (hself T) (hself T')).1
    change rightCoactionSum R r (word T') (relab T') =
      -(_ • rightCoactionSum R r (word T) (relab T))
    rw [← hw, ← neg_smul]
    refine rightCoactionSum_eq_smul _ fun s hs => ?_
    rw [neg_smul]
    exact StatedSkein.mk_loop
      ((hloopB _ _ _ _ _ _ _ _ h (hrelab T s hs) (hrelab T' s (hw ▸ hs))).2 rfl)
  have harc : ∀ (u l : ℤˣ) T T', StatedTangle.IsTrivialArcUnion orientation u l T T' →
      f T' = arcValue r u l • f T := by
    intro u l T T' h
    change rightCoactionSum R r (word T') (relab T') = _ • rightCoactionSum R r (word T) (relab T)
    rcases harcB T T' u l _ _ h _ _ (hself T) (hself T') with ⟨hw, hs⟩ | ⟨k, hk, hw, hs⟩
    · rw [hw]
      refine rightCoactionSum_eq_smul _ fun s hs' => mk_trivialArcUnion_eq_arcValue hC0 ?_
      exact hs s _ _ (hrelab T s hs') (hw ▸ hrelab T' s (hw ▸ hs'))
    · rw [hw]
      refine rightCoactionSum_insertTwo_of_arc hk l u fun s hs' b b' =>
        mk_trivialArcUnion_eq_arcValue hC0 ?_
      refine hs s b b' _ _ (hrelab T s hs') (hrelab T' _ ?_)
      rw [hw, length_insertTwo _ hk, length_insertTwo _ (hs' ▸ hk), hs']
  have hexch : ∀ T₁ T₂ T₃, StatedTangle.IsStateExchange orientation (-1) 1 T₁ T₂ T₃ →
      f T₁ = ((r ^ 4 : Rˣ) : R) • f T₂ + ((r⁻¹ : Rˣ) : R) • f T₃ := by
    intro T₁ T₂ T₃ h
    change rightCoactionSum R r (word T₁) (relab T₁) =
      _ • rightCoactionSum R r (word T₂) (relab T₂) + _ • rightCoactionSum R r (word T₃) (relab T₃)
    rcases hexchB T₁ T₂ T₃ (-1) 1 _ _ h _ _ (hself T₁) (hself T₃) with
      ⟨hw, h2, hs⟩ | ⟨k, hk, hw, h2, hs⟩
    · have hw2 : word T₂ = word T₁ := (key _ _ _ _ h2).1
      rw [hw2, ← hw]
      refine rightCoactionSum_eq_smul_add_smul _ _ fun s hs' => StatedSkein.mk_stateExchange ?_
      exact hs s _ _ _ (hrelab T₁ s hs') (hw2 ▸ hrelab T₂ s (hw2 ▸ hs'))
        (hw ▸ hrelab T₃ s (hw ▸ hs'))
    · -- the word of `T₂` and its relabellings
      have hlen2 : (word T₃).take k ++ (-1 : ℤˣ) :: 1 :: (word T₃).drop k =
          word T₂ := by
        obtain ⟨T'', h', -⟩ := h2.exists_relabel _ rfl
        exact ((key _ _ _ _ h').1).symm
      have hrel2 : ∀ s, s.length = (word T₂).length →
          relab T₂ s = relab T₁ s := by
        intro s hs'
        obtain ⟨T'', h', h''⟩ := h2.exists_relabel s (by rw [hs', ← hlen2])
        rw [(key _ _ _ _ h').2, (key _ _ _ _ h'').2]
      rw [hw, ← hlen2]
      have e2 : rightCoactionSum R r ((word T₃).take k ++ (-1 : ℤˣ) :: 1 :: (word T₃).drop k)
          (relab T₂) = rightCoactionSum R r
            ((word T₃).take k ++ (-1 : ℤˣ) :: 1 :: (word T₃).drop k) (relab T₁) :=
        rightCoactionSum_congr fun s hs' => by rw [hrel2 s (by rw [hs', hlen2])]
      rw [e2]
      refine rightCoactionSum_insertTwo_of_exchange hk fun s hs' =>
        StatedSkein.mk_stateExchange ?_
      have hl : ∀ b b' : ℤˣ, (s.take k ++ b' :: b :: s.drop k).length = (word T₁).length := by
        intro b b'
        rw [hw, length_insertTwo _ hk, length_insertTwo _ (hs' ▸ hk), hs']
      exact hs s (-1) 1 _ _ _ (hrelab T₁ _ (hl _ _)) (hrelab T₁ _ (hl _ _)) (hrelab T₃ s hs')
  obtain ⟨Δr, hΔ⟩ := StatedSkein.exists_lift orientation R r f hiso hskein hloop
    (fun T T' h => by rw [harc 1 (-1) T T' h, arcValue_one_neg_one])
    (fun T T' h => by
      rcases h with h | h
      · rw [harc 1 1 T T' h, arcValue_one_one, zero_smul]
      · rw [harc (-1) (-1) T T' h, arcValue_neg_one_neg_one, zero_smul])
    hexch
  refine ⟨Δr, fun T n μ Ts hTs => ?_⟩
  rw [hΔ]
  change rightCoactionSum R r (word T) (relab T) = _
  have hw : word T = List.ofFn μ := (key _ _ _ _ (hTs fun _ => 1)).1
  rw [hw]
  unfold rightCoactionSum
  rw [List.length_ofFn, sum_signWords]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(key _ _ _ _ (hTs s)).2, listWord_ofFn]

/-- There is a linear map from the stated skein algebra of the bigon to its tensor
product with `O_{q²}(SL(2))` which sends the class of a stated tangle `T` with the word `μ` on the
right edge to the sum, over all words `s` of the same length, of the class of `T` relabelled
by `s` tensor the word `signWord s μ` in the generators (the higher end first): formula (37) of
Costantino and Lê. -/
theorem exists_rightCoaction (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Δr : StatedSkein orientation R r →ₗ[R] StatedSkein orientation R r ⊗[R] OqSL2 R (r ^ 4),
      ∀ (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) (n : ℕ)
        (μ : Fin n → ℤˣ)
        (Ts : (Fin n → ℤˣ) → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)),
        (∀ s, IsRightRelabel T (Ts s) (List.ofFn μ) (List.ofFn s)) →
        Δr (StatedSkein.mk orientation R r T) =
          ∑ s : Fin n → ℤˣ, StatedSkein.mk orientation R r (Ts s) ⊗ₜ[R] OqSL2.signWord s μ :=
  exists_rightCoaction_of_relabel R r exists_isRightRelabel
    (fun _ _ _ _ _ _ _ h₁ h₂ => h₁.unique h₂)
    (fun _ _ _ _ _ _ _ _ hT h h' => h.isotopicB hT h')
    (fun _ _ _ _ _ _ _ _ h hp hA hB => hp.isSkeinTriple h hA hB)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h hp hA hB => hp.eq_of_isSkeinTriple h hA hB)
    (fun _ _ _ _ _ _ _ _ h hT hT' => hT.isTrivialLoopUnion h hT')
    (fun _ _ _ _ _ _ h _ _ hT hT' => hT.isTrivialArcUnion h hT')
    (fun _ _ _ _ _ _ _ h _ _ h₁ h₃ => h₁.isStateExchange h h₃)
    (fun _ _ h => by
      rw [StatedSkein.mk_trivialArc_neg_pos R r h, ← inv_pow, Units.val_pow_eq_pow_val])

/-- The coaction at the right edge on parallel arcs: the class of the arcs with the states `η`,
`μ` goes to the sum over the sequences `s` of the classes of the arcs with the states `η`, `s`
tensor the words `signWord s μ`. -/
theorem exists_rightCoaction_arcs (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Δr : StatedSkein orientation R r →ₗ[R] StatedSkein orientation R r ⊗[R] OqSL2 R (r ^ 4),
      ∀ (n : ℕ) (η μ : Fin n → ℤˣ),
        Δr (arcs R r η μ) = ∑ s : Fin n → ℤˣ, arcs R r η s ⊗ₜ[R] OqSL2.signWord s μ := by
  obtain ⟨Δr, hΔ⟩ := exists_rightCoaction R r
  exact ⟨Δr, fun n η μ => hΔ _ n μ (fun s => arcs.tangle 1 η s) fun s =>
    isRightRelabel_arcs η μ s⟩

end Skein.Bigon
