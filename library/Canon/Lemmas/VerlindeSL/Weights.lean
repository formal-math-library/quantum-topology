/-
Contents of words and weight spaces of the word comodules of `O_q(SL_n)`.
-/
import Canon.Lemmas.Hecke.WordContent
import Canon.Lemmas.KazhdanWenzl.WordComodule
import Canon.Lemmas.VerlindeSL.TensorSquare
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Weights of the word comodules of `O_q(SL_n)`

Let `W_m` be the comodule of words of length `m` in `n` letters over `O_q(SL_n)`, `q : ℂˣ`
(`QuantumGroup.OqSL.wordComodule`). The content of a word counts its letters
(`HeckeAlgebraB.TensorRep.wordContent`), and the words of one content span a weight space of
`W_m` for the diagonal torus.

* `VerlindeSL.wordWeight`: the span of the words of one content.
* `VerlindeSL.lastCoeff`: the part of a vector of `W_(m+1)` at a last letter `b`, a vector of
  `W_m`; a vector is the sum of its parts with the letters appended
  (`VerlindeSL.sum_app_lastCoeff`).
* `VerlindeSL.torusChar`: the characters `x i j ↦ δ_ij a_i` of `O_q(SL_n)`, `∏ a_i = 1`; they
  act on a word by the monomial of its content (`VerlindeSL.act_torusChar_apply`) and separate
  the contents of one size (`VerlindeSL.exists_torus_ne`).
* `VerlindeSL.filter_wordContent_mem`: a subspace of `W_m` stable under the action of all
  linear functionals contains the parts of each content of its vectors.
* `VerlindeSL.toLinearMap_mem_wordWeight`: endomorphisms of `W_m` preserve the weight spaces.
* `VerlindeSL.act_rCoeff_app`: the matrix coefficients `φ_ij` of the vector representation
  (`QuantumGroup.OqSL.rCoeff`) on words with a letter appended;
  `VerlindeSL.act_rCoeff_mem_wordWeight`: `φ_ij` moves the content `μ` to `μ + ε_j - ε_i`.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

open HeckeAlgebraB.TensorRep (wordContent)

namespace VerlindeSL

section Content

variable {n m : ℕ}

/-- The content of a word of length `m` has sum `m`. -/
theorem sum_wordContent (J : Fin m → Fin n) : ∑ i, wordContent J i = m := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin n))) (f := J) fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- Appending the letter `b` to a word adds `ε_b` to its content. -/
theorem wordContent_snoc (J : Fin m → Fin n) (b : Fin n) :
    wordContent (Fin.snoc J b : Fin (m + 1) → Fin n) = wordContent J + Pi.single b 1 := by
  funext i
  simp only [wordContent, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Pi.add_apply, Pi.single_apply]
  congr 1
  by_cases h : b = i
  · simp [h]
  · simp [h, Ne.symm h]

/-- The product of the values of a function at the letters of a word is the monomial of the
content of the word. -/
theorem prod_apply_eq_prod_pow_wordContent {R : Type*} [CommMonoid R] (a : Fin n → R)
    (J : Fin m → Fin n) : ∏ p, a (J p) = ∏ i, a i ^ wordContent J i := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := J)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => a i) (fun p hp => by rw [(Finset.mem_filter.1 hp).2]),
    Finset.prod_const]
  rfl

variable (n m)

/-- The weight space of content `μ` in the words of length `m`: the span of the words in which
each letter `i` occurs `μ i` times. -/
def wordWeight (μ : Fin n → ℕ) : Submodule ℂ ((Fin m → Fin n) →₀ ℂ) :=
  Finsupp.supported ℂ ℂ {J | wordContent J = μ}

variable {n m}

/-- A vector has content `μ` when all the words in it have content `μ`. -/
theorem mem_wordWeight_iff {μ : Fin n → ℕ} {u : (Fin m → Fin n) →₀ ℂ} :
    u ∈ wordWeight n m μ ↔ ∀ J, u J ≠ 0 → wordContent J = μ := by
  rw [wordWeight, Finsupp.mem_supported']
  constructor
  · intro h J hJ
    by_contra hne
    exact hJ (h J hne)
  · intro h J hJ
    by_contra hne
    exact hJ (h J hne)

/-- A word lies in the weight space of its content. -/
theorem single_mem_wordWeight (J : Fin m → Fin n) (x : ℂ) :
    Finsupp.single J x ∈ wordWeight n m (wordContent J) :=
  Finsupp.single_mem_supported ℂ x rfl

/-- The contents of the words of length `m` have sum `m`. -/
theorem sum_eq_of_mem_wordWeight {μ : Fin n → ℕ} {u : (Fin m → Fin n) →₀ ℂ}
    (hu : u ∈ wordWeight n m μ) (hu0 : u ≠ 0) : ∑ i, μ i = m := by
  obtain ⟨J, hJ⟩ := Finsupp.ne_iff.1 hu0
  rw [Finsupp.zero_apply] at hJ
  rw [← mem_wordWeight_iff.1 hu J hJ, sum_wordContent]

variable (n m)

/-- The part of a vector of words of length `m + 1` at the last letter `b`: the word `J b` goes
to the word `J`, the words with another last letter go to zero. -/
noncomputable def lastCoeff (b : Fin n) :
    ((Fin (m + 1) → Fin n) →₀ ℂ) →ₗ[ℂ] ((Fin m → Fin n) →₀ ℂ) :=
  Finsupp.lcomapDomain (fun J => (Fin.snoc J b : Fin (m + 1) → Fin n))
    (Fin.snoc_left_injective (α := fun _ => Fin n) b)

variable {n m}

/-- The coefficients of the part at the last letter `b`. -/
theorem lastCoeff_apply (b : Fin n) (u : (Fin (m + 1) → Fin n) →₀ ℂ) (J : Fin m → Fin n) :
    lastCoeff n m b u J = u (Fin.snoc J b) :=
  rfl

/-- The part at the last letter `b` of a vector with the letter `b'` appended. -/
theorem lastCoeff_app (b b' : Fin n) (y : (Fin m → Fin n) →₀ ℂ) :
    lastCoeff n m b (HeckeAlgebraB.TensorRep.app m b' y) = if b = b' then y else 0 := by
  ext J
  rw [lastCoeff_apply]
  by_cases h : b = b'
  · subst h
    rw [if_pos rfl, HeckeAlgebraB.TensorRep.app_apply_snoc]
  · rw [if_neg h, HeckeAlgebraB.TensorRep.app_apply_of_ne _ _ _ (by simpa using h),
      Finsupp.zero_apply]

/-- A vector of words of length `m + 1` is the sum of its parts at the last letters, with the
letters appended. -/
theorem sum_app_lastCoeff (u : (Fin (m + 1) → Fin n) →₀ ℂ) :
    ∑ b, HeckeAlgebraB.TensorRep.app m b (lastCoeff n m b u) = u := by
  ext L
  obtain ⟨⟨l, L⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n).surjective L
  have hL : (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n) (l, L) = Fin.snoc L l := rfl
  rw [hL, Finsupp.finsetSum_apply, Finset.sum_eq_single l]
  · rw [HeckeAlgebraB.TensorRep.app_apply_snoc, lastCoeff_apply]
  · intro b _ hb
    exact HeckeAlgebraB.TensorRep.app_apply_of_ne _ _ _ (by simpa using Ne.symm hb)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A vector of words of length `m + 1` is determined by its parts at the last letters. -/
theorem eq_of_forall_lastCoeff_eq {u u' : (Fin (m + 1) → Fin n) →₀ ℂ}
    (h : ∀ b, lastCoeff n m b u = lastCoeff n m b u') : u = u' := by
  rw [← sum_app_lastCoeff u, ← sum_app_lastCoeff u']
  exact Finset.sum_congr rfl fun b _ => by rw [h b]

/-- The part at the last letter `b` of a vector of content `ν` has content `ν - ε_b`. -/
theorem lastCoeff_mem_wordWeight {ν κ : Fin n → ℕ} {u : (Fin (m + 1) → Fin n) →₀ ℂ}
    (hu : u ∈ wordWeight n (m + 1) ν) (b : Fin n) (hκ : κ + Pi.single b 1 = ν) :
    lastCoeff n m b u ∈ wordWeight n m κ := by
  rw [mem_wordWeight_iff] at hu ⊢
  intro J hJ
  have h := hu _ hJ
  rw [wordContent_snoc, ← hκ] at h
  exact add_right_cancel h

/-- A vector of a content without the letter `b` has no part at the last letter `b`. -/
theorem lastCoeff_eq_zero_of_mem_wordWeight {ν : Fin n → ℕ} {u : (Fin (m + 1) → Fin n) →₀ ℂ}
    (hu : u ∈ wordWeight n (m + 1) ν) (b : Fin n) (hb : ν b = 0) : lastCoeff n m b u = 0 := by
  ext J
  rw [lastCoeff_apply, Finsupp.zero_apply]
  by_contra h
  have h1 := congrFun (mem_wordWeight_iff.1 hu _ h) b
  rw [wordContent_snoc, Pi.add_apply, Pi.single_eq_same, hb] at h1
  exact Nat.succ_ne_zero _ h1

/-- The Hecke algebra on `m` strands acts on the parts at the last letter. -/
theorem lastCoeff_wordRep_incl (q : ℂˣ)
    (h : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) (b : Fin n)
    (u : (Fin (m + 1) → Fin n) →₀ ℂ) :
    lastCoeff n m b (OqSL.wordRep q n (m + 1)
        (HeckeAlgebraB.incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) h) u) =
      OqSL.wordRep q n m h (lastCoeff n m b u) := by
  conv_lhs => rw [← sum_app_lastCoeff u]
  rw [map_sum, map_sum, Finset.sum_eq_single b]
  · rw [HeckeAlgebraB.TensorRep.rep_incl_app, lastCoeff_app, if_pos rfl]
  · intro b' _ hb'
    rw [HeckeAlgebraB.TensorRep.rep_incl_app, lastCoeff_app, if_neg (Ne.symm hb')]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Content

section Torus

variable {q : ℂˣ} {n m : ℕ}

/-- The action of a linear functional on a word: the word `J` goes to the combination of the
words `I` with the values of the functional at the monomials `x_{IJ}`. -/
theorem act_wordComodule_single (φ : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ) (J : Fin m → Fin n) :
    FDComod.act φ (OqSL.wordComodule q n m) (Finsupp.single J 1) =
      ∑ I : Fin m → Fin n, φ (OqSL.mono q n I J) • Finsupp.single I (1 : ℂ) := by
  rw [FDComod.act_apply, OqSL.wordComodule_coact, OqSL.wordCoact_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- A character of `O_q(SL_n)` that vanishes on the generators off the diagonal acts on words
diagonally, by the monomials of their contents in its values on the diagonal. -/
theorem act_diagonal_apply (χ : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ) (a : Fin n → ℂ)
    (hχ : ∀ s r, χ (OqSL.x s r) = if s = r then a s else 0) (u : (Fin m → Fin n) →₀ ℂ)
    (J : Fin m → Fin n) :
    FDComod.act χ.toLinearMap (OqSL.wordComodule q n m) u J =
      (∏ i, a i ^ wordContent J i) * u J := by
  classical
  have hmono : ∀ I K : Fin m → Fin n,
      χ (OqSL.mono q n I K) = if I = K then ∏ p, a (K p) else 0 := by
    intro I K
    rw [OqSL.mono_eq_prod, map_list_prod, List.map_ofFn, List.prod_ofFn]
    by_cases hIK : I = K
    · subst hIK
      rw [if_pos rfl]
      exact Finset.prod_congr rfl fun p _ => by rw [Function.comp_apply, hχ, if_pos rfl]
    · rw [if_neg hIK]
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hIK
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [Function.comp_apply, hχ, if_neg hp])
  have hact : ∀ K : Fin m → Fin n,
      FDComod.act χ.toLinearMap (OqSL.wordComodule q n m) (Finsupp.single K 1) =
        (∏ i, a i ^ wordContent K i) • Finsupp.single K (1 : ℂ) := by
    intro K
    rw [act_wordComodule_single, Finset.sum_eq_single K]
    · rw [AlgHom.toLinearMap_apply, hmono, if_pos rfl, prod_apply_eq_prod_pow_wordContent]
    · intro I _ hI
      rw [AlgHom.toLinearMap_apply, hmono, if_neg hI, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single K x =>
    have hK : (Finsupp.single K x : (Fin m → Fin n) →₀ ℂ) = x • Finsupp.single K 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hK, map_smul, hact, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Finsupp.single_apply]
    by_cases hKJ : K = J
    · subst hKJ
      rw [if_pos rfl, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    · rw [if_neg hKJ, smul_zero, smul_zero, mul_zero]

/-- The character of `O_q(SL_n)` at a diagonal matrix of determinant one: `x i j ↦ δ_ij a_i`. -/
noncomputable def torusChar (q : ℂˣ) {n : ℕ} (a : Fin n → ℂ) (ha : ∏ i, a i = 1) :
    (OqSL ℂ q n).1 →ₐ[ℂ] ℂ :=
  OqSL.lift (fun i j => if i = j then a i else 0)
    (rel_diagonal q a (fun _ _ => mul_comm _ _) (by rw [List.prod_ofFn]; exact ha))

/-- The characters of the diagonal torus on the generators. -/
theorem torusChar_x (a : Fin n → ℂ) (ha : ∏ i, a i = 1) (i j : Fin n) :
    torusChar q a ha (OqSL.x i j) = if i = j then a i else 0 :=
  OqSL.lift_x _ _ i j

/-- The torus acts on a word by the monomial of its content. -/
theorem act_torusChar_apply (a : Fin n → ℂ) (ha : ∏ i, a i = 1) (u : (Fin m → Fin n) →₀ ℂ)
    (J : Fin m → Fin n) :
    FDComod.act (torusChar q a ha).toLinearMap (OqSL.wordComodule q n m) u J =
      (∏ i, a i ^ wordContent J i) * u J :=
  act_diagonal_apply _ a (torusChar_x a ha) u J

/-- Two different contents of the same size are separated by a point of the torus. -/
theorem exists_torus_ne {μ μ' : Fin n → ℕ} (hs : ∑ i, μ i = ∑ i, μ' i) (h : μ ≠ μ') :
    ∃ a : Fin n → ℂ, ∏ i, a i = 1 ∧ ∏ i, a i ^ μ i ≠ ∏ i, a i ^ μ' i := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hn : 0 < n := i.pos
  obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq ((2 : ℂ)⁻¹) hn
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hs2
    exact two_ne_zero (inv_eq_zero.1 hs2.symm)
  have key : ∀ ν : Fin n → ℕ, ∏ j, (s * if j = i then (2 : ℂ) else 1) ^ ν j =
      s ^ (∑ j, ν j) * 2 ^ ν i := by
    intro ν
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ite_pow, one_pow,
      Finset.prod_ite_eq', Finset.mem_univ, if_true]
  refine ⟨fun j => s * if j = i then 2 else 1, ?_, ?_⟩
  · simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite_eq', Finset.mem_univ, if_true, hs2]
    norm_num
  · rw [key, key, hs]
    intro he
    have h2 := mul_left_cancel₀ (pow_ne_zero _ hs0) he
    have h3 : (2 : ℕ) ^ μ i = 2 ^ μ' i := by exact_mod_cast h2
    exact hi (Nat.pow_right_injective le_rfl h3)

/-- A subspace of words stable under the action of the linear functionals is graded by content:
it contains the parts of each content of its vectors. -/
theorem filter_wordContent_mem (D : Submodule ℂ ((Fin m → Fin n) →₀ ℂ))
    (hD : ∀ φ : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ, ∀ w ∈ D, FDComod.act φ (OqSL.wordComodule q n m) w ∈ D)
    (μ : Fin n → ℕ) {u : (Fin m → Fin n) →₀ ℂ} (hu : u ∈ D) :
    Finsupp.filter (fun J => wordContent J = μ) u ∈ D := by
  classical
  by_cases hμ : ∑ i, μ i = m
  · have key : ∀ S : Finset (Fin n → ℕ), (∀ ν ∈ S, ν ≠ μ ∧ ∑ i, ν i = m) →
        ∃ u' ∈ D, (∀ J, wordContent J = μ → u' J = u J) ∧
          ∀ J, wordContent J ∈ S → u' J = 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        exact fun _ => ⟨u, hu, fun _ _ => rfl, fun J hJ => absurd hJ (Finset.notMem_empty _)⟩
      | insert ν S hν ih =>
        intro hS
        obtain ⟨u', hu', h1, h2⟩ := ih fun ν' hν' => hS ν' (Finset.mem_insert_of_mem hν')
        obtain ⟨hνμ, hνm⟩ := hS ν (Finset.mem_insert_self ν S)
        obtain ⟨a, ha, hne⟩ := exists_torus_ne (hμ.trans hνm.symm) (Ne.symm hνμ)
        have hsub : ∏ i, a i ^ μ i - ∏ i, a i ^ ν i ≠ 0 := sub_ne_zero.2 hne
        refine ⟨(∏ i, a i ^ μ i - ∏ i, a i ^ ν i)⁻¹ •
            (FDComod.act (torusChar q a ha).toLinearMap (OqSL.wordComodule q n m) u' -
              (∏ i, a i ^ ν i) • u'),
          D.smul_mem _ (D.sub_mem (hD _ u' hu') (D.smul_mem _ hu')), ?_, ?_⟩
        · intro J hJ
          rw [Finsupp.smul_apply, Finsupp.sub_apply, act_torusChar_apply, Finsupp.smul_apply, hJ,
            h1 J hJ, smul_eq_mul, smul_eq_mul, ← sub_mul, ← mul_assoc, inv_mul_cancel₀ hsub,
            one_mul]
        · intro J hJ
          rw [Finsupp.smul_apply, Finsupp.sub_apply, act_torusChar_apply, Finsupp.smul_apply]
          rcases Finset.mem_insert.1 hJ with hJν | hJS
          · rw [hJν, smul_eq_mul, smul_eq_mul, sub_self, mul_zero]
          · rw [h2 J hJS, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, sub_self, mul_zero]
    obtain ⟨u', hu', h1, h2⟩ := key ((Finset.univ.image
      (wordContent : (Fin m → Fin n) → Fin n → ℕ)).erase μ) (by
        intro ν hν
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hν
        obtain ⟨J, -, rfl⟩ := Finset.mem_image.1 hmem
        exact ⟨hne, sum_wordContent J⟩)
    have he : Finsupp.filter (fun J => wordContent J = μ) u = u' := by
      ext J
      rw [Finsupp.filter_apply]
      by_cases hJ : wordContent J = μ
      · rw [if_pos hJ, h1 J hJ]
      · rw [if_neg hJ,
          h2 J (Finset.mem_erase.2 ⟨hJ, Finset.mem_image_of_mem _ (Finset.mem_univ J)⟩)]
    rw [he]
    exact hu'
  · have he : Finsupp.filter (fun J => wordContent J = μ) u = 0 := by
      ext J
      rw [Finsupp.filter_apply, if_neg, Finsupp.zero_apply]
      rintro rfl
      exact hμ (sum_wordContent J)
    rw [he]
    exact D.zero_mem

/-- A nonzero stable subspace of words contains a nonzero weight vector. -/
theorem exists_mem_wordWeight_of_stable (D : Submodule ℂ ((Fin m → Fin n) →₀ ℂ))
    (hD : ∀ φ : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ, ∀ w ∈ D, FDComod.act φ (OqSL.wordComodule q n m) w ∈ D)
    (hD0 : D ≠ ⊥) : ∃ μ : Fin n → ℕ, ∃ u ∈ D, u ≠ 0 ∧ u ∈ wordWeight n m μ := by
  classical
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff D).1 hD0
  obtain ⟨J, hJ⟩ := Finsupp.ne_iff.1 hu0
  rw [Finsupp.zero_apply] at hJ
  refine ⟨wordContent J, Finsupp.filter (fun K => wordContent K = wordContent J) u,
    filter_wordContent_mem D hD _ hu, ?_, ?_⟩
  · intro h0
    have h1 := DFunLike.congr_fun h0 J
    rw [Finsupp.filter_apply, if_pos rfl, Finsupp.zero_apply] at h1
    exact hJ h1
  · rw [mem_wordWeight_iff]
    intro K hK
    rw [Finsupp.filter_apply] at hK
    by_contra hne
    exact hK (if_neg hne)

/-- Endomorphisms of the comodule of words preserve the weight spaces. -/
theorem toLinearMap_mem_wordWeight (f : End (OqSL.wordComodule q n m)) {μ : Fin n → ℕ}
    {u : (Fin m → Fin n) →₀ ℂ} (hu : u ∈ wordWeight n m μ) :
    FDComod.Hom.toLinearMap f u ∈ wordWeight n m μ := by
  by_cases hu0 : u = 0
  · rw [hu0, map_zero]
    exact Submodule.zero_mem _
  have hμ := sum_eq_of_mem_wordWeight hu hu0
  rw [mem_wordWeight_iff]
  intro J hJ
  by_contra hne
  obtain ⟨a, ha, hane⟩ := exists_torus_ne ((sum_wordContent J).trans hμ.symm) hne
  have h1 : FDComod.act (torusChar q a ha).toLinearMap (OqSL.wordComodule q n m) u =
      (∏ i, a i ^ μ i) • u := by
    ext K
    rw [act_torusChar_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hK : u K = 0
    · rw [hK, mul_zero, mul_zero]
    · rw [mem_wordWeight_iff.1 hu K hK]
  have h2 := LinearMap.congr_fun (FDComod.act_comm (torusChar q a ha).toLinearMap f) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, map_smul] at h2
  have h3 := DFunLike.congr_fun h2 J
  rw [act_torusChar_apply, Finsupp.smul_apply, smul_eq_mul] at h3
  exact hane (mul_right_cancel₀ hJ h3.symm)

variable {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- The matrix coefficients of the vector representation on the basis of the vector comodule:
`φ_jj` multiplies `e_b` by `c q` if `b = j` and by `c` otherwise, `φ_kj` with `j < k` sends `e_k`
to `c (q - q⁻¹) e_j` and kills the other basis vectors, and `φ_kj = 0` for `k < j`. -/
theorem act_rCoeff_vectorComodule_single (k j b : Fin n) :
    FDComod.act (OqSL.rCoeff q hc k j) (OqSL.vectorComodule q n) (Pi.single b 1) =
      (if k = j then (c * (if j = b then (q : ℂ) else 1)) • (Pi.single b 1 : Fin n → ℂ) else 0) +
        if j < k ∧ k = b then (c * ((q : ℂ) - (↑q⁻¹ : ℂ))) • (Pi.single j 1 : Fin n → ℂ)
        else 0 := by
  rcases lt_trichotomy k j with h | rfl | h
  · have h0 : OqSL.rCoeff q hc k j = 0 := LinearMap.ext fun a => OqSL.rRep_apply_of_lt q hc a h
    rw [h0, FDComod.act_zero, LinearMap.zero_apply, if_neg h.ne,
      if_neg (fun hh : j < k ∧ k = b => lt_asymm h hh.1), add_zero]
  · rw [act_rCoeff_diag_vectorComodule_single, if_pos rfl,
      if_neg (fun hh : k < k ∧ k = b => lt_irrefl _ hh.1), add_zero]
  · rw [act_rCoeff_vectorComodule_apply hc h, if_neg h.ne']
    by_cases hkb : k = b
    · subst hkb
      rw [if_pos ⟨h, rfl⟩, Pi.single_eq_same, mul_one, zero_add]
    · rw [if_neg (fun hh : j < k ∧ k = b => hkb hh.2), Pi.single_eq_of_ne hkb, mul_zero,
        zero_smul, zero_add]

/-- The matrix coefficients of the vector representation on words with a letter appended:
`φ_ij (y b) = c q ^ [j = b] (φ_ij y) b + [j < b] c (q - q⁻¹) (φ_ib y) j`. -/
theorem act_rCoeff_app (i j b : Fin n) (y : (Fin m → Fin n) →₀ ℂ) :
    FDComod.act (OqSL.rCoeff q hc i j) (OqSL.wordComodule q n (m + 1))
        (HeckeAlgebraB.TensorRep.app m b y) =
      (c * (if j = b then (q : ℂ) else 1)) • HeckeAlgebraB.TensorRep.app m b
          (FDComod.act (OqSL.rCoeff q hc i j) (OqSL.wordComodule q n m) y) +
        if j < b then (c * ((q : ℂ) - (↑q⁻¹ : ℂ))) • HeckeAlgebraB.TensorRep.app m j
          (FDComod.act (OqSL.rCoeff q hc i b) (OqSL.wordComodule q n m) y) else 0 := by
  apply (OqSL.wordSuccEquiv n m).injective
  have h1 := LinearMap.congr_fun
    (FDComod.act_comm (OqSL.rCoeff q hc i j) (OqSL.wordSuccIso q n m).hom)
    (HeckeAlgebraB.TensorRep.app m b y)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
  have e : ∀ u, FDComod.Hom.toLinearMap (OqSL.wordSuccIso q n m).hom u =
      OqSL.wordSuccEquiv n m u := fun _ => rfl
  rw [e, e, OqSL.wordSuccEquiv_app] at h1
  rw [h1, act_rCoeff_tensor]
  simp only [act_rCoeff_vectorComodule_single hc, TensorProduct.tmul_add, Finset.sum_add_distrib]
  rw [map_add, map_smul, OqSL.wordSuccEquiv_app]
  congr 1
  · rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, TensorProduct.tmul_smul]
    · intro k _ hk
      rw [if_neg hk, TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single b]
    · by_cases hjb : j < b
      · rw [if_pos ⟨hjb, rfl⟩, if_pos hjb, map_smul, OqSL.wordSuccEquiv_app,
          TensorProduct.tmul_smul]
      · rw [if_neg (fun hh => hjb hh.1), if_neg hjb, TensorProduct.tmul_zero, map_zero]
    · intro k _ hk
      rw [if_neg (fun hh => hk hh.2), TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Appending a letter carries the span of a set of words into the span of every set that
contains the extended words. -/
theorem app_mem_supported {S : Set (Fin m → Fin n)} {T : Set (Fin (m + 1) → Fin n)} (b : Fin n)
    (hST : ∀ I ∈ S, (Fin.snoc I b : Fin (m + 1) → Fin n) ∈ T) {y : (Fin m → Fin n) →₀ ℂ}
    (hy : y ∈ Finsupp.supported ℂ ℂ S) :
    HeckeAlgebraB.TensorRep.app m b y ∈ Finsupp.supported ℂ ℂ T := by
  have h1 : HeckeAlgebraB.TensorRep.app m b y ∈ (Finsupp.supported ℂ ℂ S).map
      (Finsupp.lmapDomain ℂ ℂ fun f : Fin m → Fin n => (Fin.snoc f b : Fin (m + 1) → Fin n)) :=
    Submodule.mem_map_of_mem hy
  rw [Finsupp.lmapDomain_supported] at h1
  exact Finsupp.supported_mono (Set.image_subset_iff.2 hST) h1

/-- The matrix coefficient `φ_ij` sends a word `J` into the span of the words `I` with
`content I + ε_i = content J + ε_j`. -/
theorem act_rCoeff_single_mem : ∀ (m : ℕ) (i j : Fin n) (J : Fin m → Fin n),
    FDComod.act (OqSL.rCoeff q hc i j) (OqSL.wordComodule q n m) (Finsupp.single J 1) ∈
      Finsupp.supported ℂ ℂ {I : Fin m → Fin n |
        wordContent I + Pi.single i 1 = wordContent J + Pi.single j 1}
  | 0, i, j, J => by
    rw [act_wordComodule_single]
    refine Submodule.sum_mem _ fun I _ => ?_
    rw [OqSL.mono_zero, OqSL.rCoeff_apply, map_one, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, one_smul]
      exact Finsupp.single_mem_supported ℂ _ (by rw [Set.mem_ofPred_eq, Subsingleton.elim I J])
    · rw [if_neg hij, zero_smul]
      exact Submodule.zero_mem _
  | m + 1, i, j, J => by
    obtain ⟨⟨b, J'⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n).surjective J
    have hJ : (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n) (b, J') = Fin.snoc J' b := rfl
    have e1 : (Finsupp.single (Fin.snoc J' b : Fin (m + 1) → Fin n) (1 : ℂ)) =
        HeckeAlgebraB.TensorRep.app m b (Finsupp.single J' 1) :=
      (HeckeAlgebraB.TensorRep.app_bas b J').symm
    rw [hJ, e1, act_rCoeff_app]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _
      (app_mem_supported b ?_ (act_rCoeff_single_mem m i j J'))) ?_
    · intro I hI
      rw [Set.mem_ofPred_eq] at hI ⊢
      rw [wordContent_snoc, wordContent_snoc, add_right_comm, hI, add_right_comm]
    · split_ifs with hjb
      · refine Submodule.smul_mem _ _ (app_mem_supported j ?_ (act_rCoeff_single_mem m i b J'))
        intro I hI
        rw [Set.mem_ofPred_eq] at hI ⊢
        rw [wordContent_snoc, wordContent_snoc, add_right_comm, hI]
      · exact Submodule.zero_mem _

/-- The matrix coefficient `φ_ij` moves the content `μ` to `μ + ε_j - ε_i`. -/
theorem act_rCoeff_mem_wordWeight {i j : Fin n} {μ μ' : Fin n → ℕ}
    (h : μ' + Pi.single i 1 = μ + Pi.single j 1) {u : (Fin m → Fin n) →₀ ℂ}
    (hu : u ∈ wordWeight n m μ) :
    FDComod.act (OqSL.rCoeff q hc i j) (OqSL.wordComodule q n m) u ∈ wordWeight n m μ' := by
  have hle : wordWeight n m μ ≤ (wordWeight n m μ').comap
      (FDComod.act (OqSL.rCoeff q hc i j) (OqSL.wordComodule q n m)) := by
    rw [wordWeight, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨J, hJ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Finsupp.supported_mono ?_ (act_rCoeff_single_mem hc m i j J)
    intro I hI
    rw [Set.mem_ofPred_eq] at hI hJ ⊢
    rw [hJ, ← h] at hI
    exact add_right_cancel hI
  exact hle hu

/-- The matrix coefficient `φ_ij`, `j < i`, kills the words without the letter `i`. -/
theorem act_rCoeff_eq_zero_of_mem_wordWeight {i j : Fin n} (hji : j < i) {μ : Fin n → ℕ}
    (hμ : μ i = 0) {u : (Fin m → Fin n) →₀ ℂ} (hu : u ∈ wordWeight n m μ) :
    FDComod.act (OqSL.rCoeff q hc i j) (OqSL.wordComodule q n m) u = 0 := by
  have hle : wordWeight n m μ ≤
      LinearMap.ker (FDComod.act (OqSL.rCoeff q hc i j) (OqSL.wordComodule q n m)) := by
    rw [wordWeight, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨J, hJ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have h1 := act_rCoeff_single_mem hc m i j J
    have h2 : {I : Fin m → Fin n |
        wordContent I + Pi.single i 1 = wordContent J + Pi.single j 1} = ∅ := by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hI
      have h3 := congrFun hI i
      rw [Set.mem_ofPred_eq] at hJ
      rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji.ne', hJ, hμ] at h3
      omega
    rw [h2, Finsupp.supported_empty] at h1
    exact (Submodule.mem_bot ℂ).1 h1
  exact hle hu

/-- The diagonal matrix coefficient `φ_jj` acts on the content `μ` by `c ^ m * q ^ μ j`. -/
theorem act_rCoeff_diag_of_mem_wordWeight (j : Fin n) {μ : Fin n → ℕ}
    {u : (Fin m → Fin n) →₀ ℂ} (hu : u ∈ wordWeight n m μ) :
    FDComod.act (OqSL.rCoeff q hc j j) (OqSL.wordComodule q n m) u =
      (c ^ m * (q : ℂ) ^ μ j) • u := by
  ext K
  rw [← OqSL.rChar_toLinearMap, act_diagonal_apply (OqSL.rChar q hc j)
    (fun s => c * (if j = s then (q : ℂ) else 1)) (fun s r => OqSL.rChar_x q hc j s r),
    Finsupp.smul_apply, smul_eq_mul]
  by_cases hK : u K = 0
  · rw [hK, mul_zero, mul_zero]
  · rw [mem_wordWeight_iff.1 hu K hK]
    congr 1
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ite_pow, one_pow,
      Finset.prod_ite_eq, Finset.mem_univ, if_true]
    rw [← mem_wordWeight_iff.1 hu K hK, sum_wordContent]

end Torus

end VerlindeSL
