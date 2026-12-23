/-
The opposition involution and admissible pairs.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.CorootSum
import Canon.Lemmas.QuantumGroup.SymmetricPair.LongestWord
import Canon.Lemmas.RootSystem.WeylCharacterValue

/-!
# The opposition involution and admissible pairs

In finite type there is exactly one opposition involution `τ₀`; it is an involutive automorphism
of the diagram and commutes with every other one.  For an admissible pair `(X, τ)` it preserves
`X` (Balagović–Kolb, Universal K-matrix for quantum symmetric pairs, §7.1).  Hence
`φ = τ τ₀` is an involutive diagram automorphism that commutes with `w_X` and with
`Θ = -w_X τ`.

That `τ₀` preserves `X` is reduced to rank one.  For `i ∉ X` the element
`v = α_i + w_X α_(τ i)` is orthogonal to `X`, positive on `α_i^∨` and `α_(τ i)^∨`, and a product
of reflections of `J = X ∪ {i, τ i}` negates it, unless `w_X α_i - α_i` is a root of even height
with even pairings, which does not exist; so the longest element of `W_J` maps the simple roots
of `X` to their negatives.  The products `w_J w_X` then build up `w₀ w_X`.

## Main results

* `CartanDatum.existsUnique_isOppositionInvolution`.
* `CartanDatum.IsOppositionInvolution.isFormAutomorphism`, `involutive`, `comm`,
  `weightWord_eq`.
* `CartanDatum.IsFormAdmissiblePair.oppositionInvolution_mem_iff`.
* `CartanDatum.IsFormAdmissiblePair.isFormAutomorphism_trans`, `involutive_trans`,
  `thetaWord_mapDomain_trans`, `isAdmissibleParameters_trans`.
-/

namespace QuantumGroup.CartanDatum

open Finsupp

variable {I : Type*} {C : CartanDatum I}

/-! ### Longest words -/

/-- A longest reduced word is a longest word in the whole index set. -/
theorem IsLongestWord.isLongestWordIn_univ {w : List I} (hw : C.IsLongestWord w) :
    C.IsLongestWordIn Set.univ w :=
  ⟨fun _ _ => Set.mem_univ _, hw.1, fun v _ hv => hw.2 v hv⟩

/-- A word that makes every simple root negative has the product of the longest element. -/
theorem IsLongestWord.wordProd_eq_of_forall_nonpos {w z : List I} (hw : C.IsLongestWord w)
    (hz : ∀ j, C.wordProd z (single j 1) ≤ 0) : C.wordProd z = C.wordProd w := by
  have h := C.wordProd_eq_id_of_forall_nonneg (w ++ z) fun j => by
    rw [wordProd_append, AddMonoidHom.comp_apply, ← neg_nonpos, ← map_neg]
    exact IsLongestWord.wordProd_nonpos C hw (neg_nonneg.mpr (hz j))
  refine AddMonoidHom.ext fun μ => ?_
  have h' := DFunLike.congr_fun h μ
  rw [wordProd_append, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h'
  conv_rhs => rw [← h']
  exact (hw.isLongestWordIn_univ.wordProd_wordProd _).symm

/-- In finite type every set of indices has a longest word. -/
theorem IsFiniteType.exists_isLongestWordIn [Fintype I] (hC : C.IsFiniteType) (X : Set I) :
    ∃ w, C.IsLongestWordIn X w := by
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  have hL : {n : ℕ | ∃ w : List I, (∀ i ∈ w, i ∈ X) ∧ C.IsReducedWord w ∧ w.length = n}.Finite :=
    (Set.finite_Iic w₀.length).subset fun _ ⟨w, _, hw, h⟩ => h ▸ hw₀.2 w hw
  obtain ⟨n, ⟨w, hwX, hw, rfl⟩, hmax⟩ := Set.exists_max_image _ id hL
    ⟨0, [], by simp, C.isReducedWord_nil, rfl⟩
  exact ⟨w, hwX, hw, fun w' h1 h2 => hmax w'.length ⟨w', h1, h2, rfl⟩⟩

/-- A longest word in `X` sends every simple root of `X` to the opposite of one. -/
theorem IsLongestWordIn.exists_wordProd_single_eq {X : Set I} {w : List I}
    (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∈ X) :
    ∃ l ∈ X, C.wordProd w (single j 1) = -single l 1 := by
  classical
  set p := -C.wordProd w (single j 1) with hp
  have hp0 : 0 ≤ p := neg_nonneg.mpr (hw.wordProd_single_nonpos hj)
  have hpX : ∀ k ∉ X, p k = 0 := fun k hk => by
    rw [hp, Finsupp.neg_apply, C.wordProd_apply_of_not_mem (fun h => hk (hw.1 k h)),
      single_eq_of_ne (fun h : k = j => hk (h ▸ hj)), neg_zero]
  have hwp : C.wordProd w p = -single j 1 := by rw [hp, map_neg, hw.wordProd_wordProd]
  have hpne : p ≠ 0 := fun h => by simp [h] at hwp
  obtain ⟨l, hl⟩ : ∃ l, p l ≠ 0 := by
    by_contra h
    push Not at h
    exact hpne (Finsupp.ext h)
  have hlX : l ∈ X := by_contra fun h => hl (hpX l h)
  have hl0 : 0 < p l := lt_of_le_of_ne (Finsupp.le_def.mp hp0 l) (Ne.symm hl)
  have hy : C.wordProd w (p - single l (p l)) ≤ 0 := by
    refine hw.wordProd_nonpos (Finsupp.le_def.mpr fun k => ?_) fun k hk => ?_
    · rcases eq_or_ne k l with rfl | hk
      · simp
      · rw [Finsupp.sub_apply, single_eq_of_ne hk, sub_zero]
        exact Finsupp.le_def.mp hp0 k
    · rw [Finsupp.sub_apply, hpX k hk, single_eq_of_ne fun h : k = l => hk (h ▸ hlX), sub_zero]
  have hzero : ∀ k, k ≠ j → C.wordProd w (single l 1) k = 0 := fun k hk => by
    have h1 := Finsupp.le_def.mp hy k
    rw [map_sub, hwp, ← smul_single_one l (p l), map_zsmul, Finsupp.sub_apply,
      Finsupp.neg_apply, single_eq_of_ne hk, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.zero_apply] at h1
    have h2 : C.wordProd w (single l 1) k ≤ 0 :=
      Finsupp.le_def.mp (hw.wordProd_single_nonpos hlX) k
    nlinarith
  have hc : C.wordProd w (single l 1) = C.wordProd w (single l 1) j • single j 1 := by
    refine Finsupp.ext fun k => ?_
    rcases eq_or_ne k j with rfl | hk
    · simp
    · rw [hzero k hk, Finsupp.smul_apply, single_eq_of_ne hk, smul_zero]
  have hmul : C.wordProd w (single l 1) j * p l = -1 := by
    have h1 := congrArg (C.wordProd w) hc
    rw [hw.wordProd_wordProd, map_zsmul] at h1
    have h2 := DFunLike.congr_fun h1 l
    rw [single_eq_same, Finsupp.smul_apply, smul_eq_mul] at h2
    rw [hp, Finsupp.neg_apply]
    linarith
  refine ⟨l, hlX, ?_⟩
  have h1 : C.wordProd w (single l 1) j = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hmul with h | h
    · have : p l = -1 := by rw [h, one_mul] at hmul; exact hmul
      omega
    · exact h
  rw [h1, neg_one_zsmul] at hc
  have h2 := congrArg (C.wordProd w) hc
  rw [hw.wordProd_wordProd, map_neg] at h2
  rw [h2, neg_neg]

/-- If a reduced word sends the simple roots of `J` to nonnegative elements, a reduced word in
the letters of `J` can be appended to it. -/
theorem IsReducedWord.append_of_forall_nonneg {J : Set I} {u : List I}
    (hu : C.IsReducedWord u) (hpos : ∀ l ∈ J, 0 ≤ C.wordProd u (single l 1)) {y : List I}
    (hy : C.IsReducedWord y) (hyJ : ∀ l ∈ y, l ∈ J) : C.IsReducedWord (u ++ y) := by
  induction y using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton y a ih =>
    rw [← List.append_assoc]
    have hyJ' : ∀ l ∈ y, l ∈ J := fun l hl => hyJ l (List.mem_append_left _ hl)
    have haJ : a ∈ J := hyJ a (by simp)
    refine IsReducedWord.append_singleton C (ih (IsReducedWord.of_append_left C hy) hyJ') a ?_
    have h1 : 0 ≤ C.wordProd y (single a 1) :=
      IsReducedWord.wordProd_single_nonneg_of_append C hy
    rw [wordProd_append, AddMonoidHom.comp_apply,
      ← Finsupp.sum_single (C.wordProd y (single a 1)), Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun l hl => ?_
    have hlJ : l ∈ J := by
      by_contra hlJ
      refine Finsupp.mem_support_iff.mp hl ?_
      rw [C.wordProd_apply_of_not_mem (fun h => hlJ (hyJ' l h)),
        single_eq_of_ne (fun h : l = a => hlJ (h ▸ haJ))]
    rw [← smul_single_one l, map_zsmul]
    exact Finsupp.le_def.mpr fun k =>
      mul_nonneg (Finsupp.le_def.mp h1 l) (Finsupp.le_def.mp (hpos l hlJ) k)

/-- The product of a word with letters in `J` does not raise an element that pairs nonnegatively
with the coroots of `J`. -/
theorem wordProd_le_of_simpleCoroot_nonneg {J : Set I} {v : I →₀ ℤ}
    (hv : ∀ l ∈ J, 0 ≤ C.simpleCoroot l v) {x : List I} (hx : ∀ l ∈ x, l ∈ J) :
    C.wordProd x v ≤ v := by
  obtain ⟨u, hu, hprod, -⟩ := C.exists_isReducedWord x
  have huJ := hu.forall_mem_of_wordProd_eq hx hprod
  rw [← hprod]
  clear hprod
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    have h1 := ih (IsReducedWord.of_append_left C hu) fun l hl => huJ l (List.mem_append_left _ hl)
    rw [wordProd_append_singleton, AddMonoidHom.comp_apply, rootLatticeReflection_apply, map_sub,
      ← smul_single_one a, map_zsmul]
    refine Finsupp.le_def.mpr fun k => ?_
    have h2 := Finsupp.le_def.mp h1 k
    have h3 : 0 ≤ C.wordProd u (single a 1) k :=
      Finsupp.le_def.mp (IsReducedWord.wordProd_single_nonneg_of_append C hu) k
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (hv a (huJ a (by simp))) h3]

/-- The product of a word, with its reflection of a letter, conjugated: the reflection in the
image of a simple root. -/
theorem wordProd_append_singleton_append_reverse (w : List I) (l : I) (μ : I →₀ ℤ) :
    C.wordProd (w ++ [l] ++ w.reverse) μ =
      μ - C.simpleCoroot l (C.wordProd w.reverse μ) • C.wordProd w (single l 1) := by
  rw [wordProd_append, wordProd_append_singleton, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, rootLatticeReflection_apply, map_sub, wordProd_apply_reverse,
    ← smul_single_one l, map_zsmul]

/-! ### Heights -/

section Height

variable [Fintype I]

/-- The height of the image of a simple root under the inverse of a word. -/
theorem sum_wordProd_reverse_single [DecidableEq I] (u : List I) (j : I) :
    ∑ k, C.wordProd u.reverse (single j 1) k = 1 - C.corootSum u j := by
  induction u generalizing j with
  | nil => simp [Finsupp.single_apply]
  | cons a u ih =>
    rw [List.reverse_cons, wordProd_append_singleton, AddMonoidHom.comp_apply,
      rootLatticeReflection_single, one_mul, map_sub, ← smul_single_one a, map_zsmul,
      corootSum_cons]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ih]
    ring

/-- A positive root whose pairings with the coroots of its support are even has odd height. -/
theorem odd_sum_of_even_simpleCoroot (x : List I) (l : I)
    (hpos : 0 ≤ C.wordProd x (single l 1))
    (heven : ∀ k, C.wordProd x (single l 1) k ≠ 0 →
      Even (C.simpleCoroot k (C.wordProd x (single l 1)))) :
    Odd (∑ k, C.wordProd x (single l 1) k) := by
  classical
  induction hn : (∑ k, C.wordProd x (single l 1) k).toNat using Nat.strong_induction_on
    generalizing x with
  | _ n IH =>
  subst hn
  set γ := C.wordProd x (single l 1) with hγ
  have hγ0 : ∀ k, 0 ≤ γ k := fun k => Finsupp.le_def.mp hpos k
  obtain ⟨y, hy0, hy⟩ : ∃ y, γ y ≠ 0 ∧ 0 < C.simpleCoroot y γ := by
    by_contra h
    push Not at h
    have h1 : C.latticeForm γ γ ≤ 0 := by
      conv_lhs => arg 1; rw [← Finsupp.univ_sum_single γ]
      rw [map_sum, AddMonoidHom.finsetSum_apply]
      refine Finset.sum_nonpos fun k _ => ?_
      rw [latticeForm_single_left]
      rcases eq_or_ne (γ k) 0 with hk | hk
      · simp [hk]
      · exact mul_nonpos_of_nonneg_of_nonpos (hγ0 k)
          (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h k hk))
    rw [hγ, C.latticeForm_wordProd, latticeForm_single_single, C.cartan_diag] at h1
    have := C.d_pos l
    omega
  have hrefl : C.wordProd (y :: x) (single l 1) = γ - single y (C.simpleCoroot y γ) := by
    rw [wordProd_cons, AddMonoidHom.comp_apply, ← hγ, rootLatticeReflection_apply]
  rcases C.wordProd_single_nonneg_or_nonpos (y :: x) l with h | h
  · have hsum : ∑ k, C.wordProd (y :: x) (single l 1) k = (∑ k, γ k) - C.simpleCoroot y γ := by
      rw [hrefl]
      simp [Finset.sum_sub_distrib, Finsupp.single_apply]
    have h1 : (0 : ℤ) ≤ ∑ k, C.wordProd (y :: x) (single l 1) k :=
      Finset.sum_nonneg fun k _ => Finsupp.le_def.mp h k
    have h2 := IH _ (by omega) (y :: x) h (fun k hk => ?_) rfl
    · rw [hsum, Int.odd_sub] at h2
      exact h2.mpr (heven y hy0)
    · have hk' : γ k ≠ 0 := by
        rintro hk'
        refine hk ?_
        rw [hrefl, Finsupp.sub_apply, hk',
          single_eq_of_ne (fun e : k = y => hy0 (e ▸ hk')), sub_zero]
      rw [hrefl, map_sub, simpleCoroot_single]
      exact (heven k hk').sub ((heven y hy0).mul_right _)
  · have h1 : γ = single y 1 := by
      rw [wordProd_cons, AddMonoidHom.comp_apply] at h
      exact C.wordProd_single_eq_single_of_nonneg_of_nonpos x l y hpos h
    rw [h1]
    simp [Finsupp.single_apply]

end Height

/-! ### Diagram automorphisms -/

/-- A diagram automorphism preserves the pairings with the simple coroots. -/
theorem IsFormAutomorphism.simpleCoroot_mapDomain {σ : Equiv.Perm I}
    (hσ : C.IsFormAutomorphism σ) (i : I) (μ : I →₀ ℤ) :
    C.simpleCoroot (σ i) (mapDomain σ μ) = C.simpleCoroot i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single j n => rw [mapDomain_single, simpleCoroot_single, simpleCoroot_single, hσ.cartan_apply]

/-- A composite of diagram automorphisms is one. -/
theorem IsFormAutomorphism.trans {σ τ : Equiv.Perm I} (hσ : C.IsFormAutomorphism σ)
    (hτ : C.IsFormAutomorphism τ) : C.IsFormAutomorphism (σ.trans τ) :=
  ⟨⟨fun i j => by rw [Equiv.trans_apply, Equiv.trans_apply, hτ.cartan_apply, hσ.cartan_apply]⟩,
    fun i => by rw [Equiv.trans_apply, hτ.d_apply, hσ.d_apply]⟩

/-! ### The opposition involution -/

/-- In finite type there is exactly one opposition involution. -/
theorem existsUnique_isOppositionInvolution [Fintype I] (hC : C.IsFiniteType) :
    ∃! τ₀, C.IsOppositionInvolution τ₀ := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨σ, hσ⟩ := hw.exists_opposition C
  refine ⟨(IsLongestWord.opposition_involutive hσ hw).toPerm, ⟨w, hw, hσ⟩,
    fun τ' ⟨w', hw', h'⟩ => Equiv.ext fun i => ?_⟩
  have h := hσ i
  rw [IsLongestWord.wordProd_eq C hw hw', h', neg_inj] at h
  exact Finsupp.single_left_injective one_ne_zero h

section Opposition

variable {τ₀ : Equiv.Perm I} (hτ₀ : C.IsOppositionInvolution τ₀)

include hτ₀

/-- `w₀ α_i = -α_(τ₀ i)` for every longest reduced word. -/
theorem IsOppositionInvolution.wordProd_single {w₀ : List I} (hw₀ : C.IsLongestWord w₀) (i : I) :
    C.wordProd w₀ (single i 1) = -single (τ₀ i) 1 := by
  obtain ⟨w, hw, h⟩ := hτ₀
  rw [IsLongestWord.wordProd_eq C hw₀ hw, h]

/-- The opposition involution is an involution. -/
theorem IsOppositionInvolution.involutive : Function.Involutive τ₀ := by
  obtain ⟨w, hw, h⟩ := hτ₀
  exact IsLongestWord.opposition_involutive h hw

/-- The opposition involution is an automorphism of the diagram. -/
theorem IsOppositionInvolution.isFormAutomorphism : C.IsFormAutomorphism τ₀ := by
  obtain ⟨w, hw, h⟩ := hτ₀
  have hform : ∀ i j, (C.d (τ₀ i) : ℤ) * C.cartan (τ₀ i) (τ₀ j) = C.d i * C.cartan i j := by
    intro i j
    have h1 := C.latticeForm_wordProd w (single i 1) (single j 1)
    rw [h, h, map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg, latticeForm_single_single,
      latticeForm_single_single] at h1
    linarith
  have hd : ∀ i, C.d (τ₀ i) = C.d i := fun i => by
    have h1 := hform i i
    rw [C.cartan_diag, C.cartan_diag] at h1
    omega
  refine ⟨⟨fun i j => ?_⟩, hd⟩
  have h1 := hform i j
  rw [hd] at h1
  exact mul_left_cancel₀ (by exact_mod_cast (C.d_pos i).ne') h1

/-- The opposition involution commutes with the diagram automorphisms. -/
theorem IsOppositionInvolution.comm {σ : Equiv.Perm I} (hσ : C.IsFormAutomorphism σ) (i : I) :
    τ₀ (σ i) = σ (τ₀ i) := by
  obtain ⟨w, hw, h⟩ := hτ₀
  have hw' := hw.isLongestWordIn_univ.map hσ.toIsDiagramAutomorphism fun j => by simp
  have h1 := hσ.wordProd_map w (single i 1)
  rw [← hw.isLongestWordIn_univ.wordProd_eq hw', mapDomain_single, h, h, ← single_neg,
    ← single_neg, mapDomain_single] at h1
  exact Finsupp.single_left_injective (by norm_num) h1

/-- The longest element acts on the weights as `-τ₀`. -/
theorem IsOppositionInvolution.weightWord_eq [Fintype I] {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) (x : I → ℤ) : C.weightWord w₀ x = -(x ∘ τ₀) := by
  classical
  funext i
  have h1 := C.weight_weightWord w₀ x (single i 1)
  rw [hτ₀.wordProd_single (hw₀.reverse C) i, map_neg] at h1
  simp only [CartanDatum.weight, liftAddHom_apply_single, zmultiplesHom_apply, one_smul,
    hτ₀.isFormAutomorphism.d_apply] at h1
  rw [Pi.neg_apply, Function.comp_apply]
  exact mul_left_cancel₀ (show (C.d i : ℤ) ≠ 0 by exact_mod_cast (C.d_pos i).ne')
    (by linarith)

end Opposition

/-! ### Admissible pairs: rank one -/

variable [Fintype I] {X : Set I} {τ : Equiv.Perm I} {w : List I}

/-- For an admissible pair and `i ∉ X` a product of reflections of `X ∪ {i, τ i}` negates
`α_i + w_X α_(τ i)`. -/
theorem IsFormAdmissiblePair.exists_wordProd_add_eq_neg (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {i : I} (hi : i ∉ X) :
    ∃ s : List I, (∀ l ∈ s, l ∈ X ∪ {i, τ i}) ∧
      C.wordProd s (single i 1 + C.wordProd w (single (τ i) 1)) =
        -(single i 1 + C.wordProd w (single (τ i) 1)) := by
  classical
  have hτi : τ i ∉ X := fun h => hi ((hadm.apply_mem_iff i).mp h)
  set β := C.wordProd w (single (τ i) 1) with hβ
  set n := C.simpleCoroot i β with hn
  have hout : ∀ k ∉ X, β k = (single (τ i) (1 : ℤ) : I →₀ ℤ) k := fun k hk => by
    rw [hβ, C.wordProd_apply_of_not_mem fun h => hk (hw.1 k h)]
  have hββ : C.latticeForm β β = 2 * C.d i := by
    rw [hβ, C.latticeForm_wordProd, latticeForm_single_single, C.cartan_diag,
      hadm.isFormAutomorphism.d_apply]
    ring
  have hαα : C.latticeForm (single i 1) (single i 1) = 2 * (C.d i : ℤ) := by
    rw [latticeForm_single_single, C.cartan_diag]; ring
  have hαβ : C.latticeForm (single i 1) β = C.d i * n := by
    rw [latticeForm_single_left, one_mul, ← hn]
  have hβα : C.latticeForm β (single i 1) = C.d i * n := by rw [C.latticeForm_comm, hαβ]
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  by_cases he : β = single i 1
  · refine ⟨[i], by simp, ?_⟩
    rw [he, wordProd_cons, wordProd_nil, AddMonoidHom.comp_id, map_add,
      rootLatticeReflection_single_self, single_neg, neg_add]
  have hpos : ∀ μ : I →₀ ℤ, μ ≠ 0 → 0 < C.latticeForm μ μ := fun μ hμ => by
    rw [← C.rootNorm_coe]
    exact hC μ fun h => hμ (DFunLike.coe_injective h)
  have hne : β + single i 1 ≠ 0 := fun h => by
    have h1 := DFunLike.congr_fun h (τ i)
    rw [Finsupp.add_apply, hout _ hτi, single_eq_same, Finsupp.zero_apply,
      Finsupp.single_apply] at h1
    split_ifs at h1 <;> omega
  have hn1 : -2 < n := by
    have h1 := hpos _ hne
    simp only [map_add, AddMonoidHom.add_apply, hββ, hαα, hαβ, hβα] at h1
    nlinarith
  have hn2 : n < 2 := by
    have h1 := hpos _ (sub_ne_zero.mpr he)
    simp only [map_sub, AddMonoidHom.sub_apply, hββ, hαα, hαβ, hβα] at h1
    nlinarith
  have hsw : ∀ μ, C.wordProd (w ++ [τ i] ++ w.reverse) μ =
      μ - C.simpleCoroot (τ i) (C.wordProd w.reverse μ) • β :=
    C.wordProd_append_singleton_append_reverse w (τ i)
  have hc : ∀ μ, (C.d i : ℤ) * C.simpleCoroot (τ i) (C.wordProd w.reverse μ) =
      C.latticeForm β μ := fun μ => by
    have h1 := C.latticeForm_wordProd w (single (τ i) 1) (C.wordProd w.reverse μ)
    rw [C.wordProd_apply_reverse, latticeForm_single_left, one_mul,
      hadm.isFormAutomorphism.d_apply, ← hβ] at h1
    exact h1.symm
  have hsα : C.wordProd (w ++ [τ i] ++ w.reverse) (single i 1) = single i 1 - n • β := by
    rw [hsw, mul_left_cancel₀ hd.ne' ((hc _).trans hβα)]
  have hsβ : C.wordProd (w ++ [τ i] ++ w.reverse) β = -β := by
    rw [hsw, mul_left_cancel₀ hd.ne' ((hc β).trans (hββ.trans (mul_comm _ _))), two_smul]
    abel
  have hiα : C.wordProd [i] (single i 1) = -single i 1 := by
    rw [wordProd_cons, wordProd_nil, AddMonoidHom.comp_id, rootLatticeReflection_single_self,
      single_neg]
  have hiβ : C.wordProd [i] β = β - n • single i 1 := by
    rw [wordProd_cons, wordProd_nil, AddMonoidHom.comp_id, rootLatticeReflection_apply, ← hn,
      smul_single_one]
  have hmem : ∀ l ∈ w ++ [τ i] ++ w.reverse, l ∈ X ∪ {i, τ i} := fun l hl => by
    simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hl
    rcases hl with (hl | hl) | hl
    exacts [Or.inl (hw.1 l hl), Or.inr (Or.inr hl), Or.inl (hw.1 l hl)]
  have hmemi : ∀ l ∈ [i], l ∈ X ∪ {i, τ i} := by simp
  obtain h | h | h : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · refine ⟨(w ++ [τ i] ++ w.reverse) ++ [i] ++ (w ++ [τ i] ++ w.reverse), fun l hl => ?_, ?_⟩
    · rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        exacts [hmem l hl, hmemi l hl]
      · exact hmem l hl
    · rw [wordProd_append, wordProd_append, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        map_add, hsα, hsβ, h, neg_one_zsmul, sub_neg_eq_add, add_neg_cancel_right, hiα, map_neg,
        hsα, h, neg_one_zsmul, sub_neg_eq_add]
  · refine ⟨[i] ++ (w ++ [τ i] ++ w.reverse), fun l hl => ?_, ?_⟩
    · rcases List.mem_append.mp hl with hl | hl
      exacts [hmemi l hl, hmem l hl]
    · rw [wordProd_append, AddMonoidHom.comp_apply, map_add, hsα, hsβ, map_add, map_neg, h,
        zero_smul, sub_zero, hiα, hiβ, h, zero_smul, sub_zero, neg_add]
  · exfalso
    have hγ : C.wordProd ([i] ++ w) (single (τ i) 1) = β - single i 1 := by
      rw [wordProd_append, AddMonoidHom.comp_apply, ← hβ, hiβ, h, one_smul]
    have hτ : τ i = i := by
      by_contra hne'
      rcases C.wordProd_single_nonneg_or_nonpos ([i] ++ w) (τ i) with h1 | h1
      · have h2 := Finsupp.le_def.mp h1 i
        rw [hγ, Finsupp.sub_apply, hout i hi, single_eq_of_ne (Ne.symm hne'), single_eq_same,
          Finsupp.zero_apply] at h2
        omega
      · have h2 := Finsupp.le_def.mp h1 (τ i)
        rw [hγ, Finsupp.sub_apply, hout _ hτi, single_eq_same, single_eq_of_ne hne',
          Finsupp.zero_apply] at h2
        omega
    have hβpos : 0 ≤ β := by
      refine (C.wordProd_single_nonneg_or_nonpos w (τ i)).resolve_right fun h1 => ?_
      have h2 := Finsupp.le_def.mp h1 (τ i)
      rw [← hβ, hout _ hτi, single_eq_same, Finsupp.zero_apply] at h2
      omega
    have hzero : ∀ k ∉ X, (β - single i 1 : I →₀ ℤ) k = 0 := fun k hk => by
      rw [Finsupp.sub_apply, hout k hk, hτ, sub_self]
    have hnn : 0 ≤ β - single i 1 := Finsupp.le_def.mpr fun k => by
      by_cases hk : k ∈ X
      · rw [Finsupp.sub_apply, single_eq_of_ne (fun e : k = i => hi (e ▸ hk)), sub_zero]
        exact Finsupp.le_def.mp hβpos k
      · rw [hzero k hk, Finsupp.zero_apply]
    have hodd := C.odd_sum_of_even_simpleCoroot ([i] ++ w) (τ i) (by rw [hγ]; exact hnn)
      fun k hk => ?_
    · rw [hγ] at hodd
      have h1 := C.sum_wordProd_reverse_single w.reverse i
      rw [List.reverse_reverse, hw.reverse.corootSum_eq hw] at h1
      simp only [Finsupp.sub_apply, Finset.sum_sub_distrib] at hodd
      rw [hβ, hτ, h1] at hodd
      have h2 := hadm.even_corootSum w hw i hi hτ
      simp [Finsupp.single_apply] at hodd
      exact (Int.not_odd_iff_even.mpr h2) hodd
    · rw [hγ] at hk ⊢
      have hkX : k ∈ X := by_contra fun h1 => hk (hzero k h1)
      have h1 : (C.d k : ℤ) * C.simpleCoroot k β = -(C.d k * C.cartan k i) := by
        have h2 := C.latticeForm_wordProd w (single k 1) β
        rw [hβ, hw.wordProd_wordProd, ← hβ, hadm.wordProd_single w hw k hkX, map_neg,
          AddMonoidHom.neg_apply, latticeForm_single_single, latticeForm_single_left,
          hadm.isFormAutomorphism.d_apply, one_mul, one_mul,
          hadm.isFormAutomorphism.cartan_apply] at h2
        linarith
      have h3 : C.simpleCoroot k β = -C.cartan k i :=
        mul_left_cancel₀ (show (C.d k : ℤ) ≠ 0 by exact_mod_cast (C.d_pos k).ne')
          (by rw [h1]; ring)
      rw [map_sub, h3, simpleCoroot_single]
      exact ⟨-C.cartan k i, by ring⟩

/-- For an admissible pair and `i ∉ X` the longest element of `W_J`, `J = X ∪ {i, τ i}`, maps
the simple roots of `X` to their negatives. -/
theorem IsFormAdmissiblePair.exists_wordProd_single_of_isLongestWordIn_union (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {i : I} (hi : i ∉ X)
    {wJ : List I} (hwJ : C.IsLongestWordIn (X ∪ {i, τ i}) wJ) {x : I} (hx : x ∈ X) :
    ∃ x' ∈ X, C.wordProd wJ (single x 1) = -single x' 1 := by
  classical
  obtain ⟨s, hsJ, hs⟩ := hadm.exists_wordProd_add_eq_neg hC hw hi
  set v := single i 1 + C.wordProd w (single (τ i) 1) with hv
  have hτ := hadm.isFormAutomorphism
  have hτi : τ i ∉ X := fun h => hi ((hadm.apply_mem_iff i).mp h)
  have hcor : ∀ y ∈ X, ∀ j, C.simpleCoroot y (C.wordProd w (single j 1)) = -C.cartan (τ y) j := by
    intro y hy j
    refine mul_left_cancel₀ (show (C.d y : ℤ) ≠ 0 by exact_mod_cast (C.d_pos y).ne') ?_
    have h2 := C.latticeForm_wordProd w (single y 1) (C.wordProd w (single j 1))
    rw [hw.wordProd_wordProd, hadm.wordProd_single w hw y hy, map_neg, AddMonoidHom.neg_apply,
      latticeForm_single_single, latticeForm_single_left, hτ.d_apply, one_mul, one_mul] at h2
    linarith
  have hvX : ∀ y ∈ X, C.simpleCoroot y v = 0 := fun y hy => by
    rw [hv, map_add, simpleCoroot_single, hcor y hy, hτ.cartan_apply, one_mul, add_neg_cancel]
  have hvi : 0 < C.simpleCoroot i v := by
    by_contra h
    push Not at h
    have hne : single i 1 + C.wordProd w (single (τ i) 1) ≠ 0 := fun h0 => by
      have h1 := DFunLike.congr_fun h0 (τ i)
      rw [Finsupp.add_apply, C.wordProd_apply_of_not_mem fun h => hτi (hw.1 _ h), single_eq_same,
        Finsupp.zero_apply, Finsupp.single_apply] at h1
      split_ifs at h1 <;> omega
    have h1 : 0 < C.latticeForm v v := by
      rw [← C.rootNorm_coe]
      exact hC _ fun h0 => hne (DFunLike.coe_injective h0)
    rw [hv, map_add, simpleCoroot_single, C.cartan_diag] at h
    simp only [hv, map_add, AddMonoidHom.add_apply, C.latticeForm_wordProd,
      C.latticeForm_comm (C.wordProd w _) (single i 1), latticeForm_single_left,
      simpleCoroot_single, C.cartan_diag, hτ.d_apply] at h1
    have := C.d_pos i
    nlinarith
  have hvτ : mapDomain τ v = v := by
    have hv' : mapDomain τ v = single (τ i) 1 + C.wordProd w (single i 1) := by
      rw [hv, mapDomain_add, mapDomain_single, ← hadm.wordProd_mapDomain hw, mapDomain_single,
        hadm.involutive i]
    have hzero : ∀ k ∉ X, (v - mapDomain τ v : I →₀ ℤ) k = 0 := fun k hk => by
      rw [hv', hv]
      simp only [Finsupp.sub_apply, Finsupp.add_apply,
        C.wordProd_apply_of_not_mem (fun h => hk (hw.1 k h))]
      ring
    have h0 : C.latticeForm (v - mapDomain τ v) (v - mapDomain τ v) = 0 := by
      conv_lhs => arg 1; rw [← Finsupp.univ_sum_single (v - mapDomain τ v)]
      rw [map_sum, AddMonoidHom.finsetSum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [latticeForm_single_left]
      by_cases hk : k ∈ X
      · have h1 : C.simpleCoroot k (mapDomain τ v) = 0 := by
          have h2 := hτ.simpleCoroot_mapDomain (τ k) v
          rwa [hadm.involutive k, hvX _ ((hadm.apply_mem_iff k).mpr hk)] at h2
        rw [map_sub, hvX k hk, h1, sub_zero, mul_zero, mul_zero]
      · rw [hzero k hk, zero_mul]
    by_contra hne
    have h1 := hC ⇑(v - mapDomain τ v)
      (fun h => hne (sub_eq_zero.mp (DFunLike.coe_injective h)).symm)
    rw [C.rootNorm_coe, h0] at h1
    exact lt_irrefl _ h1
  have hvτi : 0 < C.simpleCoroot (τ i) v := by
    rw [← hvτ, hτ.simpleCoroot_mapDomain]
    exact hvi
  have hvJ : ∀ l ∈ X ∪ {i, τ i}, 0 ≤ C.simpleCoroot l v := by
    rintro l (hl | rfl | hl)
    · exact (hvX l hl).ge
    · exact hvi.le
    · rw [Set.mem_singleton_iff.mp hl]
      exact hvτi.le
  have hsum : C.wordProd wJ v = -v := by
    have h1 := C.wordProd_le_of_simpleCoroot_nonneg hvJ (x := wJ ++ s) fun l hl =>
      (List.mem_append.mp hl).elim (hwJ.1 l) (hsJ l)
    rw [wordProd_append, AddMonoidHom.comp_apply, hs, map_neg] at h1
    have h2 : 0 ≤ v + C.wordProd wJ v := by
      have h3 := sub_nonneg.mpr h1
      rwa [sub_neg_eq_add] at h3
    have h4 := hwJ.wordProd_nonpos h2 fun k hk => by
      have hkX : k ∉ X := fun h => hk (Or.inl h)
      have hv0 : v k = 0 := by
        rw [hv, Finsupp.add_apply, C.wordProd_apply_of_not_mem fun h => hkX (hw.1 k h),
          single_eq_of_ne (fun e : k = i => hk (Or.inr (Or.inl e))),
          single_eq_of_ne (fun e : k = τ i => hk (Or.inr (Or.inr e))), add_zero]
      rw [Finsupp.add_apply, C.wordProd_apply_of_not_mem fun h => hk (hwJ.1 k h), hv0, add_zero]
    rw [map_add, hwJ.wordProd_wordProd, add_comm] at h4
    exact eq_neg_of_add_eq_zero_right (le_antisymm h4 h2)
  obtain ⟨x', hx', hxx'⟩ := hwJ.exists_wordProd_single_eq (Or.inl hx : x ∈ X ∪ {i, τ i})
  refine ⟨x', ?_, hxx'⟩
  have h1 := C.latticeForm_wordProd wJ (single x 1) v
  rw [hxx', hsum, map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg, latticeForm_single_left,
    latticeForm_single_left, hvX x hx, one_mul, one_mul, mul_zero] at h1
  have hd : (0 : ℤ) < C.d x' := by exact_mod_cast C.d_pos x'
  rcases hx' with hx' | rfl | hx'
  · exact hx'
  · exact absurd h1 (mul_pos hd hvi).ne'
  · rw [Set.mem_singleton_iff.mp hx'] at h1 hd
    exact absurd h1 (mul_pos hd hvτi).ne'

/-! ### Admissible pairs: the opposition involution preserves `X` -/

/-- The opposition involution preserves `X`. -/
theorem IsFormAdmissiblePair.oppositionInvolution_mem_iff (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) {τ₀ : Equiv.Perm I} (hτ₀ : C.IsOppositionInvolution τ₀)
    (i : I) : τ₀ i ∈ X ↔ i ∈ X := by
  classical
  obtain ⟨w, hw⟩ := hadm.exists_isLongestWordIn
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  let P : List I → Prop := fun u => C.IsReducedWord u ∧
    (∀ x ∈ X, ∃ x' ∈ X, C.wordProd u (single x 1) = single x' 1) ∧
    ∀ μ, C.wordProd u (mapDomain τ μ) = mapDomain τ (C.wordProd u μ)
  have hL : {n : ℕ | ∃ u, P u ∧ u.length = n}.Finite :=
    (Set.finite_Iic w₀.length).subset fun _ ⟨u, hu, h⟩ => h ▸ hw₀.2 u hu.1
  obtain ⟨_, ⟨u, ⟨hu, huX, huτ⟩, rfl⟩, hmax⟩ := Set.exists_max_image _ id hL
    ⟨0, [], ⟨C.isReducedWord_nil, fun x hx => ⟨x, hx, rfl⟩, fun μ => rfl⟩, rfl⟩
  have hneg : ∀ j ∉ X, C.wordProd u (single j 1) ≤ 0 := by
    intro j hj
    refine (C.wordProd_single_nonneg_or_nonpos u j).resolve_left fun hpos => ?_
    obtain ⟨wJ, hwJ⟩ := hC.exists_isLongestWordIn (X ∪ {j, τ j})
    obtain ⟨y, hy, hyprod, -⟩ := C.exists_isReducedWord (wJ ++ w)
    have hyJ : ∀ l ∈ y, l ∈ X ∪ {j, τ j} :=
      hy.forall_mem_of_wordProd_eq (fun l hl => (List.mem_append.mp hl).elim (hwJ.1 l)
        fun h => Or.inl (hw.1 l h)) hyprod
    have hposJ : ∀ l ∈ X ∪ {j, τ j}, 0 ≤ C.wordProd u (single l 1) := by
      rintro l (hl | rfl | hl)
      · obtain ⟨x', -, h⟩ := huX l hl
        rw [h]
        exact single_nonneg.mpr zero_le_one
      · exact hpos
      · rw [Set.mem_singleton_iff.mp hl, ← mapDomain_single, huτ]
        refine Finsupp.le_def.mpr fun k => ?_
        rw [← τ.apply_symm_apply k, mapDomain_apply τ.injective]
        exact Finsupp.le_def.mp hpos _
    have hy0 : y ≠ [] := by
      rintro rfl
      have h1 := DFunLike.congr_fun hyprod (C.wordProd w (single j 1))
      rw [wordProd_nil, AddMonoidHom.id_apply, wordProd_append, AddMonoidHom.comp_apply,
        hw.wordProd_wordProd] at h1
      have h2 := Finsupp.le_def.mp (hwJ.wordProd_single_nonpos (Or.inr (Or.inl rfl))) j
      rw [← h1, C.wordProd_apply_of_not_mem (fun h => hj (hw.1 j h)), single_eq_same,
        Finsupp.zero_apply] at h2
      omega
    have hmap : ∀ μ, C.wordProd wJ (mapDomain τ μ) = mapDomain τ (C.wordProd wJ μ) := fun μ => by
      have h' := hwJ.map hadm.isDiagramAutomorphism fun l => ?_
      · conv_lhs => rw [hwJ.wordProd_eq h']
        exact hadm.isFormAutomorphism.wordProd_map wJ μ
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          hadm.apply_mem_iff, τ.injective.eq_iff]
        refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
        · rcases h with h | h
          · right; rw [← h, hadm.involutive]
          · left; exact h
        · rcases h with h | h
          · right; exact h
          · left; rw [h, hadm.involutive]
    have h := hmax (u ++ y).length ⟨u ++ y, ⟨hu.append_of_forall_nonneg hposJ hy hyJ,
      fun x hx => ?_, fun μ => ?_⟩, rfl⟩
    · simp only [id, List.length_append] at h
      exact hy0 (List.eq_nil_of_length_eq_zero (by omega))
    · obtain ⟨x', hx', hxx'⟩ := hadm.exists_wordProd_single_of_isLongestWordIn_union hC hw hj hwJ
        ((hadm.apply_mem_iff x).mpr hx)
      obtain ⟨x'', hx'', hxx''⟩ := huX x' hx'
      refine ⟨x'', hx'', ?_⟩
      rw [wordProd_append, hyprod, wordProd_append, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, hadm.wordProd_single w hw x hx, map_neg, hxx', neg_neg, hxx'']
    · rw [wordProd_append, hyprod, wordProd_append, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        hadm.wordProd_mapDomain hw, hmap, huτ]
  have hinv : ∀ x ∈ X, ∃ x' ∈ X, C.wordProd u.reverse (single x 1) = single x' 1 := by
    choose g hgX hg using huX
    have : Finite X := Subtype.finite
    have hinj : Function.Injective fun x : X => (⟨g x x.2, hgX x x.2⟩ : X) := fun a b h => by
      refine Subtype.ext (Finsupp.single_left_injective one_ne_zero
        (C.wordProd_injective u ?_))
      rw [hg a a.2, hg b b.2, show g a a.2 = g b b.2 from congrArg Subtype.val h]
    intro x hx
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp hinj ⟨x, hx⟩
    refine ⟨a, a.2, ?_⟩
    have h1 := C.wordProd_reverse_apply u (single (a : I) 1)
    rwa [hg a a.2, show g a a.2 = x from congrArg Subtype.val ha] at h1
  have hz : ∀ j, C.wordProd (u ++ w) (single j 1) ≤ 0 := by
    intro j
    rw [wordProd_append, AddMonoidHom.comp_apply]
    by_cases hj : j ∈ X
    · obtain ⟨x', -, h⟩ := huX (τ j) ((hadm.apply_mem_iff j).mpr hj)
      rw [hadm.wordProd_single w hw j hj, map_neg, h, neg_nonpos]
      exact single_nonneg.mpr zero_le_one
    refine (C.wordProd_single_nonneg_or_nonpos (u ++ w) j).resolve_left (fun hpos => ?_) |>.trans'
      (le_of_eq ?_)
    swap
    · rw [wordProd_append, AddMonoidHom.comp_apply]
    rw [wordProd_append, AddMonoidHom.comp_apply] at hpos
    have hsupp : ∀ k ∉ X, C.wordProd u (single j 1) k = 0 := by
      intro k hk
      have h1 : C.wordProd u (C.wordProd w (single j 1) - single j 1) k = 0 := by
        conv_lhs => rw [← Finsupp.univ_sum_single (C.wordProd w (single j 1) - single j 1)]
        rw [map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l ∈ X
        · obtain ⟨x', hx', h⟩ := huX l hl
          rw [← smul_single_one l, map_zsmul, h, Finsupp.smul_apply,
            single_eq_of_ne (fun e : k = x' => hk (e ▸ hx')), smul_zero]
        · rw [Finsupp.sub_apply, C.wordProd_apply_of_not_mem (fun h => hl (hw.1 l h)), sub_self,
            single_zero, map_zero, Finsupp.zero_apply]
      have h2 := Finsupp.le_def.mp hpos k
      have h3 := Finsupp.le_def.mp (hneg j hj) k
      rw [map_sub, Finsupp.sub_apply] at h1
      simp only [Finsupp.zero_apply] at h2 h3
      omega
    have h4 : C.wordProd u.reverse (C.wordProd u (single j 1)) j = 0 := by
      conv_lhs => rw [← Finsupp.univ_sum_single (C.wordProd u (single j 1))]
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l ∈ X
      · obtain ⟨x', hx', h⟩ := hinv l hl
        rw [← smul_single_one l, map_zsmul, h, Finsupp.smul_apply,
          single_eq_of_ne (fun e : j = x' => hj (e ▸ hx')), smul_zero]
      · rw [hsupp l hl, single_zero, map_zero, Finsupp.zero_apply]
    rw [C.wordProd_reverse_apply, single_eq_same] at h4
    exact one_ne_zero h4
  have hfwd : ∀ x ∈ X, τ₀ x ∈ X := fun x hx => by
    obtain ⟨x', hx', h⟩ := huX (τ x) ((hadm.apply_mem_iff x).mpr hx)
    have h1 := hτ₀.wordProd_single hw₀ x
    rw [← hw₀.wordProd_eq_of_forall_nonpos hz, wordProd_append, AddMonoidHom.comp_apply,
      hadm.wordProd_single w hw x hx, map_neg, h, neg_inj] at h1
    exact Finsupp.single_left_injective one_ne_zero h1 ▸ hx'
  exact ⟨fun h => hτ₀.involutive i ▸ hfwd _ h, hfwd i⟩

section Composite

variable {τ₀ : Equiv.Perm I}

/-- `φ = τ τ₀` is an automorphism of the diagram. -/
theorem IsFormAdmissiblePair.isFormAutomorphism_trans (hadm : C.IsFormAdmissiblePair X τ)
    (hτ₀ : C.IsOppositionInvolution τ₀) : C.IsFormAutomorphism (τ₀.trans τ) :=
  hτ₀.isFormAutomorphism.trans hadm.isFormAutomorphism

/-- `φ = τ τ₀` is an involution. -/
theorem IsFormAdmissiblePair.involutive_trans (hadm : C.IsFormAdmissiblePair X τ)
    (hτ₀ : C.IsOppositionInvolution τ₀) : Function.Involutive (τ₀.trans τ) := fun i => by
  simp only [Equiv.trans_apply]
  rw [hτ₀.comm hadm.isFormAutomorphism, hτ₀.involutive, hadm.involutive]

/-- `φ = τ τ₀` preserves `X`. -/
theorem IsFormAdmissiblePair.trans_mem_iff (hC : C.IsFiniteType) (hadm : C.IsFormAdmissiblePair X τ)
    (hτ₀ : C.IsOppositionInvolution τ₀) (i : I) : τ₀.trans τ i ∈ X ↔ i ∈ X := by
  rw [Equiv.trans_apply, hadm.apply_mem_iff, hadm.oppositionInvolution_mem_iff hC hτ₀]

/-- `Θ` commutes with `φ = τ τ₀`. -/
theorem IsFormAdmissiblePair.thetaWord_mapDomain_trans (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) (hτ₀ : C.IsOppositionInvolution τ₀)
    (hw : C.IsLongestWordIn X w) (μ : I →₀ ℤ) :
    C.thetaWord τ w (mapDomain (τ₀.trans τ) μ) =
      mapDomain (τ₀.trans τ) (C.thetaWord τ w μ) := by
  have hφ := hadm.isFormAutomorphism_trans hτ₀
  have hwφ := hw.map hφ.toIsDiagramAutomorphism (hadm.trans_mem_iff hC hτ₀)
  have hcomp : mapDomain τ (mapDomain (τ₀.trans τ) μ) = mapDomain (τ₀.trans τ) (mapDomain τ μ) := by
    rw [← mapDomain_comp, ← mapDomain_comp]
    congr 1
    funext i
    simp only [Function.comp_apply, Equiv.trans_apply]
    rw [hτ₀.comm hadm.isFormAutomorphism]
  rw [thetaWord_apply, thetaWord_apply, hcomp]
  conv_lhs => rw [hw.wordProd_eq hwφ, hφ.wordProd_map]
  exact (map_neg (Finsupp.mapDomain.addMonoidHom (M := ℤ) (τ₀.trans τ)) _).symm

/-- Admissible parameters read through `φ = τ τ₀` are admissible. -/
theorem IsFormAdmissiblePair.isAdmissibleParameters_trans {k : Type*} [Field k]
    (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) (hτ₀ : C.IsOppositionInvolution τ₀)
    (hw : C.IsLongestWordIn X w) {c t c' t' : {i // i ∉ X} → k}
    (hct : C.IsWordAdmissibleParameters X τ w c t)
    (hc' : ∀ i j : {i // i ∉ X}, τ₀.trans τ i = j → c' i = c j)
    (ht' : ∀ i j : {i // i ∉ X}, τ₀.trans τ i = j → t' i = t j) :
    C.IsWordAdmissibleParameters X τ w c' t' := by
  have hφ := hadm.isFormAutomorphism_trans hτ₀
  have hmem := hadm.trans_mem_iff hC hτ₀
  have hcomm : ∀ i, τ₀.trans τ (τ i) = τ (τ₀.trans τ i) := fun i => by
    rw [Equiv.trans_apply, Equiv.trans_apply, hτ₀.comm hadm.isFormAutomorphism]
  let f : {i // i ∉ X} → {i // i ∉ X} := fun i =>
    ⟨τ₀.trans τ i, fun h => i.2 ((hmem i).mp h)⟩
  have hpair : ∀ (i : I) (μ : I →₀ ℤ),
      (RootDatum.rootLattice C).pairing (τ₀.trans τ i) (mapDomain (τ₀.trans τ) μ) =
        (RootDatum.rootLattice C).pairing i μ := fun i μ => by
    induction μ using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
    | single j n =>
      rw [mapDomain_single]
      simp only [RootDatum.rootLattice]
      simp [← hφ.cartan_apply j i, ← hφ.d_apply j]
  refine ⟨fun i => ?_, fun i j hij hne h0 => ?_, fun j hj => ?_⟩
  · rw [hc' i (f i) rfl]
    exact hct.1 _
  · rw [hc' i (f i) rfl, hc' j (f j) rfl]
    refine hct.2.1 _ _ ((hcomm i).symm.trans (congrArg _ hij))
      (fun h => hne ((τ₀.trans τ).injective h)) ?_
    change (RootDatum.rootLattice C).pairing (τ₀.trans τ i)
      (C.thetaWord τ w (single (τ₀.trans τ i) 1)) = 0
    rw [← mapDomain_single, hadm.thetaWord_mapDomain_trans hC hτ₀ hw, hpair, h0]
  · rw [ht' j (f j) rfl] at hj
    obtain ⟨⟨h1, h2⟩, h3⟩ := hct.2.2 _ hj
    refine ⟨⟨(τ₀.trans τ).injective ((hcomm j).trans h1), fun l hl => ?_⟩,
      fun i hi hil hij => ?_⟩
    · rw [← hφ.cartan_apply]
      exact h2 _ ((hmem l).mpr hl)
    · rw [← hφ.cartan_apply]
      refine h3 (f i) ((hcomm i).symm.trans (congrArg _ hi)) (fun l hl => ?_)
        fun h => hij (Subtype.ext ((τ₀.trans τ).injective (congrArg Subtype.val h)))
      rw [← (τ₀.trans τ).apply_symm_apply l]
      refine (hφ.cartan_apply _ _).trans (hil _ ((hmem _).mp ?_))
      rwa [Equiv.apply_symm_apply]

end Composite

end QuantumGroup.CartanDatum
