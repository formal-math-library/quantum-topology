/-
The braid automorphism of a longest word on the simple root vectors.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.BraidWord

/-!
# The braid automorphism of a longest word and the generators

For a longest word `w`, every generator `E_j` is the image under `T_w` of a multiple of
`K_(j')⁻¹ F_(j')`, and every `F_j` the image of a multiple of `E_(j') K_(j')`, where `j'` is
the index with `w α_(j') = -α_j`.

The proof splits `w` at a position whose root is `α_j`, as `w = a ++ [i] ++ b` with
`a α_i = α_j`.  For a reduced word `u ++ [l]` such that `u α_l` is a simple root `α_m`, the
element `T_u (E_l)` lies in the positive part and is homogeneous of degree `α_m`, so it is a
nonzero multiple of `E_m`; the Chevalley involution gives the same for the `F`s.  This applies
to `a ++ [i]` and to `b ++ [j']`, and `T_i (K_i⁻¹ F_i) = -E_i`, `T_i (E_i K_i) = -F_i`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- A longest reduced word sends some simple root to the negative of a given simple root. -/
theorem IsLongestWord.exists_wordProd_single_eq_neg {w : List I} (hw : C.IsLongestWord w)
    (j : I) : ∃ j' : I, C.wordProd w (Finsupp.single j' 1) = -Finsupp.single j 1 := by
  classical
  have hβ : 0 ≤ -C.wordProd w.reverse (Finsupp.single j 1) :=
    neg_nonneg.mpr (IsLongestWord.wordProd_single_nonpos C (IsLongestWord.reverse C hw) j)
  obtain ⟨m, hm⟩ : ∃ m, (-C.wordProd w.reverse (Finsupp.single j 1)) m ≠ 0 := by
    by_contra h
    push Not at h
    exact neg_ne_zero.mpr (C.wordProd_single_ne_zero w.reverse j) (Finsupp.ext h)
  have hm1 : 0 < (-C.wordProd w.reverse (Finsupp.single j 1)) m :=
    lt_of_le_of_ne (Finsupp.le_def.mp hβ m) (Ne.symm hm)
  have hε : 0 ≤ -C.wordProd w.reverse (Finsupp.single j 1) - Finsupp.single m 1 := by
    refine Finsupp.le_def.mpr fun l => ?_
    have hl := Finsupp.le_def.mp hβ l
    rw [Finsupp.zero_apply] at hl ⊢
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · omega
  have h1 := IsLongestWord.wordProd_nonpos C hw hε
  rw [map_sub, map_neg, C.wordProd_apply_reverse] at h1
  have h2 := IsLongestWord.wordProd_single_nonpos C hw m
  have hle : ∀ l, C.wordProd w (Finsupp.single m 1) l ≤ 0 := fun l => Finsupp.le_def.mp h2 l
  have hge : ∀ l, -(Finsupp.single j (1 : ℤ)) l ≤ C.wordProd w (Finsupp.single m 1) l := by
    intro l
    have := Finsupp.le_def.mp h1 l
    rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.zero_apply] at this
    omega
  have hoff : ∀ l, l ≠ j → C.wordProd w (Finsupp.single m 1) l = 0 := by
    intro l hl
    have := hge l
    rw [Finsupp.single_apply, if_neg (Ne.symm hl)] at this
    have := hle l
    omega
  have hj : C.wordProd w (Finsupp.single m 1) j = -1 := by
    have h3 := hge j
    rw [Finsupp.single_apply, if_pos rfl] at h3
    have h4 := hle j
    by_contra h5
    have h6 : C.wordProd w (Finsupp.single m 1) j = 0 := by omega
    refine C.wordProd_single_ne_zero w m (Finsupp.ext fun l => ?_)
    by_cases hl : l = j
    · rw [hl, h6, Finsupp.zero_apply]
    · rw [hoff l hl, Finsupp.zero_apply]
  refine ⟨m, Finsupp.ext fun l => ?_⟩
  rw [Finsupp.neg_apply, Finsupp.single_apply]
  by_cases hl : l = j
  · rw [hl, hj, if_pos rfl]
  · rw [hoff l hl, if_neg (Ne.symm hl), neg_zero]

/-- A longest reduced word splits at a position whose root is a given simple root `α_j`, as
`w = a ++ [i] ++ b` with `a α_i = α_j`; the index `j'` with `w α_(j') = -α_j` then has
`b α_(j') = α_i`, and `b ++ [j']` is reduced. -/
theorem IsLongestWord.exists_split {w : List I} (hw : C.IsLongestWord w) (j : I) :
    ∃ (a b : List I) (i j' : I), w = (a ++ [i]) ++ b ∧
      C.wordProd a (Finsupp.single i 1) = Finsupp.single j 1 ∧
      C.wordProd b (Finsupp.single j' 1) = Finsupp.single i 1 ∧
      C.wordProd w (Finsupp.single j' 1) = -Finsupp.single j 1 ∧
      C.IsReducedWord (a ++ [i]) ∧ C.IsReducedWord (b ++ [j']) := by
  classical
  obtain ⟨r, hr⟩ := IsLongestWord.exists_wordRoot_eq_single C hw j
  obtain ⟨j', hj'⟩ := IsLongestWord.exists_wordProd_single_eq_neg C hw j
  obtain ⟨a, i, b, hsplit, ha⟩ : ∃ (a : List I) (i : I) (b : List I), w = (a ++ [i]) ++ b ∧
      C.wordProd a (Finsupp.single i 1) = Finsupp.single j 1 :=
    ⟨_, _, _, eq_take_append_get_append_drop w r, hr⟩
  subst hsplit
  have hb : C.wordProd b (Finsupp.single j' 1) = Finsupp.single i 1 := by
    refine C.wordProd_injective (a ++ [i]) ?_
    have h1 : C.wordProd (a ++ [i]) (C.wordProd b (Finsupp.single j' 1)) =
        C.wordProd ((a ++ [i]) ++ b) (Finsupp.single j' 1) := by
      rw [C.wordProd_append (a ++ [i]) b]
      rfl
    rw [h1, hj', wordProd_append_singleton, AddMonoidHom.comp_apply,
      rootLatticeReflection_single_self, Finsupp.single_neg, map_neg, ha]
  refine ⟨a, b, i, j', rfl, ha, hb, hj', IsReducedWord.of_append_left C hw.1, ?_⟩
  refine IsReducedWord.append_singleton C (IsReducedWord.of_append_right C hw.1) j' ?_
  rw [hb]
  exact Finsupp.single_nonneg.mpr zero_le_one

end CartanDatum

namespace Uq

open Finsupp

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

/-- For a reduced word, the value of the braid automorphism of the letters before a position on
the generator `E` of the letter at that position is a nonzero element of the positive part. -/
theorem braidWord_take_E_mem_posPart (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {u : List I} (hu : C.IsReducedWord u) (r : Fin u.length) :
    braidWord k q hC hq (u.take r) (E k q (RootDatum.rootLattice C) (u.get r)) ∈
        posPart k q (RootDatum.rootLattice C) ∧
      braidWord k q hC hq (u.take r) (E k q (RootDatum.rootLattice C) (u.get r)) ≠ 0 := by
  have : Nontrivial (Uq k q (RootDatum.rootLattice C)) :=
    ⟨⟨K k q (RootDatum.rootLattice C) 0, 0, K_ne_zero k q (RootDatum.rootLattice C) 0⟩⟩
  have hrad : ∀ x ∈ Words.radical q C,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0 :=
    fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx
  obtain ⟨hI, -, -, hnice⟩ := OrderedMonomial.linearIndependent_of_isReducedWord C
    (E k q (RootDatum.rootLattice C)) (fun i => (braid k q hC hq i : _ →ₐ[k] _))
    (gradedPart k q (RootDatum.rootLattice C)) (E_mem_gradedPart k q (RootDatum.rootLattice C))
    (fun i μ x hx => (isBraidOp_braid hC hq i).map_gradedPart μ x hx)
    (iSupIndep_gradedPart k q (RootDatum.rootLattice C)) (IsDerStableSubmodule q C)
    (isDerStableSubmodule_span_one hq hrad)
    (fun i _ h hi => h.step hq hrad _ i (braid k q hC hq i) (fun _ => rfl)
      (isBraidOp_braid hC hq i) hi) hu
  have h1 := hnice.le_posPart (Submodule.subset_span ⟨Pi.single r 1, rfl⟩)
  have h2 := hI.ne_zero (Pi.single r 1)
  rw [OrderedMonomial.monoInc_single] at h1 h2
  rw [braidWord_eq_foldr]
  exact ⟨h1, h2⟩

/-- If `b ++ [l]` is a reduced word and `b` sends the simple root `α_l` to the simple root
`α_m`, then `T_b (E_l)` is a nonzero multiple of `E_m`. -/
theorem exists_braidWord_E_eq_smul (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {b : List I} {l m : I} (h : C.IsReducedWord (b ++ [l]))
    (hm : C.wordProd b (single l 1) = single m 1) :
    ∃ c : k, c ≠ 0 ∧ braidWord k q hC hq b (E k q (RootDatum.rootLattice C) l) =
      c • E k q (RootDatum.rootLattice C) m := by
  have h0 := braidWord_take_E_mem_posPart (k := k) (q := q) hC hq h
    ⟨b.length, by simp⟩
  have hT : (b ++ [l]).take b.length = b := by simp
  have hG : (b ++ [l]).get ⟨b.length, by simp⟩ = l := by simp
  simp only [hT, hG] at h0
  obtain ⟨h1, h2⟩ := h0
  have h3 : braidWord k q hC hq b (E k q (RootDatum.rootLattice C) l) ∈
      gradedPart k q (RootDatum.rootLattice C) (single m 1) := by
    rw [← hm]
    exact braidWord_mem_gradedPart hC hq b (E_mem_gradedPart k q (RootDatum.rootLattice C) l)
  obtain ⟨c, hc⟩ := exists_eq_smul_E_of_mem_posPart k q C m _ h1 h3
  refine ⟨c, ?_, hc⟩
  rintro rfl
  rw [zero_smul] at hc
  exact h2 hc

/-- The braid automorphism of a word commutes with the Chevalley involution on homogeneous
elements up to a unit. -/
theorem exists_braidWord_chevalleyHom_eq_smul (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) {μ : I →₀ ℤ}
    {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    ∃ c : kˣ, braidWord k q hC hq w (chevalleyHom k q (RootDatum.rootLattice C) x) =
      (c : k) • chevalleyHom k q (RootDatum.rootLattice C) (braidWord k q hC hq w x) := by
  induction w with
  | nil => exact ⟨1, by rw [braidWord_nil, braidWord_nil, Units.val_one, one_smul]⟩
  | cons i w ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * braidChar q C i (C.wordProd w μ), ?_⟩
    rw [braidWord_cons, hc, map_smul, braidWord_cons, braid_apply, braid_apply,
      map_chevalleyHom_eq_braidChar_smul (braidHom k q hC hq i) i (braidHom_E hC hq i)
        (braidHom_F hC hq i) (braidHom_K hC hq i) (braidWord_mem_gradedPart hC hq w hx),
      smul_smul, Units.val_mul]

/-- If `b ++ [l]` is a reduced word and `b` sends the simple root `α_l` to the simple root
`α_m`, then `T_b (F_l)` is a nonzero multiple of `F_m`. -/
theorem exists_braidWord_F_eq_smul (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {b : List I} {l m : I} (h : C.IsReducedWord (b ++ [l]))
    (hm : C.wordProd b (single l 1) = single m 1) :
    ∃ c : k, c ≠ 0 ∧ braidWord k q hC hq b (F k q (RootDatum.rootLattice C) l) =
      c • F k q (RootDatum.rootLattice C) m := by
  obtain ⟨c, hc, hE⟩ := exists_braidWord_E_eq_smul (k := k) (q := q) hC hq h hm
  obtain ⟨c', hc'⟩ := exists_braidWord_chevalleyHom_eq_smul hC hq b
    (E_mem_gradedPart k q (RootDatum.rootLattice C) l)
  refine ⟨c' * c, mul_ne_zero c'.ne_zero hc, ?_⟩
  rw [← chevalleyHom_E l, hc', hE, map_smul, chevalleyHom_E, smul_smul]

/-- For a longest word `w`, the generator `E_j` is the image under the braid automorphism `T_w`
of a multiple of `K_(j')⁻¹ F_(j')`, where `w α_(j') = -α_j`. -/
theorem exists_braidWord_eq_E (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) (j : I) :
    ∃ (j' : I) (c : k), C.wordProd w (single j' 1) = -single j 1 ∧
      braidWord k q hC hq w (c • (K k q (RootDatum.rootLattice C) (single j' (-1)) *
        F k q (RootDatum.rootLattice C) j')) = E k q (RootDatum.rootLattice C) j := by
  obtain ⟨a, b, i, j', rfl, ha, hb, hj', hai, hbj⟩ :=
    CartanDatum.IsLongestWord.exists_split C hw j
  obtain ⟨c₁, hc₁, h1⟩ := exists_braidWord_E_eq_smul (k := k) (q := q) hC hq hai ha
  obtain ⟨c₂, hc₂, h2⟩ := exists_braidWord_F_eq_smul (k := k) (q := q) hC hq hbj hb
  have h3 : braid k q hC hq i (K k q (RootDatum.rootLattice C) (single i (-1)) *
      F k q (RootDatum.rootLattice C) i) = -E k q (RootDatum.rootLattice C) i := by
    have h := braid_symm_E_self (k := k) (q := q) hC hq i
    rw [AlgEquiv.symm_apply_eq, map_neg] at h
    rw [h, neg_neg]
  have h4 : C.wordProd b (single j' (-1)) = single i (-1) := by
    rw [single_neg, map_neg, hb, single_neg]
  have hX : braidWord k q hC hq b (K k q (RootDatum.rootLattice C) (single j' (-1)) *
      F k q (RootDatum.rootLattice C) j') =
      c₂ • (K k q (RootDatum.rootLattice C) (single i (-1)) *
        F k q (RootDatum.rootLattice C) i) := by
    rw [map_mul, braidWord_K, h4, h2, mul_smul_comm]
  have hY : braidWord k q hC hq (a ++ [i]) (K k q (RootDatum.rootLattice C) (single i (-1)) *
      F k q (RootDatum.rootLattice C) i) = -(c₁ • E k q (RootDatum.rootLattice C) j) := by
    rw [braidWord_append, braidWord_cons, braidWord_nil, h3, map_neg, h1]
  refine ⟨j', -(c₁⁻¹ * c₂⁻¹), hj', ?_⟩
  rw [braidWord_append, map_smul, hX, map_smul, map_smul, hY, smul_neg, smul_smul, smul_neg,
    smul_smul, ← neg_smul]
  have hc : -(-(c₁⁻¹ * c₂⁻¹) * (c₂ * c₁)) = 1 := by
    field_simp
  rw [hc, one_smul]

/-- For a longest word `w`, the generator `F_j` is the image under the braid automorphism `T_w`
of a multiple of `E_(j') K_(j')`, where `w α_(j') = -α_j`. -/
theorem exists_braidWord_eq_F (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) (j : I) :
    ∃ (j' : I) (c : k), C.wordProd w (single j' 1) = -single j 1 ∧
      braidWord k q hC hq w (c • (E k q (RootDatum.rootLattice C) j' *
        K k q (RootDatum.rootLattice C) (single j' 1))) = F k q (RootDatum.rootLattice C) j := by
  obtain ⟨a, b, i, j', rfl, ha, hb, hj', hai, hbj⟩ :=
    CartanDatum.IsLongestWord.exists_split C hw j
  obtain ⟨c₁, hc₁, h1⟩ := exists_braidWord_F_eq_smul (k := k) (q := q) hC hq hai ha
  obtain ⟨c₂, hc₂, h2⟩ := exists_braidWord_E_eq_smul (k := k) (q := q) hC hq hbj hb
  have h3 : braid k q hC hq i (E k q (RootDatum.rootLattice C) i *
      K k q (RootDatum.rootLattice C) (single i 1)) = -F k q (RootDatum.rootLattice C) i := by
    have h := braid_symm_F_self (k := k) (q := q) hC hq i
    rw [AlgEquiv.symm_apply_eq, map_neg] at h
    rw [h, neg_neg]
  have hX : braidWord k q hC hq b (E k q (RootDatum.rootLattice C) j' *
      K k q (RootDatum.rootLattice C) (single j' 1)) =
      c₂ • (E k q (RootDatum.rootLattice C) i *
        K k q (RootDatum.rootLattice C) (single i 1)) := by
    rw [map_mul, braidWord_K, hb, h2, smul_mul_assoc]
  have hY : braidWord k q hC hq (a ++ [i]) (E k q (RootDatum.rootLattice C) i *
      K k q (RootDatum.rootLattice C) (single i 1)) =
      -(c₁ • F k q (RootDatum.rootLattice C) j) := by
    rw [braidWord_append, braidWord_cons, braidWord_nil, h3, map_neg, h1]
  refine ⟨j', -(c₁⁻¹ * c₂⁻¹), hj', ?_⟩
  rw [braidWord_append, map_smul, hX, map_smul, map_smul, hY, smul_neg, smul_smul, smul_neg,
    smul_smul, ← neg_smul]
  have hc : -(-(c₁⁻¹ * c₂⁻¹) * (c₂ * c₁)) = 1 := by
    field_simp
  rw [hc, one_smul]

end Uq

end QuantumGroup
