/-
The symmetry of the skew derivatives of the root vectors `T_(w_X) E_j`.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketWeight
import Canon.Lemmas.QuantumGroup.KMatrix.GeneratorImages
import Canon.Lemmas.QuantumGroup.RMatrix.Transport
import Canon.Lemmas.QuantumGroup.SymmetricPair.Coideal
import Canon.Lemmas.QuantumGroup.SymmetricPair.WordBasis

/-!
# The elements `Z_j = derR j (T_(w_X) E_j)`

For an admissible pair `(X, τ)`, a longest word `w` in `X` and `j` outside `X`, the only skew
derivation that does not kill `T_w (E_j)` is `derR j`, and `Z_j = derR j (T_w E_j)` lies in the
subalgebra of the `E_l`, `l` in `X`.  It satisfies `σ (Z_j) = Z_(τ j)` exactly, with no sign
(Balagović and Kolb, Proposition 2.5, in the case of a finite datum).

The proof applies `ω T_w⁻¹`, where `T_w⁻¹ = σ T_w σ`, to the commutation rule of `u = T_w E_j`
with `F_j`.  The automorphism carries `u` to `F_j`, `F_j` to a multiple of `σ u` and a monomial in
the `E_l`, `l` in `X`, of degree `ν` to a multiple of its image under the diagram automorphism
times `K_(τ ν)`.  The components at `K_j⁻¹` of the two sides give `σ Z_j = τ Z_j`.

## Main results

* `Uq.sigma_derRU`: `σ (derR j u) = derL j (σ u)` on the positive part.
* `Uq.derRU_braidImageE_of_ne`, `Uq.derRU_braidImageE_mem_adjoin`: the derivatives of `T_w E_j`.
* `Uq.sigma_derRU_braidImageE`: `σ Z_j = Z_(τ j)`.
* `Uq.derLU_coidealBarRoot`: `derL (τ i) Y_i = Z_i`.
-/

namespace QuantumGroup

open Finsupp

/-- A permutation of the letters permutes the weight of a word. -/
theorem wordRootSum_map {I : Type*} (f : I → I) (J : List I) :
    wordRootSum (J.map f) = (wordRootSum J).mapDomain f := by
  induction J with
  | nil => simp
  | cons l J ih =>
    rw [List.map_cons, wordRootSum_cons, wordRootSum_cons, ih, mapDomain_add, mapDomain_single]

namespace Uq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {R : LatticeDatum C Λ}

/-- A word in the `E_l` lies in the positive part. -/
theorem posWord_mem_posSub (J : List I) : (J.map (E k q R)).prod ∈ posSub q R :=
  ⟨single J 1, by rw [Words.eval_single, one_smul]⟩

/-- `σ` commutes with the conjugation by a group-like element. -/
theorem sigma_conjK (μ : Λ) (x : Uq k q R) :
    sigma k q R (conjK q R μ x) = conjK q R μ (sigma k q R x) := by
  rw [conjK_apply, conjK_apply, sigma_mul, sigma_mul, sigma_K, sigma_K, neg_neg, mul_assoc]

/-- `σ` preserves the positive part. -/
theorem sigma_mem_posSub {u : Uq k q R} (hu : u ∈ posSub q R) :
    sigma k q R u ∈ posSub q R := by
  obtain ⟨x, rfl⟩ := hu
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | single J c =>
    rw [Words.eval_single, map_smul]
    refine Submodule.smul_mem _ _ ?_
    induction J with
    | nil => simpa using one_mem_posSub
    | cons l J ih =>
      rw [List.map_cons, List.prod_cons, sigma_mul, sigma_E]
      exact mul_mem_posSub ih (E_mem_posSub l)

/-- `σ` commutes with the Chevalley involution. -/
theorem sigma_chevalleyHom (x : Uq k q R) :
    sigma k q R (chevalleyHom k q R x) = chevalleyHom k q R (sigma k q R x) := by
  induction x using induction_on with
  | algebraMap c => simp only [AlgHom.commutes, sigma_algebraMap]
  | E i => rw [chevalleyHom_E, sigma_E, sigma_F, chevalleyHom_E]
  | F i => rw [chevalleyHom_F, sigma_F, sigma_E, chevalleyHom_F]
  | K μ => rw [chevalleyHom_K, sigma_K, sigma_K, chevalleyHom_K]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => rw [map_mul, sigma_mul, sigma_mul, map_mul, ha, hb]

variable [DecidableEq I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hker : ∀ x : List I →₀ k, Words.eval (k := k) (E k q R) x = 0 ↔ x ∈ Words.radical q C)

include hq hker in
/-- `σ` exchanges the two skew derivations: `σ (derR j u) = derL j (σ u)` on `U⁺`. -/
theorem sigma_derRU (j : I) {u : Uq k q R} (hu : u ∈ posSub q R) :
    sigma k q R (derRU q R j u) = derLU q R j (sigma k q R u) := by
  obtain ⟨x, rfl⟩ := hu
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single J c =>
    rw [Words.eval_single, map_smul, map_smul, map_smul, map_smul]
    congr 1
    induction J with
    | nil => simp [derRU_one' hq hker, derLU_one hq hker, sigma_one]
    | cons l J ih =>
      rw [List.map_cons, List.prod_cons, sigma_mul, sigma_E,
        derRU_E_mul hq hker j l (posWord_mem_posSub J),
        derLU_mul_E hq hker j l (sigma_mem_posSub (posWord_mem_posSub J)), map_add, sigma_mul,
        sigma_E, ih]
      split_ifs <;> simp [sigma_conjK]

end General

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- A diagram automorphism commutes with the conjugations by group-like elements. -/
theorem diagramHom_conjK {σ : Equiv.Perm I} (hσ : C.IsFormAutomorphism σ) (μ : I →₀ ℤ)
    (x : Uq k q (RootDatum.rootLattice C)) :
    diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply (conjK q (RootDatum.rootLattice C) μ x) =
      conjK q (RootDatum.rootLattice C) (μ.mapDomain σ) (diagramHom k q σ hσ.toIsDiagramAutomorphism
          hσ.d_apply x) := by
  rw [conjK_apply, conjK_apply, map_mul, map_mul, diagramHom_K, diagramHom_K]
  congr 2
  exact map_neg (mapDomain.addMonoidHom σ) μ

/-- A diagram automorphism preserves the positive part. -/
theorem diagramHom_mem_posSub {σ : Equiv.Perm I} (hσ : C.IsFormAutomorphism σ)
    {u : Uq k q (RootDatum.rootLattice C)} (hu : u ∈ posSub q (RootDatum.rootLattice C)) :
    diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply u ∈ posSub q (RootDatum.rootLattice C) :=
        by
  obtain ⟨x, rfl⟩ := hu
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | single J c =>
    rw [Words.eval_single, map_smul]
    refine Submodule.smul_mem _ _ ?_
    induction J with
    | nil => simpa using one_mem_posSub
    | cons l J ih =>
      rw [List.map_cons, List.prod_cons, map_mul, diagramHom_E]
      exact E_mul_mem_posSub (σ l) ih

variable [DecidableEq I]

/-- A diagram automorphism permutes the skew derivations. -/
theorem derRU_diagramHom {σ : Equiv.Perm I} (hσ : C.IsFormAutomorphism σ)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hker : ∀ x : List I →₀ k,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0 ↔ x ∈ Words.radical q C)
    (j : I) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ posSub q (RootDatum.rootLattice C)) :
    derRU q (RootDatum.rootLattice C) (σ j) (diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply
        u) =
      diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply (derRU q (RootDatum.rootLattice C) j u)
          := by
  obtain ⟨x, rfl⟩ := hu
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single J c =>
    rw [Words.eval_single, map_smul, map_smul, map_smul, map_smul]
    congr 1
    induction J with
    | nil => simp [derRU_one' hq hker]
    | cons l J ih =>
      rw [List.map_cons, List.prod_cons, map_mul, diagramHom_E,
        derRU_E_mul hq hker (σ j) (σ l) (diagramHom_mem_posSub hσ (posWord_mem_posSub J)),
        derRU_E_mul hq hker j l (posWord_mem_posSub J), map_add, map_mul, diagramHom_E, ih]
      simp only [σ.apply_eq_iff_eq]
      split_ifs
      · rw [diagramHom_conjK hσ, LatticeDatum.rootLattice_root, LatticeDatum.rootLattice_root,
          mapDomain_single]
      · rw [map_zero]

/-- A homogeneous element of the positive part whose degree vanishes outside `X` is in the span
of the words with letters in `X` of that weight. -/
theorem mem_span_posWord_of_mem_gradedPart {X : Set I} {u : Uq k q (RootDatum.rootLattice C)}
    {ν : I →₀ ℤ} (hu : u ∈ posSub q (RootDatum.rootLattice C))
    (hν : u ∈ gradedPart k q (RootDatum.rootLattice C) ν) (hX : ∀ l ∉ X, ν l = 0) :
    u ∈ Submodule.span k ((fun J => (J.map (E k q (RootDatum.rootLattice C))).prod) ''
      {J | (∀ l ∈ J, l ∈ X) ∧ wordRootSum J = ν}) := by
  by_cases h0 : u = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨m, x, hx, rfl, rfl⟩ := exists_wt_lift hu hν h0
  have h := Submodule.mem_map_of_mem
    (f := Words.eval (k := k) (E k q (RootDatum.rootLattice C))) hx
  rw [Words.wt, Submodule.map_span, ← Set.image_comp] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨J, hJ, rfl⟩
  have hwJ : wordRootSum J = (m.map (RootDatum.rootLattice C).root).sum := by
    rw [← Set.mem_ofPred.mp hJ]
    simp [wordRootSum, LatticeDatum.rootLattice_root]
  refine ⟨J, ⟨fun l hl => by_contra fun hlX => ?_, hwJ⟩, by simp⟩
  have h1 := hX l hlX
  rw [← hwJ, wordRootSum_apply] at h1
  exact (List.count_pos_iff.mpr hl).ne' (by exact_mod_cast h1)

omit [DecidableEq I] in
/-- In an identity between multiples of group-like elements with coefficients in `U⁺` a term
with a group-like element that occurs only once vanishes. -/
theorem eq_zero_of_mul_K_eq_add {x y₁ y₂ y₃ : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ posSub q (RootDatum.rootLattice C)) (hy₁ : y₁ ∈ posSub q (RootDatum.rootLattice C))
    (hy₂ : y₂ ∈ posSub q (RootDatum.rootLattice C))
    (hy₃ : y₃ ∈ posSub q (RootDatum.rootLattice C)) {γ a₁ a₂ a₃ : I →₀ ℤ}
    (h₁ : a₁ ≠ γ) (h₂ : a₂ ≠ γ) (h₃ : a₃ ≠ γ)
    (h : x * K k q (RootDatum.rootLattice C) γ = y₁ * K k q (RootDatum.rootLattice C) a₁ +
      y₂ * K k q (RootDatum.rootLattice C) a₂ + y₃ * K k q (RootDatum.rootLattice C) a₃) :
    x = 0 := by
  classical
  obtain ⟨T, b, -, hb, hw⟩ := exists_wordBasis (k := k) (q := q) (C := C)
  have hmem : ∀ y ∈ posSub q (RootDatum.rootLattice C), ∀ a : I →₀ ℤ,
      y * K k q (RootDatum.rootLattice C) a ∈
        Submodule.span k (b '' {p | p.2.1 = a}) := by
    rintro _ ⟨z, rfl⟩ a
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z z' hz hz' => rw [map_add, add_mul]; exact add_mem hz hz'
    | single J c =>
      rw [Words.eval_single, smul_mul_assoc]
      have h' := posWord_mul_K_mul_negWord_mem_span hb hw J [] a
      rw [negWord_nil, mul_one] at h'
      exact Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_mono fun p hp => hp.1) h')
  have hne : ∀ y ∈ posSub q (RootDatum.rootLattice C), ∀ a ≠ γ,
      y * K k q (RootDatum.rootLattice C) a ∈
        Submodule.span k (b '' {p | p.2.1 ≠ γ}) := fun y hy a ha =>
    Submodule.span_mono (Set.image_mono fun _ hp => ne_of_eq_of_ne hp ha) (hmem y hy a)
  have hdis : Disjoint {p : T × (I →₀ ℤ) × T | p.2.1 = γ} {p | p.2.1 ≠ γ} :=
    Set.disjoint_left.mpr fun p hp hp' => hp' hp
  have h0 := Submodule.disjoint_def.mp (b.linearIndependent.disjoint_span_image hdis) _
    (hmem x hx γ) (h ▸ add_mem (add_mem (hne _ hy₁ _ h₁) (hne _ hy₂ _ h₂)) (hne _ hy₃ _ h₃))
  have h1 := congrArg (· * K k q (RootDatum.rootLattice C) (-γ)) h0
  simpa [mul_assoc, K_mul_K] using h1

variable [Fintype I]

/-- `T_w F_j` is a multiple of `ω (T_w E_j)`. -/
theorem braidWord_F_eq_smul_chevalleyHom (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) (j : I) :
    braidWord k q hC hq w (F k q (RootDatum.rootLattice C) j) =
      (((-1) ^ (height (C.wordProd w (single j 1)) - 1) *
          q ^ (C.dHeight (C.wordProd w (single j 1)) - (C.d j : ℤ)) : kˣ) : k) •
        chevalleyHom k q (RootDatum.rootLattice C)
          (braidWord k q hC hq w (E k q (RootDatum.rootLattice C) j)) := by
  have h := rootVectorF_eq_zpow_smul_chevalleyHom_rootVectorE (k := k) hC hq (w ++ [j])
    ⟨w.length, by simp⟩
  rw [rootVectorF_eq_braidWord hC hq, rootVectorE_eq_braidWord hC hq,
    C.wordRoot_eq_wordProd_of_eq (a := w) (b := []) (i := j) rfl _ rfl] at h
  simpa using h

section AdmissiblePair

variable {σ' : RatFunc ℚ →+* k} {X : Set I} {τ : Equiv.Perm I} {w : List I}

/-- For a longest word in `X`, `T_w⁻¹ = σ T_w σ`. -/
theorem braidWord_symm_apply_of_isLongestWordIn (hσ : σ' RatFunc.X = q) (hC : C.IsFiniteType)
    (hw : C.IsLongestWordIn X w) (x : Uq k q (RootDatum.rootLattice C)) :
    (braidWord k q hC (pow_ne_one_of_map_X hσ) w).symm x =
      sigma k q _ (braidWord k q hC (pow_ne_one_of_map_X hσ) w (sigma k q _ x)) := by
  rw [braidWord_symm_apply, braidWord_eq_of_wordProd_eq hσ hC _ hw.reverse.2.1 hw.2.1
    (hw.reverse.wordProd_eq hw)]

/-- `derR l` kills `T_(w_X) E_j` for `l ≠ j`, `j` outside `X`. -/
theorem derRU_braidImageE_of_ne (hσ : σ' RatFunc.X = q) (hC : C.IsFiniteType)
    (hw : C.IsLongestWordIn X w) {j l : I} (hj : j ∉ X) (hl : l ≠ j) :
    derRU q (RootDatum.rootLattice C) l (braidImageE k q C w j) = 0 := by
  by_cases hlX : l ∈ X
  · exact derRU_braidImageE_eq_zero hσ hC hw hj hlX
  have hq := pow_ne_one_of_map_X hσ
  obtain ⟨hu, hμ⟩ := braidImageE_mem_posSub_and_gradedPart (k := k) hC hq
    (hw.isReducedWord_append_singleton hj)
  by_cases h0 : braidImageE k q C w j = 0
  · rw [h0, map_zero]
  obtain ⟨m, x, hx, hxu, hm⟩ := exists_wt_lift hu hμ h0
  rw [← hxu, derRU_eval hq (eval_E_eq_zero_iff_mem_radical hC hq),
    Words.derR_eq_zero_of_notMem q C hx ?_, map_zero]
  intro hlm
  have h1 : C.wordProd w (single j 1) l = 0 := by
    rw [C.wordProd_apply_of_not_mem fun h => hlX (hw.1 l h), single_eq_of_ne hl]
  obtain ⟨J, rfl⟩ : ∃ J : List I, (J : Multiset I) = m := ⟨m.toList, m.coe_toList⟩
  have h2 : (Multiset.map (RootDatum.rootLattice C).root ↑J).sum = wordRootSum J := by
    simp [wordRootSum, LatticeDatum.rootLattice_root]
  rw [← hm, h2, wordRootSum_apply] at h1
  exact (List.count_pos_iff.mpr hlm).ne' (by exact_mod_cast h1)

omit [DecidableEq I] [Fintype I] in
/-- The degree `w α_j - α_j` of `derR j (T_w E_j)` vanishes outside `X`. -/
theorem _root_.QuantumGroup.CartanDatum.IsLongestWordIn.wordProd_single_sub_apply
    (hw : C.IsLongestWordIn X w) (j : I) {l : I} (hl : l ∉ X) :
    (C.wordProd w (single j 1) - single j (1 : ℤ)) l = 0 := by
  rw [Finsupp.sub_apply, C.wordProd_apply_of_not_mem fun h => hl (hw.1 l h), sub_self]

/-- `derR j (T_(w_X) E_j)` is a combination of the words in the letters of `X` of weight
`w_X α_j - α_j`. -/
theorem derRU_braidImageE_mem_span (hσ : σ' RatFunc.X = q) (hC : C.IsFiniteType)
    (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∉ X) :
    derRU q (RootDatum.rootLattice C) j (braidImageE k q C w j) ∈ Submodule.span k
      ((fun J => (J.map (E k q (RootDatum.rootLattice C))).prod) ''
        {J | (∀ l ∈ J, l ∈ X) ∧ wordRootSum J = C.wordProd w (single j 1) - single j 1}) := by
  have hq := pow_ne_one_of_map_X hσ
  obtain ⟨hu, hμ⟩ := braidImageE_mem_posSub_and_gradedPart (k := k) hC hq
    (hw.isReducedWord_append_singleton hj)
  have h := derRU_mem_gradedPart hq
    (fun x hx => (eval_E_eq_zero_iff_mem_radical hC hq x).mpr hx) j hu hμ
  rw [LatticeDatum.rootLattice_root] at h
  exact mem_span_posWord_of_mem_gradedPart (derRU_mem_posSub j _) h
    fun _ hl => hw.wordProd_single_sub_apply j hl

/-- `derR j (T_(w_X) E_j)` lies in the subalgebra of the `E_l`, `l` in `X`. -/
theorem derRU_braidImageE_mem_adjoin (hσ : σ' RatFunc.X = q) (hC : C.IsFiniteType)
    (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∉ X) :
    derRU q (RootDatum.rootLattice C) j (braidImageE k q C w j) ∈
      Algebra.adjoin k (E k q (RootDatum.rootLattice C) '' X) := by
  rw [← Subalgebra.mem_toSubmodule]
  refine Submodule.span_le.mpr ?_ (derRU_braidImageE_mem_span hσ hC hw hj)
  rintro _ ⟨J, ⟨hJ, -⟩, rfl⟩
  change _ ∈ Algebra.adjoin k (E k q (RootDatum.rootLattice C) '' X)
  refine list_prod_mem fun y hy => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
  exact Algebra.subset_adjoin ⟨l, hJ l hl, rfl⟩

/-- The values of `ω T_w⁻¹` on the words in the letters of `X`: a word of weight `ν` goes to its
image under `τ` times `K_(τ ν)`, up to `(-1) ^ ht ν q ^ e` with `2 e = (ν, ν) + 2 h_d ν`. -/
theorem chevalleyHom_braidWord_symm_posWord (hσ : σ' RatFunc.X = q) (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {J : List I}
    (hJ : ∀ l ∈ J, l ∈ X) (e : ℤ)
    (he : 2 * e = C.latticeForm (wordRootSum J) (wordRootSum J) + 2 * C.dHeight (wordRootSum J)) :
    chevalleyHom k q (RootDatum.rootLattice C)
        ((braidWord k q hC (pow_ne_one_of_map_X hσ) w).symm
          (J.map (E k q (RootDatum.rootLattice C))).prod) =
      (((-1) ^ height (wordRootSum J) * q ^ e : kˣ) : k) •
        (diagramHom k q τ hadm.isFormAutomorphism.toIsDiagramAutomorphism
            hadm.isFormAutomorphism.d_apply
            (J.map (E k q (RootDatum.rootLattice C))).prod *
          K k q (RootDatum.rootLattice C) ((wordRootSum J).mapDomain τ)) := by
  induction J generalizing e with
  | nil =>
    obtain rfl : e = 0 := by simp at he; omega
    simp [K_zero]
  | cons l J ih =>
    obtain ⟨hl, hJ'⟩ := List.forall_mem_cons.mp hJ
    set ν := wordRootSum J with hν
    set P := (J.map (E k q (RootDatum.rootLattice C))).prod with hP
    have hdiag : C.latticeForm (single l 1) (single l 1) = 2 * (C.d l : ℤ) := by
      rw [C.latticeForm_single_single, C.cartan_diag]; ring
    set b := C.latticeForm (single l 1) ν with hb
    have he' : 2 * (e - 2 * (C.d l : ℤ) - b) = C.latticeForm ν ν + 2 * C.dHeight ν := by
      simp only [wordRootSum_cons, ← hν, map_add, AddMonoidHom.add_apply, C.dHeight_single] at he
      rw [C.latticeForm_comm ν (single l 1), hdiag, ← hb] at he
      linear_combination he
    have hE : chevalleyHom k q (RootDatum.rootLattice C)
        ((braidWord k q hC (pow_ne_one_of_map_X hσ) w).symm
          (E k q (RootDatum.rootLattice C) l)) =
        -(((q ^ (2 * (C.d l : ℤ)) : kˣ) : k) • (E k q (RootDatum.rootLattice C) (τ l) *
          K k q (RootDatum.rootLattice C) (single (τ l) 1))) := by
      rw [braidWord_symm_apply_of_isLongestWordIn hσ hC hw, sigma_E,
        braidWord_E_of_mem hσ hC _ hadm hw hl, map_neg, sigma_mul, sigma_K, sigma_F, map_neg,
        map_mul, chevalleyHom_K, chevalleyHom_F, neg_neg, K_mul_E, rootLattice_pairing_single,
        C.cartan_diag, hadm.isFormAutomorphism.d_apply]
      congr 4; ring
    have hmem : diagramHom k q τ hadm.isFormAutomorphism.toIsDiagramAutomorphism
        hadm.isFormAutomorphism.d_apply P ∈
        gradedPart k q (RootDatum.rootLattice C) (wordRootSum (J.map τ)) := by
      convert posWord_mem_gradedPart (k := k) (q := q) (C := C) (J.map τ) using 1
      simp [hP, map_list_prod, List.map_map, Function.comp_def, diagramHom_E]
    have hb' : C.latticeForm (single (τ l) 1) (wordRootSum (J.map τ)) = b := by
      rw [hb, wordRootSum_map, ← hν, C.latticeForm_single_left, C.latticeForm_single_left,
        one_mul, one_mul, ← rootLattice_pairing_eq, ← rootLattice_pairing_eq,
        hadm.isFormAutomorphism.pairing_mapDomain hadm.d_apply]
    have hK := K_mul_of_mem_gradedPart hmem (single (τ l) (1 : ℤ))
    rw [C.latticeForm_comm, hb'] at hK
    have hscal : (-1 : kˣ) ^ height (wordRootSum (l :: J)) * q ^ e =
        -1 * (q ^ (2 * (C.d l : ℤ)) *
          ((-1) ^ height ν * q ^ (e - 2 * (C.d l : ℤ) - b)) * q ^ b) := by
      rw [wordRootSum_cons, map_add, show height (single l (1 : ℤ)) = 1 by simp [height],
        zpow_add, zpow_one, ← hν, mul_comm (q ^ (2 * (C.d l : ℤ))) (_ * _), mul_assoc _ _ (q ^ b),
        ← zpow_add, mul_assoc ((-1 : kˣ) ^ height ν), ← zpow_add, ← mul_assoc]
      congr 2
      ring
    rw [hscal, List.map_cons, List.prod_cons, map_mul, map_mul, hE, ih hJ' _ he', ← hP,
      map_mul, diagramHom_E, wordRootSum_cons, mapDomain_add, mapDomain_single, ← hν, ← K_mul_K,
      neg_mul, smul_mul_smul_comm, mul_assoc, ← mul_assoc (K k q (RootDatum.rootLattice C) _)
        (diagramHom k q τ hadm.isFormAutomorphism.toIsDiagramAutomorphism
            hadm.isFormAutomorphism.d_apply P), hK, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← neg_smul]
    simp only [mul_assoc]
    congr 1
    simp only [Units.val_mul, Units.val_neg, Units.val_one]
    ring

/-- The value of `ω T_w⁻¹` on a combination of words in the letters of `X` of weight `ν`. -/
theorem chevalleyHom_braidWord_symm_of_mem_span (hσ : σ' RatFunc.X = q) (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {ν : I →₀ ℤ}
    {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Submodule.span k ((fun J => (J.map (E k q (RootDatum.rootLattice C))).prod) ''
      {J | (∀ l ∈ J, l ∈ X) ∧ wordRootSum J = ν})) (e : ℤ)
    (he : 2 * e = C.latticeForm ν ν + 2 * C.dHeight ν) :
    chevalleyHom k q (RootDatum.rootLattice C)
        ((braidWord k q hC (pow_ne_one_of_map_X hσ) w).symm u) =
      (((-1) ^ height ν * q ^ e : kˣ) : k) •
        (diagramHom k q τ hadm.isFormAutomorphism.toIsDiagramAutomorphism
            hadm.isFormAutomorphism.d_apply u *
          K k q (RootDatum.rootLattice C) (ν.mapDomain τ)) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨J, ⟨hJ, rfl⟩, rfl⟩ := hx
    exact chevalleyHom_braidWord_symm_posWord hσ hC hadm hw hJ e he
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, add_mul, smul_add]
  | smul r x _ hx => simp only [map_smul, hx, smul_mul_assoc, smul_comm r]

/-- `σ (derR j (T_(w_X) E_j))` is the image of `derR j (T_(w_X) E_j)` under `τ`. -/
theorem sigma_derRU_braidImageE_eq_diagramHom (hσ : σ' RatFunc.X = q) (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∉ X) :
    sigma k q _ (derRU q (RootDatum.rootLattice C) j (braidImageE k q C w j)) =
      diagramHom k q τ hadm.isFormAutomorphism.toIsDiagramAutomorphism
          hadm.isFormAutomorphism.d_apply
        (derRU q (RootDatum.rootLattice C) j (braidImageE k q C w j)) := by
  have hq := pow_ne_one_of_map_X hσ
  have hker := eval_E_eq_zero_iff_mem_radical (k := k) (q := q) hC hq
  obtain ⟨hu, hμu⟩ := braidImageE_mem_posSub_and_gradedPart (k := k) hC hq
    (hw.isReducedWord_append_singleton hj)
  have hνX : ∀ l ∉ X, (C.wordProd w (single j 1) - single j (1 : ℤ)) l = 0 := fun _ hl =>
    hw.wordProd_single_sub_apply j hl
  have hZ := derRU_braidImageE_mem_span (k := k) hσ hC hw hj
  set u := braidImageE k q C w j with hudef
  set μ := C.wordProd w (single j 1) with hμ
  set ν := μ - single j 1 with hν
  have hL : derLU q (RootDatum.rootLattice C) j u ∈ Submodule.span k
      ((fun J => (J.map (E k q (RootDatum.rootLattice C))).prod) ''
        {J | (∀ l ∈ J, l ∈ X) ∧ wordRootSum J = ν}) := by
    have h := derLU_mem_gradedPart hq (fun x hx => (hker x).mpr hx) j hu hμu
    rw [LatticeDatum.rootLattice_root] at h
    exact mem_span_posWord_of_mem_gradedPart (derLU_mem_posSub j _) h hνX
  have hσZ : sigma k q _ (derRU q (RootDatum.rootLattice C) j u) ∈
      gradedPart k q (RootDatum.rootLattice C) ν := by
    have h := derRU_mem_gradedPart hq (fun x hx => (hker x).mpr hx) j hu hμu
    rw [LatticeDatum.rootLattice_root] at h
    exact sigma_mem_gradedPart h
  set Z := derRU q (RootDatum.rootLattice C) j u with hZdef
  set L := derLU q (RootDatum.rootLattice C) j u with hLdef
  set T := braidWord k q hC hq w with hT
  have hμν : μ = ν + single j 1 := (sub_add_cancel _ _).symm
  have hform : C.latticeForm ν ν + 2 * C.latticeForm (single j 1) ν = 0 := by
    have h := C.latticeForm_wordProd w (single j 1) (single j 1)
    rw [← hμ, hμν, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
      C.latticeForm_comm ν (single j 1)] at h
    linear_combination h
  set e := C.dHeight ν - C.latticeForm (single j 1) ν with hedef
  have he : 2 * e = C.latticeForm ν ν + 2 * C.dHeight ν := by
    rw [hedef]; linear_combination -hform
  have hSu : T.symm u = E k q (RootDatum.rootLattice C) j := by
    rw [AlgEquiv.symm_apply_eq, hudef, braidImageE_eq_braidWord hC hq]
  have hSF : chevalleyHom k q _ (T.symm (F k q (RootDatum.rootLattice C) j)) =
      (((-1) ^ height ν * q ^ C.dHeight ν : kˣ) : k) • sigma k q _ u := by
    rw [hT, braidWord_symm_apply_of_isLongestWordIn hσ hC hw, sigma_F,
      braidWord_F_eq_smul_chevalleyHom hC hq, ← hμ, ← braidImageE_eq_braidWord hC hq, ← hudef,
      map_smul, map_smul, sigma_chevalleyHom, ← AlgHom.comp_apply, chevalleyHom_comp_self,
      AlgHom.id_apply]
    have h1 : height μ - 1 = height ν := by
      rw [hν, map_sub, show height (single j (1 : ℤ)) = 1 by simp [height]]
    simp only [h1, hν, map_sub, C.dHeight_single, one_mul]
  have hSK : ∀ γ, T.symm (K k q (RootDatum.rootLattice C) γ) =
      K k q (RootDatum.rootLattice C) (C.wordProd w γ) := fun γ => by
    rw [AlgEquiv.symm_apply_eq, hT, braidWord_K, hw.wordProd_wordProd]
  have hσu := sigma_mem_posSub (k := k) (q := q) hu
  have hσL : derRU q (RootDatum.rootLattice C) j (sigma k q _ u) = sigma k q _ L := by
    have h := congrArg (sigma k q (RootDatum.rootLattice C)) (sigma_derRU hq hker j hσu)
    rwa [sigma_sigma, sigma_sigma, ← hLdef] at h
  have hσZ' : derLU q (RootDatum.rootLattice C) j (sigma k q _ u) = sigma k q _ Z :=
    (sigma_derRU hq hker j hu).symm
  set a := ((-1) ^ height ν * q ^ e : kˣ) with ha
  set c₀ := ((-1) ^ height ν * q ^ C.dHeight ν : kˣ) with hc₀
  have h := congrArg (fun x => chevalleyHom k q (RootDatum.rootLattice C) (T.symm x))
    (mul_F_sub hq hker j hu)
  simp only [map_sub, map_mul, map_smul, LatticeDatum.rootLattice_root, map_neg, hSu, hSF, hSK,
    chevalleyHom_E, chevalleyHom_K, neg_neg, mul_smul_comm, smul_mul_assoc, ← hμ] at h
  rw [chevalleyHom_braidWord_symm_of_mem_span hσ hC hadm hw hZ e he,
    chevalleyHom_braidWord_symm_of_mem_span hσ hC hadm hw hL e he, ← ha, ← smul_sub,
    show ∀ x y : Uq k q (RootDatum.rootLattice C), x - y = -(y - x) from fun x y =>
      (neg_sub y x).symm,
    mul_F_sub hq hker j hσu, hσL, hσZ', LatticeDatum.rootLattice_root, smul_neg, smul_comm,
    ← smul_neg] at h
  have h2 := smul_right_injective _ (Words.cst_ne_zero (k := k) (C := C) hq j) h
  have hc : ((c₀ : kˣ) : k) * ((q ^ C.latticeForm (-single j 1) ν : kˣ) : k) = (a : k) := by
    rw [← Units.val_mul, hc₀, ha, map_neg, AddMonoidHom.neg_apply, hedef, mul_assoc, ← zpow_add,
      sub_eq_add_neg]
  rw [K_mul_of_mem_gradedPart hσZ, C.latticeForm_comm ν, smul_sub, smul_smul, hc, neg_sub,
    smul_mul_assoc, mul_smul_comm, mul_assoc, K_mul_K,
    ← mul_assoc (K k q (RootDatum.rootLattice C) μ), K_mul_eq_conjK_mul, mul_assoc, K_mul_K,
    sub_eq_iff_eq_add, ← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc]
    at h2
  have hτj : τ j ∉ X := fun hX => hj ((hadm.apply_mem_iff j).mp hX)
  have hνj : ν j = 0 := hνX j hj
  have hτνj : ν.mapDomain τ j = 0 := by
    have h := mapDomain_apply τ.injective ν (τ j)
    rw [hadm.involutive] at h
    exact h.trans (hνX _ hτj)
  have hne₁ : single j (1 : ℤ) ≠ -single j 1 := fun h' => by
    have h'' := DFunLike.congr_fun h' j
    simp at h''
  have hne₂ : μ + ν.mapDomain τ ≠ -single j 1 := fun h' => by
    have h'' := DFunLike.congr_fun h' j
    simp [hμν, hνj, hτνj] at h''
  set τ' := diagramHom k q τ hadm.isFormAutomorphism.toIsDiagramAutomorphism
      hadm.isFormAutomorphism.d_apply
  set U := conjK q (RootDatum.rootLattice C) μ (τ' L) with hU
  have hUmem : U ∈ posSub q (RootDatum.rootLattice C) :=
    conjK_mem_posSub μ (diagramHom_mem_posSub hadm.isFormAutomorphism (derLU_mem_posSub j u))
  have hZ' : τ' Z ∈ posSub q (RootDatum.rootLattice C) :=
    diagramHom_mem_posSub hadm.isFormAutomorphism (derRU_mem_posSub j u)
  have hσZm : sigma k q _ Z ∈ posSub q (RootDatum.rootLattice C) :=
    sigma_mem_posSub (derRU_mem_posSub j u)
  have hσLm : sigma k q _ L ∈ posSub q (RootDatum.rootLattice C) :=
    sigma_mem_posSub (derLU_mem_posSub j u)
  by_cases hτν : ν.mapDomain τ = ν
  · rw [hτν] at h2 hne₂
    rw [show ν + -μ = -single j 1 by rw [hμν]; abel] at h2
    have key := eq_zero_of_mul_K_eq_add (x := (a : k) • sigma k q _ Z - (a : k) • τ' Z)
      (y₁ := -((a : k) • U)) (y₂ := (c₀ : k) • sigma k q _ L) (y₃ := 0)
      (sub_mem (Submodule.smul_mem _ _ hσZm) (Submodule.smul_mem _ _ hZ'))
      (neg_mem (Submodule.smul_mem _ _ hUmem)) (Submodule.smul_mem _ _ hσLm) (zero_mem _)
      hne₂ hne₁ hne₁
      (by rw [sub_mul, h2, neg_mul, zero_mul, add_zero]; abel)
    rw [← smul_sub, smul_eq_zero] at key
    exact sub_eq_zero.mp (key.resolve_left a.ne_zero)
  · have hne₃ : ν.mapDomain τ + -μ ≠ -single j 1 := fun h' => hτν <| by
      rw [hμν] at h'
      linear_combination (norm := abel) h'
    have key := eq_zero_of_mul_K_eq_add (x := (a : k) • sigma k q _ Z)
      (y₁ := (a : k) • τ' Z) (y₂ := -((a : k) • U)) (y₃ := (c₀ : k) • sigma k q _ L)
      (Submodule.smul_mem _ _ hσZm) (Submodule.smul_mem _ _ hZ')
      (neg_mem (Submodule.smul_mem _ _ hUmem)) (Submodule.smul_mem _ _ hσLm)
      hne₃ hne₂ hne₁
      (by rw [h2, neg_mul]; abel)
    have hZ0 : sigma k q _ Z = 0 := (smul_eq_zero.mp key).resolve_left a.ne_zero
    have hZ1 : Z = 0 := by rw [← sigma_sigma Z, hZ0, map_zero]
    rw [hZ0, hZ1, map_zero]

/-- **The symmetry of the root vectors**: `σ Z_j = Z_(τ j)`, for `Z_j = derR j (T_(w_X) E_j)` and
`j` outside `X`. -/
theorem sigma_derRU_braidImageE (hσ : σ' RatFunc.X = q) (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∉ X) :
    sigma k q _ (derRU q (RootDatum.rootLattice C) j (braidImageE k q C w j)) =
      derRU q (RootDatum.rootLattice C) (τ j) (braidImageE k q C w (τ j)) := by
  have hq := pow_ne_one_of_map_X hσ
  rw [sigma_derRU_braidImageE_eq_diagramHom hσ hC hadm hw hj,
    ← derRU_diagramHom hadm.isFormAutomorphism hq (eval_E_eq_zero_iff_mem_radical hC hq) j
      (braidImageE_mem_posSub_and_gradedPart hC hq (hw.isReducedWord_append_singleton hj)).1,
    diagramHom_braidImageE hadm.isFormAutomorphism hC hq,
    braidImageE_eq_of_isLongestWordIn hσ hC
      (hw.map hadm.isDiagramAutomorphism hadm.apply_mem_iff) hw (τ j)]

/-- `derL (τ i) Y_i = derR i (T_(w_X) E_i)` for `i` outside `X`. -/
theorem derLU_coidealBarRoot (hσ : σ' RatFunc.X = q) (hC : C.IsFiniteType)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {i : I} (hi : i ∉ X) :
    derLU q (RootDatum.rootLattice C) (τ i) (coidealBarRoot k q C τ w i) =
      derRU q (RootDatum.rootLattice C) i (braidImageE k q C w i) := by
  have hq := pow_ne_one_of_map_X hσ
  have hτi : τ i ∉ X := fun h => hi ((hadm.apply_mem_iff i).mp h)
  rw [coidealBarRoot, braidImageE_eq_of_isLongestWordIn hσ hC hw.reverse hw,
    ← sigma_derRU hq (eval_E_eq_zero_iff_mem_radical hC hq) (τ i)
      (braidImageE_mem_posSub_and_gradedPart hC hq (hw.isReducedWord_append_singleton hτi)).1,
    sigma_derRU_braidImageE hσ hC hadm hw hτi, hadm.involutive i]

end AdmissiblePair

end Uq

end QuantumGroup
