import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Degree
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Growth
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Parameters
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Finsupp.Lex
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The parameters generate a polynomial algebra

The monomials in the parameters times finitely many basis members span the algebra without
raising degrees. Standard elements grow with exponent the dimension, which is the number of
parameters, so no polynomial in the parameters has lower degree than its weighted degree.

## Main results

* `Canon.StandardFaces.Data.deg_aeval_eq`
-/

noncomputable section

open Finset MvPolynomial

namespace Canon.StandardFaces.Data

variable {ι : Type*} [Finite ι] {S : Shape ι} {k A : Type*} [Field k]

section Growth

variable [Ring A] [Algebra k A] (D : Data S k A)

/-- The elements of bounded degree are not spanned by sets of growth exponent below the
dimension. -/
theorem not_spanned_few (C : ℕ) : ¬∀ M, ∃ T : Finset A,
    T.card * (M + 1) ≤ C * (M + 1) ^ S.dim ∧ D.le M ≤ Submodule.span k T := by
  classical
  intro h
  obtain ⟨F, hF, hd⟩ := S.exists_rank_eq_dim
  set e := S.weight (∑ g ∈ F, g)
  set N := C * (e + 1) ^ S.dim + 1 with hN
  obtain ⟨r, hr, hinj⟩ := Shape.exists_residues F N
  obtain ⟨T, hT, hspan⟩ := h ((N - 1) * (e + 1))
  have hrw : ∀ a, S.weight (r a) ≤ (N - 1) * (e + 1) := fun a =>
    (Shape.weight_mono S (hr a).2).trans
      (by rw [map_nsmul, smul_eq_mul]; exact Nat.mul_le_mul_left _ (Nat.le_succ e))
  let g : (Fin (Shape.rank F) → Fin N) → S.L := fun a => ⟨r a, hF.mem (hr a).1⟩
  have hg : Function.Injective g := fun a b hab =>
    hinj a b 0 (zero_mem _) 0 (zero_mem _) (by simpa [g] using hab)
  have hcard : N ^ S.dim ≤ T.card := by
    have hmem : ∀ a, D.basis (g a) ∈ Submodule.span k (T : Set A) := fun a =>
      hspan (Submodule.subset_span ⟨g a, hrw a, rfl⟩)
    have hli : LinearIndependent k fun a => (⟨_, hmem a⟩ : Submodule.span k (T : Set A)) :=
      LinearIndependent.of_comp (Submodule.subtype _) (D.basis.linearIndependent.comp g hg)
    have := hli.fintype_card_le_finrank.trans (finrank_span_finset_le_card T)
    simpa [hd] using this
  have hpos : 0 < (N : ℕ) ^ S.dim := pow_pos (by omega) _
  have h1 : N ^ S.dim * N ≤ N ^ S.dim * (C * (e + 1) ^ S.dim) :=
    calc N ^ S.dim * N ≤ T.card * ((N - 1) * (e + 1) + 1) := Nat.mul_le_mul hcard (by
          have := Nat.le_mul_of_pos_right (N - 1) (show 0 < e + 1 by omega)
          omega)
      _ ≤ C * ((N - 1) * (e + 1) + 1) ^ S.dim := hT
      _ ≤ C * (N * (e + 1)) ^ S.dim := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
          obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
          rw [hN', Nat.add_sub_cancel, Nat.succ_mul]
          omega) _)
      _ = _ := by rw [mul_pow]; ring
  exact absurd (Nat.le_of_mul_le_mul_left h1 hpos) (by omega)

end Growth

/-- The weighted degree of a product of non-zero polynomials over a field is at least the sum. -/
lemma weightedTotalDegree_add_le_mul {n : ℕ} (dy : Fin n → ℕ) {p q : MvPolynomial (Fin n) k}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    weightedTotalDegree dy p + weightedTotalDegree dy q ≤ weightedTotalDegree dy (p * q) := by
  classical
  have top : ∀ f : MvPolynomial (Fin n) k, f ≠ 0 → ∃ α, coeff α f ≠ 0 ∧
      Finsupp.weight dy α = weightedTotalDegree dy f ∧ ∀ β, coeff β f ≠ 0 →
        weightedTotalDegree dy f ≤ Finsupp.weight dy β → toLex β ≤ toLex α := fun f hf => by
    obtain ⟨β, hβ, hβN⟩ := exists_mem_eq_sup f.support (support_nonempty.2 hf)
      fun s => Finsupp.weight dy s
    obtain ⟨α, hα, hmax⟩ := (f.support.filter fun α =>
      Finsupp.weight dy α = weightedTotalDegree dy f).exists_max_image toLex
        ⟨β, mem_filter.2 ⟨hβ, hβN.symm⟩⟩
    exact ⟨α, mem_support_iff.1 (mem_filter.1 hα).1, (mem_filter.1 hα).2, fun β hβ h =>
      hmax β (mem_filter.2 ⟨mem_support_iff.2 hβ,
        le_antisymm (le_weightedTotalDegree dy (mem_support_iff.2 hβ)) h⟩)⟩
  obtain ⟨α, hα, hαN, hαmax⟩ := top p hp
  obtain ⟨β, hβ, hβN, hβmax⟩ := top q hq
  rw [← hαN, ← hβN, ← map_add]
  refine le_weightedTotalDegree dy (mem_support_iff.2 ?_)
  rw [coeff_mul, sum_eq_single (α, β) _ fun h => absurd (HasAntidiagonal.mem_antidiagonal.2 rfl) h]
  · exact mul_ne_zero hα hβ
  rintro ⟨a, b⟩ hab hne
  by_contra h
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 h
  rw [HasAntidiagonal.mem_antidiagonal] at hab
  dsimp only at ha hb hab
  have hw : Finsupp.weight dy a + Finsupp.weight dy b =
      weightedTotalDegree dy p + weightedTotalDegree dy q := by
    rw [← map_add, hab, map_add, hαN, hβN]
  have := le_weightedTotalDegree dy (mem_support_iff.2 ha)
  have := le_weightedTotalDegree dy (mem_support_iff.2 hb)
  obtain ⟨e1, e2⟩ := (add_eq_add_iff_eq_and_eq (hαmax a ha (by omega)) (hβmax b hb (by omega))).1
    (congrArg toLex hab)
  exact hne (Prod.ext (toLex.injective e1) (toLex.injective e2))

variable [CommRing A] [Algebra k A] (D : Data S k A) {n : ℕ}

/-- Monomials times small members of weight at most `M`, avoiding the multiples of those in
`bad`. -/
def monomialSpan (y : Fin n → A) (dy : Fin n → ℕ) (W : ℕ) (bad : Set (Fin n →₀ ℕ)) (M : ℕ) :
    Submodule k A :=
  Submodule.span k {x | ∃ α, ∃ q : S.L, α ∉ bad ∧ S.weight q < W ∧
    Finsupp.weight dy α + S.weight q ≤ M ∧ x = aeval y (monomial α (1 : k)) * D.basis q}

variable (y : Fin n → A) (dy : Fin n → ℕ)

omit [Finite ι] in
/-- The spans grow with the bound. -/
lemma monomialSpan_mono (W : ℕ) (bad : Set (Fin n →₀ ℕ)) {M M' : ℕ} (h : M ≤ M') :
    D.monomialSpan y dy W bad M ≤ D.monomialSpan y dy W bad M' :=
  Submodule.span_mono fun _ ⟨α, q, h1, h2, h3, h4⟩ => ⟨α, q, h1, h2, h3.trans h, h4⟩

variable {y dy}

/-- The degree of a monomial in the parameters is at most its weight. -/
lemma deg_aeval_monomial_le (hy : ∀ i, D.deg (y i) ≤ dy i) (α : Fin n →₀ ℕ) :
    D.deg (aeval y (monomial α (1 : k))) ≤ ((Finsupp.weight dy α : ℕ) : WithBot ℕ) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [D.deg_one]
  | add f g hf hg =>
    rw [← one_mul (1 : k), ← monomial_mul, map_mul, map_add, Nat.cast_add]
    exact (D.deg_mul_le _ _).trans (add_le_add hf hg)
  | single i e =>
    rw [← X_pow_eq_monomial, map_pow, aeval_X, D.deg_pow, Finsupp.weight_single]
    refine (nsmul_le_nsmul_right (hy i) e).trans_eq ?_
    simp

/-- A monomial times a member of degree at most `m`. -/
lemma monomial_mul_mem_le (hy : ∀ i, D.deg (y i) ≤ dy i) (α : Fin n →₀ ℕ) {x : A} {m : ℕ}
    (hx : D.deg x ≤ m) : aeval y (monomial α (1 : k)) * x ∈ D.le (Finsupp.weight dy α + m) := by
  rw [D.mem_le_iff, Nat.cast_add]
  exact (D.deg_mul_le _ _).trans (add_le_add (D.deg_aeval_monomial_le hy α) hx)

/-- The degree of a polynomial in the parameters is at most its weighted degree. -/
lemma deg_aeval_le (hy : ∀ i, D.deg (y i) ≤ dy i) (p : MvPolynomial (Fin n) k) {N : ℕ}
    (hp : ∀ α ∈ p.support, Finsupp.weight dy α ≤ N) : D.deg (aeval y p) ≤ N := by
  rw [← D.mem_le_iff, p.as_sum, map_sum]
  refine sum_mem fun α hα => ?_
  rw [show monomial α (coeff α p) = coeff α p • monomial α (1 : k) by simp [smul_monomial],
    map_smul]
  exact Submodule.smul_mem _ _ (D.mem_le_iff.2
    ((D.deg_aeval_monomial_le hy α).trans (by exact_mod_cast hp α hα)))

omit [Finite ι] in
/-- **Generation without raising degrees.** Monomials times small members span. -/
theorem le_le_monomialSpan (hdy : ∀ i, 0 < dy i) {W : ℕ}
    (hreach : ∀ s : S.L, W ≤ S.weight s → D.basis s ∈ D.reach y dy (S.weight s)) (M : ℕ) :
    D.le M ≤ D.monomialSpan y dy W ∅ M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  refine Submodule.span_le.2 ?_
  rintro _ ⟨s, hs, rfl⟩
  rcases lt_or_ge (S.weight s) W with hW | hW
  · exact Submodule.subset_span ⟨0, s, id, hW, by simpa using hs, by simp⟩
  refine (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) :
    D.reach y dy (S.weight s) ≤ _) (hreach s hW)
  · rintro _ ⟨t, ht, rfl⟩
    exact D.monomialSpan_mono y dy W ∅ (ht.le.trans hs)
      (ih _ (ht.trans_le hs) (D.mem_le_iff.2 (D.deg_basis t).le))
  · rintro _ ⟨i, q, hiq, rfl⟩
    have hlt : S.weight q < M := by
      have := hdy i
      have : S.weight s ≤ M := hs
      omega
    have h1 : D.monomialSpan y dy W ∅ (S.weight q) ≤
        (D.monomialSpan y dy W ∅ M).comap (LinearMap.mulLeft k (y i)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨α, r, -, hrW, hα, rfl⟩
      refine Submodule.subset_span ⟨Finsupp.single i 1 + α, r, id, hrW, ?_, ?_⟩
      · rw [map_add, Finsupp.weight_single, one_smul]
        have : S.weight s ≤ M := hs
        omega
      · rw [LinearMap.mulLeft_apply, monomial_single_add, pow_one, map_mul, aeval_X, mul_assoc]
    exact h1 (ih _ hlt (D.mem_le_iff.2 (D.deg_basis q).le))

/-- A polynomial whose degree drops lets all monomials be rewritten by those that avoid the
multiples of its largest monomial. -/
theorem le_le_monomialSpan_of_deg_lt (hdy : ∀ i, 0 < dy i) (hy : ∀ i, D.deg (y i) ≤ dy i)
    {W : ℕ} (hreach : ∀ s : S.L, W ≤ S.weight s → D.basis s ∈ D.reach y dy (S.weight s))
    {p : MvPolynomial (Fin n) k} {N : ℕ} (hp : ∀ α ∈ p.support, Finsupp.weight dy α ≤ N)
    {α₀ : Fin n →₀ ℕ} (h0 : coeff α₀ p ≠ 0) (hN : Finsupp.weight dy α₀ = N)
    (hmax : ∀ α ∈ p.support, Finsupp.weight dy α = N → toLex α ≤ toLex α₀)
    (hdrop : D.deg (aeval y p) < N) (M : ℕ) :
    D.le M ≤ D.monomialSpan y dy W {α | α₀ ≤ α} M := by
  classical
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  refine (D.le_le_monomialSpan hdy hreach M).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨α, q, -, hqW, hαq, rfl⟩
  -- by induction on the lexicographic place of the monomial
  suffices ∀ (a : Lex (Fin n →₀ ℕ)) (q : S.L), S.weight q < W →
      Finsupp.weight dy (ofLex a) + S.weight q ≤ M →
      aeval y (monomial (ofLex a) (1 : k)) * D.basis q ∈ D.monomialSpan y dy W {α | α₀ ≤ α} M from
    this (toLex α) q hqW hαq
  clear hqW hαq q α
  intro a
  induction a using WellFoundedLT.induction with
  | _ a iha =>
  intro q hqW hαq
  rcases (Nat.lt_or_eq_of_le hαq) with hlt | heq
  · exact D.monomialSpan_mono y dy W _ hlt.le (ihM _ hlt
      (D.monomial_mul_mem_le hy _ (D.deg_basis q).le))
  by_cases hbad : α₀ ≤ ofLex a
  swap
  · exact Submodule.subset_span ⟨ofLex a, q, hbad, hqW, hαq, rfl⟩
  obtain ⟨γ, hγ⟩ := exists_add_of_le hbad
  set T := D.monomialSpan y dy W {α | α₀ ≤ α} M
  have hw : N + Finsupp.weight dy γ + S.weight q = M := by
    rw [← heq, hγ, map_add, hN]
  have hexp : aeval y p * (aeval y (monomial γ (1 : k)) * D.basis q) =
      ∑ β ∈ p.support, coeff β p • (aeval y (monomial (β + γ) (1 : k)) * D.basis q) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, ← map_mul, monomial_mul, mul_one, ← smul_mul_assoc, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]
  have hlhs : aeval y p * (aeval y (monomial γ (1 : k)) * D.basis q) ∈ T := by
    rcases eq_or_ne (aeval y p) 0 with e | e
    · simp [e]
    obtain ⟨m, hm⟩ := SpectralDegree.exists_eq_cast fun h => e (D.deg_eq_bot.1 h)
    rw [hm, Nat.cast_lt] at hdrop
    refine D.monomialSpan_mono y dy W _ (M := m + (Finsupp.weight dy γ + S.weight q))
      (by omega) (ihM _ (by omega) ?_)
    rw [D.mem_le_iff, Nat.cast_add]
    exact (D.deg_mul_le _ _).trans (add_le_add hm.le
      (D.mem_le_iff.1 (D.monomial_mul_mem_le hy γ (D.deg_basis q).le)))
  rw [hexp, ← add_sum_erase _ _ (mem_support_iff.2 h0)] at hlhs
  have hrest : ∀ β ∈ p.support.erase α₀,
      coeff β p • (aeval y (monomial (β + γ) (1 : k)) * D.basis q) ∈ T := by
    intro β hβ
    obtain ⟨hne, hβ⟩ := mem_erase.1 hβ
    refine Submodule.smul_mem _ _ ?_
    rcases (hp β hβ).lt_or_eq with hlt | hβN
    · refine D.monomialSpan_mono y dy W _
        (M := Finsupp.weight dy (β + γ) + S.weight q) ?_ (ihM _ ?_
          (D.monomial_mul_mem_le hy _ (D.deg_basis q).le)) <;>
      · rw [map_add]; omega
    · refine iha (toLex (β + γ)) ?_ q hqW ?_
      · rw [← toLex_ofLex a, hγ, toLex_add, toLex_add]
        exact add_lt_add_left (lt_of_le_of_ne (hmax β hβ hβN) fun h => hne (toLex.injective h)) _
      · rw [ofLex_toLex, map_add]; omega
  have h1 := sub_mem hlhs (sum_mem hrest)
  rw [add_sub_cancel_right, Submodule.smul_mem_iff _ h0, ← hγ] at h1
  exact h1

omit [Finite ι] in
/-- Bounded monomials times small members span few elements. -/
theorem exists_finset_span_le (hdy : ∀ i, 0 < dy i) (W : ℕ) (α₀ : Fin n →₀ ℕ) :
    ∃ C : ℕ, ∀ M, ∃ T : Finset A, T.card * (M + 1) ≤ C * (M + 1) ^ n ∧
      D.monomialSpan y dy W {α | α₀ ≤ α} M ≤ Submodule.span k T := by
  classical
  have hfin : {q : S.L | S.weight q < W}.Finite :=
    ((S.finite_weight_le W).preimage Subtype.val_injective.injOn).subset
      fun q hq => ⟨S.subset_closure q.2, le_of_lt hq⟩
  set Q := hfin.toFinset
  refine ⟨(∑ i, α₀ i) * Q.card, fun M => ?_⟩
  -- exponents below `α₀` in one coordinate and at most `M` in the others
  let box : Fin n → Finset (Fin n → ℕ) := fun i =>
    Fintype.piFinset (Function.update (fun _ => range (M + 1)) i (range (α₀ i)))
  have hbox : ∀ i, (box i).card * (M + 1) = α₀ i * (M + 1) ^ n := fun i => by
    have hn : n = (univ \ ({i} : Finset (Fin n))).card + 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_singleton, Fintype.card_fin]
      have := i.isLt
      omega
    rw [Fintype.card_piFinset, prod_congr rfl fun j _ =>
      Function.apply_update (fun _ t => Finset.card t) _ i _ j, prod_update_of_mem (mem_univ i)]
    simp only [card_range, prod_const]
    rw [mul_assoc, ← pow_succ, ← hn]
  refine ⟨((univ.biUnion box) ×ˢ Q).image fun x =>
    aeval y (monomial (Finsupp.equivFunOnFinite.symm x.1) (1 : k)) * D.basis x.2, ?_, ?_⟩
  · refine le_trans (Nat.mul_le_mul_right _ (card_image_le.trans_eq (card_product _ _))) ?_
    rw [mul_right_comm]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)) ?_
    rw [sum_mul, sum_congr rfl fun i _ => hbox i, ← sum_mul]
    exact le_of_eq (by ring)
  refine Submodule.span_mono ?_
  rintro _ ⟨α, q, hα, hqW, hM, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, α i < α₀ i := by
    by_contra! hc
    exact hα fun i => hc i
  refine mem_coe.2 (mem_image.2 ⟨(⇑α, q), mem_product.2 ⟨mem_biUnion.2 ⟨i, mem_univ _,
    Fintype.mem_piFinset.2 fun j => ?_⟩, hfin.mem_toFinset.2 hqW⟩, by simp⟩)
  rcases eq_or_ne j i with rfl | hji
  · simpa using hi
  · rw [Function.update_of_ne hji, mem_range]
    have := Finsupp.le_weight dy (hdy j).ne' α
    show α j < M + 1
    omega

/-- **No polynomial in `dim` parameters loses degree.** -/
theorem deg_aeval_eq (hn : n = S.dim) (hdy : ∀ i, 0 < dy i) (hy : ∀ i, D.deg (y i) ≤ dy i)
    {W : ℕ} (hreach : ∀ s : S.L, W ≤ S.weight s → D.basis s ∈ D.reach y dy (S.weight s))
    (p : MvPolynomial (Fin n) k) : D.deg (aeval y p) = weightedTotalDegree' dy p := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [map_zero, weightedTotalDegree'_zero, D.deg_eq_bot]
  rw [weightedTotalDegree_coe _ _ hp0]
  set N := weightedTotalDegree dy p
  refine le_antisymm (D.deg_aeval_le hy p fun α hα => le_weightedTotalDegree dy hα) ?_
  by_contra hlt
  obtain ⟨β, hβ, hβN⟩ := exists_mem_eq_sup p.support (support_nonempty.2 hp0)
    fun s => Finsupp.weight dy s
  obtain ⟨α₀, hα₀, hmax⟩ := (p.support.filter fun α => Finsupp.weight dy α = N).exists_max_image
    toLex ⟨β, mem_filter.2 ⟨hβ, hβN.symm⟩⟩
  obtain ⟨C, hC⟩ := D.exists_finset_span_le (y := y) hdy W α₀
  refine D.not_spanned_few C fun M => ?_
  obtain ⟨T, hT, hspan⟩ := hC M
  refine ⟨T, hn ▸ hT, le_trans ?_ hspan⟩
  exact D.le_le_monomialSpan_of_deg_lt hdy hy hreach (fun α hα => le_weightedTotalDegree dy hα)
    (mem_support_iff.1 (mem_filter.1 hα₀).1) (mem_filter.1 hα₀).2
    (fun α hα h => hmax α (mem_filter.2 ⟨hα, h⟩)) (not_le.1 hlt) M

end Canon.StandardFaces.Data
