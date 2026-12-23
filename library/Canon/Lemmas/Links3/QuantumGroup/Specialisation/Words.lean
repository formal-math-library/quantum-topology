/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.QuantumGroup.Specialisation.Value
import Canon.Lemmas.QuantumGroup.HighestWeight.ReducedVerma
import Canon.Lemmas.QuantumGroup.GabberKac.Restrict

/-!
# The value of a combination of words at a parameter

A combination of words in the simple roots of which the coefficients are rational functions of `x`
has a value at `q` if the coefficients have values.  The form on words and the quantum Serre
relations, at a parameter that is a rational function of `x`, are compatible with the values.

## Main definitions and results

* `QuantumGroup.coeffGraph x q ι`: the pairs of a combination and its value.
* `QuantumGroup.form_mem_valueGraph`: the form on words.
* `QuantumGroup.wt_le_of_mem_valueGraph`: words that span a weight space modulo the Serre relations
  at the value of the parameter span it over the rational functions.
-/

noncomputable section

namespace QuantumGroup

open Finsupp Triangular

variable {F k : Type*} [Field F] [Field k] {x : Fˣ} {q : kˣ}

variable (x q) in
/-- The group of the pairs of a combination with rational functions as coefficients and of the
combination of the values. -/
def coeffGraph (ι : Type*) : AddSubgroup ((ι →₀ F) × (ι →₀ k)) where
  carrier := {z | ∀ i, (z.1 i, z.2 i) ∈ valueGraph x q}
  zero_mem' _ := zero_mem _
  add_mem' h h' i := add_mem (h i) (h' i)
  neg_mem' h i := neg_mem (h i)

/-- A single term with a rational function as coefficient, and its value. -/
theorem single_mem_coeffGraph {ι : Type*} (i : ι) {c : F × k} (hc : c ∈ valueGraph x q) :
    (single i c.1, single i c.2) ∈ coeffGraph x q ι := by
  classical
  intro j
  rw [single_apply, single_apply]
  split_ifs
  exacts [hc, zero_mem _]

/-- The value of a linear map on a combination with support in a finite set. -/
private theorem apply_eq_sum {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (f : (ι →₀ K) →ₗ[K] M) {y : ι →₀ K} {s : Finset ι} (hs : y.support ⊆ s) :
    f y = ∑ i ∈ s, y i • f (single i 1) := by
  conv_lhs => rw [← y.sum_single, y.sum_of_support_subset hs _ fun i _ => single_zero i, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← map_smul, smul_single, smul_eq_mul, mul_one]

/-- Two linear maps that are compatible on the basis are compatible. -/
theorem map_mem_of_mem_coeffGraph {ι M M' : Type*} [AddCommGroup M] [Module F M] [AddCommGroup M']
    [Module k M'] {N : AddSubgroup (M × M')}
    (hN : ∀ c ∈ valueGraph x q, ∀ z ∈ N, (c.1 • z.1, c.2 • z.2) ∈ N)
    (f : (ι →₀ F) →ₗ[F] M) (g : (ι →₀ k) →ₗ[k] M')
    (h : ∀ i, (f (single i 1), g (single i 1)) ∈ N) {z : (ι →₀ F) × (ι →₀ k)}
    (hz : z ∈ coeffGraph x q ι) : (f z.1, g z.2) ∈ N := by
  classical
  have h1 : (f z.1, g z.2) = ∑ i ∈ z.1.support ∪ z.2.support,
      (z.1 i • f (single i 1), z.2 i • g (single i 1)) := by
    rw [apply_eq_sum f (Finset.subset_union_left (s₂ := z.2.support)),
      apply_eq_sum g (Finset.subset_union_right (s₁ := z.1.support)), Prod.ext_iff, Prod.fst_sum,
      Prod.snd_sum]
    exact ⟨rfl, rfl⟩
  rw [h1]
  exact sum_mem fun i _ => hN _ (hz i) _ (h i)

/-! ### Words -/

section Words

variable {I : Type*} {C : CartanDatum I} {v : Fˣ} {p : kˣ}

/-- Multiples by functions and their values of the elements of the graph. -/
theorem smul_mem_coeffGraph {ι : Type*} {c : F × k} (hc : c ∈ valueGraph x q)
    {z : (ι →₀ F) × (ι →₀ k)} (hz : z ∈ coeffGraph x q ι) :
    (c.1 • z.1, c.2 • z.2) ∈ coeffGraph x q ι := fun i => mul_mem hc (hz i)

/-- Left multiplication by a letter is compatible with the evaluation of the coefficients. -/
theorem consL_mem_coeffGraph (j : I) {z : (List I →₀ F) × (List I →₀ k)}
    (hz : z ∈ coeffGraph x q (List I)) :
    (Words.consL j z.1, Words.consL j z.2) ∈ coeffGraph x q (List I) := by
  refine map_mem_of_mem_coeffGraph (N := coeffGraph x q (List I))
    (fun c hc z hz => smul_mem_coeffGraph hc hz) (Words.consL j) (Words.consL j) (fun w => ?_) hz
  rw [Words.consL_single, Words.consL_single]
  exact single_mem_coeffGraph _ (one_mem _)

variable (hvp : ∀ n : ℤ, (((v ^ n : Fˣ) : F), ((p ^ n : kˣ) : k)) ∈ valueGraph x q)
include hvp

/-- The skew derivations are compatible with the evaluation of the coefficients. -/
theorem derL_mem_coeffGraph [DecidableEq I] (i : I) {z : (List I →₀ F) × (List I →₀ k)}
    (hz : z ∈ coeffGraph x q (List I)) :
    (Words.derL v C i z.1, Words.derL p C i z.2) ∈ coeffGraph x q (List I) := by
  refine map_mem_of_mem_coeffGraph (N := coeffGraph x q (List I))
    (fun c hc z hz => smul_mem_coeffGraph hc hz) (Words.derL v C i) (Words.derL p C i)
    (fun w => ?_) hz
  rw [Words.derL_single, Words.derL_single, one_smul, one_smul]
  induction w with
  | nil => exact zero_mem _
  | cons j w ih =>
    have h := smul_mem_coeffGraph (hvp (C.pairing i j)) (consL_mem_coeffGraph j ih)
    rw [Words.derLWord, Words.derLWord, ← Prod.mk_add_mk]
    refine add_mem ?_ h
    split_ifs
    exacts [single_mem_coeffGraph w (one_mem _), zero_mem _]

/-- The constants of the form are compatible with the evaluation. -/
theorem cst_mem_valueGraph (hx : Transcendental ℤ (x : F)) {i : I} (hi : Words.cst p C i ≠ 0) :
    (Words.cst v C i, Words.cst p C i) ∈ valueGraph x q := by
  have h := sub_mem (hvp (C.d i)) (hvp (-(C.d i : ℤ)))
  rw [zpow_natCast, zpow_natCast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at h
  exact inv_mem_valueGraph hx h (inv_eq_zero.not.1 hi)

/-- The form on words is compatible with the evaluation of the coefficients. -/
theorem form_mem_valueGraph [DecidableEq I] (hx : Transcendental ℤ (x : F))
    (hp : ∀ i, Words.cst p C i ≠ 0) {z z' : (List I →₀ F) × (List I →₀ k)}
    (hz : z ∈ coeffGraph x q (List I)) (hz' : z' ∈ coeffGraph x q (List I)) :
    (Words.form v C z.1 z'.1, Words.form p C z.2 z'.2) ∈ valueGraph x q := by
  refine map_mem_of_mem_coeffGraph (N := (valueGraph x q).toAddSubgroup)
    (fun c hc z hz => mul_mem hc hz) ((Words.form v C).flip z'.1) ((Words.form p C).flip z'.2)
    (fun w => ?_) hz
  rw [LinearMap.flip_apply, LinearMap.flip_apply]
  induction w generalizing z' with
  | nil =>
    rw [Words.form_nil, Words.form_nil, one_mul, one_mul]
    exact hz' []
  | cons i w ih =>
    rw [← Words.consL_single, ← Words.consL_single, Words.form_consL, Words.form_consL]
    exact mul_mem (cst_mem_valueGraph hvp hx (hp i)) (ih (derL_mem_coeffGraph hvp i hz'))

/-! ### The Serre relations -/

omit hvp in
/-- Iterated twisted commutators of operators that are compatible with the evaluation. -/
private theorem twAd_mem_coeffGraph {ι : Type*} {f f' : Module.End F (ι →₀ F)}
    {g g' : Module.End k (ι →₀ k)}
    (hf : ∀ z ∈ coeffGraph x q ι, (f z.1, g z.2) ∈ coeffGraph x q ι)
    (hf' : ∀ z ∈ coeffGraph x q ι, (f' z.1, g' z.2) ∈ coeffGraph x q ι) {c d : F × k}
    (hc : c ∈ valueGraph x q) (hd : d ∈ valueGraph x q) (m : ℕ) {z : (ι →₀ F) × (ι →₀ k)}
    (hz : z ∈ coeffGraph x q ι) :
    (twAd f (serreTwists c.1 d.1 m) f' z.1, twAd g (serreTwists c.2 d.2 m) g' z.2) ∈
      coeffGraph x q ι := by
  induction m generalizing z with
  | zero => exact hf' z hz
  | succ m ih =>
    have h := smul_mem_coeffGraph (mul_mem hc (pow_mem hd m)) (ih (hf z hz))
    simp only [serreTwists_succ, twAd_cons, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply, ← Prod.mk_sub_mk]
    exact sub_mem (hf _ (ih hz)) h

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)

/-- The Serre submodule is spanned by values of elements of the generic one. -/
theorem serreSub_le_span : serreSub (Uq.serreDatum k p R) k ≤ Submodule.span k
    {y | ∃ z ∈ coeffGraph x q (List I), z.1 ∈ serreSub (Uq.serreDatum F v R) F ∧ z.2 = y} := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, j, hij, w, y, rfl⟩
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add y y' hy hy' => rw [map_add, map_add]; exact add_mem hy hy'
  | single u c =>
    have hf : ∀ l, ∀ z ∈ coeffGraph x q (List I), (fOp F F l z.1, fOp k k l z.2) ∈
        coeffGraph x q (List I) := fun l z hz => consL_mem_coeffGraph l hz
    have h := twAd_mem_coeffGraph (hf i) (hf j) (hvp (R.pairing j (R.root i)))
      (hvp (R.pairing i (R.root i))) (C.serreExp i j) (single_mem_coeffGraph u (one_mem _))
    have hw : ∀ w : List I, ∀ z ∈ coeffGraph x q (List I),
        ((w.map (fOp F F)).prod z.1, (w.map (fOp k k)).prod z.2) ∈ coeffGraph x q (List I) := by
      intro w
      induction w with
      | nil => exact fun z hz => hz
      | cons l w ih => exact fun z hz => hf l _ (ih z hz)
    rw [← mul_one c, ← smul_eq_mul, ← smul_single, map_smul, map_smul]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span ⟨_, hw w _ h, serreSub_gen_mem _ hij w _, rfl⟩)

/-- The coefficients of the words of weight `ν`. -/
private def coords (K : Type*) [Field K] (ν : Multiset I) :
    (List I →₀ K) →ₗ[K] {w : List I // (w : Multiset I) = ν} → K :=
  LinearMap.pi fun w => lapply w.1

omit hvp in
/-- The component of weight `ν` of a combination of words is given by the coefficients. -/
private theorem comp_eq {K : Type*} [Field K] {ν : Multiset I}
    [Fintype {w : List I // (w : Multiset I) = ν}] (y : List I →₀ K) :
    Words.comp ν y = Fintype.linearCombination K
      (fun w : {w : List I // (w : Multiset I) = ν} => single w.1 (1 : K)) (coords K ν y) := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | single u c =>
    rw [Words.comp_single, Fintype.linearCombination_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨u, h⟩ (fun w _ hw => ?_) (fun h' => absurd (Finset.mem_univ _) h')]
      · simp [coords]
      · have h' : u ≠ w := fun h' => hw (Subtype.ext h'.symm)
        simp [coords, h']
    · refine (Finset.sum_eq_zero fun w _ => ?_).symm
      have h' : u ≠ w := fun h' => h (h'.symm ▸ w.2)
      simp [coords, h']

/-- Words that span a weight space modulo the Serre relations at `q` span it generically. -/
theorem wt_le_of_mem_valueGraph (hx : Transcendental ℤ (x : F)) {ι : Type*} {s : ι → List I}
    {ν : Multiset I} (hs : ∀ i, (s i : Multiset I) = ν)
    (h : Words.wt k ν ≤ Submodule.span k (Set.range fun i => single (s i) 1) ⊔
      serreSub (Uq.serreDatum k p R) k) :
    Words.wt F ν ≤ Submodule.span F (Set.range fun i => single (s i) 1) ⊔
      serreSub (Uq.serreDatum F v R) F := by
  classical
  have : Finite {w : List I // (w : Multiset I) = ν} := (Words.finite_words ν).to_subtype
  cases nonempty_fintype {w : List I // (w : Multiset I) = ν}
  let u : ι ⊕ {z : (List I →₀ F) × (List I →₀ k) //
      z ∈ coeffGraph x q (List I) ∧ z.1 ∈ serreSub (Uq.serreDatum F v R) F} →
      (List I →₀ F) × (List I →₀ k) := Sum.elim (fun i => (single (s i) 1, single (s i) 1)) (↑)
  have hu : ∀ j, u j ∈ coeffGraph x q (List I) := by
    rintro (i | z)
    exacts [single_mem_coeffGraph _ (one_mem _), z.2.1]
  have hv : Submodule.span k (Set.range fun j => coords k ν (u j).2) = ⊤ := by
    have hle : Submodule.span k (Set.range fun i => single (s i) (1 : k)) ⊔
        serreSub (Uq.serreDatum k p R) k ≤
          (Submodule.span k (Set.range fun j => coords k ν (u j).2)).comap (coords k ν) := by
      refine sup_le (Submodule.span_le.2 ?_)
        ((serreSub_le_span hvp R).trans (Submodule.span_le.2 ?_))
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
      · rintro _ ⟨z, hz, hz', rfl⟩
        exact Submodule.subset_span ⟨Sum.inr ⟨z, hz, hz'⟩, rfl⟩
    refine top_le_iff.1 fun f _ => ?_
    have hf : coords k ν (Fintype.linearCombination k (fun w => single w.1 (1 : k)) f) = f := by
      funext w
      simp [coords, Fintype.linearCombination_apply, single_apply, ← Subtype.ext_iff]
    rw [← hf]
    refine hle (h ?_)
    rw [Fintype.linearCombination_apply]
    exact sum_mem fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, w.2, rfl⟩)
  have h1 : Submodule.span F (Set.range fun j => coords F ν (u j).1) = ⊤ :=
    span_eq_top_of_mem_valueGraph (u := fun j => coords F ν (u j).1)
      (v := fun j => coords k ν (u j).2) hx (fun j w => hu j w.1) hv
  intro y hy
  rw [← Words.comp_of_mem_wt hy, comp_eq]
  have hle : Submodule.span F (Set.range fun j => coords F ν (u j).1) ≤
      (Submodule.span F (Set.range fun i => single (s i) (1 : F)) ⊔
        serreSub (Uq.serreDatum F v R) F).comap
          (Fintype.linearCombination F fun w => single w.1 (1 : F)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← comp_eq]
    rcases j with i | z
    · refine Submodule.mem_sup_left (Submodule.subset_span ⟨i, ?_⟩)
      exact (Words.comp_of_mem_wt (hs i ▸ Words.single_mem_wt (s i) 1)).symm
    · exact Submodule.mem_sup_right (Words.comp_mem_serreSub _ ν z.2.2)
  exact hle (h1 ▸ Submodule.mem_top)

end Words

end QuantumGroup
