/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.QuantumGroup.Specialisation.Words
import Canon.Lemmas.QuantumGroup.Reducibility.Casimir

/-!
# Dual families with a value at a parameter

Over the rational functions the form on words has dual families in every weight, modulo its radical.
They can be chosen with coefficients that have values at a given parameter `q`, such that the values
are dual families at `q`, if `q` is not a root of unity.

## Main results

* `QuantumGroup.isDualPair_of_gram`: dual families from an inverse of the matrix of the form.
* `QuantumGroup.exists_isDualPair_of_mem_valueGraph`: dual families with a value.
-/

noncomputable section

namespace QuantumGroup

open Finsupp Triangular

section Gram

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K] {u : Kˣ}

/-- Words that span a weight space modulo the radical of the form, with an inverse `H` of the matrix
of the form on them, are one half of a dual pair. -/
theorem isDualPair_of_gram {ν : Multiset I} {n : ℕ} {s : Fin n → List I}
    (hs : ∀ i, (s i : Multiset I) = ν)
    (hspan : Words.wt K ν ≤ Submodule.span K (Set.range fun i => single (s i) 1) ⊔
      Words.radical u C) {H : Matrix (Fin n) (Fin n) K}
    (hH : H * Matrix.of (fun i j => Words.form u C (single (s i) 1) (single (s j) 1)) = 1) :
    Words.IsDualPair u C ν (fun i => single (s i) 1) fun i => ∑ j, H i j • single (s j) 1 := by
  set G : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => Words.form u C (single (s i) 1) (single (s j) 1) with hG
  have hmem (i : Fin n) : single (s i) (1 : K) ∈ Words.wt K ν := hs i ▸ Words.single_mem_wt (s i) 1
  have hGt : G.transpose = G := Matrix.ext fun i j => Words.form_symm u C _ _
  have hH' : H.transpose * G = 1 := by
    rw [mul_eq_one_comm, ← hGt, ← Matrix.transpose_mul, hH, Matrix.transpose_one]
  -- the coefficients of an element modulo the radical
  have key : ∀ y ∈ Words.wt K ν, ∃ c : Fin n → K, y - ∑ i, c i • single (s i) 1 ∈
      Words.radical u C ∧ ∀ i, Words.form u C (single (s i) 1) y = (G.mulVec c) i := by
    intro y hy
    obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.1 (hspan hy)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 ha
    refine ⟨c, by rwa [add_sub_cancel_left], fun i => ?_⟩
    rw [map_add, Words.form_symm u C _ r, (Words.mem_radical u C).1 hr, add_zero, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  refine ⟨hmem, fun i => sum_mem fun j _ => Submodule.smul_mem _ _ (hmem j), fun y hy => ?_,
    fun y hy => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := key y hy
    convert hc using 4 with i
    calc Words.form u C y (∑ j, H i j • single (s j) 1) = (H.mulVec (G.mulVec c)) i := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [map_smul, smul_eq_mul, Words.form_symm, hc']
      _ = c i := by rw [Matrix.mulVec_mulVec, hH, Matrix.one_mulVec]
  · obtain ⟨c, hc, hc'⟩ := key y hy
    convert hc using 2
    simp_rw [hc', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    calc ∑ i, (G.mulVec c) i * H i j = (H.transpose.mulVec (G.mulVec c)) j :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = c j := by rw [Matrix.mulVec_mulVec, hH', Matrix.one_mulVec]

end Gram

section Exists

variable {I : Type*} [DecidableEq I] (C : CartanDatum I) {F k : Type*} [Field F] [Field k]
  {x v : Fˣ} {q p : kˣ}

/-- Words that are a basis of a weight space modulo the radical of the form. -/
private theorem exists_words (ν : Multiset I) : ∃ (n : ℕ) (s : Fin n → List I),
    (∀ i, (s i : Multiset I) = ν) ∧
    Words.wt k ν ≤ Submodule.span k (Set.range fun i => single (s i) 1) ⊔ Words.radical p C ∧
    ∀ c : Fin n → k, ∑ i, c i • single (s i) (1 : k) ∈ Words.radical p C → c = 0 := by
  have : Finite {w : List I // (w : Multiset I) = ν} := (Words.finite_words ν).to_subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k
    fun w : {w : List I // (w : Multiset I) = ν} => (Words.radical p C).mkQ (single w.1 1)
  have := Finite.of_injective a ha
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨n, fun i => a (e.symm i), fun i => (a (e.symm i)).2, ?_, fun c hc => ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have h := Submodule.subset_span (R := k) (Set.mem_range_self (f := fun w :
      {w : List I // (w : Multiset I) = ν} => (Words.radical p C).mkQ (single w.1 1)) ⟨w, hw⟩)
    rw [← hspan, ← e.symm.surjective.range_comp] at h
    change _ ∈ Submodule.span k (Set.range ((Words.radical p C).mkQ ∘
      fun i => single (a (e.symm i)).1 1)) at h
    rw [Set.range_comp, Submodule.span_image] at h
    exact sup_comm (Words.radical p C) _ ▸ (Submodule.comap_map_mkQ _ _).le h
  · refine funext (Fintype.linearIndependent_iff.1 (hli.comp e.symm e.symm.injective) c ?_)
    rw [← (Submodule.Quotient.mk_eq_zero _).2 hc, ← Submodule.mkQ_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

/-- The image of the inverse of a matrix under a ring homomorphism. -/
private theorem map_inv_mul_map {A K : Type*} [CommRing A] [CommRing K] (f : A →+* K) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) A} (h : IsUnit G.det) : G⁻¹.map f * G.map f = 1 := by
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul G h, Matrix.map_one _ f.map_zero f.map_one]

variable {C}

/-- **Dual families with a value.** If `p` is not a root of unity, every weight has dual families
over the rational functions, with values that are dual families at `p`. -/
theorem exists_isDualPair_of_mem_valueGraph (hx : Transcendental ℤ (x : F))
    (hvp : ∀ n : ℤ, (((v ^ n : Fˣ) : F), ((p ^ n : kˣ) : k)) ∈ valueGraph x q)
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) (ν : Multiset I) :
    ∃ (n : ℕ) (b b' : Fin n → (List I →₀ F) × (List I →₀ k)),
      (∀ i, b i ∈ coeffGraph x q (List I)) ∧ (∀ i, b' i ∈ coeffGraph x q (List I)) ∧
      Words.IsDualPair v C ν (fun i => (b i).1) (fun i => (b' i).1) ∧
      Words.IsDualPair p C ν (fun i => (b i).2) (fun i => (b' i).2) := by
  classical
  have hv := pow_ne_one_of_mem_valueGraph hx (by simpa using hvp 1) hp
  have hc := Words.cst_ne_zero (C := C) hp
  obtain ⟨n, s, hs, hspan, hli⟩ := exists_words (p := p) C ν
  let R := RootDatum.rootLattice C
  have hmem : ∀ i, ((single (s i) 1, single (s i) 1) : (List I →₀ F) × (List I →₀ k)) ∈
      coeffGraph x q (List I) := fun i => single_mem_coeffGraph _ (one_mem _)
  let G : Matrix (Fin n) (Fin n) (valueGraph x q) := Matrix.of fun i j =>
    ⟨_, form_mem_valueGraph (C := C) hvp hx hc (hmem i) (hmem j)⟩
  -- the matrix of the form is invertible at `p`
  have hG : (G.det : F × k).2 ≠ 0 := by
    intro h0
    have h1 : (G.map ((RingHom.snd F k).comp (valueGraph x q).subtype)).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact h0
    obtain ⟨c, hc0, hc1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    refine hc0 (hli c (Words.mem_radical_of_forall_wt p C (ν := ν) (sum_mem fun i _ =>
      Submodule.smul_mem _ _ (hs i ▸ Words.single_mem_wt (s i) 1)) fun y hy => ?_))
    refine (hspan.trans (sup_le (Submodule.span_le.2 ?_) fun r hr => ?_) hy : y ∈ LinearMap.ker
      (Words.form p C (∑ i, c i • single (s i) 1)))
    · rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Words.form_symm, map_sum]
      exact (Finset.sum_congr rfl fun i _ => by
        rw [map_smul, smul_eq_mul, mul_comm]; rfl).trans (congrFun hc1 j)
    · rw [LinearMap.mem_ker, Words.form_symm, (Words.mem_radical p C).1 hr]
  have hdet : IsUnit G.det := IsUnit.of_mul_eq_one
    ⟨((G.det : F × k).1⁻¹, (G.det : F × k).2⁻¹), inv_mem_valueGraph hx G.det.2 hG⟩
    (Subtype.ext (Prod.ext
      (mul_inv_cancel₀ fun h => hG (eq_zero_of_mem_valueGraph hx G.det.2 h)) (mul_inv_cancel₀ hG)))
  refine ⟨n, fun i => (single (s i) 1, single (s i) 1), fun i => ∑ j,
    ((G⁻¹ i j : F × k).1 • single (s j) 1, (G⁻¹ i j : F × k).2 • single (s j) 1), hmem,
    fun i => sum_mem fun j _ => smul_mem_coeffGraph (G⁻¹ i j).2 (hmem j), ?_, ?_⟩
  · simp only [Prod.fst_sum]
    refine isDualPair_of_gram hs ?_
      (map_inv_mul_map ((RingHom.fst F k).comp (valueGraph x q).subtype) hdet)
    exact (wt_le_of_mem_valueGraph hvp R hx hs (hspan.trans (sup_le_sup_left
      (Words.radical_le_serreSub p R hp) _))).trans (sup_le_sup_left
        (Words.serreSub_le_radical v R hv (LatticeDatum.exists_weight_root_ne_zero C)) _)
  · simp only [Prod.snd_sum]
    exact isDualPair_of_gram hs hspan
      (map_inv_mul_map ((RingHom.snd F k).comp (valueGraph x q).subtype) hdet)

end Exists

end QuantumGroup
