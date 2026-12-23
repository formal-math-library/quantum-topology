import Canon.Other.Proofs.Lemmas.Algebra.CompleteIntersection.Reduced
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.Integer

/-!
# The Jacobian criterion for a complete intersection

At a prime of a regular ring where `r` elements have independent derivatives, the prime has height
at least `r` and the quotient by these elements has no nilpotents after localisation.
-/

open IsLocalRing

namespace Canon.Lemmas.CompleteIntersection

/-- Elements of the maximal ideal of a regular local ring with independent classes in the cotangent
space generate a prime ideal, and there are at most as many as the dimension. -/
theorem isPrime_span_of_linearIndependent {R : Type*} [CommRing R] [IsRegularLocalRing R] {r : ℕ}
    (g : Fin r → maximalIdeal R)
    (hg : LinearIndependent (ResidueField R) fun i => (maximalIdeal R).toCotangent (g i)) :
    (r : WithBot ℕ∞) ≤ ringKrullDim R ∧
      (Ideal.span (Set.range fun i => (g i : R))).IsPrime := by
  classical
  have hd := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance
  let b := Module.Basis.sumExtend hg
  have : Finite (Fin r ⊕ Module.Basis.sumExtendIndex hg) := Module.Finite.finite_basis b
  have : Finite (Module.Basis.sumExtendIndex hg) := Finite.sum_right (Fin r)
  let _ : Fintype (Module.Basis.sumExtendIndex hg) := Fintype.ofFinite _
  have hcard : r + Fintype.card (Module.Basis.sumExtendIndex hg) =
      Module.finrank (ResidueField R) (CotangentSpace R) := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin]
  refine ⟨by rw [← hd, ← hcard]; exact_mod_cast Nat.le_add_right _ _, ?_⟩
  have hb : ∀ i, b (Sum.inl i) = (maximalIdeal R).toCotangent (g i) := fun i => by
    simp [b, Module.Basis.sumExtend]
    rfl
  choose w hw using fun j : Module.Basis.sumExtendIndex hg =>
    (maximalIdeal R).toCotangent_surjective (b (Sum.inr j))
  set e := (Fintype.equivFin (Module.Basis.sumExtendIndex hg)).symm
  set J := Ideal.span (Set.range fun i => (g i : R)) with hJ
  refine (isPrime_and_hasRegularChain J (fun i => (w (e i) : R)) ?_ ?_).1
  · have htop : Submodule.span R (Set.range (Sum.elim g w)) = ⊤ := by
      rw [← CotangentSpace.span_image_eq_top_iff, ← Set.range_comp, ← b.span_eq]
      congr 1
      refine congrArg Set.range (funext fun x => ?_)
      cases x with
      | inl i => exact (hb i).symm
      | inr j => exact hw j
    have h := congrArg (Submodule.map (maximalIdeal R).subtype) htop
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
    rw [hJ, ← Ideal.span_union]
    refine Eq.trans ?_ h
    rw [Ideal.span]
    congr 1
    rw [show (fun i => (w (e i) : R)) = (fun j => (w j : R)) ∘ e from rfl,
      e.surjective.range_comp, ← Set.Sum.elim_range]
    exact congrArg Set.range (funext fun x => by cases x <;> rfl)
  · have hle : J ≤ maximalIdeal R := by
      rw [hJ, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (g i).2
    have h1 := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J
      (by rwa [ringJacobson_eq_maximalIdeal])
    have h2 : J.spanFinrank ≤ r := by
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
      simpa [Set.image_univ] using
        Set.ncard_image_le (f := fun i => (g i : R)) (Set.finite_univ (α := Fin r))
    have h3 : ((Fintype.card (Module.Basis.sumExtendIndex hg) + r : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (R ⧸ J) + (r : ℕ) := by
      rw [Nat.add_comm, hcard, hd]
      exact h1.trans (by gcongr)
    push_cast at h3
    exact ENat.WithBot.add_le_add_natCast_right_iff.1 h3

/-- At a prime where the derivatives of `r` generators of an ideal are independent, the height is
at least `r` and nilpotents modulo the ideal vanish. -/
theorem height_le_and_exists_mul_mem_of_derivation {k R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] [IsRegularRing R] {r : ℕ} (f : Fin r → R) (q : Ideal R) [q.IsPrime]
    (hf : ∀ i, f i ∈ q) {ι : Type*} (D : ι → Derivation k R R)
    (hind : ∀ c : Fin r → R, (∀ m, ∑ j, c j * D m (f j) ∈ q) → ∀ j, c j ∈ q) :
    (r : ℕ∞) ≤ q.height ∧
      ∀ a : R, (∃ n, a ^ n ∈ Ideal.span (Set.range f)) →
        ∃ u ∉ q, u * a ∈ Ideal.span (Set.range f) := by
  let S := Localization.AtPrime q
  let g : Fin r → maximalIdeal S := fun i => ⟨algebraMap R S (f i), by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ (hf i)⟩
  have hg : LinearIndependent (ResidueField S) fun i => (maximalIdeal S).toCotangent (g i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose c' hc' using fun i => residue_surjective (c i)
    obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite q.primeCompl c'
    choose b hb using ht
    have hmem : algebraMap R S (∑ j, b j * f j) ∈ (q ^ 2).map (algebraMap R S) := by
      have h0 : (maximalIdeal S).toCotangent (∑ i, c' i • g i) = 0 := by
        rw [map_sum, ← hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ← hc' i]
        rfl
      rw [Ideal.toCotangent_eq_zero] at h0
      have h1 := Ideal.mul_mem_left ((maximalIdeal S) ^ 2) (algebraMap R S t) h0
      rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
      convert h1 using 1
      simp only [map_sum, map_mul, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb i, Algebra.smul_def, mul_assoc]
    obtain ⟨u, hu, huq⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl S _ _).1
      hmem
    have hD : ∀ (m : ι) (x : R), x ∈ q ^ 2 → D m x ∈ q := fun m x hx => by
      rw [pow_two] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ hb)
      | add x _ y _ hx hy => rw [map_add]; exact q.add_mem hx hy
    intro i
    have hbi := hind b (fun m => by
      have h := hD m _ huq
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
      have hs : (∑ j, b j * f j) ∈ q := q.sum_mem fun j _ => q.mul_mem_left _ (hf j)
      have h2 := (q.add_mem_iff_left (q.mul_mem_right _ hs)).1 h
      have h3 := (‹q.IsPrime›.mem_or_mem h2).resolve_left hu
      rw [map_sum] at h3
      simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h3
      exact (q.add_mem_iff_left (q.sum_mem fun j _ => q.mul_mem_right _ (hf j))).1 h3) i
    rw [← hc' i, residue_eq_zero_iff]
    have h4 : algebraMap R S (b i) ∈ maximalIdeal S :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff S q (b i)).2 hbi
    rw [hb i, Algebra.smul_def] at h4
    exact ((maximalIdeal.isMaximal S).isPrime.mem_or_mem h4).resolve_left
      fun h => t.2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff S q _).1 h)
  obtain ⟨hr, hprime⟩ := isPrime_span_of_linearIndependent g hg
  refine ⟨?_, fun a ⟨n, hn⟩ => ?_⟩
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height q S] at hr
    exact_mod_cast hr
  · have hJ : Ideal.span (Set.range fun i => (g i : S)) =
        (Ideal.span (Set.range f)).map (algebraMap R S) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    have h := Ideal.mem_map_of_mem (algebraMap R S) hn
    rw [map_pow, ← hJ] at h
    have h' := hprime.mem_of_pow_mem _ h
    rw [hJ] at h'
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl S _ a).1 h'

end Canon.Lemmas.CompleteIntersection
