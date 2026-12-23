import Canon.Lemmas.MainEquivalence.Koszul.Cochains
import Canon.Lemmas.MainEquivalence.Koszul.Growth

/-!
# The top of Koszul cohomology

## Main results

* `Koszul.exactAt_koszulComplex_iff`: exactness in terms of cochains.
* `Koszul.length_quotient_le_length_cohomology`: the top cohomology has the quotients that are
  killed by the endomorphisms as quotients.
* `Koszul.exists_length_cohomology_lsmul_pow_le`: the growth of the cohomology below the top.
-/

noncomputable section

open CategoryTheory

namespace Koszul

/-- **Exactness of a Koszul complex** in terms of cochains. -/
theorem exactAt_koszulComplex_iff {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}
    (f : Fin n → Module.End A M) (h : ∀ i j, ModuleCat.ofHom (f i) ≫ ModuleCat.ofHom (f j) =
      ModuleCat.ofHom (f j) ≫ ModuleCat.ofHom (f i)) {m l : ℤ} (hl : m + n = l) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (f i)) h).ExactAt m ↔
      ∀ a ∈ cocycles f l, ∃ c, deriv f c = a := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton,
    (homologyEquiv _ h hl).toEquiv.subsingleton_congr, Submodule.Quotient.subsingleton_iff,
    Submodule.eq_top_iff']
  exact Subtype.forall

/-- There is no cohomology above the top. -/
theorem subsingleton_cohomology {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {n : ℕ}
    (f : Fin n → Module.End R M) {l : ℤ} (hl : n < l) : Subsingleton (Cohomology f l) := by
  have h (a : cocycles f l) : a = 0 := Subtype.ext <| funext fun t =>
    (mem_cocycles.1 a.2).2 t (by have := t.card_le_univ; rw [Fintype.card_fin] at this; omega)
  have : Subsingleton (cocycles f l) := ⟨fun a b => (h a).trans (h b).symm⟩
  infer_instance

/-- The top cohomology is at least as long as the quotients killed by the endomorphisms. -/
theorem length_quotient_le_length_cohomology {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {n : ℕ} (f : Fin n → Module.End R M) {U : Submodule R M} (hU : ∀ i x, f i x ∈ U) :
    Module.length R (M ⧸ U) ≤ Module.length R (Cohomology f n) := by
  let φ : cocycles f n →ₗ[R] M ⧸ U := U.mkQ ∘ₗ LinearMap.proj Finset.univ ∘ₗ Submodule.subtype _
  refine Module.length_le_of_surjective (Submodule.liftQ _ φ ?_) fun y => ?_
  · rintro a ⟨c, hc⟩
    refine (Submodule.Quotient.mk_eq_zero U).2 (?_ : a.1 Finset.univ ∈ U)
    rw [← show deriv f c = a.1 from hc, deriv_apply]
    exact sum_mem fun i _ => zsmul_mem (hU i _) _
  · obtain ⟨v, rfl⟩ := U.mkQ_surjective y
    let a : Finset (Fin n) → M := Pi.single Finset.univ v
    have ha : a Finset.univ = v := by simp [a]
    refine ⟨Submodule.Quotient.mk ⟨a, mem_cocycles.2 ⟨deriv_single_univ f v, fun t ht => ?_⟩⟩,
      congrArg U.mkQ ha⟩
    have : t ≠ Finset.univ := by
      rintro rfl
      exact ht (by rw [Finset.card_fin])
    simp [a, this]

/-- **Growth of the cohomology of powers of scalars** below the top. -/
theorem exists_length_cohomology_lsmul_pow_le {K S B Q : Type*} [Field K] [CommRing S]
    [CommRing B] [Algebra K S] [Algebra S B] [Algebra K B] [IsNoetherianRing B] [AddCommGroup Q]
    [Module K Q] [Module S Q] [Module B Q] [IsScalarTower K S Q] [IsScalarTower K B Q]
    [IsScalarTower S B Q] [Module.Finite B Q] {n : ℕ} (w : Fin n → S)
    [h : Module.Finite K (B ⧸ (Module.annihilator B Q ⊔
      Ideal.span (Set.range fun i => algebraMap S B (w i))))] :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k → ∀ l : ℤ, l ≠ n →
      k * Module.length K (Cohomology (fun i => Algebra.lsmul K K Q (w i ^ k)) l) ≤ C * k ^ n := by
  obtain ⟨C, hC⟩ := CochainComplex.exists_length_homology_scalarKoszul_pow_le (A := K)
    (fun i => algebraMap S B (w i)) Q (isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨inferInstance, inferInstance⟩)
  refine ⟨C, fun k hk l hl => (congrArg _ ?_).trans_le ((hC k hk (l - n)).2 (sub_ne_zero.2 hl))⟩
  have h1 : (fun i => (Algebra.lsmul K K Q (w i ^ k) : Module.End K Q)) =
      fun i => Algebra.lsmul K K Q (algebraMap S B (w i) ^ k) :=
    funext fun i => LinearMap.ext fun x => by
      rw [← map_pow]
      exact (algebraMap_smul B (w i ^ k) x).symm
  rw [h1]
  exact (homologyEquiv _ _ (sub_add_cancel l n)).length_eq.symm

end Koszul

end
