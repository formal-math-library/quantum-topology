/-
The quasi-R-matrix on the tensor square of a Verma module as the action of the quasi-R-matrix of
the quantum group.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.RMatrixExists
import Canon.Lemmas.QuantumGroup.QuasiRFamily.OrderedProduct
import Canon.Lemmas.QuantumGroup.VermaBraidingUnit

/-!
# The quasi-R-matrix on a Verma module

The operator `Θ_t ⋯ Θ_1` on the tensor square of a Verma module, a product over the positive roots
of sums of which finitely many terms act on each vector, is the sum of the components of the
quasi-R-matrix of the quantum group.

## Main results

* `QuantumGroup.VermaModuleB.quasiRMatrix_apply_eq_finsum`: the operator is that sum.
-/

open scoped TensorProduct

namespace QuantumGroup

open Function

section

variable {k A W : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup W] [Module k W]
  (Ψ : A →ₐ[k] Module.End k W)

/-- A product of sums of locally finite families of operators is the sum of the products. -/
theorem prod_reverse_apply_eq_finsum : ∀ {t : ℕ} (θ : Fin t → ℕ → A) (L : Fin t → Module.End k W),
    (∀ r v, (support fun n => Ψ (θ r n) v).Finite) → (∀ r v, L r v = ∑ᶠ n, Ψ (θ r n) v) →
    ∀ v, (support fun m : Fin t → ℕ => Ψ (List.ofFn fun r => θ r (m r)).reverse.prod v).Finite ∧
      (List.ofFn L).reverse.prod v =
        ∑ᶠ m : Fin t → ℕ, Ψ (List.ofFn fun r => θ r (m r)).reverse.prod v
  | 0, θ, L, _, _, v => ⟨Set.toFinite _, by simp [finsum_unique]⟩
  | t + 1, θ, L, hf, hL, v => by
    have ih := prod_reverse_apply_eq_finsum (fun r => θ r.succ) (fun r => L r.succ)
      (fun r => hf r.succ) (fun r => hL r.succ)
    let e : ℕ × (Fin t → ℕ) ≃ (Fin (t + 1) → ℕ) := Fin.consEquiv fun _ => ℕ
    have he : ∀ p, Ψ (List.ofFn fun r => θ r (e p r)).reverse.prod v =
        Ψ (List.ofFn fun r => θ r.succ (p.2 r)).reverse.prod (Ψ (θ 0 p.1) v) := fun p => by
      rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, map_mul]
      rfl
    have hfin : (support fun p : ℕ × (Fin t → ℕ) =>
        Ψ (List.ofFn fun r => θ r (e p r)).reverse.prod v).Finite := by
      refine ((hf 0 v).biUnion fun n _ => (ih (Ψ (θ 0 n) v)).1.image fun m => (n, m)).subset ?_
      rintro ⟨n, m⟩ h
      rw [mem_support, he] at h
      exact Set.mem_biUnion (fun h0 => h ((congrArg _ h0).trans (map_zero _))) ⟨m, h, rfl⟩
    refine ⟨?_, ?_⟩
    · refine (hfin.image e).subset fun m hm => ⟨e.symm m, ?_, e.apply_symm_apply m⟩
      rwa [mem_support, e.apply_symm_apply]
    · rw [← finsum_comp_equiv e, finsum_curry _ hfin, List.ofFn_succ, List.reverse_cons,
        List.prod_append, List.prod_singleton, Module.End.mul_apply, hL, map_finsum _ (hf 0 v)]
      refine finsum_congr fun n => (ih _).2.trans (finsum_congr fun m => (he (n, m)).symm)

/-- A sum over all indices is the sum over the degrees of the sums over the indices of a degree. -/
theorem finsum_eq_finsum_sum {ι κ M : Type*} [AddCommMonoid M] {d : ι → κ} {F : κ → Finset ι}
    (hF : ∀ c i, i ∈ F c ↔ d i = c) {g : ι → M} (hg : (support g).Finite) :
    (support fun c => ∑ i ∈ F c, g i).Finite ∧ ∑ᶠ i, g i = ∑ᶠ c, ∑ i ∈ F c, g i := by
  classical
  have hs : (support fun c => ∑ i ∈ F c, g i) ⊆ hg.toFinset.image d := fun c hc => by
    obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hg.mem_toFinset.2 h, (hF c i).1 hi⟩)
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs, finsum_eq_sum _ hg,
    ← Finset.sum_fiberwise_of_maps_to fun i hi => Finset.mem_image_of_mem d hi]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_subset (fun i hi => (hF c i).2 (Finset.mem_filter.1 hi).2) fun i hi h => ?_
  by_contra h0
  exact h (Finset.mem_filter.2 ⟨hg.mem_toFinset.2 h0, (hF c i).1 hi⟩)

end

namespace VermaModuleB

variable {k : Type*} [Field k] {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : kˣ}

section Action

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w) (x : I → ℤ)

/-- The action of `U ⊗ U` on the tensor square of a Verma module. -/
noncomputable abbrev squareAct (q : kˣ) (C : CartanDatum I) (x : I → ℤ) :
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k]
      Module.End k (VermaModuleB q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :=
  Hopf.extTensorRep (Algebra.lsmul k k _) (Algebra.lsmul k k _)

include hq hw in
/-- The factor of the quasi-R-matrix is the sum of its terms, of which finitely many act on each
vector. -/
theorem quasiRFactor_apply_eq_finsum (r : Fin w.length)
    (t : VermaModuleB q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :
    (support fun n => squareAct q C x (quasiTerm k q C w r n) t).Finite ∧
      quasiRFactor hq hw x r t = ∑ᶠ n, squareAct q C x (quasiTerm k q C w r n) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    have hadd : (fun n => squareAct q C x (quasiTerm k q C w r n) (a + b)) = fun n =>
        squareAct q C x (quasiTerm k q C w r n) a + squareAct q C x (quasiTerm k q C w r n) b :=
      funext fun n => map_add _ _ _
    rw [hadd, map_add, ha.2, hb.2, finsum_add_distrib ha.1 hb.1]
    exact ⟨(ha.1.union hb.1).subset (support_add _ _), rfl⟩
  | tmul y z =>
    have h : ∀ n, squareAct q C x (quasiTerm k q C w r n) (y ⊗ₜ[k] z) =
        quasiRCoeff (q ^ (C.rootNorm ⇑(C.wordRoot w r) / 2)) n •
          ((Uq.negRootVector k q C w r ^ n • y) ⊗ₜ[k] (Uq.posRootVector k q C w r ^ n • z)) :=
      fun n => by
        rw [quasiTerm, map_smul, LinearMap.smul_apply, C.zpow_rootNorm_wordRoot_div_two]
        rfl
    simp only [h]
    obtain ⟨L, hL⟩ := exists_end_tmul_eq_finsum_pow_smul
      (quasiRCoeff (q ^ (C.rootNorm ⇑(C.wordRoot w r) / 2)))
      (Uq.negRootVector k q C w r) (Uq.posRootVector k q C w r)
      (exists_forall_posRootVector_pow_smul_eq_zero hq hw x r)
    exact ⟨(hL y z).1, quasiRFactor_tmul_eq_finsum hq hw x r y z⟩

/-- **The quasi-R-matrix on a Verma module** is the sum of the components of the quasi-R-matrix of
the quantum group, of which finitely many act on each vector. -/
theorem quasiRMatrix_apply_eq_finsum
    (t : VermaModuleB q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :
    (support fun ν => squareAct q C x (Uq.quasiFamily q C ν) t).Finite ∧
      quasiRMatrix hq hw x t = ∑ᶠ ν, squareAct q C x (Uq.quasiFamily q C ν) t := by
  obtain ⟨hfin, hval⟩ := prod_reverse_apply_eq_finsum (squareAct q C x) (quasiTerm k q C w)
    (quasiRFactor hq hw x) (fun r t => (quasiRFactor_apply_eq_finsum hq hw x r t).1)
    (fun r t => (quasiRFactor_apply_eq_finsum hq hw x r t).2) t
  have h : ∀ ν, squareAct q C x (Uq.quasiFamily q C ν) t = ∑ m ∈ Uq.pbwFiber C w ν,
      squareAct q C x (List.ofFn fun r => quasiTerm k q C w r (m r)).reverse.prod t := fun ν => by
    rw [quasiFamily_eq_sum hq hw, map_sum, LinearMap.sum_apply]
  simp only [h]
  obtain ⟨h1, h2⟩ := finsum_eq_finsum_sum (fun ν m => Uq.mem_pbwFiber hw.1) hfin
  exact ⟨h1, hval.trans h2⟩

end Action

end VermaModuleB

end QuantumGroup
