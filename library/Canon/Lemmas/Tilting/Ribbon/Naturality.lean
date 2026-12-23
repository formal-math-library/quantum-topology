/-
Naturality of the product formula for the R-matrix: the braiding and the twist of the restricted
quantum group commute with homomorphisms of modules.
-/
import Canon.Lemmas.QuantumGroup.RestrictedRMatrix
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.Tilting.TypeOneDecomposition
import Canon.Lemmas.Tilting.Representation

/-!
# Naturality of the braiding and of the twist of the restricted quantum group

The product formula for the R-matrix (`QuantumGroup.rMatrixFormula`) is built from the divided
powers and the weight projections of two modules by finite sums and products.  A homomorphism of
modules intertwines the divided powers and the weight projections, hence everything built from
them: the pairs `(a, a')` of operators with `f ∘ a = a' ∘ f` form a subalgebra.

* `QuantumGroup.IsRelatedData`: two families of weight-graded divided-power data, in algebras `A`
  and `A'`, are related by a subalgebra `S` of `A × A'`.
* `QuantumGroup.IsRelatedData.braidConj_mem`, `QuantumGroup.rMatrixFormula_mem_range_pairTensor`:
  conjugation by the braid elements and the product formula of related data are related.
* `QuantumGroup.RestrictedUq.braiding_naturality`, `QuantumGroup.RestrictedUq.twist_naturality`:
  the braiding and the twist of finite-dimensional modules of type 1 of the restricted quantum
  group over a field, at any unit `s`, commute with homomorphisms of modules.
-/

open TensorProduct

namespace QuantumGroup

section Pairs

variable {k : Type*} [CommRing k] {A A' B B' : Type*} [Ring A] [Algebra k A] [Ring A']
  [Algebra k A'] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] {I : Type*}

/-- The pair of two finite sums of families whose members are paired in a subalgebra of a
product lies in the subalgebra. -/
theorem finsum_mk_finsum_mem {ι : Type*} (S : Subalgebra k (A × A')) {g : ι → A} {g' : ι → A'}
    (hg : (Function.support g).Finite) (hg' : (Function.support g').Finite)
    (h : ∀ x, (g x, g' x) ∈ S) : (∑ᶠ x, g x, ∑ᶠ x, g' x) ∈ S := by
  classical
  rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset ∪ hg'.toFinset)
      (fun x hx => by
        rw [Finset.coe_union, Set.Finite.coe_toFinset]
        exact Or.inl hx),
    finsum_eq_sum_of_support_subset g' (s := hg.toFinset ∪ hg'.toFinset)
      (fun x hx => by
        rw [Finset.coe_union, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
        exact Or.inr hx),
    prod_mk_sum]
  exact Subalgebra.sum_mem _ fun x _ => h x

/-- The pair of the products of two lists of the same length whose members are paired in a
subalgebra of a product lies in the subalgebra. -/
theorem prod_ofFn_mk_prod_ofFn_mem (S : Subalgebra k (A × A')) :
    ∀ {n : ℕ} {g : Fin n → A} {g' : Fin n → A'}, (∀ r, (g r, g' r) ∈ S) →
      ((List.ofFn g).prod, (List.ofFn g').prod) ∈ S
  | 0, g, g', _ => by
    rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, List.prod_nil]
    exact S.one_mem
  | n + 1, g, g', h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← Prod.mk_mul_mk]
    exact S.mul_mem (h 0) (prod_ofFn_mk_prod_ofFn_mem S fun r => h r.succ)

/-- The terms of a braid element vanish outside a finite set when the divided powers vanish from
some order on. -/
theorem finite_support_braidTerm (v : kˣ) (e f : ℕ → A) (P : ℤ → A) (N : ℕ)
    (h : ∀ n, N ≤ n → e n = 0 ∧ f n = 0) :
    (Function.support fun x : ℕ × ℕ × ℕ => braidTerm v e f P x.1 x.2.1 x.2.2).Finite := by
  refine ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).finite_toSet).subset ?_
  rintro ⟨a, b, c⟩ hx
  rw [Function.mem_support] at hx
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Finset.mem_range]
  by_contra hlt
  refine hx ?_
  rw [braidTerm]
  rcases Nat.lt_or_ge a N with ha | ha
  · rcases Nat.lt_or_ge b N with hb | hb
    · rcases Nat.lt_or_ge c N with hc | hc
      · exact absurd ⟨ha, hb, hc⟩ hlt
      · rw [(h c hc).1, mul_zero, zero_mul, smul_zero]
    · rw [(h b hb).2, mul_zero, zero_mul, zero_mul, smul_zero]
  · rw [(h a ha).1, zero_mul, zero_mul, zero_mul, smul_zero]

/-- The braid elements of two families of divided powers and projections that are paired in a
subalgebra of a product are paired, when the divided powers vanish from some order on. -/
theorem braidElt_mk_braidElt_mem (S : Subalgebra k (A × A')) (v : kˣ) {e f : ℕ → A}
    {P : ℤ → A} {e' f' : ℕ → A'} {P' : ℤ → A'} (he : ∀ n, (e n, e' n) ∈ S)
    (hf : ∀ n, (f n, f' n) ∈ S) (hP : ∀ n, (P n, P' n) ∈ S) (N : ℕ)
    (hN : ∀ n, N ≤ n → e n = 0 ∧ f n = 0) (hN' : ∀ n, N ≤ n → e' n = 0 ∧ f' n = 0) :
    (braidElt v e f P, braidElt v e' f' P') ∈ S := by
  refine finsum_mk_finsum_mem S (finite_support_braidTerm v e f P N hN)
    (finite_support_braidTerm v e' f' P' N hN') fun x => ?_
  rw [braidTerm, braidTerm, ← Prod.smul_mk]
  refine S.smul_mem ?_ _
  rw [← Prod.mk_mul_mk, ← Prod.mk_mul_mk, ← Prod.mk_mul_mk]
  exact S.mul_mem (S.mul_mem (S.mul_mem (he _) (hf _)) (he _)) (hP _)

/-- Two families of weight-graded divided-power data, `(e, f, P)` in an algebra `A` and
`(e', f', P')` in an algebra `A'`, are related by a subalgebra `S` of `A × A'`: the corresponding
members are paired in `S`, the divided powers vanish from a common order on, and only finitely
many of the projections are not zero. -/
structure IsRelatedData (S : Subalgebra k (A × A')) (e f : I → ℕ → A) (P : (I → ℤ) → A)
    (e' f' : I → ℕ → A') (P' : (I → ℤ) → A') : Prop where
  /-- The divided powers of the raising generators are paired. -/
  e_mem : ∀ i n, (e i n, e' i n) ∈ S
  /-- The divided powers of the lowering generators are paired. -/
  f_mem : ∀ i n, (f i n, f' i n) ∈ S
  /-- The weight projections are paired. -/
  proj_mem : ∀ μ, (P μ, P' μ) ∈ S
  /-- The divided powers vanish from a common order on. -/
  exists_bound : ∃ N : ℕ, ∀ i n, N ≤ n → (e i n = 0 ∧ f i n = 0) ∧ e' i n = 0 ∧ f' i n = 0
  /-- Only finitely many of the first projections are not zero. -/
  finite_support : (Function.support P).Finite
  /-- Only finitely many of the second projections are not zero. -/
  finite_support' : (Function.support P').Finite

variable {S : Subalgebra k (A × A')} {S₂ : Subalgebra k (B × B')} {e f : I → ℕ → A}
  {P : (I → ℤ) → A} {e' f' : I → ℕ → A'} {P' : (I → ℤ) → A'} {e₂ f₂ : I → ℕ → B}
  {P₂ : (I → ℤ) → B} {e₂' f₂' : I → ℕ → B'} {P₂' : (I → ℤ) → B'}

/-- The projections onto the vectors whose weight has a given coordinate, of related data, are
paired. -/
theorem IsRelatedData.coordProj_mem (h : IsRelatedData S e f P e' f' P') (i : I) (n : ℤ) :
    (coordProj P i n, coordProj P' i n) ∈ S := by
  rw [coordProj, coordProj, finsum_mem_def, finsum_mem_def]
  refine finsum_mk_finsum_mem S (h.finite_support.subset ?_) (h.finite_support'.subset ?_)
    fun μ => ?_
  · rw [Set.support_indicator]
    exact Set.inter_subset_right
  · rw [Set.support_indicator]
    exact Set.inter_subset_right
  · by_cases hμ : μ ∈ {μ : I → ℤ | μ i = n}
    · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
      exact h.proj_mem μ
    · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
      exact S.zero_mem

/-- Conjugation by the braid elements along a word, for related data, sends paired elements to
paired elements. -/
theorem IsRelatedData.braidConj_mem (h : IsRelatedData S e f P e' f' P') (v : I → kˣ)
    (w : List I) {x : A} {x' : A'} (hx : (x, x') ∈ S) :
    (braidConj v e f P w x, braidConj v e' f' P' w x') ∈ S := by
  obtain ⟨N, hN⟩ := h.exists_bound
  induction w with
  | nil => exact hx
  | cons i w ih =>
    have h₁ : braidConj v e f P (i :: w) x = braidElt (v i) (e i) (f i) (coordProj P i) *
        braidConj v e f P w x * braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n) := rfl
    have h₂ : braidConj v e' f' P' (i :: w) x' = braidElt (v i) (e' i) (f' i) (coordProj P' i) *
        braidConj v e' f' P' w x' * braidElt (v i)⁻¹ (f' i) (e' i) fun n => coordProj P' i (-n) :=
      rfl
    rw [h₁, h₂, ← Prod.mk_mul_mk, ← Prod.mk_mul_mk]
    exact S.mul_mem (S.mul_mem (braidElt_mk_braidElt_mem S (v i) (h.e_mem i) (h.f_mem i)
        (h.coordProj_mem i) N (fun n hn => (hN i n hn).1) fun n hn => (hN i n hn).2) ih)
      (braidElt_mk_braidElt_mem S (v i)⁻¹ (h.f_mem i) (h.e_mem i)
        (fun n => h.coordProj_mem i (-n)) N (fun n hn => (hN i n hn).1.symm)
        fun n hn => (hN i n hn).2.symm)

/-- The map from the tensor product of two subalgebras `S` of `A × A'` and `S₂` of `B × B'` to
`(A ⊗ B) × (A' ⊗ B')` that sends `(a, a') ⊗ (b, b')` to `(a ⊗ b, a' ⊗ b')`. -/
noncomputable def pairTensor (S : Subalgebra k (A × A')) (S₂ : Subalgebra k (B × B')) :
    ↥S ⊗[k] ↥S₂ →ₐ[k] (A ⊗[k] B) × (A' ⊗[k] B') :=
  AlgHom.prod
    (Algebra.TensorProduct.map ((AlgHom.fst k A A').comp S.val) ((AlgHom.fst k B B').comp S₂.val))
    (Algebra.TensorProduct.map ((AlgHom.snd k A A').comp S.val) ((AlgHom.snd k B B').comp S₂.val))

/-- The pair `(a ⊗ b, a' ⊗ b')` of tensors of paired elements lies in the range of
`pairTensor`. -/
theorem tmul_mk_tmul_mem_range_pairTensor {a : A} {a' : A'} {b : B} {b' : B'}
    (ha : (a, a') ∈ S) (hb : (b, b') ∈ S₂) :
    (a ⊗ₜ[k] b, a' ⊗ₜ[k] b') ∈ (pairTensor S S₂).range :=
  ⟨(⟨(a, a'), ha⟩ : S) ⊗ₜ[k] (⟨(b, b'), hb⟩ : S₂), rfl⟩

/-- The product formulas for the R-matrix of two pairs of related data are paired: the pair lies
in the range of `pairTensor`, the subalgebra of `(A ⊗ B) × (A' ⊗ B')` spanned by the pairs
`(a ⊗ b, a' ⊗ b')` of tensors of paired elements. -/
theorem rMatrixFormula_mem_range_pairTensor (h : IsRelatedData S e f P e' f' P')
    (h₂ : IsRelatedData S₂ e₂ f₂ P₂ e₂' f₂' P₂') (χ : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ)
    (w : List I) :
    (rMatrixFormula χ v e f P e₂ f₂ P₂ w, rMatrixFormula χ v e' f' P' e₂' f₂' P₂' w) ∈
      (pairTensor S S₂).range := by
  have hT : ∀ (a : A) (a' : A') (b : B) (b' : B'), (a, a') ∈ S → (b, b') ∈ S₂ →
      (a ⊗ₜ[k] b, a' ⊗ₜ[k] b') ∈ (pairTensor S S₂).range :=
    fun _ _ _ _ ha hb => tmul_mk_tmul_mem_range_pairTensor ha hb
  generalize (pairTensor S S₂).range = T at hT ⊢
  have h0 : ∀ u : List I, braidConj v e f P u 0 = 0 := by
    intro u
    induction u with
    | nil => rfl
    | cons i u ih =>
      have h₁ : braidConj v e f P (i :: u) 0 = braidElt (v i) (e i) (f i) (coordProj P i) *
          braidConj v e f P u 0 * braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n) := rfl
      rw [h₁, ih, mul_zero, zero_mul]
  have h0' : ∀ u : List I, braidConj v e' f' P' u 0 = 0 := by
    intro u
    induction u with
    | nil => rfl
    | cons i u ih =>
      have h₁ : braidConj v e' f' P' (i :: u) 0 = braidElt (v i) (e' i) (f' i) (coordProj P' i) *
          braidConj v e' f' P' u 0 * braidElt (v i)⁻¹ (f' i) (e' i) fun n => coordProj P' i (-n) :=
        rfl
      rw [h₁, ih, mul_zero, zero_mul]
  rw [rMatrixFormula, rMatrixFormula, ← Prod.mk_mul_mk]
  refine T.mul_mem ?_ (prod_ofFn_mk_prod_ofFn_mem T fun r => ?_)
  · refine finsum_mk_finsum_mem T ((h.finite_support.prod h₂.finite_support).subset ?_)
      ((h.finite_support'.prod h₂.finite_support').subset ?_) fun x => ?_
    · intro x hx
      rw [Function.mem_support] at hx
      refine ⟨fun hP => hx ?_, fun hP => hx ?_⟩
      · rw [hP, TensorProduct.zero_tmul, smul_zero]
      · rw [hP, TensorProduct.tmul_zero, smul_zero]
    · intro x hx
      rw [Function.mem_support] at hx
      refine ⟨fun hP => hx ?_, fun hP => hx ?_⟩
      · rw [hP, TensorProduct.zero_tmul, smul_zero]
      · rw [hP, TensorProduct.tmul_zero, smul_zero]
    · rw [← Prod.smul_mk]
      exact T.smul_mem (hT _ _ _ _ (h.proj_mem _) (h₂.proj_mem _)) _
  · obtain ⟨N, hN⟩ := h.exists_bound
    refine finsum_mk_finsum_mem T ((Finset.range N).finite_toSet.subset ?_)
      ((Finset.range N).finite_toSet.subset ?_) fun t => ?_
    · intro t ht
      rw [Function.mem_support] at ht
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      refine ht ?_
      rw [(hN (w.get r) t (not_lt.1 hlt)).1.1, h0, TensorProduct.zero_tmul, smul_zero]
    · intro t ht
      rw [Function.mem_support] at ht
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      refine ht ?_
      rw [(hN (w.get r) t (not_lt.1 hlt)).2.1, h0', TensorProduct.zero_tmul, smul_zero]
    · rw [← Prod.smul_mk]
      exact T.smul_mem (hT _ _ _ _ (h.braidConj_mem v _ (h.e_mem _ _))
        (h₂.braidConj_mem v _ (h₂.f_mem _ _))) _

/-- The map `α ⊗ β ↦ β α` sends a pair of two-tensors in the range of `pairTensor S S` to a pair
in `S`. -/
theorem mul'_comm_mk_mem {X : A ⊗[k] A} {X' : A' ⊗[k] A'}
    (h : (X, X') ∈ (pairTensor S S).range) :
    (LinearMap.mul' k A (TensorProduct.comm k A A X),
      LinearMap.mul' k A' (TensorProduct.comm k A' A' X')) ∈ S := by
  have key : ∀ z : ↥S ⊗[k] ↥S,
      (LinearMap.mul' k A (TensorProduct.comm k A A (pairTensor S S z).1),
        LinearMap.mul' k A' (TensorProduct.comm k A' A' (pairTensor S S z).2)) ∈ S := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero, map_zero, map_zero]
      exact S.zero_mem
    | tmul p q => exact S.mul_mem q.2 p.2
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, map_add, map_add,
        ← Prod.mk_add_mk]
      exact S.add_mem h₁ h₂
  obtain ⟨z, hz⟩ := h
  have hz' := key z
  rwa [show pairTensor S S z = (X, X') from hz] at hz'

end Pairs

section Intertwining

variable {k : Type*} [CommRing k] {U U' : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup U'] [Module k U']

/-- The pairs `(a, a')` of an endomorphism `a` of `U` and an endomorphism `a'` of `U'` that a
linear map `f : U → U'` intertwines, `f ∘ a = a' ∘ f`, form a subalgebra of the product of the
two algebras of endomorphisms. -/
def intertwiningPairs (f : U →ₗ[k] U') : Subalgebra k (Module.End k U × Module.End k U') where
  carrier := {p | f ∘ₗ p.1 = p.2 ∘ₗ f}
  mul_mem' := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ (ha : f ∘ₗ a = a' ∘ₗ f) (hb : f ∘ₗ b = b' ∘ₗ f)
    change f ∘ₗ (a ∘ₗ b) = (a' ∘ₗ b') ∘ₗ f
    rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
  add_mem' := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ (ha : f ∘ₗ a = a' ∘ₗ f) (hb : f ∘ₗ b = b' ∘ₗ f)
    change f ∘ₗ (a + b) = (a' + b') ∘ₗ f
    rw [LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  algebraMap_mem' := by
    intro c
    change f ∘ₗ (algebraMap k (Module.End k U) c) = (algebraMap k (Module.End k U') c) ∘ₗ f
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]

/-- A pair of endomorphisms lies in `intertwiningPairs f` exactly when `f` intertwines them. -/
theorem mem_intertwiningPairs {f : U →ₗ[k] U'} {a : Module.End k U} {a' : Module.End k U'} :
    (a, a') ∈ intertwiningPairs f ↔ f ∘ₗ a = a' ∘ₗ f :=
  Iff.rfl

end Intertwining

namespace RestrictedUq

section TypeOne

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {U U' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U}
  {ρ' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U'}

/-- On a finite-dimensional representation of type 1 over a field the divided powers `E_i^(t)`
and `F_i^(t)` vanish for all large `t`, with a bound that does not depend on `i`: they move the
`i`-th coordinate of the weight by `2 t`, and there are finitely many weights. -/
theorem IsTypeOne.exists_forall_E_F_eq_zero_of_fintype [Fintype I] [Module.Finite k U]
    (h : IsTypeOne ρ) :
    ∃ N : ℕ, ∀ (i : I) (t : ℕ), N ≤ t → ρ (E (RootDatum.rootLattice C) k ζ i t) = 0 ∧
      ρ (F (RootDatum.rootLattice C) k ζ i t) = 0 := by
  classical
  have hfin := finite_setOf_weightSpace_ne_bot ρ
  have hbound : ∀ (x : I → ℤ) (i : I), weightSpace ρ x ≠ ⊥ →
      (x i).natAbs ≤ hfin.toFinset.sup fun x => Finset.univ.sup fun i => (x i).natAbs :=
    fun x i hx => (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun x : I → ℤ => Finset.univ.sup fun i => (x i).natAbs)
        (hfin.mem_toFinset.2 hx))
  refine ⟨(hfin.toFinset.sup fun x => Finset.univ.sup fun i => (x i).natAbs) + 1,
    fun i t ht => ⟨?_, ?_⟩⟩
  · refine h.ext fun x v hv => ?_
    rw [LinearMap.zero_apply]
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]
    have hx := hbound x i fun hbot => hv0 (by rwa [hbot, Submodule.mem_bot] at hv)
    have hmem := E_apply_mem_weightSpace_add hv i t
    by_contra hne
    have hx' := hbound _ i fun hbot => hne (by rwa [hbot, Submodule.mem_bot] at hmem)
    rw [C.cartan_diag] at hx'
    omega
  · refine h.ext fun x v hv => ?_
    rw [LinearMap.zero_apply]
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]
    have hx := hbound x i fun hbot => hv0 (by rwa [hbot, Submodule.mem_bot] at hv)
    have hmem := F_apply_mem_weightSpace_sub hv i t
    by_contra hne
    have hx' := hbound _ i fun hbot => hne (by rwa [hbot, Submodule.mem_bot] at hmem)
    rw [C.cartan_diag] at hx'
    omega

/-- A homomorphism of representations of type 1 intertwines the weight projections. -/
theorem weightProj_mem_intertwiningPairs (hρ : IsTypeOne ρ) (hρ' : IsTypeOne ρ')
    {f : U →ₗ[k] U'} (hf : Hopf.IsRepHom ρ ρ' f) (x : I → ℤ) :
    (weightProj ρ x, weightProj ρ' x) ∈ intertwiningPairs f := by
  refine hρ.ext fun y v hv => ?_
  have hfv : f v ∈ weightSpace ρ' y := map_weightSpace_le hf y ⟨v, hv, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hxy : y = x
  · subst hxy
    rw [weightProj_apply_of_mem ρ (hρ.isCompl_weightSpace y) hv,
      weightProj_apply_of_mem ρ' (hρ'.isCompl_weightSpace y) hfv]
  · rw [weightProj_apply_of_mem_of_ne ρ hxy hv, weightProj_apply_of_mem_of_ne ρ' hxy hfv,
      map_zero]

/-- The divided powers and the weight projections of two finite-dimensional representations of
type 1 are related by the pairs of operators that a homomorphism between them intertwines. -/
theorem isRelatedData_intertwiningPairs [Fintype I] [Module.Finite k U] [Module.Finite k U']
    (hρ : IsTypeOne ρ) (hρ' : IsTypeOne ρ') {f : U →ₗ[k] U'} (hf : Hopf.IsRepHom ρ ρ' f) :
    IsRelatedData (intertwiningPairs f)
      (fun i n => ρ (E (RootDatum.rootLattice C) k ζ i n))
      (fun i n => ρ (F (RootDatum.rootLattice C) k ζ i n)) (weightProj ρ)
      (fun i n => ρ' (E (RootDatum.rootLattice C) k ζ i n))
      (fun i n => ρ' (F (RootDatum.rootLattice C) k ζ i n)) (weightProj ρ') := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero_of_fintype
  obtain ⟨N', hN'⟩ := hρ'.exists_forall_E_F_eq_zero_of_fintype
  exact
    { e_mem := fun i n => hf _
      f_mem := fun i n => hf _
      proj_mem := weightProj_mem_intertwiningPairs hρ hρ' hf
      exists_bound := ⟨max N N', fun i n hn =>
        ⟨hN i n ((le_max_left _ _).trans hn), hN' i n ((le_max_right _ _).trans hn)⟩⟩
      finite_support := finite_support_weightProj
      finite_support' := finite_support_weightProj }

end TypeOne

section Naturality

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  (s : kˣ)
variable {U V U' V' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V']
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {ρ' : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U'}
  {σ' : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V'}

/-- The R-matrices of two pairs of finite-dimensional modules of type 1, along any list, are
paired by two homomorphisms `f` and `g` of modules: the pair lies in the span of the pairs
`(a ⊗ b, a' ⊗ b')` of tensors of operators that `f` and `g` intertwine. -/
theorem rMatrix_mk_rMatrix_mem [Module.Finite k U] [Module.Finite k V] [Module.Finite k U']
    [Module.Finite k V'] (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hρ' : IsTypeOne ρ')
    (hσ' : IsTypeOne σ') (w : List I) {f : U →ₗ[k] U'} {g : V →ₗ[k] V'}
    (hf : Hopf.IsRepHom ρ ρ' f) (hg : Hopf.IsRepHom σ σ' g) :
    (rMatrix C s ρ σ w, rMatrix C s ρ' σ' w) ∈
      (pairTensor (intertwiningPairs f) (intertwiningPairs g)).range := by
  rw [rMatrix, rMatrix]
  split_ifs
  · rw [rMatrixAlong_eq_rMatrix, rMatrixAlong_eq_rMatrix]
    exact rMatrixFormula_mem_range_pairTensor (isRelatedData_intertwiningPairs hρ hρ' hf)
      (isRelatedData_intertwiningPairs hσ hσ' hg) _ _ w
  · exact Subalgebra.zero_mem _

omit [Fintype I] [DecidableEq I] in
/-- The action on the tensor products of a pair of two-tensors in the span of the pairs
`(a ⊗ b, a' ⊗ b')` of operators intertwined by `f` and `g` is intertwined by `f ⊗ g`. -/
theorem endTensorEnd_mem_intertwiningPairs {f : U →ₗ[k] U'} {g : V →ₗ[k] V'}
    {X : Module.End k U ⊗[k] Module.End k V} {X' : Module.End k U' ⊗[k] Module.End k V'}
    (h : (X, X') ∈ (pairTensor (intertwiningPairs f) (intertwiningPairs g)).range) :
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) X,
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) X') ∈
        intertwiningPairs (TensorProduct.map f g) := by
  have key : ∀ z : ↥(intertwiningPairs f) ⊗[k] ↥(intertwiningPairs g),
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (pairTensor (intertwiningPairs f) (intertwiningPairs g) z).1,
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (pairTensor (intertwiningPairs f) (intertwiningPairs g) z).2) ∈
        intertwiningPairs (TensorProduct.map f g) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
      exact Subalgebra.zero_mem _
    | tmul p q =>
      change TensorProduct.map f g ∘ₗ TensorProduct.map p.1.1 q.1.1 =
        TensorProduct.map p.1.2 q.1.2 ∘ₗ TensorProduct.map f g
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, mem_intertwiningPairs.1 p.2,
        mem_intertwiningPairs.1 q.2]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, ← Prod.mk_add_mk]
      exact Subalgebra.add_mem _ h₁ h₂
  obtain ⟨z, hz⟩ := h
  have hz' := key z
  rwa [show pairTensor (intertwiningPairs f) (intertwiningPairs g) z = (X, X') from hz] at hz'

/-- The braiding of the R-matrix is natural in both modules: it commutes with the tensor
products of homomorphisms of finite-dimensional modules of type 1, at every unit `s` of a field
and along every list `w`. -/
theorem braiding_naturality [Module.Finite k U] [Module.Finite k V] [Module.Finite k U']
    [Module.Finite k V'] (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hρ' : IsTypeOne ρ')
    (hσ' : IsTypeOne σ') (w : List I) {f : U →ₗ[k] U'} {g : V →ₗ[k] V'}
    (hf : Hopf.IsRepHom ρ ρ' f) (hg : Hopf.IsRepHom σ σ' g) :
    braiding C s ρ' σ' w ∘ₗ TensorProduct.map f g =
      TensorProduct.map g f ∘ₗ braiding C s ρ σ w := by
  have hR := mem_intertwiningPairs.1 (endTensorEnd_mem_intertwiningPairs
    (rMatrix_mk_rMatrix_mem C s hρ hσ hρ' hσ' w hf hg))
  rw [braiding, braiding, LinearMap.comp_assoc, ← hR, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext' fun u v => rfl

variable {C s} in
/-- The twist of the R-matrix commutes with homomorphisms of finite-dimensional modules of
type 1, at every unit `s` of a field and along every list `w`: the formula is built from the
divided powers and the weight projections, which a homomorphism intertwines. -/
theorem twist_naturality [Module.Finite k U] [Module.Finite k V] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) (w : List I) {f : U →ₗ[k] V} (hf : Hopf.IsRepHom ρ σ f) :
    twist C s σ w ∘ₗ f = f ∘ₗ twist C s ρ w := by
  have hR := rMatrix_mk_rMatrix_mem C s hρ hρ hσ hσ w hf hf
  have hK : (ρ (K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho) ⊗ₜ[k]
        (1 : Module.End k U),
      σ (K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho) ⊗ₜ[k] (1 : Module.End k V)) ∈
      (pairTensor (intertwiningPairs f) (intertwiningPairs f)).range :=
    tmul_mk_tmul_mem_range_pairTensor (hf _) (Subalgebra.one_mem _)
  exact (mem_intertwiningPairs.1 (mul'_comm_mk_mem (Subalgebra.mul_mem _ hK hR))).symm

end Naturality

end RestrictedUq

end QuantumGroup
