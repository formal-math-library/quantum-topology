/-
The family of the canonical elements of the form on words, for every Cartan datum.
-/
import Canon.Lemmas.QuantumGroup.MonomialSpan
import Canon.Lemmas.QuantumGroup.RMatrix.Coproduct

/-!
# The canonical elements of the form on words, as a family over the root lattice

* `Uq.monomialSpan_le_wordSpan`: the pieces `U^±_ν` lie in the span of the words of length the
  height of `ν`.
* `Uq.multisetRoot C m`: the degree in the root lattice of a multiset of indices.
* `Uq.quasiFamily q C`: the family of the canonical elements of the form on words
  (`Words.quasiR`), with the two tensor factors exchanged.
* `Uq.quasiFamily_relations_of_radical`: if the radical of the form acts by zero, the family is
  `1 ⊗ 1` in degree zero, lies in `U⁻_ν ⊗ U⁺_ν` and satisfies `Δ(u) Θ = Θ Δ̄(u)` for the
  generators `E_i` and `F_i`: it is the quasi-R-matrix.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

section pieces

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The piece of degree `ν` lies in the span of the words of length the height of `ν`. -/
theorem monomialSpan_le_wordSpan (x : I → Uq k q (RootDatum.rootLattice C)) {ν : I →₀ ℤ}
    {n : ℕ} (hn : height ν = n) : monomialSpan k q C x ν ≤ Words.wordSpan (k := k) x n := by
  unfold monomialSpan Words.wordSpan
  refine Submodule.span_mono ?_
  rintro u ⟨l, hl, rfl⟩
  refine ⟨l, ?_, rfl⟩
  have h1 := height_list_sum_map_root (C := C) l
  rw [hl, hn] at h1
  exact_mod_cast h1.symm

/-- The elements of `U⁻_ν ⊗ U⁺_ν` are combinations of tensors whose second factor is a word in the
`E_i` of length the height of `ν`. -/
theorem mem_tensorSpan_of_mem_span {ν : I →₀ ℤ} {n : ℕ} (hn : height ν = n)
    {t : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (ht : t ∈ Submodule.span k {t | ∃ x ∈ monomialSpan k q C (F k q _) ν,
      ∃ y ∈ monomialSpan k q C (E k q _) ν, t = x ⊗ₜ[k] y}) :
    t ∈ Words.tensorSpan (Uq k q (RootDatum.rootLattice C))
      (Words.wordSpan (k := k) (E k q (RootDatum.rootLattice C)) n) := by
  refine (Submodule.span_le.mpr ?_) ht
  rintro t ⟨x, -, y, hy, rfl⟩
  exact Words.tmul_mem_tensorSpan x (monomialSpan_le_wordSpan _ hn hy)

/-- In the degrees outside the positive cone `U⁻_ν ⊗ U⁺_ν` is zero. -/
theorem eq_zero_of_mem_span {ν : I →₀ ℤ} (hν : ¬ 0 ≤ ν)
    {t : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (ht : t ∈ Submodule.span k {t | ∃ x ∈ monomialSpan k q C (F k q _) ν,
      ∃ y ∈ monomialSpan k q C (E k q _) ν, t = x ⊗ₜ[k] y}) : t = 0 := by
  refine (Submodule.mem_bot k).1 (Submodule.span_le.2 ?_ ht)
  rintro t ⟨x, hx, y, -, rfl⟩
  rw [monomialSpan_eq_bot _ hν, Submodule.mem_bot] at hx
  rw [hx, TensorProduct.zero_tmul]
  exact zero_mem _

end pieces

section canonical

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The degree in the root lattice of a multiset of indices: the sum of its simple roots. -/
noncomputable def multisetRoot (m : Multiset I) : I →₀ ℤ :=
  (m.map (RootDatum.rootLattice C).root).sum

variable {C}

omit [DecidableEq I] in
/-- The degree of `i ::ₘ m`. -/
theorem multisetRoot_cons (i : I) (m : Multiset I) :
    multisetRoot C (i ::ₘ m) = (RootDatum.rootLattice C).root i + multisetRoot C m := by
  unfold multisetRoot
  rw [Multiset.map_cons, Multiset.sum_cons]

omit [DecidableEq I] in
/-- The degree of the multiset of the letters of a word. -/
theorem multisetRoot_coe (l : List I) :
    multisetRoot C (l : Multiset I) = (l.map (RootDatum.rootLattice C).root).sum := by
  unfold multisetRoot
  rw [Multiset.map_coe, Multiset.sum_coe]

/-- The coefficients of the degree of a multiset are the multiplicities. -/
theorem multisetRoot_apply (m : Multiset I) (i : I) : multisetRoot C m i = m.count i := by
  induction m using Multiset.induction_on with
  | empty => simp [multisetRoot]
  | cons j m ih =>
    rw [multisetRoot_cons, Finsupp.add_apply, ih, LatticeDatum.rootLattice_root,
      Finsupp.single_apply, Multiset.count_cons]
    split_ifs with h1 h2 h2
    · push_cast; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

/-- A multiset is determined by its degree. -/
theorem multisetRoot_injective : Function.Injective (multisetRoot C) := by
  intro m m' h
  ext i
  have h1 := congrArg (fun ν : I →₀ ℤ => ν i) h
  simp only [multisetRoot_apply] at h1
  exact_mod_cast h1

variable (C)

/-- The family of the canonical elements of the form on words in the tensor square of
`U_q(𝔤)`, with the tensor factors exchanged: in the degree of a multiset `m` it is the image of
`Words.quasiR q C (E ⊗ 1) (1 ⊗ F) m` under the exchange of the factors, and it is zero in the
degrees that are not sums of simple roots. -/
noncomputable def quasiFamily : (I →₀ ℤ) →
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) := fun ν =>
  open Classical in
  if h : ∃ m : Multiset I, multisetRoot C m = ν then
    Algebra.TensorProduct.comm k (Uq k q (RootDatum.rootLattice C))
      (Uq k q (RootDatum.rootLattice C))
      (Words.quasiR q C
        (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
          (1 : Uq k q (RootDatum.rootLattice C)))
        (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
          F k q (RootDatum.rootLattice C) j) h.choose)
  else 0

variable {q C}

/-- The family in the degree of a multiset. -/
theorem quasiFamily_multisetRoot (m : Multiset I) :
    quasiFamily (k := k) q C (multisetRoot C m) =
      Algebra.TensorProduct.comm k (Uq k q (RootDatum.rootLattice C))
        (Uq k q (RootDatum.rootLattice C))
        (Words.quasiR q C
          (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
            (1 : Uq k q (RootDatum.rootLattice C)))
          (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
            F k q (RootDatum.rootLattice C) j) m) := by
  have h : ∃ m' : Multiset I, multisetRoot C m' = multisetRoot C m := ⟨m, rfl⟩
  unfold quasiFamily
  rw [dif_pos h, multisetRoot_injective h.choose_spec]

/-- The family vanishes in the degrees that are not degrees of multisets. -/
theorem quasiFamily_of_forall_ne {ν : I →₀ ℤ} (h : ∀ m : Multiset I, multisetRoot C m ≠ ν) :
    quasiFamily (k := k) q C ν = 0 := by
  unfold quasiFamily
  rw [dif_neg fun ⟨m, hm⟩ => h m hm]

omit [DecidableEq I] in
/-- The reverse evaluation of a combination of words of weight `m` lies in the piece of the
degree of `m`. -/
theorem evalRev_mem_monomialSpan (x : I → Uq k q (RootDatum.rootLattice C)) {m : Multiset I}
    {y : List I →₀ k} (hy : y ∈ Words.wt k m) :
    Words.evalRev x y ∈ monomialSpan k q C x (multisetRoot C m) := by
  refine (Words.wt_le_comap (Words.evalRev x) (monomialSpan k q C x (multisetRoot C m)) m
    fun w hw => ?_) hy
  rw [Words.evalRev_single, one_smul]
  refine Submodule.subset_span ⟨w.reverse, ?_, rfl⟩
  rw [← multisetRoot_coe, Multiset.coe_reverse, hw]

/-- The family of the canonical elements of the form on words is `1 ⊗ 1` in degree zero, lies in
`U⁻_ν ⊗ U⁺_ν` in degree `ν`, and satisfies `Δ(u) Θ = Θ Δ̄(u)` for `u = E_i` and `u = F_i`, if the
radical of the form acts by zero through the `E_i` and through the `F_i`. -/
theorem quasiFamily_relations_of_radical (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hE : ∀ y ∈ Words.radical q C, Words.evalRev (E k q (RootDatum.rootLattice C)) y = 0)
    (hF : ∀ y ∈ Words.radical q C, Words.evalRev (F k q (RootDatum.rootLattice C)) y = 0) :
    quasiFamily q C 0 = 1 ∧
      (∀ ν : I →₀ ℤ, quasiFamily q C ν ∈ Submodule.span k
        {t | ∃ x ∈ monomialSpan k q C (F k q _) ν, ∃ y ∈ monomialSpan k q C (E k q _) ν,
          t = x ⊗ₜ[k] y}) ∧
      (∀ (ν : I →₀ ℤ) (i : I),
        (E k q _ i ⊗ₜ[k] 1) * quasiFamily q C ν +
            (K k q _ ((RootDatum.rootLattice C).root i) ⊗ₜ[k] E k q _ i) *
              quasiFamily q C (ν - (RootDatum.rootLattice C).root i) =
          quasiFamily q C ν * (E k q _ i ⊗ₜ[k] 1) +
            quasiFamily q C (ν - (RootDatum.rootLattice C).root i) *
              (K k q _ (-(RootDatum.rootLattice C).root i) ⊗ₜ[k] E k q _ i)) ∧
      ∀ (ν : I →₀ ℤ) (i : I),
        (1 ⊗ₜ[k] F k q _ i) * quasiFamily q C ν +
            (F k q _ i ⊗ₜ[k] K k q _ (-(RootDatum.rootLattice C).root i)) *
              quasiFamily q C (ν - (RootDatum.rootLattice C).root i) =
          quasiFamily q C ν * (1 ⊗ₜ[k] F k q _ i) +
            quasiFamily q C (ν - (RootDatum.rootLattice C).root i) *
              (F k q _ i ⊗ₜ[k] K k q _ ((RootDatum.rootLattice C).root i)) := by
  have hr₁ : ∀ y ∈ Words.radical q C, Words.evalRev (fun j =>
      E k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) y = 0 :=
    fun y hy => by rw [Words.evalRev_tmul_one, hE y hy, TensorProduct.zero_tmul]
  have hr₂ : ∀ y ∈ Words.radical q C, Words.evalRev (fun j =>
      (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) j) y = 0 :=
    fun y hy => by rw [Words.evalRev_one_tmul, hF y hy, TensorProduct.tmul_zero]
  have h₂ : Triangular.IsPreRep (Words.preDatum q (RootDatum.rootLattice C))
      (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j)
      (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) j)
      (fun μ => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
        K k q (RootDatum.rootLattice C) μ) :=
    Words.isPreRep_map (Algebra.TensorProduct.includeRight :
      Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      isPreRep_generators
  have h₁ : Triangular.IsPreRep (Words.preDatum q (RootDatum.rootLattice C))
      (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))
      (fun j => F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))
      (fun μ => K k q (RootDatum.rootLattice C) μ ⊗ₜ[k]
        (1 : Uq k q (RootDatum.rootLattice C))) :=
    Words.isPreRep_map (Algebra.TensorProduct.includeLeft :
      Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      isPreRep_generators
  -- the degrees `ν` and `ν - α_i` are degrees of multisets together, or `i` is not in `ν`
  have hcase : ∀ (ν : I →₀ ℤ) (i : I),
      (∃ m : Multiset I, ν = multisetRoot C (i ::ₘ m) ∧
        ν - (RootDatum.rootLattice C).root i = multisetRoot C m) ∨
      (∃ m : Multiset I, ν = multisetRoot C m ∧ i ∉ m ∧
        ∀ m' : Multiset I, multisetRoot C m' ≠ ν - (RootDatum.rootLattice C).root i) ∨
      ((∀ m : Multiset I, multisetRoot C m ≠ ν) ∧
        ∀ m' : Multiset I, multisetRoot C m' ≠ ν - (RootDatum.rootLattice C).root i) := by
    intro ν i
    by_cases h1 : ∃ m : Multiset I, multisetRoot C m = ν
    · obtain ⟨m, rfl⟩ := h1
      by_cases hi : i ∈ m
      · refine Or.inl ⟨m.erase i, by rw [Multiset.cons_erase hi], ?_⟩
        conv_lhs => rw [← Multiset.cons_erase hi, multisetRoot_cons]
        abel
      · refine Or.inr (Or.inl ⟨m, rfl, hi, fun m' hm' => ?_⟩)
        have h2 := congrArg (fun ν : I →₀ ℤ => ν i) hm'
        simp only [Finsupp.sub_apply, multisetRoot_apply, LatticeDatum.rootLattice_root,
          Finsupp.single_eq_same, Multiset.count_eq_zero_of_notMem hi] at h2
        omega
    · refine Or.inr (Or.inr ⟨fun m hm => h1 ⟨m, hm⟩, fun m' hm' => h1 ⟨i ::ₘ m', ?_⟩⟩)
      rw [multisetRoot_cons, hm']
      abel
  refine ⟨?_, fun ν => ?_, fun ν i => ?_, fun ν i => ?_⟩
  · have h0 : multisetRoot C (0 : Multiset I) = 0 := by simp [multisetRoot]
    rw [← h0, quasiFamily_multisetRoot, Words.quasiR_zero, map_one]
  · by_cases h1 : ∃ m : Multiset I, multisetRoot C m = ν
    · obtain ⟨m, rfl⟩ := h1
      rw [quasiFamily_multisetRoot]
      unfold Words.quasiR Words.canonSum
      have hb := (Words.exists_isDualPair q C (k := k) m).choose_spec.choose_spec.choose_spec
      rw [map_smul, map_sum]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ => ?_)
      rw [Words.evalRev_tmul_one, Words.evalRev_one_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, Algebra.TensorProduct.comm_tmul]
      exact Submodule.subset_span ⟨_, evalRev_mem_monomialSpan _ (hb.mem' s), _,
        evalRev_mem_monomialSpan _ (hb.mem s), rfl⟩
    · rw [quasiFamily_of_forall_ne fun m hm => h1 ⟨m, hm⟩]
      exact Submodule.zero_mem _
  · rcases hcase ν i with ⟨m, rfl, hm⟩ | ⟨m, rfl, hi, hm⟩ | ⟨h1, h2⟩
    · rw [hm, quasiFamily_multisetRoot, quasiFamily_multisetRoot]
      have h := congrArg (Algebra.TensorProduct.comm k (Uq k q (RootDatum.rootLattice C))
        (Uq k q (RootDatum.rootLattice C))) (Words.e_mul_quasiR_cons (q := q) (C := C)
        (e₁ := fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
          (1 : Uq k q (RootDatum.rootLattice C))) h₂
        (fun _ _ => Words.commute_one_tmul_tmul_one _ _)
        (fun _ _ => Words.commute_one_tmul_tmul_one _ _)
        (fun _ _ => (Words.commute_one_tmul_tmul_one _ _).symm) hr₁ hr₂
        (Words.cst_ne_zero hq i) m)
      simp only [map_sub, map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        Algebra.TensorProduct.comm_tmul] at h
      rw [← sub_eq_zero]
      rw [← sub_eq_zero] at h
      rw [← h]
      abel
    · rw [quasiFamily_of_forall_ne hm, zero_mul, mul_zero, add_zero, add_zero,
        quasiFamily_multisetRoot]
      have h := congrArg (Algebra.TensorProduct.comm k (Uq k q (RootDatum.rootLattice C))
        (Uq k q (RootDatum.rootLattice C))) (Words.e_mul_quasiR_of_notMem (q := q) (C := C)
        (e₁ := fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
          (1 : Uq k q (RootDatum.rootLattice C)))
        (f₂ := fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
          F k q (RootDatum.rootLattice C) j) h₂
        (fun _ _ => Words.commute_one_tmul_tmul_one _ _) hi)
      simpa only [map_mul, Algebra.TensorProduct.comm_tmul] using h
    · rw [quasiFamily_of_forall_ne h1, quasiFamily_of_forall_ne h2]
      simp
  · rcases hcase ν i with ⟨m, rfl, hm⟩ | ⟨m, rfl, hi, hm⟩ | ⟨h1, h2⟩
    · rw [hm, quasiFamily_multisetRoot, quasiFamily_multisetRoot]
      have h := congrArg (Algebra.TensorProduct.comm k (Uq k q (RootDatum.rootLattice C))
        (Uq k q (RootDatum.rootLattice C))) (Words.quasiR_cons_mul_f (q := q) (C := C)
        (f₂ := fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
          F k q (RootDatum.rootLattice C) j) h₁
        (fun _ _ => (Words.commute_one_tmul_tmul_one _ _).symm)
        (fun _ _ => (Words.commute_one_tmul_tmul_one _ _).symm)
        (fun _ _ => (Words.commute_one_tmul_tmul_one _ _).symm) hr₁ hr₂
        (Words.cst_ne_zero hq i) m)
      simp only [map_sub, map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        Algebra.TensorProduct.comm_tmul] at h
      rw [← sub_eq_zero, ← neg_eq_zero]
      rw [← sub_eq_zero] at h
      rw [← h]
      abel
    · rw [quasiFamily_of_forall_ne hm, zero_mul, mul_zero, add_zero, add_zero,
        quasiFamily_multisetRoot]
      have h := congrArg (Algebra.TensorProduct.comm k (Uq k q (RootDatum.rootLattice C))
        (Uq k q (RootDatum.rootLattice C))) (Words.quasiR_mul_f_of_notMem (q := q) (C := C)
        (e₁ := fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
          (1 : Uq k q (RootDatum.rootLattice C)))
        (f₂ := fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
          F k q (RootDatum.rootLattice C) j) h₁
        (fun _ _ => (Words.commute_one_tmul_tmul_one _ _).symm) hi)
      simpa only [map_mul, Algebra.TensorProduct.comm_tmul] using h.symm
    · rw [quasiFamily_of_forall_ne h1, quasiFamily_of_forall_ne h2]
      simp

end canonical

end Uq

end QuantumGroup
