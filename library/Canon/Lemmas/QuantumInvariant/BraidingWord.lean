/-
The braiding of two weight modules of a quantum group does not depend on the reduced word.
-/
import Canon.Lemmas.QuantumInvariant.BraidingTwoModules
import Canon.Lemmas.QuantumGroup.QuantumWeyl.SemisimpleDescent

/-!
# The braiding of two weight modules and the reduced word

Let `V` and `W` be matrix modules of the quantum group `Uq K (s ^ D) (RootDatum.rootLattice C)`,
given by `ρ` and `ρ'`, at a parameter that is not a root of unity.  The braiding
`QuantumGroup.braiding C s ρ ρ' w : V ⊗ W → W ⊗ V` is written along a reduced word `w` of the
longest element of the Weyl group.

* `QuantumGroup.singularSpan C s ρ`: the subspace of a module spanned by the vectors
  `F_{i₁}^(t₁) ⋯ F_{i_r}^(t_r) x` with `x` a singular weight vector.
* `QuantumGroup.braiding_eq_of_isLongestWord_of_singularSpan`: the braiding does not depend on
  `w` when `V` is the sum of its weight spaces and `W` is the sum of its weight spaces and is
  generated over the lowering operators by its singular weight vectors.
* `QuantumGroup.singularSpan_eq_top`: over a field in which `2 ≠ 0`, every module that is the sum
  of its weight spaces is generated in this way (complete reducibility).
* `QuantumGroup.braiding_eq_of_isLongestWord`: hence over such a field the braiding of two
  modules that are the sums of their weight spaces does not depend on the reduced word.

`QuantumGroup.braiding_eq_of_isLongestWord_of_iSup_weightVectors` is the case of a module `W`
given as a sum of pairwise different highest weight modules in an adapted basis; here there is
no condition on multiplicities or on the basis.
-/

open scoped Kronecker

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
  (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K)

/-! ### Generation by singular vectors -/

/-- The subspace of the module `ρ` spanned by the vectors `F_{i₁}^(t₁) ⋯ F_{i_r}^(t_r) x`, for
the monomials `fMono` in the divided powers of the lowering operators and the singular weight
vectors `x`. -/
def singularSpan : Submodule K (ι → K) :=
  Submodule.span K {y | ∃ (l : List (I × ℕ)) (ν : I → ℤ) (x : ι → K),
    IsWeightVector C s ρ ν x ∧ IsSingular C s ρ x ∧ y = (ρ (fMono C s l)).mulVec x}

variable {C s ρ ρ'}

/-- A singular weight vector lies in `singularSpan`. -/
theorem mem_singularSpan_of_isSingular {ν : I → ℤ} {x : ι → K} (hx : IsWeightVector C s ρ ν x)
    (hxs : IsSingular C s ρ x) : x ∈ singularSpan C s ρ :=
  Submodule.subset_span ⟨[], ν, x, hx, hxs, by rw [fMono_nil, map_one, Matrix.one_mulVec]⟩

/-- The subspace `singularSpan` is stable under the lowering operators. -/
theorem F_mulVec_mem_singularSpan (i : I) {y : ι → K} (hy : y ∈ singularSpan C s ρ) :
    (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec y ∈ singularSpan C s ρ := by
  have h : singularSpan C s ρ ≤ (singularSpan C s ρ).comap
      (Matrix.mulVecLin (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, ν, x, hx, hxs, rfl⟩
    refine Submodule.subset_span ⟨(i, 0) :: l, ν, x, hx, hxs, ?_⟩
    rw [Matrix.mulVecLin_apply, fMono_cons, dividedPowerB, qFactorial_one, Ring.inverse_one,
      one_smul, zero_add, pow_one, map_mul, Matrix.mulVec_mulVec]
  exact h hy

/-- The tensor `t ⊗ y` of two vectors, as a linear function of `y`. -/
private def pureRight {X : Type*} (t : X → K) : (ι → K) →ₗ[K] (X × ι → K) where
  toFun y := fun p => t p.1 * y p.2
  map_add' y y' := by
    funext p
    simp [mul_add]
  map_smul' a y := by
    funext p
    simp [mul_left_comm]

/-- The tensor `x ⊗ y` of two vectors, as a linear function of `x`. -/
private def pureLeft {X : Type*} (y : X → K) : (ι → K) →ₗ[K] (ι × X → K) where
  toFun x := fun p => x p.1 * y p.2
  map_add' x x' := by
    funext p
    simp [add_mul]
  map_smul' a x := by
    funext p
    simp [mul_assoc]

/-- **Generation of a tensor product.**  Let `V` be a module generated over the lowering
operators by its singular weight vectors, and let `Φ i` be matrices on a second space with basis
`X`.  A subspace of the tensor product of the two spaces that contains the vectors `t ⊗ z` with
`z` a singular weight vector of `V` and is stable under the operators
`Φ i ⊗ K_i⁻¹ + 1 ⊗ F_i` is the whole tensor product. -/
theorem tensor_induction_of_singularSpan (hρ : singularSpan C s ρ = ⊤) {X : Type*} [Fintype X]
    [DecidableEq X] (Φ : I → Matrix X X K) (W : Submodule K (X × ι → K))
    (hW : ∀ (t : X → K) (z : ι → K) (ν : I → ℤ), IsWeightVector C s ρ ν z → IsSingular C s ρ z →
      (fun p : X × ι => t p.1 * z p.2) ∈ W)
    (hF : ∀ i, ∀ T ∈ W,
      (Φ i ⊗ₖ ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
        (1 : Matrix X X K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec T ∈ W) :
    W = ⊤ := by
  classical
  -- the weight vectors `y` with `t ⊗ y ∈ W` for all `t`, and their span `P`
  set G : Set (ι → K) := {y | (∃ μ, IsWeightVector C s ρ μ y) ∧
    ∀ t : X → K, pureRight t y ∈ W} with hG
  have hP : ∀ y ∈ Submodule.span K G, ∀ t : X → K, pureRight t y ∈ W := by
    intro y hy t
    have h : Submodule.span K G ≤ W.comap (pureRight t) := Submodule.span_le.2 fun y hy => hy.2 t
    exact h hy
  -- `P` is stable under the lowering operators
  have hFG : ∀ i, ∀ y ∈ Submodule.span K G,
      (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec y ∈ Submodule.span K G := by
    intro i y hy
    have h : Submodule.span K G ≤ (Submodule.span K G).comap
        (Matrix.mulVecLin (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))) := by
      refine Submodule.span_le.2 ?_
      rintro y ⟨⟨μ, hμ⟩, hy⟩
      refine Submodule.subset_span ⟨⟨_, F_mulVec_mem_weightVectors (ρ := ρ) hμ i⟩, fun t => ?_⟩
      have h1 := hF i _ (hy t)
      have h2 : (Φ i ⊗ₖ ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix X X K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec
            (pureRight t y) =
          (((s ^ C.index) ^ (∑ j, (-Finsupp.single i (1 : ℤ)) j * ((C.d j : ℤ) * μ j)) : Kˣ) : K) •
              pureRight ((Φ i).mulVec t) y +
            pureRight t ((ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec y) := by
        change Matrix.mulVec _ (fun p : X × ι => t p.1 * y p.2) =
          _ • (fun p : X × ι => (Φ i).mulVec t p.1 * y p.2) +
            fun p : X × ι => t p.1 *
              (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec y p.2
        rw [Matrix.add_mulVec, kronecker_mulVec_pure, kronecker_mulVec_pure, Matrix.one_mulVec,
          K_mulVec_of_mem_weightVectors (ρ := ρ) hμ]
        funext p
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h2] at h1
      exact (Submodule.add_mem_iff_right _ (W.smul_mem _ (hy _))).1 h1
    exact h hy
  have hpow : ∀ (i : I) (n : ℕ), ∀ y ∈ Submodule.span K G,
      (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i ^ n)).mulVec y ∈
        Submodule.span K G := by
    intro i n
    induction n with
    | zero =>
      intro y hy
      rwa [pow_zero, map_one, Matrix.one_mulVec]
    | succ n ih =>
      intro y hy
      rw [pow_succ', map_mul, ← Matrix.mulVec_mulVec]
      exact hFG i _ (ih y hy)
  have hmono : ∀ (l : List (I × ℕ)), ∀ y ∈ Submodule.span K G,
      (ρ (fMono C s l)).mulVec y ∈ Submodule.span K G := by
    intro l
    induction l with
    | nil =>
      intro y hy
      rwa [fMono_nil, map_one, Matrix.one_mulVec]
    | cons p l ih =>
      intro y hy
      rw [fMono_cons, map_mul, ← Matrix.mulVec_mulVec, dividedPowerB, map_smul,
        Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (hpow p.1 _ _ (ih y hy))
  have htop : Submodule.span K G = ⊤ := by
    rw [eq_top_iff, ← hρ, singularSpan, Submodule.span_le]
    rintro _ ⟨l, ν, x, hx, hxs, rfl⟩
    exact hmono l _ (Submodule.subset_span ⟨⟨ν, hx⟩, fun t => hW t x ν hx hxs⟩)
  -- every vector is a sum of tensors `e_a ⊗ y`
  rw [eq_top_iff]
  intro T _
  have hT : T = ∑ a : X, pureRight (Pi.single a (1 : K)) fun b => T (a, b) := by
    funext p
    rw [Finset.sum_apply, Finset.sum_eq_single p.1]
    · simp [pureRight]
    · intro a _ ha
      simp [pureRight, Pi.single_eq_of_ne (Ne.symm ha)]
    · intro h
      exact absurd (Finset.mem_univ p.1) h
  rw [hT]
  exact W.sum_mem fun a _ => hP _ (htop ▸ Submodule.mem_top) _

/-! ### Uniqueness of the braiding of two modules -/

/-- **Uniqueness of the braiding of two modules.**  Let `V` be the sum of its weight spaces and
let `W` be generated over the lowering operators by its singular weight vectors.  Two matrices
from `V ⊗ W` to `W ⊗ V` that carry the action of every `F_i` on `V ⊗ W` to its action on `W ⊗ V`
and take the same values on the vectors `z ⊗ y`, for `z` a weight vector of `V` and `y` a
singular weight vector of `W`, are equal. -/
theorem eq_of_mul_tensorF_of_mulVec_of_singularSpan (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    (hρ' : singularSpan C s ρ' = ⊤) {c c' : Matrix (ι' × ι) (ι × ι') K}
    (hc : ∀ i, c *
        (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι ι K) ⊗ₖ ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) =
      (ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι' ι' K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) * c)
    (hc' : ∀ i, c' *
        (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι ι K) ⊗ₖ ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) =
      (ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι' ι' K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) * c')
    (h : ∀ (κ ν : I → ℤ) (z : ι → K) (y : ι' → K), IsWeightVector C s ρ κ z →
      IsWeightVector C s ρ' ν y → IsSingular C s ρ' y →
        c.mulVec (fun p : ι × ι' => z p.1 * y p.2) =
          c'.mulVec (fun p : ι × ι' => z p.1 * y p.2)) :
    c = c' := by
  have hker : LinearMap.ker (Matrix.mulVecLin (c - c')) = ⊤ := by
    refine tensor_induction_of_singularSpan hρ'
      (fun i => ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) _ ?_ ?_
    · intro x y ν hy hys
      -- the vectors `x` with `(c - c') (x ⊗ y) = 0` form a subspace containing the weight spaces
      have hle : (⨆ μ, weightVectors C s ρ μ) ≤
          (LinearMap.ker (Matrix.mulVecLin (c - c'))).comap (pureLeft y) := by
        refine iSup_le fun κ x hx => ?_
        change (c - c').mulVec (fun p : ι × ι' => x p.1 * y p.2) = 0
        rw [Matrix.sub_mulVec, h κ ν x y hx hy hys, sub_self]
      exact hle (hW ▸ Submodule.mem_top)
    · intro i t ht
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ht ⊢
      rw [Matrix.mulVec_mulVec, Matrix.sub_mul, hc i, hc' i, ← Matrix.mul_sub,
        ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_zero]
  have h0 : c - c' = 0 := by
    apply Matrix.mulVec_injective
    funext t
    have ht : t ∈ LinearMap.ker (Matrix.mulVecLin (c - c')) := by
      rw [hker]
      exact Submodule.mem_top
    rw [Matrix.zero_mulVec]
    exact LinearMap.mem_ker.1 ht
  exact sub_eq_zero.1 h0

/-- **The braiding of two modules does not depend on the reduced word.**  Let `V`, given by
`ρ`, and `W`, given by `ρ'`, be the sums of their weight spaces, at a parameter that is not a
root of unity, and let `W` be generated over the lowering operators by its singular weight
vectors.  The braidings `V ⊗ W → W ⊗ V` along any two reduced words of the longest element of
the Weyl group are equal. -/
theorem braiding_eq_of_isLongestWord_of_singularSpan
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤) (hρ' : singularSpan C s ρ' = ⊤) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    braiding C s ρ ρ' w = braiding C s ρ ρ' w' := by
  refine eq_of_mul_tensorF_of_mulVec_of_singularSpan hW hρ'
    (braiding_mul_tensorF hq hW hW' hw) (braiding_mul_tensorF hq hW hW' hw') ?_
  intro κ ν z y hz hy hys
  rw [braiding_mulVec_of_isSingular hq hW hW' hw hz hy hys,
    braiding_mulVec_of_isSingular hq hW hW' hw' hz hy hys]

/-! ### Complete reducibility: every weight module is generated by singular vectors -/

omit [DecidableEq I] in
/-- In a finite-dimensional module of the quantum group of the root lattice, over a field in which
`2 ≠ 0`, for a Cartan datum of finite type and `q` not a root of unity, the vectors
`F_{j₁} ⋯ F_{jₙ} x` with `x` killed by all the `E_i` span the module. -/
theorem Uq.span_prod_F_apply_eq_top {k : Type*} [Field k] {q : kˣ} {V : Type*} [AddCommGroup V]
    [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V] [FiniteDimensional k V]
    (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Submodule.span k {v : V | ∃ (w : List I) (x : V),
      (∀ i, Uq.E k q (RootDatum.rootLattice C) i • x = 0) ∧
      v = (w.map fun i => Uq.rep q (RootDatum.rootLattice C) V
        (Uq.F k q (RootDatum.rootLattice C) i)).prod x} = ⊤ := by
  have hR : AddSubgroup.closure (Set.range (RootDatum.rootLattice C).root) = ⊤ :=
    addSubgroup_closure_range_single_one I
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ Submodule.span (Uq k q (RootDatum.rootLattice C))
      {v : V | ∃ c m, Uq.IsPrimitive q (RootDatum.rootLattice C) v c m} := by
    rw [Uq.span_isPrimitive_eq_top_of_two_ne_zero h2 hC hq hR]
    exact Submodule.mem_top
  refine Submodule.span_mono ?_ (Uq.PrimitiveWord.mem_span_range_toVec hR hy)
  rintro _ ⟨a, rfl⟩
  exact ⟨a.word, a.vec, a.isPrimitive.E_smul, rfl⟩

/-- Over a field in which `2 ≠ 0`, for a Cartan datum of finite type and a parameter that is not a
root of unity, a matrix module that is the sum of its weight spaces is generated over the lowering
operators by its singular weight vectors. -/
theorem singularSpan_eq_top (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    singularSpan C s ρ = ⊤ := by
  classical
  have hfd : FiniteDimensional K (RepModule (columnRep ρ)) :=
    inferInstanceAs (FiniteDimensional K (ι → K))
  -- a vector killed by the `E_i` is a sum of singular weight vectors
  have hsing : ∀ x : ι → K,
      (∀ i, (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec x = 0) →
        x ∈ singularSpan C s ρ := by
    intro x hx
    have hfin := finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW
    have hsum : x = ∑ μ ∈ hfin.toFinset, (weightProj C s ρ μ).mulVec x := by
      rw [← Matrix.sum_mulVec, ← finsum_eq_sum_of_support_subset _ (by
        intro μ hμ
        exact (Set.Finite.mem_toFinset _).2 hμ), finsum_weightProj hq hW, Matrix.one_mulVec]
    rw [hsum]
    refine Submodule.sum_mem _ fun μ _ =>
      mem_singularSpan_of_isSingular (weightProj_mulVec_mem μ x) fun i => ?_
    rw [Matrix.mulVec_mulVec, E_mul_weightProj hq hW, ← Matrix.mulVec_mulVec, hx i,
      Matrix.mulVec_zero]
  -- the words in the `F_i` applied to such vectors stay in the span
  have hword : ∀ (w : List I) (x : RepModule (columnRep ρ)),
      (∀ i, Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i • x = 0) →
        (RepModule.of (columnRep ρ)).symm
          ((w.map fun i => Uq.rep (s ^ C.index) (RootDatum.rootLattice C)
            (RepModule (columnRep ρ)) (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).prod
              x) ∈ singularSpan C s ρ := by
    intro w x hx
    induction w with
    | nil =>
      rw [List.map_nil, List.prod_nil, Module.End.one_apply]
      refine hsing _ fun i => ?_
      have h := hx i
      rw [RepModule.smul_def] at h
      exact (columnRep_apply ρ _ _).symm.trans h
    | cons j w ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Uq.rep_apply, RepModule.smul_def]
      have h := F_mulVec_mem_singularSpan j ih
      rw [← columnRep_apply] at h
      exact h
  have hspan := Uq.span_prod_F_apply_eq_top (V := RepModule (columnRep ρ)) h2 hC hq
  have hall : ∀ v ∈ Submodule.span K {v : RepModule (columnRep ρ) | ∃ (w : List I)
      (x : RepModule (columnRep ρ)),
        (∀ i, Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i • x = 0) ∧
        v = (w.map fun i => Uq.rep (s ^ C.index) (RootDatum.rootLattice C)
          (RepModule (columnRep ρ)) (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).prod x},
        (RepModule.of (columnRep ρ)).symm v ∈ singularSpan C s ρ := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, x, hx, rfl⟩ := hv
      exact hword w x hx
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      rw [map_add]
      exact Submodule.add_mem _ hu hv
    | smul a u _ hu =>
      rw [map_smul]
      exact Submodule.smul_mem _ a hu
  rw [eq_top_iff]
  intro y _
  exact hall (RepModule.of (columnRep ρ) y) (hspan ▸ Submodule.mem_top)

/-- **The braiding of two weight modules does not depend on the reduced word.**  Over a field in
which `2 ≠ 0`, at a parameter that is not a root of unity, let `V` and `W` be matrix modules that
are the sums of their weight spaces.  The braidings `V ⊗ W → W ⊗ V` along any two reduced words of
the longest element of the Weyl group are equal. -/
theorem braiding_eq_of_isLongestWord (h2 : (2 : K) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤) {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') : braiding C s ρ ρ' w = braiding C s ρ ρ' w' :=
  braiding_eq_of_isLongestWord_of_singularSpan hq hW hW'
    (singularSpan_eq_top h2 hw.isFiniteType hq hW') hw hw'

end QuantumGroup
