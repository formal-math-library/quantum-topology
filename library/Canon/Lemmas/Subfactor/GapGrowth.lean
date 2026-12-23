import Canon.Lemmas.Subfactor.TensorPowerRank
import Canon.Lemmas.Subfactor.TensorPowerSlot
import Canon.Lemmas.Subfactor.CentralVectors

/-!
# Growth of the central vectors of the tensor powers at finite depth

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` of `N`-`N` bimodules, a
finite dual basis `b`, `bs` of `M` over `N` of index `r`, and a trace preserved by `E`, such
that the tensor powers `Y_k = M ⊗_N ⋯ ⊗_N M` (with `k + 1` factors) are semisimple `N`-`N`
bimodules with positive ranks. If `N` has finite depth and `r > 4`, the space of central vectors
of some `Y_k` has dimension more than `4 ^ (k + 1)`.

## Main definitions

* `Subfactor.TensorPowerSucc.bimodHom N a c`: the maps of `N`-`N` bimodules from `Y_a` to `Y_c`,
  as a subspace of the linear maps.
* `Subfactor.TensorPowerSucc.rotate`: the rotation `f ↦ (y ↦ ∑ j, f (y ⊗ b j) ⊗ bs j)`, from
  the linear maps `Y_(a + 1) → Y_c` to the linear maps `Y_a → Y_(c + 1)`.

## Main results

* `Subfactor.TensorPowerSucc.rank_bimodHom_le`: the rotations embed the maps of bimodules
  `Y_a → Y_c` into the central vectors of `Y_(a + c + 1)`.
* `Subfactor.TensorPowerSucc.hasRightRank_tensorPowerSucc`: the rank of `Y_k` is `r ^ k` times
  the rank of `M`.
* `Subfactor.TensorPowerSucc.exists_le_finrank_linearMap`: at finite depth the ranks of the
  irreducible bimodules are bounded, so some irreducible bimodule has multiplicity at least a
  fixed multiple of `r ^ k` in `Y_k`.
* `Subfactor.TensorPowerSucc.exists_lt_rank_central`: the growth of the central vectors.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M]

namespace TensorPowerSucc

variable (N : Subalgebra ℂ M)

section Rotate

variable {N}
variable {E : M →ₗ[ℂ] M} (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEN : ∀ x, E x ∈ N)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

/-- The element `∑ j, f (g (b j)) ⊗ bs j` of the tensor power with `c + 2` factors attached to
linear maps `g : M → Y` and `f : Y → Y'` into the tensor power with `c + 1` factors, as a linear
map in `f`. -/
noncomputable def casimir {a : ℕ} (c : ℕ) (g : M →ₗ[ℂ] TensorPowerSucc N a) :
    (TensorPowerSucc N a →ₗ[ℂ] TensorPowerSucc N c) →ₗ[ℂ] TensorPowerSucc N (c + 1) :=
  ∑ j, (snoc N c).flip (bs j) ∘ₗ LinearMap.applyₗ (g (b j))

/-- The element `∑ j, f (g (b j)) ⊗ bs j`. -/
theorem casimir_apply {a : ℕ} (c : ℕ) (g : M →ₗ[ℂ] TensorPowerSucc N a)
    (f : TensorPowerSucc N a →ₗ[ℂ] TensorPowerSucc N c) :
    casimir b bs c g f = ∑ j, snoc N c (f (g (b j))) (bs j) := by
  unfold casimir
  rw [LinearMap.sum_apply]
  rfl

include hEN hb hbs in
/-- An element `n` of `M` passes through `∑ j, f (g (b j)) ⊗ bs j`, when `g` and `f` commute
with the right multiplication by `N`: `∑ j, f (g (n b j)) ⊗ bs j = (∑ j, f (g (b j)) ⊗ bs j) n`. -/
theorem sum_snoc_map_mul {a c : ℕ} (g : M →ₗ[ℂ] TensorPowerSucc N a)
    (hg : ∀ n ∈ N, ∀ x, g (x * n) = rmul N a n (g x))
    (f : TensorPowerSucc N a →ₗ[ℂ] TensorPowerSucc N c)
    (hf : ∀ n ∈ N, ∀ y, f (rmul N a n y) = rmul N c n (f y)) (n : M) :
    ∑ j, snoc N c (f (g (n * b j))) (bs j) = rmul N (c + 1) n (casimir b bs c g f) := by
  have h1 : ∀ j, snoc N c (f (g (n * b j))) (bs j) =
      ∑ i, snoc N c (f (g (b i))) (E (bs i * n * b j) * bs j) := by
    intro j
    conv_lhs => rw [← hb (n * b j)]
    rw [map_sum, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg _ (hEN _), hf _ (hEN _), snoc_rmul N c (hEN _), mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm, casimir_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_sum, hbs (bs i * n), snoc_mul_right]

include hEN hb in
/-- The map `f ∘ g` is recovered from `∑ j, f (g (b j)) ⊗ bs j`:
`(id ⊗ E) ((∑ j, f (g (b j)) ⊗ bs j) x) = f (g x)`. -/
theorem expect_rmul_casimir {a c : ℕ} (g : M →ₗ[ℂ] TensorPowerSucc N a)
    (hg : ∀ n ∈ N, ∀ x, g (x * n) = rmul N a n (g x))
    (f : TensorPowerSucc N a →ₗ[ℂ] TensorPowerSucc N c)
    (hf : ∀ n ∈ N, ∀ y, f (rmul N a n y) = rmul N c n (f y)) (x : M) :
    expect N E hEl c (rmul N (c + 1) x (casimir b bs c g f)) = f (g x) := by
  have h1 : ∀ j, expect N E hEl c (rmul N (c + 1) x (snoc N c (f (g (b j))) (bs j))) =
      f (g (b j * E (bs j * x))) := by
    intro j
    rw [← snoc_mul_right, expect_snoc, hg _ (hEN _), hf _ (hEN _)]
  rw [casimir_apply, map_sum, map_sum, Finset.sum_congr rfl fun j _ => h1 j, ← map_sum,
    ← map_sum, hb]

/-- The rotation of a linear map `f` from the tensor power with `a + 2` factors to the one with
`c + 1` factors: the map `y ↦ ∑ j, f (y ⊗ b j) ⊗ bs j` from the tensor power with `a + 1`
factors to the one with `c + 2` factors. -/
noncomputable def rotate (a c : ℕ) :
    (TensorPowerSucc N (a + 1) →ₗ[ℂ] TensorPowerSucc N c) →ₗ[ℂ]
      TensorPowerSucc N a →ₗ[ℂ] TensorPowerSucc N (c + 1) :=
  ∑ j, LinearMap.llcomp ℂ (TensorPowerSucc N a) (TensorPowerSucc N c) (TensorPowerSucc N (c + 1))
      ((snoc N c).flip (bs j)) ∘ₗ
    LinearMap.lcomp ℂ (TensorPowerSucc N c) ((snoc N a).flip (b j))

/-- The rotation of `f` at `y` is `∑ j, f (y ⊗ b j) ⊗ bs j`. -/
theorem rotate_apply (a c : ℕ) (f : TensorPowerSucc N (a + 1) →ₗ[ℂ] TensorPowerSucc N c)
    (y : TensorPowerSucc N a) : rotate b bs a c f y = casimir b bs c (snoc N a y) f := by
  unfold rotate
  rw [LinearMap.sum_apply, LinearMap.sum_apply, casimir_apply]
  rfl

include hEN hb hbs in
/-- The rotation of a map of `N`-`N` bimodules is a map of `N`-`N` bimodules. -/
theorem rotate_mem {a c : ℕ} {f : TensorPowerSucc N (a + 1) →ₗ[ℂ] TensorPowerSucc N c}
    (hf : f ∈ bimodHom N (a + 1) c) : rotate b bs a c f ∈ bimodHom N a (c + 1) := by
  intro n hn y
  constructor
  · rw [rotate_apply, rotate_apply, casimir_apply, casimir_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [snoc_lmul, (hf n hn _).1, snoc_lmul]
  · rw [rotate_apply, rotate_apply, casimir_apply,
      ← sum_snoc_map_mul hEN b bs hb hbs (snoc N a y) (fun n' _ x => snoc_mul_right N a y x n') f
        (fun n' hn' z => (hf n' hn' z).2) n]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [snoc_rmul N a hn]

include hEl hEN hb in
/-- The rotation is one-to-one on the maps of `N`-`N` bimodules. -/
theorem eq_zero_of_rotate_eq_zero {a c : ℕ}
    {f : TensorPowerSucc N (a + 1) →ₗ[ℂ] TensorPowerSucc N c} (hf : f ∈ bimodHom N (a + 1) c)
    (h0 : rotate b bs a c f = 0) : f = 0 := by
  refine LinearMap.ext fun t => ?_
  induction t using snoc_induction with
  | snoc y x =>
    have h := expect_rmul_casimir hEl hEN b bs hb (snoc N a y)
      (fun n' _ x => snoc_mul_right N a y x n') f (fun n' hn' z => (hf n' hn' z).2) x
    rw [← rotate_apply, h0, LinearMap.zero_apply, map_zero, map_zero] at h
    rw [← h, LinearMap.zero_apply]
  | add s t hs ht =>
    rw [map_add, hs, ht, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      add_zero]

/-- The identification of `M` with the tensor power with one factor turns the multiplication on
the right into the right multiplication. -/
theorem zeroEquiv_symm_mul_right (x n : M) :
    (zeroEquiv N).symm (x * n) = rmul N 0 n ((zeroEquiv N).symm x) := by
  apply (zeroEquiv N).injective
  rw [LinearEquiv.apply_symm_apply, rmul_apply, zeroEquiv_tmul_smul, LinearEquiv.apply_symm_apply,
    one_mul]

/-- The identification of `M` with the tensor power with one factor turns the multiplication on
the left into the left multiplication. -/
theorem zeroEquiv_symm_mul_left (n x : M) :
    (zeroEquiv N).symm (n * x) = lmul N 0 n ((zeroEquiv N).symm x) := by
  apply (zeroEquiv N).injective
  rw [LinearEquiv.apply_symm_apply, lmul_apply, zeroEquiv_tmul_smul, LinearEquiv.apply_symm_apply,
    mul_one]

include hEN hb hbs in
/-- For a map `f` of `N`-`N` bimodules from `M` to a tensor power, the vector
`∑ j, f (b j) ⊗ bs j` is central. -/
theorem casimir_mem_central {c : ℕ} {f : TensorPowerSucc N 0 →ₗ[ℂ] TensorPowerSucc N c}
    (hf : f ∈ bimodHom N 0 c) :
    casimir b bs c (zeroEquiv N).symm.toLinearMap f ∈ central N (c + 1) := by
  intro n
  rw [← lmul_apply, ← rmul_apply,
    ← sum_snoc_map_mul hEN b bs hb hbs (zeroEquiv N).symm.toLinearMap
      (fun n' _ x => zeroEquiv_symm_mul_right x n') f (fun n' hn' z => (hf n' hn' z).2) (n : M),
    casimir_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← snoc_lmul, ← (hf n n.2 _).1]
  exact congrArg (fun z => snoc N c (f z) (bs j)) (zeroEquiv_symm_mul_left (n : M) (b j)).symm

include hEl hEN hb in
/-- A map `f` of `N`-`N` bimodules from `M` to a tensor power is determined by the vector
`∑ j, f (b j) ⊗ bs j`. -/
theorem eq_zero_of_casimir_eq_zero {c : ℕ} {f : TensorPowerSucc N 0 →ₗ[ℂ] TensorPowerSucc N c}
    (hf : f ∈ bimodHom N 0 c) (h0 : casimir b bs c (zeroEquiv N).symm.toLinearMap f = 0) :
    f = 0 := by
  refine LinearMap.ext fun t => ?_
  have h := expect_rmul_casimir hEl hEN b bs hb (zeroEquiv N).symm.toLinearMap
    (fun n' _ x => zeroEquiv_symm_mul_right x n') f (fun n' hn' z => (hf n' hn' z).2)
    (zeroEquiv N t)
  rw [h0, map_zero, map_zero] at h
  rw [LinearMap.zero_apply, h]
  exact congrArg f ((zeroEquiv N).symm_apply_apply t).symm

include hEl hEN hb hbs in
/-- The maps of `N`-`N` bimodules from the tensor power with `a + 1` factors to the one with
`c + 1` factors embed into the central vectors of the tensor power with `a + c + 2` factors:
a map `f` goes to `∑ f (b_{j_0} ⊗ ⋯ ⊗ b_{j_a}) ⊗ bs_{j_a} ⊗ ⋯ ⊗ bs_{j_0}`. -/
theorem rank_bimodHom_le (a c : ℕ) :
    Module.rank ℂ (bimodHom N a c) ≤ Module.rank ℂ (central N (a + c + 1)) := by
  induction a generalizing c with
  | zero =>
    have key : Module.rank ℂ (bimodHom N 0 c) ≤ Module.rank ℂ (central N (c + 1)) :=
      LinearMap.rank_le_of_injective
        (((casimir b bs c (zeroEquiv N).symm.toLinearMap).domRestrict (bimodHom N 0 c)).codRestrict
          (central N (c + 1)) fun f => casimir_mem_central hEN b bs hb hbs f.2)
        fun f f' h => Subtype.ext (sub_eq_zero.1 (eq_zero_of_casimir_eq_zero hEl hEN b bs hb
          (Submodule.sub_mem _ f.2 f'.2) (by
            rw [map_sub, sub_eq_zero]
            exact congrArg Subtype.val h)))
    rw [Nat.zero_add]
    exact key
  | succ a ih =>
    have key : Module.rank ℂ (bimodHom N (a + 1) c) ≤ Module.rank ℂ (bimodHom N a (c + 1)) :=
      LinearMap.rank_le_of_injective
        (((rotate b bs a c).domRestrict (bimodHom N (a + 1) c)).codRestrict
          (bimodHom N a (c + 1)) fun f => rotate_mem hEN b bs hb hbs f.2)
        fun f f' h => Subtype.ext (sub_eq_zero.1 (eq_zero_of_rotate_eq_zero hEl hEN b bs hb
          (Submodule.sub_mem _ f.2 f'.2) (by
            rw [map_sub, sub_eq_zero]
            exact congrArg Subtype.val h)))
    have h1 : a + 1 + c + 1 = a + (c + 1) + 1 := by omega
    rw [h1]
    exact key.trans (ih (c + 1))

end Rotate

/-- The maps of `N`-`N` bimodules from a tensor power into a sub-bimodule of a tensor power are
maps between the tensor powers. -/
theorem rank_linearMap_le_rank_bimodHom {k j : ℕ}
    (T : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)) :
    Module.rank ℂ (TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) ≤
      Module.rank ℂ (bimodHom N k j) := by
  have hl : ∀ (i : ℕ) {n : M} (hn : n ∈ N) (z : TensorPowerSucc N i),
      lmul N i n z = ((⟨n, hn⟩ : ↥N) ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • z := fun i n hn z => by
    rw [sub_tmul_smul, OneMemClass.coe_one, rmul_one]
  have hr : ∀ (i : ℕ) {n : M} (hn : n ∈ N) (z : TensorPowerSucc N i),
      rmul N i n z = ((1 : ↥N) ⊗ₜ[ℂ] op (⟨n, hn⟩ : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • z := fun i n hn z => by
    rw [sub_tmul_smul, OneMemClass.coe_one, lmul_one]
  let Φ : (TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) →ₗ[ℂ] ↥(bimodHom N k j) :=
    { toFun := fun f => ⟨(T.subtype.comp f).restrictScalars ℂ, fun n hn y => by
        constructor
        · show ((f (lmul N k n y) : ↥T) : TensorPowerSucc N j) =
            lmul N j n ((f y : ↥T) : TensorPowerSucc N j)
          rw [hl k hn, hl j hn, map_smul, Submodule.coe_smul]
        · show ((f (rmul N k n y) : ↥T) : TensorPowerSucc N j) =
            rmul N j n ((f y : ↥T) : TensorPowerSucc N j)
          rw [hr k hn, hr j hn, map_smul, Submodule.coe_smul]⟩
      map_add' := fun f f' => Subtype.ext (LinearMap.ext fun y => rfl)
      map_smul' := fun c f => Subtype.ext (LinearMap.ext fun y => rfl) }
  refine LinearMap.rank_le_of_injective Φ fun f f' h => LinearMap.ext fun y => Subtype.ext ?_
  exact congrArg (fun g : ↥(bimodHom N k j) =>
    (g : TensorPowerSucc N k →ₗ[ℂ] TensorPowerSucc N j) y) h

section Growth

variable {N}
variable {E : M →ₗ[ℂ] M} (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n) (hEN : ∀ x, E x ∈ N)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x) {r : ℝ} (hr : 4 < r)
  (hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : M))
  (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
  (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl (traceRestrict N tr) (TensorPowerSucc N k))

/-- The sub-bimodule `T M` induced by the whole tensor power `T` with `k + 1` factors is the
whole tensor power with `k + 2` factors. -/
theorem induce_top (k : ℕ) :
    induce N (⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)) = ⊤ := by
  refine eq_top_iff.2 fun t _ => snoc_induction N (C := fun t => t ∈ induce N ⊤) t
    (fun y x => snoc_mem_induce Submodule.mem_top x) fun s t hs ht => Submodule.add_mem _ hs ht

include hEr hEN hb hbr htr htrE in
/-- The rank of the tensor power with `k + 1` factors is `r ^ k` times that of `M`. -/
theorem hasRightRank_tensorPowerSucc {ρ : ℝ}
    (h0 : HasRightRank (A := ↥N) N le_rfl (traceRestrict N tr) (TensorPowerSucc N 0) (ρ : ℂ))
    (k : ℕ) :
    HasRightRank (A := ↥N) N le_rfl (traceRestrict N tr) (TensorPowerSucc N k)
      ((r ^ k * ρ : ℝ) : ℂ) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact h0
  | succ k ih =>
    let g₁ : TensorPowerSucc N k ≃+
        ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)) :=
      { toFun := fun y => ⟨y, Submodule.mem_top⟩
        invFun := fun y => y.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have h1 : HasRightRank (A := ↥N) N le_rfl (traceRestrict N tr)
        ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)) ((r ^ k * ρ : ℝ) : ℂ) :=
      ih.of_addEquiv g₁ fun n x => rfl
    have h2 := hasRightRank_induce hEr hEN b bs hb hbr tr htr htrE
      (T := ⊤) (LinearMap.id.codRestrict ⊤ fun _ => Submodule.mem_top) (fun t => rfl) h1
    let g₂ : ↥(induce N (⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))) ≃+
        TensorPowerSucc N (k + 1) :=
      { toFun := fun t => t.1
        invFun := fun t => ⟨t, by rw [induce_top]; exact Submodule.mem_top⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have h3 := h2.of_addEquiv (hNQ' := le_refl N) g₂ fun n x => rfl
    have hc : ((r ^ (k + 1) * ρ : ℝ) : ℂ) = (r : ℂ) * ((r ^ k * ρ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hc]
    exact h3

include hEr hEN hb hbr htr htrE hX in
/-- At finite depth the multiplicity of some irreducible bimodule in the tensor power with
`k + 1` factors is at least a fixed multiple of `r ^ k`. -/
theorem exists_le_finrank_linearMap (hfd : IsFiniteDepth N) :
    ∃ (J : ℕ) (C : ℝ), 0 < C ∧ ∀ k : ℕ, ∃ (j : ℕ)
      (T : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)), j ≤ J ∧
      C * r ^ k ≤ Module.finrank ℂ (TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) := by
  classical
  obtain ⟨V, hV, Γ, -, X, hL, hbase⟩ := hfd
  have := Fintype.ofFinite V
  have hτ : ∀ a c : ↥N, traceRestrict N tr (a * c) = traceRestrict N tr (c * a) :=
    fun a c => htr a c
  -- the ranks of the labels
  have hd : ∀ v, ∃ d : ℝ, 0 < d ∧ ∀ T, X v = Sum.inl T →
      HasRightRank (A := ↥N) N le_rfl (traceRestrict N tr) T.2 (d : ℂ) := by
    intro v
    rcases hv : X v with T | S
    · have hT : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥T.2 := by
        have h1 := hL.1 v
        rw [hv] at h1
        exact h1
      obtain ⟨ρ, hρ, hrk⟩ := ((hX T.1.natPred).2.2 T.2 hT).2
      exact ⟨ρ, hρ, fun T' hT' => by
        cases Sum.inl.inj hT'
        exact hrk⟩
    · exact ⟨1, one_pos, fun T' hT' => by cases hT'⟩
  choose d hdpos hdl using hd
  -- the tensor power with one factor is not zero
  have hY0 : ∃ x : TensorPowerSucc N 0, x ≠ 0 := by
    rcases hb0 : X Γ.base with T | S
    · rw [hb0] at hbase
      obtain ⟨e⟩ := hbase
      have hT : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥T.2 := by
        have h1 := hL.1 Γ.base
        rw [hb0] at h1
        exact h1
      have : Nontrivial ↥T.2 := IsSimpleModule.nontrivial (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥T.2
      obtain ⟨x, hx⟩ := exists_ne (0 : ↥T.2)
      have hx' : ((e x : ↥(unitSubBimodule N N N).2) :
          TensorPower N (unitSubBimodule N N N).1) ≠ 0 :=
        fun h => hx (e.injective (Subtype.ext (by rw [h, map_zero]; rfl)))
      exact ⟨_, hx'⟩
    · rw [hb0] at hbase
      exact hbase.elim
  -- the rank of the tensor power with one factor
  obtain ⟨m0, S0, e0, ρ0, -, hρ0, -, hW0⟩ := (hX 0).exists_decomposition ⊤
  have h0 : HasRightRank (A := ↥N) N le_rfl (traceRestrict N tr) (TensorPowerSucc N 0)
      ((∑ i, ρ0 i : ℝ) : ℂ) := hW0.congr Submodule.topEquiv
  have hρ0pos : 0 < ∑ i, ρ0 i := by
    refine Finset.sum_pos (fun i _ => hρ0 i) ?_
    by_contra hne
    have hemp : IsEmpty (Fin m0) := ⟨fun i => hne ⟨i, Finset.mem_univ i⟩⟩
    obtain ⟨x, hx⟩ := hY0
    have h1 : e0 ⟨x, Submodule.mem_top⟩ = e0 0 := Subsingleton.elim _ _
    exact hx (congrArg Subtype.val (e0.injective h1))
  have hDpos : 0 < ∑ v, d v :=
    Finset.sum_pos (fun v _ => hdpos v) ⟨Γ.base, Finset.mem_univ _⟩
  let lev : V → ℕ := fun v => Sum.elim (fun T : SubBimodule N N N => T.1.natPred) (fun _ => 0) (X v)
  refine ⟨Finset.univ.sup lev, (∑ i, ρ0 i) / ∑ v, d v, div_pos hρ0pos hDpos, fun k => ?_⟩
  -- the decomposition of the tensor power with `k + 1` factors
  obtain ⟨m, S, e, ρ, hS, hρ, hrk, hW⟩ := (hX k).exists_decomposition ⊤
  have hk := hasRightRank_tensorPowerSucc hEr hEN b bs hb hbr tr htr htrE h0 k
  have hsum : ∑ i, ρ i = r ^ k * ∑ i, ρ0 i :=
    Complex.ofReal_injective ((hW.congr Submodule.topEquiv).unique hτ hk)
  let Rel : Fin m → V → Prop := fun i w =>
    ∃ T : SubBimodule N N N, X w = Sum.inl T ∧ Nonempty (↥(S i) ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2)
  have hcount := (sum_card_mul_le Rel ρ d (fun i => (hρ i).le)
    (fun i w w' ⟨T, hT, ⟨e1⟩⟩ ⟨T', hT', ⟨e2⟩⟩ => hL.2.1 w w' (by
      rw [hT, hT']
      exact ⟨e1.symm.trans e2⟩))
    (fun i w ⟨T, hT, ⟨e1⟩⟩ => Complex.ofReal_injective
      ((hdl w T hT).unique hτ ((hrk i).congr (Y' := ↥T.2) e1))) Finset.univ).2 fun i => by
    obtain ⟨w, hw⟩ := hL.2.2.1 (Sum.inl ⟨k.succPNat, S i⟩) (hS i)
    rcases hXw : X w with T | S''
    · rw [hXw] at hw
      exact ⟨w, Finset.mem_univ w, T, hXw, hw⟩
    · rw [hXw] at hw
      exact hw.elim
  -- some label has a large multiplicity
  obtain ⟨w, -, hw⟩ : ∃ w ∈ (Finset.univ : Finset V),
      (∑ i, ρ0 i) / (∑ v, d v) * r ^ k * d w ≤ (Nat.card {i // Rel i w} : ℝ) * d w := by
    refine Finset.exists_le_of_sum_le ⟨Γ.base, Finset.mem_univ _⟩ ?_
    rw [hcount, hsum, ← Finset.mul_sum]
    field_simp
    exact le_refl _
  have hw' : (∑ i, ρ0 i) / (∑ v, d v) * r ^ k ≤ (Nat.card {i // Rel i w} : ℝ) :=
    le_of_mul_le_mul_right hw (hdpos w)
  rcases hXw : X w with T | S''
  · have hT : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥T.2 := by
      have h1 := hL.1 w
      rw [hXw] at h1
      exact h1
    have hsch := ((hX T.1.natPred).2.2 T.2 hT).1
    refine ⟨T.1.natPred, T.2, ?_, ?_⟩
    · have h1 : lev w = T.1.natPred := by
        show Sum.elim (fun T : SubBimodule N N N => T.1.natPred) (fun _ => 0) (X w) = _
        rw [hXw]
        rfl
      rw [← h1]
      exact Finset.le_sup (Finset.mem_univ w)
    · rw [Canon.finrank_linearMap_of_simple_decomposition (K := ℂ)
        (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (W := TensorPowerSucc N k) (S := fun i => ↥(S i))
        (T := ↥T.2) (Submodule.topEquiv.symm.trans e) hS hsch]
      refine hw'.trans (le_of_eq ?_)
      congr 1
      refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨?_, fun h => ⟨T, hXw, h⟩⟩)
      rintro ⟨T', hT', h⟩
      cases Sum.inl.inj (hXw.symm.trans hT')
      exact h
  · have h2 : IsEmpty {i // Rel i w} := ⟨fun ⟨i, T, hT, _⟩ => by
      rw [hXw] at hT
      cases hT⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero] at hw'
    exact ⟨0, ⊥, Nat.zero_le _, hw'.trans (Nat.cast_nonneg _)⟩

include hEl hEr hEN hb hbs hr hbr htr htrE hX in
/-- **Growth of the central vectors at finite depth.** For a subalgebra `N` of `M` of finite
depth with a bimodule map `E : M → N`, a finite dual basis of index `r > 4` and a trace
preserved by `E`, all of whose tensor powers are semisimple `N`-`N` bimodules with positive
ranks, the central vectors of some tensor power with `k + 1` factors span a space of dimension
more than `4 ^ (k + 1)`. -/
theorem exists_lt_rank_central (hfd : IsFiniteDepth N) :
    ∃ k : ℕ, ((4 ^ (k + 1) : ℕ) : Cardinal) < Module.rank ℂ (central N k) := by
  obtain ⟨J, C, hC, h⟩ := exists_le_finrank_linearMap hEr hEN b bs hb hbr tr htr htrE hX hfd
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((4 : ℝ) ^ (J + 2) / C)
    (show (1 : ℝ) < r / 4 by linarith)
  obtain ⟨j, T, hj, hle⟩ := h k
  have h1 : (4 : ℝ) ^ (k + j + 2) < C * r ^ k := by
    have h2 : (4 : ℝ) ^ (J + 2) < C * (r / 4) ^ k := by
      rwa [div_lt_iff₀ hC, mul_comm] at hk
    have h3 : (4 : ℝ) ^ (k + j + 2) ≤ 4 ^ (J + 2) * 4 ^ k := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : C * (r / 4) ^ k * 4 ^ k = C * r ^ k := by
      rw [mul_assoc, ← mul_pow, div_mul_cancel₀ r (by norm_num : (4 : ℝ) ≠ 0)]
    calc (4 : ℝ) ^ (k + j + 2) ≤ 4 ^ (J + 2) * 4 ^ k := h3
      _ < C * (r / 4) ^ k * 4 ^ k := mul_lt_mul_of_pos_right h2 (by positivity)
      _ = C * r ^ k := h4
  have h5 : 4 ^ (k + j + 1 + 1) <
      Module.finrank ℂ (TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) := by
    have h6 := h1.trans_le hle
    exact_mod_cast h6
  refine ⟨k + j + 1, ?_⟩
  calc ((4 ^ (k + j + 1 + 1) : ℕ) : Cardinal)
      < (Module.finrank ℂ (TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) : Cardinal) :=
        Nat.cast_lt.2 h5
    _ ≤ Module.rank ℂ (TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) :=
        Cardinal.natCast_toNat_le _
    _ ≤ Module.rank ℂ (bimodHom N k j) := rank_linearMap_le_rank_bimodHom N T
    _ ≤ Module.rank ℂ (central N (k + j + 1)) := rank_bimodHom_le hEl hEN b bs hb hbs k j

end Growth

end TensorPowerSucc

end Subfactor
