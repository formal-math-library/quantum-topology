/-
Local nilpotency of the positive root vectors on a Verma module of a quantum group, and the PBW
basis of the Verma module.
-/
import Canon.QuantumGroup.PBW
import Canon.QuantumGroup.Verma
import Canon.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.PBW.Theorem
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.Lemmas.QuantumGroup.HighestWeight.Weights
import Canon.Lemmas.QuantumGroup.HighestWeight.GradedAction
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Root vectors on Verma modules

Let `C` be a Cartan datum with a longest reduced word `w`, let `q` be a unit of a field `k` that
is not a root of unity, and let `M(λ)` be the Verma module of the quantized enveloping algebra of
the root lattice datum, of highest weight `λ` with coordinates `x`.

## Main results

* `QuantumGroup.VermaModuleB.exists_forall_pow_smul_eq_zero`,
  `QuantumGroup.VermaModuleB.exists_forall_posRootVector_pow_smul_eq_zero`: a homogeneous element
  whose degree is a non-zero sum of simple roots with non-negative coefficients, in particular a
  positive root vector, acts locally nilpotently on `M(λ)`.
* `QuantumGroup.VermaModuleB.posRootVector_pow_smul_vermaVac`: the positive root vectors kill
  the canonical generator.
* `QuantumGroup.VermaModuleB.linearIndependent_negPBWMonomial_smul_vermaVac`,
  `QuantumGroup.VermaModuleB.span_negPBWMonomial_smul_vermaVac`: the vectors `f^n η`, for the
  ordered monomials `f^n` in the negative root vectors, form a basis of `M(λ)`.
* `QuantumGroup.VermaModuleB.negPBWMonomial_smul_vermaVac_mem_weightSpace`: the vector `f^n η`
  has the weight `λ - ∑ r, n r • γ_r`.
* `QuantumGroup.exists_end_tmul_eq_finsum_pow_smul`: the operator `∑ c n • u ^ n ⊗ v ^ n` on the
  tensor square of a module on which `v` is locally nilpotent.
* `QuantumGroup.eq_of_repr_ne_zero_of_mem_weightSpace`: in a basis of weight vectors, a weight
  vector has non-zero coordinates only at the basis vectors of its weight.
* `QuantumGroup.CartanDatum.rootNorm_wordRoot`: `(γ_r, γ_r) = 2 d_i` for the letter `i` of a
  word at position `r`.
-/

open scoped TensorProduct

namespace QuantumGroup

/-- Let `u`, `v` be elements of an algebra acting on a module `V`, with `v` locally nilpotent.
For every sequence of scalars `c` there is an operator on `V ⊗ V` that sends `y ⊗ z` to the sum,
with finitely many non-zero terms, of the vectors `c n • (u ^ n • y ⊗ v ^ n • z)`. -/
theorem exists_end_tmul_eq_finsum_pow_smul {k A V : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] (c : ℕ → k) (u v : A)
    (hv : ∀ z : V, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → v ^ n • z = 0) :
    ∃ L : Module.End k (V ⊗[k] V), ∀ y z : V,
      (Function.support fun n : ℕ => c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z))).Finite ∧
      L (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z)) := by
  have hfin : ∀ y z : V,
      (Function.support fun n : ℕ => c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z))).Finite := by
    intro y z
    obtain ⟨N, hN⟩ := hv z
    refine (Finset.range N).finite_toSet.subset fun n hn => ?_
    by_contra h
    have hNn : N ≤ n := by simpa using h
    exact hn (by simp [hN n hNn])
  have h1 : ∀ y y' z : V, ∑ᶠ n : ℕ, c n • ((u ^ n • (y + y')) ⊗ₜ[k] (v ^ n • z)) =
      ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z)) +
        ∑ᶠ n : ℕ, c n • ((u ^ n • y') ⊗ₜ[k] (v ^ n • z)) := by
    intro y y' z
    rw [← finsum_add_distrib (hfin y z) (hfin y' z)]
    refine finsum_congr fun n => ?_
    rw [smul_add, TensorProduct.add_tmul, smul_add]
  have h2 : ∀ (a : k) (y z : V), ∑ᶠ n : ℕ, c n • ((u ^ n • (a • y)) ⊗ₜ[k] (v ^ n • z)) =
      a • ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z)) := by
    intro a y z
    rw [smul_finsum' _ (hfin y z)]
    refine finsum_congr fun n => ?_
    rw [smul_comm (u ^ n) a y, ← TensorProduct.smul_tmul', smul_comm]
  have h3 : ∀ y z z' : V, ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • (z + z'))) =
      ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z)) +
        ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z')) := by
    intro y z z'
    rw [← finsum_add_distrib (hfin y z) (hfin y z')]
    refine finsum_congr fun n => ?_
    rw [smul_add, TensorProduct.tmul_add, smul_add]
  have h4 : ∀ (a : k) (y z : V), ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • (a • z))) =
      a • ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z)) := by
    intro a y z
    rw [smul_finsum' _ (hfin y z)]
    refine finsum_congr fun n => ?_
    rw [smul_comm (v ^ n) a z, TensorProduct.tmul_smul, smul_comm]
  refine ⟨TensorProduct.lift (LinearMap.mk₂ k
    (fun y z => ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z))) h1 h2 h3 h4),
    fun y z => ⟨hfin y z, ?_⟩⟩
  rw [TensorProduct.lift.tmul]
  rfl


/-- A product of operators that fix a vector fixes it. -/
theorem list_prod_apply_eq_self {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    (l : List (Module.End k V)) (v : V) (h : ∀ f ∈ l, f v = v) : l.prod v = v := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [List.prod_cons, Module.End.mul_apply, ih fun g hg => h g (List.mem_cons_of_mem _ hg),
      h f List.mem_cons_self]

/-- The root of a word at a position has the square length of the simple root of the letter at
that position: `(γ_r, γ_r) = 2 d_i`. -/
theorem CartanDatum.rootNorm_wordRoot {I : Type*} [Fintype I] (C : CartanDatum I) (w : List I)
    (r : Fin w.length) : C.rootNorm ⇑(C.wordRoot w r) = 2 * (C.d (w.get r) : ℤ) := by
  rw [rootNorm_coe, wordRoot, latticeForm_wordProd, latticeForm_single_single, C.cartan_diag]
  ring

/-- The parameter `v_γ = q^((γ, γ)/2)` of the root of a word at position `r` is `q ^ d_i`, for the
letter `i` of the word at that position. -/
theorem CartanDatum.zpow_rootNorm_wordRoot_div_two {I : Type*} [Fintype I] (C : CartanDatum I)
    {G : Type*} [Group G] (q : G) (w : List I) (r : Fin w.length) :
    q ^ (C.rootNorm ⇑(C.wordRoot w r) / 2) = q ^ C.d (w.get r) := by
  rw [C.rootNorm_wordRoot, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast]

/-- Let `b` be a basis of a module of the quantum group of the root lattice made of weight
vectors, `b n` of the weight with coordinates `wt n`, and let `q` be not a root of unity.  A
vector of the weight with coordinates `z` has non-zero coordinates only at the `n` with
`wt n = z`. -/
theorem eq_of_repr_ne_zero_of_mem_weightSpace {I : Type*} {C : CartanDatum I} {k : Type*}
    [Field k] {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V] {ι : Type*} (b : Module.Basis ι k V)
    (wt : ι → I → ℤ)
    (hb : ∀ n, b n ∈ weightSpace q (RootDatum.rootLattice C) V (C.weight (wt n))) {z : I → ℤ}
    {y : V} (hy : y ∈ weightSpace q (RootDatum.rootLattice C) V (C.weight z)) {n : ι}
    (hn : b.repr y n ≠ 0) : wt n = z := by
  classical
  refine C.weight_injective (AddMonoidHom.ext fun μ => ?_)
  have key : (Finsupp.lapply n ∘ₗ b.repr.toLinearMap) ∘ₗ
      Algebra.lsmul k k V (Uq.K k q (RootDatum.rootLattice C) μ) =
      ((q ^ C.weight (wt n) μ : kˣ) : k) • (Finsupp.lapply n ∘ₗ b.repr.toLinearMap) := by
    refine b.ext fun m => ?_
    have hm : Uq.K k q (RootDatum.rootLattice C) μ • b m =
        ((q ^ C.weight (wt m) μ : kˣ) : k) • b m := hb m μ
    simp only [LinearMap.comp_apply, Algebra.lsmul_coe, LinearMap.smul_apply, hm, map_smul,
      LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hmn : m = n
    · subst hmn
      simp
    · simp [hmn]
  have h1 := LinearMap.congr_fun key y
  have h2 : Uq.K k q (RootDatum.rootLattice C) μ • y = ((q ^ C.weight z μ : kˣ) : k) • y := hy μ
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, LinearMap.smul_apply, h2, map_smul,
    LinearEquiv.coe_coe, Finsupp.lapply_apply, smul_eq_mul] at h1
  exact val_zpow_injective hq (mul_right_cancel₀ hn h1).symm

namespace VermaModuleB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- Powers of a homogeneous element of degree `γ` shift weights by multiples of `γ`. -/
theorem pow_smul_mem_weightSpace {V : Type*} [AddCommGroup V] [Module k V]
    [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]
    {γ : I →₀ ℤ} {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.gradedPart k q (RootDatum.rootLattice C) γ) {z : I → ℤ} {v : V}
    (hv : v ∈ weightSpace q (RootDatum.rootLattice C) V (C.weight z)) (n : ℕ) :
    u ^ n • v ∈ weightSpace q (RootDatum.rootLattice C) V
      (C.weight (z + (n : ℤ) • C.toWeight ⇑γ)) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    have h := Uq.smul_mem_weightSpace_of_mem_gradedPart hu ih
    rw [pow_succ', mul_smul]
    convert h using 2
    push_cast
    rw [add_smul, one_smul, add_assoc]

/-- In a Verma module of the root lattice datum of finite type, for `q` not a root of unity, a
homogeneous element whose degree is a non-zero sum of simple roots with non-negative coefficients
acts locally nilpotently. -/
theorem exists_forall_pow_smul_eq_zero (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (x : I → ℤ) {γ : I →₀ ℤ} (hγ : 0 ≤ γ) (hγ0 : γ ≠ 0)
    {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.gradedPart k q (RootDatum.rootLattice C) γ)
    (y : VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → u ^ n • y = 0 := by
  have hv := K_smul_vermaVac q (RootDatum.rootLattice C) (C.weight x)
  have hE := E_smul_vermaVac q (RootDatum.rootLattice C) (C.weight x)
  have hspan := span_vermaVac q (RootDatum.rootLattice C) (C.weight x)
  have htop := Uq.iSup_weightSpace_of_span (C := C) (q := q) (y := x)
    (v := vermaVac q (RootDatum.rootLattice C) (C.weight x)) hv hE hspan
  have hy : y ∈ ⨆ wt ∈ {wt : (I →₀ ℤ) →+ ℤ | ∃ ν : I → ℤ, 0 ≤ ν ∧ wt = C.weight (x - C.toWeight ν)},
      weightSpace q (RootDatum.rootLattice C)
        (VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) wt := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ γ i := by
    by_contra h
    push Not at h
    refine hγ0 (Finsupp.ext fun i => ?_)
    have h1 := h i
    have h2 : 0 ≤ γ i := hγ i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  induction hy using Submodule.iSup_induction' with
  | mem wt y hy =>
    by_cases hwt : wt ∈ {wt : (I →₀ ℤ) →+ ℤ | ∃ ν : I → ℤ, 0 ≤ ν ∧ wt = C.weight (x - C.toWeight ν)}
    · rw [iSup_pos hwt] at hy
      obtain ⟨ν, hν, rfl⟩ := hwt
      refine ⟨(ν i).toNat + 1, fun n hn => ?_⟩
      by_contra hne
      have hmem := pow_smul_mem_weightSpace hu hy n
      have hbot : weightSpace q (RootDatum.rootLattice C)
          (VermaModuleB q (RootDatum.rootLattice C) (C.weight x))
          (C.weight (x - C.toWeight ν + (n : ℤ) • C.toWeight ⇑γ)) ≠ ⊥ := fun h => hne (by
        rw [h] at hmem
        simpa using hmem)
      obtain ⟨ν', hν'⟩ := Uq.exists_of_weightSpace_ne_bot hq hv hE hspan hbot
      have h1 : C.toWeight (ν - (n : ℤ) • ⇑γ) = C.toWeight fun j => (ν'.count j : ℤ) := by
        rw [CartanDatum.toWeight_sub, CartanDatum.toWeight_smul]
        have h2 : x - C.toWeight ν + (n : ℤ) • C.toWeight ⇑γ
            = x - (C.toWeight ν - (n : ℤ) • C.toWeight ⇑γ) := by abel
        rw [h2] at hν'
        exact sub_right_injective hν'
      have h3 := congrFun (hC.toWeight_injective h1) i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3
      have h4 : (0 : ℤ) ≤ (ν'.count i : ℤ) := Int.natCast_nonneg _
      have h5 : (n : ℤ) ≤ (n : ℤ) * γ i := by nlinarith
      have h6 : (ν i).toNat + 1 ≤ n := hn
      have h7 := hν i
      simp only [Pi.zero_apply] at h7
      omega
    · rw [iSup_neg hwt] at hy
      rw [Submodule.mem_bot] at hy
      exact ⟨0, fun n _ => by rw [hy, smul_zero]⟩
  | zero => exact ⟨0, fun n _ => smul_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨Na, hNa⟩ := ha
    obtain ⟨Nb, hNb⟩ := hb
    exact ⟨max Na Nb, fun n hn => by
      rw [smul_add, hNa n (le_trans (le_max_left _ _) hn), hNb n (le_trans (le_max_right _ _) hn),
        add_zero]⟩

section LongestWord

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w) (x : I → ℤ)
include hq hw

/-- For a longest reduced word and `q` not a root of unity, every positive root vector acts
locally nilpotently on a Verma module. -/
theorem exists_forall_posRootVector_pow_smul_eq_zero (r : Fin w.length)
    (y : VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Uq.posRootVector k q C w r ^ n • y = 0 :=
  exists_forall_pow_smul_eq_zero (CartanDatum.IsLongestWord.isFiniteType C hw) hq x
    (CartanDatum.IsReducedWord.wordRoot_nonneg C hw.1 r) (C.wordRoot_ne_zero w r)
    ((Uq.pbw_basis_of_isLongestWord (CartanDatum.IsLongestWord.isFiniteType C hw) hq hw).1 r).1 y

/-- For a longest reduced word and `q` not a root of unity, a positive power of a positive root
vector kills the canonical generator of a Verma module. -/
theorem posRootVector_pow_smul_vermaVac (r : Fin w.length) {n : ℕ} (hn : n ≠ 0) :
    Uq.posRootVector k q C w r ^ n • vermaVac q (RootDatum.rootLattice C) (C.weight x) = 0 := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  have hv := K_smul_vermaVac q (RootDatum.rootLattice C) (C.weight x)
  have hE := E_smul_vermaVac q (RootDatum.rootLattice C) (C.weight x)
  have hspan := span_vermaVac q (RootDatum.rootLattice C) (C.weight x)
  have hmem := pow_smul_mem_weightSpace
    ((Uq.pbw_basis_of_isLongestWord hC hq hw).1 r).1 (z := x) hv n
  by_contra hne
  have hbot : weightSpace q (RootDatum.rootLattice C)
      (VermaModuleB q (RootDatum.rootLattice C) (C.weight x))
      (C.weight (x + (n : ℤ) • C.toWeight ⇑(C.wordRoot w r))) ≠ ⊥ := fun h => hne (by
    rw [h] at hmem
    exact (Submodule.mem_bot k).mp hmem)
  obtain ⟨ν', hν'⟩ := Uq.exists_of_weightSpace_ne_bot hq hv hE hspan hbot
  have h1 : C.toWeight ((n : ℤ) • ⇑(C.wordRoot w r) + fun j => (ν'.count j : ℤ)) = C.toWeight 0 := by
    rw [CartanDatum.toWeight_add, CartanDatum.toWeight_smul, CartanDatum.toWeight_zero]
    have h2 : x + (n : ℤ) • C.toWeight ⇑(C.wordRoot w r)
        = x - (-((n : ℤ) • C.toWeight ⇑(C.wordRoot w r))) := by abel
    rw [h2] at hν'
    have h3 := sub_right_injective hν'
    rw [← h3]
    abel
  have h4 := hC.toWeight_injective h1
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ C.wordRoot w r i := by
    by_contra h
    push Not at h
    refine C.wordRoot_ne_zero w r (Finsupp.ext fun i => ?_)
    have h1 := h i
    have h2 : 0 ≤ C.wordRoot w r i := CartanDatum.IsReducedWord.wordRoot_nonneg C hw.1 r i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h5 := congrFun h4 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h5
  have h6 : (0 : ℤ) ≤ (ν'.count i : ℤ) := Int.natCast_nonneg _
  have h7 : (1 : ℤ) ≤ (n : ℤ) := by
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact_mod_cast this
  nlinarith

/-- For a longest reduced word and `q` not a root of unity, the ordered monomials in the negative
root vectors, applied to the canonical generator, are linearly independent in a Verma module. -/
theorem linearIndependent_negPBWMonomial_smul_vermaVac :
    LinearIndependent k fun n : Fin w.length → ℕ =>
      Uq.negPBWMonomial k q C w n • vermaVac q (RootDatum.rootLattice C) (C.weight x) := by
  obtain ⟨b, hb⟩ :=
    (Uq.pbw_basis_of_isLongestWord (CartanDatum.IsLongestWord.isFiniteType C hw) hq hw).2.1
  let φ : Uq.negPart k q (RootDatum.rootLattice C) →ₗ[k]
      VermaModuleB q (RootDatum.rootLattice C) (C.weight x) :=
    { toFun := fun u => (u : Uq k q (RootDatum.rootLattice C)) •
        vermaVac q (RootDatum.rootLattice C) (C.weight x)
      map_add' := fun a b => by rw [AddMemClass.coe_add, add_smul]
      map_smul' := fun c a => by rw [SetLike.val_smul, smul_assoc, RingHom.id_apply] }
  have hφ : LinearMap.ker φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun u hu => ?_
    exact Subtype.ext (eq_zero_of_smul_vermaVac q (RootDatum.rootLattice C) (C.weight x) u.2 hu)
  have h := b.linearIndependent.map' φ hφ
  have hfun : (fun n : Fin w.length → ℕ => Uq.negPBWMonomial k q C w n •
      vermaVac q (RootDatum.rootLattice C) (C.weight x)) = φ ∘ b := by
    funext n
    change _ = (b n : Uq k q (RootDatum.rootLattice C)) •
      vermaVac q (RootDatum.rootLattice C) (C.weight x)
    rw [hb n]
    rfl
  rw [hfun]
  exact h

/-- For a longest reduced word and `q` not a root of unity, the ordered monomials in the negative
root vectors, applied to the canonical generator, span a Verma module. -/
theorem span_negPBWMonomial_smul_vermaVac :
    Submodule.span k (Set.range fun n : Fin w.length → ℕ =>
      Uq.negPBWMonomial k q C w n • vermaVac q (RootDatum.rootLattice C) (C.weight x)) = ⊤ := by
  obtain ⟨b, hb⟩ :=
    (Uq.pbw_basis_of_isLongestWord (CartanDatum.IsLongestWord.isFiniteType C hw) hq hw).2.1
  refine eq_top_iff.mpr fun m _ => ?_
  obtain ⟨u, hu, rfl⟩ := exists_smul_vermaVac_eq q (RootDatum.rootLattice C) (C.weight x) m
  have hmem : (⟨u, hu⟩ : Uq.negPart k q (RootDatum.rootLattice C)) ∈
      Submodule.span k (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  have key : ∀ z : Uq.negPart k q (RootDatum.rootLattice C), z ∈ Submodule.span k (Set.range b) →
      (z : Uq k q (RootDatum.rootLattice C)) • vermaVac q (RootDatum.rootLattice C) (C.weight x) ∈
        Submodule.span k (Set.range fun n : Fin w.length → ℕ =>
          Uq.negPBWMonomial k q C w n • vermaVac q (RootDatum.rootLattice C) (C.weight x)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n, rfl⟩ := hz
      refine Submodule.subset_span ⟨n, ?_⟩
      rw [hb n]
      rfl
    | zero =>
      rw [ZeroMemClass.coe_zero, zero_smul]
      exact Submodule.zero_mem _
    | add a b' _ _ ha hb' =>
      rw [AddMemClass.coe_add, add_smul]
      exact Submodule.add_mem _ ha hb'
    | smul c a _ ha =>
      rw [SetLike.val_smul, smul_assoc]
      exact Submodule.smul_mem _ c ha
  exact key ⟨u, hu⟩ hmem

end LongestWord

/-- The ordered monomial `f^n` in the negative root vectors of a word is homogeneous of degree
`-∑ r, n r • γ_r`. -/
theorem negPBWMonomial_mem_gradedPart (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) (n : Fin w.length → ℕ) :
    Uq.negPBWMonomial k q C w n ∈ Uq.gradedPart k q (RootDatum.rootLattice C)
      (-∑ r, (n r : ℤ) • C.wordRoot w r) := by
  have h1 : ∀ r : Fin w.length, Uq.negRootVector k q C w r ^ n r ∈
      Uq.gradedPart k q (RootDatum.rootLattice C) (n r • -C.wordRoot w r) := fun r =>
    SetLike.pow_mem_graded (n r) ((Uq.pbw_basis_of_isLongestWord hC hq hw).1 r).2
  have h2 := SetLike.list_prod_map_mem_graded (A := Uq.gradedPart k q (RootDatum.rootLattice C))
    (List.finRange w.length).reverse (fun r => n r • -C.wordRoot w r)
    (fun r => Uq.negRootVector k q C w r ^ n r) (fun r _ => h1 r)
  have h3 : Uq.negPBWMonomial k q C w n =
      ((List.finRange w.length).reverse.map fun r => Uq.negRootVector k q C w r ^ n r).prod := by
    rw [Uq.negPBWMonomial, List.ofFn_eq_map, List.map_reverse]
  have h4 : ((List.finRange w.length).reverse.map fun r => n r • -C.wordRoot w r).sum =
      -∑ r, (n r : ℤ) • C.wordRoot w r := by
    rw [List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_neg, natCast_zsmul]
  rw [h3, ← h4]
  exact h2

/-- For a longest reduced word and `q` not a root of unity, the vector `f^n v_λ` of the Verma
module of highest weight `x` has the weight `x - ∑ r, n r • γ_r`. -/
theorem negPBWMonomial_smul_vermaVac_mem_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) (x : I → ℤ) (n : Fin w.length → ℕ) :
    Uq.negPBWMonomial k q C w n • vermaVac q (RootDatum.rootLattice C) (C.weight x) ∈
      weightSpace q (RootDatum.rootLattice C)
        (VermaModuleB q (RootDatum.rootLattice C) (C.weight x))
        (C.weight (x - ∑ r, (n r : ℤ) • C.toWeight ⇑(C.wordRoot w r))) := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  have hv := K_smul_vermaVac q (RootDatum.rootLattice C) (C.weight x)
  have h := Uq.smul_mem_weightSpace_of_mem_gradedPart (negPBWMonomial_mem_gradedPart hC hq hw n)
    (z := x) hv
  have hsum : ∀ s : Finset (Fin w.length),
      C.toWeight ⇑(∑ r ∈ s, (n r : ℤ) • C.wordRoot w r) =
        ∑ r ∈ s, (n r : ℤ) • C.toWeight ⇑(C.wordRoot w r) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [CartanDatum.toWeight_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, CartanDatum.toWeight_add,
        ih, Finsupp.coe_smul, CartanDatum.toWeight_smul]
  rw [Finsupp.coe_neg, CartanDatum.toWeight_neg, hsum, ← sub_eq_add_neg] at h
  exact h

end VermaModuleB

end QuantumGroup
