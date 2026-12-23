/-
The torus part of the R-matrix with one leg in the quantum group at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.StatementNotions.GenusOne.HalfLoopFamily
import Canon.Lemmas.StatementNotions.GenusOne.HalfQuasiRMatrix

/-!
# The torus part of the R-matrix

The matrix of `R` on an object `V`, with the other leg in the quantum group `U`, is the
quasi-R-matrix times the torus part `κ = ∑ proj_x ⊗ K_(-x)`.  The torus part commutes with the
homogeneous tensors up to elements of the torus.

## Main definitions

* `StatementNotions.GenusOne.torusMatrix`: the torus part.

## Main results

* `HalfRMatrix.exists_lowerMatrix_eq`, `HalfRMatrix.exists_upperMatrix_eq`: the factorisations.
* `StatementNotions.GenusOne.torusMatrix_mul_tmul`: the torus part past a homogeneous tensor.
* `StatementNotions.GenusOne.torusMatrix_tensor`: the torus part on a tensor product.
-/

open CategoryTheory MonoidalCategory TensorProduct Finset
open QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.GenusOne

open Uq (latticeSpecialization)

/-- A finite sum is one over the levels of the degrees. -/
theorem exists_finsum_eq_sum_level {I ι M : Type*} [Finite I] [AddCommMonoid M] {f : ι → M}
    (hf : f.HasFiniteSupport) (d : ι → Multiset I) :
    ∃ N, (∀ s : Multiset I, N ≤ s.card → ∑ᶠ i : {i // d i = s}, f i = 0) ∧
      ∀ n, N ≤ n → ∑ᶠ i, f i =
        ∑ m ∈ range n, ∑ s ∈ Words.level I m, ∑ᶠ i : {i // d i = s}, f i := by
  classical
  let F : Finset ι := Set.Finite.toFinset hf
  have hF : Function.support f ⊆ F := fun i hi => (Set.Finite.mem_toFinset hf).2 hi
  have hs (s) : ∑ᶠ i : {i // d i = s}, f i = ∑ i ∈ F with d i = s, f i :=
    (finsum_subtype_eq_finsum_cond fun i => d i = s).trans
      (finsum_mem_eq_sum_filter f {i | d i = s} hf)
  have hlt (i) (hi : i ∈ F) : (d i).card < F.sup (fun i => (d i).card) + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (d i).card) hi)
  refine ⟨F.sup (fun i => (d i).card) + 1, fun s h => ?_, fun n hn => ?_⟩
  · rw [hs]
    refine Finset.sum_eq_zero fun i hi => absurd (hlt i (mem_filter.1 hi).1) (not_lt_of_ge ?_)
    rwa [(mem_filter.1 hi).2]
  · rw [finsum_eq_sum_of_support_subset f hF, ← Finset.sum_biUnion fun m _ n _ hmn =>
      Finset.disjoint_left.2 fun s hs hs' =>
        hmn ((Words.mem_level.1 hs).symm.trans (Words.mem_level.1 hs'))]
    simp only [hs]
    exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_biUnion.2
      ⟨_, Finset.mem_range.2 ((hlt i hi).trans_le hn), Words.mem_level.2 rfl⟩) f).symm

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The torus part of the R-matrix, with its first leg on `V`. -/
def torusMatrix (V : FreeLusztigRep G ℂ q) :
    Module.End ℂ V.obj.V ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q :=
  ∑ᶠ x, V.obj.proj x ⊗ₜ latticeSpecialization.K ℂ _ q (-x)

section Proj

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- Projections to different weight spaces multiply to zero. -/
theorem proj_mul_proj (V : LusztigRep G ℂ q) {x y : Λ} (h : x ≠ y) : V.proj x * V.proj y = 0 :=
  LinearMap.ext fun v => V.proj_of_mem_of_ne (V.proj_mem y v) h.symm

/-- Matrices that agree on the weight spaces are equal. -/
theorem ext_mul_proj {V : FreeLusztigRep G ℂ q} {X Y : Module.End ℂ V.obj.V ⊗[ℂ] B}
    (h : ∀ x, X * (V.obj.proj x ⊗ₜ 1) = Y * (V.obj.proj x ⊗ₜ 1)) : X = Y := by
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  have h1 : ∑ x ∈ S, V.obj.proj x ⊗ₜ (1 : B) = (1 : Module.End ℂ V.obj.V ⊗[ℂ] B) := by
    rw [← TensorProduct.sum_tmul, V.obj.sum_proj hS]
    rfl
  rw [← mul_one X, ← mul_one Y, ← h1, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => h x

/-- An object has finitely many weights. -/
theorem finite_setOf_proj_ne_zero (V : FreeLusztigRep G ℂ q) : {x | V.obj.proj x ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  refine S.finite_toSet.subset fun x hx => ?_
  by_contra hxS
  refine hx ((mul_one (V.obj.proj x)).symm.trans ?_)
  rw [show (1 : Module.End ℂ V.obj.V) = ∑ y ∈ S, V.obj.proj y from (V.obj.sum_proj hS).symm,
    Finset.mul_sum]
  exact Finset.sum_eq_zero fun y hy => proj_mul_proj _ fun e => hxS (e ▸ hy)

end Proj

/-- Finitely many weights occur in the torus part. -/
theorem hasFiniteSupport_torusMatrix (V : FreeLusztigRep G ℂ q) :
    (fun x => V.obj.proj x ⊗ₜ[ℂ] latticeSpecialization.K ℂ G.weightDatum q (-x)).HasFiniteSupport :=
  (finite_setOf_proj_ne_zero V).subset fun _ hx h0 =>
    hx ((congrArg (· ⊗ₜ[ℂ] _) h0).trans (TensorProduct.zero_tmul _ _))

/-- The torus part on a weight space. -/
theorem torusMatrix_mul_proj (V : FreeLusztigRep G ℂ q) (x : Λ) :
    torusMatrix V * (V.obj.proj x ⊗ₜ 1) = V.obj.proj x ⊗ₜ latticeSpecialization.K ℂ _ q (-x) := by
  rw [torusMatrix, finsum_mul' _ _ (hasFiniteSupport_torusMatrix V),
    finsum_eq_single _ x fun y hy => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, proj_mul_proj _ hy, TensorProduct.zero_tmul],
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  exact congrArg (· ⊗ₜ _) (V.obj.proj_comp_proj x)

/-- **The torus part past a homogeneous tensor.** -/
theorem torusMatrix_mul_tmul {V : FreeLusztigRep G ℂ q} {a : Module.End ℂ V.obj.V} {d : Λ}
    (ha : ∀ x, ∀ v ∈ V.obj.weight x, a v ∈ V.obj.weight (x + d))
    {b : latticeSpecialization ℂ G.weightDatum q} {μ : Λ →+ ℤ}
    (hb : ∀ x, latticeSpecialization.K ℂ _ q x * b =
      ((q ^ μ x : ℂˣ) : ℂ) • (b * latticeSpecialization.K ℂ _ q x)) :
    torusMatrix V * (a ⊗ₜ b) = ((V.obj.ρ (RestrictedUq.K _ ℂ q (-μ)) * a) ⊗ₜ
      (b * latticeSpecialization.K ℂ _ q (-d))) * torusMatrix V := by
  refine ext_mul_proj fun x => ?_
  have h1 : a * V.obj.proj x = V.obj.proj (x + d) * (a * V.obj.proj x) :=
    LinearMap.ext fun v => (V.obj.proj_of_mem (ha x _ (V.obj.proj_mem x v))).symm
  have h2 : V.obj.ρ (RestrictedUq.K _ ℂ q (-μ)) * (a * V.obj.proj x) =
      ((q ^ (-μ) (x + d) : ℂˣ) : ℂ) • (a * V.obj.proj x) :=
    LinearMap.ext fun v => V.obj.K_apply _ _ _ (ha x _ (V.obj.proj_mem x v))
  have h3 : (V.obj.proj (x + d) * (a * V.obj.proj x)) ⊗ₜ[ℂ] b =
      (V.obj.proj (x + d) ⊗ₜ 1) * ((a * V.obj.proj x) ⊗ₜ b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [mul_assoc, mul_assoc, torusMatrix_mul_proj, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_assoc, mul_assoc, h2, h1, h3, ← mul_assoc,
    torusMatrix_mul_proj, Algebra.TensorProduct.tmul_mul_tmul, hb, ← h1,
    latticeSpecialization.K_mul_K, TensorProduct.tmul_smul, TensorProduct.smul_tmul', map_neg,
    AddMonoidHom.neg_apply, neg_add_rev]

section Generators

variable (V : FreeLusztigRep G ℂ q) (i : I)

/-- The torus part past `E_i` on `V`. -/
theorem torusMatrix_mul_E_tmul (x : Λ) : torusMatrix V *
    (V.obj.ρ (RestrictedUq.E _ ℂ q i 1) ⊗ₜ latticeSpecialization.K ℂ _ q x) =
      (V.obj.ρ (RestrictedUq.E _ ℂ q i 1) ⊗ₜ latticeSpecialization.K ℂ _ q (x - G.root i)) *
        torusMatrix V := by
  rw [torusMatrix_mul_tmul (d := G.root i) (μ := 0), neg_zero, RestrictedUq.K_zero, map_one,
    one_mul, latticeSpecialization.K_mul_K, sub_eq_add_neg]
  · intro x v hv
    have h := V.obj.E_mem i 1 x v hv
    rwa [one_smul] at h
  · intro y
    rw [latticeSpecialization.K_mul_K, latticeSpecialization.K_mul_K, add_comm,
      AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul]

/-- The torus part past `F_i` on `V`. -/
theorem torusMatrix_mul_F_tmul (x : Λ) : torusMatrix V *
    (V.obj.ρ (RestrictedUq.F _ ℂ q i 1) ⊗ₜ latticeSpecialization.K ℂ _ q x) =
      (V.obj.ρ (RestrictedUq.F _ ℂ q i 1) ⊗ₜ latticeSpecialization.K ℂ _ q (x + G.root i)) *
        torusMatrix V := by
  rw [torusMatrix_mul_tmul (d := -G.root i) (μ := 0), neg_zero, RestrictedUq.K_zero, map_one,
    one_mul, latticeSpecialization.K_mul_K, neg_neg]
  · intro x v hv
    have h := V.obj.F_mem i 1 x v hv
    rwa [one_smul, sub_eq_add_neg] at h
  · intro y
    rw [latticeSpecialization.K_mul_K, latticeSpecialization.K_mul_K, add_comm,
      AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul]

/-- The torus part past `E_i` in the quantum group. -/
theorem torusMatrix_mul_tmul_E (μ : Λ →+ ℤ) : torusMatrix V *
    (V.obj.ρ (RestrictedUq.K _ ℂ q μ) ⊗ₜ latticeSpecialization.E ℂ _ q i) =
      (V.obj.ρ (RestrictedUq.K _ ℂ q (μ - G.latticeDatum.root i)) ⊗ₜ
        latticeSpecialization.E ℂ _ q i) * torusMatrix V := by
  rw [torusMatrix_mul_tmul (d := 0) (μ := G.latticeDatum.root i), ← map_mul,
    RestrictedUq.K_mul_K, neg_add_eq_sub, neg_zero, latticeSpecialization.K_zero, mul_one]
  · intro x v hv
    rw [V.obj.K_apply _ _ _ hv, add_zero]
    exact Submodule.smul_mem _ _ hv
  · exact fun x => latticeSpecialization.K_mul_E x i

/-- The torus part past `F_i` in the quantum group. -/
theorem torusMatrix_mul_tmul_F (μ : Λ →+ ℤ) : torusMatrix V *
    (V.obj.ρ (RestrictedUq.K _ ℂ q μ) ⊗ₜ latticeSpecialization.F ℂ _ q i) =
      (V.obj.ρ (RestrictedUq.K _ ℂ q (μ + G.latticeDatum.root i)) ⊗ₜ
        latticeSpecialization.F ℂ _ q i) * torusMatrix V := by
  rw [torusMatrix_mul_tmul (d := 0) (μ := -G.latticeDatum.root i), ← map_mul,
    RestrictedUq.K_mul_K, neg_neg, add_comm, neg_zero, latticeSpecialization.K_zero, mul_one]
  · intro x v hv
    rw [V.obj.K_apply _ _ _ hv, add_zero]
    exact Submodule.smul_mem _ _ hv
  · exact fun x => latticeSpecialization.K_mul_F x i

/-- The action of `E_i`. -/
theorem rootRep_E : rootRep V.obj (RestrictedUq.E _ ℂ q i 1) =
    V.obj.ρ (RestrictedUq.E _ ℂ q i 1) :=
  congrArg V.obj.ρ (RestrictedUq.ofRootLattice_E ..)

/-- The action of `F_i`. -/
theorem rootRep_F : rootRep V.obj (RestrictedUq.F _ ℂ q i 1) =
    V.obj.ρ (RestrictedUq.F _ ℂ q i 1) :=
  congrArg V.obj.ρ (RestrictedUq.ofRootLattice_F ..)

/-- The action of `K_i` and of its inverse. -/
theorem rootRep_K : rootRep V.obj (RestrictedUq.K _ ℂ q (Finsupp.single i 1)) =
      V.obj.ρ (RestrictedUq.K _ ℂ q (G.latticeDatum.root i)) ∧
    rootRep V.obj (RestrictedUq.K _ ℂ q (-Finsupp.single i 1)) =
      V.obj.ρ (RestrictedUq.K _ ℂ q (-G.latticeDatum.root i)) := by
  have h : Uq.rootSum G.latticeDatum (Finsupp.single i 1) = G.latticeDatum.root i :=
    Uq.rootSum_root _ i
  constructor <;> rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_K]
  · rw [h]
  · rw [map_neg, h]

end Generators

section Sums

variable {ι : Type*} {deg : ι → I →₀ ℕ}
  {u : ι → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
  {b : ι → latticeSpecialization ℂ G.weightDatum q} {V : FreeLusztigRep G ℂ q}

/-- The torus part is a factor of the R-matrix. -/
theorem exists_finsum_eq_mul_torusMatrix (d : ι → Multiset I)
    (hfin : {p : ι × Λ | V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) *
      V.obj.proj p.2 ≠ 0}.Finite) :
    ∃ N, (∀ s : Multiset I, N ≤ s.card →
        ∑ᶠ i : {i // d i = s}, rootRep V.obj (u i) ⊗ₜ[ℂ] b i = 0) ∧
      ∀ n, N ≤ n → (∑ᶠ p : ι × Λ, (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) *
          V.obj.proj p.2) ⊗ₜ[ℂ] (b p.1 * latticeSpecialization.K ℂ G.weightDatum q (-p.2))) =
        (∑ m ∈ range n, ∑ s ∈ Words.level I m,
          ∑ᶠ i : {i // d i = s}, rootRep V.obj (u i) ⊗ₜ[ℂ] b i) * torusMatrix V := by
  have hf : (fun i => rootRep V.obj (u i) ⊗ₜ[ℂ] b i).HasFiniteSupport := by
    refine (hfin.image Prod.fst).subset fun i hi => ?_
    by_contra h
    refine hi ?_
    have h0 : rootRep V.obj (u i) = 0 := by
      obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
      rw [← mul_one (rootRep V.obj (u i)),
        show (1 : Module.End ℂ V.obj.V) = ∑ y ∈ S, V.obj.proj y from (V.obj.sum_proj hS).symm,
        Finset.mul_sum]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_contra hy
      exact h ⟨(i, y), hy, rfl⟩
    exact (congrArg (· ⊗ₜ[ℂ] b i) h0).trans (TensorProduct.zero_tmul _ _)
  obtain ⟨N, h1, h2⟩ := exists_finsum_eq_sum_level hf d
  refine ⟨N, h1, fun n hn => ?_⟩
  rw [← h2 n hn, finsum_mul' _ _ hf, finsum_curry _ (hfin.subset fun p hp h0 => hp (by
    simp only [h0, TensorProduct.zero_tmul]))]
  refine finsum_congr fun i => ?_
  rw [torusMatrix, mul_finsum' _ _ (hasFiniteSupport_torusMatrix V)]
  exact finsum_congr fun x => (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm

end Sums

section Degree

variable {ι : Type*} {deg : ι → I →₀ ℕ} {b : ι → latticeSpecialization ℂ G.weightDatum q}
  {X : I → latticeSpecialization ℂ G.weightDatum q} {ε : ℤ}

/-- The members of a homogeneous family commute with the torus up to their degree. -/
theorem K_mul_of_span (hX : ∀ x i, latticeSpecialization.K ℂ _ q x * X i =
      ((q ^ (ε * G.rootPairing i x) : ℂˣ) : ℂ) • (X i * latticeSpecialization.K ℂ _ q x))
    (hb : ∀ ν, Submodule.span ℂ (b '' {n | deg n = ν}) = Submodule.span ℂ
      {u | ∃ w : List I, (w.map fun i => Finsupp.single i 1).sum = ν ∧ (w.map X).prod = u})
    (n : ι) (x : Λ) :
    latticeSpecialization.K ℂ _ q x * b n =
      ((q ^ Uq.rootSum G.latticeDatum (ε • Uq.multisetRoot G.cartan (deg n).toMultiset) x : ℂˣ) :
        ℂ) • (b n * latticeSpecialization.K ℂ _ q x) := by
  have h : b n ∈ Submodule.span ℂ (b '' {m | deg m = deg n}) := Submodule.subset_span ⟨n, rfl, rfl⟩
  rw [hb] at h
  generalize b n = y at h ⊢
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    rw [← hw]
    clear hw
    induction w with
    | nil => simp [Uq.multisetRoot]
    | cons i w ih =>
      have hi : Uq.rootSum G.latticeDatum ((RootDatum.rootLattice G.cartan).root i) =
          G.rootPairing i := by
        simp [Uq.rootSum, ReductiveDatum.rootPairing]
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_add,
        Finsupp.toMultiset_single, one_smul, Multiset.singleton_add, Uq.multisetRoot_cons,
        ← mul_assoc, hX, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, smul_add, map_add,
        AddMonoidHom.add_apply, zpow_add, Units.val_mul, mul_assoc, map_zsmul, map_zsmul, hi]
      rfl
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add, add_mul, smul_add, hy, hz]
  | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc, hy, smul_comm]

end Degree

/-- Equations between the parts of consecutive heights give one between the sums. -/
theorem sum_mul_mul_eq {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {T : Multiset I → R}
    (h0 : T 0 = 1) {N : ℕ} (hN : ∀ s : Multiset I, N ≤ s.card → φ (T s) = 0) {x y z : R}
    (h : ∀ m, x * ∑ s ∈ Words.level I (m + 1), T s + y * ∑ s ∈ Words.level I m, T s =
      (∑ s ∈ Words.level I (m + 1), T s) * x + (∑ s ∈ Words.level I m, T s) * z) {κ c : S}
    (hc : κ * c = φ (x + z) * κ) :
    (∑ m ∈ range N, ∑ s ∈ Words.level I m, φ (T s)) * κ * c =
      φ (x + y) * ((∑ m ∈ range N, ∑ s ∈ Words.level I m, φ (T s)) * κ) := by
  let A : ℕ → S := fun m => ∑ s ∈ Words.level I m, φ (T s)
  have hA0 : A 0 = 1 := by simp only [A, Words.level_zero, Finset.sum_singleton, h0, map_one]
  have hAN : A N = 0 := Finset.sum_eq_zero fun s hs => hN s (Words.mem_level.1 hs).ge
  have h1 : ∑ m ∈ range N, A (m + 1) = ∑ m ∈ range N, A m - 1 := by
    rw [eq_sub_iff_add_eq, ← hA0, ← Finset.sum_range_succ', Finset.sum_range_succ, hAN, add_zero]
  have h2 : ∑ m ∈ range N, (φ x * A (m + 1) + φ y * A m) =
      ∑ m ∈ range N, (A (m + 1) * φ x + A m * φ z) := Finset.sum_congr rfl fun m _ => by
    simpa only [map_add, map_mul, map_sum] using congrArg φ (h m)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.sum_mul, h1] at h2
  rw [mul_assoc, hc, ← mul_assoc, ← mul_assoc]
  refine congrArg (· * κ) ?_
  rw [map_add, map_add]
  linear_combination (norm := noncomm_ring) -h2

namespace HalfRMatrix

variable (P : HalfRMatrix G q)

/-- The elements `e n` commute with the torus up to their degree. -/
theorem K_mul_e (n : P.ι) (x : Λ) :
    latticeSpecialization.K ℂ _ q x * P.e n =
      ((q ^ Uq.rootSum G.latticeDatum (Uq.multisetRoot G.cartan (P.deg n).toMultiset) x : ℂˣ) :
        ℂ) • (P.e n * latticeSpecialization.K ℂ _ q x) := by
  have h := K_mul_of_span (ε := 1) (X := latticeSpecialization.E ℂ G.weightDatum q)
    (fun x i => by rw [one_mul]; exact latticeSpecialization.K_mul_E x i) P.span_e n x
  rwa [one_smul] at h

/-- The elements `f n` commute with the torus up to their degree. -/
theorem K_mul_f (n : P.ι) (x : Λ) :
    latticeSpecialization.K ℂ _ q x * P.f n =
      ((q ^ Uq.rootSum G.latticeDatum (-Uq.multisetRoot G.cartan (P.deg n).toMultiset) x : ℂˣ) :
        ℂ) • (P.f n * latticeSpecialization.K ℂ _ q x) := by
  have h := K_mul_of_span (ε := -1) (X := latticeSpecialization.F ℂ G.weightDatum q)
    (fun x i => by rw [neg_one_mul]; exact latticeSpecialization.K_mul_F x i) P.span_f n x
  rwa [neg_one_smul] at h

/-- A degree has finitely many indices. -/
theorem finite_fibre (s : Multiset I) : Finite {n // (P.deg n).toMultiset = s} := by
  classical
  have h : {n | (P.deg n).toMultiset = s}.Finite :=
    (P.finite_deg (Multiset.toFinsupp s)).subset fun n (hn : (P.deg n).toMultiset = s) =>
      hn ▸ (Finsupp.toMultiset_toFinsupp _).symm
  exact h.to_subtype

/-- The part of degree `s` of the quasi-R-matrix on `V`. -/
theorem lowerOn_eq (V : FreeLusztigRep G ℂ q) (s : Multiset I) :
    P.lowerOn V s = ∑ᶠ n : {n // (P.deg n).toMultiset = s},
      rootRep V.obj (P.lower n) ⊗ₜ[ℂ] P.e n :=
  have := P.finite_fibre s
  map_finsum _ (Set.toFinite _)

/-- The part of degree `s` of the flipped quasi-R-matrix on `V`. -/
theorem upperOn_eq (V : FreeLusztigRep G ℂ q) (s : Multiset I) :
    P.upperOn V s = ∑ᶠ n : {n // (P.deg n).toMultiset = s},
      rootRep V.obj (P.raise n) ⊗ₜ[ℂ] P.f n :=
  have := P.finite_fibre s
  map_finsum _ (Set.toFinite _)

/-- **The matrix of `R` is the quasi-R-matrix times the torus part.** -/
theorem exists_lowerMatrix_eq (V : FreeLusztigRep G ℂ q) :
    ∃ N, (∀ s : Multiset I, N ≤ s.card → P.lowerOn V s = 0) ∧ ∀ n, N ≤ n →
      P.lowerMatrix V = (∑ m ∈ range n, ∑ s ∈ Words.level I m, P.lowerOn V s) * torusMatrix V := by
  simp only [lowerOn_eq]
  exact exists_finsum_eq_mul_torusMatrix (fun n => (P.deg n).toMultiset)
    (finite_setOf_rho_mul_proj_ne_zero P.span_lower (V := V.obj) (ε := -1) (fun i r x v hv => by
      rw [RestrictedUq.ofRootLattice_F, neg_one_smul, ← sub_eq_add_neg]
      exact V.obj.F_mem i r x v hv) (neg_ne_zero.2 one_ne_zero) P.finite_deg)

/-- **The matrix of `R₂₁` is the flipped quasi-R-matrix times the torus part.** -/
theorem exists_upperMatrix_eq (V : FreeLusztigRep G ℂ q) :
    ∃ N, (∀ s : Multiset I, N ≤ s.card → P.upperOn V s = 0) ∧ ∀ n, N ≤ n →
      P.upperMatrix V = (∑ m ∈ range n, ∑ s ∈ Words.level I m, P.upperOn V s) * torusMatrix V := by
  simp only [upperOn_eq]
  exact exists_finsum_eq_mul_torusMatrix (fun n => (P.deg n).toMultiset)
    (finite_setOf_rho_mul_proj_ne_zero P.span_raise (V := V.obj) (ε := 1) (fun i r x v hv => by
      rw [RestrictedUq.ofRootLattice_E, one_smul]
      exact V.obj.E_mem i r x v hv) one_ne_zero P.finite_deg)

end HalfRMatrix

section Tensor

variable (V W : FreeLusztigRep G ℂ q)

/-- The scalar matrices are those of the first factor. -/
theorem leftFactor_one_tmul {B : Type*} [Ring B] [Algebra ℂ B] (b : B) :
    leftFactor W.obj.V ((1 : Module.End ℂ V.obj.V) ⊗ₜ[ℂ] b) = 1 ⊗ₜ b :=
  congrArg (· ⊗ₜ b) (map_one (Module.End.rTensorAlgHom ℂ V.obj.V W.obj.V))

/-- The scalar matrices are those of the second factor. -/
theorem rightFactor_one_tmul {B : Type*} [Ring B] [Algebra ℂ B] (b : B) :
    rightFactor V.obj.V ((1 : Module.End ℂ W.obj.V) ⊗ₜ[ℂ] b) = 1 ⊗ₜ b :=
  congrArg (· ⊗ₜ b) (map_one (Module.End.lTensorAlgHom ℂ W.obj.V V.obj.V))

/-- The endomorphisms of the first factor commute with the matrices of the second. -/
theorem commute_leftFactor_rightFactor {B : Type*} [Ring B] [Algebra ℂ B]
    (a : Module.End ℂ V.obj.V) (t : Module.End ℂ W.obj.V ⊗[ℂ] B) :
    Commute (leftFactor W.obj.V (a ⊗ₜ[ℂ] (1 : B))) (rightFactor V.obj.V t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_right _
  | add x y hx hy => rw [map_add]; exact hx.add_right hy
  | tmul c b =>
    refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (Eq.trans ?_
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)
    refine congrArg₂ (· ⊗ₜ ·) ?_ ((one_mul b).trans (mul_one b).symm)
    exact TensorProduct.ext' fun v w => rfl

/-- The endomorphisms of the second factor commute with the matrices of the first. -/
theorem commute_rightFactor_leftFactor {B : Type*} [Ring B] [Algebra ℂ B]
    (a : Module.End ℂ W.obj.V) (t : Module.End ℂ V.obj.V ⊗[ℂ] B) :
    Commute (rightFactor V.obj.V (a ⊗ₜ[ℂ] (1 : B))) (leftFactor W.obj.V t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_right _
  | add x y hx hy => rw [map_add]; exact hx.add_right hy
  | tmul c b =>
    refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (Eq.trans ?_
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)
    refine congrArg₂ (· ⊗ₜ ·) ?_ ((one_mul b).trans (mul_one b).symm)
    exact TensorProduct.ext' fun v w => rfl

/-- The product of the torus parts of two objects is determined by its values. -/
theorem eq_leftFactor_mul_rightFactor {p : Λ → Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)}
    (hp : ∀ x y, ∀ v ∈ V.obj.weight x, ∀ w ∈ W.obj.weight y, p (x + y) (v ⊗ₜ w) = v ⊗ₜ w)
    {κ : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hκ : ∀ x, κ * (p x ⊗ₜ 1) = p x ⊗ₜ latticeSpecialization.K ℂ _ q (-x)) :
    κ = leftFactor W.obj.V (torusMatrix V) * rightFactor V.obj.V (torusMatrix W) := by
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  obtain ⟨T, hT⟩ := W.obj.exists_finset_weight
  let l : Module.End ℂ V.obj.V ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] _ :=
    leftFactor W.obj.V
  let r : Module.End ℂ W.obj.V ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] _ :=
    rightFactor V.obj.V
  have h1 : (∑ x ∈ S, l (V.obj.proj x ⊗ₜ 1)) * ∑ y ∈ T, r (W.obj.proj y ⊗ₜ 1) = 1 := by
    rw [← map_sum, ← map_sum, ← TensorProduct.sum_tmul, ← TensorProduct.sum_tmul,
      V.obj.sum_proj hS, W.obj.sum_proj hT]
    exact (congrArg₂ (· * ·) (leftFactor_one_tmul V W 1) (rightFactor_one_tmul V W 1)).trans
      (one_mul 1)
  have h2 (x y) (b c : latticeSpecialization ℂ G.weightDatum q) :
      l (V.obj.proj x ⊗ₜ b) * r (W.obj.proj y ⊗ₜ c) =
        TensorProduct.map (V.obj.proj x) (W.obj.proj y) ⊗ₜ (b * c) := by
    refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (congrArg (· ⊗ₜ (b * c)) ?_)
    exact TensorProduct.ext' fun v w => rfl
  have h3 (x y) : TensorProduct.map (V.obj.proj x) (W.obj.proj y) =
      p (x + y) * TensorProduct.map (V.obj.proj x) (W.obj.proj y) :=
    TensorProduct.ext' fun v w =>
      (hp _ _ _ (V.obj.proj_mem x v) _ (W.obj.proj_mem y w)).symm
  rw [← mul_one κ, ← mul_one (leftFactor W.obj.V _ * _), ← h1, Finset.sum_mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h4 : l (torusMatrix V) * r (torusMatrix W) *
        (l (V.obj.proj x ⊗ₜ 1) * r (W.obj.proj y ⊗ₜ 1)) =
      TensorProduct.map (V.obj.proj x) (W.obj.proj y) ⊗ₜ
        latticeSpecialization.K ℂ G.weightDatum q (-(x + y)) := by
    rw [mul_assoc, ← mul_assoc (r _), ← (commute_leftFactor_rightFactor V W _ _).eq, mul_assoc,
      ← map_mul r, torusMatrix_mul_proj, ← mul_assoc, ← map_mul l, torusMatrix_mul_proj, h2,
      latticeSpecialization.K_mul_K, neg_add]
  refine Eq.trans ?_ h4.symm
  rw [h2, h3, mul_one, ← mul_one (1 : latticeSpecialization ℂ G.weightDatum q),
    ← Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, hκ, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one]

/-- **The torus part on a tensor product.** -/
theorem torusMatrix_tensor : (torusMatrix (V ⊗ W) : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] _) =
    leftFactor W.obj.V (torusMatrix V) * rightFactor V.obj.V (torusMatrix W) :=
  eq_leftFactor_mul_rightFactor V W (p := (V ⊗ W).obj.proj)
    (fun _ _ _ hv _ hw => (V ⊗ W).obj.proj_of_mem (Submodule.tmul_mem_tensorGrading hv hw))
    (torusMatrix_mul_proj (V ⊗ W))

/-- The torus parts on two objects commute. -/
theorem commute_torusMatrix : Commute
    (rightFactor V.obj.V (torusMatrix W)) (leftFactor W.obj.V (torusMatrix V)) := by
  have h (V : FreeLusztigRep G ℂ q) := finsum_eq_sum _ (hasFiniteSupport_torusMatrix V)
  rw [torusMatrix, torusMatrix, h, h, map_sum, map_sum]
  refine Commute.sum_right _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => ?_
  refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (Eq.trans (congrArg₂ (· ⊗ₜ ·) ?_ ?_)
    (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)
  · exact TensorProduct.ext' fun v w => rfl
  · exact (latticeSpecialization.K_mul_K _ _).trans ((congrArg _ (add_comm _ _)).trans
      (latticeSpecialization.K_mul_K _ _).symm)

end Tensor

/-- The torus part past a homogeneous element of the quantum group. -/
theorem torusMatrix_mul_one_tmul {V : FreeLusztigRep G ℂ q}
    {b : latticeSpecialization ℂ G.weightDatum q} {μ : Λ →+ ℤ}
    (hb : ∀ x, latticeSpecialization.K ℂ _ q x * b =
      ((q ^ μ x : ℂˣ) : ℂ) • (b * latticeSpecialization.K ℂ _ q x)) :
    torusMatrix V * (1 ⊗ₜ b) =
      V.obj.ρ (RestrictedUq.K _ ℂ q (-μ)) ⊗ₜ 1 * (1 ⊗ₜ b) * torusMatrix V := by
  rw [torusMatrix_mul_tmul (V := V) (a := 1) (d := 0) (fun x v hv => by rwa [add_zero]) hb,
    neg_zero, latticeSpecialization.K_zero, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
    one_mul]

namespace HalfRMatrix

variable (P : HalfRMatrix G q) (V W : FreeLusztigRep G ℂ q) (s : Multiset I)

/-- The torus part on `V` past the part of the quasi-R-matrix on `W`. -/
theorem torusMatrix_mul_lowerOn :
    leftFactor W.obj.V (torusMatrix V) * rightFactor V.obj.V (P.lowerOn W s) =
      leftFactor W.obj.V (Slot.sc _
          (rootRep V.obj (RestrictedUq.K _ ℂ q (-Uq.multisetRoot G.cartan s)))) *
        rightFactor V.obj.V (P.lowerOn W s) * leftFactor W.obj.V (torusMatrix V) := by
  have := P.finite_fibre s
  let _ := Fintype.ofFinite {n // (P.deg n).toMultiset = s}
  rw [lowerOn_eq, finsum_eq_sum_of_fintype, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hK : rootRep V.obj (RestrictedUq.K _ ℂ q (-Uq.multisetRoot G.cartan s)) = V.obj.ρ
      (RestrictedUq.K _ ℂ q (-Uq.rootSum G.latticeDatum (Uq.multisetRoot G.cartan s))) := by
    rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_K, map_neg]
  have h (a : Module.End ℂ W.obj.V) (b : latticeSpecialization ℂ G.weightDatum q) :
      rightFactor V.obj.V (a ⊗ₜ b) =
        leftFactor W.obj.V (1 ⊗ₜ b) * rightFactor V.obj.V (a ⊗ₜ 1) := by
    rw [leftFactor_one_tmul, ← rightFactor_one_tmul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [h, ← mul_assoc, ← map_mul, torusMatrix_mul_one_tmul (P.K_mul_e n), map_mul, map_mul, n.2,
    mul_assoc, ← (commute_rightFactor_leftFactor V W _ _).eq, hK]
  simp only [mul_assoc]
  rfl

/-- The torus part on `W` past the part of the quasi-R-matrix on `V`. -/
theorem torusMatrix_mul_upperOn :
    rightFactor V.obj.V (torusMatrix W) * leftFactor W.obj.V (P.upperOn V s) =
      rightFactor V.obj.V (Slot.sc _
          (rootRep W.obj (RestrictedUq.K _ ℂ q (Uq.multisetRoot G.cartan s)))) *
        leftFactor W.obj.V (P.upperOn V s) * rightFactor V.obj.V (torusMatrix W) := by
  have := P.finite_fibre s
  let _ := Fintype.ofFinite {n // (P.deg n).toMultiset = s}
  rw [upperOn_eq, finsum_eq_sum_of_fintype, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hK : rootRep W.obj (RestrictedUq.K _ ℂ q (Uq.multisetRoot G.cartan s)) = W.obj.ρ
      (RestrictedUq.K _ ℂ q (-Uq.rootSum G.latticeDatum (-Uq.multisetRoot G.cartan s))) := by
    rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_K, map_neg, neg_neg]
  have h (a : Module.End ℂ V.obj.V) (b : latticeSpecialization ℂ G.weightDatum q) :
      leftFactor W.obj.V (a ⊗ₜ b) =
        rightFactor V.obj.V (1 ⊗ₜ b) * leftFactor W.obj.V (a ⊗ₜ 1) := by
    rw [rightFactor_one_tmul, ← leftFactor_one_tmul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [h, ← mul_assoc, ← map_mul, torusMatrix_mul_one_tmul (P.K_mul_f n), map_mul, map_mul, n.2,
    mul_assoc, ← (commute_leftFactor_rightFactor V W _ _).eq, hK]
  simp only [mul_assoc]
  rfl

end HalfRMatrix

end StatementNotions.GenusOne

end
