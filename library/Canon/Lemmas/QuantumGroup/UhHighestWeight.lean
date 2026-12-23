import Canon.Lemmas.Hadic.Eigen
import Canon.Lemmas.LinearAlgebra.GenericCombination
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiCartan
import Canon.Lemmas.QuantumGroup.UhRMatrixVector
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Highest weight vectors of topologically free modules of `U_h`

Let `V[[h]]` be a topologically free module of the `h`-adic quantum group `U_h` over a field of
characteristic zero, with `V` finite dimensional.  Modulo `h` the Cartan generators `H_i` act on
`V` by commuting operators.  If these are simultaneously diagonalisable with integral weights and
a vector `e` of `V` spans the weight space of a weight `θ` such that no weight
`θ + (nonzero sum of simple roots)` occurs, then `e` is the constant term of a formal vector `m`
of weight `θ` exactly, killed by the `E_i` and by the root vectors of every reduced word
(`QuantumGroup.UhB.exists_highestWeightVector`).

The proof takes a generic rational combination of the `H_i`, for which `e` is a simple
eigenvector modulo `h`, lifts `e` to an eigenvector of that combination, and uses the uniqueness
of eigenvectors: every weight element of `U_h` moves `m` to an eigenvector whose eigenvalue
either does not occur modulo `h`, or is the eigenvalue of `m`.  The weights are integers because
the strings of the `F_i` through `m` are finite.
-/

open PowerSeries
open scoped TensorProduct

namespace QuantumGroup

namespace UhB

open Hadic Hadic.TopologicallyFreeModule

variable {I : Type*} {K : Type*} [Field K] [CharZero K]
  (C : CartanDatum I) (t : K⟦X⟧) (Y : TopologicallyFreeModule K (UhB K C t))

/-- An element that is a weight vector for the commutator with `a` shifts the eigenvalues of
`a`. -/
private theorem rep_apply_rep_of_mul_sub {a x : UhB K C t} {s : K⟦X⟧}
    (hx : a * x - x * a = s • x) {v : FormalHom.Series Y.V} {ν : K⟦X⟧}
    (hv : Y.rep a v = ν • v) :
    Y.rep a (Y.rep x v) = (ν + s) • Y.rep x v := by
  have h : a * x = x * a + s • x := by rw [← hx]; abel
  rw [← Module.End.mul_apply, ← map_mul, h, map_add, map_mul, map_smul, LinearMap.add_apply,
    Module.End.mul_apply, hv, map_smul, LinearMap.smul_apply, add_smul]

/-- Iterating a weight element shifts the eigenvalue repeatedly. -/
private theorem rep_apply_rep_pow_of_mul_sub {a x : UhB K C t} {s : K⟦X⟧}
    (hx : a * x - x * a = s • x) {v : FormalHom.Series Y.V} {ν : K⟦X⟧}
    (hv : Y.rep a v = ν • v) (l : ℕ) :
    Y.rep a ((Y.rep x ^ l) v) = (ν + l • s) • (Y.rep x ^ l) v := by
  induction l with
  | zero => rw [pow_zero, Module.End.one_apply, zero_smul, add_zero, hv]
  | succ l ih =>
    rw [pow_succ', Module.End.mul_apply, rep_apply_rep_of_mul_sub C t Y hx ih, succ_nsmul,
      add_assoc]

variable [Fintype I]

/-- The constant term of the action of a combination of the `H_i` with constant coefficients. -/
private theorem coeff_zero_rep_sum (c : I → K) (v : FormalHom.Series Y.V) :
    (Y.rep (∑ i, (PowerSeries.C (c i) : K⟦X⟧) • H K C t i) v).coeff 0 =
      (∑ i, c i • constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i))))
        (v.coeff 0) := by
  rw [map_sum, LinearMap.sum_apply, FormalHom.Series.coeff_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, FormalHom.Series.coeff_zero_smul, constantCoeff_C,
    coeff_zero_rep, LinearMap.smul_apply]

/-- Modulo `X`, an eigenvector equation for the action of a combination of the `H_i` is the
eigenvector equation of the constant terms. -/
private theorem exists_rep_sum_sub_eq_X_smul_iff (c : I → K) (a : K) (v : FormalHom.Series Y.V) :
    (∃ y : FormalHom.Series Y.V, Y.rep (∑ i, (PowerSeries.C (c i) : K⟦X⟧) • H K C t i) v -
        (PowerSeries.C a : K⟦X⟧) • v = (X : K⟦X⟧) • y) ↔
      (∑ i, c i • constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i)))) (v.coeff 0) =
        a • v.coeff 0 := by
  rw [FormalHom.Series.exists_eq_X_smul_iff, FormalHom.Series.coeff_sub, Pi.sub_apply,
    coeff_zero_rep_sum, FormalHom.Series.coeff_zero_smul, constantCoeff_C, sub_eq_zero]

/-- The commutator of a combination of the `H_i` with a weight element. -/
private theorem sum_smul_H_mul_sub (c : I → K) (x : UhB K C t) (σ : I → ℤ)
    (hx : ∀ i, H K C t i * x - x * H K C t i = σ i • x) :
    (∑ i, (PowerSeries.C (c i) : K⟦X⟧) • H K C t i) * x -
        x * (∑ i, (PowerSeries.C (c i) : K⟦X⟧) • H K C t i) =
      (PowerSeries.C (∑ i, c i * (σ i : K)) : K⟦X⟧) • x := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hx i, map_mul, mul_smul, map_intCast,
    Int.cast_smul_eq_zsmul]

/-- A simple eigenvector of a combination of the classical Cartan operators, with the whole
space spanned by it and the range of the shifted operator, lifts to an eigenvector of the
combination of the `H_i`. -/
private theorem exists_eigen_lift (c : I → K) (N : K) (e : Y.V)
    (hN : (∑ i, c i • constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i)))) e =
      N • e)
    (hsurj : ∀ v : Y.V, ∃ (a : K) (y : Y.V), v = a • e +
      ((∑ i, c i • constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i)))) y -
        N • y)) :
    ∃ (μ : K⟦X⟧) (m : FormalHom.Series Y.V), constantCoeff μ = N ∧ m.coeff 0 = e ∧
      Y.rep (∑ i, (PowerSeries.C (c i) : K⟦X⟧) • H K C t i) m = μ • m := by
  obtain ⟨μ, m, hμ, ⟨y, hy⟩, hm⟩ := Hadic.exists_eigenvector_lift
    (Y.rep (∑ i, (PowerSeries.C (c i) : K⟦X⟧) • H K C t i)) N
    (FormalHom.Series.mk (Pi.single 0 e))
    (by
      rw [exists_rep_sum_sub_eq_X_smul_iff, FormalHom.Series.coeff_mk, Pi.single_eq_same]
      exact hN)
    (by
      intro r
      obtain ⟨a, y₀, h⟩ := hsurj (r.coeff 0)
      refine ⟨a, FormalHom.Series.mk (Pi.single 0 y₀), ?_⟩
      have h0 : (r - ((PowerSeries.C a : K⟦X⟧) • FormalHom.Series.mk (Pi.single 0 e) +
          (Y.rep (∑ i, (PowerSeries.C (c i) : K⟦X⟧) • H K C t i)
              (FormalHom.Series.mk (Pi.single 0 y₀)) -
            (PowerSeries.C N : K⟦X⟧) • FormalHom.Series.mk (Pi.single 0 y₀)))).coeff 0 =
          0 := by
        rw [FormalHom.Series.coeff_sub, Pi.sub_apply, FormalHom.Series.coeff_add, Pi.add_apply,
          FormalHom.Series.coeff_sub, Pi.sub_apply, coeff_zero_rep_sum,
          FormalHom.Series.coeff_zero_smul, FormalHom.Series.coeff_zero_smul, constantCoeff_C,
          constantCoeff_C, FormalHom.Series.coeff_mk, FormalHom.Series.coeff_mk,
          Pi.single_eq_same, Pi.single_eq_same, ← h, sub_self]
      obtain ⟨y, hy⟩ := (FormalHom.Series.exists_eq_X_smul_iff (k := K) _).2 h0
      exact ⟨y, by rw [← hy]; abel⟩)
  refine ⟨μ, m, hμ, ?_, hm⟩
  have h0 := (FormalHom.Series.exists_eq_X_smul_iff (k := K) _).1 ⟨y, hy⟩
  rw [FormalHom.Series.coeff_sub, Pi.sub_apply, sub_eq_zero] at h0
  rw [h0, FormalHom.Series.coeff_mk, Pi.single_eq_same]

/-- A weight element whose shifted eigenvalue does not occur among the classical eigenvalues
kills the eigenvector. -/
private theorem rep_eq_zero_of_mul_sub (c : I → K) {μ : K⟦X⟧} {m : FormalHom.Series Y.V}
    (hm : Y.rep (∑ i, (PowerSeries.C (c i) : K⟦X⟧) • H K C t i) m = μ • m)
    (x : UhB K C t) (σ : I → ℤ) (hx : ∀ i, H K C t i * x - x * H K C t i = σ i • x)
    (hgap : ∀ v : Y.V,
      (∑ i, c i • constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i)))) v =
        (constantCoeff μ + ∑ i, c i * (σ i : K)) • v → v = 0) :
    Y.rep x m = 0 := by
  have h1 := rep_apply_rep_of_mul_sub C t Y (sum_smul_H_mul_sub C t c x σ hx) hm
  refine Hadic.eq_zero_of_map_eq_smul _ _ h1 fun v hv => ?_
  rw [exists_rep_sum_sub_eq_X_smul_iff, map_add, constantCoeff_C] at hv
  exact (FormalHom.Series.exists_eq_X_smul_iff v).2 (hgap _ hv)

variable [DecidableEq I]

/-- A vector `e` of the module of constant terms spanning a joint weight space of the
classical Cartan operators, such that no weight `θ + (nonzero sum of simple roots)` occurs, lifts
to a formal vector `m` with the same weight exactly, killed by the `E_i` and by all root vectors
of a reduced word. -/
theorem exists_highestWeightVector [Module.Finite K Y.V] (ht : constantCoeff t ≠ 0)
    (w : List I) (hw : C.IsReducedWord w) (e : Y.V) (he0 : e ≠ 0) (θ : I → ℤ)
    (hdiag : ⨆ ν : I → ℤ, ⨅ i, Module.End.eigenspace
      (constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i)))) (ν i : K) = ⊤)
    (he : ∀ i, constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i))) e = (θ i : K) • e)
    (hline : ∀ v : Y.V, (∀ i, constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i))) v =
      (θ i : K) • v) → ∃ a : K, v = a • e)
    (htop : ∀ b : I → ℕ, b ≠ 0 → ∀ v : Y.V,
      (∀ i, constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i))) v =
        ((θ i + ∑ j, C.cartan i j * (b j : ℤ) : ℤ) : K) • v) → v = 0) :
    ∃ m : FormalHom.Series Y.V, m.coeff 0 = e ∧
      (∀ i, Y.rep (E K C t i) m = 0) ∧
      (∀ i, Y.rep (H K C t i) m = ((θ i : ℤ) : K⟦X⟧) • m) ∧
      ∀ r : Fin w.length, Y.rep (rootVectorE (q K (-t)) C (E K C t) (F K C t)
        (fun i => (((UhB.K K C t i)⁻¹ : (UhB K C t)ˣ) : UhB K C t))
        (fun i => ((UhB.K K C t i : (UhB K C t)ˣ) : UhB K C t)) w r) m = 0 := by
  classical
  -- the finitely many shifts of weights that occur
  let A : (I → ℕ) → I → ℤ := fun b i => ∑ j, C.cartan i j * (b j : ℤ)
  let S : Finset (I → ℤ) := Finset.univ.image fun j : I => fun i => C.cartan i j
  let B : Finset (I → ℕ) := (Finset.univ.image fun j : I => (Pi.single j 1 : I → ℕ)) ∪
    Finset.univ.image fun r : Fin w.length => fun j => (C.wordRoot w r j).toNat
  have hS : ∀ σ ∈ S, σ ≠ 0 := by
    intro σ hσ h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hσ
    have h2 : C.cartan j j = 0 := congrFun h j
    rw [C.cartan_diag] at h2
    exact two_ne_zero h2
  have hroot : ∀ (r : Fin w.length) (j : I),
      ((C.wordRoot w r j).toNat : ℤ) = C.wordRoot w r j := fun r j =>
    Int.toNat_of_nonneg (hw.wordRoot_nonneg C r j)
  have hB : ∀ b ∈ B, b ≠ 0 := by
    intro b hb h
    rcases Finset.mem_union.1 hb with hb | hb
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      have h2 := congrFun h j
      simp at h2
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hb
      refine C.wordRoot_ne_zero w r (Finsupp.ext fun j => ?_)
      have h2 : (C.wordRoot w r j).toNat = 0 := congrFun h j
      rw [← hroot r j, h2]
      rfl
  have hP : ∀ σ ∈ B.image A, ∀ v : Y.V,
      (∀ i, constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i))) v =
        ((θ i + σ i : ℤ) : K) • v) → v = 0 := by
    intro σ hσ v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hσ
    exact htop b (hB b hb) v hv
  obtain ⟨c, hcS, hker, hsurj, hgap⟩ :=
    Module.End.exists_generic_combination _ hdiag e θ hline S (B.image A) hS hP
  have hcast : ∀ σ : I → ℤ, algebraMap ℚ K (∑ i, c i * (σ i : ℚ)) =
      ∑ i, algebraMap ℚ K (c i) * (σ i : K) := by
    intro σ
    simp [map_sum, map_mul]
  have hN : (∑ i, algebraMap ℚ K (c i) •
      constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i)))) e =
        algebraMap ℚ K (∑ i, c i * (θ i : ℚ)) • e := by
    rw [hcast, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, he i, smul_smul]
  obtain ⟨μ, m, hμ, hm0, hm⟩ :=
    exists_eigen_lift C t Y (fun i => algebraMap ℚ K (c i)) _ e hN hsurj
  have hmne : m ≠ 0 := by
    intro h
    rw [h] at hm0
    exact he0 hm0.symm
  -- weight elements with a shift in `B` kill `m`
  have key : ∀ (x : UhB K C t) (b : I → ℕ), b ∈ B →
      (∀ i, H K C t i * x - x * H K C t i = A b i • x) → Y.rep x m = 0 := by
    intro x b hb hx
    refine rep_eq_zero_of_mul_sub C t Y _ hm x (A b) hx fun v hv => ?_
    refine hgap (A b) (Finset.mem_image_of_mem A hb) v ?_
    rw [hv, hμ, ← hcast, ← map_add, ← Finset.sum_add_distrib]
    simp only [mul_add]
  have hE : ∀ i, Y.rep (E K C t i) m = 0 := by
    intro j
    refine key _ (Pi.single j 1)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) fun i => ?_
    rw [H_mul_E_sub]
    congr 1
    simp [A, Pi.single_apply]
  have hroot' : ∀ r : Fin w.length, Y.rep (rootVectorE (q K (-t)) C (E K C t) (F K C t)
      (fun i => (((UhB.K K C t i)⁻¹ : (UhB K C t)ˣ) : UhB K C t))
      (fun i => ((UhB.K K C t i : (UhB K C t)ˣ) : UhB K C t)) w r) m = 0 := by
    intro r
    refine key _ (fun j => (C.wordRoot w r j).toNat)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))) fun i => ?_
    rw [H_mul_rootVectorE_sub K C t (q K (-t)) _ _
      (fun i j => (K_commute_H K C t j i).symm.units_inv_right)
      (fun i j => (K_commute_H K C t j i).symm) w r i]
    congr 1
    rw [cartanWeight, Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hroot, AddMonoidHom.mulRight_apply, mul_comm]
  -- `m` is a weight vector
  have hH : ∀ i, ∃ η : K⟦X⟧, Y.rep (H K C t i) m = η • m := by
    intro i
    have h1 := rep_apply_rep_of_mul_sub C t Y (sum_smul_H_mul_sub C t
      (fun i => algebraMap ℚ K (c i)) (H K C t i) 0 fun j => by
        rw [H_mul_H, sub_self, Pi.zero_apply, zero_smul]) hm
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, map_zero,
      add_zero] at h1
    refine Hadic.exists_smul_eq_of_map_eq_smul _ μ hm h1 fun v hv => ?_
    rw [exists_rep_sum_sub_eq_X_smul_iff, hμ] at hv
    obtain ⟨a, ha⟩ := hker _ hv
    have h0 : (v - (PowerSeries.C a : K⟦X⟧) • m).coeff 0 = 0 := by
      rw [FormalHom.Series.coeff_sub, Pi.sub_apply, FormalHom.Series.coeff_zero_smul,
        constantCoeff_C, hm0, ha, sub_self]
    obtain ⟨y, hy⟩ := (FormalHom.Series.exists_eq_X_smul_iff (k := K) _).2 h0
    exact ⟨a, y, by rw [← hy]; abel⟩
  refine ⟨m, hm0, hE, fun i => ?_, hroot'⟩
  obtain ⟨η, hη⟩ := hH i
  -- the string of `F_i` through `m` is finite
  have hγ : ∑ k, algebraMap ℚ K (c k) * ((-C.cartan k i : ℤ) : K) ≠ 0 := by
    have h1 := hcS (fun k => C.cartan k i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    intro h
    refine h1 ((algebraMap ℚ K).injective ?_)
    rw [hcast, map_zero, ← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  have hFl := rep_apply_rep_pow_of_mul_sub C t Y (sum_smul_H_mul_sub C t
    (fun i => algebraMap ℚ K (c i)) (F K C t i) (fun k => -C.cartan k i) fun k => by
      rw [H_mul_F_sub, neg_smul]) hm
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ¬ Module.End.HasEigenvalue (∑ i, algebraMap ℚ K (c i) •
      constantCoeff (FormalSeries.toPowerSeries (Y.ρ (H K C t i))))
      (algebraMap ℚ K (∑ i, c i * (θ i : ℚ)) +
        l • ∑ k, algebraMap ℚ K (c k) * ((-C.cartan k i : ℤ) : K)) := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective fun l : ℕ => algebraMap ℚ K (∑ i, c i * (θ i : ℚ)) +
        l • ∑ k, algebraMap ℚ K (c k) * ((-C.cartan k i : ℤ) : K) := by
      intro l l' hll
      simp only [add_right_inj, nsmul_eq_mul] at hll
      exact Nat.cast_injective (mul_right_cancel₀ hγ hll)
    exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨l, rfl⟩; exact hall l)
      (Module.End.finite_hasEigenvalue _)
  have hF0 : (Y.rep (F K C t i) ^ l) m = 0 := by
    refine Hadic.eq_zero_of_map_eq_smul _ _ (hFl l) fun v hv => ?_
    rw [exists_rep_sum_sub_eq_X_smul_iff] at hv
    refine (FormalHom.Series.exists_eq_X_smul_iff v).2 ?_
    by_contra hne
    refine hl (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hne⟩)
    rw [hv, map_add, hμ, map_nsmul, constantCoeff_C]
  obtain ⟨n, hn⟩ := exists_natCast_eq_of_highestWeight C t Y.ρ
    (FormalHom.Series.endAlgEquiv (k := K) (V := Y.V)).toAlgHom ht i hmne (hE i) hη ⟨l, hF0⟩
  -- comparison of constant terms
  have h0 : constantCoeff η = (θ i : K) := by
    have h1 : (Y.rep (H K C t i) m).coeff 0 = (η • m).coeff 0 := by rw [hη]
    rw [coeff_zero_rep, hm0, he i, FormalHom.Series.coeff_zero_smul, hm0] at h1
    exact (smul_left_injective K he0 h1).symm
  have h2 : ((n : ℤ) : K) = (θ i : K) := by
    rw [← h0, hn]
    simp
  rw [hη, hn, ← Int.cast_injective h2]
  simp

end UhB

end QuantumGroup
