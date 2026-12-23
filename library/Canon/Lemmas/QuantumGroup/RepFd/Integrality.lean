/-
The quasi-R-matrix of two modules of a quantum group preserves lattices.
-/
import Canon.Lemmas.QuantumGroup.BraidEltRep
import Canon.Lemmas.QuantumGroup.RMatrixInverse
import Canon.Lemmas.QuantumGroup.RMatrix.ProductFormula
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiDivided
import Canon.Lemmas.QuantumGroup.RepFd.ROperator
import Canon.Lemmas.QuantumGroup.RootVectorMap

/-!
# Integrality of the quasi-R-matrix on modules

Let `V`, `W` be modules of finite dimension of a quantum group of finite type over a field `k`,
at a parameter `q` which is not a root of unity.  The quasi-R-matrix `Θ = ∑ₘ Θ⁽ᵐ⁾` of `V ⊗ W`
(`Uq.legQuasi (Uq.legL ρ W) (Uq.legR V σ) m`) is defined over the field, through the inverse of
a form on words.  This file shows that it is integral: if `L ⊆ V`, `M ⊆ W` are lattices over a
subring of `k` that contains `q` and `q⁻¹`, spanned by weight vectors and stable under the
divided powers `E_i^(n)`, `F_i^(n)`, then every `Θ⁽ᵐ⁾` maps the lattice `L ⊗ M` of `V ⊗ W` into
itself.

The proof combines the product formula `Uq.quasiLevel_eq_sum_quasiTermField`, which writes
`Θ⁽ᵐ⁾` through the root vectors `E_γ`, `F_γ` of a longest word, with Lusztig's braid elements
of a module (`QuantumGroup.braidElt`, `Uq.braidElt_mul_map_lift_of_isSl2WeightModule`): in a
module the divided powers of the root vectors are conjugates of the divided powers of the
generators by products of braid elements, which are sums of products of divided powers and
weight projections with coefficients `± q^a`, and so preserve the lattices.

## Main definitions

* `IsSl2WeightModule.inv`: a module over quantum `sl₂` at `v` is one at `v⁻¹`, with `K` and
  `K⁻¹` exchanged.
* `Uq.ofRootLatticeInv q R`: the algebra map from the quantum group of the root lattice datum at
  `q⁻¹` to the quantum group of a lattice datum at `q` with `E_i ↦ E_i`, `F_i ↦ F_i`,
  `K_i ↦ K_i⁻¹`.
* `Uq.IsWeightRep.corootProj`: the projections of a weight module onto the vectors of a given
  weight for the quantum `sl₂` of an index.

## Main results

* `Uq.exists_map_lift_foldr_braidSubst_eq`: in a module, the braid operators along a word act as
  the conjugation by an invertible element of every subring of endomorphisms that contains the
  divided powers of the generators and the weight projections.
* `Uq.dividedPower_rootVectorE_inv_mem`, `Uq.dividedPower_rootVectorF_inv_mem`: such a subring
  contains the divided powers of the root vectors of the product formula.
* `Uq.legQuasi_mem_of_isSl2WeightModule`: the parts `Θ⁽ᵐ⁾` are sums of operators `c • (a ⊗ b)`
  with `a`, `b` in such subrings and `c` in the ring of scalars.
* `Uq.IsWeightRep.isSl2WeightModule`: a weight module of finite dimension is, for every index,
  a module over quantum `sl₂` with finitely many weights.
* `Uq.legQuasi_apply_mem_closure`, `Uq.legQuasi_apply_mem_span`: the parts `Θ⁽ᵐ⁾` of the
  quasi-R-matrix of two weight modules preserve the tensor product of two lattices.
-/

open scoped TensorProduct

/-- The endomorphisms of a module that map an additive subgroup of the module into itself, as a
subring of the ring of endomorphisms. -/
def Module.End.stabilizerSubring (k : Type*) {V : Type*} [Semiring k] [AddCommGroup V]
    [Module k V] (L : AddSubgroup V) : Subring (Module.End k V) where
  carrier := {T | ∀ v ∈ L, T v ∈ L}
  mul_mem' ha hb v hv := ha _ (hb v hv)
  one_mem' _ hv := hv
  add_mem' ha hb v hv := L.add_mem (ha v hv) (hb v hv)
  zero_mem' _ _ := L.zero_mem
  neg_mem' ha v hv := L.neg_mem (ha v hv)

namespace QuantumGroup

namespace IsSl2WeightModule

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {v : kˣ}
  {E F K K' : Module.End k V} {P : ℤ → Module.End k V}

/-- A module over quantum `sl₂` with finitely many weights at the parameter `v` is one at the
parameter `v⁻¹`, with the same operators `E`, `F`, the operators `K` and `K'` exchanged, and the
same weight projections. -/
theorem inv (h : IsSl2WeightModule v E F K K' P) : IsSl2WeightModule v⁻¹ E F K' K P where
  not_root n hn := by
    rw [inv_pow]
    exact fun h' => h.not_root n hn (inv_eq_one.mp h')
  K_mul_K' := h.K'_mul_K
  K'_mul_K := h.K_mul_K'
  K_mul_E := by
    rw [KBinomial.K'_mul_E h.K_mul_K' h.K'_mul_K h.K_mul_E, Units.val_inv_eq_inv_val, inv_zpow,
      ← zpow_neg]
  K_mul_F := by
    rw [KBinomial.K'_mul_F h.K_mul_K' h.K'_mul_K h.K_mul_F, Units.val_inv_eq_inv_val, inv_zpow,
      ← zpow_neg, neg_neg]
  E_mul_F := by
    rw [h.E_mul_F, Units.val_inv_eq_inv_val, inv_inv, ← neg_sub (v : k), ← neg_sub K, inv_neg,
      smul_neg, neg_smul, neg_neg]
  proj_mul := h.proj_mul
  proj_finite := h.proj_finite
  proj_sum := h.proj_sum
  K_mul_proj n := by
    have h1 := h.swap.K_mul_proj (-n)
    rw [neg_neg] at h1
    rw [h1, Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg]

end IsSl2WeightModule

namespace Uq

section ofRootLatticeInv

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] (q : kˣ)
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The algebra map from the quantum group of the root lattice datum at the parameter `q⁻¹` to
the quantum group of any lattice datum of the same Cartan datum at the parameter `q` that sends
`E_i`, `F_i` to `E_i`, `F_i` and `K_μ` to `K_(-rootSum μ)`, so `K_i` to `K_i⁻¹`. -/
noncomputable def ofRootLatticeInv : Uq k q⁻¹ (RootDatum.rootLattice C) →ₐ[k] Uq k q R :=
  lift (E k q R) (F k q R) (fun μ => K k q R (-rootSum R μ))
    (by rw [map_zero, neg_zero, K_zero])
    (fun μ ν => by rw [K_mul_K, map_add, neg_add])
    (fun μ i => by rw [K_mul_E, map_neg, pairing_rootSum, inv_zpow'])
    (fun μ i => by rw [K_mul_F, map_neg, pairing_rootSum, inv_zpow'])
    (fun i => by
      rw [map_neg, rootSum_root, neg_neg, E_mul_F_sub i, inv_pow, inv_inv,
        ← neg_sub ((q ^ C.d i : kˣ) : k), ← neg_sub (K k q R (R.root i)), inv_neg, smul_neg,
        neg_smul, neg_neg])
    (fun i j hij => E_mul_F_comm hij)
    (fun i j hij => by
      have h := qSerre_E (k := k) (q := q) (R := R) hij
      simpa only [qSerre, inv_pow, qBinomial_inv] using h)
    (fun i j hij => by
      have h := qSerre_F (k := k) (q := q) (R := R) hij
      simpa only [qSerre, inv_pow, qBinomial_inv] using h)

/-- `ofRootLatticeInv` sends `E_i` to `E_i`. -/
@[simp]
theorem ofRootLatticeInv_E (i : I) :
    ofRootLatticeInv q R (E k q⁻¹ (RootDatum.rootLattice C) i) = E k q R i :=
  lift_E ..

/-- `ofRootLatticeInv` sends `F_i` to `F_i`. -/
@[simp]
theorem ofRootLatticeInv_F (i : I) :
    ofRootLatticeInv q R (F k q⁻¹ (RootDatum.rootLattice C) i) = F k q R i :=
  lift_F ..

/-- `ofRootLatticeInv` sends `K_μ` to `K_(-rootSum μ)`. -/
@[simp]
theorem ofRootLatticeInv_K (μ : I →₀ ℤ) :
    ofRootLatticeInv q R (K k q⁻¹ (RootDatum.rootLattice C) μ) = K k q R (-rootSum R μ) :=
  lift_K ..

end ofRootLatticeInv

section rootVectors

open Finsupp

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]

/-- **Root vectors of a module are conjugates of the generators.**  Let `ρ` be a module of the
quantum group of the root lattice datum at a parameter which is not a root of unity, which for
every index `i` is a module with finitely many weights over the quantum `sl₂` of `i`, and let `S`
be a subring of its endomorphisms that contains the divided powers of the `E_i`, `F_i` and the
weight projections, and is stable under a subring of scalars that contains `q` and `q⁻¹`.  Then
for every word `u` the substitution `T_(u_1) ⋯ T_(u_m)` acts in the module as the conjugation by
an invertible element of `S` whose inverse lies in `S`: the product of the braid elements. -/
theorem exists_map_lift_foldr_braidSubst_eq (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V) (P : I → ℤ → Module.End k V)
    (hP : ∀ i, IsSl2WeightModule (q ^ C.d i)
      (ρ (E k q (RootDatum.rootLattice C) i)) (ρ (F k q (RootDatum.rootLattice C) i))
      (ρ (K k q (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k q (RootDatum.rootLattice C) (single i (-1)))) (P i))
    (A' : Subring k) (S : Subring (Module.End k V)) (hS : ∀ a ∈ A', ∀ x ∈ S, a • x ∈ S)
    (hqA : (q : k) ∈ A') (hqA' : ((q⁻¹ : kˣ) : k) ∈ A')
    (hE : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)) n ∈ S)
    (hF : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i)) n ∈ S)
    (hPS : ∀ i n, P i n ∈ S) (u : List I) :
    ∃ g ∈ S, ∃ g' ∈ S, g * g' = 1 ∧ g' * g = 1 ∧ ∀ x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I),
      ρ (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
          (Sum.elim (F k q (RootDatum.rootLattice C))
            (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
              (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
          (u.foldr (fun i y => braidSubst k q C i y) x)) =
        g * ρ (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
          (Sum.elim (F k q (RootDatum.rootLattice C))
            (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
              (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))) x) * g' := by
  induction u with
  | nil => exact ⟨1, S.one_mem, 1, S.one_mem, one_mul 1, one_mul 1, fun x => by simp⟩
  | cons i u ih =>
    obtain ⟨g, hg, g', hg', h1, h2, h3⟩ := ih
    have hv : (((q ^ C.d i : kˣ)) : k) ∈ A' := by
      rw [Units.val_pow_eq_pow_val]
      exact A'.pow_mem hqA _
    have hv' : ((((q ^ C.d i)⁻¹ : kˣ)) : k) ∈ A' := by
      rw [← inv_pow, Units.val_pow_eq_pow_val]
      exact A'.pow_mem hqA' _
    have hT : braidElt (q ^ C.d i)
        (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
        (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i))) (P i) ∈ S :=
      braidElt_mem A' S hS _ hv hv' _ _ _ (hE i) (hF i) (hPS i)
    have hT' : braidElt (q ^ C.d i)⁻¹
        (dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i)))
        (dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)))
        (fun n => P i (-n)) ∈ S :=
      braidElt_mem A' S hS _ hv' (by rwa [inv_inv]) _ _ _ (hF i) (hE i) fun n => hPS i (-n)
    have hTT' := braidElt_mul_braidElt_inv (hP i).not_root (hP i).K_mul_K' (hP i).K'_mul_K
      (hP i).K_mul_E (hP i).K_mul_F (hP i).E_mul_F (hP i).proj_mul (hP i).proj_finite
      (hP i).proj_sum (hP i).K_mul_proj
    have hT'T := braidElt_inv_mul_braidElt (hP i).not_root (hP i).K_mul_K' (hP i).K'_mul_K
      (hP i).K_mul_E (hP i).K_mul_F (hP i).E_mul_F (hP i).proj_mul (hP i).proj_finite
      (hP i).proj_sum (hP i).K_mul_proj
    refine ⟨_ * g, S.mul_mem hT hg, g' * _, S.mul_mem hg' hT', ?_, ?_, fun x => ?_⟩
    · rw [mul_assoc, ← mul_assoc g, h1, one_mul, hTT']
    · rw [mul_assoc, ← mul_assoc _ _ g, hT'T, one_mul, h2]
    · have h4 := braidElt_mul_map_lift_of_isSl2WeightModule hq ρ i (P i) (hP i)
        (u.foldr (fun i y => braidSubst k q C i y) x)
      rw [List.foldr_cons, ← mul_one (ρ _), ← hTT', ← mul_assoc, ← h4, h3]
      simp only [mul_assoc]

/-- **Divided powers of the root vectors `E_γ` of a module**: under the hypotheses of
`exists_map_lift_foldr_braidSubst_eq`, the divided powers of the images of the root vectors
`E_γ` of any word lie in the subring `S`: they are conjugates, by the braid elements, of the
divided powers of a generator. -/
theorem dividedPower_map_rootVectorE_mem (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V) (P : I → ℤ → Module.End k V)
    (hP : ∀ i, IsSl2WeightModule (q ^ C.d i)
      (ρ (E k q (RootDatum.rootLattice C) i)) (ρ (F k q (RootDatum.rootLattice C) i))
      (ρ (K k q (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k q (RootDatum.rootLattice C) (single i (-1)))) (P i))
    (A' : Subring k) (S : Subring (Module.End k V)) (hS : ∀ a ∈ A', ∀ x ∈ S, a • x ∈ S)
    (hqA : (q : k) ∈ A') (hqA' : ((q⁻¹ : kˣ) : k) ∈ A')
    (hE : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)) n ∈ S)
    (hF : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i)) n ∈ S)
    (hPS : ∀ i n, P i n ∈ S) (w : List I) (r : Fin w.length) (n : ℕ) :
    dividedPowerB (q ^ C.d (w.get r))
      (ρ (rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r)) n ∈ S := by
  obtain ⟨g, hg, g', hg', h1, h2, h3⟩ := exists_map_lift_foldr_braidSubst_eq hq ρ P hP A' S hS
    hqA hqA' hE hF hPS (w.take r)
  have h4 : ρ (rootVectorE q C (E k q (RootDatum.rootLattice C))
      (F k q (RootDatum.rootLattice C)) (fun j => K k q (RootDatum.rootLattice C) (single j 1))
      (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r) =
      g * ρ (E k q (RootDatum.rootLattice C) (w.get r)) * g' := by
    rw [rootVectorE, h3, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
  have h5 : g * ρ (E k q (RootDatum.rootLattice C) (w.get r)) =
      g * ρ (E k q (RootDatum.rootLattice C) (w.get r)) * g' * g := by
    rw [mul_assoc _ g' g, h2, mul_one]
  have h6 := mul_dividedPower_of_mul_eq_mul (v := q ^ C.d (w.get r)) h5 n
  rw [h4, ← mul_one (dividedPowerB _ _ n), ← h1, ← mul_assoc, ← h6]
  exact S.mul_mem (S.mul_mem hg (hE _ n)) hg'

/-- **Divided powers of the root vectors `F_γ` of a module**: under the hypotheses of
`exists_map_lift_foldr_braidSubst_eq`, the divided powers of the images of the root vectors
`F_γ` of any word lie in the subring `S`. -/
theorem dividedPower_map_rootVectorF_mem (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V) (P : I → ℤ → Module.End k V)
    (hP : ∀ i, IsSl2WeightModule (q ^ C.d i)
      (ρ (E k q (RootDatum.rootLattice C) i)) (ρ (F k q (RootDatum.rootLattice C) i))
      (ρ (K k q (RootDatum.rootLattice C) (single i 1)))
      (ρ (K k q (RootDatum.rootLattice C) (single i (-1)))) (P i))
    (A' : Subring k) (S : Subring (Module.End k V)) (hS : ∀ a ∈ A', ∀ x ∈ S, a • x ∈ S)
    (hqA : (q : k) ∈ A') (hqA' : ((q⁻¹ : kˣ) : k) ∈ A')
    (hE : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (E k q (RootDatum.rootLattice C) i)) n ∈ S)
    (hF : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (F k q (RootDatum.rootLattice C) i)) n ∈ S)
    (hPS : ∀ i n, P i n ∈ S) (w : List I) (r : Fin w.length) (n : ℕ) :
    dividedPowerB (q ^ C.d (w.get r))
      (ρ (rootVectorF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r)) n ∈ S := by
  obtain ⟨g, hg, g', hg', h1, h2, h3⟩ := exists_map_lift_foldr_braidSubst_eq hq ρ P hP A' S hS
    hqA hqA' hE hF hPS (w.take r)
  have h4 : ρ (rootVectorF q C (E k q (RootDatum.rootLattice C))
      (F k q (RootDatum.rootLattice C)) (fun j => K k q (RootDatum.rootLattice C) (single j 1))
      (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r) =
      g * ρ (F k q (RootDatum.rootLattice C) (w.get r)) * g' := by
    rw [rootVectorF, h3, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]
  have h5 : g * ρ (F k q (RootDatum.rootLattice C) (w.get r)) =
      g * ρ (F k q (RootDatum.rootLattice C) (w.get r)) * g' * g := by
    rw [mul_assoc _ g' g, h2, mul_one]
  have h6 := mul_dividedPower_of_mul_eq_mul (v := q ^ C.d (w.get r)) h5 n
  rw [h4, ← mul_one (dividedPowerB _ _ n), ← h1, ← mul_assoc, ← h6]
  exact S.mul_mem (S.mul_mem hg (hF _ n)) hg'

end rootVectors

section rootVectorsInv

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]
  {R : LatticeDatum C Λ} {k : Type*} [Field k] {q : kˣ} {V : Type*} [AddCommGroup V]
  [Module k V]

omit [DecidableEq I] in
/-- `rootSum` sends the `i`-th simple root, written as a finitely supported function, to
`root i`. -/
theorem rootSum_single_one (i : I) : rootSum R (Finsupp.single i 1) = R.root i :=
  rootSum_root R i

omit [DecidableEq I] in
/-- `rootSum` sends the negative of the `i`-th simple root to `-root i`. -/
theorem rootSum_single_neg_one (i : I) : rootSum R (Finsupp.single i (-1)) = -R.root i := by
  rw [Finsupp.single_neg, map_neg, rootSum_single_one]

/-- **Divided powers of the root vectors of the product formula.**  Let `ρ` be a module of the
quantum group of a lattice datum at a parameter `q` which is not a root of unity, which for
every index `i` is a module with finitely many weights over the quantum `sl₂` of `i`, and let `S`
be a subring of its endomorphisms that contains the divided powers of the `E_i`, `F_i` and the
weight projections, and is stable under a subring of scalars that contains `q` and `q⁻¹`.  Then
`S` contains the divided powers of the root vectors `E_γ` of every word formed, in the module,
with the braid operators at `q⁻¹` and with `K_i⁻¹` in the place of `K_i`: the root vectors of the
product formula for the quasi-R-matrix. -/
theorem dividedPower_rootVectorE_inv_mem (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q R →ₐ[k] Module.End k V) (P : I → ℤ → Module.End k V)
    (hP : ∀ i, IsSl2WeightModule (q ^ C.d i) (ρ (E k q R i)) (ρ (F k q R i))
      (ρ (K k q R (R.root i))) (ρ (K k q R (-R.root i))) (P i))
    (A' : Subring k) (S : Subring (Module.End k V)) (hS : ∀ a ∈ A', ∀ x ∈ S, a • x ∈ S)
    (hqA : (q : k) ∈ A') (hqA' : ((q⁻¹ : kˣ) : k) ∈ A')
    (hE : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (E k q R i)) n ∈ S)
    (hF : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (F k q R i)) n ∈ S)
    (hPS : ∀ i n, P i n ∈ S) (w : List I) (r : Fin w.length) (n : ℕ) :
    dividedPowerB (q ^ C.d (w.get r))
      (rootVectorE q⁻¹ C (fun i => ρ (E k q R i)) (fun i => ρ (F k q R i))
        (fun i => ρ (K k q R (-R.root i))) (fun i => ρ (K k q R (R.root i))) w r) n ∈ S := by
  have hq' : ∀ n : ℕ, n ≠ 0 → q⁻¹ ^ n ≠ 1 := fun n hn h =>
    hq n hn (by rwa [inv_pow, inv_eq_one] at h)
  have h := dividedPower_map_rootVectorE_mem hq' (ρ.comp (ofRootLatticeInv q R)) P
    (fun i => by
      simpa only [AlgHom.comp_apply, ofRootLatticeInv_E, ofRootLatticeInv_F, ofRootLatticeInv_K,
        rootSum_single_one, rootSum_single_neg_one, neg_neg, inv_pow] using (hP i).inv)
    A' S hS hqA' (by rwa [inv_inv])
    (fun i n => by
      simpa only [AlgHom.comp_apply, ofRootLatticeInv_E, inv_pow, dividedPower_inv] using hE i n)
    (fun i n => by
      simpa only [AlgHom.comp_apply, ofRootLatticeInv_F, inv_pow, dividedPower_inv] using hF i n)
    hPS w r n
  simpa only [map_rootVectorE, AlgHom.comp_apply, ofRootLatticeInv_E, ofRootLatticeInv_F,
    ofRootLatticeInv_K, rootSum_single_one, rootSum_single_neg_one, neg_neg, inv_pow,
    dividedPower_inv] using h

/-- **Divided powers of the root vectors of the product formula**, for the `F_γ`: the subring
`S` of `dividedPower_rootVectorE_inv_mem` contains the divided powers of the root vectors `F_γ`
of every word formed, in the module, with the braid operators at `q⁻¹` and with `K_i⁻¹` in the
place of `K_i`. -/
theorem dividedPower_rootVectorF_inv_mem (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q R →ₐ[k] Module.End k V) (P : I → ℤ → Module.End k V)
    (hP : ∀ i, IsSl2WeightModule (q ^ C.d i) (ρ (E k q R i)) (ρ (F k q R i))
      (ρ (K k q R (R.root i))) (ρ (K k q R (-R.root i))) (P i))
    (A' : Subring k) (S : Subring (Module.End k V)) (hS : ∀ a ∈ A', ∀ x ∈ S, a • x ∈ S)
    (hqA : (q : k) ∈ A') (hqA' : ((q⁻¹ : kˣ) : k) ∈ A')
    (hE : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (E k q R i)) n ∈ S)
    (hF : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (F k q R i)) n ∈ S)
    (hPS : ∀ i n, P i n ∈ S) (w : List I) (r : Fin w.length) (n : ℕ) :
    dividedPowerB (q ^ C.d (w.get r))
      (rootVectorF q⁻¹ C (fun i => ρ (E k q R i)) (fun i => ρ (F k q R i))
        (fun i => ρ (K k q R (-R.root i))) (fun i => ρ (K k q R (R.root i))) w r) n ∈ S := by
  have hq' : ∀ n : ℕ, n ≠ 0 → q⁻¹ ^ n ≠ 1 := fun n hn h =>
    hq n hn (by rwa [inv_pow, inv_eq_one] at h)
  have h := dividedPower_map_rootVectorF_mem hq' (ρ.comp (ofRootLatticeInv q R)) P
    (fun i => by
      simpa only [AlgHom.comp_apply, ofRootLatticeInv_E, ofRootLatticeInv_F, ofRootLatticeInv_K,
        rootSum_single_one, rootSum_single_neg_one, neg_neg, inv_pow] using (hP i).inv)
    A' S hS hqA' (by rwa [inv_inv])
    (fun i n => by
      simpa only [AlgHom.comp_apply, ofRootLatticeInv_E, inv_pow, dividedPower_inv] using hE i n)
    (fun i n => by
      simpa only [AlgHom.comp_apply, ofRootLatticeInv_F, inv_pow, dividedPower_inv] using hF i n)
    hPS w r n
  simpa only [map_rootVectorF, AlgHom.comp_apply, ofRootLatticeInv_E, ofRootLatticeInv_F,
    ofRootLatticeInv_K, rootSum_single_one, rootSum_single_neg_one, neg_neg, inv_pow,
    dividedPower_inv] using h

end rootVectorsInv

section quasi

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {Λ : Type*}
  [AddCommGroup Λ] {R : LatticeDatum C Λ} {k : Type*} [Field k] {q : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

omit [Fintype I] [DecidableEq I] in
/-- Scalars come out of an ordered product. -/
theorem prod_ofFn_smul {A : Type*} [Ring A] [Algebra k A] :
    ∀ (n : ℕ) (c : Fin n → k) (x : Fin n → A),
      (List.ofFn fun r => c r • x r).prod = (∏ r, c r) • (List.ofFn x).prod
  | 0, c, x => by simp
  | n + 1, c, x => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      prod_ofFn_smul n, smul_mul_smul_comm]

/-- The scalar of a term of the `q`-exponential in divided powers lies in every subring that
contains the parameter and its inverse: `(v - v⁻¹)^n / (n)_(v⁻²)! * [n]_v!^2` is
`v^(n(n+1)/2) (1 - v⁻²)^n [n]_v!`. -/
theorem quasiCoeff_mul_qFactorial_mul_qFactorial_mem (A' : Subring k) {v : kˣ}
    (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (hvA : (v : k) ∈ A') (hvA' : ((v⁻¹ : kˣ) : k) ∈ A')
    (n : ℕ) : quasiCoeff k v n * qFactorial v n * qFactorial v n ∈ A' := by
  rw [quasiCoeff_mul_qFactorial hv, Units.val_pow_eq_pow_val]
  exact A'.mul_mem (A'.mul_mem (A'.pow_mem hvA _)
    (A'.pow_mem (A'.sub_mem A'.one_mem (val_zpow_mem A' v hvA hvA' _)) _))
    (qFactorial_mem A' v hvA hvA' n)

omit [Fintype I] [DecidableEq I] in
/-- The product of the two legs of a tensor product is the tensor product of the operators. -/
theorem legL_mul_legR (ρ : Uq k q R →ₐ[k] Module.End k V) (σ : Uq k q R →ₐ[k] Module.End k W)
    (x y : Uq k q R) : legL ρ W x * legR V σ y = TensorProduct.map (ρ x) (σ y) :=
  TensorProduct.ext' fun v w => by
    rw [Module.End.mul_apply, legR_apply_tmul, legL_apply_tmul, TensorProduct.map_tmul]

omit [Fintype I] in
/-- The image under an algebra map out of the quantum group of a lattice datum of a root vector
`E_γ` of the product formula, formed in the quantum group of the root lattice datum, is the root
vector formed with the images of the generators. -/
theorem map_ofRootLattice_rootVectorE_inv {B : Type*} [Ring B] [Algebra k B]
    (ρ : Uq k q R →ₐ[k] B) (w : List I) (r : Fin w.length) :
    ρ (ofRootLattice q R (rootVectorE q⁻¹ C (E k q (RootDatum.rootLattice C))
        (F k q (RootDatum.rootLattice C))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) w r)) =
      rootVectorE q⁻¹ C (fun i => ρ (E k q R i)) (fun i => ρ (F k q R i))
        (fun i => ρ (K k q R (-R.root i))) (fun i => ρ (K k q R (R.root i))) w r := by
  have h := map_rootVectorE (ρ.comp (ofRootLattice q R)) q⁻¹ C (E k q (RootDatum.rootLattice C))
    (F k q (RootDatum.rootLattice C))
    (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)))
    (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) w r
  simpa only [AlgHom.comp_apply, ofRootLattice_E, ofRootLattice_F, ofRootLattice_K,
    rootSum_single_one, rootSum_single_neg_one] using h

omit [Fintype I] in
/-- The image under an algebra map out of the quantum group of a lattice datum of a root vector
`F_γ` of the product formula, formed in the quantum group of the root lattice datum, is the root
vector formed with the images of the generators. -/
theorem map_ofRootLattice_rootVectorF_inv {B : Type*} [Ring B] [Algebra k B]
    (ρ : Uq k q R →ₐ[k] B) (w : List I) (r : Fin w.length) :
    ρ (ofRootLattice q R (rootVectorF q⁻¹ C (E k q (RootDatum.rootLattice C))
        (F k q (RootDatum.rootLattice C))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) w r)) =
      rootVectorF q⁻¹ C (fun i => ρ (E k q R i)) (fun i => ρ (F k q R i))
        (fun i => ρ (K k q R (-R.root i))) (fun i => ρ (K k q R (R.root i))) w r := by
  have h := map_rootVectorF (ρ.comp (ofRootLattice q R)) q⁻¹ C (E k q (RootDatum.rootLattice C))
    (F k q (RootDatum.rootLattice C))
    (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)))
    (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) w r
  simpa only [AlgHom.comp_apply, ofRootLattice_E, ofRootLattice_F, ofRootLattice_K,
    rootSum_single_one, rootSum_single_neg_one] using h

omit [Fintype I] [DecidableEq I] in
/-- An ordered product of powers is the product of the quantum factorials times the ordered
product of the divided powers. -/
theorem prod_ofFn_pow_eq_smul {A : Type*} [Ring A] [Algebra k A]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {n : ℕ} (d : Fin n → ℕ) (hd : ∀ r, d r ≠ 0)
    (x : Fin n → A) (e : Fin n → ℕ) :
    (List.ofFn fun r => x r ^ e r).prod =
      (∏ r, qFactorial (q ^ d r) (e r)) •
        (List.ofFn fun r => dividedPowerB (q ^ d r) (x r) (e r)).prod := by
  rw [← prod_ofFn_smul]
  refine congrArg _ (congrArg _ (funext fun r => ?_))
  refine (qFactorial_smul_dividedPower _ _
    (KBinomial.qFactorial_ne_zero (fun n hn h => ?_) _)).symm
  rw [← pow_mul] at h
  exact hq _ (Nat.mul_ne_zero (hd r) hn) h

/-- **Integrality of the quasi-R-matrix of two modules.**  Let `ρ`, `σ` be modules `V`, `W` of
the quantum group of a lattice datum of finite type at a parameter `q` which is not a root of
unity, each of which is, for every index `i`, a module with finitely many weights over the
quantum `sl₂` of `i`.  Let `A'` be a subring of scalars containing `q` and `q⁻¹`, and `S`, `T`
subrings of the endomorphisms of `V`, `W`, stable under `A'`, that contain the divided powers
`E_i^(n)`, `F_i^(n)` and the weight projections.  Then every part `Θ⁽ᵐ⁾` of the quasi-R-matrix
of `V ⊗ W` is a sum of operators `c • (a ⊗ b)` with `c` in `A'`, `a` in `S` and `b` in `T`: it
lies in every additive subgroup of the endomorphisms of `V ⊗ W` that contains these.

By the product formula `Uq.quasiLevel_eq_sum_quasiTermField`, `Θ⁽ᵐ⁾` is a sum of terms
`∏_r c_r • ∏_r E_r^(e_r) ⊗ ∏_r F_r^(e_r)` in the divided powers of the root vectors of a longest
word, with `c_r = v_r^(e_r (e_r + 1) / 2) (1 - v_r⁻²)^(e_r) [e_r]!` for `v_r = q_(i_r)⁻¹`, and in
a module the divided powers of the root vectors are conjugates of those of the generators by
Lusztig's braid elements (`Uq.dividedPower_rootVectorE_inv_mem`). -/
theorem legQuasi_mem_of_isSl2WeightModule (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q R →ₐ[k] Module.End k V) (σ : Uq k q R →ₐ[k] Module.End k W)
    (P : I → ℤ → Module.End k V) (Q : I → ℤ → Module.End k W)
    (hP : ∀ i, IsSl2WeightModule (q ^ C.d i) (ρ (E k q R i)) (ρ (F k q R i))
      (ρ (K k q R (R.root i))) (ρ (K k q R (-R.root i))) (P i))
    (hQ : ∀ i, IsSl2WeightModule (q ^ C.d i) (σ (E k q R i)) (σ (F k q R i))
      (σ (K k q R (R.root i))) (σ (K k q R (-R.root i))) (Q i))
    (A' : Subring k) (hqA : (q : k) ∈ A') (hqA' : ((q⁻¹ : kˣ) : k) ∈ A')
    (S : Subring (Module.End k V)) (hS : ∀ a ∈ A', ∀ x ∈ S, a • x ∈ S)
    (T : Subring (Module.End k W)) (hT : ∀ a ∈ A', ∀ x ∈ T, a • x ∈ T)
    (hES : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (E k q R i)) n ∈ S)
    (hFS : ∀ i n, dividedPowerB (q ^ C.d i) (ρ (F k q R i)) n ∈ S)
    (hPS : ∀ i n, P i n ∈ S)
    (hET : ∀ i n, dividedPowerB (q ^ C.d i) (σ (E k q R i)) n ∈ T)
    (hFT : ∀ i n, dividedPowerB (q ^ C.d i) (σ (F k q R i)) n ∈ T)
    (hQT : ∀ i n, Q i n ∈ T)
    (S₂ : AddSubgroup (Module.End k (V ⊗[k] W)))
    (hS₂ : ∀ c ∈ A', ∀ a ∈ S, ∀ b ∈ T, c • TensorProduct.map a b ∈ S₂) (m : ℕ) :
    legQuasi (legL ρ W) (legR V σ) m ∈ S₂ := by
  classical
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hfin : {e : Fin w.length → ℕ | UhB.pbwDeg C w e = m}.Finite := by
    refine Set.Finite.subset
      (Fintype.piFinset fun _ : Fin w.length => Finset.range (m + 1)).finite_toSet fun e he => ?_
    have he : UhB.pbwDeg C w e = m := he
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro r
    rw [Finset.mem_range]
    have h1 := UhB.le_pbwDeg C hw.1 e r
    omega
  have hSm : ∀ e, e ∈ hfin.toFinset ↔ UhB.pbwDeg C w e = m := fun e => by
    rw [Set.Finite.mem_toFinset]
    rfl
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Uq k q (RootDatum.rootLattice C) ⊗[k]
      Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k (V ⊗[k] W),
      ∀ x y, Ψ (x ⊗ₜ[k] y) =
        legL ρ W (ofRootLattice q R x) * legR V σ (ofRootLattice q R y) :=
    ⟨Algebra.TensorProduct.lift ((legL ρ W).comp (ofRootLattice q R))
      ((legR V σ).comp (ofRootLattice q R)) fun x y => commute_legL_legR ρ σ _ _,
      fun x y => Algebra.TensorProduct.lift_tmul _ _ _ x y⟩
  have h1 : legQuasi (legL ρ W) (legR V σ) m =
      Ψ (Words.quasiLevel q C
        (fun i => E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
          (1 : Uq k q (RootDatum.rootLattice C)))
        (fun i => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
          F k q (RootDatum.rootLattice C) i) m) := by
    rw [Words.map_quasiLevel]
    simp only [hΨ, map_one, mul_one, one_mul, ofRootLattice_E, ofRootLattice_F]
    rfl
  rw [h1, quasiLevel_eq_sum_quasiTermField hq hw m hfin.toFinset hSm, map_sum]
  refine S₂.sum_mem fun e _ => ?_
  have hd : ∀ r : Fin w.length, C.d (w.get r) ≠ 0 := fun r => (C.d_pos _).ne'
  have h2 : Ψ (quasiTermField k q C w e) =
      ((∏ r, quasiCoeff k (q⁻¹ ^ C.d (w.get r)) (e r)) *
        (∏ r, qFactorial (q ^ C.d (w.get r)) (e r)) *
        ∏ r, qFactorial (q ^ C.d (w.get r)) (e r)) •
      TensorProduct.map
        (List.ofFn fun r : Fin w.length => dividedPowerB (q ^ C.d (w.get r))
          (rootVectorE q⁻¹ C (fun i => ρ (E k q R i)) (fun i => ρ (F k q R i))
            (fun i => ρ (K k q R (-R.root i))) (fun i => ρ (K k q R (R.root i))) w r)
          (e r)).prod
        (List.ofFn fun r : Fin w.length => dividedPowerB (q ^ C.d (w.get r))
          (rootVectorF q⁻¹ C (fun i => σ (E k q R i)) (fun i => σ (F k q R i))
            (fun i => σ (K k q R (-R.root i))) (fun i => σ (K k q R (R.root i))) w r)
          (e r)).prod := by
    rw [quasiTermField, map_smul, hΨ, legL_mul_legR, map_list_prod, map_list_prod,
      map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, List.map_ofFn,
      List.map_ofFn]
    simp only [Function.comp_def, map_pow, map_ofRootLattice_rootVectorE_inv,
      map_ofRootLattice_rootVectorF_inv]
    rw [prod_ofFn_pow_eq_smul hq (fun r => C.d (w.get r)) hd,
      prod_ofFn_pow_eq_smul hq (fun r => C.d (w.get r)) hd, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, smul_smul, smul_smul]
    rfl
  rw [h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine hS₂ _ (A'.prod_mem fun r _ => ?_) _ (S.list_prod_mem fun x hx => ?_) _
    (T.list_prod_mem fun x hx => ?_)
  · have hv : ∀ n : ℕ, n ≠ 0 → (q⁻¹ ^ C.d (w.get r)) ^ n ≠ 1 := fun n hn h => by
      rw [← pow_mul, inv_pow, inv_eq_one] at h
      exact hq _ (Nat.mul_ne_zero (hd r) hn) h
    have h3 := quasiCoeff_mul_qFactorial_mul_qFactorial_mem A' hv
      (by rw [Units.val_pow_eq_pow_val]; exact A'.pow_mem hqA' _)
      (by rw [inv_pow, inv_inv, Units.val_pow_eq_pow_val]; exact A'.pow_mem hqA _) (e r)
    rwa [inv_pow, qFactorial_inv, ← inv_pow] at h3
  · obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact dividedPower_rootVectorE_inv_mem hq ρ P hP A' S hS hqA hqA' hES hFS hPS w r (e r)
  · obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact dividedPower_rootVectorF_inv_mem hq σ Q hQ A' T hT hqA hqA' hET hFT hQT w r (e r)

end quasi

section weightRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [DecidableEq Λ] {G : ReductiveDatum I Λ} {k : Type*} [Field k] {q : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

namespace IsWeightRep

variable {ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V} {w : Λ → Submodule k V}

/-- The projection of a weight module onto the sum of the weight spaces of the weights `x` with
`⟨x, α_i^∨⟩ = n`: the vectors of weight `n` for the quantum `sl₂` of the index `i`. -/
noncomputable def corootProj (h : IsWeightRep ρ w) (i : I) (n : ℤ) : Module.End k V :=
  h.isInternal.diag fun x => if G.coroot i x = n then 1 else 0

/-- The projection `corootProj i n` fixes the vectors of the weights `x` with `⟨x, α_i^∨⟩ = n`
and kills those of the other weights. -/
theorem corootProj_apply_of_mem (h : IsWeightRep ρ w) (i : I) (n : ℤ) {x : Λ} {v : V}
    (hv : v ∈ w x) : h.corootProj i n v = if G.coroot i x = n then v else 0 := by
  rw [corootProj, h.isInternal.diag_apply_of_mem _ hv]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

/-- **The quantum `sl₂` of an index in a weight module.**  A weight module of finite dimension
of the quantum group of a connected reductive group, at a parameter which is not a root of
unity, is for each index `i` a module over quantum `sl₂` with finitely many weights, through
`E_i`, `F_i`, `K_i`, `K_i⁻¹` and the projections `corootProj i n`. -/
theorem isSl2WeightModule [FiniteDimensional k V] (h : IsWeightRep ρ w)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    IsSl2WeightModule (q ^ G.cartan.d i) (ρ (E k q G.latticeDatum i))
      (ρ (F k q G.latticeDatum i)) (ρ (K k q G.latticeDatum (G.latticeDatum.root i)))
      (ρ (K k q G.latticeDatum (-G.latticeDatum.root i))) (h.corootProj i) where
  not_root n hn h' := hq _ (Nat.mul_ne_zero (G.cartan.d_pos i).ne' hn) (by rwa [pow_mul])
  K_mul_K' := by rw [← map_mul, K_mul_K_neg, map_one]
  K'_mul_K := by rw [← map_mul, K_neg_mul_K, map_one]
  K_mul_E := by
    rw [← map_mul, K_mul_E, map_smul, map_mul, LatticeDatum.pairing_root, G.cartan.cartan_diag,
      zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]
  K_mul_F := by
    rw [← map_mul, K_mul_F, map_smul, map_mul, LatticeDatum.pairing_root, G.cartan.cartan_diag,
      ← mul_neg, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]
  E_mul_F := by
    rw [← map_mul, ← map_mul, ← map_sub, E_mul_F_sub, map_smul, map_sub,
      Units.val_inv_eq_inv_val]
  proj_mul m n := h.isInternal.linearMap_ext fun x v hv => by
    rw [Module.End.mul_apply, corootProj_apply_of_mem h i n hv]
    by_cases h1 : G.coroot i x = n
    · rw [if_pos h1, corootProj_apply_of_mem h i m hv]
      by_cases h2 : m = n
      · rw [if_pos h2, if_pos (h1.trans h2.symm), corootProj_apply_of_mem h i n hv, if_pos h1]
      · rw [if_neg h2, if_neg fun h3 => h2 (h3.symm.trans h1), LinearMap.zero_apply]
    · rw [if_neg h1, map_zero]
      by_cases h2 : m = n
      · rw [if_pos h2, corootProj_apply_of_mem h i n hv, if_neg h1]
      · rw [if_neg h2, LinearMap.zero_apply]
  proj_finite := by
    have hfin : {x | w x ≠ ⊥}.Finite :=
      Submodule.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep
    refine (hfin.image (G.coroot i)).subset fun n hn => ?_
    by_contra hcon
    refine hn (h.isInternal.linearMap_ext fun x v hv => ?_)
    rw [corootProj_apply_of_mem h i n hv, LinearMap.zero_apply]
    by_cases h1 : G.coroot i x = n
    · have h2 : w x = ⊥ := by
        by_contra h3
        exact hcon ⟨x, h3, h1⟩
      rw [h2, Submodule.mem_bot] at hv
      rw [hv, ite_self]
    · rw [if_neg h1]
  proj_sum := by
    have hfin : {x | w x ≠ ⊥}.Finite :=
      Submodule.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep
    have hsupp : (Function.support fun n => h.corootProj i n) ⊆
        ((hfin.image (G.coroot i)).toFinset : Set ℤ) := by
      intro n hn
      rw [Set.Finite.coe_toFinset]
      by_contra hcon
      refine hn (h.isInternal.linearMap_ext fun x v hv => ?_)
      rw [corootProj_apply_of_mem h i n hv, LinearMap.zero_apply]
      by_cases h1 : G.coroot i x = n
      · have h2 : w x = ⊥ := by
          by_contra h3
          exact hcon ⟨x, h3, h1⟩
        rw [h2, Submodule.mem_bot] at hv
        rw [hv, ite_self]
      · rw [if_neg h1]
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine h.isInternal.linearMap_ext fun x v hv => ?_
    rw [LinearMap.sum_apply, Module.End.one_apply,
      Finset.sum_eq_single (G.coroot i x) (fun n _ hn => ?_) (fun hn => ?_),
      corootProj_apply_of_mem h i _ hv, if_pos rfl]
    · rw [corootProj_apply_of_mem h i n hv, if_neg fun h1 => hn h1.symm]
    · have h1 : h.corootProj i (G.coroot i x) = 0 := by
        by_contra h2
        exact hn (hsupp h2)
      rw [h1, LinearMap.zero_apply]
  K_mul_proj n := h.isInternal.linearMap_ext fun x v hv => by
    rw [Module.End.mul_apply, LinearMap.smul_apply, corootProj_apply_of_mem h i n hv]
    by_cases h1 : G.coroot i x = n
    · rw [if_pos h1, h.K_apply _ x v hv, ReductiveDatum.latticeDatum_root,
        AddMonoidHom.smul_apply, smul_eq_mul, h1, zpow_mul, zpow_natCast,
        Units.val_zpow_eq_zpow_val]
    · rw [if_neg h1, map_zero, smul_zero]

end IsWeightRep

variable [DecidableEq I] [FiniteDimensional k V] [FiniteDimensional k W]
  {ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V} {wV : Λ → Submodule k V}
  {σ : Uq k q G.latticeDatum →ₐ[k] Module.End k W} {wW : Λ → Submodule k W}

/-- **The quasi-R-matrix preserves lattices.**  Let `V`, `W` be weight modules of finite
dimension of the quantum group of a connected reductive group over a field `k`, at a parameter
`q` which is not a root of unity, and let `A'` be a subring of `k` that contains `q` and `q⁻¹`.
Let `L`, `M` be additive subgroups of `V`, `W` that are stable under `A'`, generated by weight
vectors, and stable under the divided powers `E_i^(n)`, `F_i^(n)`.  Then every part `Θ⁽ᵐ⁾` of
the quasi-R-matrix of `V ⊗ W` maps the subgroup of `V ⊗ W` generated by the tensors `v ⊗ w`
with `v` in `L` and `w` in `M` into itself. -/
theorem legQuasi_apply_mem_closure (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hV : IsWeightRep ρ wV) (hW : IsWeightRep σ wW)
    (A' : Subring k) (hqA : (q : k) ∈ A') (hqA' : ((q⁻¹ : kˣ) : k) ∈ A')
    (L : AddSubgroup V) (hL : ∀ a ∈ A', ∀ v ∈ L, a • v ∈ L)
    (hLw : ∀ v ∈ L, v ∈ AddSubgroup.closure {u | u ∈ L ∧ ∃ x, u ∈ wV x})
    (hLE : ∀ i n, ∀ v ∈ L,
      dividedPowerB (q ^ G.cartan.d i) (ρ (E k q G.latticeDatum i)) n v ∈ L)
    (hLF : ∀ i n, ∀ v ∈ L,
      dividedPowerB (q ^ G.cartan.d i) (ρ (F k q G.latticeDatum i)) n v ∈ L)
    (M : AddSubgroup W) (hM : ∀ a ∈ A', ∀ v ∈ M, a • v ∈ M)
    (hMw : ∀ v ∈ M, v ∈ AddSubgroup.closure {u | u ∈ M ∧ ∃ x, u ∈ wW x})
    (hME : ∀ i n, ∀ v ∈ M,
      dividedPowerB (q ^ G.cartan.d i) (σ (E k q G.latticeDatum i)) n v ∈ M)
    (hMF : ∀ i n, ∀ v ∈ M,
      dividedPowerB (q ^ G.cartan.d i) (σ (F k q G.latticeDatum i)) n v ∈ M)
    (m : ℕ) {t : V ⊗[k] W}
    (ht : t ∈ AddSubgroup.closure {t | ∃ v ∈ L, ∃ w ∈ M, t = v ⊗ₜ[k] w}) :
    legQuasi (legL ρ W) (legR V σ) m t ∈
      AddSubgroup.closure {t | ∃ v ∈ L, ∃ w ∈ M, t = v ⊗ₜ[k] w} := by
  have hPL : ∀ i n, hV.corootProj i n ∈ Module.End.stabilizerSubring k L := fun i n v hv => by
    refine AddSubgroup.closure_induction (p := fun u _ => hV.corootProj i n u ∈ L) ?_ ?_ ?_ ?_
      (hLw v hv)
    · rintro u ⟨hu, x, hx⟩
      rw [hV.corootProj_apply_of_mem i n hx]
      split_ifs
      exacts [hu, L.zero_mem]
    · rw [map_zero]
      exact L.zero_mem
    · intro a b _ _ ha hb
      rw [map_add]
      exact L.add_mem ha hb
    · intro a _ ha
      rw [map_neg]
      exact L.neg_mem ha
  have hQM : ∀ i n, hW.corootProj i n ∈ Module.End.stabilizerSubring k M := fun i n v hv => by
    refine AddSubgroup.closure_induction (p := fun u _ => hW.corootProj i n u ∈ M) ?_ ?_ ?_ ?_
      (hMw v hv)
    · rintro u ⟨hu, x, hx⟩
      rw [hW.corootProj_apply_of_mem i n hx]
      split_ifs
      exacts [hu, M.zero_mem]
    · rw [map_zero]
      exact M.zero_mem
    · intro a b _ _ ha hb
      rw [map_add]
      exact M.add_mem ha hb
    · intro a _ ha
      rw [map_neg]
      exact M.neg_mem ha
  refine legQuasi_mem_of_isSl2WeightModule G.isFiniteType hq ρ σ hV.corootProj hW.corootProj
    (hV.isSl2WeightModule hq) (hW.isSl2WeightModule hq) A' hqA hqA'
    (Module.End.stabilizerSubring k L) (fun a ha x hx v hv => hL a ha _ (hx v hv))
    (Module.End.stabilizerSubring k M) (fun a ha x hx v hv => hM a ha _ (hx v hv))
    (fun i n => hLE i n) (fun i n => hLF i n) hPL (fun i n => hME i n) (fun i n => hMF i n) hQM
    (Module.End.stabilizerSubring k
      (AddSubgroup.closure {t | ∃ v ∈ L, ∃ w ∈ M, t = v ⊗ₜ[k] w})).toAddSubgroup
    (fun c hc a ha b hb t ht => ?_) m t ht
  refine AddSubgroup.closure_induction
    (p := fun t _ => (c • TensorProduct.map a b) t ∈
      AddSubgroup.closure {t | ∃ v ∈ L, ∃ w ∈ M, t = v ⊗ₜ[k] w}) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    rw [LinearMap.smul_apply, TensorProduct.map_tmul, TensorProduct.smul_tmul']
    exact AddSubgroup.subset_closure ⟨_, hL c hc _ (ha v hv), _, hb w hw, rfl⟩
  · rw [map_zero]
    exact AddSubgroup.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact AddSubgroup.add_mem _ hx hy
  · intro x _ hx
    rw [map_neg]
    exact AddSubgroup.neg_mem _ hx

omit [Fintype I] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [DecidableEq Λ] [DecidableEq I]
  [FiniteDimensional k V] in
/-- The span of a set that is stable under scalars is the additive subgroup it generates. -/
theorem mem_closure_of_mem_span {A : Type*} [Semiring A] [Module A V] {s : Set V}
    (hs : ∀ (a : A), ∀ u ∈ s, a • u ∈ s) {v : V} (hv : v ∈ Submodule.span A s) :
    v ∈ AddSubgroup.closure s := by
  refine Submodule.span_induction (p := fun v _ => v ∈ AddSubgroup.closure s)
    (fun u hu => AddSubgroup.subset_closure hu) (AddSubgroup.zero_mem _)
    (fun x y _ _ hx hy => AddSubgroup.add_mem _ hx hy) (fun a x _ hx => ?_) hv
  refine AddSubgroup.closure_induction (p := fun x _ => a • x ∈ AddSubgroup.closure s)
    (fun u hu => AddSubgroup.subset_closure (hs a u hu)) ?_ (fun x y _ _ hx hy => ?_)
    (fun x _ hx => ?_) hx
  · rw [smul_zero]
    exact AddSubgroup.zero_mem _
  · rw [smul_add]
    exact AddSubgroup.add_mem _ hx hy
  · rw [smul_neg]
    exact AddSubgroup.neg_mem _ hx

omit [Fintype I] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [DecidableEq Λ] [DecidableEq I]
  [FiniteDimensional k V] in
/-- A submodule over a ring of scalars `A` of a module over an `A`-algebra `k` is stable under
the image of `A` in `k`. -/
theorem smul_mem_of_mem_range_algebraMap {A : Type*} [CommRing A] [Algebra A k] [Module A V]
    [IsScalarTower A k V] (N : Submodule A V) :
    ∀ a ∈ (algebraMap A k).range, ∀ v ∈ N.toAddSubgroup, a • v ∈ N.toAddSubgroup := by
  rintro _ ⟨a, rfl⟩ v hv
  rw [algebraMap_smul]
  exact N.smul_mem a hv

omit [Fintype I] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [DecidableEq Λ] [DecidableEq I]
  [FiniteDimensional k V] [AddCommGroup Λ] in
/-- A submodule over a ring of scalars that is spanned by its vectors lying in one of the
members of a family of subspaces is generated by them as an additive group. -/
theorem mem_closure_weight_of_mem_span {A : Type*} [CommRing A] [Algebra A k] [Module A V]
    [IsScalarTower A k V] (N : Submodule A V) (w : Λ → Submodule k V)
    (h : ∀ v ∈ N, v ∈ Submodule.span A {u | u ∈ N ∧ ∃ x, u ∈ w x}) :
    ∀ v ∈ N.toAddSubgroup,
      v ∈ AddSubgroup.closure {u | u ∈ N.toAddSubgroup ∧ ∃ x, u ∈ w x} := by
  intro v hv
  refine mem_closure_of_mem_span (A := A) ?_ (h v hv)
  rintro a u ⟨hu, x, hx⟩
  refine ⟨N.smul_mem a hu, x, ?_⟩
  rw [← algebraMap_smul k a u]
  exact (w x).smul_mem _ hx

/-- **The quasi-R-matrix preserves lattices**, for submodules over a ring of scalars.  Let `V`,
`W` be weight modules of finite dimension of the quantum group of a connected reductive group
over a field `k`, at a parameter `q` which is not a root of unity, and let `A` be a commutative
ring with an algebra map to `k` whose image contains `q` and `q⁻¹`.  Let `L`, `M` be
`A`-submodules of `V`, `W` that are spanned by weight vectors and stable under the divided
powers `E_i^(n)`, `F_i^(n)`.  Then every part `Θ⁽ᵐ⁾` of the quasi-R-matrix of `V ⊗ W` maps the
`A`-span of the tensors `v ⊗ w` with `v` in `L` and `w` in `M` into itself. -/
theorem legQuasi_apply_mem_span {A : Type*} [CommRing A] [Algebra A k] [Module A V]
    [IsScalarTower A k V] [Module A W] [IsScalarTower A k W]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hV : IsWeightRep ρ wV) (hW : IsWeightRep σ wW)
    (hqA : (q : k) ∈ (algebraMap A k).range) (hqA' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range)
    (L : Submodule A V) (hLw : ∀ v ∈ L, v ∈ Submodule.span A {u | u ∈ L ∧ ∃ x, u ∈ wV x})
    (hLE : ∀ i n, ∀ v ∈ L,
      dividedPowerB (q ^ G.cartan.d i) (ρ (E k q G.latticeDatum i)) n v ∈ L)
    (hLF : ∀ i n, ∀ v ∈ L,
      dividedPowerB (q ^ G.cartan.d i) (ρ (F k q G.latticeDatum i)) n v ∈ L)
    (M : Submodule A W) (hMw : ∀ v ∈ M, v ∈ Submodule.span A {u | u ∈ M ∧ ∃ x, u ∈ wW x})
    (hME : ∀ i n, ∀ v ∈ M,
      dividedPowerB (q ^ G.cartan.d i) (σ (E k q G.latticeDatum i)) n v ∈ M)
    (hMF : ∀ i n, ∀ v ∈ M,
      dividedPowerB (q ^ G.cartan.d i) (σ (F k q G.latticeDatum i)) n v ∈ M)
    (m : ℕ) {t : V ⊗[k] W}
    (ht : t ∈ Submodule.span A {t | ∃ v ∈ L, ∃ w ∈ M, t = v ⊗ₜ[k] w}) :
    legQuasi (legL ρ W) (legR V σ) m t ∈
      Submodule.span A {t | ∃ v ∈ L, ∃ w ∈ M, t = v ⊗ₜ[k] w} := by
  have ht' : t ∈ AddSubgroup.closure
      {t | ∃ v ∈ L.toAddSubgroup, ∃ w ∈ M.toAddSubgroup, t = v ⊗ₜ[k] w} := by
    refine mem_closure_of_mem_span (A := A) ?_ ht
    rintro a _ ⟨v, hv, w, hw, rfl⟩
    exact ⟨a • v, L.smul_mem a hv, w, hw, TensorProduct.smul_tmul' a v w⟩
  have key := legQuasi_apply_mem_closure hq hV hW (algebraMap A k).range hqA hqA'
    L.toAddSubgroup (smul_mem_of_mem_range_algebraMap L) (mem_closure_weight_of_mem_span L wV hLw)
    hLE hLF
    M.toAddSubgroup (smul_mem_of_mem_range_algebraMap M) (mem_closure_weight_of_mem_span M wW hMw)
    hME hMF m ht'
  exact (AddSubgroup.closure_le (Submodule.span A
    {t | ∃ v ∈ L, ∃ w ∈ M, t = v ⊗ₜ[k] w}).toAddSubgroup).mpr Submodule.subset_span key

end weightRep

end Uq

end QuantumGroup
