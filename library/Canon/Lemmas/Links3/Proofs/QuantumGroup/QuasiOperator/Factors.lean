import Canon.Lemmas.QuantumGroup.RepFd.Integrality
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumInvariant.BraidingIntertwiner
import Canon.Lemmas.QuantumInvariant.BraidingInverse
import Canon.QuantumGroup.LusztigRepQuasiR

/-!
# The factors of the quasi-R-matrix of two finite dimensional objects of `Rep_q(G)`

Over a field in which `q` is no root of unity, a finite dimensional object `V` of `Rep_q(G)` is a
representation of the quantum group of the root lattice.  The official `LusztigRep.quasiR` of two
such objects is a product of factors, one for each letter of a word of the longest element.  The
product of their inverses in the other order is computed here in the tensor square of the quantum
group.  It carries the coproduct of every `F i` to its conjugate, and fixes the tensors whose first
vector is killed by every `E i`.

## Main definitions

* `Published3.Links.QuasiOperator.action`: the action of the quantum group.
* `Published3.Links.QuasiOperator.wordOperator`: the product of the inverse factors.

## Main results

* `Published3.Links.QuasiOperator.wordOperator_mul_quasiR`: it is inverse to the official
  quasi-R-matrix with the two objects exchanged.
* `Published3.Links.QuasiOperator.wordOperator_mul_F`, `wordOperator_apply`: its two properties.
-/

noncomputable section

open scoped TensorProduct
open QuantumGroup HahnSeries

namespace Published3.Links.QuasiOperator

universe u

section Coefficient

variable {R : Type*} [CommRing R]

/-- The coefficients of the official quasi-R-matrix. -/
theorem coefficient_eq (v : Rˣ) (n : ℕ) :
    (-1) ^ n * ((v ^ (-(n.choose 2 : ℤ)) : Rˣ) : R) * curlyQFactorial v n = rootCoeff v⁻¹ n := by
  have hc : curlyQFactorial v n = ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ n * qFactorial v n := by
    induction n with
    | zero => simp [curlyQFactorial]
    | succ n ih =>
      have h := sub_inv_mul_qInt v ((n : ℤ) + 1)
      rw [← Nat.cast_succ, zpow_natCast, zpow_neg, zpow_natCast, Nat.cast_succ] at h
      rw [curlyQFactorial, Finset.prod_range_succ, ← curlyQFactorial, ih, ← h, qFactorial_succ,
        pow_succ]
      ring
  have h1 : 1 - ((v⁻¹ ^ (-2 : ℤ) : Rˣ) : R) = -((v : R) * ((v : R) - ((v⁻¹ : Rˣ) : R))) := by
    rw [inv_zpow', neg_neg, mul_sub, Units.mul_inv, zpow_ofNat, Units.val_pow_eq_pow_val]
    ring
  have h2 : ((v ^ (-(n.choose 2 : ℤ)) : Rˣ) : R) =
      ((v⁻¹ ^ (n * (n + 1) / 2) : Rˣ) : R) * (v : R) ^ n := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    have h3 : n * (n + 1) / 2 = n.choose 2 + n := by
      have h := (n + 1).choose_two_right
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.add_sub_cancel, mul_comm] at h
      rw [← h, add_comm]
    rw [h3, inv_pow, _root_.pow_add, mul_inv, inv_mul_cancel_right, zpow_neg, zpow_natCast]
  rw [hc, h2, rootCoeff, h1, qFactorial_inv, neg_pow ((v : R) * _), mul_pow]
  ring

end Coefficient

section Word

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {q : Kˣ} {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  (φ : Uq K q (RootDatum.rootLattice C) →ₐ[K] A) (ψ : Uq K q (RootDatum.rootLattice C) →ₐ[K] B)

omit [Fintype I] [DecidableEq I] in
/-- The image of an element of `U ⊗ U` with its degrees recorded is a Laurent polynomial, whose
value at `1` is the image of the element. -/
theorem exists_polyToSeries (ℓ : (I →₀ ℤ) →+ ℤ)
    (X : Uq K q (RootDatum.rootLattice C) ⊗[K] Uq K q (RootDatum.rootLattice C)) :
    ∃ P : AddMonoidAlgebra (A ⊗[K] B) ℤ,
      mapCoeff (Algebra.TensorProduct.map φ ψ) (Uq.gradedHom K q (RootDatum.rootLattice C) ℓ X) =
          polyToSeries (A ⊗[K] B) P ∧
        polyEval (A ⊗[K] B) P = Algebra.TensorProduct.map φ ψ X := by
  induction X using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp, by simp⟩
  | add X Y hX hY =>
    obtain ⟨P, hP, hP'⟩ := hX
    obtain ⟨Q, hQ, hQ'⟩ := hY
    exact ⟨P + Q, by rw [map_add, map_add, hP, hQ, map_add], by rw [map_add, hP', hQ', map_add]⟩
  | tmul x y =>
    have hx : x ∈ ⨆ μ, Uq.gradedPart K q (RootDatum.rootLattice C) μ := by
      rw [Uq.iSup_gradedPart_eq_top]
      exact Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx =>
      refine ⟨AddMonoidAlgebra.single (ℓ μ) (Algebra.TensorProduct.map φ ψ (x ⊗ₜ[K] y)), ?_, ?_⟩
      · rw [Uq.gradedHom_tmul ℓ hx, mapCoeff_single, polyToSeries_single]
      · exact polyEval_single _ _
    | zero => exact ⟨0, by simp, by simp⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨P, hP, hP'⟩ := hx
      obtain ⟨Q, hQ, hQ'⟩ := hx'
      exact ⟨P + Q, by rw [TensorProduct.add_tmul, map_add, map_add, hP, hQ, map_add],
        by rw [map_add, hP', hQ', TensorProduct.add_tmul, map_add]⟩

/-- The sum of the first `N` terms of the factor of the position `r` of a word in the product
formula for the quasi-R-matrix of two algebra maps. -/
def rootSum (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) (N : ℕ)
    (r : Fin w.length) : A ⊗[K] B :=
  ∑ n ∈ Finset.range N, Algebra.TensorProduct.map φ ψ (Uq.quasiTerm (q ^ C.d (w.get r))
    (Uq.braidWord K q hC hq (w.take r) (Uq.E K q (RootDatum.rootLattice C) (w.get r)))
    (Uq.braidWord K q hC hq (w.take r) (Uq.F K q (RootDatum.rootLattice C) (w.get r))) n)

variable {φ ψ}

/-- The product of the factors along a word of the longest element intertwines the two coproducts,
where the root vectors are nilpotent. -/
theorem comulBar_mul_prod (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I}
    (hw : C.IsLongestWord w) {N : ℕ}
    (hN : ∀ (r : Fin w.length) (n : ℕ), N ≤ n → φ (Uq.braidWord K q hC hq (w.take r)
      (Uq.E K q (RootDatum.rootLattice C) (w.get r))) ^ n = 0)
    (u : Uq K q (RootDatum.rootLattice C)) :
    Algebra.TensorProduct.map φ ψ (Uq.comulBar K q (RootDatum.rootLattice C) u) *
        (List.ofFn (rootSum φ ψ hC hq w N)).prod =
      (List.ofFn (rootSum φ ψ hC hq w N)).prod *
        Algebra.TensorProduct.map φ ψ (Uq.comul K q (RootDatum.rootLattice C) u) := by
  have hℓ : ∀ r : Fin w.length, 0 < Uq.height (C.wordRoot w r) :=
    fun r => Uq.height_wordRoot_pos hw.1 r
  obtain ⟨P, hP, hP1⟩ := exists_polyToSeries φ ψ Uq.height
    (Uq.comulBar K q (RootDatum.rootLattice C) u)
  obtain ⟨P', hP', hP1'⟩ := exists_polyToSeries φ ψ Uq.height
    (Uq.comul K q (RootDatum.rootLattice C) u)
  have h := congrArg (mapCoeff (Algebra.TensorProduct.map φ ψ))
    (Uq.gradedHom_comulBar_mul_wordFactor hC hq hw Uq.height hℓ u)
  rw [map_mul, map_mul, hP, hP', Uq.wordFactor, map_list_prod, List.map_ofFn] at h
  simp only [Function.comp_def, Uq.quasiFactor, mapCoeff_scaledSeries] at h
  have key := list_prod_sum_mul_eq_of_scaledSeries (fun r => Uq.height (C.wordRoot w r)) hℓ _ N
    (fun r n hn => ?_) P P' h
  · rwa [hP1, hP1'] at key
  · rw [Uq.quasiTerm, map_smul, Algebra.TensorProduct.map_tmul, map_pow, hN r n hn,
      TensorProduct.zero_tmul, smul_zero]

/-- The factor of a position is invertible: its inverse has the coefficients at the inverse
parameter. -/
theorem rootSum_mul_finsum (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I)
    {N : ℕ} (r : Fin w.length)
    (hφ : ∀ n : ℕ, N ≤ n → φ (Uq.braidWord K q hC hq (w.take r)
      (Uq.E K q (RootDatum.rootLattice C) (w.get r))) ^ n = 0)
    (hψ : ∀ n : ℕ, N ≤ n → ψ (Uq.braidWord K q hC hq (w.take r)
      (Uq.E K q (RootDatum.rootLattice C) (w.get r))) ^ n = 0) :
    rootSum φ ψ hC hq w N r * ∑ᶠ n : ℕ, rootCoeff (q ^ C.d (w.get r))⁻¹ n •
      (φ (dividedPowerB (q ^ C.d (w.get r)) (Uq.braidWord K q hC hq (w.take r)
          (Uq.E K q (RootDatum.rootLattice C) (w.get r))) n) ⊗ₜ[K]
        ψ (dividedPowerB (q ^ C.d (w.get r)) (Uq.braidWord K q hC hq (w.take r)
          (Uq.F K q (RootDatum.rootLattice C) (w.get r))) n)) = 1 := by
  set v := q ^ C.d (w.get r) with hv
  set e := Uq.braidWord K q hC hq (w.take r) (Uq.E K q (RootDatum.rootLattice C) (w.get r)) with he
  set f := Uq.braidWord K q hC hq (w.take r) (Uq.F K q (RootDatum.rootLattice C) (w.get r)) with hf
  have hv0 : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1 := fun n hn h =>
    hq _ (Nat.mul_ne_zero (C.d_pos (w.get r)).ne' hn) (by rwa [pow_mul])
  have hmul : ∀ (x : Uq K q (RootDatum.rootLattice C)) (t u : ℕ),
      φ.prod ψ (dividedPowerB v x t) * φ.prod ψ (dividedPowerB v x u) =
        qBinomial v (t + u) t • φ.prod ψ (dividedPowerB v x (t + u)) := fun x t u => by
    rw [← map_mul, dividedPower_mul_dividedPower _ _ (KBinomial.qFactorial_ne_zero hv0 _), map_smul]
  have hN : ∀ t, N ≤ t → φ.prod ψ (dividedPowerB v e t) = 0 := fun t ht => by
    rw [dividedPowerB, map_smul, map_pow]
    refine (congrArg _ (Prod.ext ?_ ?_)).trans (smul_zero _)
    · exact hφ t ht
    · exact hψ t ht
  have h := (rootFactor_mul_rootFactor_inv v (fun t => φ.prod ψ (dividedPowerB v e t))
    (fun t => φ.prod ψ (dividedPowerB v f t)) (by rw [dividedPower_zero, map_one])
    (by rw [dividedPower_zero, map_one]) (hmul e) (hmul f) ⟨N, hN⟩).1
  have hsupp : ∀ c : ℕ → K, (Function.support fun t => c t •
      (φ.prod ψ (dividedPowerB v e t) ⊗ₜ[K] φ.prod ψ (dividedPowerB v f t))) ⊆
        ((Finset.range N : Finset ℕ) : Set ℕ) := fun c t ht => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hn
    exact ht (by simp only [hN t (not_lt.1 hn), TensorProduct.zero_tmul, smul_zero])
  have h' := congrArg (Algebra.TensorProduct.map (AlgHom.fst K A B) (AlgHom.snd K A B)) h
  rw [map_mul, map_one, finsum_eq_sum_of_support_subset _ (hsupp (rootCoeff v)), map_sum,
    map_finsum _ ((Finset.finite_toSet _).subset (hsupp (rootCoeff v⁻¹)))] at h'
  refine Eq.trans (congrArg₂ (· * ·) (Finset.sum_congr rfl fun n _ => ?_)
    (finsum_congr fun n => ?_)) h'
  · rw [Uq.quasiTerm_eq_smul_dividedPower hv0, map_smul, map_smul]
    rfl
  · rw [map_smul]
    rfl

end Word

section Object

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {K : Type u} [Field K] {q : Kˣ}

/-- The projections of a finitely generated object of `Rep_q(G)` on vectors with a degree. -/
theorem corootProj_apply (V : LusztigRep G K q) [Module.Finite K V.V] {x : Λ} {v : V.V}
    (hv : v ∈ V.weight x) (μ : I → ℤ) [Decidable (∀ i, G.coroot i x = μ i)] :
    V.corootProj μ v = if ∀ i, G.coroot i x = μ i then v else 0 := by
  classical
  obtain ⟨S, hS⟩ := V.exists_finset_weight
  have hz : ∀ z ∉ S, V.proj z = 0 := fun z hz => V.linearMap_ext_of_finset hS
    fun z' hz' u hu => V.proj_of_mem_of_ne hu fun e => hz (e ▸ hz')
  have h : V.corootProj μ = ∑ z ∈ S with ∀ i, G.coroot i z = μ i, V.proj z := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun z => ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_filter]
    exact ⟨fun h => ⟨⟨by_contra fun h' => h.2 (hz z h'), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [h, LinearMap.sum_apply]
  by_cases h0 : V.proj x = 0
  · have hv0 : v = 0 := by rw [← V.proj_of_mem hv, h0, LinearMap.zero_apply]
    simp [hv0]
  have hx : x ∈ S := by_contra fun h => h0 (hz x h)
  split_ifs with hμ
  · rw [Finset.sum_eq_single x (fun z _ hzx => V.proj_of_mem_of_ne hv hzx.symm)
      (fun h => absurd (Finset.mem_filter.2 ⟨hx, hμ⟩) h), V.proj_of_mem hv]
  · exact Finset.sum_eq_zero fun z hz => V.proj_of_mem_of_ne hv fun e =>
      hμ (e ▸ (Finset.mem_filter.1 hz).2)

/-- The projections of a finitely generated object of `Rep_q(G)` for one index. -/
theorem coordProj_apply (V : LusztigRep G K q) [Module.Finite K V.V] {x : Λ} {v : V.V}
    (hv : v ∈ V.weight x) (i : I) (n : ℤ) :
    coordProj V.corootProj i n v = if G.coroot i x = n then v else 0 := by
  classical
  obtain ⟨S, hS⟩ := V.exists_finset_weight
  let c : Λ → I → ℤ := fun x i => G.coroot i x
  have hz : ∀ μ ∉ S.image c, V.corootProj μ = 0 := fun μ hμ => V.linearMap_ext_of_finset hS
    fun z hz u hu => (corootProj_apply V hu μ).trans (if_neg fun h =>
      hμ (Finset.mem_image.2 ⟨z, hz, funext h⟩))
  have h : coordProj V.corootProj i n = ∑ μ ∈ S.image c with μ i = n, V.corootProj μ := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun μ => ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_filter]
    exact ⟨fun h => ⟨⟨by_contra fun h' => h.2 (hz μ h'), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [h, LinearMap.sum_apply]
  have hc : ∀ μ, V.corootProj μ v = if c x = μ then v else 0 := fun μ =>
    (corootProj_apply V hv μ).trans (if_congr funext_iff.symm rfl rfl)
  by_cases h0 : V.corootProj (c x) = 0
  · have hv0 : v = 0 := by
      rw [← (hc (c x)).trans (if_pos rfl), h0, LinearMap.zero_apply]
    simp [hv0]
  have hx : c x ∈ S.image c := by_contra fun h => h0 (hz _ h)
  simp only [hc]
  split_ifs with hn
  · rw [Finset.sum_eq_single (c x) (fun μ _ h => if_neg h.symm)
      (fun h => absurd (Finset.mem_filter.2 ⟨hx, hn⟩) h), if_pos rfl]
  · exact Finset.sum_eq_zero fun μ hμ => if_neg fun e => hn (by
      have := (Finset.mem_filter.1 hμ).2
      rw [← e] at this
      exact this)

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (V : LusztigRep G K q)

include hq in
/-- The element `q_i - q_i⁻¹` is not zero. -/
theorem sub_inv_ne_zero (i : I) :
    ((q ^ G.cartan.d i : Kˣ) : K) - (((q ^ G.cartan.d i)⁻¹ : Kˣ) : K) ≠ 0 := by
  have h := KBinomial.sub_inv_ne_zero (v := q ^ G.cartan.d i)
    fun n hn h => hq _ (Nat.mul_ne_zero (G.cartan.d_pos i).ne' hn) (by rwa [pow_mul])
  rwa [← Units.val_inv_eq_inv_val] at h

/-- The action of the quantum group of the weight lattice on an object of `Rep_q(G)`. -/
def latticeAction : Uq K q G.latticeDatum →ₐ[K] Module.End K V.V :=
  V.ρ.comp (RestrictedUq.ofUq G.latticeDatum K q (sub_inv_ne_zero hq))

/-- The action of the quantum group of the root lattice on an object of `Rep_q(G)`. -/
def action : Uq K q (RootDatum.rootLattice G.cartan) →ₐ[K] Module.End K V.V :=
  (latticeAction hq V).comp (Uq.ofRootLattice q G.latticeDatum)

/-- The action of `E_i` of the quantum group of the weight lattice. -/
theorem latticeAction_E (i : I) : latticeAction hq V (Uq.E K q G.latticeDatum i) =
    V.ρ (RestrictedUq.E G.latticeDatum K q i 1) := by
  rw [latticeAction, AlgHom.comp_apply, RestrictedUq.ofUq_E]

/-- The action of `F_i` of the quantum group of the weight lattice. -/
theorem latticeAction_F (i : I) : latticeAction hq V (Uq.F K q G.latticeDatum i) =
    V.ρ (RestrictedUq.F G.latticeDatum K q i 1) := by
  rw [latticeAction, AlgHom.comp_apply, RestrictedUq.ofUq_F]

/-- The action of `K_μ` of the quantum group of the weight lattice. -/
theorem latticeAction_K (μ : Λ →+ ℤ) : latticeAction hq V (Uq.K K q G.latticeDatum μ) =
    V.ρ (RestrictedUq.K G.latticeDatum K q μ) := by
  rw [latticeAction, AlgHom.comp_apply, RestrictedUq.ofUq_K]

/-- The degrees of an object of `Rep_q(G)` are weights for the action of the quantum group. -/
theorem isWeightRep [DecidableEq Λ] : Uq.IsWeightRep (latticeAction hq V) V.weight where
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top V.iSupIndep_weight
    V.iSup_weight
  K_apply μ x v hv := by rw [latticeAction_K, V.K_apply μ x v hv]
  E_mem i x v hv := by
    rw [latticeAction_E]
    exact one_nsmul (G.root i) ▸ V.E_mem i 1 x v hv
  F_mem i x v hv := by
    rw [latticeAction_F]
    exact one_nsmul (G.root i) ▸ V.F_mem i 1 x v hv

/-- The action of `E_i`. -/
theorem action_E (i : I) : action hq V (Uq.E K q (RootDatum.rootLattice G.cartan) i) =
    V.ρ (RestrictedUq.E G.latticeDatum K q i 1) := by
  rw [action, AlgHom.comp_apply, Uq.ofRootLattice_E, latticeAction_E]

/-- The action of `F_i`. -/
theorem action_F (i : I) : action hq V (Uq.F K q (RootDatum.rootLattice G.cartan) i) =
    V.ρ (RestrictedUq.F G.latticeDatum K q i 1) := by
  rw [action, AlgHom.comp_apply, Uq.ofRootLattice_F, latticeAction_F]

/-- The action of `K_μ`. -/
theorem action_K (μ : I →₀ ℤ) : action hq V (Uq.K K q (RootDatum.rootLattice G.cartan) μ) =
    V.ρ (RestrictedUq.K G.latticeDatum K q (Uq.rootSum G.latticeDatum μ)) := by
  rw [action, AlgHom.comp_apply, Uq.ofRootLattice_K, latticeAction_K]

include hq in
/-- The quantum factorials at `q_i` are not zero. -/
theorem qFactorial_ne_zero (i : I) (n : ℕ) : qFactorial (q ^ G.cartan.d i) n ≠ 0 :=
  KBinomial.qFactorial_ne_zero (v := q ^ G.cartan.d i)
    (fun n hn h => hq _ (Nat.mul_ne_zero (G.cartan.d_pos i).ne' hn) (by rwa [pow_mul])) n

/-- The divided powers of `E_i` act by the divided powers of the action of `E_i`. -/
theorem rho_E (i : I) (n : ℕ) : V.ρ (RestrictedUq.E G.latticeDatum K q i n) =
    dividedPowerB (q ^ G.cartan.d i)
      (action hq V (Uq.E K q (RootDatum.rootLattice G.cartan) i)) n := by
  rw [dividedPowerB, action_E, ← map_pow, RestrictedUq.E_one_pow, map_smul, smul_smul,
    Ring.inverse_mul_cancel _ (qFactorial_ne_zero hq i n).isUnit, one_smul]

/-- The divided powers of `F_i` act by the divided powers of the action of `F_i`. -/
theorem rho_F (i : I) (n : ℕ) : V.ρ (RestrictedUq.F G.latticeDatum K q i n) =
    dividedPowerB (q ^ G.cartan.d i)
      (action hq V (Uq.F K q (RootDatum.rootLattice G.cartan) i)) n := by
  rw [dividedPowerB, action_F, ← map_pow, RestrictedUq.F_one_pow, map_smul, smul_smul,
    Ring.inverse_mul_cancel _ (qFactorial_ne_zero hq i n).isUnit, one_smul]

/-- The operators of one index make the object a weight module for the quantum group of rank one. -/
theorem isSl2WeightModule [Module.Finite K V.V] (i : I) :
    IsSl2WeightModule (q ^ G.cartan.d i)
      (action hq V (Uq.E K q (RootDatum.rootLattice G.cartan) i))
      (action hq V (Uq.F K q (RootDatum.rootLattice G.cartan) i))
      (action hq V (Uq.K K q (RootDatum.rootLattice G.cartan) (Finsupp.single i 1)))
      (action hq V (Uq.K K q (RootDatum.rootLattice G.cartan) (Finsupp.single i (-1))))
      (coordProj V.corootProj i) := by
  classical
  have h := (isWeightRep hq V).isSl2WeightModule hq i
  have hP : (isWeightRep hq V).corootProj i = coordProj V.corootProj i :=
    funext fun n => V.linearMap_ext fun x v hv => by
      rw [Uq.IsWeightRep.corootProj_apply_of_mem _ i n hv, coordProj_apply V hv]
  rw [hP, latticeAction_E, latticeAction_F, latticeAction_K, latticeAction_K] at h
  rwa [action_E, action_F, action_K, action_K, Uq.rootSum_single_one, Uq.rootSum_single_neg_one]

variable [DecidableEq I]

/-- The braid operator of an index carries the action of an element to that of its image under the
braid automorphism. -/
theorem braidElt_mul_action [Module.Finite K V.V] (hC : G.cartan.IsFiniteType) (i : I)
    (u : Uq K q (RootDatum.rootLattice G.cartan)) :
    braidElt (q ^ G.cartan.d i) (fun n => V.ρ (RestrictedUq.E G.latticeDatum K q i n))
        (fun n => V.ρ (RestrictedUq.F G.latticeDatum K q i n)) (coordProj V.corootProj i) *
        action hq V u =
      action hq V (Uq.braid K q hC hq i u) *
        braidElt (q ^ G.cartan.d i) (fun n => V.ρ (RestrictedUq.E G.latticeDatum K q i n))
          (fun n => V.ρ (RestrictedUq.F G.latticeDatum K q i n)) (coordProj V.corootProj i) := by
  have h := isSl2WeightModule hq V i
  simp only [rho_E hq, rho_F hq]
  induction u using Uq.induction_on with
  | algebraMap c =>
    rw [AlgEquiv.commutes, AlgHom.commutes]
    exact (Algebra.commutes c _).symm
  | E j =>
    rw [Uq.braid_E]
    exact Uq.braidElt_mul_map_E_of_isSl2WeightModule hq h j
  | F j =>
    rw [Uq.braid_F]
    exact Uq.braidElt_mul_map_F_of_isSl2WeightModule hq h j
  | K μ =>
    rw [Uq.braid_K]
    exact Uq.braidElt_mul_map_K_of_isSl2WeightModule h μ
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul, map_mul]

/-- Conjugation by the braid operators along a word carries the action of an element to that of its
image under the braid automorphisms. -/
theorem braidConj_action [Module.Finite K V.V] (hC : G.cartan.IsFiniteType) (w : List I)
    (u : Uq K q (RootDatum.rootLattice G.cartan)) :
    braidConj (fun i => q ^ G.cartan.d i)
        (fun i n => V.ρ (RestrictedUq.E G.latticeDatum K q i n))
        (fun i n => V.ρ (RestrictedUq.F G.latticeDatum K q i n)) V.corootProj w (action hq V u) =
      action hq V (Uq.braidWord K q hC hq w u) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    refine (congrArg (fun y => braidElt _ _ _ _ * y * braidElt _ _ _ _) ih).trans ?_
    rw [braidElt_mul_action hq V hC i, mul_assoc, Uq.braidWord_cons]
    refine (congrArg (_ * ·) ?_).trans (mul_one _)
    have h := isSl2WeightModule hq V i
    simp only [rho_E hq, rho_F hq]
    exact braidElt_mul_braidElt_inv h.not_root h.K_mul_K' h.K'_mul_K h.K_mul_E h.K_mul_F h.E_mul_F
      h.proj_mul h.proj_finite h.proj_sum h.K_mul_proj

/-- The divided powers of the positive root vectors. -/
theorem braidConj_rho_E [Module.Finite K V.V] (hC : G.cartan.IsFiniteType) (w : List I) (i : I)
    (n : ℕ) : braidConj (fun i => q ^ G.cartan.d i)
        (fun i n => V.ρ (RestrictedUq.E G.latticeDatum K q i n))
        (fun i n => V.ρ (RestrictedUq.F G.latticeDatum K q i n)) V.corootProj w
        (V.ρ (RestrictedUq.E G.latticeDatum K q i n)) =
      action hq V (dividedPowerB (q ^ G.cartan.d i)
        (Uq.braidWord K q hC hq w (Uq.E K q (RootDatum.rootLattice G.cartan) i)) n) := by
  conv_lhs => arg 6; rw [rho_E hq, ← map_dividedPower]
  rw [braidConj_action hq V hC]
  exact congrArg _ (by rw [dividedPowerB, dividedPowerB, map_smul, map_pow])

/-- The divided powers of the negative root vectors. -/
theorem braidConj_rho_F [Module.Finite K V.V] (hC : G.cartan.IsFiniteType) (w : List I) (i : I)
    (n : ℕ) : braidConj (fun i => q ^ G.cartan.d i)
        (fun i n => V.ρ (RestrictedUq.E G.latticeDatum K q i n))
        (fun i n => V.ρ (RestrictedUq.F G.latticeDatum K q i n)) V.corootProj w
        (V.ρ (RestrictedUq.F G.latticeDatum K q i n)) =
      action hq V (dividedPowerB (q ^ G.cartan.d i)
        (Uq.braidWord K q hC hq w (Uq.F K q (RootDatum.rootLattice G.cartan) i)) n) := by
  conv_lhs => arg 6; rw [rho_F hq, ← map_dividedPower]
  rw [braidConj_action hq V hC]
  exact congrArg _ (by rw [dividedPowerB, dividedPowerB, map_smul, map_pow])

/-- The positive root vectors act nilpotently. -/
theorem exists_pow_eq_zero [Module.Finite K V.V] (hC : G.cartan.IsFiniteType) (w : List I) :
    ∃ N, ∀ (r : Fin w.length) (n : ℕ), N ≤ n → action hq V (Uq.braidWord K q hC hq (w.take r)
      (Uq.E K q (RootDatum.rootLattice G.cartan) (w.get r))) ^ n = 0 := by
  choose M hM using fun i => (isSl2WeightModule hq V i).exists_dividedPower_eq_zero
  refine ⟨Finset.univ.sup M, fun r n hn => ?_⟩
  have h : action hq V (Uq.E K q (RootDatum.rootLattice G.cartan) (w.get r)) ^ n = 0 := by
    rw [← qFactorial_smul_dividedPower _ _ (qFactorial_ne_zero (G := G) hq (w.get r) n),
      (hM (w.get r)).1 n ((Finset.le_sup (Finset.mem_univ _)).trans hn), smul_zero]
  rw [← map_pow, ← map_pow, ← braidConj_action hq V hC, map_pow, h, braidConj_zero]

/-- The product of the inverse factors of the quasi-R-matrix in the order of the word, for two
objects, each cut after `N` terms. -/
def wordOperator (W : LusztigRep G K q) (hC : G.cartan.IsFiniteType) (w : List I) (N : ℕ) :
    Module.End K (V.V ⊗[K] W.V) :=
  Module.endTensorEndAlgHom (R := K) (S := K) (A := K) (M := V.V) (N := W.V)
    (List.ofFn (rootSum (action hq V) (action hq W) hC hq w N)).prod

variable (W : LusztigRep G K q) [Module.Finite K V.V] [Module.Finite K W.V]

/-- The product of the factors in the order of the word is inverse to the official
quasi-R-matrix, with the two objects exchanged. -/
theorem wordOperator_mul_quasiR (hC : G.cartan.IsFiniteType) {w : List I}
    (hw : G.cartan.IsLongestWord w) {N : ℕ}
    (hV : ∀ (r : Fin w.length) (n : ℕ), N ≤ n → action hq V (Uq.braidWord K q hC hq (w.take r)
      (Uq.E K q (RootDatum.rootLattice G.cartan) (w.get r))) ^ n = 0)
    (hW : ∀ (r : Fin w.length) (n : ℕ), N ≤ n → action hq W (Uq.braidWord K q hC hq (w.take r)
      (Uq.E K q (RootDatum.rootLattice G.cartan) (w.get r))) ^ n = 0) :
    wordOperator hq V W hC w N *
      (TensorProduct.comm K W.V V.V).conjAlgEquiv K (LusztigRep.quasiR W V w) = 1 := by
  let T : Module.End K V.V ⊗[K] Module.End K W.V →ₐ[K] Module.End K (V.V ⊗[K] W.V) :=
    Module.endTensorEndAlgHom (R := K) (S := K) (A := K) (M := V.V) (N := W.V)
  let T' : Module.End K W.V ⊗[K] Module.End K V.V →ₐ[K] Module.End K (V.V ⊗[K] W.V) :=
    ((TensorProduct.comm K W.V V.V).conjAlgEquiv K).toAlgHom.comp
      (Module.endTensorEndAlgHom (R := K) (S := K) (A := K) (M := W.V) (N := V.V))
  have hT : ∀ a b, T' (a ⊗ₜ b) = T (b ⊗ₜ a) := fun a b => TensorProduct.ext' fun x y => rfl
  rw [LusztigRep.quasiR, if_pos hw, quasiRFormula, wordOperator]
  change T _ * T' _ = 1
  rw [map_list_prod, map_list_prod, List.map_reverse, List.map_ofFn, List.map_ofFn]
  refine prod_ofFn_mul_prod_reverse_ofFn _ _ fun r => ?_
  have h := congrArg T (rootSum_mul_finsum hC hq w r (hV r) (hW r))
  have hz : ∀ n, N ≤ n → action hq V (dividedPowerB (q ^ G.cartan.d (w.get r))
      (Uq.braidWord K q hC hq (w.take r)
        (Uq.E K q (RootDatum.rootLattice G.cartan) (w.get r))) n) = 0 := fun n hn => by
    rw [dividedPowerB, map_smul, map_pow, hV r n hn, smul_zero]
  rw [map_mul, map_one, map_finsum _ ((Set.finite_Iio N).subset fun n hn =>
    Set.mem_Iio.2 (lt_of_not_ge fun h => hn (by
      simp only [hz n h, TensorProduct.zero_tmul, smul_zero])))] at h
  refine Eq.trans (congrArg (T _ * ·) ?_) h
  simp only [coefficient_eq, braidConj_rho_E hq _ hC, braidConj_rho_F hq _ hC]
  refine (map_finsum _ ((Set.finite_Iio N).subset fun n hn =>
    Set.mem_Iio.2 (lt_of_not_ge fun h => hn (by
      simp only [hz n h, TensorProduct.tmul_zero, smul_zero])))).trans (finsum_congr fun n => ?_)
  rw [map_smul, map_smul, hT]

omit [Module.Finite K V.V] [Module.Finite K W.V] in
/-- The product of the factors carries the coproduct of `F i` to its conjugate. -/
theorem wordOperator_mul_F (hC : G.cartan.IsFiniteType) {w : List I}
    (hw : G.cartan.IsLongestWord w) {N : ℕ}
    (hV : ∀ (r : Fin w.length) (n : ℕ), N ≤ n → action hq V (Uq.braidWord K q hC hq (w.take r)
      (Uq.E K q (RootDatum.rootLattice G.cartan) (w.get r))) ^ n = 0) (i : I) :
    wordOperator hq V W hC w N *
        (TensorProduct.map (V.ρ (RestrictedUq.K G.latticeDatum K q (-G.latticeDatum.root i)))
            (W.ρ (RestrictedUq.F G.latticeDatum K q i 1)) +
          TensorProduct.map (V.ρ (RestrictedUq.F G.latticeDatum K q i 1)) 1) =
      (TensorProduct.map (V.ρ (RestrictedUq.K G.latticeDatum K q (G.latticeDatum.root i)))
            (W.ρ (RestrictedUq.F G.latticeDatum K q i 1)) +
          TensorProduct.map (V.ρ (RestrictedUq.F G.latticeDatum K q i 1)) 1) *
        wordOperator hq V W hC w N := by
  have h := congrArg (Module.endTensorEndAlgHom (R := K) (S := K) (A := K) (M := V.V) (N := W.V))
    (comulBar_mul_prod (φ := action hq V) (ψ := action hq W) hC hq hw hV
      (Uq.F K q (RootDatum.rootLattice G.cartan) i))
  simp only [map_mul, Uq.comulBar_F, Uq.comul_F, map_add, Algebra.TensorProduct.map_tmul, map_one,
    action_F, action_K, map_neg, Uq.rootSum_root, Module.endTensorEndAlgHom_apply] at h
  rw [add_comm (TensorProduct.map (V.ρ (RestrictedUq.K G.latticeDatum K q
      (-G.latticeDatum.root i))) _), add_comm (TensorProduct.map (V.ρ (RestrictedUq.K G.latticeDatum
      K q (G.latticeDatum.root i))) _)]
  exact h.symm

omit [Module.Finite K V.V] [Module.Finite K W.V] in
/-- The product of the factors fixes the tensors whose first vector is killed by every `E i`. -/
theorem wordOperator_apply (hC : G.cartan.IsFiniteType) {w : List I}
    (hw : G.cartan.IsReducedWord w) {N : ℕ} (hN : 0 < N) {x : V.V}
    (hx : ∀ i, V.ρ (RestrictedUq.E G.latticeDatum K q i 1) x = 0) (y : W.V) :
    wordOperator hq V W hC w N (x ⊗ₜ[K] y) = x ⊗ₜ[K] y := by
  have hpos : ∀ u ∈ Uq.posPart K q (RootDatum.rootLattice G.cartan),
      action hq V u x = Uq.counit K q (RootDatum.rootLattice G.cartan) u • x := fun u hu => by
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      rw [action_E, hx, Uq.counit_E, zero_smul]
    | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]; rfl
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]
    | mul a b _ _ ha hb =>
      rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, map_mul, mul_comm]
  have hroot : ∀ r : Fin w.length, action hq V (Uq.braidWord K q hC hq (w.take r)
      (Uq.E K q (RootDatum.rootLattice G.cartan) (w.get r))) x = 0 := fun r => by
    rw [hpos _ (Uq.braidWord_take_E_mem_posPart hC hq hw r).1,
      Uq.counit_eq_zero_of_mem_gradedPart (G.cartan.wordRoot_ne_zero w r)
        (Uq.braidWord_mem_gradedPart hC hq (w.take r)
          (Uq.E_mem_gradedPart K q (RootDatum.rootLattice G.cartan) (w.get r))), zero_smul]
  rw [wordOperator, map_list_prod, List.map_ofFn]
  have hfix : ∀ L : List (Module.End K (V.V ⊗[K] W.V)), (∀ f ∈ L, f (x ⊗ₜ y) = x ⊗ₜ y) →
      L.prod (x ⊗ₜ y) = x ⊗ₜ y := fun L hL => by
    induction L with
    | nil => rfl
    | cons f L ih =>
      rw [List.prod_cons, Module.End.mul_apply, ih fun g hg => hL g (List.mem_cons_of_mem _ hg),
        hL f List.mem_cons_self]
  refine hfix _ fun f hf => ?_
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hf
  rw [Function.comp_apply, rootSum, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_single 0 (fun n _ hn => ?_) fun h => absurd (Finset.mem_range.2 hN) h]
  · simp [Uq.quasiTerm, Uq.quasiCoeff, ← Algebra.TensorProduct.one_def]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Uq.quasiTerm, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
      Module.endTensorEndAlgHom_apply, LinearMap.smul_apply]
    refine (congrArg _ ?_).trans (smul_zero _)
    change (action hq V (_ ^ (n + 1)) x) ⊗ₜ[K] _ = 0
    rw [pow_succ, map_mul, Module.End.mul_apply, hroot, map_zero, TensorProduct.zero_tmul]

end Object

end Published3.Links.QuasiOperator
