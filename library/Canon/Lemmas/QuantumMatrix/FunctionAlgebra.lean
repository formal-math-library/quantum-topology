import Canon.Lemmas.QuantumGroup.ExteriorPowerHom
import Canon.Lemmas.QuantumGroup.GlVectorRep
import Canon.Lemmas.QuantumGroup.HighestWeight.TopWeight
import Canon.Lemmas.QuantumMatrix.GlEmbedding
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumGroup.FunctionAlgebra

/-!
# `O_q(SL_n)` as a quantum function algebra

Let `K` be an algebraically closed field in which `2 ≠ 0`, let `q` be a unit of `K` that is not a
root of unity and let `n` be positive.  The quantum function algebra `O_q(G)` of type `A_{n-1}` is
the Hopf algebra of the matrix coefficients of the finite-dimensional representations of type 1 of
`U_q(sl_n)` (`QuantumGroup.functionAlgebra`).  It is the Hopf algebra `OqSL K q n` with the
generators `x i j` and the relations of Faddeev, Reshetikhin and Takhtajan: `x i j` is the matrix
coefficient `(i, j)` of the vector representation.

* `QuantumGroup.OqSL.exists_bialgEquiv_functionAlgebra`: the isomorphism of bialgebras.
* `QuantumGroup.hasCoeffsIn_of_isTypeOne`: every matrix coefficient of a finite-dimensional
  representation of type 1 is a sum of products of matrix coefficients of the vector
  representation.

For the second statement, the quantum exterior powers of the vector representation are quotients of
its tensor powers, and the products of their highest weight vectors have every dominant weight; a
representation with a highest weight vector of weight `λ` has all the matrix coefficients of the
simple module `V_λ`, which is a quotient of the submodule spanned by that vector.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory WithConv

universe u v

noncomputable section

namespace Hopf.FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
  (S : Subalgebra k (WithConv (A →ₗ[k] k)))

/-- The matrix coefficients of the representation lie in the subalgebra. -/
def HasCoeffsIn (M : FDRep k A) : Prop :=
  ∀ (v : M.V) (φ : Module.Dual k M.V), toConv (M.coeff v φ) ∈ S

variable {S} {M N : FDRep k A}

/-- The matrix coefficients of the trivial representation are the multiples of the counit. -/
theorem hasCoeffsIn_unit : HasCoeffsIn S (𝟙_ (FDRep k A)) := by
  intro (v : k) (φ : Module.Dual k k)
  have h : toConv ((𝟙_ (FDRep k A)).coeff v φ) = φ v • (1 : WithConv (A →ₗ[k] k)) := by
    refine WithConv.ext (LinearMap.ext fun x => ?_)
    change φ (Coalgebra.counit (R := k) x * v) = φ v * Coalgebra.counit (R := k) x
    rw [← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
  exact h ▸ S.smul_mem S.one_mem _

/-- The matrix coefficients depend linearly on the vector and on the functional. -/
def coeffLin (M : FDRep k A) : M.V →ₗ[k] Module.Dual k M.V →ₗ[k] WithConv (A →ₗ[k] k) :=
  LinearMap.mk₂ k (fun v φ => toConv (M.coeff v φ))
    (fun v w φ => WithConv.ext (LinearMap.ext fun x => by simp [coeff_apply]))
    (fun c v φ => WithConv.ext (LinearMap.ext fun x => by simp [coeff_apply]))
    (fun v φ ψ => WithConv.ext (LinearMap.ext fun x => by simp [coeff_apply]))
    fun c v φ => WithConv.ext (LinearMap.ext fun x => by simp [coeff_apply])

/-- The matrix coefficients of a tensor product are sums of products of matrix coefficients. -/
theorem HasCoeffsIn.tensor (hM : HasCoeffsIn S M) (hN : HasCoeffsIn S N) :
    HasCoeffsIn S (M ⊗ N) := by
  intro (v : M.V ⊗[k] N.V) (φ : Module.Dual k (M.V ⊗[k] N.V))
  change coeffLin (M ⊗ N) v φ ∈ Subalgebra.toSubmodule S
  obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv k M.V N.V).surjective φ
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | tmul φ ψ =>
    induction v using TensorProduct.induction_on with
    | zero => exact (LinearMap.congr_fun (map_zero (coeffLin (M ⊗ N))) _) ▸ Submodule.zero_mem _
    | add a b ha hb =>
      exact (LinearMap.congr_fun (map_add (coeffLin (M ⊗ N)) a b) _) ▸ Submodule.add_mem _ ha hb
    | tmul v w =>
      have h := S.mul_mem (hM v φ) (hN w ψ)
      rw [toConv_coeff_mul_toConv_coeff] at h
      exact h

/-- The matrix coefficients of a quotient are matrix coefficients. -/
theorem HasCoeffsIn.of_surjective (hM : HasCoeffsIn S M) {f : M.V →ₗ[k] N.V}
    (hf : IsRepHom M.ρ N.ρ f) (hs : Function.Surjective f) : HasCoeffsIn S N := by
  intro w φ
  obtain ⟨v, rfl⟩ := hs w
  have h : toConv (N.coeff (f v) φ) = toConv (M.coeff v (φ ∘ₗ f)) :=
    WithConv.ext (LinearMap.ext fun x => congrArg φ (hf.apply x v).symm)
  exact h ▸ hM v _

end Hopf.FDRep

namespace QuantumGroup

open Hopf.FDRep

section Highest

variable {I : Type v} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

/-- A representation with a highest weight vector of weight `wt` has all the matrix coefficients of
the simple module of highest weight `wt`. -/
theorem exists_coeff_eq_of_isHighestWeightVector (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C)))
    {wt : (I →₀ ℤ) →+ ℤ} {v : RepModule M.ρ}
    (hv : IsHighestWeightVector q (RootDatum.rootLattice C) (RepModule M.ρ) wt v)
    (w : SimpleModule q (RootDatum.rootLattice C) wt)
    (φ : Module.Dual k (SimpleModule q (RootDatum.rootLattice C) wt)) :
    ∃ (w' : M.V) (φ' : Module.Dual k M.V), ∀ u, φ (u • w) = M.coeff w' φ' u := by
  classical
  have hsep := Uq.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice C hC)
  let f := vermaDesc hv
  obtain ⟨m, rfl⟩ := SimpleModule.mk_surjective q (RootDatum.rootLattice C) wt w
  have hφ : φ ∘ₗ (SimpleModule.mk q (RootDatum.rootLattice C) wt).restrictScalars k ∈
      LinearMap.range (f.restrictScalars k).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    have hx' : x ∈ LinearMap.ker f := hx
    have hf : LinearMap.ker f ≠ ⊤ := fun h => hv.1 <| by
      rw [← vermaDesc_vermaVac hv]
      exact LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
    have : SimpleModule.mk q (RootDatum.rootLattice C) wt x = 0 := by
      rw [SimpleModule.mk_eq_zero_iff, VermaModuleB.maximalSubmodule_eq_sSup hsep]
      exact (le_sSup (a := LinearMap.ker f) hf) hx'
    exact (congrArg φ this).trans (map_zero φ)
  obtain ⟨φ', hφ'⟩ := hφ
  refine ⟨f m, φ', fun u => ?_⟩
  rw [← map_smul]
  exact (LinearMap.congr_fun hφ' (u • m)).symm.trans (congrArg φ' (map_smul f u m))

omit [Fintype I] in
/-- Highest weight vectors `v` and `w` of two representations give the highest weight vector
`v ⊗ w` of their tensor product. -/
theorem isHighestWeightVector_tmul (M N : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C)))
    {wt wt' : (I →₀ ℤ) →+ ℤ} {v : M.V} {w : N.V}
    (hv : IsHighestWeightVector q (RootDatum.rootLattice C) (RepModule M.ρ) wt (RepModule.of _ v))
    (hw : IsHighestWeightVector q (RootDatum.rootLattice C) (RepModule N.ρ) wt'
      (RepModule.of _ w)) :
    IsHighestWeightVector q (RootDatum.rootLattice C) (RepModule (M ⊗ N).ρ) (wt + wt')
      (RepModule.of _ (v ⊗ₜ[k] w)) := by
  have hK : ∀ μ, M.ρ (Uq.K k q _ μ) v = ((q ^ wt μ : kˣ) : k) • v := fun μ => hv.2.1 μ
  have hK' : ∀ μ, N.ρ (Uq.K k q _ μ) w = ((q ^ wt' μ : kˣ) : k) • w := fun μ => hw.2.1 μ
  have hE : ∀ i, M.ρ (Uq.E k q _ i) v = 0 := fun i => hv.2.2 i
  have hE' : ∀ i, N.ρ (Uq.E k q _ i) w = 0 := fun i => hw.2.2 i
  refine ⟨fun h => ?_, fun μ => ?_, fun i => ?_⟩
  · obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k (show v ≠ 0 from hv.1)
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k (show w ≠ 0 from hw.1)
    have e : TensorProduct.dualDistrib k M.V N.V (φ ⊗ₜ ψ) (v ⊗ₜ w) = 0 :=
      (congrArg _ (show v ⊗ₜ[k] w = 0 from h)).trans (map_zero _)
    rw [TensorProduct.dualDistrib_apply, hφ, hψ, one_mul] at e
    exact one_ne_zero e
  · change Hopf.tensorRep M.ρ N.ρ _ (v ⊗ₜ[k] w) = _ • (v ⊗ₜ[k] w)
    rw [Hopf.tensorRep_eq_extTensorRep, Uq.comul_apply, Uq.comul_K, Hopf.extTensorRep_tmul,
      TensorProduct.map_tmul, hK, hK', TensorProduct.smul_tmul_smul, AddMonoidHom.add_apply,
      zpow_add, Units.val_mul]
    rfl
  · change Hopf.tensorRep M.ρ N.ρ _ (v ⊗ₜ[k] w) = 0
    rw [Hopf.tensorRep_eq_extTensorRep, Uq.comul_apply, Uq.comul_E, map_add,
      Hopf.extTensorRep_tmul, Hopf.extTensorRep_tmul, LinearMap.add_apply,
      TensorProduct.map_tmul, TensorProduct.map_tmul, hE, hE', TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]

end Highest

section Exterior

open exteriorPower

variable {K : Type} [Field K] {n : ℕ} {q : Kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]
  {S : Subalgebra K (WithConv (Uq K q (RootDatum.rootLattice (glCartan n)) →ₗ[K] K))}

omit hq in
/-- The wedge with single letters is onto. -/
theorem exteriorPower.wedge_surjective (k : ℕ) :
    Function.Surjective (wedge (n := n) q k 1) := by
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single S c =>
    obtain ⟨s, hs⟩ : S.1.Nonempty := Finset.card_pos.1 (by rw [S.2]; exact Nat.succ_pos k)
    let T : Subsets n k := ⟨S.1.erase s, by rw [Finset.card_erase_of_mem hs, S.2]; rfl⟩
    have hT : Disjoint T.1 {s} := by simp [T]
    refine ⟨(c * ((-(q : K)) ^ ExteriorWebs.cross T.1 {s})⁻¹) •
      (Finsupp.single T 1 ⊗ₜ Finsupp.single ⟨{s}, Finset.card_singleton s⟩ 1), ?_⟩
    have hS : T.1 ∪ {s} = S.1 := by simp [T, Finset.insert_erase hs]
    simp [wedge, hT, hS]

/-- The matrix coefficients of the quantum exterior powers are sums of products of those of the
vector representation. -/
theorem hasCoeffsIn_exteriorPower (h : HasCoeffsIn S (exteriorPower n q 1)) :
    ∀ k, HasCoeffsIn S (exteriorPower n q (k + 1))
  | 0 => h
  | k + 1 => ((hasCoeffsIn_exteriorPower h k).tensor h).of_surjective
      (isRepHom_wedge (k + 1) 1 q) (exteriorPower.wedge_surjective (k + 1))

/-- The vector `x_S` of the first `i + 1` letters has the `i`-th fundamental weight. -/
theorem exists_isHighestWeightVector_exteriorPower (i : Fin (n - 1)) :
    ∃ v, IsHighestWeightVector q (RootDatum.rootLattice (glCartan n))
      (RepModule (exteriorPower n q (i + 1)).ρ)
      ((glCartan n).weight (Pi.single i 1)) v := by
  classical
  let S : Subsets n (i + 1) := ⟨Finset.Iic (lower i), by simp [lower]⟩
  refine ⟨RepModule.of (exteriorPower n q (i + 1)).ρ (Finsupp.single S 1),
    fun h => one_ne_zero (Finsupp.single_eq_zero.1 (show Finsupp.single S (1 : K) = 0 from h)),
    mem_weightSpace_of_single fun j => ?_, fun j => ?_⟩
  · have hd : torusExponent j S.1 =
        (glCartan n).weight (Pi.single i 1) (Finsupp.single j 1) := by
      rw [CartanDatum.weight_single, show ((glCartan n).d j : ℤ) = 1 from rfl]
      simp only [torusExponent, S, Finset.mem_Iic, lower, upper, Fin.le_def, one_mul,
        Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega
    have h : rep n (i + 1) q hq.out (Uq.K K q _ (Finsupp.single j 1)) (Finsupp.single S 1) =
        ((q ^ (glCartan n).weight (Pi.single i 1) (Finsupp.single j 1) : Kˣ) : K) •
          (Finsupp.single S 1 : Subsets n (i + 1) →₀ K) := by
      rw [rep_K_single, diagonal_single, Finsupp.smul_single, one_mul, smul_eq_mul, mul_one, hd]
    exact h
  · change rep n (i + 1) q hq.out _ (Finsupp.single S 1) = 0
    rw [show (rep n (i + 1) q hq.out) (Uq.E K q _ j) = move _ (lower j) (upper j) from
      by rw [rep]; apply Uq.liftRootLattice_E, move_single, moved_of_not, smul_zero]
    simp only [S, Finset.mem_Iic, lower, upper, Fin.le_def]
    omega

/-- Every dominant weight is the weight of a highest weight vector in a tensor product of quantum
exterior powers. -/
theorem exists_isHighestWeightVector_hasCoeffsIn (h : HasCoeffsIn S (exteriorPower n q 1))
    (x : Fin (n - 1) →₀ ℕ) :
    ∃ (M : Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))) (v : M.V),
      HasCoeffsIn S M ∧ IsHighestWeightVector q (RootDatum.rootLattice (glCartan n))
        (RepModule M.ρ) ((glCartan n).weight fun i => (x i : ℤ)) (RepModule.of _ v) := by
  let P : (Fin (n - 1) → ℤ) → Prop := fun y =>
    ∃ (M : Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))) (v : M.V),
      HasCoeffsIn S M ∧ IsHighestWeightVector q (RootDatum.rootLattice (glCartan n))
        (RepModule M.ρ) ((glCartan n).weight y) (RepModule.of _ v)
  have zero : P 0 := by
    refine ⟨𝟙_ _, (1 : K), hasCoeffsIn_unit, one_ne_zero (α := K), fun μ => ?_, fun i => ?_⟩
    · change Coalgebra.counit (R := K) (Uq.K K q _ μ) * (1 : K) =
        ((q ^ (glCartan n).weight 0 μ : Kˣ) : K) * 1
      simp [Uq.counit_apply]
    · change Coalgebra.counit (R := K) (Uq.E K q _ i) * (1 : K) = 0
      simp [Uq.counit_apply]
  have add : ∀ y z, P y → P z → P (y + z) := by
    rintro y z ⟨M, v, hM, hv⟩ ⟨N, w, hN, hw⟩
    refine ⟨M ⊗ N, v ⊗ₜ w, hM.tensor hN, ?_⟩
    rw [CartanDatum.weight_add]
    exact isHighestWeightVector_tmul M N hv hw
  have one : ∀ i, P (Pi.single i 1) := fun i =>
    let ⟨v, hv⟩ := exists_isHighestWeightVector_exteriorPower (K := K) (q := q) i
    ⟨_, v, hasCoeffsIn_exteriorPower h i, hv⟩
  change P fun i => (x i : ℤ)
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add y z hy hz =>
    rw [show (fun i => ((y + z) i : ℤ)) = (fun i => (y i : ℤ)) + fun i => (z i : ℤ) from
      funext fun i => by simp]
    exact add _ _ hy hz
  | single i m =>
    have e : ∀ m : ℕ, (fun j => ((Finsupp.single i m : Fin (n - 1) →₀ ℕ) j : ℤ)) =
        Pi.single i (m : ℤ) := fun m => funext fun j => by
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [e]
    induction m with
    | zero => simpa using zero
    | succ m hm => rw [Nat.cast_succ, Pi.single_add]; exact add _ _ hm (one i)

/-- The matrix coefficients of the finite-dimensional representations of type 1 are sums of products
of those of the vector representation. -/
theorem hasCoeffsIn_of_isTypeOne [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (h : HasCoeffsIn S (exteriorPower n q 1))
    (M : Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n))))
    (hM : IsTypeOne q (RootDatum.rootLattice (glCartan n)) (RepModule M.ρ)) :
    HasCoeffsIn S M := by
  classical
  have hC : (glCartan n).IsFiniteType := CartanDatum.isFiniteType_typeA (n - 1)
  intro v φ
  obtain ⟨m, x, hx, f, hf⟩ := (exists_isRepHom_pi_simpleModule_iff h2 hC hq.out M.ρ).2 hM
  let L := fun j : Fin m =>
    SimpleModule q (RootDatum.rootLattice (glCartan n)) ((glCartan n).weight (x j))
  let ψ : ∀ j, Module.Dual K (L j) := fun j => φ ∘ₗ f.symm.toLinearMap ∘ₗ LinearMap.single K L j
  have key : toConv (M.coeff v φ) =
      ∑ j, toConv (ψ j ∘ₗ (Algebra.lsmul K K (L j)).toLinearMap.flip (f v j)) := by
    refine WithConv.ext (LinearMap.ext fun u => ?_)
    have h1 : M.ρ u v = f.symm (u • f v) := by
      rw [LinearEquiv.eq_symm_apply]
      exact hf.apply u v
    have h2 : φ (f.symm (u • f v)) = ∑ j, φ (f.symm (Pi.single j (u • f v j))) := by
      rw [← map_sum, ← map_sum]
      exact congrArg (fun w => φ (f.symm w)) (Finset.univ_sum_single (u • f v)).symm
    rw [WithConv.ofConv_sum, LinearMap.sum_apply]
    exact (congrArg φ h1).trans h2
  rw [key]
  refine S.sum_mem fun j _ => ?_
  obtain ⟨y, hy⟩ : ∃ y : Fin (n - 1) →₀ ℕ, x j = fun i => (y i : ℤ) :=
    ⟨Finsupp.equivFunOnFinite.symm fun i => (x j i).toNat, funext fun i => by
      simp [Int.toNat_of_nonneg (hx j i)]⟩
  obtain ⟨N, w, hN, hw⟩ := exists_isHighestWeightVector_hasCoeffsIn h y
  rw [← hy] at hw
  obtain ⟨w', φ', hφ'⟩ := exists_coeff_eq_of_isHighestWeightVector hC hq.out N hw (f v j) (ψ j)
  rw [show ψ j ∘ₗ (Algebra.lsmul K K (L j)).toLinearMap.flip (f v j) = N.coeff w' φ' from
    LinearMap.ext hφ']
  exact hN w' φ'

/-- The letters as one-element sets. -/
def letterMap (K : Type) [Field K] (n : ℕ) : (Fin n → K) →ₗ[K] (Subsets n 1 →₀ K) :=
  (Pi.basisFun K (Fin n)).constr K fun a => Finsupp.single ⟨{a}, Finset.card_singleton a⟩ 1

/-- The map of the letters on a basis vector. -/
theorem letterMap_single (a : Fin n) (c : K) :
    letterMap K n (Pi.single a c) = Finsupp.single ⟨{a}, Finset.card_singleton a⟩ c := by
  have h : Pi.single a c = c • Pi.basisFun K (Fin n) a := by
    simp [← Pi.single_smul]
  rw [h, map_smul, letterMap, Module.Basis.constr_basis, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The map of the letters is onto. -/
theorem letterMap_surjective : Function.Surjective (letterMap K n) := by
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single S c =>
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 S.2
    exact ⟨Pi.single s c, (letterMap_single s c).trans (by congr 1; exact Subtype.ext hs.symm)⟩

/-- The map of the letters commutes with the action of `U_q(sl_n)` on the vector representation of
`U_q(gl_n)`. -/
theorem isRepHom_letterMap (hq2 : q ^ 2 ≠ 1)
    {j : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K] Uq K q (glLattice n)}
    (hE : ∀ i, j (Uq.E K q _ i) = Uq.E K q (glLattice n) i)
    (hF : ∀ i, j (Uq.F K q _ i) = Uq.F K q (glLattice n) i)
    (hK : ∀ μ, j (Uq.K K q _ μ) = Uq.K K q (glLattice n) (GlPairing.rootSum n μ)) :
    Hopf.IsRepHom ((glVectorRep q n hq2).comp j) (rep n 1 q hq.out) (letterMap K n) := by
  have ext : ∀ {f : Module.End K (Fin n → K)} {g : Module.End K (Subsets n 1 →₀ K)},
      (∀ b c, letterMap K n (f (Pi.single b c)) = g (letterMap K n (Pi.single b c))) →
        ∀ x, letterMap K n (f x) = g (letterMap K n x) := fun {f g} h =>
    LinearMap.congr_fun (f := letterMap K n ∘ₗ f) (g := g ∘ₗ letterMap K n) (LinearMap.pi_ext h)
  have move_letter : ∀ (x y b : Fin n) (c : K), x ≠ y →
      move 1 x y (Finsupp.single ⟨{b}, Finset.card_singleton b⟩ c) =
        letterMap K n (Pi.single x ((Pi.single b c : Fin n → K) y)) := by
    intro x y b c hxy
    rw [move_single, letterMap_single]
    by_cases h : y = b
    · obtain ⟨T, hT, e⟩ := moved_of (K := K) 1 (x := x) (y := y)
        (S := ⟨{b}, Finset.card_singleton b⟩) (by simp [h, h ▸ hxy])
      rw [e, h, Pi.single_eq_same, Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1
      exact Subtype.ext (by rw [hT]; simp [h])
    · rw [moved_of_not 1 (by simp [h]), smul_zero, Pi.single_eq_of_ne h, Finsupp.single_zero]
  have hE' : ∀ i x, letterMap K n ((glVectorRep q n hq2).comp j (Uq.E K q _ i) x) =
      rep n 1 q hq.out (Uq.E K q _ i) (letterMap K n x) := fun i => ext fun b c => by
    rw [show (rep n 1 q hq.out) (Uq.E K q _ i) = move 1 (lower i) (upper i) from
      by rw [rep]; apply Uq.liftRootLattice_E, AlgHom.comp_apply, hE, GlVectorRep.vector_E,
      letterMap_single b, move_letter _ _ _ _ (lower_ne_upper i)]
    rfl
  have hF' : ∀ i x, letterMap K n ((glVectorRep q n hq2).comp j (Uq.F K q _ i) x) =
      rep n 1 q hq.out (Uq.F K q _ i) (letterMap K n x) := fun i => ext fun b c => by
    rw [show (rep n 1 q hq.out) (Uq.F K q _ i) = move 1 (upper i) (lower i) from
      by rw [rep]; apply Uq.liftRootLattice_F, AlgHom.comp_apply, hF, GlVectorRep.vector_F,
      letterMap_single b, move_letter _ _ _ _ (lower_ne_upper i).symm]
    rfl
  have hK' : ∀ i x,
      letterMap K n ((glVectorRep q n hq2).comp j (Uq.K K q _ (Finsupp.single i (1 : ℤ))) x) =
        rep n 1 q hq.out (Uq.K K q _ (Finsupp.single i (1 : ℤ))) (letterMap K n x) :=
      fun i => ext fun b c => by
    have h : torusExponent i {b} = (glLattice n).root i b := by
      rw [QuantumSchurWeyl.root_apply]
      simp only [torusExponent, Finset.mem_singleton, Fin.ext_iff, lower, upper,
        QuantumSchurWeyl.rootLeft, QuantumSchurWeyl.rootRight]
      split_ifs <;> omega
    rw [rep_K_single, letterMap_single b, diagonal_single, AlgHom.comp_apply, hK,
      GlPairing.rootSum_single, one_zsmul,
      show (Pi.single b c : Fin n → K) = c • Pi.basisFun K (Fin n) b by simp [← Pi.single_smul],
      map_smul, QuantumSchurWeyl.glVectorRep_K, Pi.basisFun_apply, map_smul, map_smul,
      letterMap_single, Finsupp.smul_single, Finsupp.smul_single, h]
    simp
  exact isRepHom_of_generators q hE' hF' hK'

end Exterior

/-- The Cartan datum of `SL_n` is of finite type. -/
instance fact_isFiniteType_glCartan (n : ℕ) : Fact (glCartan n).IsFiniteType :=
  ⟨CartanDatum.isFiniteType_typeA (n - 1)⟩

/-- **`O_q(SL_n)` is the quantum function algebra of type `A_{n-1}`.**  Over an algebraically closed
field in which `2 ≠ 0`, for `q` not a root of unity and `0 < n`, there is an isomorphism of
bialgebras from the Hopf algebra `OqSL K q n`, given by generators and relations, to the Hopf
algebra of the matrix coefficients of the finite-dimensional representations of type 1 of
`U_q(sl_n)`.  It sends the generator `x a b` to the matrix coefficient `(a, b)` of the vector
representation `ρ`, in which `E_i` is the matrix unit `(i, i + 1)`, `F_i` is the matrix unit
`(i + 1, i)` and `K_i` is diagonal with the entries `q` and `q⁻¹` at `i` and `i + 1`. -/
theorem OqSL.exists_bialgEquiv_functionAlgebra {K : Type} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 0 < n) (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :
    ∃ (ρ : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K] Matrix (Fin n) (Fin n) K)
      (e : (OqSL K q n).1 ≃ₐc[K] functionAlgebra (glCartan n) q),
      (∀ i : Fin (n - 1),
        ρ (Uq.E K q _ i) = Matrix.single (exteriorPower.lower i) (exteriorPower.upper i) 1 ∧
        ρ (Uq.F K q _ i) = Matrix.single (exteriorPower.upper i) (exteriorPower.lower i) 1 ∧
        ρ (Uq.K K q _ (Finsupp.single i 1)) = Matrix.diagonal fun a =>
          if a = exteriorPower.lower i then (q : K)
          else if a = exteriorPower.upper i then ((q⁻¹ : Kˣ) : K) else 1) ∧
      ∀ a b u, (e (OqSL.x a b)).1 u = ρ u a b := by
  have hq2 : q ^ 2 ≠ 1 := hq.out 2 two_ne_zero
  obtain ⟨j, hjE, hjF, hjK, hj⟩ := GlPairing.exists_slHom (k := K) q n
  let Φ := GlPairing.toDual hq2 j hj
  have hinj : Function.Injective Φ := GlPairing.toDual_injective hq2 j hj hn
    (fun m hm => hq.out m hm.ne') (fun i => ⟨_, hjE i⟩) (fun i => ⟨_, hjF i⟩)
    fun i => ⟨_, (hjK (Finsupp.single i 1)).trans
      (by rw [GlPairing.rootSum_single, one_zsmul])⟩
  let j' : Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K] Uq K q (glLattice n) := j
  let V : Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n))) :=
    { V := Fin n → K, ρ := (glVectorRep q n hq2).comp j' }
  have hV : HasCoeffsIn Φ.range V := by
    intro v φ
    have h : toConv (V.coeff v φ) =
        ∑ a, ∑ b, (φ (Pi.single a 1) * v b) • Φ (OqSL.x a b) := by
      refine WithConv.ext (LinearMap.ext fun u => ?_)
      simp only [WithConv.ofConv_sum, WithConv.ofConv_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      change φ (glVectorRep q n hq2 (j u) v) =
        ∑ a, ∑ b, φ (Pi.single a 1) * v b * Φ (OqSL.x a b) u
      simp only [Φ, GlPairing.toDual_x]
      generalize glVectorRep q n hq2 (j u) = T
      have e : ∀ (W : Type) [AddCommGroup W] [Module K W] (f : (Fin n → K) →ₗ[K] W)
          (w : Fin n → K), f w = ∑ a, w a • f (Pi.single a 1) := fun W _ _ f w => by
        conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
        simp only [map_smul]
      rw [e K φ (T v)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [e _ T v, Finset.sum_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
      ring
    rw [h]
    exact Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ =>
      Subalgebra.smul_mem _ (AlgHom.mem_range_self _ _) _
  have hΛ : HasCoeffsIn Φ.range (exteriorPower n q 1) :=
    hV.of_surjective (isRepHom_letterMap hq2 hjE hjF hjK) letterMap_surjective
  have hV1 : IsTypeOne q (RootDatum.rootLattice (glCartan n)) (RepModule V.ρ) := by
    refine eq_top_iff.2 fun v _ => ?_
    rw [show v = ∑ a, (v : Fin n → K) a • RepModule.of V.ρ (Pi.single a (1 : K) : Fin n → K) from
      pi_eq_sum_univ' (v : Fin n → K)]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(glCartan n).weight fun i => (glLattice n).root i a, fun i => one_dvd _,
        mem_weightSpace_of_single fun i => ?_⟩)
    rw [CartanDatum.weight_single, one_mul, show ((glCartan n).d i : ℤ) = 1 from rfl, one_mul]
    have h := QuantumSchurWeyl.glVectorRep_K (q := q) hq2 ((glLattice n).root i) a
    rw [Pi.basisFun_apply] at h
    refine Eq.trans (congrArg (fun u => glVectorRep q n hq2 u (Pi.single a 1)) ?_) h
    exact (hjK _).trans (by rw [GlPairing.rootSum_single, one_zsmul])
  have hrange : Φ.range = functionAlgebra.subalgebra (glCartan n) q := by
    refine le_antisymm ?_ ?_
    · rw [← Algebra.map_top, ← OqSL.adjoin_range_x, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨V, hV1, (Pi.single p.2 1 : Fin n → K),
        (LinearMap.proj p.1 : (Fin n → K) →ₗ[K] K), WithConv.ext (LinearMap.ext fun u => ?_)⟩
      exact (GlPairing.toDual_x hq2 j hj p.1 p.2 u).trans (by rw [Pi.basisFun_apply]; rfl)
    · intro f hf
      refine (Submodule.span_le (p := Subalgebra.toSubmodule Φ.range)).2 ?_ hf
      rintro _ ⟨M, hM, v, φ, rfl⟩
      exact hasCoeffsIn_of_isTypeOne h2 hΛ M hM v φ
  let e₀ : (OqSL K q n).1 ≃ₐ[K] functionAlgebra.subalgebra (glCartan n) q :=
    (AlgEquiv.ofInjective Φ hinj).trans (Subalgebra.equivOfEq _ _ hrange)
  refine ⟨LinearMap.toMatrixAlgEquiv'.toAlgHom.comp V.ρ,
    BialgEquiv.ofAlgEquiv e₀ (AlgHom.ext fun h => ?_) (AlgHom.ext fun h => ?_), fun i => ?_,
    fun a b u => ?_⟩
  · exact GlPairing.toDual_apply_one hq2 j hj h
  · refine (Hopf.DualSubalgebra.comul_eq (functionAlgebra.isClosed_subalgebra (glCartan n) q)
      fun x y => ?_).symm
    refine Eq.trans ?_ (GlPairing.toDual_apply_mul hq2 j hj h x y).symm
    change Hopf.DualSubalgebra.tensor _ (TensorProduct.map e₀.toLinearMap e₀.toLinearMap
      (Coalgebra.comul h)) (x ⊗ₜ y) = _
    induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul a b => rfl
  · have hm : ∀ u, (LinearMap.toMatrixAlgEquiv'.toAlgHom.comp V.ρ) u =
        LinearMap.toMatrixAlgEquiv' (glVectorRep q n hq2 (j u)) := fun u => rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hm, hjE]
      simp [glVectorRep, Uq.lift_E, exteriorPower.lower, exteriorPower.upper]
    · rw [hm, hjF]
      simp [glVectorRep, Uq.lift_F, exteriorPower.lower, exteriorPower.upper]
    · rw [hm, hjK, GlPairing.rootSum_single, one_zsmul]
      simp only [glVectorRep, AlgEquiv.coe_toAlgHom, AlgHom.comp_apply, Uq.lift_K,
        LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
      congr 1
      funext a
      rw [QuantumSchurWeyl.root_apply]
      simp only [exteriorPower.lower, exteriorPower.upper, QuantumSchurWeyl.rootLeft,
        QuantumSchurWeyl.rootRight, Fin.ext_iff]
      split_ifs <;> first | omega | simp
  · refine (GlPairing.toDual_x hq2 j hj a b u).trans ?_
    simp [V, j']

end QuantumGroup

end
