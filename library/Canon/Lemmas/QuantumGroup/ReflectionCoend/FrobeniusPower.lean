/-
The pull-back of the vector representation of GL_N in a symmetric power of the quantum one.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.LoopLift
import Canon.Lemmas.FurtherTheorems.OpenCell.GlPoints
import Canon.Lemmas.QuantumGroup.ReflectionCoend.SymmetricPower

/-!
# The powers of the basis vectors

Let `q` be a root of unity of odd order `ℓ > 1`.  In the symmetric power of degree `ℓ` of the vector
representation of quantum `GL_N` the powers `e_a ^ ℓ` of the basis vectors transform like the basis
vectors under the quantum Frobenius map.

* `QuantumGroup.ReflectionCoend.symPowMap_rho`: their transformation.
* `QuantumGroup.ReflectionCoend.pullVectorHom`: the morphism from the pull-back of the vector
  representation to the symmetric power.
-/

open CategoryTheory MonoidalCategory TensorProduct WithConv Coalgebra
open QuantumGroup.QuiverFrobenius QuantumGroup.ReductiveDatum FurtherNotions.ModuliAlgebra
open ChainFactorization

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace QuantumGroup.ReflectionCoend

variable (N : ℕ) (q : ℂˣ)

/-- The power `e_a ⊗ ⋯ ⊗ e_a` of a basis vector. -/
def basisPow (a : Fin N) : ∀ n, (vectorPow N q n).obj.V
  | 0 => (1 : ℂ)
  | n + 1 => (Pi.single a 1 ⊗ₜ[ℂ] basisPow a n : (Fin N → ℂ) ⊗[ℂ] (vectorPow N q n).obj.V)

variable {N q}

/-- The power of a basis vector is that of a generator of the quantum plane. -/
theorem planeProduct_basisPow (a : Fin N) (n : ℕ) :
    planeProduct N q n (basisPow N q a n) = planeGen q N 0 a.rev ^ n := by
  induction n with
  | zero => exact (map_one (algebraMap ℂ (PlaneAlgebra q N))).trans (pow_zero _).symm
  | succ n ih =>
    refine (planeProduct_tmul n (Pi.single a 1) (basisPow N q a n)).trans ?_
    rw [planeVector_single, ih, pow_succ']

/-- The weight of the power of a basis vector. -/
theorem basisPow_mem_weight (a : Fin N) (n : ℕ) :
    basisPow N q a n ∈ (vectorPow N q n).obj.weight (n • Pi.single a 1) := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    change (1 : ℂ) ∈ singleDegree ℂ ℂ (0 : Fin N → ℤ) 0
    rw [singleDegree_self]
    trivial
  | succ n ih =>
    refine Submodule.subset_span
      ⟨Pi.single a 1, n • Pi.single a 1, ?_, Pi.single a 1, ?_, _, ih, rfl⟩
    · rw [add_comm, succ_nsmul]
    · intro b hb
      rw [Pi.single_apply, if_neg]
      rintro rfl
      exact hb rfl

/-- The divided powers of a matrix with square zero. -/
theorem smul_pow_eq_of_sq_zero {S : Matrix (Fin N) (Fin N) ℂ} (hS : S * S = 0) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (n : ℕ) : (if ℓ ∣ n then ((n / ℓ).factorial : ℂ)⁻¹ • S ^ (n / ℓ) else 0) =
      (if n = 0 then 1 else 0) + if n = ℓ then S else 0 := by
  by_cases h : ℓ ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [if_pos (dvd_mul_right ℓ m), Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hℓ)]
    match m with
    | 0 => simp [hℓ.symm]
    | 1 => simp [hℓ]
    | m + 2 =>
      have h1 : ¬ ℓ * (m + 2) = ℓ := fun h => by
        have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hℓ) (h.trans (mul_one ℓ).symm)
        omega
      rw [pow_add, pow_two, hS, mul_zero, smul_zero, if_neg (by simp [hℓ]), if_neg h1, add_zero]
  · rw [if_neg h, if_neg fun h0 : n = 0 => h (h0 ▸ dvd_zero ℓ),
      if_neg fun h0 : n = ℓ => h (h0 ▸ dvd_rfl), add_zero]

section Action

variable (N q) in
/-- The column of the powers of the generators. -/
def powerColumn (ℓ : ℕ) : Matrix (Fin N) (Fin 1) (PlaneAlgebra q N) :=
  Matrix.of fun b _ => planeGen q N 0 b.rev ^ ℓ

variable {ℓ : ℕ} (hℓ : Odd ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
include hℓ hq

/-- The action on the `ℓ`-th powers of the generators. -/
theorem planeAct_pow (a : Fin N) :
    planeAct (planeGen q N 0 a.rev ^ ℓ) =
      ((rowCoeff (PlaneAlgebra q N) (vectorRep N q)).map (· ^ ℓ) *
        (powerColumn N q ℓ).map constHom : Matrix (Fin N) (Fin 1) (WithConv
          (RestrictedUq (gl N).latticeDatum ℂ q →ₗ[ℂ] PlaneAlgebra q N))) a 0 := by
  have e := map_pow_gauge hq hℓ planeColumn_exchange (exch_rowCoeff (PlaneAlgebra q N))
    (exch_one 1) (fun i j a b => ?_) (fun i j a b => commute_constHom_rowCoeff _ _ a b)
    fun i j a b => ?_
  · have h1 : (1 : Matrix (Fin 1) (Fin 1)
        (WithConv (RestrictedUq (gl N).latticeDatum ℂ q →ₗ[ℂ] PlaneAlgebra q N))).map (· ^ ℓ) = 1 :=
      Matrix.map_one _ (zero_pow hℓ.pos.ne') (one_pow ℓ)
    rw [h1, Matrix.mul_one, Matrix.mul_one] at e
    rw [map_pow, planeAct, planeLift_gen, Matrix.of_apply, Fin.rev_rev]
    have hp : (planeColumn N q).map (· ^ ℓ) = (powerColumn N q ℓ).map constHom :=
      Matrix.ext fun _ _ => (map_pow constHom _ _).symm
    rw [hp] at e
    exact congrFun (congrFun e a) 0
  all_goals
    obtain rfl := Subsingleton.elim a b
    rw [Matrix.one_apply_eq]
    exact Commute.one_right _

/-- The action of a divided power family on the `ℓ`-th powers of the generators. -/
theorem planeAct_pow_family {ι : Type*} {h : ι → ℕ → RestrictedUq (gl N).latticeDatum ℂ q}
    {u : ℕ → ℕ → ℂ} {l r : ι → ℕ → ℕ → ι} (hh : IsDividedPowerFamily ℓ h u l r)
    {S : Matrix (Fin N) (Fin N) ℂ} (hS : HasStepValues ℓ h S
      ((rowCoeff (PlaneAlgebra q N) (vectorRep N q)).map (· ^ ℓ))) (a : Fin N) (ν : ι) (n : ℕ) :
    (planeAct (planeGen q N 0 a.rev ^ ℓ)).ofConv (h ν n) =
      ∑ b, ((if n = 0 then (1 : Matrix (Fin N) (Fin N) ℂ) else 0) + if n = ℓ then S else 0) a b •
        planeGen q N 0 b.rev ^ ℓ := by
  rw [planeAct_pow hℓ hq]
  refine (congrFun (congrFun (hh.map_mul_eval_left hℓ.pos.ne' hS _ ν n) a) 0).trans ?_
  simp only [hh.map_constHom_eval]
  rcases eq_or_ne n 0 with rfl | h0
  · simp [hℓ.pos.ne', hℓ.pos.ne, powerColumn, Matrix.one_apply]
  rcases lt_trichotomy n ℓ with h1 | rfl | h1
  · simp [h0, h1.ne, h1.not_ge]
  · simp [h0, powerColumn, Matrix.mul_apply, Algebra.smul_def]
  · simp [h0, h1.ne', h1.le, Nat.sub_ne_zero_of_lt h1]

end Action

section Frobenius

variable (hq : (gl N).IsFrobeniusOrder q)
include hq

/-- The divided powers of `E_p` on the pull-back of the vector representation. -/
theorem lift_quantumFrobenius_E (p : Fin (N - 1)) (n : ℕ) :
    envelopingAlgebra.lift (gl N) ℂ (lieVectorRep N)
        ((gl N).quantumFrobenius q (RestrictedUq.E _ ℂ q p n)) =
      (if n = 0 then 1 else 0) +
        if n = orderOf q then Matrix.single (lowIdx p) (highIdx p) 1 else 0 := by
  rw [(isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).1,
    ← smul_pow_eq_of_sq_zero (Matrix.single_mul_single_of_ne _ _ _ _ (highIdx_ne_lowIdx p) _)
      (zero_lt_one.trans hq.one_lt).ne' n]
  split_ifs
  · rw [envelopingAlgebra.E, map_smul, map_pow, envelopingAlgebra.lift_ι, lieVectorRep_e]
    rfl
  · rw [map_zero]

/-- The divided powers of `F_p` on the pull-back of the vector representation. -/
theorem lift_quantumFrobenius_F (p : Fin (N - 1)) (n : ℕ) :
    envelopingAlgebra.lift (gl N) ℂ (lieVectorRep N)
        ((gl N).quantumFrobenius q (RestrictedUq.F _ ℂ q p n)) =
      (if n = 0 then 1 else 0) +
        if n = orderOf q then Matrix.single (highIdx p) (lowIdx p) 1 else 0 := by
  rw [(isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).2,
    ← smul_pow_eq_of_sq_zero (Matrix.single_mul_single_of_ne _ _ _ _ (lowIdx_ne_highIdx p) _)
      (zero_lt_one.trans hq.one_lt).ne' n]
  split_ifs
  · rw [envelopingAlgebra.F, map_smul, map_pow, envelopingAlgebra.lift_ι, lieVectorRep_f]
    rfl
  · rw [map_zero]

omit hq in
variable (N q) in
/-- The `n`-th powers of the basis vectors in the symmetric power. -/
def symPowMap (n : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (symPowerObj N q n).V :=
  Fintype.linearCombination ℂ fun a => (LinearMap.ker (planeProduct N q n)).mkQ (basisPow N q a n)

omit hq in
/-- The powers of the basis vectors in the quantum plane. -/
theorem symProduct_symPowMap (n : ℕ) (v : Fin N → ℂ) :
    symProduct N q n (symPowMap N q n v) = ∑ a, v a • planeGen q N 0 a.rev ^ n := by
  rw [symPowMap, Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, ← planeProduct_basisPow]
  rfl

omit hq in
/-- The action on the powers of the basis vectors, in the quantum plane. -/
theorem symProduct_rho (n : ℕ) (v : Fin N → ℂ) (u : RestrictedUq (gl N).latticeDatum ℂ q) :
    symProduct N q n ((symPowerObj N q n).ρ u (symPowMap N q n v)) =
      ∑ a, v a • (planeAct (planeGen q N 0 a.rev ^ n)).ofConv u := by
  rw [symPowMap, Fintype.linearCombination_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, ← planeProduct_basisPow, planeAct_planeProduct]
  rfl

omit hq in
/-- An element that acts on the powers of the generators by a matrix. -/
theorem symPowMap_mulVec {n : ℕ} {u : RestrictedUq (gl N).latticeDatum ℂ q}
    {M : Matrix (Fin N) (Fin N) ℂ} (h : ∀ a, (planeAct (planeGen q N 0 a.rev ^ n)).ofConv u =
      ∑ b, M b a • planeGen q N 0 b.rev ^ n) (v : Fin N → ℂ) :
    symPowMap N q n (M.mulVec v) = (symPowerObj N q n).ρ u (symPowMap N q n v) := by
  refine symProduct_injective N q n ?_
  rw [symProduct_rho, symProduct_symPowMap]
  simp only [h, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The powers of the basis vectors transform like the basis vectors under quantum Frobenius. -/
theorem symPowMap_rho (u : RestrictedUq (gl N).latticeDatum ℂ q) (v : Fin N → ℂ) :
    symPowMap N q (orderOf q) ((envelopingAlgebra.lift (gl N) ℂ (lieVectorRep N)
        ((gl N).quantumFrobenius q u)).mulVec v) =
      (symPowerObj N q (orderOf q)).ρ u (symPowMap N q (orderOf q) v) := by
  have hp : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    orderOf_units (y := q) ▸ IsPrimitiveRoot.orderOf (q : ℂ)
  have hℓ := hq.odd.pos.ne'
  have h1 := pow_orderOf_eq_one q
  induction u using gl_induction generalizing v with
  | halg c =>
    simp only [AlgHomClass.commutes]
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  | hK μ =>
    refine symPowMap_mulVec (fun a => ?_) v
    have hs :=
      (isStepFamily_K (d := fun _ : Unit => N) (w := ()) (A := PlaneAlgebra q N) hℓ h1).row ()
    rw [vertexRep_self] at hs
    have e := planeAct_pow_family hq.odd hp (isDividedPowerFamily_K N) hs a μ 0
    rw [ReductiveDatum.map_K_eq_one, map_one]
    simpa [torusFamily, Matrix.one_apply, eq_comm, hℓ] using e
  | hE p m =>
    refine symPowMap_mulVec (fun a => ?_) v
    have e := planeAct_pow_family hq.odd hp (isDividedPowerFamily_E h1 p)
      (hasStepValues_vector_E p hℓ h1) a 0 m
    rw [RestrictedUq.K_zero, one_mul] at e
    rw [e, lift_quantumFrobenius_E hq]
    refine Finset.sum_congr rfl fun b _ => congrArg (· • _) ?_
    split_ifs <;> simp [Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]
  | hF p m =>
    refine symPowMap_mulVec (fun a => ?_) v
    have e := planeAct_pow_family hq.odd hp (isDividedPowerFamily_F h1 p)
      (hasStepValues_vector_F p hℓ h1) a 0 m
    rw [RestrictedUq.K_zero, mul_one] at e
    rw [e, lift_quantumFrobenius_F hq]
    refine Finset.sum_congr rfl fun b _ => congrArg (· • _) ?_
    split_ifs <;> simp [Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]
  | hadd g h hg hh =>
    rw [map_add, map_add, Matrix.add_mulVec, map_add, map_add, LinearMap.add_apply, hg, hh]
  | hmul g h hg hh =>
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, hg, hh, map_mul, Module.End.mul_apply]

omit hq in
/-- The weight of a vector of `ℂ ^ N` with a coordinate that is not zero. -/
theorem eq_single_of_mem_weightSpace {y : Fin N → ℤ} {v : Fin N → ℂ}
    (hv : v ∈ envelopingAlgebra.weightSpace (gl N) ℂ
      (FurtherTheorems.PuncturedSurface.OpenCell.vectorRep N) y) {a : Fin N} (ha : v a ≠ 0) :
    Pi.single a 1 = y := by
  funext b
  have h := congrFun (envelopingAlgebra.mem_weightSpace.1 hv (Pi.evalAddMonoidHom _ b)) a
  rw [FurtherTheorems.PuncturedSurface.OpenCell.vectorRep_ι, lieVectorRep_h] at h
  simpa [coweightMatrix, Matrix.mulVec_diagonal, ha] using h

/-- The pull-back of the vector representation along quantum Frobenius. -/
abbrev pullVector : FreeLusztigRep (gl N) ℂ q :=
  pullObj hq ⟨(FurtherTheorems.PuncturedSurface.OpenCell.vector N).V,
    (FurtherTheorems.PuncturedSurface.OpenCell.vector N).ρ⟩
    (isGroupRep_of_classicalRep (gl N) (FurtherTheorems.PuncturedSurface.OpenCell.vector N))

/-- The map from the pull-back of the vector representation to the symmetric power. -/
def pullVectorHom : pullVector hq ⟶ symPower N q (orderOf q) :=
  ObjectProperty.homMk ⟨symPowMap N q (orderOf q),
    fun u => LinearMap.ext fun v => symPowMap_rho hq u v, fun x v hv => by
      refine IsQuantumFrobenius.pullbackWeight_induction
        (FurtherTheorems.PuncturedSurface.OpenCell.vectorRep N)
        (P := ((symPowerObj N q (orderOf q)).weight x).comap (symPowMap N q (orderOf q))) hv
        fun y hy w hw => ?_
      rw [Submodule.mem_comap, symPowMap, Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : w a = 0
      · rw [ha, zero_smul]
        exact zero_mem _
      · refine Submodule.smul_mem _ _ ⟨_, ?_, rfl⟩
        rw [← hy, ← eq_single_of_mem_weightSpace hw ha]
        exact basisPow_mem_weight a _⟩

end Frobenius

end QuantumGroup.ReflectionCoend
