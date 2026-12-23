/-
The universal R-matrix of Drinfeld's form of the h-adic quantum group is unique.
-/
import Canon.QuantumGroup.UhMultiplicativeRMatrix
import Canon.Lemmas.QuantumGroup.HighestWeight.Simple
import Canon.Lemmas.QuantumGroup.IntegrableTorus
import Canon.Lemmas.QuantumGroup.QuantumWeyl.DrinfeldForm
import Canon.Lemmas.QuantumGroup.QuantumWeyl.LatticeSeparation
import Canon.Lemmas.QuantumGroup.QuantumWeyl.MultiplicativeFormula

/-!
# Uniqueness of the universal R-matrix of Drinfeld's form

Let `R` and `R'` be universal R-matrices for the coproduct `drinfeldJimboComul` of `U_h(𝔤)`, both of
Drinfeld's form `D Θ`.  The counit on both factors sends a universal R-matrix to `1`, so the two
series `Θ` have the same scalar term.  In the tensor product of two lattice representations the
difference `R' - R` then kills the tensor of a highest and a lowest weight vector, and the vectors
that it kills are stable under the coproduct; that vector generates, so `R' - R` acts as zero, and
the lattice representations separate the completed tensor square.

## Main results

* `Matrix.eq_zero_of_mulVec_stable`: a matrix with a stable kernel that contains a generating
  tensor is zero.
* `QuantumGroup.UhB.counit_counitLeft_eq_one`: the normalisation `(ε ⊗̂ ε)(R) = 1`.
* `QuantumGroup.UhB.tensorRep_mulVec_of_mem_closure`: the action of a series of Drinfeld's form
  on the tensor of a highest and a lowest weight vector.
* `QuantumGroup.UhB.eq_of_isUniversalRMatrix_of_hasDrinfeldForm`: uniqueness.
-/

open PowerSeries Kronecker Matrix

namespace Matrix

variable {L m n ι : Type*} [CommRing L] [Fintype m] [Fintype n]

/-- The Kronecker product of two matrices acts factor by factor on a tensor of two vectors. -/
theorem kronecker_mulVec_mul_apply (A : Matrix m m L) (B : Matrix n n L) (u : m → L) (v : n → L) :
    (A ⊗ₖ B) *ᵥ (fun p : m × n => u p.1 * v p.2) =
      fun p : m × n => (A *ᵥ u) p.1 * (B *ᵥ v) p.2 := by
  funext p
  simp only [mulVec, dotProduct, kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable [DecidableEq m] [DecidableEq n]

/-- A matrix on a tensor product is zero when its kernel is stable under the operators
`e ⊗ g' + 1 ⊗ e'`, `g⁻¹ ⊗ f' + f ⊗ 1`, `g ⊗ g'`, `g⁻¹ ⊗ g'⁻¹` and contains a tensor `u₀ ⊗ v₀`
such that `u₀` generates under the `f`, `v₀` is killed by the `f'` and `v₀` generates under the
`e'`, `f'`, `g'`, `g'⁻¹`. -/
theorem eq_zero_of_mulVec_stable (M : Matrix (m × n) (m × n) L)
    (e f g ginv : ι → Matrix m m L) (e' f' g' ginv' : ι → Matrix n n L)
    (hg : ∀ i, g i * ginv i = 1) (hginv : ∀ i, ginv i * g i = 1)
    (hE : ∀ i v, M *ᵥ v = 0 → M *ᵥ ((e i ⊗ₖ g' i + 1 ⊗ₖ e' i) *ᵥ v) = 0)
    (hF : ∀ i v, M *ᵥ v = 0 → M *ᵥ ((ginv i ⊗ₖ f' i + f i ⊗ₖ 1) *ᵥ v) = 0)
    (hK : ∀ i v, M *ᵥ v = 0 → M *ᵥ ((g i ⊗ₖ g' i) *ᵥ v) = 0)
    (hK' : ∀ i v, M *ᵥ v = 0 → M *ᵥ ((ginv i ⊗ₖ ginv' i) *ᵥ v) = 0)
    {u₀ : m → L} {v₀ : n → L} (hv₀ : ∀ i, f' i *ᵥ v₀ = 0)
    (h₀ : M *ᵥ (fun p => u₀ p.1 * v₀ p.2) = 0)
    (hu : ∀ W : Submodule L (m → L), u₀ ∈ W → (∀ i, ∀ u ∈ W, f i *ᵥ u ∈ W) → W = ⊤)
    (hv : ∀ W : Submodule L (n → L), v₀ ∈ W → (∀ i, ∀ v ∈ W, e' i *ᵥ v ∈ W) →
      (∀ i, ∀ v ∈ W, f' i *ᵥ v ∈ W) → (∀ i, ∀ v ∈ W, g' i *ᵥ v ∈ W) →
      (∀ i, ∀ v ∈ W, ginv' i *ᵥ v ∈ W) → W = ⊤) : M = 0 := by
  let T : (m → L) →ₗ[L] (n → L) →ₗ[L] (m × n → L) :=
    LinearMap.mk₂ L (fun u v p => u p.1 * v p.2) (fun u u' v => by ext p; simp [add_mul])
      (fun c u v => by ext p; simp [mul_assoc]) (fun u v v' => by ext p; simp [mul_add])
      (fun c u v => by ext p; simp [mul_left_comm])
  let P := LinearMap.ker M.mulVecLin
  have hP : ∀ {z}, z ∈ P ↔ M *ᵥ z = 0 := LinearMap.mem_ker
  have hTk : ∀ (A : Matrix m m L) (B : Matrix n n L) (u : m → L) (v : n → L),
      (A ⊗ₖ B) *ᵥ T u v = T (A *ᵥ u) (B *ᵥ v) := kronecker_mulVec_mul_apply
  -- the vectors of the first factor
  have h1 : ∀ u, T u v₀ ∈ P := by
    have htop := hu (P.comap (T.flip v₀)) (hP.mpr h₀) fun i u hu' => ?_
    · exact fun u => (htop ▸ Submodule.mem_top : u ∈ P.comap (T.flip v₀))
    · have h := hF i (T u v₀) (hP.mp hu')
      rw [add_mulVec, hTk, hTk, hv₀, map_zero, zero_add, one_mulVec] at h
      exact hP.mpr h
  -- the vectors of the second factor
  have h2 : ∀ v u, T u v ∈ P := by
    let W : Submodule L (n → L) := ⨅ u, P.comap (T u)
    have hW : ∀ {v}, v ∈ W ↔ ∀ u, T u v ∈ P := Submodule.mem_iInf _
    have hgv : ∀ i, ∀ v ∈ W, g' i *ᵥ v ∈ W := fun i v hv' => hW.mpr fun u => by
      have h := hK i _ (hP.mp (hW.mp hv' (ginv i *ᵥ u)))
      rw [hTk, mulVec_mulVec, hg, one_mulVec] at h
      exact hP.mpr h
    have htop := hv W (hW.mpr h1) (fun i v hv' => hW.mpr fun u => ?_)
      (fun i v hv' => hW.mpr fun u => ?_) hgv (fun i v hv' => hW.mpr fun u => ?_)
    · exact fun v => hW.mp (htop ▸ Submodule.mem_top)
    · have h := hE i _ (hP.mp (hW.mp hv' u))
      rw [add_mulVec, hTk, hTk, one_mulVec, mulVec_add,
        hP.mp (hW.mp (hgv i v hv') (e i *ᵥ u)), zero_add] at h
      exact hP.mpr h
    · have h := hF i _ (hP.mp (hW.mp hv' (g i *ᵥ u)))
      rw [add_mulVec, hTk, hTk, mulVec_mulVec u (ginv i), hginv, one_mulVec, one_mulVec,
        mulVec_add, hP.mp (hW.mp hv' (f i *ᵥ g i *ᵥ u)), add_zero] at h
      exact hP.mpr h
    · have h := hK' i _ (hP.mp (hW.mp hv' (g i *ᵥ u)))
      rw [hTk, mulVec_mulVec u (ginv i), hginv, one_mulVec] at h
      exact hP.mpr h
  ext p ⟨a, c⟩
  have h := congrFun (hP.mp (h2 (Pi.single c 1) (Pi.single a 1))) p
  have hsingle : T (Pi.single a 1) (Pi.single c 1) = Pi.single (a, c) 1 := by
    funext ⟨a', c'⟩
    by_cases ha : a' = a <;> by_cases hc : c' = c <;> simp [T, ha, hc]
  rw [hsingle, mulVec_single_one] at h
  simpa using h

end Matrix

namespace QuantumGroup

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I]

section Counit

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

omit [Fintype I] [DecidableEq I] in
/-- The counit on both factors sends a universal R-matrix for `drinfeldJimboComul` to `1`. -/
theorem counit_counitLeft_eq_one {R : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hR : Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C t) R) :
    counit k C t (counitLeft k C t R) = 1 := by
  let η : UhB k C t →ₐ[k⟦X⟧] UhB k C t := (Algebra.ofId k⟦X⟧ (UhB k C t)).comp (counit k C t)
  have hl : (counitLeft k C t).comp (Hadic.inl k (UhB k C t) (UhB k C t)) = η :=
    AlgHom.ext fun a => by
      rw [AlgHom.comp_apply, Hadic.inl_apply, counitLeft_tmul, AlgHom.comp_apply,
        Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  have hr : (counitLeft k C t).comp (Hadic.inr k (UhB k C t) (UhB k C t)) = AlgHom.id _ _ :=
    AlgHom.ext fun a => by
      rw [AlgHom.comp_apply, Hadic.inr_apply, counitLeft_tmul, map_one, one_smul, AlgHom.id_apply]
  have hΔ : (counitLeft k C t).comp (drinfeldJimboComul k C t) = AlgHom.id _ _ := by
    have hcomm : (counitLeft k C t).comp
        (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)) = counitRight k C t :=
      Hadic.completedTensor_algHom_ext k
        (fun a => by
          rw [Hadic.inl_apply, AlgHom.comp_apply]
          simp [Hadic.completedTensorComm_tmul, counitLeft_tmul, counitRight_tmul])
        (fun a => by
          rw [Hadic.inr_apply, AlgHom.comp_apply]
          simp [Hadic.completedTensorComm_tmul, counitLeft_tmul, counitRight_tmul])
    rw [drinfeldJimboComul_eq, ← AlgHom.comp_assoc]
    exact (congrArg (fun φ => φ.comp (comul k C t)) hcomm).trans (counitRight_comp_comul k C t)
  have hmap : ∀ (φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))
      (ψ : UhB k C t →ₐ[k⟦X⟧] UhB k C t), (counitLeft k C t).comp φ = ψ →
      (Hadic.completedTensorMap k (counitLeft k C t) (AlgHom.id k⟦X⟧ (UhB k C t))).comp
          (Hadic.completedTensorMap k φ (AlgHom.id k⟦X⟧ (UhB k C t))) =
        Hadic.completedTensorMap k ψ (AlgHom.id k⟦X⟧ (UhB k C t)) := fun φ ψ e =>
    (Hadic.completedTensorMap_comp k (counitLeft k C t) φ (AlgHom.id k⟦X⟧ (UhB k C t))
      (AlgHom.id k⟦X⟧ (UhB k C t))).symm.trans
      (congrArg₂ (Hadic.completedTensorMap k) e (AlgHom.id_comp _))
  have h : R = Hadic.completedTensorMap k η (AlgHom.id k⟦X⟧ (UhB k C t)) R * R := by
    have h0 := congrArg
      (Hadic.completedTensorMap k (counitLeft k C t) (AlgHom.id k⟦X⟧ (UhB k C t))) hR.comul_fst
    have e₁ := AlgHom.congr_fun (hmap _ _ hΔ) R
    have e₂ := AlgHom.congr_fun (hmap _ _ hl) R
    have e₃ := AlgHom.congr_fun (hmap _ _ hr) R
    have hid := AlgHom.congr_fun
      (Hadic.completedTensorMap_id (k := k) (A := UhB k C t) (B := UhB k C t)) R
    exact (hid.symm.trans e₁.symm).trans (h0.trans ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) e₂ (e₃.trans hid))))
  have hη : Hadic.completedTensorMap k η (AlgHom.id k⟦X⟧ (UhB k C t)) R = 1 :=
    hR.isUnit.mul_right_cancel (h.symm.trans (one_mul R).symm)
  have hcomp : ((counit k C t).comp (counitLeft k C t)).comp
      (Hadic.completedTensorMap k η (AlgHom.id k⟦X⟧ (UhB k C t))) =
      (counit k C t).comp (counitLeft k C t) :=
    Hadic.completedTensor_algHom_ext k
      (fun a => by simp [Hadic.inl_apply, Hadic.completedTensorMap_tmul, counitLeft_tmul, η])
      (fun a => by simp [Hadic.inr_apply, Hadic.completedTensorMap_tmul, counitLeft_tmul])
  have h' := AlgHom.congr_fun hcomp R
  rw [AlgHom.comp_apply, hη, map_one] at h'
  exact h'.symm

end Counit

section Scalar

variable {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

omit [Fintype I] [DecidableEq I] in
/-- A vector killed by the images of a family that the counit kills is multiplied by the counit
under the images of the products of the family along words. -/
theorem map_prod_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (τ : UhB k C t →ₐ[k⟦X⟧] Matrix m m k⟦X⟧) {g : I → UhB k C t} {z : m → k⟦X⟧}
    (hz : ∀ i, τ (g i) *ᵥ z = 0) (hg : ∀ i, counit k C t (g i) = 0) (w : List I) :
    τ (w.map g).prod *ᵥ z = counit k C t (w.map g).prod • z := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, map_mul, hg, zero_mul, zero_smul,
      ← mulVec_mulVec, ih, mulVec_smul, hz, smul_zero]

omit [Fintype I] [DecidableEq I] in
/-- A series in products of the `E i` tensor products of the `F i` acts on the tensor of a
vector killed by the `E i` and a vector killed by the `F i` by its value at the counit. -/
theorem tensorRep_mulVec_of_mem_closure {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix m m k⟦X⟧)
    (σ : UhB k C t →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) {u : m → k⟦X⟧} {v : n → k⟦X⟧}
    (hu : ∀ i, ρ (E k C t i) *ᵥ u = 0) (hv : ∀ i, σ (F k C t i) *ᵥ v = 0)
    {Θ : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hΘ : Θ ∈ Hadic.closure k (Submodule.span k⟦X⟧
      {x | ∃ v w : List I, x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod})) :
    Hadic.tensorRep k ρ σ Θ *ᵥ (fun p => u p.1 * v p.2) =
      counit k C t (counitLeft k C t Θ) • (fun p : m × n => u p.1 * v p.2) := by
  funext p
  let L : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₗ[k⟦X⟧] k⟦X⟧ :=
    (LinearMap.proj p).comp ((Matrix.mulVecBilin k⟦X⟧ k⟦X⟧).flip (fun p => u p.1 * v p.2) ∘ₗ
        (Hadic.tensorRep k ρ σ).toLinearMap) -
      (u p.1 * v p.2) • ((counit k C t).comp (counitLeft k C t)).toLinearMap
  have hker : Submodule.span k⟦X⟧
      {x | ∃ v w : List I, x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod} ≤
      LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    have h1 := map_prod_mulVec ρ hu (counit_E k C t) a
    have h2 := map_prod_mulVec σ hv (counit_F k C t) b
    simp only [SetLike.mem_coe, LinearMap.mem_ker, L, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply, LinearMap.flip_apply,
      Matrix.mulVecBilin_apply, AlgHom.comp_apply, Hadic.tensorRep_tmul, counitLeft_tmul, map_smul,
      kronecker_mulVec_mul_apply, h1, h2, Pi.smul_apply, smul_eq_mul]
    ring
  have h0 : L Θ = 0 := Hadic.eq_zero_of_forall_exists_eq_X_pow_smul fun N => by
    obtain ⟨w, hw, y, hy⟩ := hΘ N
    exact ⟨L y, by rw [← map_smul, ← hy, map_sub, LinearMap.mem_ker.mp (hker hw), sub_zero]⟩
  have h0' : (Hadic.tensorRep k ρ σ Θ *ᵥ fun p => u p.1 * v p.2) p -
      u p.1 * v p.2 * counit k C t (counitLeft k C t Θ) = 0 := h0
  rw [sub_eq_zero.mp h0', Pi.smul_apply, smul_eq_mul, mul_comm]

end Scalar

section Field

variable (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The simple module of a dominant weight has a nonzero vector killed by all the `F i`. -/
theorem exists_ne_zero_F_smul_eq_zero {K : Type*} [Field K] {q : Kˣ} (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : I → ℕ) :
    ∃ m : SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)), m ≠ 0 ∧
      ∀ i, Uq.F K q (RootDatum.rootLattice C) i • m = 0 := by
  classical
  have : FiniteDimensional K (SimpleModule q (RootDatum.rootLattice C)
      (C.weight fun i => (x i : ℤ))) :=
    finiteDimensional_simpleModule hC hq fun i => Int.natCast_nonneg (x i)
  have hv := K_smul_simpleVac q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))
  have hS : {wt : (I →₀ ℤ) →+ ℤ | weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) wt ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq)
  have hT := Set.Finite.preimage' (f := fun w : List I => (w : Multiset I))
    (hS.preimage (hC.weight_sub_toWeight_count_injective fun i => (x i : ℤ)).injOn)
    fun ν _ => Words.finite_words ν
  have hN : {w : List I | (w.map (Uq.F K q (RootDatum.rootLattice C))).prod •
      simpleVac q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)) ≠ 0}.Finite := by
    refine hT.subset fun w hw hbot => hw ?_
    have h0 := Uq.prod_F_smul_mem_weightSpace_weight hv w
    rw [hbot, Submodule.mem_bot] at h0
    exact h0
  obtain ⟨w, hw, hmax⟩ := Set.exists_max_image _ List.length hN
    ⟨[], by simpa using simpleVac_ne_zero q (RootDatum.rootLattice C) _⟩
  refine ⟨_, hw, fun i => ?_⟩
  by_contra hi
  have h := hmax (i :: w) (by simpa [mul_smul] using hi)
  simp at h

omit [DecidableEq I] in
/-- In the simple module of a dominant weight, a subspace stable under the `E i`, `F i` and
`K_i^{±1}` that holds a nonzero vector is everything. -/
theorem eq_top_of_stable {K : Type*} [Field K] {q : Kˣ} (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : I → ℕ)
    (W : Submodule K (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))))
    {m : SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))} (hm : m ≠ 0)
    (hmW : m ∈ W) (hE : ∀ i, ∀ z ∈ W, Uq.E K q (RootDatum.rootLattice C) i • z ∈ W)
    (hF : ∀ i, ∀ z ∈ W, Uq.F K q (RootDatum.rootLattice C) i • z ∈ W)
    (hK : ∀ i, ∀ z ∈ W, Uq.K K q (RootDatum.rootLattice C) (Finsupp.single i 1) • z ∈ W)
    (hK' : ∀ i, ∀ z ∈ W, Uq.K K q (RootDatum.rootLattice C) (Finsupp.single i (-1)) • z ∈ W) :
    W = ⊤ := by
  have hKμ : ∀ (μ : I →₀ ℤ), ∀ z ∈ W, Uq.K K q (RootDatum.rootLattice C) μ • z ∈ W := by
    intro μ
    induction μ using Finsupp.induction_linear with
    | zero => intro z hz; rwa [Uq.K_zero, one_smul]
    | add μ ν hμ hν => intro z hz; rw [← Uq.K_mul_K, mul_smul]; exact hμ _ (hν _ hz)
    | single i n =>
      induction n using Int.induction_on with
      | zero => intro z hz; rwa [Finsupp.single_zero, Uq.K_zero, one_smul]
      | succ n ih =>
        intro z hz
        rw [Finsupp.single_add, ← Uq.K_mul_K, mul_smul]
        exact ih _ (hK i z hz)
      | pred n ih =>
        intro z hz
        rw [sub_eq_add_neg, Finsupp.single_add, ← Uq.K_mul_K, mul_smul]
        exact ih _ (hK' i z hz)
  have hU : ∀ (u : Uq K q (RootDatum.rootLattice C)), ∀ z ∈ W, u • z ∈ W := fun u => by
    induction u using Uq.induction_on with
    | algebraMap r => intro z hz; rw [algebraMap_smul]; exact W.smul_mem r hz
    | E i => exact hE i
    | F i => exact hF i
    | K μ => exact hKμ μ
    | add a b ha hb => intro z hz; rw [add_smul]; exact W.add_mem (ha z hz) (hb z hz)
    | mul a b ha hb => intro z hz; rw [mul_smul]; exact ha _ (hb z hz)
  have hsimple : IsSimpleModule (Uq K q (RootDatum.rootLattice C))
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) :=
    isSimpleModule_simpleModule
      (Uq.serreDatum_wt_ne_one (k := K) hq (LatticeDatum.separates_rootLattice C hC))
  let N : Submodule (Uq K q (RootDatum.rootLattice C))
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) :=
    { W.toAddSubmonoid with smul_mem' := fun u z hz => hU u z hz }
  rcases eq_bot_or_eq_top N with h | h
  · exact absurd ((Submodule.mem_bot _).mp (h ▸ (show m ∈ N from hmW))) hm
  · exact eq_top_iff.mpr fun z _ => (show z ∈ N from h ▸ Submodule.mem_top)

variable {k C t}

omit [Fintype I] [DecidableEq I] in
/-- A matrix over `k⟦X⟧` that is the matrix of an element of the quantum group over the field of
fractions acts on coordinate vectors as that element does. -/
theorem map_mulVec_equivFun {x : I → ℕ} {d : ℕ} (b : Module.Basis (Fin d) (FractionRing k⟦X⟧)
      (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))))
    {M : Matrix (Fin d) (Fin d) k⟦X⟧}
    {g : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)}
    (hM : M.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) = LinearMap.toMatrix b b
      (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧) _ g))
    (z : SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) :
    M.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) *ᵥ b.equivFun z = b.equivFun (g • z) := by
  rw [hM, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- In a lattice representation the `K_i^{±1}` act by the matrices of the `K_(±α_i)`. -/
theorem map_map_K {x : I → ℕ} {d : ℕ} (b : Module.Basis (Fin d) (FractionRing k⟦X⟧)
      (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))))
    (y : Fin d → I → ℤ) {ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin d) (Fin d) k⟦X⟧}
    (hb : ∀ a, b a ∈ weightSpace (qFrac k t) (RootDatum.rootLattice C) _ (C.weight (y a)))
    (hH : ∀ i, ρ (UhB.H k C t i) = Matrix.diagonal fun a => ((y a i : ℤ) : k⟦X⟧)) (i : I) :
    (ρ (K k C t i : UhB k C t)).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) =
      LinearMap.toMatrix b b (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧) _
        (Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) (Finsupp.single i 1))) ∧
    (ρ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)).map
        (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) =
      LinearMap.toMatrix b b (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧) _
        (Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (Finsupp.single i (-1)))) := by
  rw [map_K_of_map_H_diagonal k C t ρ y hH i, map_K_inv_of_map_H_diagonal k C t ρ y hH i,
    toMatrix_lsmul_K b (fun a => C.weight (y a)) hb, toMatrix_lsmul_K b (fun a => C.weight (y a))
      hb, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
  constructor <;> congr 1 <;> funext a <;>
    simp only [algebraMap_q_zpow, CartanDatum.weight_single, one_mul, neg_one_mul]

variable (k C t)

omit [Fintype I] [DecidableEq I] in
/-- The values of `drinfeldJimboComul` on the generators. -/
theorem drinfeldJimboComul_values (i : I) :
    drinfeldJimboComul k C t (E k C t i) =
        Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (E k C t i) ∧
      drinfeldJimboComul k C t (F k C t i) =
        Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i) +
          Hadic.tmul k (F k C t i) 1 ∧
      drinfeldJimboComul k C t (K k C t i : UhB k C t) =
        Hadic.tmul k (K k C t i : UhB k C t) (K k C t i : UhB k C t) ∧
      drinfeldJimboComul k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
        Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
          (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
  drinfeldJimboComul_eq k C t ▸ ⟨(completedTensorComm_comul_E k C t i).trans (add_comm _ _),
    completedTensorComm_comul_F k C t i,
    (congrArg _ (comul_K k C t i)).trans (Hadic.completedTensorComm_tmul k _ _),
    (congrArg _ (comul_K_inv k C t i)).trans (Hadic.completedTensorComm_tmul k _ _)⟩

/-- **Uniqueness of the universal R-matrix of Drinfeld's form.** -/
theorem eq_of_isUniversalRMatrix_of_hasDrinfeldForm (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) {R R' : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hR : Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C t) R) (hf : HasDrinfeldForm k C t hC R)
    (hR' : Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C t) R')
    (hf' : HasDrinfeldForm k C t hC R') : R' = R := by
  classical
  have hq := qFrac_pow_ne_one k t ht
  obtain ⟨Θ, hΘ₀, hRΘ⟩ := hf
  obtain ⟨Θ', hΘ₀', hRΘ'⟩ := hf'
  have hΘ := mem_closure_span_tmul_prod_of_sub_one k C t hΘ₀
  have hΘ' := mem_closure_span_tmul_prod_of_sub_one k C t hΘ₀'
  -- the two series have the same scalar term
  have hscal : counit k C t (counitLeft k C t Θ') = counit k C t (counitLeft k C t Θ) := by
    have h := counit_counitLeft_eq_one k C t hR
    have h' := counit_counitLeft_eq_one k C t hR'
    rw [hRΘ, map_mul, map_mul] at h
    rw [hRΘ', map_mul, map_mul, ← h] at h'
    exact (((diagonalPart k C t hC).isUnit.map (counitLeft k C t)).map
      (counit k C t)).mul_left_cancel h'
  -- the difference intertwines
  have hZ : ∀ z : UhB k C t, (R' - R) * drinfeldJimboComul k C t z =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (drinfeldJimboComul k C t z) * (R' - R) :=
    fun z => by rw [sub_mul, mul_sub, hR.mul_comul, hR'.mul_comul]
  refine sub_eq_zero.mp (eq_zero_of_forall_tensorRep_latticeRep k C t hC ht
    fun x x' d d' b b' y y' ρ ρ' hb hH hρE hρF hb' hH' hρE' hρF' => ?_)
  let ι := algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  -- a vector killed by the `E i` and one killed by the `F i`
  let vac := simpleVac (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))
  obtain ⟨low, hlow, hlowF⟩ := exists_ne_zero_F_smul_eq_zero C (q := qFrac k t) hC hq x'
  obtain ⟨⟨s, hs⟩, hsu⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors k⟦X⟧) (b.equivFun vac)
  obtain ⟨⟨s', hs'⟩, hsv⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors k⟦X⟧) (b'.equivFun low)
  choose u hu using hsu
  choose v hv using hsv
  have hu' : (fun a => ι (u a)) = ι s • b.equivFun vac := funext fun a => by
    simpa [ι, Algebra.smul_def] using hu a
  have hv' : (fun a => ι (v a)) = ι s' • b'.equivFun low := funext fun a => by
    simpa [ι, Algebra.smul_def] using hv a
  have hsmap : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) k⟦X⟧) (w : Fin d → k⟦X⟧),
      M.map ι *ᵥ (fun a => ι (w a)) = 0 → M *ᵥ w = 0 := fun M w h => funext fun a =>
    hι ((RingHom.map_mulVec ι M w a).trans ((congrFun h a).trans (map_zero ι).symm))
  have hEu : ∀ i, ρ (E k C t i) *ᵥ u = 0 := fun i => hsmap _ _ (by
    rw [hu', mulVec_smul, map_mulVec_equivFun b (hρE i), E_smul_simpleVac, map_zero, smul_zero])
  have hFv : ∀ i, ρ' (F k C t i) *ᵥ v = 0 := fun i => hsmap _ _ (by
    rw [hv', mulVec_smul, map_mulVec_equivFun b' (hρF' i), hlowF, map_zero, smul_zero])
  -- the difference kills their tensor
  have h0 : Hadic.tensorRep k ρ ρ' (R' - R) *ᵥ (fun p => u p.1 * v p.2) = 0 := by
    rw [map_sub, sub_mulVec, hRΘ, hRΘ', map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      tensorRep_mulVec_of_mem_closure ρ ρ' hEu hFv hΘ,
      tensorRep_mulVec_of_mem_closure ρ ρ' hEu hFv hΘ', hscal, sub_self]
  -- the homomorphism to the matrices over the field of fractions
  let Ψ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin d × Fin d') (Fin d × Fin d') (FractionRing k⟦X⟧) :=
    (Algebra.ofId k⟦X⟧ (FractionRing k⟦X⟧)).mapMatrix.comp (Hadic.tensorRep k ρ ρ')
  have hΨ : ∀ a c, Ψ (Hadic.tmul k a c) = (ρ a).map ι ⊗ₖ (ρ' c).map ι := fun a c => by
    show (Hadic.tensorRep k ρ ρ' (Hadic.tmul k a c)).map ι = _
    rw [Hadic.tensorRep_tmul]
    ext p p'
    simp [map_mul]
  have hstable : ∀ (z : UhB k C t) (w : Fin d × Fin d' → FractionRing k⟦X⟧),
      Ψ (R' - R) *ᵥ w = 0 → Ψ (R' - R) *ᵥ (Ψ (drinfeldJimboComul k C t z) *ᵥ w) = 0 := fun z w hw => by
    rw [mulVec_mulVec, ← map_mul, hZ, map_mul, ← mulVec_mulVec, hw, mulVec_zero]
  have h1 : ∀ {d : ℕ} (φ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin d) (Fin d) k⟦X⟧),
      (φ 1).map ι = (1 : Matrix (Fin d) (Fin d) (FractionRing k⟦X⟧)) := fun φ => by
    rw [map_one]
    exact Matrix.map_one ι (map_zero _) (map_one _)
  have key : Ψ (R' - R) = 0 := by
    refine Matrix.eq_zero_of_mulVec_stable (ι := I) _
      (fun i => (ρ (E k C t i)).map ι) (fun i => (ρ (F k C t i)).map ι)
      (fun i => (ρ (K k C t i : UhB k C t)).map ι)
      (fun i => (ρ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)).map ι)
      (fun i => (ρ' (E k C t i)).map ι) (fun i => (ρ' (F k C t i)).map ι)
      (fun i => (ρ' (K k C t i : UhB k C t)).map ι)
      (fun i => (ρ' (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)).map ι)
      (fun i => by rw [← Matrix.map_mul, ← map_mul, Units.mul_inv, h1])
      (fun i => by rw [← Matrix.map_mul, ← map_mul, Units.inv_mul, h1])
      ?_ ?_ ?_ ?_ (u₀ := fun a => ι (u a)) (v₀ := fun a => ι (v a))
      (fun i => funext fun a => (RingHom.map_mulVec ι _ v a).symm.trans
        ((congrArg ι (congrFun (hFv i) a)).trans (map_zero ι))) ?_ ?_ ?_
    · intro i w hw
      have h := hstable (E k C t i) w hw
      rw [(drinfeldJimboComul_values k C t i).1, map_add, hΨ, hΨ, h1] at h
      exact h
    · intro i w hw
      have h := hstable (F k C t i) w hw
      rw [(drinfeldJimboComul_values k C t i).2.1, map_add, hΨ, hΨ, h1] at h
      exact h
    · intro i w hw
      have h := hstable (K k C t i : UhB k C t) w hw
      rw [(drinfeldJimboComul_values k C t i).2.2.1, hΨ] at h
      exact h
    · intro i w hw
      have h := hstable (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) w hw
      rw [(drinfeldJimboComul_values k C t i).2.2.2, hΨ] at h
      exact h
    · funext p
      have e : (fun p : Fin d × Fin d' => ι (u p.1) * ι (v p.2)) =
          fun p => ι ((fun p : Fin d × Fin d' => u p.1 * v p.2) p) :=
        funext fun p => (map_mul ι _ _).symm
      rw [e]
      show ((Hadic.tensorRep k ρ ρ' (R' - R)).map ι *ᵥ _) p = _
      exact (RingHom.map_mulVec ι _ _ p).symm.trans
        ((congrArg ι (congrFun h0 p)).trans (map_zero ι))
    · intro W hW hWF
      have hs0 : ι s ≠ 0 := fun h => nonZeroDivisors.ne_zero hs (hι (h.trans (map_zero ι).symm))
      have hvac : b.equivFun vac ∈ W := by
        rw [hu'] at hW
        simpa [smul_smul, hs0] using W.smul_mem (ι s)⁻¹ hW
      have hwords : ∀ w : List I, b.equivFun ((w.map (Uq.F (FractionRing k⟦X⟧) (qFrac k t)
          (RootDatum.rootLattice C))).prod • vac) ∈ W := by
        intro w
        induction w with
        | nil => simpa using hvac
        | cons i w ih =>
          rw [List.map_cons, List.prod_cons, mul_smul, ← map_mulVec_equivFun b (hρF i)]
          exact hWF i _ ih
      have htop : W.comap b.equivFun.toLinearMap = ⊤ := by
        rw [eq_top_iff, ← Uq.span_prod_F_eq_top (K_smul_simpleVac (qFrac k t)
          (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) (E_smul_simpleVac _ _ _)
          (span_simpleVac _ _ _), Submodule.span_le]
        rintro _ ⟨w, rfl⟩
        exact hwords w
      refine eq_top_iff.mpr fun z _ => ?_
      have hz : b.equivFun.symm z ∈ W.comap b.equivFun.toLinearMap :=
        htop ▸ Submodule.mem_top
      simpa only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hz
    · intro W hW hWE hWF hWK hWK'
      have hs0 : ι s' ≠ 0 := fun h => nonZeroDivisors.ne_zero hs' (hι (h.trans (map_zero ι).symm))
      have hlowW : b'.equivFun low ∈ W := by
        rw [hv'] at hW
        simpa [smul_smul, hs0] using W.smul_mem (ι s')⁻¹ hW
      have htop := eq_top_of_stable C hC hq x'
        (W.comap b'.equivFun.toLinearMap) hlow hlowW
        (fun i z hz => by
          show b'.equivFun _ ∈ W
          rw [← map_mulVec_equivFun b' (hρE' i)]; exact hWE i _ hz)
        (fun i z hz => by
          show b'.equivFun _ ∈ W
          rw [← map_mulVec_equivFun b' (hρF' i)]; exact hWF i _ hz)
        (fun i z hz => by
          show b'.equivFun _ ∈ W
          rw [← map_mulVec_equivFun b' (map_map_K b' y' hb' hH' i).1]; exact hWK i _ hz)
        (fun i z hz => by
          show b'.equivFun _ ∈ W
          rw [← map_mulVec_equivFun b' (map_map_K b' y' hb' hH' i).2]; exact hWK' i _ hz)
      refine eq_top_iff.mpr fun z _ => ?_
      have hz : b'.equivFun.symm z ∈ W.comap b'.equivFun.toLinearMap :=
        htop ▸ Submodule.mem_top
      simpa only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hz
  exact Matrix.map_injective hι (key.trans (Matrix.map_zero ι (map_zero ι)).symm)

end Field

end UhB

end QuantumGroup
