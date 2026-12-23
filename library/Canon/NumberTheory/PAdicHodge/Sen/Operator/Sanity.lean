import Canon.Lemmas.ComplementaryLemmas.Sen.CocycleLogarithm
import Canon.Lemmas.ComplementaryLemmas.Sen.PadicComplex
import Canon.Lemmas.ComplementaryLemmas.Sen.Series
import Canon.Lemmas.ComplementaryLemmas.Sen.Twist
import Canon.NumberTheory.PAdicHodge.Sen.Operator
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

open Filter Topology Module TensorProduct

noncomputable section

namespace RamifiedZpExtension

variable {p : ℕ} [Fact p.Prime] {K Kbar : Type*} [NormedField K] [NormedField Kbar]
  [NormedAlgebra K Kbar] (E : RamifiedZpExtension p K Kbar) {C W : Type*} [Field C]
  [TopologicalSpace C] [IsTopologicalRing C] [MulSemiringAction Gal(Kbar/K) C]
  [ContinuousSMul Gal(Kbar/K) C] [AddCommGroup W] [Module C W] [TopologicalSpace W]
  [IsModuleTopology C W] [Algebra K C] [Module K W] [IsScalarTower K C W]
  (ρ : SemilinearRep Gal(Kbar/K) C W)

/-- A `G`-invariant vector is `K`-finite: its translates span the line `K w`. -/
theorem mem_finiteVectors_of_forall_act_eq {w : W} (hw : ∀ g, ρ.act g w = w) :
    w ∈ E.finiteVectors ρ := by
  refine ⟨fun h => hw _, ?_⟩
  rw [show (Set.range fun g : Gal(Kbar/K) => ρ.act g w) = {w} from
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, hw 1⟩, fun x ⟨g, hg⟩ => hg ▸ hw g⟩]
  exact FiniteDimensional.span_of_finite K (Set.finite_singleton w)

/-- The zero vector is `K`-finite. -/
theorem zero_mem_finiteVectors : (0 : W) ∈ E.finiteVectors ρ :=
  E.mem_finiteVectors_of_forall_act_eq ρ fun g => map_zero (ρ.act g)

/-- `K`-finite vectors are `H`-fixed: `W_∞ ⊆ Ŵ_∞`. -/
theorem finiteVectors_subset_fixedSubspace : E.finiteVectors ρ ⊆ E.fixedSubspace ρ :=
  fun _ hw => hw.1

/-- An `H`-fixed vector whose translates lie in a finite-dimensional `K`-subspace (as the
basis vectors of `W_r`, whose orbit lies in their `K_r`-span) is `K`-finite, even when its orbit
is infinite. -/
theorem mem_finiteVectors_of_forall_mem {w : W} (V : Submodule K W) [FiniteDimensional K V]
    (hw : w ∈ E.fixedSubspace ρ) (hV : ∀ g, ρ.act g w ∈ V) : w ∈ E.finiteVectors ρ :=
  ⟨hw, Submodule.finiteDimensional_of_le (Submodule.span_le.2 (Set.range_subset_iff.2 hV))⟩

end RamifiedZpExtension

section Logarithm

/-- Close to `1` the logarithm `padicLogLim` is the logarithm `padicLogOneUnit` of principal units.
Catalogue: nt-def-sen-operator. -/
theorem padicLogLim_eq_padicLogOneUnit {p : ℕ} [hp : Fact p.Prime] {C : Type*} [NormedField C]
    [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {z : C}
    (hz : ‖z - 1‖ ≤ ‖(p : ℚ_[p])‖) : padicLogLim p z = padicLogOneUnit p z := by
  obtain ⟨L, hL⟩ := ComplementaryLemmas.Sen.exists_logarithm hz
  have h := ComplementaryLemmas.Sen.tendsto_quotient_factorial one_ne_zero (a := z) (L := L)
    (by rwa [pow_one])
  rw [Nat.cast_one, inv_one, one_smul] at h
  have h0 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
    ).norm.mul_const (‖z - 1‖ * ‖z - 1‖ / ‖(p : ℚ_[p])‖)
  rw [norm_zero, zero_mul] at h0
  refine h.limUnder_eq.trans (Tendsto.limUnder_eq (tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0))).symm
  have := hL (p ^ k) (pow_ne_zero k hp.out.ne_zero)
  rwa [Algebra.smul_def, map_inv₀, Nat.cast_pow, map_pow, map_natCast, ← div_eq_inv_mul] at this

end Logarithm

namespace ComplementaryLemmas.SenOperator

/-- Close to `1` the logarithm is the series `(a - 1) - (a - 1)²/2 + (a - 1)³/3 - …`, in every
complete normed algebra over `ℚ_p`.
Catalogue: nt-def-sen-operator. -/
theorem padicLogLim_eq_tsum {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] {a : A} (ha : ‖a - 1‖ < 1) :
    padicLogLim p a = ∑' i : ℕ, ((-1) ^ i / (i + 1 : ℕ) : ℚ_[p]) • (a - 1) ^ (i + 1) :=
  (Sen.tendsto_series ha).limUnder_eq

/-- On `ℤ_p^×` the logarithm is the Iwasawa logarithm.
Catalogue: nt-def-sen-operator. -/
theorem padicLogLim_eq_iwasawaLog {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) :
    padicLogLim p ((u : ℤ_[p]) : ℚ_[p]) = iwasawaLog p ((u : ℤ_[p]) : ℚ_[p]) :=
  (Sen.tendsto_iwasawaLog u).limUnder_eq

end ComplementaryLemmas.SenOperator

section Sen

variable {p : ℕ} [Fact p.Prime] {K Kbar C : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  [Field C] [TopologicalSpace C] [IsTopologicalRing C] [T2Space C]
  [MulSemiringAction Gal(Kbar/K) C] [ContinuousSMul Gal(Kbar/K) C] [Algebra ℚ_[p] C]

/-- Example 3.26: on the line `W = C(χ^i)` Sen's operator is multiplication by `i`. It may be
computed from every `σ` with `log χ(σ) ≠ 0`, whether or not `χ(σ)` is close to `1`.
Catalogue: nt-def-sen-operator. -/
theorem senOperator_twist [ContinuousSMul ℚ_[p] C] [SMulCommClass Gal(Kbar/K) ℚ_[p] C]
    (η : Gal(Kbar/K) →ₜ* ℤ_[p]ˣ) (σ : Gal(Kbar/K)) (i : ℤ)
    (hη : η σ = cyclotomicCharacter.galHom p K Kbar σ ^ i)
    (hσ : cyclotomicCharacter.log p K Kbar σ ≠ 0) (x : C) :
    (SemilinearRep.twist η).senOperator p (Basis.singleton (Fin 1) C) σ x = (i : C) * x := by
  have h := ComplementaryLemmas.Sen.tendsto_cocycleMatrix_twist (C := C) η σ
  rw [hη, ComplementaryLemmas.Sen.iwasawaLog_zpow] at h
  change Tendsto _ _ (𝓝 (Matrix.of fun _ _ =>
    algebraMap ℚ_[p] C (i * cyclotomicCharacter.log p K Kbar σ))) at h
  rw [SemilinearRep.senOperator, padicLogLim, h.limUnder_eq]
  refine (congrArg (Matrix.toLin _ _ · x) (Matrix.ext fun _ _ => ?_)).trans
    (ComplementaryLemmas.Sen.toLin_singleton_apply (i : C) x)
  rw [Matrix.smul_apply, Matrix.of_apply, Algebra.smul_def, ← map_mul, mul_left_comm,
    inv_mul_cancel₀ hσ, mul_one, map_intCast, Matrix.of_apply]

omit [T2Space C] in
/-- Computed from `σ = 1`, where `log χ(σ) = 0`, Sen's operator would be `0`.
Catalogue: nt-def-sen-operator. -/
theorem senOperator_one {W : Type*} [AddCommGroup W] [Module C W] [TopologicalSpace W]
    [IsModuleTopology C W] (ρ : SemilinearRep Gal(Kbar/K) C W) {d : ℕ} (e : Basis (Fin d) C W) :
    ρ.senOperator p e 1 = 0 := by
  have h := ComplementaryLemmas.Sen.cyclotomicCharacter_log_mul p K Kbar 1 1
  rw [mul_one] at h
  rw [SemilinearRep.senOperator, add_eq_left.1 h.symm, inv_zero, zero_smul, map_zero]

end Sen

namespace ComplementaryLemmas.SenOperator

section Independence

variable {p : ℕ} [Fact p.Prime] {K Kbar C W : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  [IsGalois K Kbar] [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [MulSemiringAction Gal(Kbar/K) C] [ContinuousSMul Gal(Kbar/K) C] [AddCommGroup W] [Module C W]
  [TopologicalSpace W] [IsModuleTopology C W] (ρ : SemilinearRep Gal(Kbar/K) C W) {d : ℕ}
  (e : Basis (Fin d) C W) {H : Subgroup Gal(Kbar/K)}

/-- Remark 3.25 (1): Sen's operator does not depend on `σ`. Here `H = G_{K_r}`, and `e` is a basis
as in Proposition 3.16: its vectors are fixed by the elements of `H` that act trivially on `K_∞`
(the `σ` with `log χ(σ) = 0`), and the matrices of `H` have entries in `K_r`, fixed by `H`.
Catalogue: nt-def-sen-operator. -/
theorem senOperator_eq (hH : IsClosed (H : Set Gal(Kbar/K)))
    (hfix : ∀ σ ∈ H, ∀ τ ∈ H, σ • ρ.cocycleMatrix e τ = ρ.cocycleMatrix e τ)
    (hker : ∀ σ ∈ H, cyclotomicCharacter.log p K Kbar σ = 0 → ∀ j, ρ.act σ (e j) = e j)
    {σ τ : Gal(Kbar/K)} (hσ : σ ∈ H) (hτ : τ ∈ H) (hσ0 : cyclotomicCharacter.log p K Kbar σ ≠ 0)
    (hτ0 : cyclotomicCharacter.log p K Kbar τ ≠ 0) :
    ρ.senOperator p e σ = ρ.senOperator p e τ := by
  obtain ⟨Φ, hΦ⟩ := Sen.exists_tendsto_cocycleMatrix ρ e hH hfix hker
  rw [SemilinearRep.senOperator, SemilinearRep.senOperator, padicLogLim, padicLogLim,
    (hΦ σ hσ).limUnder_eq, (hΦ τ hτ).limUnder_eq, inv_smul_smul₀ hσ0, inv_smul_smul₀ hτ0]

/-- (3.11): `φ(w)` is the limit of `(γ(w) - w)/log χ(γ)` for `γ → 1`, for the vectors `w` of `W_r`,
whose coordinates are fixed by `H`.
Catalogue: nt-def-sen-operator. -/
theorem tendsto_senOperator (hH : IsClosed (H : Set Gal(Kbar/K)))
    (hfix : ∀ σ ∈ H, ∀ τ ∈ H, σ • ρ.cocycleMatrix e τ = ρ.cocycleMatrix e τ)
    (hker : ∀ σ ∈ H, cyclotomicCharacter.log p K Kbar σ = 0 → ∀ j, ρ.act σ (e j) = e j)
    {σ : Gal(Kbar/K)} (hσ : σ ∈ H) (hσ0 : cyclotomicCharacter.log p K Kbar σ ≠ 0) {w : W}
    (hw : ∀ γ ∈ H, ∀ i, γ • e.repr w i = e.repr w i) :
    (𝓝[{γ | γ ∈ H ∧ cyclotomicCharacter.log p K Kbar γ ≠ 0}] 1).NeBot ∧
      Tendsto (fun γ => algebraMap ℚ_[p] C (cyclotomicCharacter.log p K Kbar γ)⁻¹ • (ρ.act γ w - w))
        (𝓝[{γ | γ ∈ H ∧ cyclotomicCharacter.log p K Kbar γ ≠ 0}] 1)
        (𝓝 (ρ.senOperator p e σ w)) := by
  obtain ⟨Φ, hΦ⟩ := Sen.exists_tendsto_cocycleMatrix ρ e hH hfix hker
  rw [SemilinearRep.senOperator, padicLogLim, (hΦ σ hσ).limUnder_eq, inv_smul_smul₀ hσ0]
  exact ⟨Sen.neBot_nhdsWithin hσ hσ0, Sen.tendsto_act_sub ρ e hΦ hw⟩

/-- Sen's operator does not depend on the basis of `W_r`.
Catalogue: nt-def-sen-operator. -/
theorem senOperator_basis (hH : IsClosed (H : Set Gal(Kbar/K)))
    (hfix : ∀ σ ∈ H, ∀ τ ∈ H, σ • ρ.cocycleMatrix e τ = ρ.cocycleMatrix e τ)
    (hker : ∀ σ ∈ H, cyclotomicCharacter.log p K Kbar σ = 0 → ∀ j, ρ.act σ (e j) = e j)
    {σ : Gal(Kbar/K)} (hσ : σ ∈ H) (hσ0 : cyclotomicCharacter.log p K Kbar σ ≠ 0)
    (e' : Basis (Fin d) C W) (he' : ∀ γ ∈ H, ∀ i j, γ • e.repr (e' j) i = e.repr (e' j) i) :
    ρ.senOperator p e' σ = ρ.senOperator p e σ := by
  obtain ⟨Φ, hΦ⟩ := Sen.exists_tendsto_cocycleMatrix ρ e hH hfix hker
  let F := (Matrix.toLinAlgEquiv e).trans (LinearMap.toMatrixAlgEquiv e')
  have hF : Continuous F := by
    have h (M) : F M = e'.toMatrix e * M * e.toMatrix e' := by
      have := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix e' e e' e (Matrix.toLin e e M)
      rw [LinearMap.toMatrix_toLin] at this
      exact this.symm
    rw [show (F : _ → _) = _ from funext h]
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hU : ρ.cocycleMatrix e' σ = F (ρ.cocycleMatrix e σ) := Matrix.ext fun i j => by
    rw [SemilinearRep.cocycleMatrix, Matrix.of_apply, Sen.act_eq_toLin ρ e fun i => he' σ hσ i j]
    exact (LinearMap.toMatrix_apply e' e' _ i j).symm
  have hlim := ((hF.tendsto _).comp (hΦ σ hσ)).congr fun m => by
    rw [Function.comp_apply, ← algebraMap_smul C, map_smul, map_sub, map_pow, map_one,
      algebraMap_smul, ← hU]
  have hF' : F (cyclotomicCharacter.log p K Kbar σ • Φ) = cyclotomicCharacter.log p K Kbar σ • F Φ := by
    rw [← algebraMap_smul C, map_smul, algebraMap_smul]
  rw [SemilinearRep.senOperator, SemilinearRep.senOperator, padicLogLim, padicLogLim,
    hlim.limUnder_eq, (hΦ σ hσ).limUnder_eq, inv_smul_smul₀ hσ0, hF', inv_smul_smul₀ hσ0]
  exact (Matrix.toLinAlgEquiv e').apply_symm_apply _

/-- Remark 3.25 (3): Sen's operator is `0` if and only if an open subgroup fixes the basis.
Catalogue: nt-def-sen-operator. -/
theorem senOperator_eq_zero_iff (hH : IsOpen (H : Set Gal(Kbar/K)))
    (hfix : ∀ σ ∈ H, ∀ τ ∈ H, σ • ρ.cocycleMatrix e τ = ρ.cocycleMatrix e τ)
    (hker : ∀ σ ∈ H, cyclotomicCharacter.log p K Kbar σ = 0 → ∀ j, ρ.act σ (e j) = e j)
    {σ : Gal(Kbar/K)} (hσ : σ ∈ H) (hσ0 : cyclotomicCharacter.log p K Kbar σ ≠ 0) :
    ρ.senOperator p e σ = 0 ↔ ∀ᶠ γ in 𝓝 (1 : Gal(Kbar/K)), ∀ j, ρ.act γ (e j) = e j := by
  obtain ⟨Φ, hΦ⟩ := Sen.exists_tendsto_cocycleMatrix ρ e (H.isClosed_of_isOpen hH) hfix hker
  rw [← Sen.eq_zero_iff ρ e hH hΦ hσ hσ0, SemilinearRep.senOperator, padicLogLim,
    (hΦ σ hσ).limUnder_eq, inv_smul_smul₀ hσ0, LinearEquiv.map_eq_zero_iff]

end Independence

section PadicComplex

variable (p : ℕ) [hp : Fact p.Prime]

attribute [local instance] Sen.galoisAction Sen.continuousSMul_padicComplex
  Sen.smulCommClass_padicComplex

/-- The cyclotomic character of the Galois group of `ℚ_p`. -/
def character : Gal(PadicAlgCl p/ℚ_[p]) →ₜ* ℤ_[p]ˣ where
  toMonoidHom := cyclotomicCharacter.galHom p ℚ_[p] (PadicAlgCl p)
  continuous_toFun := cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)

variable {p}

/-- Example 3.26 over `ℚ_p`: on `ℂ_p(i)` Sen's operator is `i`. Every unit `u` with `log u ≠ 0` is
`χ(σ)` for some `σ` from which it may be computed, also the units that are not close to `1`.
Catalogue: nt-def-sen-operator. -/
theorem exists_senOperator_padicComplex (i : ℤ) {u : ℤ_[p]ˣ}
    (hu : iwasawaLog p ((u : ℤ_[p]) : ℚ_[p]) ≠ 0) :
    ∃ σ, character p σ = u ∧ ∀ x : ℂ_[p], (SemilinearRep.twist (character p ^ i)).senOperator p
      (Basis.singleton (Fin 1) ℂ_[p]) σ x = i * x := by
  obtain ⟨σ, hσ⟩ := Sen.exists_galHom_eq u
  let ev : (Gal(PadicAlgCl p/ℚ_[p]) →ₜ* ℤ_[p]ˣ) →* ℤ_[p]ˣ :=
    MonoidHom.mk' (fun η => η σ) fun _ _ => rfl
  exact ⟨σ, hσ, senOperator_twist _ σ i (map_zpow ev (character p) i) (by
    rw [← hσ] at hu
    exact hu)⟩

variable (p)

/-- `(x, y) ↦ (σ(x) + log χ(σ) σ(y), σ(y))`. -/
def unipotentAct (σ : Gal(PadicAlgCl p/ℚ_[p])) : (Fin 2 → ℂ_[p]) →+ (Fin 2 → ℂ_[p]) :=
  AddMonoidHom.mk'
    (fun x => ![σ • x 0 + cyclotomicCharacter.log p ℚ_[p] (PadicAlgCl p) σ • σ • x 1, σ • x 1])
    fun x y => by
      ext i
      fin_cases i
      · simp [add_add_add_comm]
      · simp

/-- The plane `ℂ_p²` with `σ(x, y) = (σ(x) + log χ(σ) σ(y), σ(y))`. -/
def unipotentRep : SemilinearRep Gal(PadicAlgCl p/ℚ_[p]) ℂ_[p] (Fin 2 → ℂ_[p]) where
  act :=
    { toFun := unipotentAct p
      map_one' := by
        have h := Sen.cyclotomicCharacter_log_pow p ℚ_[p] (PadicAlgCl p) 1 0
        rw [pow_zero, Nat.cast_zero, zero_mul] at h
        refine AddMonoidHom.ext fun x => funext fun i => ?_
        change unipotentAct p 1 x i = x i
        fin_cases i <;> simp [unipotentAct, h]
      map_mul' := fun σ τ => by
        refine AddMonoidHom.ext fun x => funext fun i => ?_
        change unipotentAct p (σ * τ) x i = unipotentAct p σ (unipotentAct p τ x) i
        fin_cases i
        · simp [unipotentAct, Sen.cyclotomicCharacter_log_mul, mul_smul, add_smul, smul_comm σ]
          abel
        · simp [unipotentAct, mul_smul] }
  finite := inferInstance
  act_smul σ b x := by
    refine funext fun i => ?_
    change unipotentAct p σ (b • x) i = (σ • b) • unipotentAct p σ x i
    fin_cases i
    · simp [unipotentAct, smul_mul', mul_add]
    · simp [unipotentAct, smul_mul']
  continuous_act := by
    have h (i : Fin 2) : Continuous fun q : Gal(PadicAlgCl p/ℚ_[p]) × (Fin 2 → ℂ_[p]) =>
        q.1 • q.2 i := continuous_fst.smul ((continuous_apply i).comp continuous_snd)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (h 0).add (((Sen.continuous_cyclotomicCharacter_log p ℚ_[p] (PadicAlgCl p)).comp
        continuous_fst).smul (h 1))
    · exact h 1

variable {p}

/-- The matrices of the plane above have entries in `ℚ_p`, and its standard basis is fixed by the
elements that act trivially on `K_∞`: it is a basis as in Proposition 3.16.
Catalogue: nt-def-sen-operator. -/
theorem unipotentRep_basis (σ : Gal(PadicAlgCl p/ℚ_[p])) :
    (∀ τ, σ • (unipotentRep p).cocycleMatrix (Pi.basisFun ℂ_[p] (Fin 2)) τ =
      (unipotentRep p).cocycleMatrix (Pi.basisFun ℂ_[p] (Fin 2)) τ) ∧
    (cyclotomicCharacter.log p ℚ_[p] (PadicAlgCl p) σ = 0 → ∀ j,
      (unipotentRep p).act σ (Pi.basisFun ℂ_[p] (Fin 2) j) = Pi.basisFun ℂ_[p] (Fin 2) j) := by
  refine ⟨fun τ => ?_, fun h j => funext fun i => ?_⟩
  · ext i j
    change σ • unipotentAct p τ (Pi.basisFun ℂ_[p] (Fin 2) j) i =
      unipotentAct p τ (Pi.basisFun ℂ_[p] (Fin 2) j) i
    fin_cases i <;> fin_cases j <;> simp [unipotentAct, smul_comm σ]
  · change unipotentAct p σ (Pi.basisFun ℂ_[p] (Fin 2) j) i = _
    fin_cases i <;> fin_cases j <;> simp [unipotentAct, h]

/-- On the plane above Sen's operator is nilpotent, but not `0`.
Catalogue: nt-def-sen-operator. -/
theorem senOperator_unipotentRep {σ : Gal(PadicAlgCl p/ℚ_[p])}
    (hσ : cyclotomicCharacter.log p ℚ_[p] (PadicAlgCl p) σ ≠ 0) :
    (unipotentRep p).senOperator p (Pi.basisFun ℂ_[p] (Fin 2)) σ = Matrix.toLin' !![0, 1; 0, 0] := by
  have hU : (unipotentRep p).cocycleMatrix (Pi.basisFun ℂ_[p] (Fin 2)) σ =
      1 + cyclotomicCharacter.log p ℚ_[p] (PadicAlgCl p) σ • !![0, 1; 0, 0] := by
    ext i j
    change unipotentAct p σ (Pi.basisFun ℂ_[p] (Fin 2) j) i = _
    fin_cases i <;> fin_cases j <;> simp [unipotentAct]
  have hpow (c : ℚ_[p]) (n : ℕ) : (1 + c • !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ_[p]) ^ n =
      1 + (n : ℚ_[p]) • c • !![0, 1; 0, 0] := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ_[p]) * !![0, 1; 0, 0] = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul]
      simp only [smul_mul_assoc, mul_smul_comm, h, smul_zero, add_zero]
      rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  rw [SemilinearRep.senOperator, hU, padicLogLim, Tendsto.limUnder_eq (tendsto_const_nhds.congr
    fun m => ?_), inv_smul_smul₀ hσ, Matrix.toLin_eq_toLin']
  rw [hpow, add_sub_cancel_left, inv_smul_smul₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero)]

end PadicComplex

end ComplementaryLemmas.SenOperator

namespace SenFiltration

variable {p : ℕ} [Fact p.Prime] {K Kbar F : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  [NormedField F] [IsUltrametricDist F] [NormedAlgebra ℚ_[p] F] [MulSemiringAction Gal(Kbar/K) F]
  [IsIsometricSMul Gal(Kbar/K) F] {d : ℕ}
  (U : groupCohomology.ContinuousCocycle₁ Gal(Kbar/K) (GL (Fin d) F))
  (Φ : Matrix (Fin d) (Fin d) F)

/-- (Characterisation (3.13)) `G_∞ = {σ | U_σ = 1, Φ log χ(σ) = 0}`. -/
theorem mem_limit_iff (σ : Gal(Kbar/K)) :
    σ ∈ limit p U Φ ↔
      (U σ : Matrix (Fin d) (Fin d) F) = 1 ∧ cyclotomicCharacter.log p K Kbar σ • Φ = 0 := by
  have hp : ‖(p : F)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have key : ∀ x : F, (∀ n : ℕ, 2 ≤ n → ‖x‖ ≤ ‖(p : F)‖ ^ n) ↔ x = 0 := by
    refine fun x => ⟨fun h => norm_eq_zero.1 (le_antisymm (ge_of_tendsto
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp) (eventually_atTop.2 ⟨2, h⟩))
      (norm_nonneg _)), ?_⟩
    rintro rfl n _
    rw [norm_zero]
    positivity
  have hmem : σ ∈ limit p U Φ ↔ ∀ n (hn : 2 ≤ n), σ ∈ level p U Φ n hn := by
    simp only [limit, Subgroup.mem_iInf]
  rw [hmem]
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
    · have := (key _).1 fun n hn => (h n hn i j).1
      rwa [Matrix.sub_apply, sub_eq_zero] at this
    · rw [Matrix.zero_apply]
      exact (key _).1 fun n hn => (h n hn i j).2
  · rintro ⟨h1, h2⟩ n hn i j
    exact ⟨(key _).2 (by rw [h1, sub_self, Matrix.zero_apply]) n hn,
      (key _).2 (by rw [h2, Matrix.zero_apply]) n hn⟩

/-- The filtration decreases: `G_{n+1} ⊆ G_n` (`n ≥ 2`). -/
theorem level_succ_subset (n : ℕ) (hn : 2 ≤ n) :
    level p U Φ (n + 1) (by omega) ≤ level p U Φ n hn := by
  have hp : ‖(p : F)‖ ≤ 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap']
    exact Padic.norm_p_lt_one.le
  exact fun _ h i j => ⟨(h i j).1.trans (pow_le_pow_of_le_one (norm_nonneg _) hp n.le_succ),
    (h i j).2.trans (pow_le_pow_of_le_one (norm_nonneg _) hp n.le_succ)⟩

end SenFiltration

namespace TateSenQuadruple

variable {p : ℕ} [Fact p.Prime] {G₀ Λ : Type*} [Group G₀] [TopologicalSpace G₀]
  [IsTopologicalGroup G₀] [CompactSpace G₀] [T2Space G₀] [TotallyDisconnectedSpace G₀]
  [CommRing Λ] [Algebra ℤ_[p] Λ] [MulSemiringAction G₀ Λ] [SMulCommClass G₀ ℤ_[p] Λ]
  (Q : TateSenQuadruple p G₀ Λ)

/-- `v(1) ≤ 0` in a nonzero ring, from `v(1) = v(1·1) ≥ 2v(1)`. -/
theorem v_one_nonpos [Nontrivial Λ] : Q.v 1 ≤ 0 := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((Q.v_eq_top_iff 1).not.2 one_ne_zero)
  have h := Q.v_mul 1 1
  rw [mul_one, ← hr, ← WithTop.coe_add, WithTop.coe_le_coe] at h
  rw [← hr, ← WithTop.coe_zero, WithTop.coe_le_coe]
  linarith

/-- `v(p^n x) = n v(p) + v(x)`. -/
theorem v_pow_mul (n : ℕ) (x : Λ) : Q.v ((p : Λ) ^ n * x) = n • Q.v p + Q.v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, Q.v_p_mul, ih, succ_nsmul]
    abel

/-- (TS1) with `H_1 = H_2 = H_0` forces `v(1) ≥ 0`, hence `v(1) = 0` in a nonzero ring. -/
theorem v_one_eq_zero_of_TS1 [Nontrivial Λ] (h : Q.TS1) : Q.v 1 = 0 := by
  refine le_antisymm Q.v_one_nonpos ?_
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((Q.v_eq_top_iff 1).not.2 one_ne_zero)
  rw [← hr, ← WithTop.coe_zero, WithTop.coe_le_coe]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨α, hα, hv, hs⟩ := h ε hε ⊤ ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) le_rfl
  have hsub : ∀ x : (⊤ : Subgroup Q.ker) ⧸ (⊤ : Subgroup Q.ker).subgroupOf ⊤,
      x = QuotientGroup.mk 1 := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Subgroup.mem_top _))
  rw [finsum_eq_single _ (QuotientGroup.mk 1) fun x hx => absurd (hsub x) hx,
    hα _ (Subgroup.mem_top _)] at hs
  rw [hs, ← hr, WithTop.coe_lt_coe] at hv
  linarith

/-- (Degenerate) every quadruple on the zero ring satisfies (TS1)–(TS3): the conditions are
consistent. -/
theorem isTateSen_of_subsingleton [Subsingleton Λ] : Q.IsTateSen := by
  have hv : ∀ x : Λ, Q.v x = ⊤ := fun x => (Q.v_eq_top_iff x).2 (Subsingleton.elim _ _)
  refine ⟨fun C₁ _ H₁ H₂ _ _ => ⟨0, fun _ _ => Subsingleton.elim _ _,
    by rw [hv]; exact WithTop.coe_lt_top _, Subsingleton.elim _ _⟩, ?_⟩
  let N : Q.NormalizedTraces :=
    { C₂ := 1
      C₂_pos := one_pos
      n₀ := fun _ => 0
      level := fun _ _ => ⊤
      trace := fun _ _ x => x
      level_le := fun _ _ _ _ x _ _ _ => Subsingleton.elim _ _
      level_mono := fun _ _ _ _ _ _ _ => le_rfl
      level_eq := fun _ _ _ _ _ _ _ => ⟨fun h => ⟨h, fun _ _ => Subsingleton.elim _ _⟩,
        fun _ => Algebra.mem_top⟩
      trace_eq := fun _ _ _ _ _ _ _ _ => rfl
      smul_mem_level := fun _ _ _ _ _ _ _ => Algebra.mem_top
      smul_trace := fun _ _ _ _ _ _ _ => rfl
      trace_mem := fun _ _ _ _ _ _ => Algebra.mem_top
      trace_add := fun _ _ _ _ _ _ _ _ => rfl
      trace_mul := fun _ _ _ _ _ _ _ _ => rfl
      trace_of_mem := fun _ _ _ _ _ _ => rfl
      v_trace := fun _ _ _ _ _ _ => by simp only [hv, top_add, le_refl]
      tendsto_trace := fun _ _ _ _ _ => ⟨0, fun _ _ => by rw [hv]; exact le_top⟩ }
  refine ⟨N, 0, fun _ _ => ⟨0, le_rfl, fun _ _ _ _ _ => ⟨fun _ _ => ⟨0, ⟨0,
    fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _,
    by simp only [hv, top_add, le_refl]⟩, fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩

variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T] (ρ : Representation ℤ_[p] G₀ T)

omit [TopologicalSpace G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [T2Space G₀]
  [TotallyDisconnectedSpace G₀] in
/-- `G_0` acts semilinearly on `Λ̃ ⊗ T`: `g(a x) = g(a) g(x)`. -/
theorem tprod_smul (g : G₀) (a : Λ) (x : Λ ⊗[ℤ_[p]] T) :
    (Representation.ofDistribMulAction ℤ_[p] G₀ Λ).tprod ρ g (a • x) =
      (g • a) • (Representation.ofDistribMulAction ℤ_[p] G₀ Λ).tprod ρ g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul b t => simp only [TensorProduct.smul_tmul', smul_eq_mul, Representation.tprod_apply,
      TensorProduct.map_tmul, Representation.ofDistribMulAction_apply_apply, smul_mul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

variable [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T] {N : Q.NormalizedTraces} {ρ}
  {G : Subgroup G₀} {n : ℕ} {C₃ : ℝ} (D : Q.DescendedLattice N ρ G n C₃)

/-- The basis vectors lie in `D_{H,n}(T)`. -/
theorem DescendedLattice.basis_mem_carrier (i : Fin (finrank ℤ_[p] T)) :
    D.basis i ∈ D.carrier := fun j => by
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

/-- `D_{H,n}(T)` is fixed by `H = G ∩ H_0` (for `G` open, `n ≥ n(H)`). -/
theorem DescendedLattice.act_eq_of_mem_carrier
    (hH : IsOpen ((G.subgroupOf Q.ker : Subgroup Q.ker) : Set Q.ker))
    (hn : N.n₀ (G.subgroupOf Q.ker) ≤ n) {h : Q.ker}
    (hh : h ∈ G.subgroupOf Q.ker) {x : Λ ⊗[ℤ_[p]] T} (hx : x ∈ D.carrier) :
    (Representation.ofDistribMulAction ℤ_[p] G₀ Λ).tprod ρ h x = x := by
  rw [← D.basis.sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tprod_smul ρ, D.fixed h i hh, N.level_le _ n hH hn (hx i) h hh]

end TateSenQuadruple

namespace TateSenQuadruple

/-- `ℤ_[p]ˣ` is totally disconnected: `Units.val` is a continuous injection into
`ℤ_[p]`. -/
instance totallyDisconnectedSpace_padicIntUnits (p : ℕ) [Fact p.Prime] :
    TotallyDisconnectedSpace ℤ_[p]ˣ :=
  (totallyDisconnectedSpace_iff _).2 (isTotallyDisconnected_of_image
    Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _))

/-- The trivial action of `ℤ_[p]ˣ` on the zero ring. -/
instance mulSemiringActionPUnit (p : ℕ) [Fact p.Prime] : MulSemiringAction ℤ_[p]ˣ PUnit.{1} :=
  { PUnit.distribMulAction, PUnit.mulDistribMulAction with }

/-- (Degenerate) `(ℤ_2^×, id, 0, v ≡ +∞)`: `G_0 = ℤ_2^×`, `χ` the identity (open image), `Λ̃` the
zero ring. -/
def punitTwo : TateSenQuadruple 2 ℤ_[2]ˣ PUnit.{1} where
  χ := ContinuousMonoidHom.id _
  isOpen_range := by
    rw [show Set.range (ContinuousMonoidHom.id ℤ_[2]ˣ) = Set.univ from
      Set.range_eq_univ.2 fun x => ⟨x, rfl⟩]
    exact isOpen_univ
  v := fun _ => ⊤
  v_eq_top_iff := fun _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
  v_mul := fun _ _ => le_top
  v_add := fun _ _ => le_top
  v_p_pos := WithTop.coe_lt_top 0
  v_p_mul := fun _ => (top_add _).symm
  complete := fun _ _ => ⟨PUnit.unit, fun _ => ⟨0, fun _ _ => le_top⟩⟩
  v_smul := fun _ _ => rfl
  continuous_orbit := fun _ _ => Filter.univ_mem' fun _ => (le_top : _ ≤ (⊤ : WithTop ℝ))

/-- (Degenerate) normalised traces on `punitTwo`: `Λ_{H,n} = Λ̃ = 0`, `R_{H,n} = id`. -/
def normalizedTracesPUnitTwo : punitTwo.NormalizedTraces where
  C₂ := 1
  C₂_pos := one_pos
  n₀ := fun _ => 0
  level := fun _ _ => ⊤
  trace := fun _ _ x => x
  level_le := fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
  level_mono := fun _ _ _ _ _ _ _ => le_rfl
  level_eq := fun _ _ _ _ _ _ _ => ⟨fun h => ⟨h, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ => Algebra.mem_top⟩
  trace_eq := fun _ _ _ _ _ _ _ _ => rfl
  smul_mem_level := fun _ _ _ _ _ _ _ => Algebra.mem_top
  smul_trace := fun _ _ _ _ _ _ _ => rfl
  trace_mem := fun _ _ _ _ _ _ => Algebra.mem_top
  trace_add := fun _ _ _ _ _ _ _ _ => rfl
  trace_mul := fun _ _ _ _ _ _ _ _ => rfl
  trace_of_mem := fun _ _ _ _ _ _ => rfl
  v_trace := fun _ _ _ _ _ _ => le_top
  tendsto_trace := fun _ _ _ _ _ => ⟨0, fun _ _ => (le_top : _ ≤ (⊤ : WithTop ℝ))⟩

/-- The zero `ℤ_2`-module has rank `0`. -/
instance isEmpty_fin_finrank_punit : IsEmpty (Fin (finrank ℤ_[2] PUnit.{1})) := by
  rw [finrank_zero_of_subsingleton]; infer_instance

/-- (Degenerate) `D_{H,n}(0) = 0` on `punitTwo`: `T = 0` (the empty basis), `G = G_0`, `n = 0`,
`C_3 = 0`. -/
def descendedLatticePUnitTwo : punitTwo.DescendedLattice normalizedTracesPUnitTwo
    (1 : Representation ℤ_[2] ℤ_[2]ˣ PUnit.{1}) ⊤ 0 0 where
  basis := Basis.empty _
  fixed := fun _ i => isEmptyElim i
  mem_level := fun _ i => isEmptyElim i
  v_sub_one := fun _ i => isEmptyElim i

end TateSenQuadruple

namespace Representation

variable (p : ℕ) [Fact p.Prime] {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  (C : Type*) [Field C] [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C]
  [SMulCommClass Gal(Kbar/K) ℚ_[p] C]

/-- The `ℚ_p`-linear isomorphism `C ⊗ (ℚ_p ⊗ ℚ_p) ≅ C`, `c ⊗ a ⊗ b ↦ ab c`. -/
def tensorUnitEquiv : C ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) ≃ₗ[ℚ_[p]] C :=
  (_root_.TensorProduct.congr (LinearEquiv.refl ℚ_[p] C)
    (_root_.TensorProduct.lid ℚ_[p] ℚ_[p])).trans (_root_.TensorProduct.rid ℚ_[p] C)

theorem tensorUnitEquiv_tmul (c : C) (a b : ℚ_[p]) :
    tensorUnitEquiv p C (c ⊗ₜ (a ⊗ₜ b)) = (a * b) • c := by
  simp [tensorUnitEquiv]

theorem tensorUnitEquiv_symm_apply (c : C) :
    (tensorUnitEquiv p C).symm c = c ⊗ₜ ((1 : ℚ_[p]) ⊗ₜ (1 : ℚ_[p])) := by
  simp [tensorUnitEquiv]

variable {p}

theorem ofPadicCharacter_apply (η : Gal(Kbar/K) →* ℤ_[p]ˣ) (g : Gal(Kbar/K)) (v : ℚ_[p]) :
    ofPadicCharacter η g v = ((η g : ℤ_[p]) : ℚ_[p]) • v := rfl

theorem cyclotomic_zpow_mul_neg (j : ℤ) (g : Gal(Kbar/K)) :
    (((cyclotomicCharacter.galHom p K Kbar ^ j) g : ℤ_[p]) : ℚ_[p]) *
      (((cyclotomicCharacter.galHom p K Kbar ^ (-j)) g : ℤ_[p]) : ℚ_[p]) = 1 := by
  rw [← PadicInt.coe_mul, ← Units.val_mul, ← MonoidHom.mul_apply, ← zpow_add, add_neg_cancel,
    zpow_zero, MonoidHom.one_apply, Units.val_one, PadicInt.coe_one]

/-- `1 ⊗ 1 ⊗ 1 ∈ gr^{-j} D_HT(ℚ_p(j)) = (C(-j) ⊗ ℚ_p(j))^{G_K}`. -/
theorem one_tmul_mem_hodgeTateGraded (j : ℤ) :
    (1 : C) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) ∈
      (ofPadicCharacter (cyclotomicCharacter.galHom p K Kbar ^ j)).hodgeTateGraded C (-j) := by
  intro g
  simp only [tprod_apply, TensorProduct.map_tmul, ofDistribMulAction_apply_apply, smul_one,
    ofPadicCharacter_apply, smul_eq_mul, mul_one]
  congr 1
  rw [← mul_one (((cyclotomicCharacter.galHom p K Kbar ^ j) g : ℤ_[p]) : ℚ_[p]), ← smul_eq_mul,
    TensorProduct.smul_tmul, smul_eq_mul, cyclotomic_zpow_mul_neg]

/-- `gr^{-j} D_HT(ℚ_p(j)) ≠ 0`: `ℚ_p(j)` has a Hodge–Tate weight in degree `-j` of the grading. -/
theorem hodgeTateGraded_ofPadicCharacter_ne_bot (j : ℤ) :
    (ofPadicCharacter (cyclotomicCharacter.galHom p K Kbar ^ j)).hodgeTateGraded C (-j) ≠ ⊥ := by
  intro h
  have h0 := (Submodule.mem_bot _).1 (h ▸ one_tmul_mem_hodgeTateGraded C j)
  have := congrArg (tensorUnitEquiv p C) h0
  rw [tensorUnitEquiv_tmul, map_zero, mul_one, one_smul] at this
  exact one_ne_zero this

/-- (Characterisation) `h_j(ℚ_p(j)) = 1`: `(C(-j) ⊗ ℚ_p(j))^{G_K} = C^{G_K}·(1 ⊗ 1 ⊗ 1)`. -/
theorem hodgeTateNumber_ofPadicCharacter (j : ℤ) :
    (ofPadicCharacter (cyclotomicCharacter.galHom p K Kbar ^ j)).hodgeTateNumber C j = 1 := by
  set ρ := ofPadicCharacter (cyclotomicCharacter.galHom p K Kbar ^ j)
  set M := ρ.hodgeTateGraded C (-j)
  let S := FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)
  let x₀ : M := ⟨_, one_tmul_mem_hodgeTateGraded C j⟩
  have he : ∀ (g : Gal(Kbar/K)) y, tensorUnitEquiv p C
      ((ofDistribMulAction ℚ_[p] Gal(Kbar/K) C).tprod
        (ρ.tprod (ofPadicCharacter (cyclotomicCharacter.galHom p K Kbar ^ (-j)))) g y) =
      g • tensorUnitEquiv p C y := by
    intro g y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add y z hy hz => simp only [map_add, smul_add, hy, hz]
    | tmul c z =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, smul_add, hy, hz]
      | tmul a b =>
        simp only [tprod_apply, TensorProduct.map_tmul, ofDistribMulAction_apply_apply, ρ,
          ofPadicCharacter_apply, smul_eq_mul, tensorUnitEquiv_tmul]
        rw [smul_comm g (a * b) c, mul_mul_mul_comm, cyclotomic_zpow_mul_neg, one_mul]
  have hsmul : ∀ s : S, ((s • x₀ : M) : C ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p])) =
      (s : C) ⊗ₜ ((1 : ℚ_[p]) ⊗ₜ (1 : ℚ_[p])) := fun s => by
    rw [Submodule.coe_smul, Subalgebra.smul_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hbij : Function.Bijective (LinearMap.toSpanSingleton S M x₀) := by
    constructor
    · intro s t hst
      have := congrArg (fun y : M => tensorUnitEquiv p C (y : C ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p])))
        hst
      simp only [LinearMap.toSpanSingleton_apply, hsmul, tensorUnitEquiv_tmul, mul_one,
        one_smul] at this
      exact Subtype.ext this
    · rintro ⟨y, hy⟩
      refine ⟨⟨tensorUnitEquiv p C y,
        (fun g => by rw [← he, hy g] : ∀ g : Gal(Kbar/K), g • tensorUnitEquiv p C y = _)⟩,
        Subtype.ext ?_⟩
      rw [LinearMap.toSpanSingleton_apply, hsmul]
      exact (tensorUnitEquiv_symm_apply p C _).symm.trans ((tensorUnitEquiv p C).symm_apply_apply y)
  exact (LinearEquiv.ofBijective _ hbij).finrank_eq.symm.trans (Module.finrank_self S)

/-- (Degenerate) the zero representation has all Hodge–Tate numbers `0`. -/
theorem hodgeTateNumber_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [Subsingleton V] (ρ : Representation ℚ_[p] Gal(Kbar/K) V) (i : ℤ) :
    ρ.hodgeTateNumber C i = 0 :=
  Module.finrank_zero_of_subsingleton

/-- The inclusion `ℚ_p(j) → C`, `a ↦ a`, lies in `gr^j D*_HT(ℚ_p(j))`. -/
theorem algebraLinearMap_mem_dualHodgeTateGraded (j : ℤ) :
    Algebra.linearMap ℚ_[p] C ∈
      (ofPadicCharacter (cyclotomicCharacter.galHom p K Kbar ^ j)).dualHodgeTateGraded C j := by
  intro g v
  rw [ofPadicCharacter_apply, LinearMap.map_smul]
  congr 1
  rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, smul_comm g v (1 : C), smul_one]

/-- (Degenerate) for the zero representation every `gr^i D*_HT` is everything (`= 0`). -/
theorem dualHodgeTateGraded_eq_top_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [Subsingleton V] (ρ : Representation ℚ_[p] Gal(Kbar/K) V) (i : ℤ) :
    ρ.dualHodgeTateGraded C i = ⊤ :=
  eq_top_iff.2 fun f _ => by
    rw [show f = 0 from LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero,
      LinearMap.zero_apply]]
    exact zero_mem _

end Representation
