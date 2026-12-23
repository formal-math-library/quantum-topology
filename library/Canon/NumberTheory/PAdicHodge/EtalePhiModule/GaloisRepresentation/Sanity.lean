import Canon.NumberTheory.PAdicHodge.EtalePhiModule.GaloisRepresentation
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

open TensorProduct

noncomputable section

namespace BTilde

/-- Over `F = 𝔽_p`, the `p`-adic completion of the prime field `ℚ` inside
`B̃ = Frac W(𝔽_p) ≅ ℚ_p` is all of `B̃`: `ℤ` is `p`-adically dense in `W(𝔽_p) ≅ ℤ_p`. -/
theorem completion_bot_eq_top_zmod (p : ℕ) [Fact p.Prime] :
    completion p (⊥ : Subfield (BTilde p (ZMod p))) = ⊤ := by
  have hW : ∀ w : WittVector p (ZMod p), w ∈ completionIntegers p (⊥ : Subfield (BTilde p (ZMod p)))
      := by
    intro w
    rw [completionIntegers, Subring.mem_adicClosure]
    intro n
    refine ⟨((PadicInt.appr (WittVector.equiv p w) n : ℕ) : WittVector p (ZMod p)), ?_, ?_⟩
    · rw [Subring.mem_comap, map_natCast]
      exact natCast_mem _ _
    · rw [Ideal.span_singleton_pow]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec n (WittVector.equiv p w))
      refine Ideal.mem_span_singleton'.mpr ⟨(WittVector.equiv p).symm c, ?_⟩
      apply (WittVector.equiv p).injective
      simp only [map_mul, map_sub, map_pow, map_natCast, RingEquiv.apply_symm_apply]
      exact hc
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (WittVector p (ZMod p)) x
  exact div_mem (Subfield.subset_closure ⟨a, hW a, rfl⟩) (Subfield.subset_closure ⟨s, hW s, rfl⟩)

/-- Characterisation: `Ê` contains every `p`-adic limit in `W(F)` of elements of `E ∩ W(F)`. -/
theorem algebraMap_mem_completion_of_limit (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] (E : Subfield (BTilde p F)) (x : WittVector p F)
    (hx : ∀ n : ℕ, ∃ y : WittVector p F, algebraMap _ (BTilde p F) y ∈ E ∧
      x - y ∈ Ideal.span {(p : WittVector p F) ^ n}) :
    algebraMap _ (BTilde p F) x ∈ completion p E := by
  refine Subfield.subset_closure ⟨x, (Subring.mem_adicClosure _ _ _).mpr fun n => ?_, rfl⟩
  obtain ⟨y, hy, h⟩ := hx n
  exact ⟨y, hy, by rwa [Ideal.span_singleton_pow]⟩

/-- Characterisation: `E ⊆ Ê` for `F` perfect (so `B̃ = W(F)[1/p]`, `W(F)` being a DVR). -/
theorem le_completion (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    [PerfectRing F p] (E : Subfield (BTilde p F)) : E ≤ completion p E := by
  intro x hx
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (WittVector p F) x
  obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' s (nonZeroDivisors.ne_zero hs)
  set φ := algebraMap (WittVector p F) (BTilde p F)
  have hs' : φ ((p : WittVector p F) ^ m * u) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors φ (IsFractionRing.injective _ _) hs
  have hpm : φ ((p : WittVector p F) ^ m) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hs')
  have hu : φ (u : WittVector p F) ≠ 0 :=
    (u.isUnit.map φ).ne_zero
  have key : φ a / φ ((p : WittVector p F) ^ m * u) =
      φ (a * ↑u⁻¹) / φ ((p : WittVector p F) ^ m) := by
    rw [map_mul, map_mul, map_units_inv]
    field_simp
  have hmem : ∀ w, φ w ∈ E → φ w ∈ completion p E := fun w hw =>
    Subfield.subset_closure ⟨w, (Subring.mem_adicClosure _ _ _).mpr fun n =>
      ⟨w, hw, by rw [sub_self]; exact zero_mem _⟩, rfl⟩
  have hp : φ ((p : WittVector p F) ^ m) ∈ E := by
    rw [map_pow, map_natCast]; exact pow_mem (natCast_mem _ _) _
  rw [key] at hx ⊢
  have hw : φ (a * ↑u⁻¹) ∈ E := by
    have := mul_mem hx hp
    rwa [div_mul_cancel₀ _ hpm] at this
  exact div_mem (hmem _ hw) (hmem _ hp)

end BTilde

namespace Representation

variable (p : ℕ) [Fact p.Prime] (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
  {R : Type*} [CommRing R] {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  (B : Type*) [AddCommGroup B] [Module R B] [Module Λ B] [IsScalarTower Λ R B]
  [DistribMulAction Gal(Kbar/K) B] [SMulCommClass Gal(Kbar/K) Λ B]
  [SMulCommClass (IntermediateField.cyclotomicZpGal p K Kbar) R B]

/-- Characterisation (trivial representation): `λ ⊗ 1 ∈ D(Λ)` exactly when `λ ∈ B^{H_K}`, so
`D(𝟙) = B^{H_K}`: invariants under `H_K = Gal(K̄/K^∞)`, neither `G_K` nor `H_K' = ker χ`. -/
theorem tmul_one_mem_cyclotomicPhiModule_trivial_iff (b : B) :
    b ⊗ₜ[Λ] (1 : Λ) ∈
        cyclotomicPhiModule p K Kbar (R := R) B (Representation.trivial Λ Gal(Kbar/K) Λ) ↔
      ∀ h ∈ IntermediateField.cyclotomicZpGal p K Kbar, h • b = b := by
  simp only [cyclotomicPhiModule, phiModule, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, tprod_apply, map_tmul,
    ofDistribMulAction_apply_apply, MonoidHom.coe_comp, Function.comp_apply, trivial_apply]
  constructor
  · intro h g hg
    have := congrArg (_root_.TensorProduct.rid Λ B) (h ⟨g, hg⟩)
    simp only [_root_.TensorProduct.rid_tmul, one_smul] at this
    exact this
  · intro h g
    exact congrArg (· ⊗ₜ[Λ] (1 : Λ)) (h g g.2)

/-- Functoriality: `D(id_V) = id_{D(V)}`. -/
theorem cyclotomicPhiModuleMap_id {V : Type*} [AddCommGroup V] [Module Λ V]
    (ρ : Representation Λ Gal(Kbar/K) V) :
    cyclotomicPhiModuleMap p K Kbar (R := R) B ρ (IntertwiningMap.id ρ) = LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp [cyclotomicPhiModuleMap]

end Representation

namespace LinearMap

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- Agreement: in the standard basis of `R^n`, the matrix of the φ-module `M_A`
(`ϕ(v) = A σ(v)`) is `A` itself, not its transpose. -/
theorem toMatrixₛₗ_ofMatrix (σ : R →+* R) (A : Matrix n n R) :
    toMatrixₛₗ (Pi.basisFun R n) (PhiModule.ofMatrix σ A) = A := by
  ext i j
  rw [toMatrixₛₗ_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  simp only [PhiModule.ofMatrix, LinearMap.coe_mk, AddHom.coe_mk]
  have hs : (fun k : n => σ ((Pi.single j 1 : n → R) k)) = Pi.single j 1 := by
    ext k; by_cases h : k = j <;> simp [h]
  rw [hs, Matrix.mulVec_single_one]
  rfl

/-- Agreement: for `σ = id`, the matrix is Mathlib's `LinearMap.toMatrix b b`. -/
theorem toMatrixₛₗ_eq_toMatrix {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis n R M) (f : M →ₗ[R] M) : toMatrixₛₗ b f = LinearMap.toMatrix b b f := by
  ext i j
  rw [toMatrixₛₗ_apply, LinearMap.toMatrix_apply]

/-- The source's formula: the semilinear map with matrix `A` sends `e_j` to `Σ_i a_ij e_i`. -/
theorem toMatrixₛₗ_symm_apply_basis {σ : R →+* R} {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis n R M) (A : Matrix n n R) (j : n) :
    (toMatrixₛₗ (σ := σ) b).symm A (b j) = ∑ i, A i j • b i := by
  rw [← b.sum_repr ((toMatrixₛₗ (σ := σ) b).symm A (b j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← toMatrixₛₗ_apply, Equiv.apply_symm_apply]

end LinearMap

