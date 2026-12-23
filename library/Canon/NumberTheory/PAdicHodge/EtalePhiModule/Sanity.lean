import Canon.NumberTheory.PAdicHodge.EtalePhiModule
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Domain

open Matrix TensorProduct PhiModule

noncomputable section

namespace EtalePhiSanity

/-- A Cohen ring `O_E` with a Frobenius lift `ϕ` is a φ-module over itself
(`ϕ.toSemilinearMap`), and modulo `p` its semilinearity is twisted by `λ ↦ λ ^ p`. -/
theorem frobeniusLift_toSemilinearMap_smul (p : ℕ) {O E : Type*} [CommRing O] [Field E]
    [Algebra O E] (φ : O →+* O) (hφ : φ.IsFrobeniusLift p E) (r x : O) :
    algebraMap O E (φ.toSemilinearMap (r • x)) =
      algebraMap O E r ^ p * algebraMap O E (φ.toSemilinearMap x) := by
  rw [LinearMap.map_smulₛₗ, smul_eq_mul, map_mul, hφ r]

/-- Test (`A = 1` over `E`): `M_1 = E^n` with `ϕ` the coordinatewise absolute Frobenius. -/
theorem ofMatrix_one_frobenius (p : ℕ) [Fact p.Prime] {E : Type*} [Field E] [CharP E p]
    {n : Type*} [Fintype n] [DecidableEq n] (v : n → E) :
    ofMatrix (frobenius E p) (1 : Matrix n n E) v = fun i => v i ^ p := by
  simp [ofMatrix, frobenius_def]

/-- `ϕ(e_j) = Σ_i a_ij e_i`: the Frobenius of `M_A` sends `e_j` to the `j`-th column of `A`. -/
theorem ofMatrix_single {R : Type*} [CommRing R] (σ : R →+* R) {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (j : n) :
    ofMatrix σ A (Pi.single j 1) = fun i => A i j := by
  have h : (fun i : n => σ ((Pi.single j 1 : n → R) i)) = Pi.single j 1 := by
    ext i; by_cases hi : i = j <;> simp [hi]
  show A *ᵥ (fun i : n => σ ((Pi.single j 1 : n → R) i)) = _
  rw [h, mulVec_single_one]; ext i; rfl

section Fixed

variable {R : Type*} [CommRing R] {σ : R →+* R} {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  (hΛ : ∀ c : Λ, σ (algebraMap Λ R c) = algebraMap Λ R c)
  {B : Type*} [AddCommGroup B] [Module R B] [Module Λ B] [IsScalarTower Λ R B] (σB : B →ₛₗ[σ] B)

/-- Test (`A = 1`, lower bound): `b ⊗ e_j ∈ V(M_1)` for `σ_B(b) = b`, so `V(M_1)` contains
`(B^{ϕ=1})^n` (`= 𝔽_p^n` for `B = E^s`, with trivial action). -/
theorem tmul_single_mem_fixedPoints_one {n : Type*} [Fintype n] [DecidableEq n] (b : B)
    (hb : σB b = b) (j : n) :
    b ⊗ₜ[R] (Pi.single j (1 : R)) ∈ fixedPoints hΛ σB (ofMatrix σ (1 : Matrix n n R)) := by
  change TensorProduct.map σB (ofMatrix σ 1) (b ⊗ₜ Pi.single j 1) = b ⊗ₜ Pi.single j 1
  rw [TensorProduct.map_tmul, hb, ofMatrix_single]
  congr 1; ext i; simp [Pi.single_apply, Matrix.one_apply]

/-- Test (`A = 1`, upper bound): `Σ_j b_j ⊗ e_j ∈ V(M_1)` iff `σ_B(b_j) = b_j` for every `j`, so
`V(M_1) = (B^{ϕ=1})^n` under `B ⊗_R R^n ≅ B^n` (`= 𝔽_p^n` for `B = E^s`). -/
theorem sum_tmul_single_mem_fixedPoints_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → B) :
    ∑ j, b j ⊗ₜ[R] (Pi.single j (1 : R)) ∈ fixedPoints hΛ σB (ofMatrix σ (1 : Matrix n n R)) ↔
      ∀ j, σB (b j) = b j := by
  have h1 : ∀ j : n, ofMatrix σ (1 : Matrix n n R) (Pi.single j 1) = Pi.single j 1 := fun j => by
    rw [ofMatrix_single]; ext i; simp [Pi.single_apply, Matrix.one_apply]
  have key : ∀ c : n → B, ∑ j, c j ⊗ₜ[R] (Pi.single j (1 : R)) =
      (piScalarRight R R B n).symm c := fun c => by
    conv_rhs => rw [← Finset.univ_sum_single c]
    simp only [map_sum, piScalarRight_symm_single]
  change TensorProduct.map σB (ofMatrix σ 1) (∑ j, b j ⊗ₜ Pi.single j 1) =
    ∑ j, b j ⊗ₜ Pi.single j 1 ↔ _
  simp only [map_sum, TensorProduct.map_tmul, h1]
  rw [key (fun j => σB (b j)), key, (piScalarRight R R B n).symm.injective.eq_iff, funext_iff]

/-- `V` of the unit φ-module `(R, σ)` is `B^{σ_B = 1}`: `b ⊗ 1 ∈ V(R)` iff `σ_B(b) = b`. -/
theorem tmul_one_mem_fixedPoints_iff (b : B) :
    b ⊗ₜ[R] (1 : R) ∈ fixedPoints hΛ σB σ.toSemilinearMap ↔ σB b = b := by
  change TensorProduct.map σB σ.toSemilinearMap (b ⊗ₜ (1 : R)) = b ⊗ₜ 1 ↔ _
  rw [TensorProduct.map_tmul, RingHom.coe_toSemilinearMap, map_one]
  exact ⟨fun h => by simpa using congrArg (TensorProduct.rid R B) h, fun h => by rw [h]⟩

/-- `G` acts on `V(R) ⊆ B ⊗ R` through `B`: `g(b ⊗ 1) = g(b) ⊗ 1`. -/
theorem fixedPointsRep_tmul_one {G : Type*} [Monoid G] [DistribMulAction G B]
    [SMulCommClass G R B] (hG : ∀ (g : G) (b : B), σB (g • b) = g • σB b) (g : G) (b : B)
    (hb : b ⊗ₜ[R] (1 : R) ∈ fixedPoints hΛ σB σ.toSemilinearMap) :
    (fixedPointsRep hΛ σB σ.toSemilinearMap hG g ⟨b ⊗ₜ 1, hb⟩ : B ⊗[R] R) = (g • b) ⊗ₜ 1 :=
  rfl

variable {G : Type*} [Monoid G] [DistribMulAction G B] [SMulCommClass G R B]
  [SMulCommClass G Λ B]

/-- `M` of the trivial representation `Λ` is `B^G`: `b ⊗ 1 ∈ M(Λ)` iff `b` is `G`-fixed. -/
theorem tmul_one_mem_phiModule_trivial_iff (b : B) :
    b ⊗ₜ[Λ] (1 : Λ) ∈ (Representation.trivial Λ G Λ).phiModule (R := R) B ↔
      ∀ g : G, g • b = b := by
  show (∀ g : G, ((Representation.ofDistribMulAction Λ G B).tprod
    (Representation.trivial Λ G Λ)) g (b ⊗ₜ 1) = b ⊗ₜ 1) ↔ _
  simp only [Representation.tprod_apply, TensorProduct.map_tmul,
    Representation.ofDistribMulAction_apply_apply, Representation.trivial_apply]
  exact forall_congr' fun g =>
    ⟨fun h => by simpa using congrArg (TensorProduct.rid Λ B) h, fun h => by rw [h]⟩

/-- The Frobenius of `M(Λ)` acts through `σ_B`: `ϕ(b ⊗ 1) = σ_B(b) ⊗ 1`. -/
theorem phiModuleFrobenius_tmul_one (hG : ∀ (g : G) (b : B), σB (g • b) = g • σB b) (b : B)
    (hb : b ⊗ₜ[Λ] (1 : Λ) ∈ (Representation.trivial Λ G Λ).phiModule (R := R) B) :
    ((Representation.trivial Λ G Λ).phiModuleFrobenius B hΛ σB hG ⟨b ⊗ₜ 1, hb⟩ :
      B ⊗[Λ] Λ) = σB b ⊗ₜ 1 :=
  rfl

end Fixed

section Dual

variable {R : Type*} [CommRing R] (σ : R →+* R) {n : Type*} [Fintype n] [DecidableEq n]

/-- The dual Frobenius is compatible with the evaluation pairing: `ϕ^∨(f)(ϕ(v)) = σ(f(v))`. -/
theorem dualOfMatrix_apply_ofMatrix (A : GL n R) (f : Module.Dual R (n → R)) (v : n → R) :
    dualOfMatrix σ A f (ofMatrix σ (A : Matrix n n R) v) = σ (f v) := by
  have hv : f v = ∑ j, v j * f (Pi.single j 1) := by
    conv_lhs => rw [← (Pi.basisFun R n).sum_repr v]
    simp [map_sum]
  simp [dualOfMatrix, ofMatrix, mulVec_mulVec, hv, map_sum, mul_comm]

/-- On the columns of `A`: `ϕ^∨(f)(A e_j) = σ(f(e_j))`. -/
theorem dualOfMatrix_apply_col (A : GL n R) (f : Module.Dual R (n → R)) (j : n) :
    dualOfMatrix σ A f (fun i => (A : Matrix n n R) i j) = σ (f (Pi.single j 1)) := by
  rw [← ofMatrix_single σ (A : Matrix n n R) j, dualOfMatrix_apply_ofMatrix]

/-- For `A = 1` the dual Frobenius is coordinatewise `σ` in the dual basis:
`ϕ^∨(f) = Σ_j σ(f(e_j)) e_j^*`. -/
theorem dualOfMatrix_one (f : Module.Dual R (n → R)) :
    dualOfMatrix σ 1 f = ∑ j, σ (f (Pi.single j 1)) • (LinearMap.proj j : (n → R) →ₗ[R] R) := by
  simp only [dualOfMatrix, inv_one, Units.val_one, mulVecLin_one, LinearMap.comp_id,
    LinearMap.coe_mk, AddHom.coe_mk]

end Dual

section Unramified

variable {p : ℕ} {O E Es L : Type*} [CommRing O] [Field E] [Field Es] [Field L] [Algebra O E]
  [Algebra E Es] [Algebra O L] (U : UnramifiedCohenLifts p O E Es L)

/-- Every `O_F`, `F/E` finite separable, lies in `𝔼^ur`. -/
theorem ring_le_maxUnramified (F : IntermediateField E Es) [FiniteDimensional E F]
    [Algebra.IsSeparable E F] {x : L} (hx : x ∈ U.ring F) : x ∈ U.maxUnramified :=
  Subfield.subset_closure <| Set.mem_iUnion.2 ⟨F, Set.mem_iUnion.2 ⟨inferInstance,
    Set.mem_iUnion.2 ⟨inferInstance, hx⟩⟩⟩

/-- `𝔼^ur` contains the fields `𝔼_F = O_F[1/p]`, not only the rings `O_F`. -/
theorem inv_mem_maxUnramified (F : IntermediateField E Es) [FiniteDimensional E F]
    [Algebra.IsSeparable E F] {x : L} (hx : x ∈ U.ring F) : x⁻¹ ∈ U.maxUnramified :=
  inv_mem (ring_le_maxUnramified U F hx)

/-- The lifts grow with `F`: `F ⊆ F'` gives `O_F ⊆ O_F'` (so the union is directed). -/
theorem ring_mono {F F' : IntermediateField E Es} (h : F ≤ F') : U.ring F ≤ U.ring F' :=
  U.monotone h

/-- `𝔼^ur` is the least subfield of `L` containing every `O_F`, `F/E` finite separable. -/
theorem maxUnramified_le (S : Subfield L)
    (hS : ∀ (F : IntermediateField E Es) [FiniteDimensional E F] [Algebra.IsSeparable E F],
      (U.ring F : Set L) ⊆ S) :
    U.maxUnramified ≤ S := by
  refine Subfield.closure_le.2 ?_
  simp only [Set.iUnion_subset_iff]
  intro F _ _
  exact hS F

end Unramified

section UnramifiedF3

local notation "𝕎" => WittVector 3

/-- `3` is prime. -/
local instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The separable closure `E^s = F̄_3` of `E = F_3`. -/
abbrev Es3 : Type := AlgebraicClosure (ZMod 3)

/-- The ambient field `L = Frac W(F̄_3)`. -/
abbrev L3 : Type := FractionRing (𝕎 Es3)

/-- Transport of the Cohen ring property along a ring isomorphism `O ≃ O'`, the reduction of
`O'` being that of `O` composed with the inverse. -/
theorem isCohenRing_of_ringEquiv {O O' E : Type*} [CommRing O] [CommRing O'] [Field E]
    [Algebra O E] (e : O ≃+* O') (h : IsCohenRing 3 O E) :
    letI := ((algebraMap O E).comp e.symm.toRingHom).toAlgebra
    IsCohenRing 3 O' E := by
  let _ := ((algebraMap O E).comp e.symm.toRingHom).toAlgebra
  have hspan : (Ideal.span {((3 : ℕ) : O)}).map e = Ideal.span {((3 : ℕ) : O')} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  refine ⟨h.surjective_algebraMap.comp e.symm.surjective, ?_, ?_, ?_, h.charP⟩
  · change RingHom.ker ((algebraMap O E).comp e.symm.toRingHom) = _
    rw [← RingHom.comap_ker, h.ker_algebraMap]
    exact (Ideal.comap_symm e).trans hspan
  · rw [← hspan]
    exact (IsAdicComplete.congr_ringEquiv _ e).2 h.isAdicComplete
  · intro x y hxy
    have h1 : ((3 : ℕ) : O) • e.symm x = ((3 : ℕ) : O) • e.symm y := by
      have := congrArg e.symm hxy
      simpa only [smul_eq_mul, map_mul, map_natCast] using this
    simpa using congrArg e (h.isSMulRegular h1)

/-- For `K` perfect of characteristic `3`, `W(K)` with `x ↦ x_0` is a Cohen ring of `K`. -/
theorem wittVector_isCohenRing (K : Type*) [Field K] [CharP K 3] [PerfectRing K 3] :
    letI := (WittVector.constantCoeff : 𝕎 K →+* K).toAlgebra
    IsCohenRing 3 (𝕎 K) K := by
  let _ := (WittVector.constantCoeff : 𝕎 K →+* K).toAlgebra
  exact
    { surjective_algebraMap := WittVector.constantCoeff_surjective 3
      ker_algebraMap := WittVector.ker_constantCoeff
      isAdicComplete := inferInstance
      isSMulRegular := fun x y h => by
        have h' : (x - y) * (3 : 𝕎 K) = 0 := by
          rw [sub_mul, mul_comm x, mul_comm y]
          exact sub_eq_zero.mpr (by simpa [smul_eq_mul] using h)
        exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ h')
      charP := inferInstance }

/-- `W(g) ∘ W(f) = W(g ∘ f)`. -/
theorem wittVector_map_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (x : 𝕎 A) :
    WittVector.map g (WittVector.map f x) = WittVector.map (g.comp f) x := by
  ext n; simp [WittVector.map_coeff]

/-- The reduction `O_E = W(F_3) → F_3`, `x ↦ x_0`. -/
local instance algebraWittZMod : Algebra (𝕎 (ZMod 3)) (ZMod 3) :=
  (WittVector.constantCoeff : 𝕎 (ZMod 3) →+* ZMod 3).toAlgebra

/-- `W(F_3) → L`, through `W(F_3) → W(F̄_3)`. -/
local instance algebraWittL3 : Algebra (𝕎 (ZMod 3)) L3 :=
  ((algebraMap (𝕎 Es3) L3).comp (WittVector.map (algebraMap (ZMod 3) Es3))).toAlgebra

/-- The embedding `W(F) → L` of an intermediate field `F` of `F̄_3/F_3`. -/
def wittIncl (F : IntermediateField (ZMod 3) Es3) : 𝕎 F →+* L3 :=
  (algebraMap (𝕎 Es3) L3).comp (WittVector.map (algebraMap F Es3))

theorem wittIncl_injective (F : IntermediateField (ZMod 3) Es3) :
    Function.Injective (wittIncl F) :=
  (IsFractionRing.injective (𝕎 Es3) L3).comp
    (WittVector.map_injective _ (algebraMap F Es3).injective)

/-- The ring `O_F ⊆ L`: the image of `W(F)`. -/
def cohenLift (F : IntermediateField (ZMod 3) Es3) : Subalgebra (𝕎 (ZMod 3)) L3 :=
  { (wittIncl F).range with
    algebraMap_mem' := fun x => ⟨WittVector.map (algebraMap (ZMod 3) F) x, by
      simp only [wittIncl, RingHom.comp_apply, wittVector_map_map]
      rfl⟩ }

theorem wittIncl_mem (F : IntermediateField (ZMod 3) Es3) (x : 𝕎 F) :
    wittIncl F x ∈ cohenLift F :=
  ⟨x, rfl⟩

/-- `W(F) ≃ O_F`. -/
def cohenLiftEquiv (F : IntermediateField (ZMod 3) Es3) : 𝕎 F ≃+* cohenLift F :=
  RingEquiv.ofBijective ((wittIncl F).codRestrict (cohenLift F) (wittIncl_mem F))
    ⟨fun _ _ h => wittIncl_injective F (congrArg Subtype.val h),
      fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩

theorem cohenLiftEquiv_apply (F : IntermediateField (ZMod 3) Es3) (x : 𝕎 F) :
    (cohenLiftEquiv F x : L3) = wittIncl F x := rfl

/-- The reduction `O_F → F`, `x ↦ x_0` on `W(F)`. -/
def cohenReduction (F : IntermediateField (ZMod 3) Es3) : cohenLift F →+* F :=
  (WittVector.constantCoeff : 𝕎 F →+* F).comp (cohenLiftEquiv F).symm.toRingHom

theorem cohenReduction_equiv (F : IntermediateField (ZMod 3) Es3) (x : 𝕎 F) :
    cohenReduction F (cohenLiftEquiv F x) = x.coeff 0 := by
  simp [cohenReduction, WittVector.constantCoeff]

theorem cohenLift_mono : Monotone cohenLift := by
  intro F F' h y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨WittVector.map (IntermediateField.inclusion h).toRingHom x, ?_⟩
  simp only [wittIncl, RingHom.comp_apply, wittVector_map_map]
  rfl

/-- Instance: the unramified Cohen lifts `O_F = W(F) ⊆ Frac W(F̄_3)` of the intermediate fields
`F` of `F̄_3/F_3`, over `O_E = W(F_3) = Z_3`, with reductions `x ↦ x_0`; `𝔼^ur = Q_3^ur`.
Catalogue: nt-con-maximal-unramified-extension. -/
def unramifiedCohenLifts_zmod_three :
    UnramifiedCohenLifts 3 (𝕎 (ZMod 3)) (ZMod 3) Es3 L3 where
  isCohenRing_base := wittVector_isCohenRing (ZMod 3)
  ring := cohenLift
  reduction := cohenReduction
  isCohenRing F _ _ := by
    have : Finite F := Module.finite_of_finite (ZMod 3)
    have : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
    let _ : Algebra (𝕎 F) F := (WittVector.constantCoeff : 𝕎 F →+* F).toAlgebra
    exact isCohenRing_of_ringEquiv (cohenLiftEquiv F) (wittVector_isCohenRing F)
  monotone := cohenLift_mono
  reduction_inclusion {F F'} h x := by
    obtain ⟨w, rfl⟩ := (cohenLiftEquiv F).surjective x
    have hx : (⟨(cohenLiftEquiv F w : L3), cohenLift_mono h (cohenLiftEquiv F w).2⟩ :
        cohenLift F') =
        cohenLiftEquiv F' (WittVector.map (IntermediateField.inclusion h).toRingHom w) := by
      apply Subtype.ext
      simp only [cohenLiftEquiv_apply, wittIncl, RingHom.comp_apply, wittVector_map_map]
      rfl
    rw [hx, cohenReduction_equiv, cohenReduction_equiv, WittVector.map_coeff]
    rfl
  reduction_algebraMap F x := by
    have hx : algebraMap (𝕎 (ZMod 3)) (cohenLift F) x =
        cohenLiftEquiv F (WittVector.map (algebraMap (ZMod 3) F) x) := by
      apply Subtype.ext
      simp only [cohenLiftEquiv_apply, wittIncl, RingHom.comp_apply, wittVector_map_map]
      rfl
    rw [hx, cohenReduction_equiv, WittVector.map_coeff]
    rfl

end UnramifiedF3

end EtalePhiSanity
