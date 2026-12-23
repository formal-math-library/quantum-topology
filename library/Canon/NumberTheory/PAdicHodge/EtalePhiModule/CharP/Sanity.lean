import Canon.NumberTheory.PAdicHodge.EtalePhiModule.CharP
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Flat.Basic

open TensorProduct CategoryTheory PhiModule Matrix

noncomputable section

namespace EtalePhiCharPSanity

universe u

section Continuous

variable {k : Type*} [CommRing k] {E Es : Type*} [Field E] [Field Es] [Algebra E Es]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- A trivial representation (e.g. `𝔽_p` with trivial `G_E`-action) is continuous. -/
theorem isContinuousGalois_trivial :
    (Representation.trivial k Gal(Es/E) V).IsContinuousGalois :=
  ⟨⊥, inferInstance, inferInstance, fun g _ => MonoidHom.mem_ker.2 (LinearMap.ext fun v => by simp)⟩

/-- `𝔽_p` with trivial action is an object of `Rep_{𝔽_p}(G_E)`. -/
theorem exists_modPGaloisRep_trivial (p : ℕ) [Fact p.Prime] :
    ∃ V : ModPGaloisRep p E Es,
      V.obj = FDRep.of (Representation.trivial (ZMod p) Gal(Es/E) (ZMod p)) :=
  ⟨⟨FDRep.of (Representation.trivial (ZMod p) Gal(Es/E) (ZMod p)), isContinuousGalois_trivial⟩,
    rfl⟩

/-- Agreement with topological continuity: the kernel of a continuous representation is open in
the Krull topology, i.e. `G_E → Aut(V)` is continuous for the discrete topology. -/
theorem isOpen_ker_of_isContinuousGalois {ρ : Representation k Gal(Es/E) V}
    (hρ : ρ.IsContinuousGalois) : IsOpen (MonoidHom.ker ρ : Set Gal(Es/E)) := by
  obtain ⟨F, hF, -, hle⟩ := hρ
  have := hF
  exact Subgroup.isOpen_mono hle F.fixingSubgroup_isOpen

/-- Lower bound (degenerate case): for `E_s/E` finite Galois every representation is continuous
(take `E' = E_s`). Fails if continuity meant a trivial action (`ker ρ = ⊤`). -/
theorem isContinuousGalois_of_finiteDimensional [FiniteDimensional E Es] [IsGalois E Es]
    (ρ : Representation k Gal(Es/E) V) : ρ.IsContinuousGalois := by
  refine ⟨⊤, inferInstance, isGalois_iff_isGalois_top.2 inferInstance, fun g hg => ?_⟩
  have : g = 1 := AlgEquiv.ext fun x =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x IntermediateField.mem_top
  rw [this]
  exact one_mem _

end Continuous

section Etale

variable {R : Type u} [CommRing R] (σ : R →+* R)

/-- `R` with `ϕ = σ` (for `R = E`: `E` with `φ_E`) is étale: its linearization is the
identity. Fails if étaleness asked `φ` itself to be bijective (`φ_E` is not onto, `E` imperfect). -/
theorem isEtale_toSemilinearMap : IsEtale σ.toSemilinearMap := by
  intro N _ _ g
  refine ⟨LinearMap.toSpanSingleton R N (g 1), LinearMap.ext fun r => ?_, fun f hf => ?_⟩
  · show σ r • g 1 = g r
    rw [← LinearMap.map_smulₛₗ, smul_eq_mul, mul_one]
  · refine LinearMap.ext_ring ?_
    have h : f (σ 1) = g 1 := LinearMap.congr_fun hf 1
    rw [map_one] at h
    show f 1 = (1 : R) • g 1
    rw [one_smul, h]

/-- Non-instance: the zero endomorphism of a nonzero ring is not étale. -/
theorem not_isEtale_zero [Nontrivial R] : ¬ IsEtale (0 : R →ₛₗ[σ] R) := by
  intro h
  obtain ⟨f, hf, -⟩ := h R σ.toSemilinearMap
  have h1 : f 0 = σ 1 := LinearMap.congr_fun hf 1
  rw [map_zero, map_one] at h1
  exact zero_ne_one h1

/-- Non-instance: the backward shift `(v_i) ↦ (v_{i+1})` on `R^ℕ` (`σ = id`) is onto, so `φ(M)`
spans `M`, yet it is not étale: its linearization (itself) is not injective. -/
theorem not_isEtale_funLeft_succ [Nontrivial R] :
    ¬ IsEtale (LinearMap.funLeft R R Nat.succ : (ℕ → R) →ₗ[R] (ℕ → R)) := by
  intro h
  obtain ⟨f, hf, -⟩ := h R (LinearMap.proj 0)
  have h1 : f (LinearMap.funLeft R R Nat.succ (Pi.single 0 1)) = (Pi.single 0 1 : ℕ → R) 0 :=
    LinearMap.congr_fun hf _
  have h0 : LinearMap.funLeft R R Nat.succ (Pi.single 0 (1 : R)) = 0 := by
    ext i; simp [LinearMap.funLeft_apply]
  rw [h0, map_zero, Pi.single_eq_same] at h1
  exact zero_ne_one h1

/-- Non-instance (torsion): `ℤ/2` over `ℤ` (`σ = id`) with `φ = 0` is not étale. Fails if
étaleness were tested only against free modules (`Hom_ℤ(ℤ/2, ℤ^(I)) = 0`). -/
theorem not_isEtale_zero_zmod_two : ¬ IsEtale (0 : ZMod 2 →ₗ[ℤ] ZMod 2) := by
  intro h
  obtain ⟨f, hf, -⟩ := h (ZMod 2) LinearMap.id
  have h1 : f 0 = 1 := LinearMap.congr_fun hf 1
  rw [map_zero] at h1
  exact zero_ne_one h1

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- Characterisation (matrix criterion, easiest direction): `M_A` is étale for `A ∈ GL_n(R)`. -/
theorem isEtale_ofMatrix (A : GL n R) : IsEtale (ofMatrix σ (A : Matrix n n R)) := by
  have hcol : ∀ j, ofMatrix σ (A : Matrix n n R) (Pi.single j 1) =
      (A : Matrix n n R) *ᵥ Pi.single j 1 := by
    intro j
    show (A : Matrix n n R) *ᵥ (fun i => σ ((Pi.single j (1 : R) : n → R) i)) = _
    congr 1; ext i; by_cases hi : i = j <;> simp [hi]
  intro N _ _ g
  have key : ∀ f : (n → R) →ₗ[R] N, f.comp (ofMatrix σ (A : Matrix n n R)) = g → ∀ w,
      f w = ∑ j, (((A⁻¹ : GL n R) : Matrix n n R) *ᵥ w) j • g (Pi.single j 1) := by
    intro f hf w
    have hs := (Pi.basisFun R n).sum_repr (((A⁻¹ : GL n R) : Matrix n n R) *ᵥ w)
    simp only [Pi.basisFun_apply, Pi.basisFun_repr] at hs
    have hw : w = ∑ j, (((A⁻¹ : GL n R) : Matrix n n R) *ᵥ w) j •
        ofMatrix σ (A : Matrix n n R) (Pi.single j 1) := by
      calc w = ((A : Matrix n n R) * ((A⁻¹ : GL n R) : Matrix n n R)) *ᵥ w := by
            rw [Units.mul_inv, Matrix.one_mulVec]
        _ = (A : Matrix n n R) *ᵥ (((A⁻¹ : GL n R) : Matrix n n R) *ᵥ w) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = (A : Matrix n n R).mulVecLin (∑ j, (((A⁻¹ : GL n R) : Matrix n n R) *ᵥ w) j •
            Pi.single j 1) := by rw [hs]; rfl
        _ = _ := by simp only [map_sum, map_smul, Matrix.mulVecLin_apply, hcol]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact LinearMap.congr_fun hf (Pi.single j 1)
  let F : (n → R) →ₗ[R] N := ∑ j, (LinearMap.proj j ∘ₗ
    ((A⁻¹ : GL n R) : Matrix n n R).mulVecLin).smulRight (g (Pi.single j 1))
  have hF : ∀ w, F w = ∑ j, (((A⁻¹ : GL n R) : Matrix n n R) *ᵥ w) j • g (Pi.single j 1) :=
    fun w => by simp [F]
  refine ⟨F, LinearMap.ext fun v => ?_, fun f hf => LinearMap.ext fun w => by rw [key f hf w, hF]⟩
  rw [LinearMap.comp_apply, hF]
  show ∑ j, (((A⁻¹ : GL n R) : Matrix n n R) *ᵥ ((A : Matrix n n R) *ᵥ fun i => σ (v i))) j •
    g (Pi.single j 1) = g v
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  conv_rhs => rw [← (Pi.basisFun R n).sum_repr v]
  simp [map_sum, LinearMap.map_smulₛₗ]

/-- The unit object `(R, σ)` of `Φ-M_R^ét`. -/
abbrev unitObj : EtalePhiModuleCat.{u, u} R σ :=
  ⟨R, σ.toSemilinearMap, isEtale_toSemilinearMap σ⟩

/-- Morphisms commute with `φ`: an endomorphism `f` of the unit object has `σ(f(1)) = f(1)` (for
`σ = φ_E`: `f(1)^p = f(1)`, so `End(E, φ_E) = 𝔽_p`). Fails if morphisms were all linear maps. -/
theorem unitObj_hom_apply_one (f : unitObj σ ⟶ unitObj σ) :
    σ (Subtype.val f (1 : R)) = Subtype.val f (1 : R) := by
  have h : Subtype.val f (σ 1) = σ (Subtype.val f 1) := LinearMap.congr_fun f.2 1
  rw [map_one] at h
  exact h.symm

/-- Example: the unit étale φ-module over `E = 𝔽₂(X)`, an imperfect field of characteristic `2`,
with `φ_E = frobenius E 2`, `x ↦ x ^ 2`, which is not onto (`X` is not a square). -/
def frobeniusRatFuncObj : EtalePhiModuleCat.{0, 0} (RatFunc (ZMod 2)) (frobenius _ 2) :=
  unitObj (frobenius (RatFunc (ZMod 2)) 2)

/-- The model's Frobenius is squaring: `φ(X) = X ^ 2`. -/
theorem frobeniusRatFuncObj_phi_X :
    frobeniusRatFuncObj.phi (RatFunc.X : RatFunc (ZMod 2)) = RatFunc.X ^ 2 :=
  rfl

variable {M : Type u} [AddCommGroup M] [Module R M] {φ : M →ₛₗ[σ] M}

/-- Characterisation: the evaluation pairing is Frobenius-compatible, `φ^∨(l)(φ(m)) = σ(l(m))`. -/
theorem dual_apply_apply (hφ : IsEtale φ) (l : Module.Dual R M) (m : M) :
    dual hφ l (φ m) = σ (l m) :=
  LinearMap.congr_fun (hφ R (σ.toSemilinearMap.comp l)).exists.choose_spec m

/-- The unit object is self-dual: under `Hom_R(R, R) = R`, `l ↦ l(1)`, `φ^∨` is `σ`
(`B = ᵗ(1)⁻¹ = 1`). -/
theorem dual_toSemilinearMap_apply_one (l : Module.Dual R R) :
    dual (isEtale_toSemilinearMap σ) l 1 = σ (l 1) := by
  have h := dual_apply_apply σ (isEtale_toSemilinearMap σ) l 1
  rwa [show σ.toSemilinearMap (1 : R) = 1 from map_one σ] at h

/-- Agreement: for `A ∈ GL_n(R)` the dual of `M_A` is `dualOfMatrix`: in dual bases the matrix of
`φ^∨` is the transpose-inverse `(A⁻¹)ᵀ`. -/
theorem dual_ofMatrix (A : GL n R) : dual (isEtale_ofMatrix σ A) = dualOfMatrix σ A := by
  refine LinearMap.ext fun l => ((isEtale_ofMatrix σ A) R (σ.toSemilinearMap.comp l)).unique
    ((isEtale_ofMatrix σ A) R (σ.toSemilinearMap.comp l)).exists.choose_spec ?_
  refine LinearMap.ext fun v => ?_
  show dualOfMatrix σ A l ((A : Matrix n n R) *ᵥ fun i => σ (v i)) = σ (l v)
  conv_rhs => rw [← (Pi.basisFun R n).sum_repr v]
  simp [dualOfMatrix, Matrix.mulVec_mulVec, map_sum, mul_comm]

end Etale

section Fontaine

variable {p : ℕ} [Fact p.Prime] {E : Type u} [Field E] [CharP E p] [Algebra (ZMod p) E]
  (Es : Type*) [Field Es] [CharP Es p] [Algebra E Es] [Algebra (ZMod p) Es]
  [IsScalarTower (ZMod p) E Es]

omit [CharP E p] [CharP Es p] in
/-- Characterisation: `b ⊗ 1 ∈ D_E(𝔽_p)` (trivial action) iff `b` is `G_E`-invariant. Fails if
`D_E` forgot the invariants. -/
theorem tmul_one_mem_fontaineD_trivial_iff (b : Es) :
    b ⊗ₜ[ZMod p] (1 : ZMod p) ∈
        (Representation.trivial (ZMod p) Gal(Es/E) (ZMod p)).fontaineD Es ↔
      ∀ g : Gal(Es/E), g b = b := by
  have key : ∀ g : Gal(Es/E), ((Representation.ofDistribMulAction (ZMod p) Gal(Es/E) Es).tprod
      (Representation.trivial (ZMod p) Gal(Es/E) (ZMod p))) g (b ⊗ₜ 1) = g b ⊗ₜ 1 := fun g => by
    simp [Representation.tprod_apply]
  show (∀ g : Gal(Es/E), _ = _) ↔ _
  simp only [key]
  refine forall_congr' fun g => ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa using congrArg (TensorProduct.rid (ZMod p) Es) h

omit [CharP E p] [CharP Es p] in
/-- `D_E(𝔽_p) = E` (Example 3.1.5): for `E_s/E` Galois, `b ⊗ 1 ∈ D_E(𝔽_p)` iff `b ∈ E`. -/
theorem tmul_one_mem_fontaineD_trivial_iff_mem_range [IsGalois E Es] (b : Es) :
    b ⊗ₜ[ZMod p] (1 : ZMod p) ∈
        (Representation.trivial (ZMod p) Gal(Es/E) (ZMod p)).fontaineD Es ↔
      b ∈ Set.range (algebraMap E Es) := by
  rw [tmul_one_mem_fontaineD_trivial_iff, InfiniteGalois.mem_range_algebraMap_iff_fixed]

/-- The Frobenius of `D_E` is `φ_{E_s} ⊗ 1`: on `b ⊗ v` it is `b ^ p ⊗ v`. -/
theorem fontaineDFrobenius_tmul {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) Gal(Es/E) V) (b : Es) (v : V) (h : b ⊗ₜ v ∈ ρ.fontaineD Es) :
    (ρ.fontaineDFrobenius Es ⟨b ⊗ₜ v, h⟩ : Es ⊗[ZMod p] V) = (b ^ p) ⊗ₜ v :=
  rfl

/-- Characterisation: the Frobenius of `D_E` is injective, as `φ_{E_s} ⊗ 1` is (`φ_{E_s}` is
injective and `- ⊗_{𝔽_p} V` is exact). Fails for the zero Frobenius on any nonzero `D_E`. -/
theorem fontaineDFrobenius_injective {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) Gal(Es/E) V) : Function.Injective (ρ.fontaineDFrobenius Es) := by
  intro x y h
  have h' : ((frobenius Es p).toAddMonoidHom.toZModLinearMap p).rTensor V x =
      ((frobenius Es p).toAddMonoidHom.toZModLinearMap p).rTensor V y :=
    congrArg Subtype.val h
  exact Subtype.ext (Module.Flat.rTensor_preserves_injective_linearMap _ (frobenius_inj Es p) h')

/-- Characterisation: `b ⊗ 1 ∈ V_E(E)` (unit object `(E, φ_E)`) iff `b ^ p = b`: `V_E(E)` is the
`𝔽_p`-line of roots of `X^p - X`. Fails for kernels of `φ` instead of fixed points. -/
theorem tmul_one_mem_fontaineV_unit_iff (b : Es) :
    b ⊗ₜ[E] (1 : E) ∈ PhiModule.fontaineV Es (frobenius E p).toSemilinearMap ↔ b ^ p = b := by
  have key : TensorProduct.map (LinearMap.frobenius E Es p) (frobenius E p).toSemilinearMap
      (b ⊗ₜ[E] (1 : E)) = (b ^ p) ⊗ₜ 1 := by
    rw [TensorProduct.map_tmul]
    show (b ^ p) ⊗ₜ[E] frobenius E p 1 = (b ^ p) ⊗ₜ[E] (1 : E)
    rw [map_one]
  show TensorProduct.map _ _ _ = _ ↔ _
  rw [key]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa using congrArg (TensorProduct.rid E Es) h

/-- `V_E(E) ⊇ 𝔽_p` with trivial action: `c ⊗ 1` (`c ∈ 𝔽_p`) lies in `V_E(E)` and is fixed
by `G_E`. -/
theorem fontaineVRep_unit_algebraMap (c : ZMod p) (g : Gal(Es/E)) :
    ∃ h : algebraMap (ZMod p) Es c ⊗ₜ[E] (1 : E) ∈
        PhiModule.fontaineV Es (frobenius E p).toSemilinearMap,
      PhiModule.fontaineVRep Es (frobenius E p).toSemilinearMap g ⟨_, h⟩ = ⟨_, h⟩ := by
  refine ⟨(tmul_one_mem_fontaineV_unit_iff Es _).2 (by rw [← map_pow, ZMod.pow_card]),
    Subtype.ext ?_⟩
  show (DistribMulAction.toModuleEnd E Es g).rTensor E (algebraMap (ZMod p) Es c ⊗ₜ 1) = _
  rw [LinearMap.rTensor_tmul]
  congr 1
  show g (algebraMap (ZMod p) Es c) = _
  rw [IsScalarTower.algebraMap_apply (ZMod p) E Es, AlgEquiv.commutes]

/-- Characterisation: `G_E` acts on `V_E(M_0) ⊆ E_s ⊗_E M_0` through `E_s`, `g(b ⊗ m) = g(b) ⊗ m`.
Fails if `V_E(M_0)` were given the trivial action. -/
theorem fontaineVRep_apply {M : Type*} [AddCommGroup M] [Module E M]
    (φ : M →ₛₗ[frobenius E p] M) (g : Gal(Es/E)) (y : PhiModule.fontaineV Es φ) :
    (PhiModule.fontaineVRep Es φ g y : Es ⊗[E] M) =
      LinearMap.rTensor M (DistribMulAction.toModuleEnd E Es g) y :=
  rfl

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- Contraction with `v ∈ V`: `E_s ⊗ V^∨ → E_s`, `b ⊗ l ↦ l(v) b`. -/
def evD (v : V) : Es ⊗[ZMod p] Module.Dual (ZMod p) V →ₗ[ZMod p] Es :=
  (TensorProduct.rid (ZMod p) Es).toLinearMap ∘ₗ
    LinearMap.lTensor Es (Module.Dual.eval (ZMod p) V v)

omit [CharP E p] [CharP Es p] in
/-- Characterisation (`D*_E(V) → Hom_{𝔽_p[G_E]}(V, E_s)`): an element of `D*_E(V)`, read as a map
`V → E_s` by contraction, is `G_E`-equivariant. Fails if `V^∨` carried the trivial action. -/
theorem fontaineDStar_equivariant (ρ : Representation (ZMod p) Gal(Es/E) V)
    {x : Es ⊗[ZMod p] Module.Dual (ZMod p) V} (hx : x ∈ ρ.fontaineDStar Es) (g : Gal(Es/E))
    (v : V) : g • evD Es v x = evD Es (ρ g v) x := by
  have hv : ρ g⁻¹ (ρ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have key : ∀ y, evD Es (ρ g v) (((Representation.ofDistribMulAction (ZMod p) Gal(Es/E)
      Es).tprod ρ.dual) g y) = g • evD Es v y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b l =>
      simp only [evD, Representation.tprod_apply, TensorProduct.map_tmul,
        Representation.ofDistribMulAction_apply_apply, Representation.dual_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
        Module.Dual.eval_apply, TensorProduct.rid_tmul, Module.Dual.transpose_apply, hv]
      exact (smul_comm g (l v) b).symm
    | add y z hy hz => simp only [map_add, hy, hz, smul_add]
  have hx' : ((Representation.ofDistribMulAction (ZMod p) Gal(Es/E) Es).tprod ρ.dual) g x = x :=
    hx g
  rw [← key, hx']

omit [CharP E p] [CharP Es p] in
/-- Lower bound (unit case): `1 ⊗ id ∈ D*_E(𝔽_p)` (trivial action), i.e. the inclusion
`𝔽_p → E_s` lies in `Hom_{𝔽_p[G_E]}(𝔽_p, E_s) ≃ D*_E(𝔽_p)`. Fails for `D*_E := ⊥`. -/
theorem one_tmul_id_mem_fontaineDStar_trivial :
    (1 : Es) ⊗ₜ[ZMod p] (LinearMap.id : Module.Dual (ZMod p) (ZMod p)) ∈
      (Representation.trivial (ZMod p) Gal(Es/E) (ZMod p)).fontaineDStar Es := by
  intro g
  simp only [Representation.tprod_apply, Representation.dual_apply, TensorProduct.map_tmul,
    Representation.ofDistribMulAction_apply_apply, smul_one]
  congr 1

variable {M : Type u} [AddCommGroup M] [Module E M]

/-- Contraction with `m ∈ M`: `E_s ⊗_E M^∨ → E_s`, `b ⊗ l ↦ l(m) b`. -/
def evV (m : M) : Es ⊗[E] Module.Dual E M →ₗ[E] Es :=
  (TensorProduct.rid E Es).toLinearMap ∘ₗ LinearMap.lTensor Es (Module.Dual.eval E M m)

/-- Characterisation (`V*_E(M) → Hom_{E,φ}(M, E_s)`): an element of `V*_E(M)`, read as an
`E`-linear map `f : M → E_s` by contraction, is Frobenius-compatible, `f(φ(m)) = f(m) ^ p`. -/
theorem fontaineVStar_frobenius {φ : M →ₛₗ[frobenius E p] M} (hφ : IsEtale φ)
    {x : Es ⊗[E] Module.Dual E M} (hx : x ∈ PhiModule.fontaineVStar Es hφ) (m : M) :
    evV Es (φ m) x = evV Es m x ^ p := by
  have key : ∀ y, evV Es (φ m) (TensorProduct.map (LinearMap.frobenius E Es p) (dual hφ) y) =
      LinearMap.frobenius E Es p (evV Es m y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b l =>
      simp only [evV, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.lTensor_tmul, Module.Dual.eval_apply, TensorProduct.rid_tmul]
      rw [dual_apply_apply, LinearMap.map_smulₛₗ]
    | add y z hy hz => simp only [map_add, hy, hz]
  have hx' : TensorProduct.map (LinearMap.frobenius E Es p) (dual hφ) x = x := hx
  calc evV Es (φ m) x
      = evV Es (φ m) (TensorProduct.map (LinearMap.frobenius E Es p) (dual hφ) x) := by rw [hx']
    _ = evV Es m x ^ p := key x

/-- Lower bound (unit case): `1 ⊗ id ∈ V*_E(E)` for the unit object `(E, φ_E)`, i.e. the inclusion
`E → E_s` lies in `Hom_{E,φ}(E, E_s) ≃ V*_E(E)`. Fails for `V*_E := ⊥`. -/
theorem one_tmul_id_mem_fontaineVStar_unit :
    (1 : Es) ⊗ₜ[E] (LinearMap.id : Module.Dual E E) ∈
      PhiModule.fontaineVStar Es (isEtale_toSemilinearMap (frobenius E p)) := by
  have hd : dual (isEtale_toSemilinearMap (frobenius E p)) (LinearMap.id : Module.Dual E E) =
      LinearMap.id := by
    refine LinearMap.ext_ring ?_
    rw [dual_toSemilinearMap_apply_one]; simp
  show TensorProduct.map _ _ _ = _
  rw [TensorProduct.map_tmul, hd]
  show ((1 : Es) ^ p) ⊗ₜ[E] _ = _
  rw [one_pow]

end Fontaine

end EtalePhiCharPSanity
