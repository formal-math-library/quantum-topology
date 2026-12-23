import Canon.NumberTheory.PAdicHodge.EtalePhiModule.CohenRing
import Mathlib.LinearAlgebra.Complex.Module

open TensorProduct CategoryTheory PhiModule

noncomputable section

namespace EtalePhiCohenRingSanity

universe u

section Torsion

variable (p : ℕ) [Fact p.Prime]

/-- In `ℚ_p/ℤ_p` the class of `1/p` is nonzero and killed by `p`. Fails if the quotient
is by `0` (coefficients `ℚ_p`) or by all of `ℚ_p`. -/
theorem qpModZp_inv_p :
    (Submodule.Quotient.mk (p : ℚ_[p])⁻¹ : PadicInt.QpModZp p) ≠ 0 ∧
      (p : ℤ_[p]) • (Submodule.Quotient.mk (p : ℚ_[p])⁻¹ : PadicInt.QpModZp p) = 0 := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  constructor
  · rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨z, hz⟩
    rw [Algebra.linearMap_apply, PadicInt.algebraMap_apply] at hz
    have h1 : ‖(z : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one z
    rw [hz, norm_inv, Padic.norm_p, inv_inv] at h1
    exact absurd h1 (not_le.2 (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def,
      map_natCast, mul_inv_cancel₀ hp]
    exact LinearMap.mem_range.2 ⟨1, by simp⟩

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]

/-- Characterisation: the torsion dual is contragredient, `(g f)(v) = f(g⁻¹ v)`. Fails for the
trivial action on `Hom(V, ℚ_p/ℤ_p)` and for `f ∘ g`. -/
theorem padicTorsionDual_apply (ρ : Representation ℤ_[p] G V) (g : G)
    (f : V →ₗ[ℤ_[p]] PadicInt.QpModZp p) (v : V) :
    ρ.padicTorsionDual g f v = f (ρ g⁻¹ v) := by
  simp [Representation.padicTorsionDual, Representation.linHom_apply]

end Torsion

section Dual

variable {R : Type u} [CommRing R] {σ : R →+* R} {M : Type u} [AddCommGroup M] [Module R M]
  {φ : M →ₛₗ[σ] M} {N : Type u} [AddCommGroup N] [Module R N]

/-- Characterisation: `φ^∨(ℓ) ∘ φ_M = φ_N ∘ ℓ`. Fails for `φ^∨ = 0`. -/
theorem dualWith_comp (hφ : IsEtale φ) (φN : N →ₛₗ[σ] N) (ℓ : M →ₗ[R] N) :
    (dualWith hφ φN ℓ).comp φ = φN.comp ℓ :=
  (hφ N (φN.comp ℓ)).exists.choose_spec

/-- Agreement: with coefficients `(R, σ)` the dual is the finite free dual `PhiModule.dual`. -/
theorem dualWith_toSemilinearMap (hφ : IsEtale φ) :
    dualWith hφ σ.toSemilinearMap = PhiModule.dual hφ :=
  LinearMap.ext fun ℓ => (hφ R (σ.toSemilinearMap.comp ℓ)).unique
    (dualWith_comp hφ σ.toSemilinearMap ℓ) (hφ R (σ.toSemilinearMap.comp ℓ)).exists.choose_spec

variable {K : Type u} [CommRing K] [Algebra R K]

/-- Characterisation: the Frobenius of `𝔼/O_E` is `[x] ↦ [σ_𝔼(x)]`. Fails for the zero map. -/
theorem quotientFrobenius_mk (σK : K →+* K)
    (h : ∀ r : R, σK (algebraMap R K r) = algebraMap R K (σ r)) (x : K) :
    quotientFrobenius σK h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (σK x) :=
  rfl

/-- Characterisation: `φ^∨(ℓ)(φ_M m) = φ_{𝔼/O_E}(ℓ m)` for the torsion dual. Fails if the
coefficient Frobenius is dropped. -/
theorem torsionDual_apply_phi (hφ : IsEtale φ) (σK : K →+* K)
    (h : ∀ r : R, σK (algebraMap R K r) = algebraMap R K (σ r))
    (ℓ : M →ₗ[R] K ⧸ LinearMap.range (Algebra.linearMap R K)) (m : M) :
    torsionDual hφ σK h ℓ (φ m) = quotientFrobenius σK h (ℓ m) :=
  LinearMap.congr_fun (dualWith_comp hφ (quotientFrobenius σK h) ℓ) m

end Dual

section FontaineD

variable (p : ℕ) [Fact p.Prime] {E Es : Type*} [Field E] [Field Es] [Algebra E Es]
  {R : Type*} [CommRing R] [Algebra ℚ_[p] R]
  (B : Type*) [AddCommGroup B] [Module R B] [Module ℚ_[p] B] [IsScalarTower ℚ_[p] R B]
  [DistribMulAction Gal(Es/E) B] [SMulCommClass Gal(Es/E) R B] [SMulCommClass Gal(Es/E) ℚ_[p] B]

/-- Characterisation (trivial `V = ℚ_p`): `b ⊗ 1 ∈ D_E(ℚ_p)` iff `b ∈ B^{G_E}`. Fails if the
action on `B` is ignored. -/
theorem tmul_one_mem_fontaineDPadic_trivial_iff (b : B) :
    b ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]) ∈
        Representation.fontaineDPadic p (R := R) B (Representation.trivial ℚ_[p] Gal(Es/E) ℚ_[p]) ↔
      ∀ g : Gal(Es/E), g • b = b := by
  simp only [Representation.fontaineDPadic, Representation.phiModule, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Representation.tprod_apply,
    map_tmul, Representation.ofDistribMulAction_apply_apply, Representation.trivial_apply]
  constructor
  · intro h g
    have := congrArg (_root_.TensorProduct.rid ℚ_[p] B) (h g)
    simp only [_root_.TensorProduct.rid_tmul, one_smul] at this
    exact this
  · intro h g
    exact congrArg (· ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) (h g)

/-- Characterisation: the Frobenius of `D_E(V)` is `σ_B ⊗ 1`. Fails for the zero map. -/
theorem fontaineDPadicFrobenius_tmul {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (ρ : Representation ℚ_[p] Gal(Es/E) V) {σ : R →+* R}
    (hΛ : ∀ c : ℚ_[p], σ (algebraMap ℚ_[p] R c) = algebraMap ℚ_[p] R c) (σB : B →ₛₗ[σ] B)
    (hG : ∀ (g : Gal(Es/E)) (b : B), σB (g • b) = g • σB b) (b : B) (v : V)
    (hbv : b ⊗ₜ v ∈ Representation.fontaineDPadic p (R := R) B ρ) :
    (Representation.fontaineDPadicFrobenius p B ρ hΛ σB hG ⟨b ⊗ₜ v, hbv⟩ : B ⊗[ℚ_[p]] V) =
      σB b ⊗ₜ v :=
  rfl

/-- Functoriality: `D_E(id_V) = id_{D_E(V)}`. Fails for the zero map. -/
theorem fontaineDPadicMap_id {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (ρ : Representation ℚ_[p] Gal(Es/E) V) :
    Representation.fontaineDPadicMap p (R := R) B ρ (Representation.IntertwiningMap.id ρ) =
      LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp [Representation.fontaineDPadicMap]

/-- `ℚ_p` with the trivial action of `Gal(ℂ/ℝ)`, the period ring of the test below. -/
instance trivialGalAction : DistribMulAction Gal(ℂ/ℝ) ℚ_[p] where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance : SMulCommClass Gal(ℂ/ℝ) ℚ_[p] ℚ_[p] := ⟨fun _ _ _ => rfl⟩

/-- Non-instance: for `B = ℚ_p` with trivial action and `V = ℚ_p[ℂ]` permuted by `Gal(ℂ/ℝ)`,
`1 ⊗ [i]` is not in `D_E(V)` (complex conjugation moves it). Fails if the action on `V` is
ignored. -/
theorem one_tmul_single_I_not_mem_fontaineDPadic :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] MonoidAlgebra.single Complex.I (1 : ℚ_[p]) ∉
      Representation.fontaineDPadic p (R := ℚ_[p]) ℚ_[p]
        (Representation.ofMulAction ℚ_[p] Gal(ℂ/ℝ) ℂ) := by
  intro h
  simp only [Representation.fontaineDPadic, Representation.phiModule, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at h
  have h1 := congrArg (_root_.TensorProduct.lid ℚ_[p] _) (h Complex.conjAe)
  simp only [Representation.tprod_apply, map_tmul, Representation.ofDistribMulAction_apply_apply,
    Representation.ofMulAction_single, AlgEquiv.smul_def, Complex.conjAe_coe, Complex.conj_I,
    _root_.TensorProduct.lid_tmul] at h1
  change (1 : ℚ_[p]) • MonoidAlgebra.single (-Complex.I) (1 : ℚ_[p]) = _ at h1
  rw [one_smul, one_smul, MonoidAlgebra.single_left_inj one_ne_zero] at h1
  have h2 := congrArg Complex.im h1
  simp at h2
  norm_num at h2

end FontaineD

section Isogeny

variable {R : Type u} [CommRing R] {σ : R →+* R}

/-- Multiplication by `p` is a `p`-isogeny (inverse `id`, `n = 1`). Fails if isogenies
were only the isomorphisms. -/
theorem nsmulHom_p_mem_isogeny (p : ℕ) [Fact p.Prime] (M : EtalePhiModuleCat.{u, u} R σ) :
    EtalePhiModuleCat.isogeny R σ p (M.nsmulHom p) :=
  ⟨𝟙 M, 1, by rw [Category.comp_id, pow_one], by rw [Category.id_comp, pow_one]⟩

/-- In the isogeny category `p • id` is invertible. Fails if the localization were at the
isomorphisms. -/
theorem isIso_map_nsmulHom_p (p : ℕ) [Fact p.Prime] (M : EtalePhiModuleCat.{u, u} R σ) :
    IsIso ((EtalePhiModuleCat.toIsogenyCategory R σ p).map (M.nsmulHom p)) := by
  unfold EtalePhiModuleCat.toIsogenyCategory
  exact MorphismProperty.Q_inverts _ _ (nsmulHom_p_mem_isogeny p M)

/-- `ℤ` with `σ = φ = id`, an étale φ-module. -/
def intEtale : EtalePhiModuleCat.{0, 0} ℤ (RingHom.id ℤ) where
  carrier := ℤ
  phi := LinearMap.id
  isEtale _ _ _ g := ⟨g, LinearMap.comp_id g, fun f hf => (LinearMap.comp_id f).symm.trans hf⟩

/-- Non-instance: on `ℤ`, the zero endomorphism `0 • id` is not a `p`-isogeny (`p` prime). Fails if
every map were an isogeny, or if `n • id` ignored `n`. -/
theorem not_isogeny_nsmulHom_zero (p : ℕ) [Fact p.Prime] :
    ¬ EtalePhiModuleCat.isogeny ℤ (RingHom.id ℤ) p (intEtale.nsmulHom 0) := by
  rintro ⟨g, n, h1, -⟩
  have h2 :=
    congrArg (fun f : intEtale ⟶ intEtale => f.1 (show intEtale.carrier from (1 : ℤ))) h1
  change g.1 ((0 : ℕ) • (show intEtale.carrier from (1 : ℤ))) =
    (p ^ n : ℕ) • (show intEtale.carrier from (1 : ℤ)) at h2
  rw [zero_nsmul, map_zero] at h2
  change (0 : ℤ) = (p ^ n : ℕ) • (1 : ℤ) at h2
  rw [nsmul_eq_mul, mul_one, Nat.cast_pow] at h2
  exact pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h2.symm

end Isogeny

end EtalePhiCohenRingSanity
