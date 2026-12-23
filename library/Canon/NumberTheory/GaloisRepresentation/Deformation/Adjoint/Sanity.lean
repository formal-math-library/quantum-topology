import Canon.NumberTheory.GaloisRepresentation.Deformation.Adjoint

noncomputable section

universe u

open DualNumber

namespace Matrix.GeneralLinearGroup

section ToRep

variable {R G : Type u} [CommRing R] [Group G] {d : ℕ}

/-- `g` sends the `j`-th standard basis vector of `M_ρ = R^d` to the `j`-th column of `ρ(g)`:
`G` acts on column vectors by the matrices `ρ(g)`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-not-underlying-module-of-a-representation. -/
theorem toRep_ρ_single (ρ : G →* GL (Fin d) R) (g : G) (j : Fin d) :
    (toRep ρ).ρ g (Pi.single j 1) = fun i ↦ (ρ g : Matrix (Fin d) (Fin d) R) i j := by
  change (ρ g : Matrix (Fin d) (Fin d) R) *ᵥ Pi.single j 1 = _
  rw [Matrix.mulVec_single_one]
  rfl

/-- `M_ρ ≅ R^d` as an `R`-module: it is free of rank `d` (`R` nonzero).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-not-underlying-module-of-a-representation. -/
theorem finrank_toRep [Nontrivial R] (ρ : G →* GL (Fin d) R) :
    Module.finrank R (toRep ρ) = d :=
  Module.finrank_fin_fun R

end ToRep

section Ad

variable {R G : Type u} [CommRing R] [Group G] {d : ℕ}

/-- In matrices, `g ∈ G` acts on `ad ρ = End(R^d)` by conjugation `X ↦ ρ(g) X ρ(g)⁻¹`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-con-adjoint-representation. -/
theorem toMatrix'_ad_ρ_apply (ρ : G →* GL (Fin d) R) (g : G)
    (φ : (Fin d → R) →ₗ[R] Fin d → R) :
    LinearMap.toMatrix' ((ad ρ).ρ g φ) =
      (ρ g : Matrix (Fin d) (Fin d) R) * LinearMap.toMatrix' φ * ((ρ g)⁻¹ : GL (Fin d) R) := by
  have hT : ∀ k : G, toRepresentation R ρ k = Matrix.toLin' (ρ k : Matrix (Fin d) (Fin d) R) :=
    fun k ↦ LinearMap.ext fun v ↦ rfl
  change LinearMap.toMatrix' (toRepresentation R ρ g ∘ₗ φ ∘ₗ toRepresentation R ρ g⁻¹) = _
  rw [hT, hT, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin', map_inv, Matrix.mul_assoc]

/-- `End⁰(M_ρ)` is the existing `ad⁰ρ = adZero ρ` (`Deformation.Basic`), on the nose.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-con-adjoint-representation. -/
theorem traceZeroEnd_toRepresentation_eq_adZero (ρ : G →* GL (Fin d) R) :
    Representation.traceZeroEnd (toRepresentation R ρ) = adZero ρ :=
  rfl

/-- `ad ρ = End(M_ρ)` is Mathlib's internal hom `[M_ρ, M_ρ]` in `Rep R G` (`Rep.ihom`).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-con-adjoint-representation. -/
theorem ad_eq_ihom_obj (ρ : G →* GL (Fin d) R) : ad ρ = (Rep.ihom (toRep ρ)).obj (toRep ρ) :=
  rfl

/-- `diag(2, 1) ∈ GL_2(ℚ)`, with inverse `diag(1/2, 1)`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-con-adjoint-representation. -/
def diagTwoOne : GL (Fin 2) ℚ :=
  ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- For `ρ = id : GL_2(ℚ) → GL_2(ℚ)`, `g = diag(2, 1)` acts on `ad ρ` by doubling the elementary
endomorphism `E₁₂` (`e₂ ↦ e₁`): `g E₁₂ g⁻¹ = 2 E₁₂`, not `E₁₂` (trivial action) nor `E₁₂ / 2`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-con-adjoint-representation. -/
theorem ad_ρ_diagTwoOne :
    (ad (MonoidHom.id (GL (Fin 2) ℚ))).ρ diagTwoOne (Matrix.toLin' !![0, 1; 0, 0]) =
      Matrix.toLin' !![0, 2; 0, 0] := by
  have hT : ∀ k : GL (Fin 2) ℚ, toRepresentation ℚ (MonoidHom.id (GL (Fin 2) ℚ)) k =
      Matrix.toLin' (k : Matrix (Fin 2) (Fin 2) ℚ) :=
    fun k ↦ LinearMap.ext fun v ↦ rfl
  change toRepresentation ℚ (MonoidHom.id (GL (Fin 2) ℚ)) diagTwoOne ∘ₗ
    Matrix.toLin' !![0, 1; 0, 0] ∘ₗ
      toRepresentation ℚ (MonoidHom.id (GL (Fin 2) ℚ)) diagTwoOne⁻¹ = _
  rw [hT, hT, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
  refine congrArg Matrix.toLin' ?_
  norm_num [diagTwoOne, Matrix.mul_fin_two]
  ext i
  fin_cases i <;> rfl

end Ad

end Matrix.GeneralLinearGroup

namespace Representation

open Matrix.GeneralLinearGroup

variable {G : Type} [Group G]

/-- Over `ℚ` with `d = 2`, the identity is not in `End⁰(M_ρ)` (its trace is `2`), and the
elementary endomorphism `E₁₂` is.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-con-adjoint-representation. -/
theorem traceZeroEnd_rat_two (ρ : G →* GL (Fin 2) ℚ) :
    LinearMap.id ∉ (traceZeroEnd (toRepresentation ℚ ρ)).toSubmodule ∧
      Matrix.toLin' !![0, 1; 0, 0] ∈ (traceZeroEnd (toRepresentation ℚ ρ)).toSubmodule := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' : LinearMap.trace ℚ (Fin 2 → ℚ) LinearMap.id = 0 := h
    rw [LinearMap.trace_id, Module.finrank_fin_fun] at h'
    norm_num at h'
  · change LinearMap.trace ℚ (Fin 2 → ℚ) (Matrix.toLin' !![0, 1; 0, 0]) = 0
    rw [Matrix.trace_toLin'_eq, Matrix.trace_fin_two]
    norm_num

/-- Over `𝔽₂` with `d = 2`, the identity is in `End⁰(M_ρ)`: its trace is `2 = 0`. So `End⁰` does
not complement the scalars when the characteristic divides `d`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-con-adjoint-representation. -/
theorem id_mem_traceZeroEnd_zmod_two (ρ : G →* GL (Fin 2) (ZMod 2)) :
    LinearMap.id ∈ (traceZeroEnd (toRepresentation (ZMod 2) ρ)).toSubmodule := by
  change LinearMap.trace (ZMod 2) (Fin 2 → ZMod 2) LinearMap.id = 0
  rw [LinearMap.trace_id, Module.finrank_fin_fun]
  exact CharP.cast_eq_zero (ZMod 2) 2

/-- `d = 0`: `End⁰(M_ρ)` is all of `End(M_ρ) = 0`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, p. 55.
Catalogue: nt-con-adjoint-representation. -/
theorem traceZeroEnd_fin_zero {R : Type} [CommRing R] (ρ : G →* GL (Fin 0) R) :
    (traceZeroEnd (toRepresentation R ρ)).toSubmodule = ⊤ :=
  Submodule.eq_top_iff'.2 fun f ↦ by
    rw [Subsingleton.elim f 0]
    exact zero_mem _

end Representation

namespace Matrix.GeneralLinearGroup

section Deformation

variable {R G : Type u} [CommRing R] [Group G] {d : ℕ}

/-- `ρ_ξ(g) = (1 + ε ξ(g)) ρ(g)` in `M_d(R[ε])`, `ξ(g)` through its matrix.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 66.
Catalogue: nt-con-infinitesimal-deformation-attached-to-a-cocycle. -/
theorem coe_infinitesimalDeformation (ρ : G →* GL (Fin d) R)
    (ξ : groupCohomology.cocycles₁ (ad ρ)) (g : G) :
    (infinitesimalDeformation ρ ξ g : Matrix (Fin d) (Fin d) (DualNumber R)) =
      (1 + (ε : DualNumber R) • (algebraMap R (DualNumber R)).mapMatrix
        (LinearMap.toMatrix' (ξ g))) *
        (algebraMap R (DualNumber R)).mapMatrix (ρ g : Matrix (Fin d) (Fin d) R) := by
  rw [add_mul, one_mul, smul_mul_assoc, ← map_mul]
  rfl

/-- `ρ_ξ` lifts `ρ`: `ρ_ξ mod ε = ρ`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 66.
Catalogue: nt-con-infinitesimal-deformation-attached-to-a-cocycle. -/
theorem map_fst_infinitesimalDeformation (ρ : G →* GL (Fin d) R)
    (ξ : groupCohomology.cocycles₁ (ad ρ)) (g : G) :
    map (TrivSqZeroExt.fstHom R R R).toRingHom (infinitesimalDeformation ρ ξ g) = ρ g := by
  ext i j
  simp only [AlgHom.toRingHom_eq_coe, infinitesimalDeformation, RingHom.mapMatrix_apply,
    TrivSqZeroExt.algebraMap_eq_inl, GeneralLinearGroup.map_apply, MonoidHom.coe_toHomUnits,
    MonoidHom.coe_mk, OneHom.coe_mk, add_apply, map_apply, smul_apply, smul_eq_mul,
    RingHom.coe_coe, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_mul, fst_eps, zero_mul, add_zero]

/-- `ξ = 0` gives the trivial deformation: `ρ_0 = GL_d(R → R[ε]) ∘ ρ`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 66.
Catalogue: nt-con-infinitesimal-deformation-attached-to-a-cocycle. -/
theorem infinitesimalDeformation_zero (ρ : G →* GL (Fin d) R) :
    infinitesimalDeformation ρ 0 = (map (algebraMap R (DualNumber R))).comp ρ := by
  have h0 : ∀ g, (0 : groupCohomology.cocycles₁ (ad ρ)) g = 0 := fun _ ↦ rfl
  ext g i j <;>
    simp only [infinitesimalDeformation, RingHom.mapMatrix_apply,
      TrivSqZeroExt.algebraMap_eq_inl, h0, map_zero, zero_mul, MonoidHom.coe_toHomUnits,
      MonoidHom.coe_mk, OneHom.coe_mk, add_apply, map_apply, smul_apply, zero_apply,
      smul_eq_mul, mul_zero, add_zero, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, MonoidHom.coe_comp, Function.comp_apply,
      GeneralLinearGroup.map_apply]

/-- The cocycle `ξ(n) = n · id` of `G = ℤ` (written multiplicatively) in `ad 1`, `d = 1`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 66.
Catalogue: nt-con-infinitesimal-deformation-attached-to-a-cocycle. -/
def xiAdd : groupCohomology.cocycles₁ (ad (1 : Multiplicative ℤ →* GL (Fin 1) ℤ)) :=
  ⟨fun g ↦ Multiplicative.toAdd g • LinearMap.id, (groupCohomology.mem_cocycles₁_iff _).2
    fun g h ↦ by
      have h1 : ∀ k, toRepresentation ℤ (1 : Multiplicative ℤ →* GL (Fin 1) ℤ) k =
          LinearMap.id := fun k ↦ LinearMap.ext fun v ↦ by
        change ((1 : Multiplicative ℤ →* GL (Fin 1) ℤ) k : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ v = v
        simp only [MonoidHom.one_apply, Units.val_one, one_mulVec]
      show Multiplicative.toAdd (g * h) • LinearMap.id =
        toRepresentation ℤ (1 : Multiplicative ℤ →* GL (Fin 1) ℤ) g ∘ₗ
          (Multiplicative.toAdd h • LinearMap.id) ∘ₗ
            toRepresentation ℤ (1 : Multiplicative ℤ →* GL (Fin 1) ℤ) g⁻¹ +
          Multiplicative.toAdd g • LinearMap.id
      rw [h1, h1, LinearMap.id_comp, LinearMap.comp_id, toAdd_mul, add_smul, add_comm]⟩

/-- For `ρ = 1 : ℤ → GL_1(ℤ)` and `ξ(n) = n`, `ρ_ξ(1) = 1 + ε`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 66.
Catalogue: nt-con-infinitesimal-deformation-attached-to-a-cocycle. -/
theorem infinitesimalDeformation_xiAdd :
    (infinitesimalDeformation (1 : Multiplicative ℤ →* GL (Fin 1) ℤ) xiAdd (.ofAdd 1) :
      Matrix (Fin 1) (Fin 1) (DualNumber ℤ)) 0 0 = 1 + (ε : DualNumber ℤ) := by
  have hx : (xiAdd (.ofAdd 1) : (Fin 1 → ℤ) →ₗ[ℤ] Fin 1 → ℤ) = LinearMap.id := by
    change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) • LinearMap.id = _
    rw [toAdd_ofAdd, one_smul]
  simp only [infinitesimalDeformation, MonoidHom.one_apply, Units.val_one,
    RingHom.mapMatrix_apply, eq_intCast, Int.cast_zero, Int.cast_one, Matrix.map_one, mul_one,
    Fin.isValue, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk, hx,
    LinearMap.toMatrix'_id, add_apply, one_apply_eq, smul_apply, smul_eq_mul]

end Deformation

end Matrix.GeneralLinearGroup
