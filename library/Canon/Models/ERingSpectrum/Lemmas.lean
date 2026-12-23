import Canon.Models.ERingSpectrum.Claims

noncomputable section

universe u

namespace ERingSpectrum

open CategoryTheory Opposite TopPair TensorProduct

section FlatId

variable (A : MultiplicativeCohomologyTheory.{u})

/-- `πₙA` as a `π₀A`-module and `πₙ` of `A` restricted along its identity are the same module. -/
def restrictIdEquiv (n : ℤ) :
    A.self.coeff n ≃ₗ[A.coeff 0] (restrict (𝟙 A)).coeff n where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `π₀A` as a module over itself is `π₀` of `A` restricted along its identity. -/
def restrictIdEquivZero : A.coeff 0 ≃ₗ[A.coeff 0] (restrict (𝟙 A)).coeff 0 where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity of an `E∞`-ring is flat. -/
theorem homIsFlat_id : HomIsFlat (𝟙 A) := by
  refine ⟨Module.Flat.of_linearEquiv (restrictIdEquivZero A).symm, fun n => ?_⟩
  refine ⟨(TensorProduct.congr (LinearEquiv.refl _ _) (restrictIdEquivZero A).symm).trans
    ((TensorProduct.rid _ _).trans (restrictIdEquiv A n)), fun a x => ?_⟩
  change A.mul _ (zero_add n) x a = A.mul _ (add_zero n) a x
  rw [A.mul_comm _ (add_zero n) (zero_add n) a x, mul_zero, Int.negOnePow_zero, Units.val_one,
    one_smul]

end FlatId

section FlatComp

variable {A B C : MultiplicativeCohomologyTheory.{u}}

/-- The `π₀` clause of flatness is stable under composition. -/
theorem flat_pi0_comp (φ : A ⟶ B) (ψ : B ⟶ C)
    (hφ : Module.Flat (A.coeff 0) ((restrict φ).coeff 0))
    (hψ : Module.Flat (B.coeff 0) ((restrict ψ).coeff 0)) :
    Module.Flat (A.coeff 0) ((restrict (φ ≫ ψ)).coeff 0) := by
  let _ : Algebra (A.coeff 0) (B.coeff 0) := (pi0Map φ).toAlgebra
  have _ : Module.Flat (A.coeff 0) (B.coeff 0) := hφ
  let _ : Module (B.coeff 0) ((restrict (φ ≫ ψ)).coeff 0) :=
    inferInstanceAs (Module (B.coeff 0) ((restrict ψ).coeff 0))
  have _ : Module.Flat (B.coeff 0) ((restrict (φ ≫ ψ)).coeff 0) := hψ
  have _ : IsScalarTower (A.coeff 0) (B.coeff 0) ((restrict (φ ≫ ψ)).coeff 0) :=
    ⟨fun r s t => by
      change C.mul _ (zero_add 0) (ψ.toHom.app 0 _ (B.mul _ (add_zero 0) (φ.toHom.app 0 _ r) s)) t
        = C.mul _ (zero_add 0) (ψ.toHom.app 0 _ (φ.toHom.app 0 _ r))
          (C.mul _ (zero_add 0) (ψ.toHom.app 0 _ s) t)
      rw [ψ.map_mul]
      exact C.mul_assoc _ _ _ _ _ _ _ t⟩
  exact Module.Flat.trans (A.coeff 0) (B.coeff 0) _

end FlatComp

section TensorComp

/-- `FlatIdCompStatement` follows from the tensor clause of composites. -/
theorem flatIdComp_of_tensorComp (A : MultiplicativeCohomologyTheory.{u})
    (h : ∀ {B C : MultiplicativeCohomologyTheory.{u}} (φ : A ⟶ B) (ψ : B ⟶ C),
      TensorCompStatement φ ψ) : FlatIdCompStatement A :=
  ⟨homIsFlat_id A, fun φ ψ hφ hψ => ⟨flat_pi0_comp φ ψ hφ.1 hψ.1, h φ ψ hφ hψ⟩⟩

variable {A B C : MultiplicativeCohomologyTheory.{u}}

/-- The tensor clause of flatness holds for every composite of flat maps. -/
theorem tensorComp (φ : A ⟶ B) (ψ : B ⟶ C) : TensorCompStatement φ ψ := by
  intro hφ hψ n
  obtain ⟨eφ, heφ⟩ := hφ.2 n
  obtain ⟨eψ, heψ⟩ := hψ.2 n
  let _ : Algebra (A.coeff 0) (B.coeff 0) := (pi0Map φ).toAlgebra
  let _ : Module (B.coeff 0) ((restrict (φ ≫ ψ)).coeff 0) :=
    inferInstanceAs (Module (B.coeff 0) ((restrict ψ).coeff 0))
  have _ : IsScalarTower (A.coeff 0) (B.coeff 0) ((restrict (φ ≫ ψ)).coeff 0) :=
    ⟨fun r s t => by
      change C.mul _ (zero_add 0) (ψ.toHom.app 0 _ (B.mul _ (add_zero 0) (φ.toHom.app 0 _ r) s)) t
        = C.mul _ (zero_add 0) (ψ.toHom.app 0 _ (φ.toHom.app 0 _ r))
          (C.mul _ (zero_add 0) (ψ.toHom.app 0 _ s) t)
      rw [ψ.map_mul]
      exact C.mul_assoc _ _ _ _ _ _ _ t⟩
  let _ : Module (B.coeff 0) ((restrict (φ ≫ ψ)).coeff n) :=
    inferInstanceAs (Module (B.coeff 0) ((restrict ψ).coeff n))
  have _ : IsScalarTower (A.coeff 0) (B.coeff 0) ((restrict (φ ≫ ψ)).coeff n) :=
    ⟨fun r s t => by
      change C.mul _ (zero_add n) (ψ.toHom.app 0 _ (B.mul _ (add_zero 0) (φ.toHom.app 0 _ r) s)) t
        = C.mul _ (zero_add n) (ψ.toHom.app 0 _ (φ.toHom.app 0 _ r))
          (C.mul _ (zero_add n) (ψ.toHom.app 0 _ s) t)
      rw [ψ.map_mul]
      exact C.mul_assoc _ _ _ _ _ _ _ t⟩
  let _ : Module (B.coeff 0) ((restrict φ).coeff n) :=
    inferInstanceAs (Module (B.coeff 0) (B.self.coeff n))
  let f1 : B.coeff 0 ⊗[A.coeff 0] A.self.coeff n ≃ₗ[A.coeff 0] (restrict φ).coeff n :=
    (TensorProduct.comm _ _ _).trans eφ
  have hf1 : ∀ (s : B.coeff 0) (a : A.self.coeff n),
      f1 (s ⊗ₜ a) = B.mul _ (add_zero n) (φ.toHom.app n _ a) s := fun s a => heφ a s
  let g1 : B.coeff 0 ⊗[A.coeff 0] A.self.coeff n ≃ₗ[B.coeff 0] (restrict φ).coeff n :=
    { f1 with
      map_smul' := fun s x => by
        induction x using TensorProduct.induction_on with
        | zero =>
          change f1 (s • 0) = s • f1 0
          rw [smul_zero, map_zero, smul_zero]
        | add x y hx hy =>
          simp only [smul_add, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
            LinearEquiv.coe_coe, map_add] at hx hy ⊢
          rw [hx, hy]
        | tmul t a =>
          change f1 ((s * t) ⊗ₜ a) = s • f1 (t ⊗ₜ a)
          rw [hf1, hf1]
          change B.mul _ (add_zero n) (φ.toHom.app n _ a) (B.mul _ (add_zero 0) s t) =
            B.mul _ (zero_add n) s (B.mul _ (add_zero n) (φ.toHom.app n _ a) t)
          rw [show B.mul _ (add_zero 0) s t = B.mul _ (add_zero 0) t s from mul_comm s t,
            ← B.mul_assoc _ (add_zero n) (add_zero n) (add_zero 0) (add_zero n),
            B.mul_comm _ (add_zero n) (zero_add n), mul_zero, Int.negOnePow_zero,
            Units.val_one, one_smul] }
  let g2 : (restrict (φ ≫ ψ)).coeff 0 ⊗[B.coeff 0] (restrict φ).coeff n ≃ₗ[B.coeff 0]
      (restrict (φ ≫ ψ)).coeff n :=
    (TensorProduct.comm _ _ _).trans eψ
  let E : (restrict (φ ≫ ψ)).coeff 0 ⊗[A.coeff 0] A.self.coeff n ≃ₗ[B.coeff 0]
      (restrict (φ ≫ ψ)).coeff n :=
    (AlgebraTensorModule.cancelBaseChange (A.coeff 0) (B.coeff 0) (B.coeff 0)
      ((restrict (φ ≫ ψ)).coeff 0) (A.self.coeff n)).symm.trans
      ((TensorProduct.congr (LinearEquiv.refl _ _) g1).trans g2)
  refine ⟨(TensorProduct.comm _ _ _).trans (E.restrictScalars (A.coeff 0)), fun a t => ?_⟩
  have h1 : g1 ((1 : B.coeff 0) ⊗ₜ a) = φ.toHom.app n _ a := by
    change f1 ((1 : B.coeff 0) ⊗ₜ a) = _
    rw [hf1]
    exact B.mul_one _ (add_zero n) _
  change g2 (t ⊗ₜ g1 ((1 : B.coeff 0) ⊗ₜ a)) = _
  rw [h1]
  exact heψ (φ.toHom.app n _ a) t

/-- The identity of an `E∞`-ring is flat, and a composite of flat maps is flat. -/
theorem flatIdComp (A : MultiplicativeCohomologyTheory.{u}) : FlatIdCompStatement A :=
  flatIdComp_of_tensorComp A fun φ ψ => tensorComp φ ψ

end TensorComp

/-- The basis statement holds for every `E∞`-ring (Mathlib's Zariski topology). -/
theorem basisStatement (A : MultiplicativeCohomologyTheory.{u}) : BasisStatement A :=
  ⟨PrimeSpectrum.isTopologicalBasis_basic_opens, PrimeSpectrum.basicOpen_one,
    PrimeSpectrum.basicOpen_mul⟩

/-- Characterisation (1) implies that `f` is inverted, for every map of `E∞`-rings. -/
theorem invertsOfIsLocalization {A B : MultiplicativeCohomologyTheory.{u}} (ι : A ⟶ B)
    (f : A.coeff 0) : InvertsOfIsLocalizationStatement ι f := fun h => by
  let _ := (pi0Map ι).toAlgebra
  have := h.pi0
  exact IsLocalization.Away.algebraMap_isUnit f

/-- Two localizations of `A` at `f` have isomorphic `π₀` under `π₀A`, for every `E∞`-ring. -/
theorem localizationPi0Unique (A : MultiplicativeCohomologyTheory.{u}) (f : A.coeff 0) :
    LocalizationPi0UniqueStatement A f := fun L L' => by
  let _ := (pi0Map L.map).toAlgebra
  let _ := (pi0Map L'.map).toAlgebra
  have := L.isLocalization.pi0
  have := L'.isLocalization.pi0
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers f) (L.obj.coeff 0)
    (L'.obj.coeff 0)).toRingEquiv, RingHom.ext fun a => ?_⟩
  exact (IsLocalization.algEquiv (Submonoid.powers f) (L.obj.coeff 0)
    (L'.obj.coeff 0)).commutes a

/-- A connective cover induces a homeomorphism `Spec τ≥0 A ≃ Spec A` matching the basic opens. -/
theorem coverSpec (A : MultiplicativeCohomologyTheory.{u}) (C : CoverMap A) :
    CoverSpecStatement A C := by
  have hb : Function.Bijective (pi0Map C.map) := C.bijective 0 le_rfl
  let r : C.cover.coeff 0 ≃+* A.coeff 0 := RingEquiv.ofBijective (pi0Map C.map) hb
  refine ⟨PrimeSpectrum.homeomorphOfRingEquiv r, fun f => Set.ext fun p => ?_⟩
  refine not_congr ?_
  refine Ideal.mem_comap.trans ?_
  have key : (r.symm : A.coeff 0 →+* C.cover.coeff 0) (pi0Map C.map f) = f :=
    r.symm_apply_apply f
  rw [key]

/-- Two localizations of `A` at `f` have isomorphic `πₙ` under `πₙA`, for every `n`. -/
theorem localizationPiUnique (A : MultiplicativeCohomologyTheory.{u}) (f : A.coeff 0) :
    LocalizationPiUniqueStatement A f := fun L L' n => by
  have : IsLocalizedModule (Submonoid.powers f) (piMap L.map n) := L.isLocalization.pi n
  have : IsLocalizedModule (Submonoid.powers f) (piMap L'.map n) := L'.isLocalization.pi n
  refine ⟨IsLocalizedModule.linearEquiv (Submonoid.powers f) (piMap L.map n) (piMap L'.map n),
    LinearMap.ext fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact IsLocalizedModule.linearEquiv_apply (Submonoid.powers f) (piMap L.map n)
    (piMap L'.map n) x

/-- The clause `pi` of characterisation (1) at `n = 0` gives the clause `pi0`: the `π₀A`-linear
map `π₀A → π₀L` is a localization of modules away from `f` exactly when the ring map is a
localization away from `f`. -/
theorem isLocalization_pi0_of_pi {A B : MultiplicativeCohomologyTheory.{u}} (ι : A ⟶ B)
    (f : A.coeff 0) (h : IsLocalizedModule.Away f (piMap ι 0)) :
    letI := (pi0Map ι).toAlgebra; _root_.IsLocalization.Away f (B.coeff 0) := by
  let _ := (pi0Map ι).toAlgebra
  exact (isLocalizedModule_iff_isLocalization' (Submonoid.powers f) (B.coeff 0)).mp h

end ERingSpectrum
