import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorDeterminant
import Canon.Lemmas.SatakeTheory.Existence.Spinor.VacuumProduct
import Mathlib.RingTheory.PicardGroup

/-!
# The square of a vacuum line

The square of the vacuum line of two lattices is their relative determinant: the square of the image
of the vacuum by a spinor goes to the determinant of the spinor.

## Main definitions

* `SatakeTheory.IsSpinorSquare Q j₀ j₁ d sq`: the map from the square takes squares to determinants.

## Main results

* `SatakeTheory.IsPolarised.exists_isSpinorSquare`: it exists and is bijective.
-/

noncomputable section

universe u

open CliffordAlgebra QuadraticMap LanglandsStatement LanglandsStatement.RankedDet TensorProduct

namespace SatakeTheory

/-- A free line with a generator of another line has its square identified with the latter. -/
theorem exists_lineSquare {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommMonoid P] [Module R P] [Module.Invertible R P] (φ : R ≃ₗ[R] M) {ω : P}
    (hω : ∀ η, ∃ b : R, η = b • ω) : ∃ sq : M ⊗[R] M →ₗ[R] P, Function.Bijective sq ∧
      ∀ a b, sq (φ a ⊗ₜ φ b) = (a * b) • ω := by
  refine ⟨LinearMap.toSpanSingleton R _ ω ∘ₗ ((TensorProduct.congr φ.symm φ.symm).trans
    (TensorProduct.lid R R)).toLinearMap, ?_, fun a b => ?_⟩
  · rw [LinearMap.coe_comp]
    refine (Module.Invertible.bijective_of_surjective fun η => ?_).comp (LinearEquiv.bijective _)
    exact (hω η).imp fun b hb => hb.symm
  · change (φ.symm (φ a) * φ.symm (φ b)) • ω = _
    rw [φ.symm_apply_apply, φ.symm_apply_apply]

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ V : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V} {j₀ : N₀ →ₗ[R] V} {j₁ : N₁ →ₗ[R] V} {J : Ideal A}
  {Γ : Submodule A (N₀ × N₁)}

/-- The map takes products of images of the vacuum by a spinor to multiples of the determinant. -/
def IsSpinorSquare (Q : QuadraticForm R V) (j₀ : N₀ →ₗ[R] V) (j₁ : N₁ →ₗ[R] V) {P : Type*}
    [AddCommMonoid P] [Module R P] (d : P → Family R J Γ)
    (sq : vacuumLine Q (LinearMap.range j₀) (LinearMap.range j₁) ⊗[R]
      vacuumLine Q (LinearMap.range j₀) (LinearMap.range j₁) →ₗ[R] P) : Prop :=
  ∀ (c : (CliffordAlgebra Q)ˣ) (ω : P), IsSpinorDet Q j₀ j₁ c (d ω) →
    ∀ (s t : vacuumLine Q (LinearMap.range j₀) (LinearMap.range j₁)) (a b : R),
      s.1 = a • (c : CliffordAlgebra Q) • vacuum Q _ →
        t.1 = b • (c : CliffordAlgebra Q) • vacuum Q _ → sq (s ⊗ₜ t) = (a * b) • ω

/-- A spinor as a multiple of another with the same target. -/
theorem IsSpinorDet.exists_smul_vacuum_eq [Invertible (2 : R)] (H : IsPolarised Q j₀ j₁ J Γ)
    {ρ : V ≃ₗ[R] V} {ν ε : Rˣ} {c c' : (CliffordAlgebra Q)ˣ} (h : IsSpinor Q ρ ν ε c)
    (hρ : (LinearMap.range j₀).map (ρ : V →ₗ[R] V) = LinearMap.range j₁) {ω : Family R J Γ}
    (h' : IsSpinorDet Q j₀ j₁ c' ω) : ∃ r : R, (c' : CliffordAlgebra Q) • vacuum Q _ =
      r • (c : CliffordAlgebra Q) • vacuum Q (LinearMap.range j₀) := by
  obtain ⟨_, _, _, _, s, h', -⟩ := h'
  exact h.exists_eq_smul hρ H.isLagrangian (s.smul_vacuum_mem h')

/-- A spinor has a determinant in every line of determinants. -/
theorem IsPolarised.exists_isSpinorDet_of_equiv [Invertible (2 : R)] (H : IsPolarised Q j₀ j₁ J Γ)
    {P : Type*} [AddCommGroup P] [Module R P] {d : P → Family R J Γ}
    (hd : ∃ E : P ≃ₗ[R] rankedDetLine R J Γ, ∀ ω, (E ω).1 = d ω) {ρ : V ≃ₗ[R] V} {ν ε : Rˣ}
    {c : (CliffordAlgebra Q)ˣ} (h : IsSpinor Q ρ ν ε c)
    (hρ : (LinearMap.range j₀).map (ρ : V →ₗ[R] V) = LinearMap.range j₁) :
    ∃ ω, IsSpinorDet Q j₀ j₁ c (d ω) := by
  obtain ⟨E, hE⟩ := hd
  obtain ⟨ω, hω⟩ := H.exists_isSpinorDet h hρ
  refine ⟨E.symm ω, ?_⟩
  rwa [← hE, E.apply_symm_apply]

/-- The square exists and is bijective, for every line of determinants. -/
theorem IsPolarised.exists_isSpinorSquare [Invertible (2 : R)] (H : IsPolarised Q j₀ j₁ J Γ)
    {P : Type*} [AddCommGroup P] [Module R P] [Module.Invertible R P] {d : P → Family R J Γ}
    (hd : ∃ E : P ≃ₗ[R] rankedDetLine R J Γ, ∀ ω, (E ω).1 = d ω) {ρ : V ≃ₗ[R] V} {ν ε : Rˣ}
    {c : (CliffordAlgebra Q)ˣ} (h : IsSpinor Q ρ ν ε c)
    (hρ : (LinearMap.range j₀).map (ρ : V →ₗ[R] V) = LinearMap.range j₁) :
    ∃ sq : vacuumLine Q (LinearMap.range j₀) (LinearMap.range j₁) ⊗[R]
      vacuumLine Q (LinearMap.range j₀) (LinearMap.range j₁) →ₗ[R] P,
      Function.Bijective sq ∧ IsSpinorSquare Q j₀ j₁ d sq := by
  obtain ⟨ω, hω⟩ := H.exists_isSpinorDet_of_equiv hd h hρ
  obtain ⟨E, hE⟩ := hd
  obtain ⟨φ, hφ⟩ := h.exists_vacuumEquiv H.isLagrangian hρ
  rw [← hE] at hω
  obtain ⟨sq, hsq, hsq'⟩ := exists_lineSquare φ (ω := ω) fun η =>
    (hω.exists_eq_smul H (E η)).imp fun b hb => E.injective (hb.trans (map_smul E b ω).symm)
  refine ⟨sq, hsq, fun c' ω' hω' s t a b hs ht => ?_⟩
  rw [← hE] at hω'
  obtain ⟨r, hr⟩ := hω'.exists_smul_vacuum_eq H h hρ
  have key {s : vacuumLine Q (LinearMap.range j₀) (LinearMap.range j₁)} {a : R}
      (hs : s.1 = a • (c' : CliffordAlgebra Q) • vacuum Q _) : s = φ (a * r) :=
    Subtype.ext (by rw [hs, hr, hφ, smul_smul])
  have e : ω' = (r * r) • ω := E.injective
    ((IsSpinorDet.eq_sq_smul H hω hω' hr).trans (map_smul E _ ω).symm)
  rw [key hs, key ht, hsq', e, smul_smul, mul_mul_mul_comm]

end SatakeTheory
