import Canon.Lemmas.SatakeTheory.Existence.Spinor.CliffordMaps
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Products and images of vacuum lines

A vector of the Fock module of `L₀` killed by `L₁` is a map from the Fock module of `L₁`.  The
composites of these maps are products of vacuum lines, which are associative and are bijective when
spinors move the submodules to each other.  Semilinear isometries that take spinors to spinors take
vacuum lines and their products to each other.

## Main definitions

* `SatakeTheory.vacuumMulOf`: the product of two vacuum lines.
* `SatakeTheory.vacuumMap`: the map of vacuum lines of a semilinear isometry.

## Main results

* `SatakeTheory.IsSpinor.exists_vacuumEquiv`: the vacuum line of two submodules that a spinor moves to
  each other is free on it.
* `SatakeTheory.vacuumMulOf_assoc`, `SatakeTheory.bijective_vacuumMulOf`
* `SatakeTheory.IsSpinor.span_vacuumMap`: the image of a vacuum line generates the other.
* `SatakeTheory.vacuumMap_vacuumMulOf`: isometries keep products.
-/

open CliffordAlgebra TensorProduct

noncomputable section

namespace SatakeTheory

section Product

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}
  {L₀ L₁ L₂ : Submodule R V}

/-- **The vacuum line is free on a spinor.** -/
theorem IsSpinor.exists_vacuumEquiv [Invertible (2 : R)] {ρ : V ≃ₗ[R] V} {ν ε : Rˣ}
    {c : (CliffordAlgebra Q)ˣ} (h : IsSpinor Q ρ ν ε c) (h₀ : IsLagrangian Q L₀)
    (hL : L₀.map (ρ : V →ₗ[R] V) = L₁) : ∃ φ : R ≃ₗ[R] vacuumLine Q L₀ L₁,
      ∀ r, (φ r).1 = r • (c : CliffordAlgebra Q) • vacuum Q L₀ := by
  let φ := LinearMap.toSpanSingleton R (vacuumLine Q L₀ L₁) ⟨_, h.smul_vacuum_mem hL⟩
  refine ⟨.ofBijective φ ⟨?_, fun s => ?_⟩, fun r => rfl⟩
  · exact (injective_iff_map_eq_zero φ).2 fun r hr =>
      h₀.eq_zero_of_smul_smul_vacuum (congrArg Subtype.val hr)
  · obtain ⟨r, hr⟩ := h.exists_eq_smul hL h₀ s.2
    exact ⟨r, Subtype.ext hr.symm⟩

/-- The map of Fock modules that takes the vacuum to a vector killed by a submodule. -/
def vacuumHom (s : vacuumLine Q L₀ L₁) : FockModule Q L₁ →ₗ[CliffordAlgebra Q] FockModule Q L₀ :=
  (vectorIdeal Q L₁).liftQ (LinearMap.toSpanSingleton _ _ s.1) (Submodule.span_le.2 (by
    rintro _ ⟨l, hl, rfl⟩
    exact s.2 l hl))

theorem vacuumHom_vacuum (s : vacuumLine Q L₀ L₁) : vacuumHom s (vacuum Q L₁) = s.1 :=
  ((vectorIdeal Q L₁).liftQ_apply _ _).trans (one_smul _ s.1)

/-- The product of vectors of two vacuum lines, as the composite of the maps. -/
def vacuumMul : vacuumLine Q L₀ L₁ ⊗[R] vacuumLine Q L₁ L₂ →ₗ[R] vacuumLine Q L₀ L₂ :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun s t => ⟨vacuumHom s t.1, fun l hl => by rw [← map_smul, t.2 l hl, map_zero]⟩)
    (fun s s' t => Subtype.ext (by
      obtain ⟨y, hy⟩ := exists_smul_vacuum t.1
      simp [← hy, vacuumHom_vacuum]))
    (fun r s t => Subtype.ext (by
      obtain ⟨y, hy⟩ := exists_smul_vacuum t.1
      simp [← hy, vacuumHom_vacuum, smul_comm y r]))
    (fun s t t' => Subtype.ext (map_add _ _ _))
    (fun r s t => Subtype.ext ((vacuumHom s).map_smul_of_tower r t.1)))

variable {L₀' L₁' L₂' : Submodule R V}

/-- Vacuum lines of equal submodules have the product of the lines. -/
theorem exists_eq_vacuumMul (h₀ : L₀ = L₀') (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') :
    ∃ μ : vacuumLine Q L₀ L₁ ⊗[R] vacuumLine Q L₁' L₂ →ₗ[R] vacuumLine Q L₀' L₂',
      μ = h₀ ▸ h₁ ▸ h₂ ▸ vacuumMul :=
  ⟨_, rfl⟩

/-- The product of vectors of two vacuum lines of equal submodules. -/
def vacuumMulOf (h₀ : L₀ = L₀') (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') :
    vacuumLine Q L₀ L₁ ⊗[R] vacuumLine Q L₁' L₂ →ₗ[R] vacuumLine Q L₀' L₂' :=
  (exists_eq_vacuumMul h₀ h₁ h₂).choose

theorem vacuumMulOf_rfl :
    vacuumMulOf (Q := Q) (rfl : L₀ = L₀) (rfl : L₁ = L₁) (rfl : L₂ = L₂) = vacuumMul :=
  (exists_eq_vacuumMul rfl rfl rfl).choose_spec

/-- The product of the images of two vacua. -/
theorem coe_vacuumMulOf {h₀ : L₀ = L₀'} {h₁ : L₁ = L₁'} {h₂ : L₂ = L₂'} {s : vacuumLine Q L₀ L₁}
    {t : vacuumLine Q L₁' L₂} {c₁ c₂ : (CliffordAlgebra Q)ˣ} {a b : R}
    (hs : s.1 = a • (c₁ : CliffordAlgebra Q) • vacuum Q L₀)
    (ht : t.1 = b • (c₂ : CliffordAlgebra Q) • vacuum Q L₁') :
    (vacuumMulOf h₀ h₁ h₂ (s ⊗ₜ[R] t)).1 =
      (a * b) • ((c₂ * c₁ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) • vacuum Q L₀' := by
  subst h₀ h₁ h₂
  rw [vacuumMulOf_rfl]
  refine (congrArg (vacuumHom s) ht).trans (((vacuumHom s).map_smul_of_tower b _).trans ?_)
  rw [map_smul, vacuumHom_vacuum, hs, smul_comm (c₂ : CliffordAlgebra Q) a, smul_smul, smul_smul,
    mul_comm b a, Units.val_mul]

/-- Products of vectors of vacuum lines are associative. -/
theorem vacuumMulOf_assoc {L₃ M₀ M₁ M₂ M₃ N₀ N₃ : Submodule R V} {e₁ : L₀ = M₀}
    {e₂ : L₁ = L₁'} {e₃ : L₂ = M₂} {e₄ : M₀ = N₀} {e₅ : M₂ = L₂'} {e₆ : L₃ = N₃} {e₇ : L₁' = M₁}
    {e₈ : L₂ = L₂'} {e₉ : L₃ = M₃} {e₁₀ : L₀ = N₀} {e₁₁ : L₁ = M₁} {e₁₂ : M₃ = N₃}
    (x : vacuumLine Q L₀ L₁) (y : vacuumLine Q L₁' L₂) (z : vacuumLine Q L₂' L₃) :
    vacuumMulOf e₄ e₅ e₆ (vacuumMulOf e₁ e₂ e₃ (x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      vacuumMulOf e₁₀ e₁₁ e₁₂ (x ⊗ₜ[R] vacuumMulOf e₇ e₈ e₉ (y ⊗ₜ[R] z)) := by
  subst e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₉
  simp only [vacuumMulOf_rfl]
  refine Subtype.ext ?_
  change vacuumHom (vacuumMul (x ⊗ₜ[R] y)) z.1 = vacuumHom x (vacuumHom y z.1)
  obtain ⟨w, hw⟩ := exists_smul_vacuum z.1
  rw [← hw, map_smul, map_smul, map_smul, vacuumHom_vacuum, vacuumHom_vacuum]
  rfl

/-- **Products of vacuum lines are bijective** when spinors move the submodules to each other. -/
theorem bijective_vacuumMulOf [Invertible (2 : R)] {h₀ : L₀ = L₀'} {h₁ : L₁ = L₁'} {h₂ : L₂ = L₂'}
    (hL₀ : IsLagrangian Q L₀) (hL₁ : IsLagrangian Q L₁') {ρ ρ' : V ≃ₗ[R] V} {ν ν' ε ε' : Rˣ}
    {c c' : (CliffordAlgebra Q)ˣ} (hc : IsSpinor Q ρ ν ε c)
    (hρ : L₀.map (ρ : V →ₗ[R] V) = L₁) (hc' : IsSpinor Q ρ' ν' ε' c')
    (hρ' : L₁'.map (ρ' : V →ₗ[R] V) = L₂) :
    Function.Bijective (vacuumMulOf (Q := Q) h₀ h₁ h₂) := by
  obtain ⟨φ, hφ⟩ := hc.exists_vacuumEquiv hL₀ hρ
  obtain ⟨φ', hφ'⟩ := hc'.exists_vacuumEquiv hL₁ hρ'
  obtain ⟨ψ, hψ⟩ := (hc'.mul hc).exists_vacuumEquiv (L₁ := L₂') (h₀ ▸ hL₀) (by
    subst h₀ h₁ h₂ hρ hρ'
    exact Submodule.map_comp _ _ _)
  have h : vacuumMulOf h₀ h₁ h₂ ∘ₗ (TensorProduct.congr φ φ').toLinearMap =
      ψ.toLinearMap ∘ₗ (TensorProduct.lid R R).toLinearMap :=
    TensorProduct.ext' fun r s => Subtype.ext ((coe_vacuumMulOf (hφ r) (hφ' s)).trans (hψ _).symm)
  refine (Function.Bijective.of_comp_iff _ (TensorProduct.congr φ φ').bijective).1 ?_
  have h' := congrArg DFunLike.coe h
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at h'
  exact h' ▸ ψ.bijective.comp (TensorProduct.lid R R).bijective

end Product

section Map

variable {R R' V V' : Type*} [CommRing R] [CommRing R'] [AddCommGroup V] [Module R V]
  [AddCommGroup V'] [Module R' V'] {σ : R →+* R'} {Q : QuadraticForm R V} {Q' : QuadraticForm R' V'}

/-- A semilinear isometry that is the identity on vectors is the identity on a Fock module. -/
theorem fockMap_eq_self {σ : R →+* R} (g : V →ₛₗ[σ] V) (hg : ∀ x, Q (g x) = σ (Q x))
    (hσ : ∀ r, σ r = r) (h : ∀ x, g x = x) {L : Submodule R V} (hL : ∀ x ∈ L, g x ∈ L)
    (s : FockModule Q L) : fockMap g hg hL s = s := by
  obtain ⟨y, rfl⟩ := exists_smul_vacuum s
  rw [fockMap_smul_vacuum, show cliffordMap g hg = RingHom.id _ from cliffordHom_ext
    (fun x => by rw [cliffordMap_ι, h]; rfl) fun r => by rw [cliffordMap_algebraMap, hσ]; rfl]
  rfl

variable (g : V →ₛₗ[σ] V') (hg : ∀ x, Q' (g x) = σ (Q x)) {L₀ L₁ L₂ : Submodule R V}
  {L₀' L₁' L₂' : Submodule R' V'} (hL : ∀ x ∈ L₀, g x ∈ L₀')

section Comp

variable {R'' V'' : Type*} [CommRing R''] [AddCommGroup V''] [Module R'' V''] {σ' : R' →+* R''}
  {σ'' : R →+* R''} {Q'' : QuadraticForm R'' V''} {g' : V' →ₛₗ[σ'] V''}
  {hg' : ∀ x, Q'' (g' x) = σ' (Q' x)} {g'' : V →ₛₗ[σ''] V''} {hg'' : ∀ x, Q'' (g'' x) = σ'' (Q x)}

/-- Semilinear isometries compose on Clifford algebras. -/
theorem cliffordMap_cliffordMap (hσ : ∀ r, σ' (σ r) = σ'' r) (h : ∀ x, g' (g x) = g'' x)
    (y : CliffordAlgebra Q) : cliffordMap g' hg' (cliffordMap g hg y) = cliffordMap g'' hg'' y :=
  DFunLike.congr_fun (f := (cliffordMap g' hg').comp (cliffordMap g hg)) (cliffordHom_ext
    (fun x => by simp [cliffordMap_ι, h]) fun r => by simp [cliffordMap_algebraMap, hσ]) y

/-- Semilinear isometries compose on Fock modules. -/
theorem fockMap_fockMap {L₀'' : Submodule R'' V''} (hσ : ∀ r, σ' (σ r) = σ'' r)
    (h : ∀ x, g' (g x) = g'' x) (hL' : ∀ x ∈ L₀', g' x ∈ L₀'') (hL'' : ∀ x ∈ L₀, g'' x ∈ L₀'')
    (s : FockModule Q L₀) :
    fockMap g' hg' hL' (fockMap g hg hL s) = fockMap g'' hg'' hL'' s := by
  obtain ⟨y, rfl⟩ := exists_smul_vacuum s
  rw [fockMap_smul_vacuum, fockMap_smul_vacuum, fockMap_smul_vacuum,
    cliffordMap_cliffordMap g hg hσ h]

end Comp

/-- The map of vacuum lines of a semilinear isometry. -/
def vacuumMap (hm : ∀ s ∈ vacuumLine Q L₀ L₁, fockMap g hg hL s ∈ vacuumLine Q' L₀' L₁') :
    vacuumLine Q L₀ L₁ →ₛₗ[σ] vacuumLine Q' L₀' L₁' where
  toFun s := ⟨fockMap g hg hL s, hm s s.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r s := Subtype.ext (map_smulₛₗ (fockMap g hg hL) r s.1)

/-- Isometries keep products of vectors of vacuum lines. -/
theorem vacuumMap_vacuumMulOf {M₀ M₁ M₂ : Submodule R V} {M₀' M₁' M₂' : Submodule R' V'}
    {e₀ : L₀ = M₀} {e₁ : L₁ = M₁} {e₂ : L₂ = M₂} {e₀' : L₀' = M₀'} {e₁' : L₁' = M₁'}
    {e₂' : L₂' = M₂'} (h₁ : ∀ x ∈ L₀, g x ∈ L₀') (h₂ : ∀ x ∈ M₁, g x ∈ M₁')
    (h₃ : ∀ x ∈ M₀, g x ∈ M₀')
    (m₁ : ∀ s ∈ vacuumLine Q L₀ L₁, fockMap g hg h₁ s ∈ vacuumLine Q' L₀' L₁')
    (m₂ : ∀ s ∈ vacuumLine Q M₁ L₂, fockMap g hg h₂ s ∈ vacuumLine Q' M₁' L₂')
    (m₃ : ∀ s ∈ vacuumLine Q M₀ M₂, fockMap g hg h₃ s ∈ vacuumLine Q' M₀' M₂')
    (x : vacuumLine Q L₀ L₁) (y : vacuumLine Q M₁ L₂) :
    vacuumMap g hg h₃ m₃ (vacuumMulOf e₀ e₁ e₂ (x ⊗ₜ[R] y)) =
      vacuumMulOf e₀' e₁' e₂' (vacuumMap g hg h₁ m₁ x ⊗ₜ[R'] vacuumMap g hg h₂ m₂ y) := by
  subst e₀ e₁ e₂ e₀' e₁' e₂'
  simp only [vacuumMulOf_rfl]
  refine Subtype.ext ?_
  change fockMap g hg h₃ (vacuumHom x y.1) = vacuumHom (vacuumMap g hg h₁ m₁ x) (fockMap g hg h₂ y)
  obtain ⟨w, hw⟩ := exists_smul_vacuum y.1
  rw [← hw, map_smul (vacuumHom x), vacuumHom_vacuum, fockMap_smul_vacuum, fockMap_smul,
    map_smul (vacuumHom _), vacuumHom_vacuum]
  rfl

namespace IsSpinor

variable {ρ : V ≃ₗ[R] V} {ν ε : Rˣ} {c : (CliffordAlgebra Q)ˣ} {ρ' : V' ≃ₗ[R'] V'} {ν' ε' : R'ˣ}
  {c' : (CliffordAlgebra Q')ˣ}

/-- Isometries that take a spinor to a spinor take vacuum lines to each other. -/
theorem fockMap_mem (h₀ : IsLagrangian Q L₀) (h : IsSpinor Q ρ ν ε c)
    (hρ : L₀.map (ρ : V →ₗ[R] V) = L₁) (h' : IsSpinor Q' ρ' ν' ε' c')
    (hρ' : L₀'.map (ρ' : V' →ₗ[R'] V') = L₁')
    (hc : (c' : CliffordAlgebra Q') = cliffordMap g hg c) :
    ∀ s ∈ vacuumLine Q L₀ L₁, fockMap g hg hL s ∈ vacuumLine Q' L₀' L₁' := fun s hs => by
  obtain ⟨r, rfl⟩ := h.exists_eq_smul hρ h₀ hs
  rw [map_smulₛₗ, fockMap_smul_vacuum, ← hc]
  exact Submodule.smul_mem _ _ (h'.smul_vacuum_mem hρ')

/-- **The image of a vacuum line generates the other one.** -/
theorem span_vacuumMap (h₀ : IsLagrangian Q' L₀') (h : IsSpinor Q ρ ν ε c)
    (hρ : L₀.map (ρ : V →ₗ[R] V) = L₁) (h' : IsSpinor Q' ρ' ν' ε' c')
    (hρ' : L₀'.map (ρ' : V' →ₗ[R'] V') = L₁')
    (hc : (c' : CliffordAlgebra Q') = cliffordMap g hg c)
    (hm : ∀ s ∈ vacuumLine Q L₀ L₁, fockMap g hg hL s ∈ vacuumLine Q' L₀' L₁') :
    Submodule.span R' (Set.range (vacuumMap g hg hL hm)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun t => ?_
  obtain ⟨r, hr⟩ := h'.exists_eq_smul hρ' h₀ t.2
  have e : t = r • vacuumMap g hg hL hm ⟨_, h.smul_vacuum_mem hρ⟩ :=
    Subtype.ext <| hr.trans (congrArg (r • ·)
      ((congrArg (· • vacuum Q' L₀') hc).trans (fockMap_smul_vacuum g hg hL _).symm))
  exact e ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end IsSpinor

end Map

end SatakeTheory
