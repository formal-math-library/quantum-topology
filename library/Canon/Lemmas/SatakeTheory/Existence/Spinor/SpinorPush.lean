import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedLine
import Canon.Lemmas.SatakeTheory.Existence.Spinor.CliffordMaps
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorDeterminant

/-!
# Pullback of determinants of spinors

Along a change of parameters that preserves the quadratic forms the determinant of a spinor is
pulled back to the one of its image.

## Main results

* `SatakeTheory.IsSpinorDet.isPushedBy`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open CliffordAlgebra QuadraticMap exteriorPower LanglandsStatement LanglandsStatement.RankedDet
  LanglandsSpectral LanglandsTheory

namespace SatakeTheory

variable {R R' A A' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [CommRing A] [Algebra R A]
  [CommRing A'] [Algebra R' A'] {N₀ N₁ N₀' N₁' V V' : Type u} [AddCommGroup N₀] [Module A N₀]
  [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀']
  [IsScalarTower R' A' N₀'] [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁']
  [IsScalarTower R' A' N₁'] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R' V']
  {φ : A →+* A'} {f₀ : N₀ →ₛₗ[algebraMap R R'] N₀'} {f₁ : N₁ →ₛₗ[algebraMap R R'] N₁'} {J : Ideal A}
  {J' : Ideal A'} {Γ : Submodule A (N₀ × N₁)} {Γ' : Submodule A' (N₀' × N₁')}

/-- The determinants of maps that commute with a change of parameters correspond at a stage. -/
theorem IsDetOf.pushedAt (h : IsParamChange φ f₀ f₁ J J' Γ Γ') {r : N₀ →ₗ[R] N₁}
    {r' : N₀' →ₗ[R'] N₁'} (hr : ∀ x, r' (f₀ x) = f₁ (r x)) {ν : R} {ω : Family R J Γ}
    {ω' : Family R' J' Γ'} (hω : IsDetOf r ν ω) (hω' : IsDetOf r' (algebraMap R R' ν) ω')
    {s : Stage R J Γ} (hs : FixesStage r s.1.1)
    (hs' : FixesStage r' (imageStage (A' := A') f₀ f₁ s.1.1)) : h.PushedAt ω ω' s := by
  intro x y hxy
  let s' : Stage R' J' Γ' := ⟨(imageStage f₀ f₁ s.1.1, s.1.2), h.isStage_imageStage s⟩
  let π := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R
  let π' := (s'.1.1.map (LinearMap.snd A' N₀' N₁')).mkQ.restrictScalars R'
  let g : (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)) →ₛₗ[algebraMap R R']
      N₁' ⧸ s'.1.1.map (LinearMap.snd A' N₀' N₁') :=
    (((s.1.1.map (LinearMap.snd A N₀ N₁)).restrictScalars R).liftQ (π'.comp f₁) (by
        rintro _ ⟨p, hp, rfl⟩
        exact LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2
          ⟨_, Submodule.subset_span ⟨p, hp, rfl⟩, rfl⟩))).comp
      (Submodule.Quotient.restrictScalarsEquiv R
        (s.1.1.map (LinearMap.snd A N₀ N₁))).symm.toLinearMap
  have hg (v : N₁) : g (π v) = π' (f₁ v) := rfl
  have e := hω' s' hs' (semilinearMap (algebraMap R R') _ f₀ x)
  have e₁ : exteriorPower.map s.1.2 π y =
      exteriorPower.map s.1.2 π (ν • exteriorPower.map s.1.2 r x) := hxy.symm.trans (hω s hs x)
  have e₂ : semilinearMap (algebraMap R R') s.1.2 f₁ (exteriorPower.map s.1.2 r x) =
      exteriorPower.map s.1.2 r' (semilinearMap (algebraMap R R') s.1.2 f₀ x) :=
    (map_semilinearMap_comm r r' f₀ f₁ (fun v => (hr v).symm) x).symm
  refine e.trans (Eq.trans ?_ (map_semilinearMap_comm π π' f₁ g hg y).symm)
  rw [e₁, ← map_semilinearMap_comm π π' f₁ g hg]
  exact congrArg (exteriorPower.map s.1.2 π') ((congrArg _ e₂.symm).trans (map_smulₛₗ _ ν _).symm)

/-- **The determinant of a spinor is pulled back to the one of its image.** -/
theorem IsSpinorDet.isPushedBy [Invertible (2 : R)] [Invertible (2 : R')]
    (h : IsParamChange φ f₀ f₁ J J' Γ Γ') {Q : QuadraticForm R V} {Q' : QuadraticForm R' V'}
    {j₀ : N₀ →ₗ[R] V} {j₁ : N₁ →ₗ[R] V} {j₀' : N₀' →ₗ[R'] V'} {j₁' : N₁' →ₗ[R'] V'}
    (H : IsPolarised Q j₀ j₁ J Γ) (H' : IsPolarised Q' j₀' j₁' J' Γ')
    (hst : ∀ (s : Stage R J Γ) (t : Stage R' J' Γ'), ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧
      imageStage (A' := A') f₀ f₁ u.1.1 ≤ t.1.1)
    {g : V →ₛₗ[algebraMap R R'] V'} (hg : ∀ x, Q' (g x) = algebraMap R R' (Q x))
    (h₀ : ∀ x, j₀' (f₀ x) = g (j₀ x)) (h₁ : ∀ x, j₁' (f₁ x) = g (j₁ x))
    {c : (CliffordAlgebra Q)ˣ} {c' : (CliffordAlgebra Q')ˣ}
    (hc : (c' : CliffordAlgebra Q') = cliffordMap g hg c) {ω : rankedDetLine R J Γ}
    {ω' : rankedDetLine R' J' Γ'} (hω : IsSpinorDet Q j₀ j₁ c ω.1)
    (hω' : IsSpinorDet Q' j₀' j₁' c' ω'.1) : IsPushedBy f₀ f₁ ω.1 ω'.1 := by
  obtain ⟨ρ, ν, ε, r, s, hρ, hr, hω⟩ := hω
  obtain ⟨ρ', ν', ε', r', s', hρ', hr', hω'⟩ := hω'
  obtain ⟨hρg, hν⟩ := s.of_cliffordMap g hg s' hc
  have hrr (x : N₀) : r' (f₀ x) = f₁ (r x) := H'.injective₁ (by rw [hr', h₀, hρg, h₁, hr])
  rw [hν] at hω'
  exact H.nonempty.elim fun t => (H.exists_fixesStage s hr t).elim fun t ht =>
    H'.nonempty.elim fun t' => (H'.exists_fixesStage s' hr' t').elim fun t' ht' =>
    (hst t t').elim fun u hu => (h.isPushedBy_iff_pushedAt u).2
      (hω.pushedAt h hrr hω' (ht.2.mono hu.1) (ht'.2.mono hu.2))

end SatakeTheory
