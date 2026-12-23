/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.SmoothSystemInstances
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransportsOfSlices
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSystem

/-!
# Transports of pairs on the windows of graphs

In the system of smooth spaces, with the windows of graphs and the bottom classes of cohomology,
the transports of pairs exist as soon as, from some gap between the levels on, every pair of
objects has slices on its windows.

## Main results

* `SatakeTheory.hasFamilyTransports_windows`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake LanglandsSatake.SmoothSpace

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  {psi : PairingWindows.PsiFamily (systemMult ρ) (windowObj ρ P)}
  (he : PairingWindows.IsEvenFamily psi)
  (hn : PairingWindows.IsNaturalFamily (windowHom ρ P) psi)
  (ha : PairingWindows.IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)

include hG in
/-- **Transports of pairs on the windows of graphs**, from slices for every pair of objects. -/
theorem hasFamilyTransports_windows
    (hdata : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      PairingWindows.HasWindowSlices (k := k) (space := windowSpace ρ) (mult := systemMult ρ)
        (systemPoints k) (ρ.cohomology P γ) (windowObj ρ P) psi (systemBottom P ρ γ hγ) A B b c) :
    PairingWindows.HasFamilyTransports P ρ γ (isAssociativeMult_systemMult ρ) (psi := psi) he
      (by exact hn) (by exact ha) (systemBottom P ρ γ hγ) := by
  have : ∀ Q R : SmoothSpace k, IsIso ((systemPoints k).iota Q R) := isIso_systemPoints_iota
  have : ∀ {Q R S : SmoothSpace k} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S) (e : g ≫ f = h)
      (K : S.Modules), IsIso (((smoothPullbackSystem k).compMap g f h e).app K) :=
    fun g f h e K =>
      ((transferPullbackCompareIso g.map f.map (congrArg SmoothSpace.Hom.map e)).app K).isIso_hom
  exact PairingWindows.hasFamilyTransports_of_slices P ρ γ (isAssociativeMult_systemMult ρ) he
    (by exact hn) (by exact ha) (systemBottom P ρ γ hγ)
    (fun A => exists_bijective_windowBottom ρ γ hγ _ hG A) hdata

end SatakeTheory

end
