import Canon.AlgebraicTopology.StableHomotopy.SuperLine

/-!
# Homotopy fixed point spectra from the adjunction

A right adjoint of the trivial-action functor `ho S ⥤ ho Sh_{ℤ/2}`, such as the homotopy fixed
point functor, has a counit, and its value at a spectrum `X` with an involution exhibits a spectrum
as the homotopy fixed points of `X`. So every `X` has a homotopy fixed point spectrum, and for
every spectrum `J` the pullback map `J → (J^γ ∧ S^{σ-1})^{hℤ/2}` exists.

See more: Freed–Hopkins, §6.2.1 and (6.44).
-/

open CategoryTheory

namespace GSpectrum

variable {R : BorelHomotopyCategory.{0} ℤˣ ⥤ SequentialSpectrum.HomotopyCategory.{0}}

/-- Every spectrum with an involution has a homotopy fixed point spectrum, exhibited by the counit
of the adjunction with the trivial action. -/
theorem exists_isHomotopyFixedPointSpectrum (adj : Action.trivialHomotopyFunctor ℤˣ ⊣ R)
    (X : GSpectrum.{0} ℤˣ) : ∃ (F : SequentialSpectrum.{0})
      (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) X), IsHomotopyFixedPointSpectrum ev :=
  ⟨(R.obj ((toBorelHomotopyCategory ℤˣ).obj X)).as.obj, adj.counit.app _, fun A =>
    (funext fun f => adj.homEquiv_counit (g := f) :
      ⇑(adj.homEquiv (SequentialSpectrum.toHomotopyCategory.obj A)
        ((toBorelHomotopyCategory ℤˣ).obj X)).symm = _) ▸ Equiv.bijective _⟩

/-- For every spectrum `J` the pullback map to the homotopy fixed points of `J^γ ∧ S^{σ-1}`
exists. -/
theorem exists_isPullbackToHermitian (adj : Action.trivialHomotopyFunctor ℤˣ ⊣ R)
    (J : SequentialSpectrum.{0}) : ∃ (F : SequentialSpectrum.{0})
      (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F)
        (deltaTwist (gammaTwist ((trivial ℤˣ).obj J))))
      (f : SequentialSpectrum.HomotopyClasses J F), IsPullbackToHermitian ev f :=
  have ⟨F, ev, h⟩ := exists_isHomotopyFixedPointSpectrum adj
    (deltaTwist (gammaTwist ((trivial ℤˣ).obj J)))
  have ⟨f, hf⟩ := (h J).2 (barStarClass J)
  ⟨F, ev, f, h, hf⟩

end GSpectrum
