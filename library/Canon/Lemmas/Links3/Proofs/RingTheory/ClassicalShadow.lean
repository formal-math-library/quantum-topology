import Canon.Other.Proofs.Algebra.ClassicalShadow

/-!
# The variety of classical shadows

The variety of classical shadows of an algebra `A`, as the proofs use it, is Mathlib's maximal
spectrum of the centre of `A` with its Zariski topology.  The classical shadow of an irreducible
representation is the maximal ideal of the central elements that act as zero.

## Main results

* `Published3.Links.ClassicalShadow.classicalShadowVariety_eq`
* `Published3.Links.ClassicalShadow.exists_homeomorph`
* `Published3.Links.ClassicalShadow.mem_classicalShadow_iff`
-/

namespace Published3.Links.ClassicalShadow

variable (k A : Type*) [Field k] [Ring A] [Algebra k A]

/-- The variety of classical shadows is the maximal spectrum of the centre. -/
theorem classicalShadowVariety_eq :
    Canon.classicalShadowVariety k A = MaximalSpectrum (Subalgebra.center k A) :=
  rfl

/-- The two have the same points and the same topology: a homeomorphism keeps the maximal ideals. -/
theorem exists_homeomorph :
    ∃ e : Canon.classicalShadowVariety k A ≃ₜ MaximalSpectrum (Subalgebra.center k A),
      ∀ x, (e x).asIdeal = x.asIdeal :=
  ⟨Homeomorph.refl _, fun _ => rfl⟩

variable {k A}

/-- Over an algebraically closed field a central element is in the classical shadow of a
finite-dimensional irreducible representation exactly when it acts as zero. -/
theorem mem_classicalShadow_iff [IsAlgClosed k] (ρ : Canon.FinDimIrrep k A)
    (z : Subalgebra.center k A) :
    z ∈ (Canon.Irrep.classicalShadow (k := k) (A := A) ⟦ρ⟧).asIdeal ↔ ρ.rep (z : A) = 0 := by
  have h : Canon.IsCentralCharacter ρ.rep (Canon.Irrep.centralCharacter (k := k) (A := A) ⟦ρ⟧) :=
    (Classical.choose_spec ρ.existsUnique_isCentralCharacter).1
  have := Canon.nontrivial_of_isIrreducible ρ.isIrreducible
  rw [h z, map_eq_zero]
  rfl

end Published3.Links.ClassicalShadow
