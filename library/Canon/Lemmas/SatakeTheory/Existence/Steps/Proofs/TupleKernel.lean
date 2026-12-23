import Canon.Lemmas.SatakeTheory.Existence.Steps.NilpotentKernel
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.SheafMaps

/-!
# Sheaves over tuples of colours that vanish on a map of spaces

## Main results

* `SatakeTheory.isNilpotentClass_tuplePullbackHo`: the morphisms of sheaves over a tuple of colours
  that vanish on a map of spaces are nilpotent when they are so at each colour.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry LanglandsStatement LanglandsSpectral

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) (hV' : leftFibrations (lift ω' a')) {g : V' ⟶ V}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') [InnerFibration (sheafFamily.proj ω a)]
  [InnerFibration (sheafFamily.proj ω' a')]

/-- **The morphisms of sheaves over a tuple of colours that vanish on a map of spaces** are
nilpotent when they are so at each colour. -/
theorem isNilpotentClass_tuplePullbackHo {Y : FactorisationOperad.{u + 1}}
    (h : ∀ i, IsNilpotentClass (kernelClass (colourPullbackHo hV hV' hω ha Y i))) :
    IsNilpotentClass (kernelClass (tuplePullbackHo hω ha Y)) := by
  have : (Functor.pi' (colourSheafHo hV Y)).IsEquivalence := isEquivalence_pi'_colourSheaf hV Y
  have h₀ (i) : IsExactFunctor (colourSheafHo hV Y i) :=
    StableHomotopy.isExactFunctor_map.{u, u + 1} (preservesSmallColimits_colourSheaf hV Y i)
  have h₀' (i) : IsExactFunctor (colourSheafHo hV' Y i) :=
    StableHomotopy.isExactFunctor_map.{u, u + 1} (preservesSmallColimits_colourSheaf hV' Y i)
  refine .of_forall (F := colourSheafHo hV Y) h (fun i M N φ hφ => ?_) fun M N φ hφ =>
    (Functor.pi' (colourSheafHo hV Y)).map_injective (funext fun i =>
      (hφ i).trans ((h₀ i).map_zero M N).symm)
  obtain ⟨j⟩ := nonempty_tuplePullbackHo_comp hV hV' hω ha Y i
  refine (NatIso.naturality_1 j φ).symm.trans ?_
  rw [Functor.comp_map, hφ, (h₀' i).map_zero, zero_comp, comp_zero]

end SatakeTheory
