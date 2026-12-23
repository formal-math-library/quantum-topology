/-
The field theory of SL₃ with values in holomorphic symplectic varieties with scaling.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.ValueClass
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Trinion
import Canon.Lemmas.Supplements.MooreTachikawa.ScaledTheory
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlThree.Cap
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlThree.Trinion

/-!
# The field theory of `SL₃` in varieties with scaling

The morphisms of Moore and Tachikawa carry an action of `ℂ^×` that scales the symplectic form with
weight two.  The field theory of `SL₃` has such values: the closure of the smallest nilpotent orbit
of `E₆` is a cone and the group times the slice has the scaling of Kazhdan.  All values are glued
from these two, so it does not matter which singularities a holomorphic symplectic variety may have.

## Main results

* `Supplements.MooreTachikawa.exists_scaled_theory_specialLinear_three`: the theory of `SL₃`.
-/

noncomputable section

open CategoryTheory BordismB ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa
open FurtherTheorems.MooreTachikawa
open HamiltonianAlgebra (isomorphic_iff)

namespace Supplements.MooreTachikawa

/-- **The field theory of `SL₃`, whatever a holomorphic symplectic variety is.**  The cylinder goes
to `T*G` and the disc from the circle to the empty manifold to `G` times the Kostant slice; every
value has an action of `ℂ^×` that commutes with the groups and scales the symplectic form with
weight two.  Let `P` be any property of affine Poisson varieties that smooth symplectic ones have
and that isomorphic varieties, products and composites inherit.  If the value of the sphere with
three holes has it, the closure of the smallest nilpotent orbit of `E₆`, then all values have it. -/
theorem exists_scaled_theory_specialLinear_three :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ specialLinear 3)
        True,
      HamiltonianAlgebra.IsReducedFieldTheory (fun {_ _} f ↦ (Z f).underlying) False ∧
      (∃ u, HamiltonianAlgebra.IsCotangentAlong (Z (𝟙 BordismB.circle)).underlying u) ∧
      (∃ K, IsKostantSlice K ∧
        traceDual (!![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) ∈ K ∧
        ∃ S, HamiltonianAlgebra.IsSliceBundle K S ∧
          HamiltonianAlgebra.IsCapValue (fun {_ _} f ↦ (Z f).underlying) S) ∧
      HamiltonianAlgebra.IsPantsValue (fun {_ _} f ↦ (Z f).underlying) SlThree.pants ∧
      ∀ P : ∀ {A : Type} [CommRing A] [Algebra ℂ A], PoissonAlgebra ℂ A → Prop,
        HamiltonianAlgebra.IsSymplecticClass (specialLinear 3) P → P SlThree.pants.poisson →
          ∀ {M N : ClosedOrientedManifold 1} (W : M ⟶ N), P (Z W).poisson := by
  have := SlThree.smooth_functions
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_specialLinearGroup 3
  obtain ⟨D, hW, ⟨ε, hε⟩, hD⟩ := SlThree.exists_trinion_pants
  obtain ⟨Z, hZ, hfin, hcover, hval, hcap, -⟩ :=
    (D.family hμ).exists_isReducedFieldTheory_values hμ (D.family_value_cotangent hμ)
  have hS : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
      (Z f).poisson.IsHolomorphicSymplecticVariety := fun f ↦ by
    obtain ⟨hft, hred⟩ := hfin f
    exact ((hcover f).isHolonomic hμ).isHolomorphicSymplecticVariety
  have hs : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), HasScaling (Z f) := fun {M N} f ↦ by
    obtain ⟨V, rfl⟩ := Hom.exists_rep f
    obtain ⟨s, hs⟩ := hasScaling_surfaceValue (F := D.family hμ) (hasScaling_family
      (hW ▸ ⟨_, SlThreeTrinion.isScaling⟩) (SlThreeCap.exists_isScaling hε) hμ) (hval V)
    have h : HasScaling (twist (D.family hμ).involution
        (twist (D.family hμ).involution (Z (Hom.mk V)) Sum.isRight) Sum.isRight) :=
      ⟨s, hs.twist _ _⟩
    exact h.of_isomorphic (twist_twist_self _ _ _)
  choose s hs using @hs
  refine ⟨fun {M N} f ↦ scaled (Z f) (hS f) (hs f), ?_, ?_, ⟨_, (isSliceBundle_iff.1 hD).1,
    ⟨(0, 0), rfl⟩, D.cap, hD, ?_⟩, ?_, fun P hP h M N W ↦ GluingFamily.forall_value hP
      (Z := fun {M N} f ↦ scaled (Z f) (hS f) (hs f)) (F := D.family hμ) (dual := False)
      ?_ ?_ ?_ ?_ W⟩
  · simpa only [underlying_scaled] using hZ.of_imp False.elim
  · simpa only [underlying_scaled] using ⟨_, HamiltonianAlgebra.isCotangentValue_iff.1 hZ.1.1⟩
  · simpa only [underlying_scaled] using isCapValue_iff.2
      (isomorphic_trans
        (isomorphic_symm (D.family_value_cap hμ))
        (isCapValue_iff.1 hcap))
  · simpa only [underlying_scaled, hW] using D.isPantsValue hμ hval
  · simpa only [underlying_scaled] using hZ.of_imp False.elim
  · exact fun V ↦ by simpa only [underlying_scaled] using hval V
  · obtain ⟨e, he, -⟩ := isomorphic_iff.1 (D.family_value_cap hμ)
    have := D.finiteType_cap
    have := D.isReduced_cap
    exact hP.of_algEquiv_symm e he
      (hP.of_smooth hD.smooth (isHolonomic_sliceBundle hD).isHolomorphicSymplecticVariety)
  · obtain ⟨e, he, -⟩ := isomorphic_iff.1 (D.family_value_pants hμ)
    exact hP.of_algEquiv_symm e he (hW ▸ h)

end Supplements.MooreTachikawa
