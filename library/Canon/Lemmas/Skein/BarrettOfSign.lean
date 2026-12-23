/-
Barrett's isomorphism of a spin structure, from a sign of framed links.
-/
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.SignHom
import Canon.Surface.SpinStructure

/-!
# Barrett's isomorphism from a sign of framed links

Let `s` be a sign of the framed links of a thickened surface `S × ℝ` which is invariant under
isotopy, changes when a crossing is smoothed, does not change when a trivial framed knot is
added, is multiplicative for stacking and is `1` on the empty link.  Let `ξ` be a spin structure
of `S` such that the vertical band over every simple closed curve `γ` has the sign `-ξ(γ)`, with
`ξ(γ)` the value of the spin structure on the tangent lift of `γ`.  Then the change of sign of
the parameter given by `s` (`Skein.SkeinAlgebra.signHom`) is a surjective homomorphism of
algebras from the skein algebra at `-A` to the skein algebra at `A` which sends the class of
every simple closed curve `γ` to `-ξ(γ)` times its class: Barrett's isomorphism of `ξ`.

## Main results

* `Skein.SkeinAlgebra.exists_algHom_surjective_of_sign`: the homomorphism, with its values on the
  simple closed curves.
-/

open scoped Manifold ContDiff

namespace Skein

open Manifold Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [ConnectedSpace S]

/-- **Barrett's isomorphism from a sign of framed links.**  Let `s` be a sign of the framed links
of the thickened surface `S × ℝ` which is invariant under isotopy, changes when a crossing is
smoothed, does not change when a trivial framed knot is added, is multiplicative for stacking and
is `1` on the empty link; and let `ξ` be a spin structure of `S` such that the vertical band over
every simple closed curve `γ` has the sign `-ξ(γ)`.  Then for every parameter `A` there is a
surjective homomorphism of algebras from the skein algebra of `S` at `-A` to the skein algebra at
`A` which sends the class of every simple closed curve `γ` to `-ξ(γ)` times its class. -/
theorem SkeinAlgebra.exists_algHom_surjective_of_sign (o : Manifold.Orientation I S)
    (R : Type*) [CommRing R] (s : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) → ℤˣ)
    (hiso : ∀ L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), L.IsotopicB L' → s L = s L')
    (hflip : ∀ Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      IsSkeinTriple (thickenedOrientation o) Lp L0 Li → s L0 = -s Lp ∧ s Li = -s Lp)
    (htriv : ∀ L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      IsTrivialUnion (thickenedOrientation o) L L' → s L' = s L)
    (hstack : ∀ L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), s (L₁.stack L₂) = s L₁ * s L₂)
    (hempty : s ∅ = 1) {v₀ : PuncturedTangentBundle I S} (ξ : Surface.SpinStructureB I S v₀)
    (hvert : ∀ γ : C(Circle, S), Function.Injective γ →
      ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
        (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
          (K : Set (S × ℝ)) = Set.range γ ×ˢ Set.Icc (-1 : ℝ) 1 →
          ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
            FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg) →
              s K = -ξ.toMonoidHom h)
    (A : Rˣ) :
    ∃ β : SkeinAlgebra o R (-A) →ₐ[R] SkeinAlgebra o R A, Function.Surjective β ∧
      ∀ γ : C(Circle, S), Function.Injective γ →
        ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
          (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
          (∀ z, I.IsInteriorPoint (γ z)) →
          ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
            FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg) →
              β (curveClass o R (-A) (Set.range γ)) =
                -(((ξ.toMonoidHom h : ℤˣ) : ℤ) : R) • curveClass o R A (Set.range γ) := by
  have hA : A = - -A := (neg_neg A).symm
  refine ⟨signHom R s hiso hflip htriv hstack hempty (-A) A hA, fun x =>
    ⟨signHom R s hiso hflip htriv hstack hempty A (-A) rfl x,
      signHom_signHom R s hiso hflip htriv hstack hempty A (-A) rfl hA x⟩,
    fun γ hinj hγ hreg hint h hh => ?_⟩
  have hK := coe_ofSet_range_prod_Icc γ hinj hγ hreg hint (by norm_num : (-1 : ℝ) < 1)
  rw [signHom_curveClass R s hiso hflip htriv hstack hempty (-A) A hA hK,
    hvert γ hinj hγ hreg hint _ hK h hh, Units.val_neg, Int.cast_neg]

end Skein
