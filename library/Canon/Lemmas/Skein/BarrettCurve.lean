/-
Barrett's rule on single curves and on systems of curves.
-/
import Canon.Skein.BarrettHom
import Canon.Lemmas.Skein.CurveClassUnionHom

/-!
# Barrett's rule on single simple closed curves

The Barrett homomorphism of a spin structure is prescribed on the classes of the systems of
disjoint simple closed curves.  The class of a system is the product of the classes of its
curves, so the rule for systems is equivalent to the rule for single curves: the class of a
simple closed curve `γ` goes to `-ξ(γ)` times its class.

## Main results

* `Skein.IsBarrettHom.apply_curveClass`: the rule on a single simple closed curve.
* `Skein.isBarrettHom_of_forall_curve`: the rule on single curves gives the rule on systems.
-/

open scoped Manifold ContDiff

namespace Skein

open Manifold Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [ConnectedSpace S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {v₀ : PuncturedTangentBundle I S}
  {ξ : Surface.SpinStructureB I S v₀}
  {B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
    SkeinModule (thickenedOrientation o) R (-1)}

/-- A Barrett homomorphism of the spin structure `ξ` sends the class of a simple closed curve
`γ` to `-ξ(γ)` times the class of `γ`: the case of a system of one curve. -/
theorem IsBarrettHom.apply_curveClass (hB : IsBarrettHom o ξ B) {γ : C(Circle, S)}
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hsm hreg)) :
    B (curveClass o R 1 (Set.range γ)) =
      -(((ξ.toMonoidHom g : ℤˣ) : ℤ) : R) • curveClass o R (-1) (Set.range γ) := by
  have h := hB 1 (fun _ => γ) (fun _ => hinj)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hsm) (fun _ => hreg)
    (fun _ => hint) (fun _ => g) (fun _ => hg)
  rw [Set.iUnion_const, Fin.prod_univ_one, pow_one, neg_one_mul] at h
  exact h

/-- A homomorphism of algebras which sends the class of every simple closed curve `γ` to
`-ξ(γ)` times the class of `γ` is a Barrett homomorphism of the spin structure `ξ`: the class of
a system of disjoint curves is the product of the classes of the curves. -/
theorem isBarrettHom_of_forall_curve
    (h : ∀ γ : C(Circle, S), Function.Injective γ →
      ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
        (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ g : FundamentalGroup (PuncturedTangentBundle I S) v₀,
          FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg) →
            B (curveClass o R 1 (Set.range γ)) =
              -(((ξ.toMonoidHom g : ℤˣ) : ℤ) : R) • curveClass o R (-1) (Set.range γ)) :
    IsBarrettHom o ξ B := by
  intro k γ hinj hd hsm hreg hint g hg
  rw [SkeinAlgebra.map_curveClass_iUnion o R B γ hinj hd hsm hreg hint
    (fun i => -(((ξ.toMonoidHom (g i) : ℤˣ) : ℤ) : R))
    (fun i => h (γ i) (hinj i) (hsm i) (hreg i) (hint i) (g i) (hg i))]
  congr 1
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

end Skein
