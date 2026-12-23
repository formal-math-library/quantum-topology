/-
The skein module at `A = -1` is the skein algebra of the fundamental group.
-/
import Canon.Lemmas.Skein.CharacterRing.Inverse
import Canon.Lemmas.Skein.CharacterRing.Unknot
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.Homotopy.Invariance
import Canon.Lemmas.Skein.Homotopy.Relation
import Canon.Lemmas.Skein.Homotopy.TraceMap

/-!
# The skein module at `A = -1` is the skein algebra of the fundamental group

For a connected oriented 3-manifold `M`, the Kauffman bracket skein module of `M` over `ℂ` at
`A = -1` is isomorphic to the skein algebra of the group `π₁(M, x)`, a framed knot going to the
class `-[γ]` of an element `γ` represented by its core curve (Przytycki–Sikora, Theorem 2.8).

`Skein.exists_linearEquiv_groupSkeinAlgebra_of` derives the isomorphism from five topological
facts.  This file puts them in:

* the linear map from the skein module to the skein algebra of the group
  (`Skein.exists_linearMap_traceLike`, applied to the classes `[γ]`, which satisfy the trace
  identities by the definition of the skein algebra of a group);
* the realisation of finite families of elements of the fundamental group by framed links
  (`Skein.Homotopy.exists_hasCores_representsLoop`, from the density of embedded knots);
* the invariance of the class of a framed link at `A = -1` under free homotopies of its core
  curves (`Skein.Homotopy.mk_eq_of_hasCores_of_homotopic`);
* the factor `-2` of a trivial component (`Skein.exists_hasCoreClasses_one_cons_neg_one`);
* the skein triple of framed links with core classes `g, h, s`, then `g h, s` and `g h⁻¹, s`
  (`Skein.Homotopy.exists_hasCoreClasses_skein_triple`).

## Main results

* `Skein.exists_linearEquiv_groupSkeinAlgebra`: the isomorphism.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

open CharacterVariety in
/-- **The skein module at `A = -1` is the skein algebra of the fundamental group**
(Przytycki–Sikora, Theorem 2.8).  Let `M` be a connected oriented 3-manifold.  There is a linear
isomorphism of the skein module of `M` over `ℂ` at `A = -1` onto the skein algebra of
`π₁(M, x)` sending every framed link to the product of the classes `-[γ]` of the elements
represented by its core curves. -/
theorem exists_linearEquiv_groupSkeinAlgebra [T2Space M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (x : M) :
    ∃ e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x),
      ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
        ∀ γ : Fin k → FundamentalGroup M x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
          e (SkeinModule.mk o ℂ (-1) L) = ∏ i, -GroupSkeinAlgebra.of ℂ (γ i) :=
  exists_linearEquiv_groupSkeinAlgebra_of o x
    (exists_linearMap_traceLike o ℂ x (GroupSkeinAlgebra.of ℂ) GroupSkeinAlgebra.of_one
      (fun g h => GroupSkeinAlgebra.of_conj h g) fun g h => GroupSkeinAlgebra.of_mul_of g h)
    (fun _ γ => Homotopy.exists_hasCores_representsLoop hE x γ)
    (fun _ _ _ _ _ hL hL' h => Homotopy.mk_eq_of_hasCores_of_homotopic o hE ℂ hL hL' h)
    (exists_hasCoreClasses_one_cons_neg_one o hE x fun _ γ =>
      Homotopy.exists_hasCores_representsLoop hE x γ)
    fun s g h => Homotopy.exists_hasCoreClasses_skein_triple o hE ℂ x s g h

end Skein
