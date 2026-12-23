import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.PairCoefficient
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Contraction
import Canon.Lemmas.MainEquivalence.Reducible.UniversalScaling

/-!
# The homology of the coefficients along all sections of a line

The coefficients of a crystal depend on a line and a section of it. For a family of lines whose
sections form a vector bundle they make up a complex on this bundle that does not change under the
scaling of the sections. So its homology along the bundle is the coefficient at the section zero.

## Main result

* `MainEquivalence.TypePush.bijective_map_zero`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement DerivedGeometry
open SatakeTheory SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (derivedPullback)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M}
  [IsMonHom π] [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {r : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : r ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {c : Contraction P} {c' : Contraction M} (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
  {V V₀ : BunPoint X M} (t : TypePush c' V V₀)
  {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
  (hψ₀ : ∀ {E E' : BundlesOfType X π V₀} (m : E ⟶ E'), m.right.map (ψ₀ E) = ψ₀ E')
  {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')

include hc' hc hψ₀ in
/-- **The homology of the coefficients along all sections is the coefficient at the section zero.**
-/
theorem TypePush.bijective_map_zero (h : t.IsPullbackFunction c ψ ψ₀) [Algebra.Smooth k V.algebra]
    {b : BundlesOfType X π V} [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) (hs : b.hom.map.hom.toRingHom.Smooth)
    {ℓ : BunPoint X (lineUnits k)} [Algebra.Smooth k ℓ.algebra]
    {m : ℓ ⟶ ⟨V.algebra, t.line⟩} (hm : IsUniversalSection m t.sec)
    {f₀ : V₀.algebra ⟶ ℓ.algebra} (hf₀ : f₀ ≫ m.map = t.base)
    {z : (⟨V.algebra, t.line⟩ : BunPoint X (lineUnits k)) ⟶ ℓ} (hmz : m ≫ z = 𝟙 ℓ)
    {s₀ : SectionOfLine ℓ.torsor} (hz : z.torsor.hom ≫ t.sec.toFun = (s₀.smul 0).toFun)
    (F : StableHomotopy (isStableCategory_halfTwisted L))
    (N : DerivedCategory (ModuleCat.{u} (differentialOperators k ℓ.algebra))) :
    Function.Bijective ((derivedPullback z.map.hom).map :
      (((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F ⟶
        (derivedPullback m.map.hom).obj N) → _) := by
  obtain ⟨g, h₁, h₀, hr, hi, f, C, hf, hC, θ, hθ⟩ := hm.exists_scaling hmz hz
  have := smooth_laurentPolynomial k V.algebra
  have hfC : t.base ≫ f = t.base ≫ C := by
    rw [← hf₀]
    refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
    change f.hom (m.map (f₀ r)) = C.hom (m.map (f₀ r))
    rw [hf, hC]
    exact (congrArg _ (hr (f₀ r))).trans (Polynomial.toLaurent_C _)
  have e := (t.nonempty_coefficient_iso i hc' hc hψ₀ hψ h hb hs hfC θ hθ).map fun e => e.app F
  refine bijective_map_derivedPullback_of_scaling
    (fun r => congrArg (fun f : ℓ ⟶ ℓ => f.map r) hmz) h₁ h₀ hr hi ?_ N
  rw [← hf, ← hC]
  exact e

end MainEquivalence

end
