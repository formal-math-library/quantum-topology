import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Chart.InfinitesimalLift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families

/-!
# The Kodaira–Spencer map of a smooth chart of the stack of bundles

If the parameters of a bundle are smooth over the stack of bundles, its Kodaira–Spencer map is onto
at every point.

## Main results

* `SatakeTheory.CoarseFunctor.isSubmersiveAt_of_hasInfinitesimalLifting`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry RightComodule
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom}

/-- **The Kodaira–Spencer map of a smooth chart is onto at every point.** -/
theorem isSubmersiveAt_of_hasInfinitesimalLifting {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {w w₀ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} [Algebra.FormallySmooth k w.algebra]
    (hw : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w)
    (W : Restriction C w) (W₀ : Restriction C w₀) (p : w ⟶ w₀)
    (hp : Function.Surjective p.map.hom) : IsSubmersiveAt (W.hom W₀ p) := by
  refine isSubmersiveAt_of_exists_lift hμ hp fun E q ↦ ?_
  obtain ⟨τ, q₀, q₁, hτ⟩ := exists_isRealisation_torsor E
  let S : CommAlgCat.{u} k := .of k (TrivSqZeroExt w₀.algebra w₀.algebra)
  let t : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨S, τ⟩
  let T : Restriction C t := ⟨E, q₀, q₁, hτ⟩
  let f : S ⟶ w₀.algebra := CommAlgCat.ofHom (TrivSqZeroExt.fstHom k w₀.algebra w₀.algebra)
  obtain ⟨p', hp'⟩ := T.exists_hom_eq W₀ (f := f) q
  have hf (x y : TrivSqZeroExt w₀.algebra w₀.algebra) (hx : x.fst = 0) (hy : y.fst = 0) :
      x * y = 0 := TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])
  obtain ⟨g, hg⟩ := hw (t := t) (t₀ := w₀) ⟨f, p'⟩ TrivSqZeroExt.fst_surjective hf p
  refine ⟨g.map.hom, W.hom T g, ?_, ?_⟩
  · exact congrArg (fun p : w ⟶ w₀ ↦ p.map.hom) hg
  · rw [← hp', ← W.hom_comp T W₀ g ⟨f, p'⟩]
    exact congrArg (fun p : w ⟶ w₀ ↦ (W.hom W₀ p).maps) hg

end SatakeTheory.CoarseFunctor
