import Canon.Lemmas.MainEquivalence.Reducible.BorelLoops
import Canon.Lemmas.MainEquivalence.Reducible.MovedReduction
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt
import Canon.MainEquivalence.BorelFrame
import Canon.MainEquivalence.MovedCovector

/-!
# The degree of an orbit

A bundle on a curve with a frame in a Borel subgroup on the disc at a point has an orbit under
`t ^ ν` and the loops of the unipotent radical.  All bundles of the orbit have a reduction to the
Borel subgroup, and `ν` is subtracted from its degree.

## Main results

* `SatakeTheory.MainEquivalence.hasBorelDegree_moved`: the degree of a bundle moved by a loop.
* `SatakeTheory.MainEquivalence.hasBorelDegree_orbitPoint`: the degree of the orbit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  HopfAlgebra HopfAlgebra.BorelTorus
open _root_.MainEquivalence (HasBorelDegree IsBorelFrame)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H Λ} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {E : BunPoint X (hopfGroup k H)} {r : DiscFrame ht E} {d : Λ →+ ℤ}
  (hr : IsBorelFrame P.toBorelTorus r d)

include hG hr

/-- **The degree of a bundle moved by a loop of the Borel subgroup** goes down by the orders of the
loop. -/
theorem hasBorelDegree_moved {ρ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hρ : ∀ f, P.toBorelTorus.productHom (ρ f) = f ⊗ₜ[k] 1) {A : CommAlgCat.{u} k}
    (φ : E.algebra ⟶ A) {γ : LoopGroup k (H ⧸ P.borel) A} {ν : Λ →+ ℤ}
    (hν : ∀ χ, γ.val.ofConv (ρ (AddMonoidAlgebra.single χ 1)) = HahnSeries.single (ν χ) 1)
    (Y : Glueing ((r.offPoint.push φ).move
      (loopSection k (H ⧸ P.borel) A γ ≫ P.toBorelTorus.borelInclusion))) :
    HasBorelDegree P.toBorelTorus Y.toBun (d - ν) := by
  obtain ⟨B, F, j, q, hj, hq, hF, s, hs⟩ := hr
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  have hq' := (inducesTorusTorsor_iff hinj hρ).1 hq
  have : Algebra.FiniteType k (AddMonoidAlgebra k Λ) :=
    .of_surjective (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) P.torus_surjective
  obtain ⟨B', F', w, v, hw, hv, h⟩ := exists_moved_degrees ht ρ
    (β := P.toBorelTorus.borelInclusion) (hj.comp_proj.trans (Category.comp_id _)) hj.equivariant
    (hq'.1.trans (Category.comp_id _)) hq'.2 hF r.hom_proj hs φ hν Y
  exact ⟨B', F', w, v, ⟨hw.1.trans (Category.comp_id _).symm, hw.2⟩,
    (inducesTorusTorsor_iff hinj hρ).2 ⟨hv.1.trans (Category.comp_id _).symm, hv.2⟩, h⟩

/-- **The orbit of `t ^ ν`** in a bundle with a frame in a Borel subgroup has the degree `d - ν`. -/
theorem hasBorelDegree_orbitPoint {ι : Type u} [Finite ι] (D : CellDatum k H ι Λ (Λ →+ ℤ))
    (b : D.P.Base) [D.P.IsReduced] (R : RootDecomposition P.torus D.P) (hDt : D.torus = P.torus)
    (hDl : ∀ x l, D.P.toLinearMap x l = l x) (hDb : P.HasBasedRootDatum D.P b) (m : ι → ℤ)
    (ν : Λ →+ ℤ) (Y : Glueing ((r.offPoint.push (toOrbit D b m ν E.algebra)).move
      (loopSection k H _ (D.orbitPoint b m ν E.algebra)))) :
    HasBorelDegree P.toBorelTorus Y.toBun (d - ν) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction
    (P.productHom_injective (P.injective_torus_radical hG)) hA
  obtain ⟨γ, hγ, hν⟩ := exists_borel_orbitPoint hG D b R hDt hDl hDb
    (r := (ρ : AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel)) hρ m ν E.algebra
  have e : loopSection k H (.of k (MvPolynomial (D.OrbitIndex b m ν) E.algebra))
      (D.orbitPoint b m ν E.algebra) = loopSection k (H ⧸ P.borel) _ γ ≫
        P.toBorelTorus.borelInclusion := by
    refine Eq.trans ?_ (algHomEquivSpec_comp _ _)
    exact congrArg algHomEquivSpec (AlgHom.ext fun h => (hγ h).symm)
  revert Y
  rw [e]
  exact hasBorelDegree_moved hG hr hρ _ hν

end SatakeTheory.MainEquivalence

end
