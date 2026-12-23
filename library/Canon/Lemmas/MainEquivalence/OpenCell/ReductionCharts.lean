import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartPresentation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.MainEquivalence.OpenCell.ChartFrames
import Canon.Lemmas.MainEquivalence.OpenCell.MinorFunctions
import Canon.Lemmas.MainEquivalence.OpenCell.Reductive

/-!
# Charts for two reductions of a torsor

Near each point of a scheme a torsor of a Borel subgroup has sections, and so has a torsor of a
split torus.

## Main results

* `HopfAlgebra.BorelTorus.exists_chart`: the sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open HopfAlgebra HopfAlgebra.BorelTorus PositiveGradedBialgebra SatakeTheory.Parabolic
open AlgebraicGeometry.SplitTorus ClassicalLanglands.CurveBridge
open scoped TensorProduct

namespace HopfAlgebra.BorelTorus

variable {k H X X' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup X'] [Module.Free ℤ X']
  {P : BorelTorus k H X} {Y : Over (Spec (CommRingCat.of k))} [IsLocallyNoetherian Y.left]
  {B : SchemeTorsor P.borelGroup Y} {F : SchemeTorsor P.torusGroup Y} {t : B.tot ⟶ F.tot}
  (ht : InducesTorusTorsor (𝟙 _) B F t) (F' : SchemeTorsor (SplitTorus.scheme k X') Y)

include hH ht in
/-- **Charts**: near each point a torsor of a Borel subgroup and one of a split torus have
sections. -/
theorem exists_chart (y : Y.left) : ∃ (U : Y.left.Opens) (hU : IsAffineOpen U)
    (β : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U) ⟶ B.tot)
    (σ : overSpec (k := CommRingCat.of k) (chartAlg Y.hom U) ⟶ F'.tot),
      y ∈ U ∧ β ≫ B.proj = chartPoint hU ∧ σ ≫ F'.proj = chartPoint hU := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨V, hV, s₀, hs₀⟩ := exists_local_sections F y
  obtain ⟨V', hV', σ₀, hσ₀⟩ := exists_local_sections F' y
  obtain ⟨U, hU, hy, hle⟩ := exists_isAffineOpen_mem_and_subset (U := V ⊓ V') ⟨hV, hV'⟩
  obtain ⟨s, hs⟩ := exists_chart_section s₀ hs₀ hU fun _ h => (hle h).1
  obtain ⟨σ, hσ⟩ := exists_chart_section σ₀ hσ₀ hU fun _ h => (hle h).2
  obtain ⟨β, hβ, -⟩ := exists_radical_lift hA hinj hr ht (A := chartAlg Y.hom U) (chartPoint hU) s
    (hs.trans (Category.comp_id _).symm)
  exact ⟨U, hU, β, σ, hy, hβ, hσ⟩

end HopfAlgebra.BorelTorus

end
