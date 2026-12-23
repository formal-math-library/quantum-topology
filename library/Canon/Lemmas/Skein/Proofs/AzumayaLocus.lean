/-
The Azumaya locus of a skein algebra at a root of unity, by localisation.
-/
import Canon.Lemmas.Links.Proofs.RingTheory.AzumayaLocus
import Canon.Lemmas.Skein.ClosedDomain.ClosedModel
import Canon.Lemmas.Skein.Domain.Assembly

/-!
# The Azumaya locus of a skein algebra at a root of unity

Let `ζ` be a complex root of unity and `Z` the centre of the skein algebra `K_ζ(F)` of an oriented
surface `F` of finite type.  `Algebra.azumayaLocus` consists of the maximal ideals `m` of `Z` at
which the fibre of `K_ζ(F)` is a matrix algebra of the size of the PI-degree.  These are the points
at which the localisation of `K_ζ(F)` is an Azumaya algebra over the local ring of `Z`.

## Main results

* `Skein.SkeinAlgebra.mem_azumayaLocus_iff_isAzumaya`: the two descriptions agree.
-/

open scoped ContDiff Manifold TensorProduct

namespace Skein.SkeinAlgebra

attribute [local instance 2000] ContMDiffAdd.toIsManifold
attribute [local instance] Published.Links.AzumayaLocus.centerAlgebra

/-- Let `F` be an oriented surface of finite type, `ζ` a complex root of unity and `Z` the centre
of the skein algebra `K_ζ(F)`.  A maximal ideal `m` of `Z` lies in the Azumaya locus of `K_ζ(F)`
exactly when the localisation of `K_ζ(F)` at `m` is an Azumaya algebra over the localisation of `Z`
at `m`. -/
theorem mem_azumayaLocus_iff_isAzumaya {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) {g p : ℕ} (hF : Surface.IsOfType F g 0 p) {ζ : ℂˣ}
    (hζ : IsOfFinOrder ζ)
    (m : MaximalSpectrum (Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ))) :
    m ∈ Algebra.azumayaLocus ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) ↔
      IsAzumaya (Localization.AtPrime m.asIdeal)
        (Localization.AtPrime m.asIdeal
          ⊗[Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)]
            SkeinModule (thickenedOrientation o) ℂ ζ) := by
  rw [← Published.Links.AzumayaLocus.azumayaLocus_eq_of_isAffineAlmostAzumaya ℂ
    (isAffineAlmostAzumaya_of_isOfType_of_closed ζ hζ
      (exists_noZeroDivisors_complex_of_two_le ζ) o hF)]
  rfl

end Skein.SkeinAlgebra
