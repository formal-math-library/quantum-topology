import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.MainEquivalence.BundleClass

/-!
# Members of one family

The members of a family of torsors over a domain are bundles of one class.  A family of torsors of a
subgroup induces a family of torsors of the group with induced members.

## Main results

* `ClassicalLanglands.BunG.Model.joined`
* `LanglandsSpectral.FamilyAlong.exists_induced_member`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- A map of families is a map of the bundles of their models. -/
theorem Model.nonempty_hom {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    {T : TwoChartTorsor H C.toTwoChartCurve R} {T' : TwoChartTorsor H C.toTwoChartCurve R'}
    (M : Model T) (M' : Model T') {f : R →ₐ[k] R'} (p : TwoChartTorsor.Hom f T T') :
    Nonempty ((⟨.of k R, M.E⟩ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶
      ⟨.of k R', M'.E⟩) := by
  obtain ⟨t, -⟩ := Restriction.exists_hom_eq (a := ⟨.of k R, M.E⟩) (b := ⟨.of k R', M'.E⟩)
    ⟨T, M.q₀, M.q₁, M.isRealisation⟩ ⟨T', M'.q₀, M'.q₁, M'.isRealisation⟩
    (f := CommAlgCat.ofHom f) p
  exact ⟨⟨_, t⟩⟩

/-- **The members of a family over a domain** are joined. -/
theorem Model.joined {R : Type u} [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    {T : TwoChartTorsor H C.toTwoChartCurve R} {E F : TwoChartTorsor H C.toTwoChartCurve k}
    {z w : R →ₐ[k] k} (p : TwoChartTorsor.Hom z T E) (q : TwoChartTorsor.Hom w T F) (e : Model E)
    (f : Model F) :
    BunPoint.Joined (⟨.of k k, e.E⟩ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      ⟨.of k k, f.E⟩ := by
  obtain ⟨M⟩ := nonempty_model T
  exact ⟨Function.bijective_id, Function.bijective_id, ⟨.of k R, M.E⟩, ‹IsDomain R›,
    inferInstanceAs (Algebra.FiniteType k R), M.nonempty_hom e p, M.nonempty_hom f q⟩

end ClassicalLanglands.BunG

namespace LanglandsSpectral

open ClassicalLanglands.BunG

variable {k H H' R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  {π : H →ₐc[k] H'} {C : TwoChartCurve k} [CommRing R] [Algebra k R] {F : TwoChartTorsor H C k}
  {U₀ U₁ : TwoChartTorsor H' C k} {V : TwoChartTorsor H' C R} {z w : R →ₐ[k] k}

/-- **Members of an induced family**: if one member of a family of torsors of a subgroup is a
reduction of `F`, the other members are reductions of the members of a family that contains `F`. -/
theorem FamilyAlong.exists_induced_member (hG : IsReductive k H) (r : FamilyAlong π F U₀)
    (p : TwoChartTorsor.Hom z V U₀) (q : TwoChartTorsor.Hom w V U₁) :
    ∃ (T : TwoChartTorsor H C R) (F₁ : TwoChartTorsor H C k), Nonempty (TwoChartTorsor.Hom z T F) ∧
      Nonempty (TwoChartTorsor.Hom w T F₁) ∧ Nonempty (FamilyAlong π F₁ U₁) := by
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨N⟩ := hG.nonempty_matrixModel
  obtain ⟨_, c, σ, hc, hσ, htop⟩ :=
    exists_isSelfPairing_adjoin_eq_top N.isComatrix N.adjoin_eq_top
  obtain ⟨T, ⟨s⟩⟩ := exists_familyAlong π hσ hc hμ htop V
  obtain ⟨F₁, ⟨q₁⟩⟩ := T.exists_hom w
  obtain ⟨r₁, -⟩ := s.exists_familyAlong_hom q₁ q
  obtain ⟨q₀, -⟩ := s.exists_hom r hσ hc hμ htop p
  exact ⟨T, F₁, ⟨q₀⟩, ⟨q₁⟩, ⟨r₁⟩⟩

end LanglandsSpectral

end
