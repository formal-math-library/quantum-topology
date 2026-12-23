import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Exists
import Canon.Lemmas.MainEquivalence.Covectors.LocalRoots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Representation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts

/-!
# Smooth charts through points of the stack of bundles

Over a local ring a bundle has a frame after a large twist, and a square root of a line has a
generator. So every point of the gerbe of square roots with values in a local ring receives a map
from a smooth chart, with coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_chart`
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open LanglandsSpectral (FrameScheme exists_frameScheme)
open SatakeTheory.CoarseFunctor.Presentation
open ClassicalLanglands.Picard (TwoChartCover)

noncomputable section

namespace SatakeTheory.CoarseFunctor.Joint

/-- Generators of the unit ideal of a local ring contain a unit. -/
theorem exists_isUnit_of_span_eq_top {R : Type*} [CommRing R] [IsLocalRing R] {s : Set R}
    (hs : Ideal.span s = ⊤) : ∃ g ∈ s, IsUnit g := by
  by_contra! h
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique (hs ▸ Ideal.span_le.2 h))

/-- Near a point with values in a local ring a smooth chart has coordinates. -/
theorem exists_coordinates_of_isLocalRing {k : Type u} [CommRing k] {X : ClassicalPrestack k}
    {w x : X.obj} [Algebra.Smooth k (X.p.obj w)] (hw : X.HasInfinitesimalLifting w)
    [IsLocalRing (X.p.obj x)] (g : w ⟶ x) : ∃ (w' : X.obj) (n : ℕ)
      (_ : CoordinateSystem k (X.p.obj w') (Fin n)) (_ : w' ⟶ x),
        X.HasInfinitesimalLifting w' ∧ Algebra.Smooth k (X.p.obj w') := by
  let R := X.p.obj w
  obtain ⟨s, hs, hc⟩ := exists_finset_coordinates (k := k) (A := R) R
  obtain ⟨_, ⟨f, hf, rfl⟩, hu⟩ := exists_isUnit_of_span_eq_top (s := (X.p.map g).hom '' s)
    ((Ideal.map_span (X.p.map g).hom _).symm.trans (by rw [hs, Ideal.map_top]))
  obtain ⟨⟨n, ⟨c⟩⟩, -⟩ := hc f hf (Localization.Away f)
  obtain ⟨w', m, e, hm⟩ := X.exists_lift_iso w
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f)))
  let l : CommAlgCat.of k (Localization.Away f) ⟶ X.p.obj x :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := (X.p.map g).hom)
      (fun ⟨_, n, hn⟩ => by subst hn; rw [map_pow]; exact hu.pow n))
  obtain ⟨g', -, hg⟩ := X.exists_factor m g (e.inv ≫ l) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    ext r
    exact (IsLocalization.lift_eq _ r).symm)
  have : Algebra.Smooth k (Localization.Away f) := .comp k R _
  exact ⟨w', n, (c.nonempty_of_algEquiv (CommAlgCat.algEquivOfIso e)).some, g',
    hw.away m f e hm, .of_equiv (CommAlgCat.algEquivOfIso e)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

include hG in
/-- **Smooth charts with coordinates** through the points of the gerbe of square roots with values
in local rings. -/
theorem exists_chart (x : SquareRootPoint L) [IsLocalRing ((squareRootGerbe L).p.obj x)] :
    ∃ (w : (squareRootGerbe L).obj) (n : ℕ)
      (_ : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin n)) (_ : w ⟶ x),
      (squareRootGerbe L).HasInfinitesimalLifting w ∧
        Algebra.Smooth k ((squareRootGerbe L).p.obj w) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : IsLocalRing ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj x.point) := ‹_›
  have : IsLocalRing x.point.algebra := ‹_›
  obtain ⟨X₂⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨⟨n, c, σ, hc, hσ, hdet, htop⟩, -, ⟨μ, hμ⟩, _⟩ := hG.exists_representation
  let R := restriction X₂ x.point
  obtain ⟨m₀, hm₀⟩ := R.family.exists_surjective_cech hc
  have hT : Function.Surjective (R.family.cech c (m₀ + 1 - 1)) := hm₀ _ (by omega)
  obtain ⟨a, ha⟩ := exists_isFrameLength X₂.toTwoChartCurve hc hdet hμ htop (m₀ + 1)
  obtain ⟨s, hs, hfr⟩ := ha R.family hT
  obtain ⟨g, hg, hu⟩ := exists_isUnit_of_span_eq_top hs
  obtain ⟨v, hv⟩ := hfr g hg (Hom.id R.family) hu
  obtain ⟨Q⟩ := exists_frameScheme hσ hc hμ htop (m₀ + 1) a
  obtain ⟨p, P, v', y, δ, hp, hlift, hsm⟩ := exists_isGerbeChart L hc hμ Q
  obtain ⟨z, hz, -⟩ := Q.existsUnique_point hT hv
  have h₁ := (Ideal.eq_top_iff_one _).1 (Q.span_eq_top hT hv hz)
  rw [← range_comp_partFunctions, Ideal.mem_span_range_iff_exists_fun] at h₁
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨ε, hε⟩ := x.exists_span_root_eq_top
  obtain ⟨f, -, -⟩ := hp.existsUnique_hom R hT hv hz y₁
    (isUnit_iff_exists_inv.2 ⟨1, by simpa [mul_comm] using hy₁⟩) hε
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj p) := hsm
  exact exists_coordinates_of_isLocalRing hlift f

end SatakeTheory.CoarseFunctor.Joint

end
