import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.ChartPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint

/-!
# The chart of framed bundles in the gerbe of square roots

Let `L` be a line on the stack of bundles. Over the chart of framed bundles at a twist there is a
point of the gerbe of square roots of `L` whose maps to the points over bundles without first
cohomology one twist below are the frames of the bundle, with coordinates that pair with the
functions of the parts to a unit and a generator of the root.

## Main definitions

* `SatakeTheory.CoarseFunctor.Presentation.IsGerbeChart`: the universal property.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.IsChartPoint.isGerbeChart`: it holds for the generators of
  the roots over the chart of framed bundles.
* `SatakeTheory.CoarseFunctor.Presentation.exists_isGerbeChart`: existence, over a smooth algebra.
* `SatakeTheory.CoarseFunctor.Presentation.IsGerbeChart.hom_ext`: maps out of the chart are equal when
  they agree on the frame, the coordinates and the generator.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FrameScheme)

namespace SatakeTheory.CoarseFunctor.Presentation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- Maps of pairs of sections compose. -/
theorem Restriction.mapPair_hom_comp {b d e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (B : Restriction C b) (D : Restriction C d) (E : Restriction C e) (f : b ⟶ d) (g : d ⟶ e)
    {ι : Type*} (v : ι → B.family.P₀.rows c × B.family.P₁.rows c) :
    (B.hom E (f ≫ g)).mapPair ∘ v = (D.hom E g).mapPair ∘ (B.hom D f).mapPair ∘ v :=
  funext fun l ↦ (congrArg (fun φ ↦ φ.mapPair (v l)) (B.hom_comp D E f g)).trans
    (TwoChartTorsor.Hom.mapPair_comp _ _ _)

/-- The maps out of the point `p` of the gerbe with the frame `v`, the coordinates `y` and the
generator `δ` of its root are the frames of the bundles under its points, with coordinates that
pair with the functions of the parts to a unit and generators of the roots. -/
structure IsGerbeChart (Q : FrameScheme C.toTwoChartCurve c m a) {p : SquareRootPoint L}
    (P : Restriction C p.point) (v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c)
    (y : Fin (Nat.card Q.ι) → p.point.algebra) (δ : p.root) : Prop where
  /-- There is no first cohomology one twist below. -/
  surjective_cech : Function.Surjective (P.family.cech c (m - 1))
  /-- The frame is one. -/
  isFrame : P.family.IsFrame c m v
  /-- The coordinates pair with the functions of the parts to a unit. -/
  isUnit {x : Q.A →ₐ[k] p.point.algebra} (hx : Q.IsPoint x P.family v) :
    IsUnit (∑ i, x (partFunctions Q i) * y i)
  /-- The element of the root is a generator. -/
  span_eq_top : Submodule.span ((bunStack X _).p.obj p.point) {δ} = ⊤
  /-- The universal property. -/
  existsUnique_hom {z : SquareRootPoint L} (Z : Restriction C z.point)
    (hz : Function.Surjective (Z.family.cech c (m - 1)))
    {v₁ : Fin a → Z.family.P₀.rows c × Z.family.P₁.rows c} (hv : Z.family.IsFrame c m v₁)
    {x : Q.A →ₐ[k] z.point.algebra} (hx : Q.IsPoint x Z.family v₁)
    (y₁ : Fin (Nat.card Q.ι) → z.point.algebra) (hy : IsUnit (∑ i, x (partFunctions Q i) * y₁ i))
    {ε : z.root} (hε : Submodule.span ((bunStack X _).p.obj z.point) {ε} = ⊤) :
    ∃! g : p ⟶ z, (P.hom Z g.point).mapPair ∘ v = v₁ ∧ (∀ i, g.point.map.hom (y i) = y₁ i) ∧
      g.root δ = ε

/-- The generators of the roots over the chart of framed bundles. -/
theorem IsChartPoint.isGerbeChart (hc : FDComod.IsComatrix (k := k) c)
    {Q : FrameScheme C.toTwoChartCurve c m a}
    {w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {W : Restriction C w}
    {v : Fin a → W.family.P₀.rows c × W.family.P₁.rows c} {y : Fin (Nat.card Q.ι) → w.algebra}
    (hW : IsChartPoint Q W v y) {p : SquareRootPoint L} {μ : w ⟶ p.point} {δ : p.root}
    (hδ : IsRootedPoint (L := L) (a := w) μ δ) (P : Restriction C p.point) :
    IsGerbeChart Q P ((W.hom P μ).mapPair ∘ v) (μ.map.hom ∘ y) δ where
  surjective_cech := (W.hom P μ).surjective_cech hc hW.surjective_cech
  isFrame := (W.hom P μ).isFrame hc
    (TwoChartTorsor.surjective_cech_mono hW.surjective_cech (by omega)) hW.isFrame
  isUnit {x} hx := by
    have hxw := Q.existsUnique_point hW.surjective_cech hW.isFrame
    obtain ⟨xw, hxw, -⟩ := hxw
    have e := (Q.existsUnique_point ((W.hom P μ).surjective_cech hc hW.surjective_cech)
      ((W.hom P μ).isFrame hc (TwoChartTorsor.surjective_cech_mono hW.surjective_cech (by omega))
        hW.isFrame)).unique (Q.map (W.hom P μ) hxw) hx
    have h := (hW.isUnit hxw).map μ.map.hom
    rw [map_sum] at h
    simp only [map_mul] at h
    exact e ▸ h
  span_eq_top := hδ.span_eq_top
  existsUnique_hom {z} Z hz v₁ hv x hx y₁ hy ε hε := by
    have h₁ := hW.existsUnique_hom Z hz hv hx y₁ hy
    obtain ⟨f, ⟨hf, hfy⟩, hfu⟩ := h₁
    have h₂ := hδ.existsUnique (Q := z) f ε hε
    obtain ⟨g, ⟨hg, hgε⟩, hgu⟩ := h₂
    replace hg : μ ≫ g.point = f := hg
    refine ⟨g, ⟨?_, fun i ↦ ?_, hgε⟩, fun g' h' ↦ hgu g' ⟨hfu (μ ≫ g'.point) ⟨?_, h'.2.1⟩, h'.2.2⟩⟩
    · rw [← hf, ← hg]
      exact (W.mapPair_hom_comp P Z μ g.point v).symm
    · exact (congrArg (fun f ↦ BunPoint.Hom.map f (y i)) hg).trans (hfy i)
    · exact (W.mapPair_hom_comp P Z μ g'.point v).trans h'.1

variable {Q : FrameScheme C.toTwoChartCurve c m a} {p : SquareRootPoint L}
  {P : Restriction C p.point} {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c}
  {y : Fin (Nat.card Q.ι) → p.point.algebra} {δ : p.root}

/-- The coordinates of a map out of the chart pair with the functions of the parts to a unit. -/
theorem IsGerbeChart.isUnit_map (hc : FDComod.IsComatrix (k := k) c) (h : IsGerbeChart Q P v y δ)
    {z : SquareRootPoint L} (Z : Restriction C z.point) (g : p ⟶ z) {x : Q.A →ₐ[k] z.point.algebra}
    (hx : Q.IsPoint x Z.family ((P.hom Z g.point).mapPair ∘ v)) :
    IsUnit (∑ i, x (partFunctions Q i) * g.point.map.hom (y i)) := by
  have hxp := Q.existsUnique_point h.surjective_cech h.isFrame
  obtain ⟨xp, hxp, -⟩ := hxp
  have e := (Q.existsUnique_point ((P.hom Z g.point).surjective_cech hc h.surjective_cech)
    ((P.hom Z g.point).isFrame hc (TwoChartTorsor.surjective_cech_mono h.surjective_cech (by omega))
      h.isFrame)).unique (Q.map (P.hom Z g.point) hxp) hx
  have hu := (h.isUnit hxp).map g.point.map.hom
  rw [map_sum] at hu
  simp only [map_mul] at hu
  exact e ▸ hu

/-- Maps out of the chart are determined on the frame, the coordinates and the generator. -/
theorem IsGerbeChart.hom_ext (hc : FDComod.IsComatrix (k := k) c) (h : IsGerbeChart Q P v y δ)
    {z : SquareRootPoint L} (Z : Restriction C z.point) {g g' : p ⟶ z}
    (hv : (P.hom Z g.point).mapPair ∘ v = (P.hom Z g'.point).mapPair ∘ v)
    (hy : ∀ i, g.point.map.hom (y i) = g'.point.map.hom (y i)) (hδ : g.root δ = g'.root δ) :
    g = g' := by
  have hz := (P.hom Z g'.point).surjective_cech hc h.surjective_cech
  have hf := (P.hom Z g'.point).isFrame hc
    (TwoChartTorsor.surjective_cech_mono h.surjective_cech (by omega)) h.isFrame
  obtain ⟨x, hx, -⟩ := Q.existsUnique_point hz hf
  exact (h.existsUnique_hom Z hz hf hx _ (h.isUnit_map hc Z g' hx)
    (span_root_eq_top g' h.span_eq_top)).unique ⟨hv, hy, hδ⟩ ⟨rfl, fun _ ↦ rfl, rfl⟩

variable (L) in
/-- **The chart of framed bundles in the gerbe**, over a smooth algebra. -/
theorem exists_isGerbeChart [Algebra.Smooth k H] (hc : FDComod.IsComatrix (k := k) c)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (Q : FrameScheme C.toTwoChartCurve c m a) :
    ∃ (p : SquareRootPoint L) (P : Restriction C p.point)
      (v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c)
      (y : Fin (Nat.card Q.ι) → p.point.algebra) (δ : p.root), IsGerbeChart Q P v y δ ∧
        (squareRootGerbe L).HasInfinitesimalLifting p ∧ Algebra.Smooth k p.point.algebra := by
  have h := exists_isRootedPoint L (chartBundle Q)
  obtain ⟨p, f, δ, hδ, hf⟩ := h
  have hQ := isChartPoint_chartRestriction (Q := Q) hc
  refine ⟨p, restriction C p.point, _, _, δ, hQ.isGerbeChart hc hδ _,
    hδ.hasInfinitesimalLifting (hQ.hasInfinitesimalLifting hc), ?_⟩
  refine RingHom.smooth_algebraMap.1 ?_
  rw [← (f.map.hom : ChartRing Q →ₐ[k] p.point.algebra).comp_algebraMap]
  exact (RingHom.smooth_algebraMap.2 (smooth_chartRing (Q := Q) hc hμ)).comp hf

end SatakeTheory.CoarseFunctor.Presentation

end
