/-
The ratio of two orientations of triangles over the classes of a diagram.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingSection
import Canon.Lemmas.Supplements.TriangleRatio.AllFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.SplicedRatio
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.StaticTriangles
import Canon.Lemmas.StatementNotions.SignedTriangleMap.DataSystems

/-!
# The ratio of two orientations over the classes of triangles

On a triple of a diagram two orientations of triangles have one ratio over each class.  If they are
coherent with orientations of discs, a disc spliced at a corner multiplies it by the ratio of these.

## Main definitions

* `RefinedNotions.SignedNaturality.IsClassRatio`: the ratio over a class.

## Main results

* `RefinedNotions.SignedNaturality.IsClassRatio.spliceFirst`, `IsClassRatio.spliceSecond`,
  `IsClassRatio.spliceThird`: spliced discs.
* `RefinedNotions.SignedNaturality.IsClassRatio.unique`: a class has one ratio.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence Supplements.TriangleRatio

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- Over the class `ψ` of triangles the orientation `o'` is `ε` times the orientation `o`. -/
def IsClassRatio (o o' : TriangleDeterminantOrientation (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (families Δ i j l Jab Jbc Jac))
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} (ψ : D.TriClass x y v)
    (ε : ℤˣ) : Prop :=
  ∀ K ∈ families Δ i j l Jab Jbc Jac, ∀ r, IsOverTriangle r K ψ →
    IsRatioAt (o.sign ψ) (o'.sign ψ) K r ε

variable {Δ} {o o' : TriangleDeterminantOrientation (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (families Δ i j l Jab Jbc Jac)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {x x' : D.Generator i j} {y y' : D.Generator j l} {v v' : D.Generator i l} {ε ε' δ : ℤˣ}
  {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}

/-- The circles are smooth. -/
theorem contMDiff_curve_exp (D : MultiDiagram n) (m : Fin n) (c : Fin D.d) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve m c (Circle.exp θ) :=
  (D.curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp

/-- The tori of a pair are a straight pair. -/
theorem isStraightPair_curve (hij : i ≠ j) : SeidelSmith.IsStraightPair (d := D.d)
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) :=
  Supplements.ContactIndependence.isStraightPair_torus (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) (contMDiff_curve_exp D i)
    (contMDiff_curve_exp D j)

include hij hjl hil

/-- The tori of a triple have frames. -/
theorem exists_framedTriple_curve : ∃ F : FarFloer.Signs.FramedTriple (d := D.d)
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)),
    F.ExtendsLocally :=
  FarFloer.Signs.exists_framedTriple (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    (contMDiff_curve_exp D i) (contMDiff_curve_exp D j) (contMDiff_curve_exp D l)
    (FarFloer.Signs.torus_inter_inter_eq_empty D.d_pos (D.no_triple_point i j l hij hjl hil))

/-- Every class of triangles has a static representative for each family. -/
theorem exists_isTriangleStatic_curve
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : K ∈ families Δ i j l Jab Jbc Jac) (ψ : D.TriClass x y v) :
    ∃ (r : StripRep D.d (SymmetricProductSpace D.Surface D.d)) (R₀ : ℝ), IsOverTriangle r K ψ ∧
      ∀ R ≥ R₀, IsTriangleStatic r K Jab Jbc Jac R :=
  exists_isTriangleStatic (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (contMDiff_curve_exp D i) (contMDiff_curve_exp D j)
    (contMDiff_curve_exp D l) hK.choose_spec (D.transverse i j hij) (D.transverse j l hjl)
    (D.transverse i l hil) (FarFloer.Signs.torus_inter_inter_eq_empty D.d_pos
      (D.no_triple_point i j l hij hjl hil)) ψ

/-- A class has one ratio. -/
theorem IsClassRatio.unique {ψ : D.TriClass x y v} (h : IsClassRatio Δ o o' ψ ε)
    (h' : IsClassRatio Δ o o' ψ ε')
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : K ∈ families Δ i j l Jab Jbc Jac) : ε = ε' := by
  obtain ⟨F, hF⟩ := exists_framedTriple_curve (D := D) hij hjl hil
  obtain ⟨r, R₀, hr, -⟩ := exists_isTriangleStatic_curve hij hjl hil hK ψ
  obtain ⟨b, hb⟩ := exists_framing hF (fun K => isTamedTriangleFamily_of_mem Δ) hK hr
  exact (h K hK r hr).unique ⟨o.eq_one_or ψ, o.eq_mul ψ⟩ (h' K hK r hr) hK hr hb

include hab hbc hac

/-- The ratio at one operator of one family is the ratio over the class. -/
theorem isClassRatio_of_isRatioAt {ψ : D.TriClass x y v}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : K ∈ families Δ i j l Jab Jbc Jac) {r : StripRep D.d _} (hr : IsOverTriangle r K ψ)
    (h : IsRatioAt (o.sign ψ) (o'.sign ψ) K r ε) : IsClassRatio Δ o o' ψ ε := by
  obtain ⟨F, hF⟩ := exists_framedTriple_curve (D := D) hij hjl hil
  have ho : IsClassOrientation (families Δ i j l Jab Jbc Jac) ψ (o.sign ψ) :=
    ⟨o.eq_one_or ψ, o.eq_mul ψ⟩
  obtain ⟨ε', h'⟩ := exists_isRatioAt_forall Δ hij hjl hil hab hbc hac ho
    ⟨o'.eq_one_or ψ, o'.eq_mul ψ⟩
  obtain ⟨b, hb⟩ := exists_framing hF (fun K => isTamedTriangleFamily_of_mem Δ) hK hr
  exact h.unique ho (h' K hK r hr) hK hr hb ▸ h'

/-- **A disc spliced at the first corner** multiplies the ratio by that of the disc. -/
theorem IsClassRatio.spliceFirst (hJ : Jab ∈ 𝒥) (hJ' : Jab ∈ 𝒥')
    {oab : CoherentOrientation 𝒥 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {oab' : CoherentOrientation 𝒥' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    (ho : o.HasIncomingLaw oab Jab Jbc Jac) (ho' : o'.HasIncomingLaw oab' Jab Jbc Jac)
    {ψ : D.TriClass x y v} (h : IsClassRatio Δ o o' ψ ε) {φ : D.DiscClass x' x}
    (hδ : HasPathRatio (x := x') (y := x) Jab oab oab' φ δ) :
    IsClassRatio (x := x') (y := y) (v := v) Δ o o' (FloerAnalysis.spliceFirst φ ψ) (δ * ε) := by
  intro K hK
  obtain ⟨F, hF⟩ := exists_framedTriple_curve (D := D) hij hjl hil
  obtain ⟨r, R₀, hr, hst⟩ := exists_isTriangleStatic_curve hij hjl hil hK ψ
  obtain ⟨r', hr', h'⟩ := exists_ratio_spliceFirst (fun K => isTamedTriangleFamily_of_mem Δ) hF hK
    (isStraightPair_curve hij) (isClosed_torus_curve D i) (isClosed_torus_curve D j)
    (StatementNotions.isTamedPath_of_mem Δ hij hab) hJ hJ' ho ho' hδ hr hst (h K hK r hr)
  exact isClassRatio_of_isRatioAt hij hjl hil hab hbc hac hK hr' h' K hK

/-- **A disc spliced at the middle corner** multiplies the ratio by that of the disc, corrected by
the index of the disc if the degrees of the first corner differ. -/
theorem IsClassRatio.spliceSecond (hJ : Jbc ∈ 𝒥) (hJ' : Jbc ∈ 𝒥')
    {obc : CoherentOrientation 𝒥 (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {obc' : CoherentOrientation 𝒥' (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {a e : ZMod 2} (ho : o.HasCornerLaw obc Jab Jbc Jac x a)
    (ho' : o'.HasCornerLaw obc' Jab Jbc Jac x (a + e)) {g : D.Generator j l → ℤˣ}
    (hg : FloerTheory.TriangleSystems.IsIndexParity (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) Jbc g) {ψ : D.TriClass x y v} (h : IsClassRatio Δ o o' ψ ε)
    {φ : D.DiscClass y' y} (hδ : HasPathRatio (x := y') (y := y) Jbc obc obc' φ δ) :
    IsClassRatio (x := x) (y := y') (v := v) Δ o o' (FloerAnalysis.spliceSecond φ ψ)
      ((g y' * g y) ^ e.val * (δ * ε)) := by
  intro K hK
  obtain ⟨F, hF⟩ := exists_framedTriple_curve (D := D) hij hjl hil
  obtain ⟨r, R₀, hr, hst⟩ := exists_isTriangleStatic_curve hij hjl hil hK ψ
  obtain ⟨r', hr', h'⟩ := exists_ratio_spliceSecond (fun K => isTamedTriangleFamily_of_mem Δ) hF hK
    (isStraightPair_curve hjl) (isClosed_torus_curve D j) (isClosed_torus_curve D l)
    (StatementNotions.isTamedPath_of_mem Δ hjl hbc) hJ hJ' ho ho' hg hδ hr hst (h K hK r hr)
  exact isClassRatio_of_isRatioAt hij hjl hil hab hbc hac hK hr' h' K hK

/-- **A disc spliced at the last corner** multiplies the ratio by that of the disc. -/
theorem IsClassRatio.spliceThird (hJ : Jac ∈ 𝒥) (hJ' : Jac ∈ 𝒥')
    {oac : CoherentOrientation 𝒥 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {oac' : CoherentOrientation 𝒥' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    (ho : o.HasOutgoingLaw oac Jab Jbc Jac) (ho' : o'.HasOutgoingLaw oac' Jab Jbc Jac)
    {ψ : D.TriClass x y v} (h : IsClassRatio Δ o o' ψ ε) {φ : D.DiscClass v v'}
    (hδ : HasPathRatio (x := v) (y := v') Jac oac oac' φ δ) :
    IsClassRatio (x := x) (y := y) (v := v') Δ o o' (FloerAnalysis.spliceThird ψ φ) (δ * ε) := by
  intro K hK
  obtain ⟨F, hF⟩ := exists_framedTriple_curve (D := D) hij hjl hil
  obtain ⟨r, R₀, hr, hst⟩ := exists_isTriangleStatic_curve hij hjl hil hK ψ
  obtain ⟨r', hr', h'⟩ := exists_ratio_spliceThird (fun K => isTamedTriangleFamily_of_mem Δ) hF hK
    (isStraightPair_curve hil) (isClosed_torus_curve D i) (isClosed_torus_curve D l)
    (StatementNotions.isTamedPath_of_mem Δ hil hac) hJ hJ' ho ho' hδ hr hst (h K hK r hr)
  exact isClassRatio_of_isRatioAt hij hjl hil hab hbc hac hK hr' h' K hK

end RefinedNotions.SignedNaturality

end
