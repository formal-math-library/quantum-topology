/-
Splicing discs and the ratio of two orientations of triangles.
-/
import Canon.Lemmas.FloerTheory.TriangleSystems.Existence
import Canon.Lemmas.Supplements.TriangleRatio.Ratio
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.MatchingDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.SplicedRepresentatives

/-!
# Splicing discs and the ratio of two orientations

Two orientations of triangles that are coherent with orientations of discs differ by a sign on each
class.  A disc spliced at a corner multiplies this ratio by that of its own two orientations.

## Main definitions

* `RefinedNotions.HasPathRatio`: the ratio of two orientations of a disc for one path.

## Main results

* `RefinedNotions.exists_ratio_spliceFirst`, `RefinedNotions.exists_ratio_spliceSecond`,
  `RefinedNotions.exists_ratio_spliceThird`: the ratio at a representative of the spliced class.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs SeidelSmith
open FarFloer.ContactIndependence Supplements.TriangleRatio
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming glueOutgoing glueCorner)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

section Reference

omit [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A border that a transported sign sees is a framing. -/
theorem isFraming_of_triangleOrientationSign_ne_zero
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {x y v : X}
    {ψ : TriangleClass Tα Tβ Tγ x y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {r : StripRep d X} {b : StripBorder d} (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) (h : triangleOrientationSign sgn F x y v K r b ≠ 0) :
    b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) := by
  unfold triangleOrientationSign at h
  split_ifs at h with he
  · obtain ⟨k, G, f, σ, -, -, hσ, hc⟩ := he.choose_spec
    rw [hc] at h
    exact hK.triangleOperator_scaled_one hr ▸ (hσ.isFraming (left_ne_zero_of_mul h)).2
  · exact absurd rfl h

omit [T2Space X] in
/-- Spliced signs of framings do not vanish. -/
theorem gluingSign_mul_ne_zero {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} (hF : F.ExtendsLocally)
    (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn) {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)}
    {v : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {b b' c c' : StripBorder d}
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) {A B : Set X} {G : FloerAnalysis.Orientation.FramedTori (d := d) A B}
    (hG : G.ExtendsLocally) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedPath A B J)
    {z w : X} {φ : WhitneyClass A B z w} (hr' : r'.IsOver φ)
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    StripRep.gluingSign c c' (orientationSign s G z w J r' b' *
      triangleOrientationSign sgn F x y v K r b) ≠ 0 := by
  obtain ⟨O, hO⟩ := exists_triangleDeterminantOrientation hF hsgn.isModelSign
  have h := O.eq_one_or ψ K r b ⟨hK, hr, hb⟩
  rw [hO] at h
  unfold StripRep.gluingSign
  rcases h with e | e <;>
    rcases orientationSign_eq_one_or hJ hG hr' hs.isModelSign hb' with e' | e' <;>
      split_ifs <;> simp [e, e']

end Reference

variable {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {o o' : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦}
  (h𝒦 : ∀ K ∈ 𝒦, IsTamedTriangleFamily Tα Tβ Tγ K) (hF : F.ExtendsLocally)
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hK : K ∈ 𝒦) {r : StripRep d X} {R₀ : ℝ} {ε : ℤˣ}

omit [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
include h𝒦 hK in
/-- Two orientations that late in a family of representatives have signs of one ratio. -/
theorem exists_isRatioAt_of_eventually
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {x : ↥(Tα ∩ Tβ)}
    {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)} {χ : TriangleClass Tα Tβ Tγ (x : X) y v}
    {ρ : ℝ → StripRep d X} {β : ℝ → StripBorder d} {z w : ℤ}
    (hρ : ∃ T₀ : ℝ, ∀ T ≥ T₀, IsOverTriangle (ρ T) K χ)
    (hw : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y v, IsOverTriangle (ρ T) K χ →
      triangleOrientationSign sgn F (x : X) y v K (ρ T) (β T) = w) (hw₀ : w ≠ 0)
    (ho : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y v, IsOverTriangle (ρ T) K χ →
      o.sign χ K (ρ T) (β T) = z)
    (ho' : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y v, IsOverTriangle (ρ T) K χ →
      o'.sign χ K (ρ T) (β T) = ε * z) :
    ∃ r, IsOverTriangle r K χ ∧ IsRatioAt (o.sign χ) (o'.sign χ) K r ε := by
  obtain ⟨T₁, h₁⟩ := hρ
  obtain ⟨T₂, h₂⟩ := hw
  obtain ⟨T₃, h₃⟩ := ho
  obtain ⟨T₄, h₄⟩ := ho'
  obtain ⟨T, ⟨l₁, l₂⟩, l₃, l₄⟩ : ∃ T, (T₁ ≤ T ∧ T₂ ≤ T) ∧ T₃ ≤ T ∧ T₄ ≤ T :=
    ⟨max (max T₁ T₂) (max T₃ T₄), by simp⟩
  have hr := h₁ T l₁
  refine ⟨ρ T, hr, isRatioAt_of_framing ⟨o.eq_one_or χ, o.eq_mul χ⟩
    ⟨o'.eq_one_or χ, o'.eq_mul χ⟩ hK hr (isFraming_of_triangleOrientationSign_ne_zero (h𝒦 K hK) hr
      (h₂ T l₂ χ hr ▸ hw₀)) ?_⟩
  rw [h₃ T l₃ χ hr, h₄ T l₄ χ hr]

variable {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {δ : ℤˣ}

/-- Over the class `φ` of discs, with the path `J`, the orientation `o'` is `δ` times the
orientation `o`. -/
def HasPathRatio {T T' : Set X} (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (o : CoherentOrientation 𝒥 T T') (o' : CoherentOrientation 𝒥' T T') {x y : ↥(T ∩ T')}
    (φ : WhitneyClass T T' (x : X) y) (δ : ℤˣ) : Prop :=
  ∀ (r : StripRep d X) (b : StripBorder d), r.IsOver φ →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      o'.sign φ J r b = δ * o.sign φ J r b

include h𝒦 hF hK in
/-- **A disc spliced at the first corner** multiplies the ratio by that of the disc. -/
theorem exists_ratio_spliceFirst (h : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hJ : IsTamedPath Tα Tβ Jab) (hJ𝒥 : Jab ∈ 𝒥) (hJ𝒥' : Jab ∈ 𝒥')
    {oab : CoherentOrientation 𝒥 Tα Tβ} {oab' : CoherentOrientation 𝒥' Tα Tβ}
    (ho : o.HasIncomingLaw oab Jab Jbc Jac) (ho' : o'.HasIncomingLaw oab' Jab Jbc Jac)
    {x' x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)} {φ : WhitneyClass Tα Tβ (x' : X) x}
    (hδ : HasPathRatio (x := x') (y := x) Jab oab oab' φ δ)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} (hr : IsOverTriangle r K ψ)
    (hst : ∀ R ≥ R₀, IsTriangleStatic r K Jab Jbc Jac R)
    (hε : IsRatioAt (o.sign ψ) (o'.sign ψ) K r ε) :
    ∃ r', IsOverTriangle r' K (spliceFirst φ ψ) ∧
      IsRatioAt (o.sign (spliceFirst φ ψ)) (o'.sign (spliceFirst φ ψ)) K r' (δ * ε) := by
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion d
  obtain ⟨sgn, hsgn⟩ := exists_isTriangleSignSystem hs hins
  obtain ⟨r', R, hR, hr', hst', hfr⟩ := exists_matching_first h hα hβ hJ x'.2 φ hr hst
  obtain ⟨b, hb⟩ := exists_framing hF h𝒦 hK hr
  obtain ⟨b', hb'⟩ := hJ.exists_framing hF.1 hr'
  refine exists_isRatioAt_of_eventually h𝒦 hK
    ⟨R + 1, fun T hT => isOverTriangle_spliceFirst hr' hr hst' (hst R hR) hfr hT⟩
    ((hasTriangleGlueLaws hF hs hsgn).incoming Jab Jbc Jac φ ψ K r' r b' b R hJ (h𝒦 K hK) hr' hr
      hst' (hst R hR) hfr hb' hb)
    (gluingSign_mul_ne_zero hF hs hsgn (h𝒦 K hK) hr hb hF.1 hJ hr' hb')
    (ho φ ψ K r' r b' b R hJ𝒥 hK hr' hr hst' (hst R hR) hfr hb' hb) ?_
  rw [← gluingSign_mul, Units.val_mul, mul_mul_mul_comm, ← hε b hb, ← hδ r' b' hr' hb']
  exact ho' φ ψ K r' r b' b R hJ𝒥' hK hr' hr hst' (hst R hR) hfr hb' hb

include h𝒦 hF hK in
/-- **A disc spliced at the last corner** multiplies the ratio by that of the disc. -/
theorem exists_ratio_spliceThird (h : IsStraightPair (d := d) Tα Tγ) (hα : IsClosed Tα)
    (hγ : IsClosed Tγ) (hJ : IsTamedPath Tα Tγ Jac) (hJ𝒥 : Jac ∈ 𝒥) (hJ𝒥' : Jac ∈ 𝒥')
    {oac : CoherentOrientation 𝒥 Tα Tγ} {oac' : CoherentOrientation 𝒥' Tα Tγ}
    (ho : o.HasOutgoingLaw oac Jab Jbc Jac) (ho' : o'.HasOutgoingLaw oac' Jab Jbc Jac)
    {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v v' : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
    {φ : WhitneyClass Tα Tγ (v : X) v'} (hδ : HasPathRatio (x := v) (y := v') Jac oac oac' φ δ)
    (hr : IsOverTriangle r K ψ) (hst : ∀ R ≥ R₀, IsTriangleStatic r K Jab Jbc Jac R)
    (hε : IsRatioAt (o.sign ψ) (o'.sign ψ) K r ε) :
    ∃ r', IsOverTriangle r' K (spliceThird ψ φ) ∧
      IsRatioAt (o.sign (spliceThird ψ φ)) (o'.sign (spliceThird ψ φ)) K r' (δ * ε) := by
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion d
  obtain ⟨sgn, hsgn⟩ := exists_isTriangleSignSystem hs hins
  obtain ⟨r', R, hR, hr', hst', hfr⟩ := exists_matching_third h hα hγ hJ v'.2 φ hr hst
  obtain ⟨b, hb⟩ := exists_framing hF h𝒦 hK hr
  obtain ⟨b', hb'⟩ := hJ.exists_framing hF.2.2 hr'
  refine exists_isRatioAt_of_eventually h𝒦 hK
    ⟨R + 1, fun T hT => isOverTriangle_spliceThird hr hr' (hst R hR) hst' hfr hT⟩
    ((hasTriangleGlueLaws hF hs hsgn).outgoing Jab Jbc Jac ψ φ K r r' b b' R hJ (h𝒦 K hK) hr hr'
      (hst R hR) hst' hfr hb hb')
    (by rw [mul_comm]; exact gluingSign_mul_ne_zero hF hs hsgn (h𝒦 K hK) hr hb hF.2.2 hJ hr' hb')
    (ho ψ φ K r r' b b' R hJ𝒥 hK hr hr' (hst R hR) hst' hfr hb hb') ?_
  rw [← gluingSign_mul, Units.val_mul, mul_comm (δ : ℤ), mul_mul_mul_comm, ← hε b hb,
    ← hδ r' b' hr' hb']
  exact ho' ψ φ K r r' b b' R hJ𝒥' hK hr hr' (hst R hR) hst' hfr hb hb'

include h𝒦 hF hK in
/-- **A disc spliced at the middle corner** multiplies the ratio by that of the disc, corrected by
the index of the disc if the degrees of the first corner differ. -/
theorem exists_ratio_spliceSecond (h : IsStraightPair (d := d) Tβ Tγ) (hβ : IsClosed Tβ)
    (hγ : IsClosed Tγ) (hJ : IsTamedPath Tβ Tγ Jbc) (hJ𝒥 : Jbc ∈ 𝒥) (hJ𝒥' : Jbc ∈ 𝒥')
    {obc : CoherentOrientation 𝒥 Tβ Tγ} {obc' : CoherentOrientation 𝒥' Tβ Tγ} {x : ↥(Tα ∩ Tβ)}
    {a e : ZMod 2} (ho : o.HasCornerLaw obc Jab Jbc Jac x a)
    (ho' : o'.HasCornerLaw obc' Jab Jbc Jac x (a + e)) {g : ↥(Tβ ∩ Tγ) → ℤˣ}
    (hg : FloerTheory.TriangleSystems.IsIndexParity Tβ Tγ Jbc g) {y' y : ↥(Tβ ∩ Tγ)}
    {v : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {φ : WhitneyClass Tβ Tγ (y' : X) y}
    (hδ : HasPathRatio (x := y') (y := y) Jbc obc obc' φ δ) (hr : IsOverTriangle r K ψ)
    (hst : ∀ R ≥ R₀, IsTriangleStatic r K Jab Jbc Jac R)
    (hε : IsRatioAt (o.sign ψ) (o'.sign ψ) K r ε) :
    ∃ r', IsOverTriangle r' K (spliceSecond φ ψ) ∧ IsRatioAt (o.sign (spliceSecond φ ψ))
      (o'.sign (spliceSecond φ ψ)) K r' ((g y' * g y) ^ e.val * (δ * ε)) := by
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion d
  obtain ⟨sgn, hsgn⟩ := exists_isTriangleSignSystem hs hins
  obtain ⟨r', R, hR, hr', hst', hfr⟩ :=
    exists_matching_second (h𝒦 K hK) h hβ hγ hJ y'.2 φ hr hst
  obtain ⟨b, hb⟩ := exists_framing hF h𝒦 hK hr
  obtain ⟨b', hb'⟩ := hJ.exists_framing hF.2.1 hr'
  refine exists_isRatioAt_of_eventually h𝒦 hK
    (exists_isOverTriangle_spliceSecond (h𝒦 K hK) hJ.1 hr hr' (hst R hR) hst' hfr)
    ((hasTriangleGlueLaws hF hs hsgn).corner Jab Jbc Jac ψ φ K r r' b b' R hJ (h𝒦 K hK) hr hr'
      (hst R hR) hst' hfr hb hb')
    (gluingSign_mul b' b _ _ ▸ mul_ne_zero (pow_ne_zero _ (by decide))
      (gluingSign_mul_ne_zero hF hs hsgn (h𝒦 K hK) hr hb hF.2.1 hJ hr' hb'))
    (ho ψ φ K r r' b b' R hJ𝒥 hK hr hr' (hst R hR) hst' hfr hb hb') ?_
  have key : (((g y' * g y) ^ e.val * (δ * ε) : ℤˣ) : ℤ) * ((-1) ^ (a.val * (b'.m + b'.n)) *
      (obc.sign φ Jbc r' b' * o.sign ψ K r b)) = (-1) ^ ((a + e).val * (b'.m + b'.n)) *
        (obc'.sign φ Jbc r' b' * o'.sign ψ K r b) := by
    rw [FloerTheory.TriangleSystems.neg_one_pow_zmod_add, mul_comm e.val,
      pow_mul _ (b'.m + b'.n) e.val, hε b hb, hδ r' b' hr' hb', ← hg φ r' b' hr' hb']
    push_cast
    ring
  rw [← gluingSign_mul, key]
  exact ho' ψ φ K r r' b b' R hJ𝒥' hK hr hr' (hst R hR) hst' hfr hb hb'

end RefinedNotions

end
