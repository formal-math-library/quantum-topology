/-
Small translates of the upper circles make unique isomorphisms.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CircleChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TranslateHalves
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.TranslateHoms

/-!
# Small translates of the upper circles

Related families of circles have hat tops.  Over every marked surface the hat tops of a family of
upper circles and a small translate of it make exactly one morphism of any two regular paths with
the lower circles, and it is an isomorphism.

## Main results

* `RefinedNotions.SignedNaturality.isHalfSetting_translate`: the lower circles, the upper circles and
  their translate are a half setting.
* `RefinedNotions.SignedNaturality.hasTranslateIsos`: the isomorphisms.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {B : AnalyticData D} (U : UpperTranslate B ∅) {S : Set D.Generator}
  {G : Set (U.multi.Generator 0 2)}

/-- When one family counts, the others do not. -/
theorem mem_image_singleton_congr {N : ℕ} (D : MultiDiagram N) (i : Fin N) :
    ∀ a, a ≠ D.curve i → ∀ b, b ≠ D.curve i → (a ∈ D.curve '' {i} ↔ b ∈ D.curve '' {i}) := by
  simp +contextual

/-- The sets of generators of a small translate. -/
def translateSets (S : Set D.Generator) (G : Set (U.multi.Generator 0 2)) :
    ∀ b, Set (U.multi.Generator 0 b)
  | 0 => ∅
  | 1 => S
  | 2 => G

variable {U}

/-- Over a marked surface a small translate makes a half setting. -/
theorem isHalfSetting_translate (hk : D.k = 1) (m : Fin D.k) (hS : IsDiscSetting D .hat S)
    (hG : IsDiscSetting (U.multi.pair 0 2 (by decide)) .hat G) (X : MarkedSurface D.Surface) :
    IsHalfSetting (markedMulti U.multi X) m .hat 0 {2, 1}
      fun b => markedPoint U.multi X 0 b '' translateSets U S G b :=
  isHalfSetting_of_isWaveTranslate (isWaveTranslate_marked X U.isWaveTranslate) (by decide) hk
    (by decide) (by decide) m (isDiscSetting_marked (D := U.multi.pair 0 2 (by decide)) X hG)
    (isDiscSetting_marked X hS)

/-- Over a marked surface the generators of a small translate match along all its points. -/
theorem matchesAlong_translate (hk : D.k = 1)
    (hG : IsDiscSetting (U.multi.pair 0 2 (by decide)) .hat G)
    (h : MatchesAlong (D := U.multi) (i := 0) U.top G S) (X : MarkedSurface D.Surface) :
    (∀ y : (markedMulti U.multi X).Generator 2 1, MatchesAlong (D := markedMulti U.multi X) (i := 0)
      y (markedPoint U.multi X 0 2 '' G) (markedPoint U.multi X 0 1 '' S)) ∧
    ∀ y : (markedMulti U.multi X).Generator 1 2, MatchesAlong (D := markedMulti U.multi X) (i := 0)
      y (markedPoint U.multi X 0 1 '' S) (markedPoint U.multi X 0 2 '' G) :=
  ⟨matchesAlong_of_isWaveTranslate (isWaveTranslate_marked X U.isWaveTranslate) (by decide) hk
    (matchesAlong_marked X h), matchesAlong_swap_of_isWaveTranslate
    (isWaveTranslate_marked X U.isWaveTranslate) (by decide) hk (by decide) (by decide)
    (isDiscSetting_marked (D := U.multi.pair 0 2 (by decide)) X hG).closed
    (matchesAlong_marked X h)⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Small translates of the upper circles** make unique isomorphisms. -/
theorem hasTranslateIsos (W : C(D.Surface, Circle)) (hk : D.k = 1) (m : Fin D.k)
    (hS : IsDiscSetting D .hat S) : HasTranslateIsos W m S where
  hasTranslateHoms {B} U {G} hGS hG X := by
    have hA := mem_image_singleton_congr (markedMulti U.multi X) 0
    have H := isHalfSetting_translate hk m hS hG X
    have h := matchesAlong_translate hk hG hGS X
    exact {
      corner := isUpperCorner_translate U hk m hG hS hGS X
      hasHatTop Δ Q hQ := (hasTops_of_isHalfSetting Δ H _ hA).hasHatTop (by simp) (by simp) hQ
      eq Δ P R hP hR φ φ' hφ hφ' := eq_upper hA H (by simp) (by simp) (fun y _ => h.1 y)
        (fun y _ => h.2 y) hP hR hφ hφ' }
  isIso {B U G Δ X R P θ} hGS hG hR hP hθ := by
    have hA := mem_image_singleton_congr (markedMulti U.multi X) 0
    have H := isHalfSetting_translate hk m hS hG X
    have h := matchesAlong_translate hk hG hGS X
    refine IsSurfaceUpperHom.isIso (M := U.multi) (i := 0) (j := 2) (l := 1) hθ fun ψ hψ => ?_
    exact isIso_upper hA H (by simp) (by simp) (fun y _ => h.1 y) (fun y _ => h.2 y) hR hP hψ

end RefinedNotions.SignedNaturality
