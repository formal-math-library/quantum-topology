/-
Small translates of the upper circles for signed counts.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.PositiveCorner
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.TopDegree

/-!
# Small translates for signed counts

For signed counts that avoid the basepoint it is enough that the domains of discs form antichains.
A small translate of the upper circles that does not depend on generators serves all closed sets of
generators with such antichains: each has a match among the points of the lower circles and the
translate, and the triangles with a corner of the two upper families lead from joined points of the
one set to joined points of the other, over every marked surface.

## Main results

* `RefinedNotions.SignedNaturality.windingSpan_eq_of_isWaveTranslate`: translates have the same
  windings.
* `RefinedNotions.SignedNaturality.nonempty_translate`: translates exist.
* `RefinedNotions.SignedNaturality.exists_matching`: sets of generators have a match.
* `RefinedNotions.SignedNaturality.isUpperCorner_translate`: the corner of the translate.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsBandFamily)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Small translates** have the windings of their circles. -/
theorem windingSpan_eq_of_isWaveTranslate {N : ℕ} {D : MultiDiagram N}
    {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ} {i j l : Fin N}
    (H : IsWaveTranslate D G v v' i j l) :
    windingSpan (range (range ∘ D.curve j)) = windingSpan (range (range ∘ D.curve l)) := by
  obtain ⟨Q, -, -, hG, -⟩ := H.marks
  have h := hG.isSmoothCircleIsotopy_bandCurve H.lt_one H.lt_one'
  rw [← H.curve_eq, ← H.curve_eq'] at h
  exact (FloerTheory.TriangleEdges.windingSpan_le_of_isotopy h).antisymm
    (FloerTheory.TriangleEdges.windingSpan_le_of_isotopy (MOV.isSmoothCircleIsotopy_symm h))

variable {D : PointedDiagram} {A : AnalyticData D} {T S : Set D.Generator}

/-- **Small translates** of the upper circles exist, without any generators. -/
theorem nonempty_translate (A : AnalyticData D) (hk : D.k = 1) : Nonempty (UpperTranslate A ∅) :=
  nonempty_upperTranslate A hk (fun _ _ _ => Iff.rfl) fun _ h => h.elim

variable (U : UpperTranslate A T)

/-- **Closed sets of generators have a match** among the points of the lower circles and the
translate, with antichains of domains if they have them. -/
theorem exists_matching (hk : D.k = 1) (hS : IsClassClosed D S) :
    ∃ G : Set (U.multi.Generator 0 2), MatchesAlong (D := U.multi) (i := 0) U.top G S ∧
      ∀ f, IsDiscSetting D f S → IsDiscSetting (U.multi.pair 0 2 (by decide)) f G := by
  have H := U.isWaveTranslate.swap
  obtain ⟨Q, -, hw, hG, -⟩ := H.marks
  have hG' : IsBandFamily (range D.w) U.bands :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hw hp')⟩
  obtain ⟨-, θ, hθ, -⟩ := exists_top_of_lower_upper (E := U.multi.pair 1 2 (by decide)) hk hG'
    H.lt_one H.lt_one' H.ne H.curve_eq H.curve_eq'
  obtain ⟨G, -, hSG⟩ := H.exists_matchesAlong (by decide) (by decide) (by decide) hθ hS
  exact ⟨G, H.matchesAlong_swap (by decide) (by decide) (by decide) hθ U.top_eq hS hSG, fun f h =>
    IsDiscSetting.of_isWaveTranslate (D := U.multi) (i := 0) (j := 1) (hij := by decide) (by decide)
      (by decide) h H hθ hSG⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The corner of a small translate.** -/
theorem isUpperCorner_of_isWaveTranslate {M : MultiDiagram 3} (Δ : MultiAnalyticData M)
    {i j l : Fin 3} {B : Fin M.d → ℝ × ℝ → M.Surface} {v v' : ℝ × ℝ} (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (H : IsWaveTranslate M B v v' i j l) (hk : M.k = 1) (m : Fin M.k)
    {θ : M.Generator j l} (hθ : θ.1 = SymmetricProductSpace.mk (Isotopy.topPoint B v v'))
    {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)}
    (h₁ : IsDiscSetting (M.pair i j hij) .hat S₁) (h₃ : IsDiscSetting (M.pair i l hil) .hat S₃)
    (h : MatchesAlong θ S₁ S₃) : IsUpperCorner M m S₁ S₃ := by
  obtain ⟨P, hP⟩ := exists_regularPath Δ hij
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  obtain ⟨J, rfl, rfl, -⟩ := exists_paths_eq hij hjl P Q P
  have C := isTriangleCorner_of_isWaveTranslate Δ hij hjl hil H hk hθ h₁ h m hP hQ
  have hf : (-1 : ℤ) ∉ Flavour.hat.levels := fun h =>
    absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
  exact ⟨⟨⟨hij, hjl, hil⟩, hk, h₁, ⟨isClassClosed_torsionGenerators m hjl,
      fun x _ y _ => C.antichain₂ x trivial y trivial, fun h => absurd h hf⟩,
    h₃, fun x hx y _ => C.triangles x hx y trivial, fun h => absurd h hf⟩,
    fun _ _ h ψ ψ' => (joinedPoints_iff_upper hk hij hjl hil (windingSpan_eq_of_isWaveTranslate H) h
      ψ ψ').1⟩

/-- **The corner of the translate** over a marked surface. -/
theorem isUpperCorner_translate (hk : D.k = 1) (m : Fin D.k) {G : Set (U.multi.Generator 0 2)}
    (hG : IsDiscSetting (U.multi.pair 0 2 (by decide)) .hat G) (hS : IsDiscSetting D .hat S)
    (hGS : MatchesAlong (D := U.multi) (i := 0) U.top G S) (X : MarkedSurface D.Surface) :
    IsUpperCorner (markedMulti U.multi X) m (markedPoint U.multi X 0 2 '' G)
      (markedPoint U.multi X 0 1 '' S) :=
  isUpperCorner_of_isWaveTranslate (M := markedMulti U.multi X) (U.dataAt X) (by decide) (by decide)
    (by decide) (isWaveTranslate_marked X U.isWaveTranslate) hk m
    (markedPoint_top X U.isWaveTranslate U.top_eq)
    (isDiscSetting_marked (D := U.multi.pair 0 2 (by decide)) X hG) (isDiscSetting_marked X hS)
    (matchesAlong_marked X hGS)

end RefinedNotions.SignedNaturality
