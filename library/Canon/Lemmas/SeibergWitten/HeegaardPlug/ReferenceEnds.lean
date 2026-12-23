/-
The ends of lines at rest and the reference curves.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurveEnds

/-!
# Ends of lines at rest and reference curves

The reference curve of a static end was chosen once for all lines. Functions on the wide strip do
not see the difference of this curve and any other curve of the same lines at rest.

## Main results

* `SeibergWitten.HeegaardPlug.IsAligning.holdsWithScale_hasSameEnd`: **all curves of the lines at
  rest are the reference end**, for all fine fields.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open FloerAnalysis.TR HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- Properties of the frame and of one vector field with fixed coordinates are those of all fields
with this frame. -/
theorem ExactField.of_frame_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {m : M → Fin 3 → ℝ} {G G' : ExactField o}
    (h : G.frame = G'.frame) {p : ∀ e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ →
        ((y : M) → TangentSpace (𝓡 3) y) → Prop}
    (hp : p G.frame G.isFrame fun y => G.vector (m y) y) :
    p G'.frame G'.isFrame fun y => G'.vector (m y) y := by
  have h1 {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} (h : G.frame = e)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
      p e he fun y => ∑ k, m y k • e k y := by
    subst h
    exact hp
  exact h1 h G'.isFrame

section Signs

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {or : E.Orientations} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {δ ℓ : ℝ}

/-- The frame of a constant disc is invertible. -/
theorem StripSigns.bijective_restFrame (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2))
    (x : E.Generator) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Function.Bijective (Ω.restFrame ℓ x s) :=
  (Ω.tori.bijective_β _ x.2.1).comp
    ((ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_endRotation _ s)).comp
      (ContinuousLinearMap.isUnit_iff_bijective.1 (((Ω.isCornerFrame hℓ).isFramePath
        ⟨x.2.2, x.2.1⟩ 0).isUnit 1 (by simp) (s, 0) ⟨hs, trivial⟩)))

end Signs

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L w : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **All curves of the lines at rest** of a static end are its reference end, for all fine
fields. -/
theorem IsAligning.holdsWithScale_hasSameEnd (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram E.upper E.lower c T) (hw : 0 < w) (Ω : StripSigns E or P ν δ₀)
    (m : Y → Fin 3 → ℝ) {y : E.Generator} {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy : ∀ j, P j (y' j) ∈ points y.1) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ μ _} s _ N =>
      ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsStripSize s Z → ∀ {k : ℕ},
      Z.toStripBounds.IsAtLeast k → ∀ {e : StopEnd E} {X' : EndCurve Y (E.genus + 1 - 1)},
      N.IsEndCurve Ω s k m e X' →
      -- the other curve
      ∀ {G : ExactField (-o)} {X : WideCurve Y (E.genus + 1 - 1)}
        {ξ h : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ → ℝ}, G.frame = e.1.frame →
        G.field = e.1.field → let u (y : Y) := G.vector (m y) y
        N.IsStillCurve s G e.2.1.1 (Ω.restFrame (ε n * δ n) e.2.1) ξ h X →
        X.IsWide G.isFrame u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' → X.IsStatic Z.c →
        X.Z = ∅ → N.HasPlainWalls s Z G.isFrame u X →
        (∀ q ∈ HeegaardFloer.strip, X.S q = Ω.restPotential (ε n * δ n) (ε n) μ e.2.1 q.1) →
          X.HasSameEnd e.1.isFrame (fun y => e.1.vector (m y) y) Z X'.curve := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hsize : HoldsWithScale F w A P ν ε δ fun {n d H μ B} s _ _ => 156 ≤ s.room ∧ 2 < d ∧ 0 < μ ∧
      H.radius = s.handle.radius ∧ H.radius 1 < B ∧ ε n ∈ Ioo 0 (1 / 2) ∧ δ n ∈ Ioc 0 δ₀ ∧
        δ n ≤ 1 := by
    refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd _ _ _ => ?_⟩
    filter_upwards [hA.eventually_le, hA.tendsto_right.eventually_le_const one_pos,
      hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hδ hδ1 hε
    refine .of_forall fun _ => .of_forall fun _ H' hH' _ => ?_
    filter_upwards [eventually_gt_atTop (H'.radius 1)] with B hB
    refine .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ _ _
    exact ⟨hl, by linarith, hμ, hH'.radius_eq, hB, ⟨hA.pos_left n, hε⟩, ⟨hA.pos_right n, hδ⟩, hδ1⟩
  refine (hsize.and (hA.holdsWithScale_injective_frame hF hD hw ⟨y.2.2, y.2.1⟩ hy)).mono ?_
  rintro n d H μ B s η N ⟨⟨hs, hd, hμ, hH, hB, hε, hδ, hδ1⟩, hΓ⟩ Z hZ k hk e X' hX' G X ξ h hf hv u
    hX hXw hXs h0 hR hS
  obtain ⟨hXw, hR⟩ := ExactField.of_frame_eq hf (p := fun e he u =>
    X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' ∧ N.HasPlainWalls s Z he u X)
    ⟨hXw, hR⟩
  replace hX : N.IsStillCurve s e.1 e.2.1.1 (Ω.restFrame (ε n * δ n) e.2.1) ξ h X :=
    { hX with field_eq := hv ▸ hX.field_eq }
  obtain ⟨Λ, hΛ, -, hΛX, -⟩ := hX'.exists_line hZ hk
  obtain ⟨ξ', h', hξ⟩ := hX'.exists_isStillCurve
  obtain ⟨h3, h4⟩ := hD.nodup_points e.2.1.2.symm
  exact hX.hasSameEnd hξ hs hw hd hε hδ.1 hμ (fun j => (hA.isSqueeze j).mono hδ.2) hH hB h3
    (fun h => h4 _ h ⟨0, by simp, rfl⟩) (fun t ht => (Ω.bijective_restFrame ⟨mul_pos hε.1 hδ.1, by
      nlinarith [hε.1, hε.2, hδ.1]⟩ _ (Ioo_subset_Icc_self ht)).surjective) hΓ hZ hXw
    ⟨_, hΛX ▸ Λ.hasLine.isWide⟩ hXs (hΛX ▸ hΛ.isStatic) h0 (hΛX ▸ hΛ.region_eq) hR
    (hΛX ▸ Λ.isRayCurve.hasPlainWalls) fun q hq => (hS q hq).trans (hX'.potential_eq q hq).symm

end SeibergWitten.HeegaardPlug
