/-
The ends of a line in a plug and the reference curves of their labels.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscsAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingCurveEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingRays
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurveEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedStillCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedWide

/-!
# Ends with one label

The curve of a line comes to rest at a curve that does not move. The reference curve of the static
end with the same label was chosen once for all lines. Functions on the wide strip do not see the
difference of the two curves.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsEndCurve.hasSameEnd`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer Manifold SeibergWitten.VortexSurface Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {k : ℕ}
  {m : Y → Fin 3 → ℝ} {e : StopEnd E} {X' : EndCurve Y (E.genus + 1 - 1)}

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Fields with equal frames have the same curves. -/
private theorem of_frame_eq {G G' : ExactField (-o)} (h : G.frame = G'.frame)
    {p : ∀ e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ →
        ((y : Y) → TangentSpace (𝓡 3) y) → Prop}
    (hp : p G.frame G.isFrame fun y => G.vector (m y) y) :
    p G'.frame G'.isFrame fun y => G'.vector (m y) y := by
  have h1 {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (h : G.frame = e)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
      p e he fun y => ∑ k, m y k • e k y := by
    subst h
    exact hp
  exact h1 h G'.isFrame

/-- **The curve of a line at its end and the reference curve** of the label, with `k'` whole
turns. -/
theorem AlignedField.IsEndCurve.hasSameEnd (h : N.IsEndCurve Ω s k m e X')
    (hD : IsPlugDiagram E.upper E.lower c T) (hs : 156 ≤ s.room) (hμ : 10 * μ ≤ ε * δ)
    (hμ1 : μ ≤ 1) {Z : StripSize (E.genus + 1 - 1)} (hZ : N.IsStripSize s Z)
    (hk : Z.toStripBounds.IsAtLeast k) (he : e.1.frame = N.frame)
    -- the curve at rest
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} {k' : ℤ}
    {X : WideCurve Y (E.genus + 1 - 1)}
    (hX : N.IsRestingCurve s (fun y => N.vector (m y) y) e.1 e.2.1.1 x'
      (fun t v => Ω.restFrame (ε * δ) e.2.1 t (middleTurn k' t v)) X)
    (hXw : X.IsWide N.isFrame (fun y => N.vector (m y) y) Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q
      Z.q') (hXs : X.IsStatic Z.c)
    (hS : ∀ {S₁ S₂}, (∀ q ∈ HeegaardFloer.strip, S₁ q = Ω.restPotential (ε * δ) ε μ e.2.1 q.1) →
      IsFramePotential (fun t => middleTurn k' (discPlace ε μ t).re) S₁ S₂ →
        ∀ q ∈ HeegaardFloer.strip, X.S q = S₂ q) :
    X.HasSameEnd N.isFrame (fun y => N.vector (m y) y) Z
      (X'.curve.turned fun t => middleTurn k' (discPlace ε μ t).re) := by
  obtain ⟨h0, _, _, _, _, _, D, _, _, _, _, hP, -, -, hN, -⟩ := id hX
  have hε := hP.mem_Ioc
  have hε' : ε ∈ Icc 0 (1 / 4) := ⟨hε.1.le, hε.2⟩
  obtain ⟨hμ0, hH, hB⟩ : 0 < μ ∧ H.radius = s.handle.radius ∧ H.radius 1 < B := by
    obtain ⟨-, rfl, rfl, rfl, -⟩ := hN
    have h1 : s.handle.radius 1 < s.handle.radius (d + 1) :=
      s.handle.strictMono_radius (by linarith [hP.two_lt])
    exact ⟨D.pos, D.isRaised.radius_eq, D.isRaised.radius_eq ▸ by linarith [D.radius_le]⟩
  have hl := isUnitaryFrame_wholeTurn (d := E.genus + 1 - 1) k' hε' ⟨hμ0.le, hμ1⟩
  obtain ⟨Λ, hΛ, -, hΛX, -⟩ := h.exists_line hZ hk
  obtain ⟨ξ, f, hξ⟩ := h.exists_isStillCurve
  have h1 := of_frame_eq (G' := N.toExactField) he
    (p := fun e he u => X'.curve.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hΛX ▸ Λ.hasLine.isWide)
  have h2 := of_frame_eq (G' := N.toExactField) he
    (p := fun e he u => N.HasPlainWalls s Z he u X'.curve) (hΛX ▸ Λ.isRayCurve.hasPlainWalls)
  obtain ⟨h3, h4⟩ := hD.nodup_points e.2.1.2.symm
  let W (t : ℝ) : (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ) :=
    ((Ω.tori.frameβ e.2.1.1 : _ →L[ℂ] _).restrictScalars ℝ) ∘L
      (endRotation (shiftEnd 0 (Ω.tori.angle e.2.1.1)) t ∘L
        (Ω.corner (ε * δ) e.2.1.1 0 1 t ∘L middleTurn k' t))
  exact (hX.isStillCurve hD hμ).hasSameEnd (hξ.turned_wholeTurn hε' ⟨hμ0, hμ1⟩
    (by linarith [hP.two_lt]) k') hs hP.circumference_pos hP.two_lt ⟨hε.1, by linarith [hε.2]⟩
    (hP.edge_mem_Ioc.1.trans_le hP.edge_le) hμ0 hP.isSqueeze hH hB h3
    (fun h => h4 _ h ⟨0, by simp, rfl⟩)
    (fun t ht => ((hX.contDiffOn_and_bijective (Λ₀ := W) fun _ _ _ => rfl).2 t
      (Ioo_subset_Icc_self ht)).surjective) (fun j y hy => hX.injective_frame j hy) hZ hXw
    ⟨_, h1.turned Z.r_pos hl le_rfl⟩ hXs (hΛX ▸ hΛ.isStatic).turned h0 (hΛX ▸ hΛ.region_eq)
    (hX.hasPlainWalls hs) (h2.turned hl)
    (hS h.potential_eq (WideCurve.isFramePotential_turned hl _))

end SeibergWitten.HeegaardPlug
