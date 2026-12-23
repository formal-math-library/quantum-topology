/-
The ends of carried curves of lines at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedStillCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineInPlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReferenceEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedNormalFields

/-!
# Carried ends of lines at rest

A full turn in the neck of a handle carries a field to its copy, and the curve of its lines at rest
to that of the copy. So functions on the wide strip do not see the difference of the carried curve
and the reference curve of the copy.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasPlainWalls.carried`
* `SeibergWitten.HeegaardPlug.IsAligning.holdsWithScale_isStillCurve_carried`
* `SeibergWitten.HeegaardPlug.IsAligning.holdsWithScale_hasSameEnd_carried`: **the carried end** is
  the reference end.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- **The walls of a carried curve** are plain if those of the curve are. -/
theorem AlignedField.HasPlainWalls.carried {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
    [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {s : FineScale w d} {Z : StripSize g} {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u u' : (y : M) → TangentSpace (𝓡 3) y} {X : WideCurve M g} {R : FrameTurn M}
    (h : N.HasPlainWalls s Z he u X) (hR : R.Carries he u he' u') :
    N.HasPlainWalls s Z he' u' (R.curve X) where
  lift_smul {t y} h0 i hi b := by
    obtain ⟨h1, h2⟩ := h.lift_smul (hR.spinor_eq_zero_iff.1 h0) hi b
    constructor
    · exact (congrArg (R.turn y) h1).trans ((map_neg _ _).trans
        (congrArg Neg.neg (hR.turn_mul_direction y _)))
    · exact (congrArg (R.turn y) h2).trans ((map_neg _ _).trans
        (congrArg Neg.neg (hR.turn_mul_direction y _)))
  wall_eq := h.wall_eq

/-- **The carried curves of lines at rest** are those of the copies, for all fine fields. -/
theorem IsAligning.holdsWithScale_isStillCurve_carried {M S : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ} (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hw : 0 < w) : HoldsWithScale F w A P ν ε δ fun {_ d _ μ _} s _ N =>
      ∀ {x : SymmetricProductSpace S g}
        {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h : Fin g ⊕ Fin g → ℝ → ℝ}
        {G G' : ExactField o} {X : WideCurve M g} {j : Fin g ⊕ Fin g}
        {Φ Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {R : FrameTurn M} {u u' : (y : M) → TangentSpace (𝓡 3) y},
        N.IsStillCurve s G x W ξ h X → c.symm 0 ∉ points x → N.IsFullTurn j Φ Θ →
        G'.IsCopy G (Φ 1) → R.Carries G.isFrame u G'.isFrame u' → R.map = Φ 1 →
        N.IsStillCurve s G' x W (Function.update ξ j fun t =>
          ξ j t - w * neckStep d ((N.delay j - t) / μ)) h (R.curve X) := by
  obtain ⟨r, hr, hcollar⟩ := hA.exists_hasCollar
  have hsize : HoldsWithScale F w A P ν ε δ fun {n d H μ B} s _ _ =>
      s.handle.IsRaised H s.left s.right ∧ 156 ≤ s.room ∧ 2 < d ∧ 0 < μ ∧ ε n ∈ Ioo 0 (1 / 2) ∧
        H.radius d < B ∧ ∀ q ∈ (F n).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) →
          (F n).page q ∉ A n := by
    refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd _ _ _ => ?_⟩
    filter_upwards [hA.eventually_isProductAt,
      hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hFA hεn
    rw [← hF.page_eq n] at hFA
    refine .of_forall fun _ => .of_forall fun _ H' hH' _ => ?_
    filter_upwards [eventually_gt_atTop (H'.radius d)] with B hB
    refine .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ _ _
    exact ⟨hH', hl, by linarith, hμ, ⟨hA.pos_left n, hεn⟩, hB, fun q hq hq2 => (hFA q hq hq2).1⟩
  refine (hsize.and (hA.holds_apply_two_eq_zero hF hw hr hr hcollar).holdsWithScale).mono ?_
  rintro n d H μ B s η N ⟨⟨hH, hs, hd, hμ, hε, hB, hFA⟩, hline⟩ x W ξ h G G' X j Φ Θ R u u' hX hx hΦ
    hG hR hRΦ
  exact hX.carried hμ (hA.pos_right n) hε hw hd hB hs hH.radius_eq hFA (hline j) hA.pos
    ⟨hA.isCollar j, hA.isSqueeze j⟩ hx hΦ hG hR hRΦ

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L w : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **The carried curve of the lines at rest** is the reference end of the copy, for all fine
fields. -/
theorem IsAligning.holdsWithScale_hasSameEnd_carried (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram E.upper E.lower c T) (hw : 0 < w)
    (Ω : StripSigns E or P ν δ₀) (m : Y → Fin 3 → ℝ) {y : E.Generator}
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hy : ∀ j, P j (y' j) ∈ points y.1) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ μ _} s _ N =>
      ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsStripSize s Z → ∀ {k : ℕ},
      Z.toStripBounds.IsAtLeast k → ∀ {e : StopEnd E} {X' : EndCurve Y (E.genus + 1 - 1)},
      N.IsEndCurve Ω s k m e X' →
      -- the copy
      ∀ {G G' : ExactField (-o)} {j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)}
        {Φ Θ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {R : FrameTurn Y}, N.IsFullTurn j Φ Θ → G'.IsCopy G (Φ 1) →
        G'.frame = e.1.frame → G'.field = e.1.field → R.map = Φ 1 →
        R.Carries G.isFrame (fun y => G.vector (m y) y) G'.isFrame (fun y => G'.vector (m y) y) →
      -- the carried curve
      ∀ {X : WideCurve Y (E.genus + 1 - 1)}
        {ξ h : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ → ℝ} (d' : ℝ),
        N.IsStillCurve s G e.2.1.1 (Ω.restFrame (ε n * δ n) e.2.1) ξ h X →
        N.HasPlainWalls s Z G.isFrame (fun y => G.vector (m y) y) X → X.Z = ∅ →
        (∀ q ∈ HeegaardFloer.strip, X.S q = Ω.restPotential (ε n * δ n) (ε n) μ e.2.1 q.1) →
        let X₁ := R.curve { X with d := d' }
        X₁.IsWide G'.isFrame (fun y => G'.vector (m y) y) Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q
          Z.q' → X₁.IsStatic Z.c →
          X₁.HasSameEnd e.1.isFrame (fun y => e.1.vector (m y) y) Z X'.curve := by
  refine ((hA.holdsWithScale_hasSameEnd hF hD hw Ω m hy).and
    (hA.holdsWithScale_isStillCurve_carried hF hw)).mono ?_
  rintro n d H μ B s η N ⟨hsame, hstill⟩ Z hZ k hk e X' hX' G G' j Φ Θ R hΦ hG hf hv hRΦ hR X ξ h d'
    hX hW h0 hS X₁ hXw hXs
  obtain ⟨-, h4⟩ := hD.nodup_points e.2.1.2.symm
  have h1 := hstill (X := { X with d := d' }) { hX with } (fun h => h4 _ h ⟨0, by simp, rfl⟩) hΦ hG
    hR hRΦ
  have h2 : N.HasPlainWalls s Z G'.isFrame (fun y => G'.vector (m y) y) X₁ :=
    AlignedField.HasPlainWalls.carried (X := { X with d := d' }) ⟨hW.lift_smul, hW.wall_eq⟩ hR
  exact hsame hZ hk hX' hf hv h1 hXw hXs h0 h2 hS

end SeibergWitten.HeegaardPlug
