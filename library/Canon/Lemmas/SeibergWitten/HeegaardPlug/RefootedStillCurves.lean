/-
Curves of lines at rest, if their places change off the wide strips.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Corner
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReferenceEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RefootedWalls

/-!
# Refooted curves of lines at rest

At the points of lines at rest some function on the strip is seen. So a curve of these lines stays
one if its projection to the strip changes, but not at the zeros over the strip.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.of_places`: **refooted curves.**
* `SeibergWitten.HeegaardPlug.IsAligning.holdsWithScale_isStillCurve_places`: the same for the
  reference curves, for all fine fields.
* `SeibergWitten.HeegaardPlug.IsAligning.holdsWithScale_hasSameEnd_places`: in the frame of another
  static end they are its reference curves.
-/

open Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Set
open SeibergWitten.VortexSurface SymmetricProductSpace
open scoped ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section Places

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {G G₁ : ExactField o} {x : SymmetricProductSpace S g}
  {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h : Fin g ⊕ Fin g → ℝ → ℝ}
  {X : WideCurve M g} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {Z : StripSize g} {A₀ c₀ : ℝ}

/-- **A curve of lines at rest with other places** off the strip, and with another tube, is one,
too. The exact field changes away from the zeros over the strip. -/
theorem AlignedField.IsStillCurve.of_places (hX : N.IsStillCurve s G x W ξ h X)
    (hXw : X.IsWide he u Z.K Z.κ A₀ Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hXs : X.IsStatic c₀)
    (h0 : X.Z = ∅) (hZ : N.IsStripSize s Z) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ) (hδ : 0 < δ) (hν : ∀ j, IsSqueeze w δ (P j) (ν j))
    (hH : H.radius = s.handle.radius) (hB : H.radius 0 < B) (hx : (points x).Nodup)
    (hx₀ : c.symm 0 ∉ points x) (hW : ∀ t ∈ Ioo (0 : ℝ) 1, Function.Surjective (W t))
    (hΓ : ∀ j, ∀ y ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j), Function.Injective
      ((s.axis o ι a b c T L j).frame H ((N.delay j + (1 - 2 * ε) * y) / μ)))
    {Ω : Set (ℝ × M)} {d' : ℝ} {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {π : ℝ × M → ℂ} {w' : ℝ → M → ℝ} (hπ : ∀ y, X.σ 0 y = 0 → X.IsOverStrip Z (0, y) →
      π (0, y) = X.π (0, y) ∧ G₁.field y = G.field y) :
    N.IsStillCurve s G₁ x W ξ h
      { X with Ω := Ω, d := d', foot := foot, R := R, π := π, w := w' } := by
  have key {y : M} (hy : (∃ z ∈ Icc (0 : ℝ) 1, ∃ p ∈ points x,
        (F.pageMap (ε + (1 - 2 * ε) * z, p)).2 = y) ∨
      ∃ (j : Fin g ⊕ Fin g) (z : ℝ), let p := edgeCoord (zeroSign j) z
        p.re ∈ Ioo (N.axisPlace 0 j) 0 ∧
          N.line j (ξ j (-(1 - 2 * ε) * p.re), -(1 - 2 * ε) * p.re) = y ∨
        p.re ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j) ∧
          N.handle j (spacePoint ((s.axis o ι a b c T L j).point (N.neckTime j z), 0)) = y) :
      π (0, y) = X.π (0, y) ∧ G₁.field y = G.field y := by
    obtain ⟨h1, j, b, h2, h3⟩ := hX.exists_apply_ne_zero_of_cases hXw hXs h0 hZ hs hw hd hε hμ hδ hν
      hH hB hx hx₀ hW hΓ hy
    exact hπ y h1 ⟨j, b, ⟨notMem_empty _, h2⟩, .inl h3⟩
  exact { hX with
    page := fun z hz φ hφ y r hy hxr => by
      obtain ⟨h1, h2, h3⟩ := hX.page z hz hφ hy hxr
      exact ⟨h1, (key (.inl ⟨z, hz, _, (symm_add_coordinate_mem hxr).2, rfl⟩)).1.trans h2, h3⟩
    line := fun j z hz => by
      obtain ⟨h1, h2, h3⟩ := hX.line j z hz
      exact ⟨h1, (key (.inr ⟨j, z, .inl ⟨hz, rfl⟩⟩)).1.trans h2, h3⟩
    axis := fun j z hz => by
      obtain ⟨h1, h2, h3⟩ := hX.axis j z hz
      exact ⟨h1, (key (.inr ⟨j, z, .inr ⟨hz, rfl⟩⟩)).1.trans h2, h3⟩
    field_eq := fun h1 hL => by
      rw [(key (hX.cases h1 hL)).2]
      exact hX.field_eq h1 hL }

end Places

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L w : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **The refooted reference curves** are curves of lines at rest, for all fine fields. -/
theorem IsAligning.holdsWithScale_isStillCurve_places (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram E.upper E.lower c T) (hw : 0 < w)
    (Ω : StripSigns E or P ν δ₀) (m : Y → Fin 3 → ℝ) {y : E.Generator}
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hy : ∀ j, P j (y' j) ∈ points y.1) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s _ N =>
      ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsStripSize s Z → ∀ {k : ℕ},
      Z.toStripBounds.IsAtLeast k → ∀ {e : StopEnd E} {X : EndCurve Y (E.genus + 1 - 1)},
      N.IsEndCurve Ω s k m e X → ∃ ξ h : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ → ℝ,
      ∀ {G : ExactField (-o)} {V : Set (ℝ × Y)} {d' : ℝ} {foot : ℝ × Y → ℝ × Y}
        {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {π : ℝ × Y → ℂ} {w' : ℝ → Y → ℝ},
        (∀ y, X.curve.σ 0 y = 0 → X.curve.IsOverStrip Z (0, y) →
          π (0, y) = X.curve.π (0, y) ∧ G.field y = e.1.field y) →
        N.IsStillCurve s G e.2.1.1 (Ω.restFrame (ε n * δ n) e.2.1) ξ h
          { X.curve with Ω := V, d := d', foot := foot, R := R, π := π, w := w' } := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hsize : HoldsWithScale F w A P ν ε δ fun {n d H μ B} s _ _ => 156 ≤ s.room ∧ 2 < d ∧ 0 < μ ∧
      H.radius = s.handle.radius ∧ H.radius 0 < B ∧ ε n ∈ Ioo 0 (1 / 2) ∧ δ n ∈ Ioc 0 δ₀ ∧
        δ n ≤ 1 := by
    refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd _ _ _ => ?_⟩
    filter_upwards [hA.eventually_le, hA.tendsto_right.eventually_le_const one_pos,
      hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hδ hδ1 hε
    refine .of_forall fun _ => .of_forall fun _ H' hH' _ => ?_
    filter_upwards [eventually_gt_atTop (H'.radius 0)] with B hB
    refine .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ _ _
    exact ⟨hl, by linarith, hμ, hH'.radius_eq, hB, ⟨hA.pos_left n, hε⟩, ⟨hA.pos_right n, hδ⟩, hδ1⟩
  refine (hsize.and (hA.holdsWithScale_injective_frame hF hD hw ⟨y.2.2, y.2.1⟩ hy)).mono ?_
  rintro n d H μ B s η N ⟨⟨hs, hd, hμ, hH, hB, hε, hδ, hδ1⟩, hΓ⟩ Z hZ k hk e X hX
  obtain ⟨Λ, hΛ, -, hΛX, -⟩ := hX.exists_line hZ hk
  obtain ⟨ξ, h, hξ⟩ := hX.exists_isStillCurve
  obtain ⟨h3, h4⟩ := hD.nodup_points e.2.1.2.symm
  exact ⟨ξ, h, hξ.of_places (hΛX ▸ Λ.hasLine.isWide) (hΛX ▸ hΛ.isStatic) (hΛX ▸ hΛ.region_eq) hZ hs
    hw hd hε hμ hδ.1 (fun j => (hA.isSqueeze j).mono hδ.2) hH hB h3
    (fun h => h4 _ h ⟨0, by simp, rfl⟩) (fun t ht => (Ω.bijective_restFrame ⟨mul_pos hε.1 hδ.1, by
      nlinarith [hε.1, hε.2, hδ.1]⟩ _ (Ioo_subset_Icc_self ht)).surjective) hΓ⟩

/-- **A refooted reference curve** is the reference curve of another static end, if it is wide in
the frame of this end, for all fine fields. -/
theorem IsAligning.holdsWithScale_hasSameEnd_places (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram E.upper E.lower c T) (hw : 0 < w)
    (Ω : StripSigns E or P ν δ₀) {m : Y → Fin 3 → ℝ} (hm : ∀ y, m y ⬝ᵥ m y = 1) {y : E.Generator}
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hy : ∀ j, P j (y' j) ∈ points y.1) :
    HoldsWithScale F w A P ν ε δ fun s _ N =>
      ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsStripSize s Z → ∀ {k : ℕ},
      Z.toStripBounds.IsAtLeast k → ∀ {e e' : StopEnd E} {X X' : EndCurve Y (E.genus + 1 - 1)},
      N.IsEndCurve Ω s k m e X → N.IsEndCurve Ω s k m e' X' → e.2 = e'.2 →
      ∀ {G : ExactField (-o)}, G.frame = e'.1.frame → G.field = e'.1.field →
      ∀ {V : Set (ℝ × Y)} {d' : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
        {π : ℝ × Y → ℂ} {w' : ℝ → Y → ℝ},
        (∀ y, X.curve.σ 0 y = 0 → X.curve.IsOverStrip Z (0, y) →
          π (0, y) = X.curve.π (0, y) ∧ G.field y = e.1.field y) →
        (∀ p j, π p ∈ stripPart Z.r ∅ Z.q' j → π p = X.curve.π p) →
        let X₁ := { X.curve with Ω := V, d := d', foot := foot, R := R, π := π, w := w' }
        X₁.IsWide G.isFrame (fun y => G.vector (m y) y) Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q
          Z.q' → X₁.IsStatic Z.c →
          X₁.HasSameEnd e'.1.isFrame (fun y => e'.1.vector (m y) y) Z X'.curve := by
  refine ((hA.holdsWithScale_hasSameEnd hF hD hw Ω m hy).and
    (hA.holdsWithScale_isStillCurve_places hF hD hw Ω m hy)).mono ?_
  rintro n d H μ B s η N ⟨hsame, hstill⟩ Z hZ k hk e e' X X' hX hX' he G hf hv V d' foot R π w' hσ
    hπ X₁ hXw hXs
  obtain ⟨Λ, hΛ, -, hΛX, -⟩ := hX.exists_line hZ hk
  have h0 : X.curve.Z = ∅ := hΛX ▸ hΛ.region_eq
  have hW : N.HasPlainWalls s Z e.1.isFrame (fun y => e.1.vector (m y) y) X.curve :=
    hΛX ▸ Λ.isRayCurve.hasPlainWalls
  have hn (G : ExactField (-o)) (y : Y) : direction G.isFrame (fun y => G.vector (m y) y) y = m y :=
    direction_sum_smul G.isFrame ((Finset.sum_congr rfl fun j _ => sq _).trans (hm y))
  obtain ⟨ξ, h, h1⟩ := hstill hZ hk hX
  exact hsame hZ hk hX' hf hv (he ▸ h1 hσ) hXw hXs h0 (hW.refooted h0 (fun y => (hn G y).trans
    (hn e.1 y).symm) hπ V d' foot R w') (he ▸ hX.potential_eq)

end SeibergWitten.HeegaardPlug
