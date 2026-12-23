/-
Curves of lines at rest over one static field are the same ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlacesAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurveLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurveSeen
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurveWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillFunctions
import Canon.Lemmas.SeibergWitten.VortexSurface.SameZeros

/-!
# Ends of lines at rest

Two curves of lines at rest over one static field have the same lines. So functions on the wide
strip do not see the difference of the curves, if these have the same potential.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.hasSameEnd`
-/

open Complex Manifold SeibergWitten.VortexSurface Set SymmetricProductSpace
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {G : ExactField o} {x : SymmetricProductSpace S g}
  {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h ξ₁ h₁ : Fin g ⊕ Fin g → ℝ → ℝ}
  {X X₁ : WideCurve M g} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {Z : StripSize g}

/-- **Curves of lines at rest over one static field** are the same ends, if they have the same
potential. -/
theorem AlignedField.IsStillCurve.hasSameEnd (hX : N.IsStillCurve s G x W ξ h X)
    (hX₁ : N.IsStillCurve s G x W ξ₁ h₁ X₁) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hδ : 0 < δ) (hμ : 0 < μ) (hν : ∀ j, IsSqueeze w δ (P j) (ν j))
    (hH : H.radius = s.handle.radius) (hB : H.radius 1 < B)
    -- the tuple and the frames
    (hx : (points x).Nodup) (hx₀ : c.symm 0 ∉ points x)
    (hW : ∀ t ∈ Ioo (0 : ℝ) 1, Function.Surjective (W t))
    (hΓ : ∀ j, ∀ y ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j), Function.Injective
      ((s.axis o ι a b c T L j).frame H ((N.delay j + (1 - 2 * ε) * y) / μ)))
    -- the curves
    (hZ : N.IsStripSize s Z) (hXw : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hXw₁ : ∃ A, X₁.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hXs : X.IsStatic Z.c) (hXs₁ : X₁.IsStatic Z.c) (h0 : X.Z = ∅) (h0₁ : X₁.Z = ∅)
    (hR : N.HasPlainWalls s Z he u X) (hR₁ : N.HasPlainWalls s Z he u X₁)
    (hS : ∀ q ∈ HeegaardFloer.strip, X.S q = X₁.S q) : X.HasSameEnd he u Z X₁ := by
  obtain ⟨A₁, hXw₁⟩ := hXw₁
  have hd' : 0 ≤ d := by linarith
  have hB0 : H.radius 0 < B := (H.strictMono_radius one_pos).trans hB
  replace hX₁ : N.IsStillCurve s G x W ξ h X₁ := hX.congr hε.2 hX₁ fun j t ht =>
    hX.lines_eq hε.2 hμ hd' hν hZ hδ hX₁ hXw hXw₁ hXs hXs₁ h0 h0₁ hR hR₁ j ht
  have hσ {X : WideCurve M g} {A : ℝ}
      (hXw : X.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X.σ 0) :=
    hXw.isCurveSetting.isNormalSection.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  -- functions are seen at all points of the lines
  have hC (y : M) (hy : y ∈ N.stillPoints s x ξ) := hX.exists_apply_ne_zero hXw hXs h0 hZ hs hw hd
    hε hμ hδ hν hH hB0 hx hx₀ hW hΓ hy
  have hC' : ∀ y ∈ N.stillPoints s x ξ, ∀ X' ∈ ({X, X₁} : Set (WideCurve M g)), X'.σ 0 y = 0 ∧
      ∃ j b, (X'.π (0, y)).re ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) ∧
        X'.L (0, y) (EuclideanSpace.single j b) ≠ 0 := by
    rintro y hy X' (rfl | rfl)
    exacts [hC y hy, hX₁.exists_apply_ne_zero hXw₁ hXs₁ h0₁ hZ hs hw hd hε hμ hδ hν hH hB0 hx hx₀ hW
      hΓ hy]
  refine hXs.hasSameEnd hXs₁ hXw hXw₁ h0 h0₁
    (hX.isClosed_stillPoints hx₀ hs hw hd hε hδ hμ (by rw [hH]) hB) ?_ hC'
    (fun y hy => hX.eventually_iff hX₁ hx hXw hXw₁ h0 h0₁ (hC' y hy)) (fun y hy w _ hw' => ?_)
    (fun j t ht => ?_)
    (hX.stripTerm_eq hX₁ hs hw hd hε hμ hR hR₁ hXw hXw₁ hS)
  · rintro X' (rfl | rfl)
    exacts [fun y => hX.mem_stillPoints hd' hε.2 hμ hZ hXw h0 fun y => hX.apply_ne_zero hXw hXs h0
      hZ hs hw hd hε hμ hδ hν hH hB0 hx hx₀ hW hΓ, fun y => hX₁.mem_stillPoints hd' hε.2 hμ hZ hXw₁
      h0₁ fun y => hX₁.apply_ne_zero hXw₁ hXs₁ h0₁ hZ hs hw hd hε hμ hδ hν hH hB0 hx hx₀ hW hΓ]
  · obtain ⟨h1, j, b, -, hb⟩ := hC y hy
    exact hX.apply_eq_mul hX₁ hs hw hd hε hμ hδ (by rw [hH]) hB0 hx hx₀ he (hσ hXw) (hσ hXw₁) h1
      (.inl fun h => hb (by rw [h]; rfl)) hw'
  · have h1 : t ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) := by
      obtain ⟨-, k1, k2, -⟩ := hXw.hasBarriers.left j
      obtain ⟨-, k3, k4, -⟩ := hXw.hasBarriers.right j
      exact ⟨by linarith [ht.1.1, Z.r_pos], by linarith [ht.1.2, Z.r_pos]⟩
    obtain ⟨k, hk, h2⟩ : ∃ k : Fin g ⊕ Fin g, k.elim id id = j ∧
        (edgeCoord (zeroSign k) t).re ∈ Ico (N.axisPlace 0 k) 0 := by
      have h2 := ht.1
      simp only [hZ.p_eq, edgePlaces, if_true, Bool.false_eq_true, if_false] at h2
      rcases lt_or_ge t 0 with h3 | h3
      · exact ⟨.inr j, rfl, by simpa [edgeCoord, zeroSign] using ⟨h2.1, h3⟩⟩
      · have h4 : 1 < t := lt_of_not_ge fun h4 => ht.2 ⟨h3, h4⟩
        refine ⟨.inl j, rfl, ?_⟩
        simp only [edgeCoord, zeroSign, Sum.elim_inl, ofReal_re, mem_Ico]
        constructor <;> linarith [h2.2]
    subst hk
    rcases h2.1.eq_or_lt with h3 | h3
    · have h4 : N.rayPlace s s.strip k ≤ N.axisPlace 0 k := by
        have h4 := s.hasLongRay
        refine (N.rayPlace_add_le hs hw hd ⟨hε.1.le, hε.2⟩ hμ le_rfl (add_zero s.strip).le ?_ k).2
        rw [FineScale.strip]
        linarith [h4.one_le, h4.add_le, h4.lt, h4.add_le_tubeLength]
      have h5 : (edgeCoord (zeroSign k) t).re ∈
          Ioc (N.rayPlace s s.strip k - 4 * μ) (N.axisPlace 0 k) := ⟨by linarith, h3.ge⟩
      refine ⟨_, .inr ⟨k, t, .inr ⟨⟨by linarith, h3.ge⟩, rfl⟩⟩, ?_, fun b hb => ?_⟩
      · rw [(hX.axis k t h5).2.1, ofReal_re]
      · simpa using hX.eq_zero_of_axis hXw hXs h0 hs hw hd hε hμ hH hB0 k h5 (hΓ k _ h5) h1 hb
    · refine ⟨_, .inr ⟨k, t, .inl ⟨⟨h3, h2.2⟩, rfl⟩⟩, ?_, fun b hb => ?_⟩
      · rw [(hX.line k t ⟨h3, h2.2⟩).2.1, ofReal_re]
      · simpa using hX.eq_zero_of_line hXw hXs h0 hε hμ hδ hν k ⟨h3, h2.2⟩ h1 hb

end SeibergWitten.HeegaardPlug
