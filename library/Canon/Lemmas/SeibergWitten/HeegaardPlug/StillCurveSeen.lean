/-
Functions are seen at all points of lines at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurveFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillZeros

/-!
# Functions are seen along lines at rest

At each point of a curve of lines at rest some function on the wide strip has a field that is not
zero.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.exists_apply_ne_zero`
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.apply_ne_zero`
-/

open Complex FloerAnalysis.GenericCurves HeegaardFloer Manifold SeibergWitten.VortexSurface Set
open SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {G : ExactField o} {x : SymmetricProductSpace S g}
  {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h : Fin g ⊕ Fin g → ℝ → ℝ}
  {X : WideCurve M g} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {Z : StripSize g} {A₀ c₀ : ℝ}

variable (hX : N.IsStillCurve s G x W ξ h X)
  (hXw : X.IsWide he u Z.K Z.κ A₀ Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hXs : X.IsStatic c₀)
  (h0 : X.Z = ∅) (hZ : N.IsStripSize s Z) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
  (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ) (hδ : 0 < δ) (hν : ∀ j, IsSqueeze w δ (P j) (ν j))
  (hH : H.radius = s.handle.radius) (hB : H.radius 0 < B) (hx : (points x).Nodup)
  (hx₀ : c.symm 0 ∉ points x) (hW : ∀ t ∈ Ioo (0 : ℝ) 1, Function.Surjective (W t))
  (hΓ : ∀ j, ∀ y ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j), Function.Injective
    ((s.axis o ι a b c T L j).frame H ((N.delay j + (1 - 2 * ε) * y) / μ))) {y : M}
include hX hXw hXs h0 hZ hs hw hd hε hμ hδ hν hH hB hx hx₀ hW hΓ

/-- At each point of the pages, of the lines and of the axes some function on the strip is seen. -/
theorem AlignedField.IsStillCurve.exists_apply_ne_zero_of_cases
    (hy : (∃ z ∈ Icc (0 : ℝ) 1, ∃ p ∈ points x, (F.pageMap (ε + (1 - 2 * ε) * z, p)).2 = y) ∨
      ∃ (j : Fin g ⊕ Fin g) (z : ℝ), let p := edgeCoord (zeroSign j) z
        p.re ∈ Ioo (N.axisPlace 0 j) 0 ∧
          N.line j (ξ j (-(1 - 2 * ε) * p.re), -(1 - 2 * ε) * p.re) = y ∨
        p.re ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j) ∧
          N.handle j (spacePoint ((s.axis o ι a b c T L j).point (N.neckTime j z), 0)) = y) :
    X.σ 0 y = 0 ∧ ∃ j b, (X.π (0, y)).re ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) ∧
      X.L (0, y) (EuclideanSpace.single j b) ≠ 0 := by
  have hplace (j : Fin g ⊕ Fin g) {z : ℝ}
      (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (N.rayPlace s s.strip j - 4 * μ) 0) :
      z ∈ Ioo (Z.q' (j.elim id id) false - Z.r) (Z.q' (j.elim id id) true + Z.r) := by
    have h1 := hXw.mem_Ioo Z.r_pos (left_mem_Icc.2 zero_le_one) (j.elim id id)
    have h2 := hXw.mem_Ioo Z.r_pos (right_mem_Icc.2 zero_le_one) (j.elim id id)
    simp only [hZ.q'_eq, hZ.r_eq] at h1 h2 ⊢
    cases j <;> simp [edgePlaces, edgeCoord, zeroSign] at hz h1 h2 ⊢ <;>
      constructor <;> linarith [hz.1, hz.2, h1.1, h2.2]
  have hray (j : Fin g ⊕ Fin g) : N.rayPlace s s.strip j ≤ N.axisPlace 0 j := by
    have h1 := s.hasLongRay
    refine (N.rayPlace_add_le hs hw hd ⟨hε.1.le, hε.2⟩ hμ (r := s.strip) (x := 0) le_rfl
      (add_zero _).le ?_ j).2
    rw [FineScale.strip]
    linarith [h1.add_le, h1.lt, h1.add_le_tubeLength]
  have haxis (j : Fin g ⊕ Fin g) : N.axisPlace 0 j < 0 := by
    rw [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (N.delay_pos hμ (by linarith) j))
      (by linarith [hε.2])
  have hone {i : Fin g} (h : EuclideanSpace.single i (1 : ℂ) i = 0) : False := by simp at h
  obtain ⟨z, hz, p, hp, rfl⟩ | ⟨j, z, ⟨hz, rfl⟩ | ⟨hz, rfl⟩⟩ := hy
  · obtain ⟨h1, h2⟩ := hX.page_apply hx hz hp
    obtain ⟨j, b, hb⟩ := hX.exists_ne_zero hXw hXs h0 Z.r_pos hε hμ hx hx₀ hW hz hp
    exact ⟨h1, j, b, by rw [h2, ofReal_re]; exact hXw.mem_Ioo Z.r_pos hz j, hb⟩
  · obtain ⟨h1, h2, -⟩ := hX.line j z hz
    have h3 := hplace j (z := z) ⟨by linarith [hray j, hz.1], hz.2⟩
    exact ⟨h1, j.elim id id, 1, by rwa [h2, ofReal_re], fun hb =>
      hone (hX.eq_zero_of_line hXw hXs h0 hε hμ hδ hν j hz h3 hb)⟩
  · obtain ⟨h1, h2, -⟩ := hX.axis j z hz
    have h3 := hplace j (z := z) ⟨hz.1, hz.2.trans_lt (haxis j)⟩
    exact ⟨h1, j.elim id id, 1, by rwa [h2, ofReal_re], fun hb =>
      hone (hX.eq_zero_of_axis hXw hXs h0 hs hw hd hε hμ hH hB j hz (hΓ j _ hz) h3 hb)⟩

/-- **At each point of lines at rest** some function on the strip is seen. -/
theorem AlignedField.IsStillCurve.exists_apply_ne_zero (hy : y ∈ N.stillPoints s x ξ) :
    X.σ 0 y = 0 ∧ ∃ j b, (X.π (0, y)).re ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) ∧
      X.L (0, y) (EuclideanSpace.single j b) ≠ 0 := by
  refine hX.exists_apply_ne_zero_of_cases hXw hXs h0 hZ hs hw hd hε hμ hδ hν hH hB hx hx₀ hW hΓ ?_
  obtain h1 | ⟨j, z, h1 | ⟨h1, h2⟩⟩ := hy
  exacts [.inl h1, .inr ⟨j, z, .inl h1⟩, .inr ⟨j, z, .inr ⟨⟨by linarith [h1.1], h1.2⟩, h2⟩⟩]

/-- Where the values of functions on the strip are not all zero, the fields are not all zero. -/
theorem AlignedField.IsStillCurve.apply_ne_zero (hy : X.σ 0 y = 0) (hL : X.L' (0, y) ≠ 0) :
    X.L (0, y) ≠ 0 := by
  obtain ⟨-, j, b, -, hb⟩ := hX.exists_apply_ne_zero_of_cases hXw hXs h0 hZ hs hw hd hε hμ hδ hν hH
    hB hx hx₀ hW hΓ (hX.cases hy (.inr hL))
  exact fun h => hb (by rw [h]; rfl)

end SeibergWitten.HeegaardPlug
