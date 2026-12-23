/-
The walls of curves of lines at rest.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PageTerms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaceOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlainWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurveLines
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings

/-!
# The walls of lines at rest

Behind the edges the coefficients of the wide strip of a curve of lines at rest depend only on the
lines and on their frames. So curves with the same lines and with the same potential on the pages
have the same operator on the strip.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.stripTerm_eq`
-/

open Complex FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {G G₁ : ExactField o} {x : SymmetricProductSpace S g}
  {W W₁ : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h : Fin g ⊕ Fin g → ℝ → ℝ}
  {X X₁ : WideCurve M g} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {Z : StripSize g}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The walls behind the edge at the handle `edgeHandle i e`. -/
private theorem AlignedField.IsStillCurve.wall_eq (hX : N.IsStillCurve s G x W ξ h X)
    (hX₁ : N.IsStillCurve s G₁ x W₁ ξ h X₁) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ) (hR : N.HasPlainWalls s Z he u X)
    (hR₁ : N.HasPlainWalls s Z he u X₁) (i : Fin g) (e : Bool) {y : ℝ} (hy : y < 0) (t : ℝ) :
    let y' := if e then 1 - y else y
    X.m i (y', t) = X₁.m i (y', t) ∧ X.c i (y', t) = X₁.c i (y', t) := by
  intro y'
  have hi : (edgeHandle i e).elim id id = i := by cases e <;> rfl
  have hy' : (edgeCoord (zeroSign (edgeHandle i e)) (y' : ℂ)).re = y := by
    rw [re_edgeCoord_edgeHandle]
    cases e <;> simp [y']
  rcases lt_or_ge (N.axisPlace 0 (edgeHandle i e)) y with h1 | h1
  · obtain ⟨-, -, h2, -⟩ := hX.line (edgeHandle i e) y' (by rw [hy']; exact ⟨h1, hy⟩)
    obtain ⟨-, -, h3, -⟩ := hX₁.line (edgeHandle i e) y' (by rw [hy']; exact ⟨h1, hy⟩)
    simp only [hi] at h2 h3
    exact ⟨(h2 t).1.trans (h3 t).1.symm, (h2 t).2.trans (h3 t).2.symm⟩
  rcases lt_or_ge (N.rayPlace s s.strip (edgeHandle i e) - 4 * μ) y with h2 | h2
  · obtain ⟨-, -, h3, -⟩ := hX.axis (edgeHandle i e) y' (by rw [hy']; exact ⟨h2, h1⟩)
    obtain ⟨-, -, h4, -⟩ := hX₁.axis (edgeHandle i e) y' (by rw [hy']; exact ⟨h2, h1⟩)
    simp only [hi] at h3 h4
    exact ⟨(h3 t).1.trans (h4 t).1.symm, (h3 t).2.trans (h4 t).2.symm⟩
  have hr := s.hasLongRay
  have h3 := (N.rayPlace_add_le hs hw hd ⟨hε.1.le, hε.2⟩ hμ (r := s.strip) (r' := s.right + s.room)
    (x := 0) le_rfl (by rw [FineScale.strip]; linarith [hr.add_le, hr.lt])
    (by linarith [hr.add_le_tubeLength]) (edgeHandle i e)).1
  have h4 : y ≤ N.rayPlace s (s.right + s.room) (edgeHandle i e) := by linarith
  have h5 := hR.wall_eq i e h4 t
  have h6 := hR₁.wall_eq i e h4 t
  exact ⟨h5.1.trans h6.1.symm, h5.2.trans h6.2.symm⟩

/-- **Curves with the same lines at rest** and with the same potential on the pages have the same
operator on the wide strip. -/
theorem AlignedField.IsStillCurve.stripTerm_eq (hX : N.IsStillCurve s G x W ξ h X)
    (hX₁ : N.IsStillCurve s G₁ x W₁ ξ h X₁) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ) (hR : N.HasPlainWalls s Z he u X)
    (hR₁ : N.HasPlainWalls s Z he u X₁) {A₀ A₁ : ℝ}
    (hXw : X.IsWide he u Z.K Z.κ A₀ Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hXw₁ : X₁.IsWide he u Z.K Z.κ A₁ Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hS : ∀ q ∈ HeegaardFloer.strip, X.S q = X₁.S q) : X.stripTerm Z 0 = X₁.stripTerm Z 0 := by
  obtain ⟨D, m', c', hD⟩ := hXw.exists_isSlowWall
  obtain ⟨D₁, m₁', c₁', hD₁⟩ := hXw₁.exists_isSlowWall
  have h1 (i : Fin g) (y : ℝ) : X.m i (y, 0) = X₁.m i (y, 0) ∧ X.c i (y, 0) = X₁.c i (y, 0) := by
    rcases lt_or_ge y 0 with h1 | h1
    · exact hX.wall_eq hX₁ hs hw hd hε hμ hR hR₁ i false h1 0
    rcases lt_or_ge 1 y with h2 | h2
    · have h3 := hX.wall_eq hX₁ hs hw hd hε hμ hR hR₁ i true (sub_neg.2 h2) 0
      simpa only [if_true, sub_sub_cancel] using h3
    · have h3 := ((hD i).1.isThinWall 0).page ⟨h1, h2⟩
      have h4 := ((hD₁ i).1.isThinWall 0).page ⟨h1, h2⟩
      exact ⟨h3.1.trans h4.1.symm, h3.2.trans h4.2.symm⟩
  have h2 : sliceTerm Z.α Z.β (wallField X.m X.c) 0 =
      sliceTerm Z.α Z.β (wallField X₁.m X₁.c) 0 := by
    rw [← sub_eq_zero, ← norm_le_zero_iff, sliceTerm_apply, sliceTerm_apply, ← map_sub]
    refine norm_fibreMul_restrict_le le_rfl fun y _ => (congrArg norm (sub_eq_zero.2 ?_)).trans_le
      norm_zero.le
    simp only [timeSlice_apply, wallField_apply, fun i => (h1 i y).1, fun i => (h1 i y).2]
  change sliceTerm Z.α Z.β (wallField X.m X.c) (0 / Z.c) + pageStripTerm Z.α Z.β X.S (0 / Z.c) =
    sliceTerm Z.α Z.β (wallField X₁.m X₁.c) (0 / Z.c) + pageStripTerm Z.α Z.β X₁.S (0 / Z.c)
  rw [zero_div, h2, pageStripTerm_congr fun y hy => hS (y, 0) ⟨hy, mem_univ _⟩]

end SeibergWitten.HeegaardPlug
