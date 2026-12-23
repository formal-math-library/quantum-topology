/-
The places of the wide strips over the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales

/-!
# The places of the wide strips over the rays

The wide strip of a disc in the plug goes on along the rays of the handles. Its places over the
points of a ray are the same for all handles, and the unit of the strip is a multiple of the unit of
the ray.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.rayPlace_eq_add`: places on one ray.
* `SeibergWitten.HeegaardPlug.IsAligning.rayPlace_eq`: **the places are the same for all handles.**
-/

open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} (s : FineScale w d) (h : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
include h hw hd

/-- Places on one ray. -/
theorem AlignedField.rayPlace_eq_add {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    {A : Set M} {H : Handle w d} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B) {r r' : ℝ}
    (hr : r ≤ s.handle.tubeLength - 1 / 2) (hr' : r' ≤ s.handle.tubeLength - 1 / 2)
    (j : Fin g ⊕ Fin g) :
    N.rayPlace s r j = N.rayPlace s r' j + (r - r') / ((1 - 2 * ε) / μ) := by
  have h1 := (s.isCommon_axis h hw hd o ι a b c T L).2 j
  have h2 {r : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2) :=
    (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) h hw hd hr j).1
  have h3 {r r' : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2) (hr' : r' ≤ r) :
      Function.invFun (s.axis o ι a b c T L j).point r' =
        Function.invFun (s.axis o ι a b c T L j).point r + (r' - r) := by
    have h4 := h2 (hr'.trans hr)
    refine h1.strictMono.injective (h4.trans ?_)
    rw [(h1.ray (.refl _ _ _) _ ((h2 hr).trans_le hr)).2.2.2 _ (by linarith), h2 hr]
    ring
  have h5 : Function.invFun (s.axis o ι a b c T L j).point r =
      Function.invFun (s.axis o ι a b c T L j).point r' + (r - r') := by
    rcases le_total r r' with h4 | h4
    · exact h3 hr' h4
    · linarith [h3 hr h4]
  simp only [AlignedField.rayPlace, AlignedField.axisPlace, h5, div_div_eq_mul_div]
  ring

/-- **The places of the wide strip** over the points of the rays are the same for all handles. -/
theorem IsAligning.rayPlace_eq {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}
    {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ} (hA : IsAligning F w A P ν ε δ δ₀) {n : ℕ} {μ B : ℝ}
    {H : Handle w d} (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B) (hμ : 0 < μ) (r : ℝ)
    (i j : Fin g ⊕ Fin g) : N.rayPlace s r i = N.rayPlace s r j := by
  rw [AlignedField.rayPlace, AlignedField.axisPlace, AlignedField.axisPlace, hA.delay_eq N hμ i j,
    (s.isCommon_axis h hw hd o ι a b c T L).1 i j]

end SeibergWitten.HeegaardPlug
