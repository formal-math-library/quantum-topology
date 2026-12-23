/-
Transport of surgery presentations of a pair and of the values of its invariant along
diffeomorphisms.
-/
import Canon.WRT.Pair
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Transport of the invariant of a pair

A pair of an oriented 3-manifold and a framed link in it which receives a smooth
orientation-preserving homeomorphism from a pair presented by a framed link diagram is presented
by the same diagram.  Consequently the values of the invariant of Reshetikhin and Turaev of a
pair in the sense of `WRT.IsPairValue` are carried along such homeomorphisms: the invariant is an
invariant of the pair up to orientation-preserving diffeomorphism.

## Main results

* `WRT.IsSurgeryOnTori.of_homeomorph`, `WRT.IsPairDiagram.of_homeomorph`,
  `WRT.IsPairValue.of_homeomorph`: transport along a smooth orientation-preserving homeomorphism.
* `WRT.IsPairValue.eq_zero_of_eta_eq_zero`: where the constant `η` vanishes, every value of the
  invariant of a pair is zero.
-/

open scoped Manifold ContDiff
open Metric Set

namespace WRT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o' : Manifold.Orientation I' M'}

/-- The result of surgery along solid tori whose union is closed is only determined up to
diffeomorphisms preserving orientation: a manifold that receives a smooth orientation-preserving
homeomorphism `φ` from a result of the surgery is a result of the surgery, with the map from the
outside of the solid tori composed with `φ`. -/
theorem IsSurgeryOnTori.of_homeomorph {k : ℕ}
    {t : Fin k → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsSurgeryOnTori t M o g)
    (hclosed : IsClosed (⋃ i, t i '' (univ ×ˢ closedBall (0 : ℂ) 1)))
    (φ : M ≃ₜ M') (hφ : ContMDiff I I' ∞ φ) (hφo : o.Preserves o' φ) :
    IsSurgeryOnTori t M' o' (φ ∘ g) := by
  obtain ⟨e, hg, hsm, hor⟩ := h
  refine ⟨φ.symm.trans e, fun x hx => ?_, hφ.comp_contMDiffOn hsm, fun x hx => ?_⟩
  · rw [Function.comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    exact hg x hx
  · have hgd : MDifferentiableAt (𝓡 3) I g x :=
      (hsm.contMDiffAt (hclosed.isOpen_compl.mem_nhds hx)).mdifferentiableAt (by norm_num)
    exact Manifold.Orientation.PreservesAt.comp (hφo (g x)) (hor x hx)
      (hφ.mdifferentiableAt (by norm_num)) hgd

/-- A framed link diagram that presents an oriented 3-manifold with a framed link presents every
pair that receives a smooth orientation-preserving homeomorphism from it carrying the link onto
the link. -/
theorem IsPairDiagram.of_homeomorph {D : Diagram.PD} {oD : D.Orientation} {f : D.Component → ℤ}
    {c : D.Component → Bool} {Λ : Skein.FramedLink I M} {Λ' : Skein.FramedLink I' M'}
    (h : IsPairDiagram D oD f c M o Λ) (φ : M ≃ₜ M') (hφ : ContMDiff I I' ∞ φ)
    (hφo : o.Preserves o' φ) (hΛ : (Λ' : Set M') = φ '' (Λ : Set M)) :
    IsPairDiagram D oD f c M' o' Λ' := by
  obtain ⟨k, l, L, T, e, g, hfr, hD, hc, hS, hL⟩ := h
  refine ⟨k, l, L, T, e, φ ∘ g, hfr, hD, hc, hS.of_homeomorph ?_ φ hφ hφo, ?_⟩
  · exact isClosed_iUnion_of_finite fun i => (T.isCompact_image_closedBall _ 1).isClosed
  · rw [hΛ, hL, image_image]
    rfl

/-- The values of the invariant of a pair are carried along smooth orientation-preserving
homeomorphisms which carry the link onto the link. -/
theorem IsPairValue.of_homeomorph {p : ℕ} {A : ℂˣ} {Λ : Skein.FramedLink I M}
    {Λ' : Skein.FramedLink I' M'} {z : ℂ} (h : IsPairValue p A M o Λ z) (φ : M ≃ₜ M')
    (hφ : ContMDiff I I' ∞ φ) (hφo : o.Preserves o' φ) (hΛ : (Λ' : Set M') = φ '' (Λ : Set M)) :
    IsPairValue p A M' o' Λ' z := by
  obtain ⟨D, oD, f, c, hD, hz⟩ := h
  exact ⟨D, oD, f, c, hD.of_homeomorph φ hφ hφo hΛ, hz⟩

/-- Where the constant `η` vanishes, for instance at `A = 1`, every value of the invariant of a
pair is zero: the formula has the factor `η ^ (1 + n)`. -/
theorem IsPairValue.eq_zero_of_eta_eq_zero {p : ℕ} {A : ℂˣ} {Λ : Skein.FramedLink I M} {z : ℂ}
    (h : IsPairValue p A M o Λ z) (hη : eta p A = 0) : z = 0 := by
  obtain ⟨D, oD, f, c, -, rfl⟩ := h
  rw [pairDiagramValue, hη, zero_pow (by omega), zero_mul, zero_mul]

end WRT
