/-
Uniqueness of Dehn surgery.
-/
import Canon.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingUnique

/-!
# Dehn surgery is determined by the tube and the coefficients

* `Manifold3.IsDehnSurgery.nonempty_homeomorph`: two spaces obtained by Dehn surgery on the same
  link, measured in the same tubular neighbourhood and with the same coefficients, are
  homeomorphic. So for a fixed tube the relation `Manifold3.IsDehnSurgery T p q` describes one
  space up to homeomorphism, as the notation `M_L(p/q)` of the sources presupposes.
* `Manifold3.IsDehnSurgery.of_homeomorph`: a space homeomorphic to the result of a Dehn surgery is
  the result of that surgery.
* `Manifold3.IsDehnSurgeryVia.exists_homeomorph_image_union`: a subset of the ambient manifold,
  capped off in the surgered space by the meridian discs of the new solid tori, does not depend on
  the gluing maps of the surgery, up to a homeomorphism of the surgered spaces.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W']

/-- **Uniqueness of Dehn surgery.** The result of Dehn surgery on a link with given coefficients,
measured in a given tubular neighbourhood, is determined up to homeomorphism. -/
theorem IsDehnSurgery.nonempty_homeomorph (h : IsDehnSurgery T p q W)
    (h' : IsDehnSurgery T p q W') : Nonempty (W ≃ₜ W') := by
  obtain ⟨c, hc, hfill⟩ := h
  obtain ⟨c', hc', hfill'⟩ := h'
  have hcc : c' = c := by
    funext i u
    exact Subtype.ext ((hc' i u).trans (hc i u).symm)
  rw [hcc] at hfill'
  exact IsDehnFilling.nonempty_homeomorph hfill hfill'

/-- A space homeomorphic to the result of a Dehn surgery is the result of the same surgery. -/
theorem IsDehnSurgery.of_homeomorph (e : W ≃ₜ W') (h : IsDehnSurgery T p q W) :
    IsDehnSurgery T p q W' := by
  obtain ⟨c, hc, hfill⟩ := h
  exact ⟨c, hc, IsDehnFilling.of_homeomorph_right e hfill⟩

/-- **Capping off is independent of the gluing maps.** Let `j, g` and `j', g'` be gluing maps
of the same Dehn surgery, into spaces `W` and `W'`. For a subset `F` of the ambient manifold, the
part of `F` in the exterior of the link together with the meridian discs `D² × {1}` of the new
solid tori is a subset of `W`, and likewise of `W'`; some homeomorphism of `W` onto `W'` that
commutes with the inclusions of the exterior carries the first subset onto the second. -/
theorem IsDehnSurgeryVia.exists_homeomorph_image_union {j : T.exterior → W}
    {g : Fin n → Metric.closedBall (0 : ℂ) 1 × Circle → W} {j' : T.exterior → W'}
    {g' : Fin n → Metric.closedBall (0 : ℂ) 1 × Circle → W'}
    (h : IsDehnSurgeryVia T p q j g) (h' : IsDehnSurgeryVia T p q j' g') (F : Set M) :
    ∃ e : W ≃ₜ W', (∀ y, e (j y) = j' y) ∧
      e '' (j '' (Subtype.val ⁻¹' F) ∪ ⋃ i, g i '' {x | x.2 = 1}) =
        j' '' (Subtype.val ⁻¹' F) ∪ ⋃ i, g' i '' {x | x.2 = 1} := by
  obtain ⟨c, hc, hfill⟩ := h
  obtain ⟨c', hc', hfill'⟩ := h'
  have hcc : c' = c := by
    funext i u
    exact Subtype.ext ((hc' i u).trans (hc i u).symm)
  rw [hcc] at hfill'
  exact hfill.exists_homeomorph_image_union hfill' _

end Manifold3
