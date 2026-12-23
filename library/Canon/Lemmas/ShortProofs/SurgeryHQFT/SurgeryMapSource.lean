/-
A surgery map read through a diffeomorphism of the ambient manifold.
-/
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# Surgery maps and diffeomorphisms of the ambient manifold

If `g` exhibits a manifold as surgery along a tube and `Φ` is an orientation preserving
diffeomorphism of the ambient manifold, then `g ∘ Φ⁻¹` exhibits it as the same surgery along the
image tube.

## Main results

* `Manifold3.IsSurgeryMap.mapDiffeo`: the surgery map along the image tube.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

variable {n : ℕ} {Y Y' : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y']
  {oY : Manifold.Orientation (𝓡 3) Y} {oY' : Manifold.Orientation (𝓡 3) Y'}
  {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oM : Manifold.Orientation I' M} {g : Y → M}

/-- A surgery map composed with the inverse of an orientation preserving diffeomorphism of the
ambient manifold is a surgery map along the image of the tube. -/
theorem IsSurgeryMap.mapDiffeo (hg : IsSurgeryMap oY T p q oM g)
    (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : oY.Preserves oY' Φ) :
    IsSurgeryMap oY' (T.mapDiffeo Φ) p q oM (g ∘ Φ.symm) := by
  obtain ⟨hM, hT, h, r, s, hemb, hsm, ⟨o, ho, hog⟩, hh, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  have hmem : ∀ y, y ∈ (L.mapDiffeo Φ).complement ↔ Φ.symm y ∈ L.complement := fun y => by
    simp only [Knot.Link.mem_complement, Knot.Link.mapDiffeo_apply]
    exact forall_congr' fun i => forall_congr' fun t => not_congr
      ⟨fun e => by rw [← e, Φ.symm_apply_apply], fun e => by rw [e, Φ.apply_symm_apply]⟩
  let back : (L.mapDiffeo Φ).complement ≃ₜ L.complement := Φ.symm.toHomeomorph.subtype hmem
  have hback : ContMDiff (𝓡 3) (𝓡 3) ∞ back := fun y =>
    (ContMDiff.subtypeVal_comp_iff L.complement back).1
      (Φ.symm.contMDiff.comp (contMDiff_subtype_val (n := ∞))) y
  have hd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) back y := fun y =>
    (hback y).mdifferentiableAt (by simp)
  refine ⟨hM, hT.mapDiffeo hΦ, h, r, s, hemb.comp back.isOpenEmbedding, hsm.comp hback,
    ⟨oY'.restrictOpens _, oY'.restrictOpens_preserves _, fun y => ?_⟩, hh, hho, ?_, hdet,
    fun i y t u θ e => hglue i (back y) t u θ ?_, hinj, fun i t ⟨y, e⟩ => hcore i t ⟨back y, e⟩⟩
  · refine Manifold.Orientation.PreservesAt.comp (g := fun z : L.complement => g z) (f := back)
      (hog (back y)) ?_ ((hsm _).mdifferentiableAt (by simp)) (hd y)
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (ho (back y)) ?_
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) (hd y)
    exact (hΦ.diffeomorph_symm _).comp (oY'.restrictOpens_preserves _ y) (Φ.symm.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  · refine Eq.trans ?_ hcov
    congr 1
    exact back.surjective.range_comp fun z : L.complement => g z
  · show Φ.symm (y : Y') = _
    rw [e, Knot.Tube.mapDiffeo_apply, Φ.symm_apply_apply]

end Manifold3
