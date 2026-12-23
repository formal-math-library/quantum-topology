/-
Surgeries along zero-framed tubes of knots that are isotopic as sets of points.
-/
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.ClaspCurve.Basic
import Canon.Lemmas.Knot.CompactCarrier
import Canon.Lemmas.Knot.IsotopyExtensionManifold
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.Manifold3.SurgeryTubeChange
import Canon.Lemmas.FurtherProofs.GraphManifold.ReversedTube

/-!
# Zero-framed surgery and isotopies

In a closed oriented three-manifold a surgery along a zero-framed tube of a knot depends only on the
isotopy class of the set of points of the knot: neither its parameter nor its direction matters.

## Main results

* `Manifold3.IsOrientedDehnSurgery.exists_isZeroFramed_of_preserves`: diffeomorphisms.
* `Manifold3.IsOrientedDehnSurgery.exists_isZeroFramed_of_range_eq`: knots with the same points.
* `Manifold3.IsOrientedDehnSurgery.exists_isZeroFramed_of_isotopic`: isotopic knots.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold3.IsOrientedDehnSurgery

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- A surgery along a zero-framed tube follows a diffeomorphism that preserves orientation. -/
theorem exists_isZeroFramed_of_preserves {p q : Fin n → ℤ} {L L' : Knot.Link (𝓡 3) Y n}
    {U : Knot.Tube L'} (h : IsOrientedDehnSurgery o U p q oM) (hU : U.IsZeroFramed)
    {Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (hΦ : o.Preserves o Φ) (hL : ∀ i t, Φ (L' i t) = L i t) :
    ∃ T : Knot.Tube L, T.IsZeroFramed ∧ IsOrientedDehnSurgery o T p q oM := by
  obtain rfl : L'.mapDiffeo Φ = L := Knot.Link.ext fun i t => hL i t
  exact ⟨U.mapDiffeo Φ, (U.isZeroFramed_mapDiffeo_iff Φ).2 hU,
    h.of_eqOn_closedBall (h.2.1.mapDiffeo hΦ) Φ.symm
      (hΦ.of_inverse Φ.apply_symm_apply (Φ.contMDiff.mdifferentiable (by simp))
        (Φ.symm.contMDiff.mdifferentiable (by simp))) fun i t w _ => Φ.symm_apply_apply _⟩

variable [CompactSpace Y] {p q : ℤ} {K K' : Knot.Link (𝓡 3) Y 1} {U : Knot.Tube K'}

/-- **Surgery along a zero-framed tube depends only on the points of the knot**, neither on its
parameter nor on its direction. -/
theorem exists_isZeroFramed_of_range_eq
    (h : IsOrientedDehnSurgery o U (fun _ => p) (fun _ => q) oM) (hU : U.IsZeroFramed)
    (hK : range (K 0) = range (K' 0)) :
    ∃ T : Knot.Tube K, T.IsZeroFramed ∧
      IsOrientedDehnSurgery o T (fun _ => p) (fun _ => q) oM := by
  obtain ⟨σ, ε, hε⟩ := K'.unorientedEquivalent_of_carrier_eq_of_compactSpace K (by
    rw [K.carrier_eq_range, K'.carrier_eq_range, hK])
  obtain ⟨ψ, hψ, hψK⟩ := hε.exists_compactIsotopy
  have ho : o.Preserves o (ψ 1) := o.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1
  have hK1 (i : Fin 1) (t : ℝ) : ψ 1 (K' 0 (Knot.Link.flip (ε 0) t)) = K i t := by
    rw [← hψK, Subsingleton.elim i 0]
    exact congrArg (fun j => ψ 1 (K' j (Knot.Link.flip (ε 0) t))) (Subsingleton.elim 0 (σ 0))
  cases hb : ε 0 <;> rw [hb] at hK1
  · exact h.exists_isZeroFramed_of_preserves hU ho fun i t => Subsingleton.elim i 0 ▸ hK1 0 t
  · exact exists_isZeroFramed_of_preserves
      (FurtherProofs.GraphManifold.isOrientedDehnSurgery_rev h)
      ((Knot.Tube.isZeroFramed_rev_iff U).2 hU) ho fun i t => Subsingleton.elim i 0 ▸ hK1 0 t

/-- **Surgery along a zero-framed tube follows an isotopy** of the points of the knot. -/
theorem exists_isZeroFramed_of_isotopic
    (h : IsOrientedDehnSurgery o U (fun _ => p) (fun _ => q) oM) (hU : U.IsZeroFramed)
    {Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (hΦ : Manifold.IsSmoothlyIsotopicRefl Φ)
    (hK : Φ '' range (K 0) = range (K' 0)) :
    ∃ T : Knot.Tube K, T.IsZeroFramed ∧
      IsOrientedDehnSurgery o T (fun _ => p) (fun _ => q) oM := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hΦ.exists_family
  have ho : o.Preserves o Φ := (show Ψ 1 = Φ from Diffeomorph.ext h1) ▸
    o.preserves_of_diffeomorph_family Ψ hΨ (Diffeomorph.ext h0) 1
  obtain ⟨V, hV, hMV⟩ := h.exists_isZeroFramed_of_preserves (L := K'.mapDiffeo Φ.symm) hU
    (ho.of_inverse Φ.apply_symm_apply (Φ.contMDiff.mdifferentiable (by simp))
      (Φ.symm.contMDiff.mdifferentiable (by simp))) fun _ _ => rfl
  refine hMV.exists_isZeroFramed_of_range_eq hV ?_
  have e : range (K'.mapDiffeo Φ.symm 0) = Φ.symm '' range (K' 0) := range_comp Φ.symm (K' 0)
  rw [e, ← hK, image_image]
  simp

end Manifold3.IsOrientedDehnSurgery
