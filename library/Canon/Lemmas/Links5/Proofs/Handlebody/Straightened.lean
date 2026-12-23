/-
The framed link of space of a diagram in standard position.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.SignatureEmbedding
import Canon.Bridge.Proofs.Kirby.Dotted.SignatureLink
import Canon.Bridge.Proofs.Kirby.DottedStraighten.StandardPosition
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Body
import Canon.Published5.OpenHandlebody

/-!
# The framed link of a diagram in standard position

The proofs of the library use framed links of space.  A diagram in standard position, whose link
lies in the 3-sphere, has such a framed link with the same framings and dots, together with
spanning discs of the dotted circles.  A map carries the ball less the pushed discs onto the
interior of the hollow ball and fixes the attaching regions of the 2-handles.

## Main results

* `Links5.exists_isStraightened`: the framed link of space with its discs and the map.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open Kirby HandleCalculus.Handlebody Published5

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The tubes of the 2-handles of a diagram in standard position stay off the closed neighbourhoods
of the flat discs. -/
theorem isHollowData (X : StandardDiagram) :
    IsHollowData X.tube X.component (range X.centre) X.radius := by
  refine ⟨X.isDotConfiguration, ?_⟩
  rintro j p _ ⟨i, rfl⟩
  by_contra hle
  obtain ⟨⟨s, b⟩, -, hsb⟩ := (X.tube_dotted i).symm.subset
    (show ‖secondCoord (X.tube (X.component j) p : E4) - X.centre i‖ ≤ X.radius from not_lt.1 hle)
  exact X.range_component.subset (mem_range_self j) ((X.tube.injective hsb).1 ▸ i.2)

/-- The dotted circles of a diagram in standard position have different centres. -/
theorem centre_injective (X : StandardDiagram) : Function.Injective X.centre := by
  intro i j e
  have h := X.tube_dotted i
  rw [e, ← X.tube_dotted j] at h
  obtain ⟨⟨t, b⟩, -, h'⟩ := h.subset ⟨(0, 0), ⟨trivial, mem_closedBall_self zero_le_one⟩, rfl⟩
  exact Subtype.ext (X.tube.injective h').1.symm

/-- A tube of a framed link of space that runs inside a tube of the sphere, as the discs of radius
`1 / 4` about `z₀`, shows the framing of the latter. -/
theorem framingNumber_eq {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) n} (T : Knot.Tube L)
    {F : Canon.SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (e : Fin n ≃ Fin F.numComponents) {i : Fin n}
    {z₀ : ℂ} (h : ∀ t z, Canon.toSphereThree (τ (e i) (t, z)) =
      T i (2 * Real.pi * t, z₀ + Knot.radialShrink 16 z)) :
    F.framingNumber (e i) = (T.corePair i).sphereLinkingNumber 0 1 := by
  have hne : z₀ ≠ z₀ + Knot.radialShrink 16 1 := fun h0 => one_ne_zero
    (Knot.radialShrink_injective (s := 16) (by norm_num)
      ((left_eq_add.1 h0).trans (Knot.radialShrink_zero 16).symm))
  rw [← (Knot.Tube.hasTubeFramings_iff hτ.1 e _).1 hτ i,
    ← T.sphereLinkingNumber_curvePair_self i hne, ← Knot.Tube.sphereLinkingNumber_corePair_toSphere]
  refine congrArg (fun P : Knot.Link (𝓡 3) (sphere (0 : E4) 1) 2 => P.sphereLinkingNumber 0 1)
    (Knot.Link.ext fun a t => ?_)
  have key : ∀ b, Knot.stereoInv (τ (e i) ((2 * Real.pi)⁻¹ * t, b)) =
      T i (t, z₀ + Knot.radialShrink 16 b) := fun b => by
    rw [← Knot.toSphereThree_eq_stereoInv, h, mul_inv_cancel_left₀ (by positivity)]
  refine (key _).trans ?_
  fin_cases a
  · simp [Knot.Tube.curvePair]
  · simp [Knot.Tube.curvePair]

/-- **The framed link of a diagram in standard position**, with the same framings and dots and the
same round dotted circles.  Its other components have as tubes the discs of radius `1 / 4` about a
point `z₀` in the tubes of the diagram, and a map carries its dotted ball onto the interior of the
hollow ball and fixes the attaching regions of the 2-handles. -/
theorem exists_isStraightened (X : StandardDiagram) :
    ∃ (F : Canon.SpatialFramedLink) (S : Finset (Fin F.numComponents))
      (e : Fin X.numComponents ≃ Fin F.numComponents)
      (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)) (k : {i // i ∉ S} ≃ Fin X.numHandles)
      (z₀ : ℂ) (hz : ‖z₀‖ ≤ 1 / 2) (H : E4 → E4),
      IsStraightened X.attachingMap (range X.centre) X.radius F S τ Δ k hz H ∧
      (∀ i, e i ∈ S ↔ i ∈ X.dotted) ∧ (∀ i, F.framingNumber (e i) = X.link.framing i) ∧
      (∀ i, e (X.component (k i)) = i) ∧
      ∀ i : X.dotted, range (F.curve (e i)) =
        {y | secondCoord (Canon.toSphereThree y).1 = X.centre i} := by
  classical
  -- the centres of all components
  set c : Fin X.numComponents → ℂ := Function.extend (↑) X.centre 0
  have hcX : ∀ i : X.dotted, c i = X.centre i := Subtype.val_injective.extend_apply _ _
  have hcr : c '' X.dotted = range X.centre := by
    rw [image_eq_range]
    exact congrArg range (funext hcX)
  obtain ⟨F, e, τ, z₀, hz, hτ, hdot, hundot, -⟩ := exists_dottedFramedLink X.tube (c := c)
    (hcr ▸ X.isDotConfiguration) (fun i hi => ⟨X.framing_dotted i hi, hcX ⟨i, hi⟩ ▸
      X.tube_dotted ⟨i, hi⟩⟩) X.linkingNumber_tube
  let S : Finset (Fin F.numComponents) := {i | e.symm i ∈ X.dotted}
  have hS : ∀ i, e i ∈ S ↔ i ∈ X.dotted := fun i => by simp [S]
  have hj : ∀ j, X.component j ∉ X.dotted := fun j => X.range_component.subset (mem_range_self j)
  let k : Fin X.numHandles ≃ {i // i ∉ S} := Equiv.ofBijective
    (fun j => ⟨e (X.component j), fun h => hj j ((hS _).1 h)⟩)
    ⟨fun i j h => X.component.injective (e.injective (Subtype.ext_iff.1 h)), fun i => by
      obtain ⟨j, h⟩ := X.range_component.superset
        (show e.symm i ∈ X.dottedᶜ from fun h => i.2 (by rwa [← hS, e.apply_symm_apply] at h))
      exact ⟨j, Subtype.ext ((congrArg e h).trans (e.apply_symm_apply _))⟩⟩
  have hk : ∀ i, e (X.component (k.symm i)) = i := fun i => Subtype.ext_iff.1 (k.apply_symm_apply i)
  have hc : (c ∘ e.symm) '' ↑S = range X.centre := by
    rw [image_comp, e.symm.image_eq_preimage_symm, ← hcr]
    exact congrArg _ (Set.ext hS)
  set C : Set E4 := ⋃ j, range fun p => (X.attachingMap j p).1
  have hCmem : ∀ x ∈ C, 1 ≤ ‖x‖ ∧ ∀ b ∈ range X.centre, X.radius < ‖secondCoord x - b‖ := by
    rintro _ hx
    obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(mem_sphere_zero_iff_norm.1 (X.attachingMap j p).2).ge,
      (isHollowData X).lt_dist j (Complex.arg (p.1 : ℂ), p.2)⟩
  obtain ⟨Δ, G, O, -, hΔ, hG, hball, hbij, hcont, -, -, -, hO, -⟩ :=
    Straightening.exists_standardPosition (L := F.toLink) (S := S) (c := c ∘ e.symm)
      (ε := X.radius) (C := C) (P := ∅) (hc.symm ▸ X.isDotConfiguration)
      (fun i hi j hj h => by
        have hi' : e.symm i ∈ X.dotted := (hS _).1 (by simpa using hi)
        have hj' : e.symm j ∈ X.dotted := (hS _).1 (by simpa using hj)
        exact e.symm.injective (congrArg Subtype.val (centre_injective X (a₁ := ⟨_, hi'⟩)
          (a₂ := ⟨_, hj'⟩) ((hcX _).symm.trans (h.trans (hcX ⟨_, hj'⟩))))))
      (fun i hi => by
        have h := (hdot (e.symm i) ((hS _).1 (by simpa using hi))).2.1
        rwa [e.apply_symm_apply] at h)
      (isCompact_iUnion fun j => isCompact_range
        (continuous_subtype_val.comp (continuous_attachingMap X.tube (X.component j))))
      (hc.symm ▸ hCmem) (by simp) (by simp)
  rw [hc] at hball hbij hcont
  refine ⟨F, S, e, τ, Δ, k.symm, z₀, hz, O ∘ G, ⟨hτ, hΔ, fun i s z => ?_, hbij, hcont.mono ?_,
    fun j p => hO _ (mem_iUnion.2 ⟨j, p, rfl⟩)⟩, hS, fun i => ?_, hk,
    fun i => hcX i ▸ (hdot i i.2).2.1⟩
  · rw [← hk i, hundot _ (hj _)]
    exact congrArg Subtype.val (attachingMap_exp X.tube _ _
      ⟨shiftShrink z₀ z, mem_closedBall_zero_iff.2 (norm_shiftShrink_lt hz z).le⟩).symm
  · refine union_subset (fun x hx b hb h => ?_) fun x hx b hb h => ?_
    · exact (hball.subset (mem_image_of_mem G hx)).2 ⟨b, hb, h⟩
    · rw [hG x (hCmem x hx).1] at h
      have h' := (hCmem x hx).2 b hb
      rw [h, sub_self, norm_zero] at h'
      exact h'.not_gt X.isDotConfiguration.2.1
  · by_cases hi : i ∈ X.dotted
    · rw [(hdot i hi).1, X.framing_dotted i hi]
    · rw [framingNumber_eq X.tube hτ e (hundot i hi), X.linkingNumber_tube i hi]

end Links5

end
