/-
Kirby tangles that are projected to planar diagrams.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.ErasedDots
import Canon.Lemmas.Tangle.RescaleDiagram
import Canon.Lemmas.Tangle.TensorCrossings
import Canon.StatementNotions.DrawnTangle

/-!
# Planar diagrams of Kirby tangles

A Kirby tangle is projected to a planar diagram if its strands and its dotted unknots are in general
position and the disks of the unknots have disjoint images.  This depends on the points of the
tangle and on the set of its disks only.  It is kept when the box is rescaled, and when Kirby
tangles are put on top of each other or side by side.

## Main results

* `StatementNotions.KirbyDrawing.hasRegularProjection_of_isReparam`
* `StatementNotions.KirbyDrawing.hasRegularProjection_of_isRescaling`
* `StatementNotions.KirbyDrawing.hasRegularProjection_of_isProduct`
* `StatementNotions.KirbyDrawing.hasRegularProjection_of_isTensor`
-/

open Metric Set TangleB

namespace StatementNotions.KirbyDrawing

variable {a c m a₁ c₁ m₁ a₂ c₂ m₂ : ℕ} {K K' : KirbyTangle a c m} {K₁ : KirbyTangle a₁ c₁ m₁}
  {K₂ : KirbyTangle a₂ c₂ m₂} {S S' : Set (ℂ → ℝ × ℝ × ℝ)}

/-- The disks with the embeddings in `S` are projected injectively, and to disjoint sets. -/
def AreSeenApart (S : Set (ℂ → ℝ × ℝ × ℝ)) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ w' ∈ closedBall (0 : ℂ) 1,
    proj (f w) = proj (g w') → f = g ∧ w = w'

/-- Two families of disks that are projected to disjoint sets can be put together. -/
theorem AreSeenApart.union (hS : AreSeenApart S) (hS' : AreSeenApart S')
    (h : ∀ f ∈ S, ∀ g ∈ S', ∀ w ∈ closedBall (0 : ℂ) 1, ∀ w' ∈ closedBall (0 : ℂ) 1,
      proj (f w) ≠ proj (g w')) : AreSeenApart (S ∪ S') := by
  rintro f (hf | hf) g (hg | hg) w hw w' hw' e
  · exact hS f hf g hg w hw w' hw' e
  · exact absurd e (h f hf g hg w hw w' hw')
  · exact absurd e.symm (h g hg f hf w' hw' w hw)
  · exact hS' f hf g hg w hw w' hw' e

/-- Disks that are moved together are still projected injectively, and to disjoint sets. -/
theorem AreSeenApart.add (hS : AreSeenApart S) (p : ℝ × ℝ × ℝ) :
    AreSeenApart ((fun Δ w => Δ w + p) '' S) := by
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ w hw w' hw' e
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  obtain ⟨rfl, rfl⟩ := hS f hf g hg w hw w' hw'
    (Prod.ext (add_right_cancel h1) (add_right_cancel h2))
  exact ⟨rfl, rfl⟩

/-- Whether a Kirby tangle is projected to a planar diagram depends on its set of disks only. -/
theorem hasRegularProjection_iff : K.HasRegularProjection ↔
    K.eraseDots.HasGenericProjection ∧ AreSeenApart (range K.disk) := by
  refine and_congr_right fun _ => ⟨?_, fun h i j w hw w' hw' e => ?_⟩
  · rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ w hw w' hw' e
    obtain ⟨rfl, rfl⟩ := h i j w hw w' hw' e
    exact ⟨rfl, rfl⟩
  · obtain ⟨hf, rfl⟩ := h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ w hw w' hw' e
    exact ⟨(K.areSpanningDisks.2.1 i j w hw w hw (congrFun hf w)).1, rfl⟩

/-- The projection does not depend on the numbering and the parametrisation of the components. -/
theorem hasRegularProjection_of_isReparam (hK : K.HasRegularProjection)
    (h : K.toFramedTangleB.IsReparam K'.toFramedTangleB) (hd : range K.disk = range K'.disk) :
    K'.HasRegularProjection := by
  rw [hasRegularProjection_iff, hasGenericProjection_iff_orientedCarrier] at hK ⊢
  have e : K.eraseDots.orientedCarrier = K'.eraseDots.orientedCarrier := by
    simp only [KirbyTangle.eraseDots, orientedCarrier_withBoundaries, hd,
      h.toTangleB.orientedCarrier_eq]
  rwa [← e, ← hd]

/-- A rescaling of the box moves the planar diagram by a map of the plane. -/
theorem hasRegularProjection_of_isRescaling (hK : K.HasRegularProjection) (h : K.IsRescaling K') :
    K'.HasRegularProjection := by
  obtain ⟨f, g, h, hd⟩ := h
  have hf := h.diffeo_fst
  have hg := h.diffeo_snd
  have hm := K.eraseDots.toTangleB.isPlaneMove_rescale hf hg h.fst_zero h.snd_zero
  have hm' : K.eraseDots.toTangleB.IsPlaneMove K'.eraseDots.toTangleB
      fun p => (f p.1, g p.2) := by
    refine ⟨fun i t _ => h.arc_eq i t, fun j t => ?_, hm.2.2⟩
    induction j using Fin.addCases with
    | left j =>
      simpa [KirbyTangle.eraseDots, withBoundaries, planeMove, proj] using h.circle_eq j t
    | right j => simpa [KirbyTangle.eraseDots, withBoundaries, planeMove, proj] using hd j _
  refine ⟨hm'.hasGenericProjection hK.1, fun i j w hw w' hw' e => ?_⟩
  rw [hd, hd] at e
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  exact hK.2 i j w hw w' hw' (Prod.ext (hf.strictMono.injective h1) (hg.strictMono.injective h2))

/-- Planar diagrams are put on top of each other. -/
theorem hasRegularProjection_of_isProduct {K : KirbyTangle a c m} (h₁ : K₁.HasRegularProjection)
    (h₂ : K₂.HasRegularProjection) (h : K₂.toTangleB.IsProduct K₁.toTangleB K.toTangleB)
    (hd : range K.disk = range K₁.disk ∪ (fun Δ w => Δ w + (0, 0, K₁.height)) '' range K₂.disk) :
    K.HasRegularProjection := by
  rw [hasRegularProjection_iff] at h₁ h₂ ⊢
  refine ⟨(KirbyTangle.isProduct_eraseDots h hd).1.hasGenericProjection h₂.1 h₁.1,
    hd ▸ h₁.2.union (h₂.2.add _) ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩ w hw w' hw' e
  have hi := (K₁.areSpanningDisks.2.2.1 i w hw).2.2.2.2.2.2
  have hj := (K₂.areSpanningDisks.2.2.1 j w' hw').2.2.2.2.2.1
  have e' : (K₁.disk i w).2.2 = (K₂.disk j w').2.2 + K₁.height := congrArg Prod.snd e
  linarith

/-- Planar diagrams are put side by side. -/
theorem hasRegularProjection_of_isTensor {K : KirbyTangle a c m} (h₁ : K₁.HasRegularProjection)
    (h₂ : K₂.HasRegularProjection) (h : K₁.toTangleB.IsTensor K₂.toTangleB K.toTangleB)
    (hd : range K.disk = range K₁.disk ∪ (fun Δ w => Δ w + (K₁.width, 0, 0)) '' range K₂.disk) :
    K.HasRegularProjection := by
  rw [hasRegularProjection_iff] at h₁ h₂ ⊢
  refine ⟨(KirbyTangle.isTensor_eraseDots h hd).1.hasGenericProjection h₁.1 h₂.1,
    hd ▸ h₁.2.union (h₂.2.add _) ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩ w hw w' hw' e
  have hi := (K₁.areSpanningDisks.2.2.1 i w hw).2.2.1
  have hj := (K₂.areSpanningDisks.2.2.1 j w' hw').2.1
  have e' : (K₁.disk i w).1 = (K₂.disk j w').1 + K₁.width := congrArg Prod.fst e
  linarith

end StatementNotions.KirbyDrawing
