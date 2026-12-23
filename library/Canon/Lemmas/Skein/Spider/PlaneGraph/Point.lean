/-
Points at which a labelled plane set looks like a drawn web.
-/
import Canon.Lemmas.Skein.Spider.Drawing.WebEdges

/-!
# Points of labelled plane graphs

A set in the plane comes with labels: the labels that one sees from one of its points when one looks
at another one. It is a plane graph if near each of its points it looks like the drawing of a web.
Such a point is a vertex, from which one sees labels at the point itself, or a point of an edge.

## Main definitions

* `Skein.PlanarWebSignature.IsWebPoint`: a labelled set is the drawing of a web near a point.

## Main results

* `Skein.PlanarWebSignature.IsWebPoint.isEdgePoint`: a point which is no vertex belongs to an edge.
* `Skein.PlanarWebSignature.IsWebPoint.image`: the image under a homeomorphism.
-/

open Set Topology Filter

namespace Skein

/-- A homeomorphism of the plane carries points of edges back. -/
theorem WebDrawing.IsEdgePoint.comap {C X : Type*} {τ : C → C} {G G' : Set ℂ}
    {V V' : ℂ → ℂ → Set (C ⊕ X)} {z : ℂ} {ψ : ℂ ≃ₜ ℂ} (h : IsEdgePoint τ G' V' (ψ z))
    (hψ : ∀ᶠ w in 𝓝 z, (w ∈ G ↔ ψ w ∈ G') ∧
      (w ∈ G → ∀ᶠ w' in 𝓝[G] w, V w w' = V' (ψ w) (ψ w'))) : IsEdgePoint τ G V z := by
  obtain ⟨ρ, σ, K, c, hρ, hσ, hρσ, hK, hG, hV⟩ := h
  refine ⟨ρ ∘ ψ, ψ.symm ∘ σ, K, c, hρ.comp ψ.continuous, ψ.symm.continuous.comp hσ, fun s => ?_, hK,
    ?_, ?_⟩
  · simp [hρσ]
  · filter_upwards [hψ, ψ.continuous.continuousAt.eventually hG] with w hw hw'
    rw [hw.1, hw', Function.comp_apply, Function.comp_apply, ψ.symm_apply_eq]
  · have ht {w : ℂ} (hw : ∀ᶠ y in 𝓝 w, y ∈ G ↔ ψ y ∈ G') : Tendsto ψ (𝓝[G] w) (𝓝[G'] (ψ w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨ψ.continuous.continuousWithinAt, ?_⟩
      filter_upwards [nhdsWithin_le_nhds hw, self_mem_nhdsWithin] with y hy hy' using hy.1 hy'
    have hψ' : ∀ᶠ w in 𝓝[G] z, (∀ᶠ y in 𝓝 w, y ∈ G ↔ ψ y ∈ G') ∧
        ∀ᶠ w' in 𝓝[G] w, V w w' = V' (ψ w) (ψ w') := by
      filter_upwards [nhdsWithin_le_nhds hψ, nhdsWithin_le_nhds (eventually_eventually_nhds.2 hψ),
        self_mem_nhdsWithin] with w h₁ h₂ h₃
      exact ⟨h₂.mono fun _ h => h.1, h₁.2 h₃⟩
    filter_upwards [hψ', (ht (hψ.mono fun _ h => h.1)).eventually hV] with w h₁ h₂
    filter_upwards [h₁.2, (ht h₁.1).eventually h₂] with w' h₃ h₄
    rw [h₃, h₄]
    rfl

namespace PlanarWebSignature

variable {S : PlanarWebSignature} {G : Set ℂ} {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)} {z : ℂ}

/-- Near the point `z` the set `G`, with the labels `ν w w'` that one sees from `w` when one looks
at `w'`, is the drawing of a web, up to a homeomorphism of the plane that fixes the upper half
plane. -/
def IsWebPoint (G : Set ℂ) (ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)) (z : ℂ) : Prop :=
  ∃ (t : List S.Colour) (d : S.Web [] t) (ψ : ℂ ≃ₜ ℂ), (∀ w, 0 ≤ w.im → ψ w = w) ∧
    ∀ᶠ w in 𝓝 z, (w ∈ G ↔ ψ w ∈ drawing d.1) ∧
      (w ∈ G → ∀ᶠ w' in 𝓝[G] w, ν w w' = view d.1 (ψ w) (ψ w'))

/-- From a vertex one sees its labels at the point itself. -/
theorem nonempty_view_self_iff {t : List S.Colour} (d : S.Web [] t) {z : ℂ} :
    (view d.1 z z).Nonempty ↔ z ∈ nodes d.1 := by
  constructor
  · intro h
    by_contra hz
    rw [view_self d hz] at h
    exact not_nonempty_empty h
  · rw [mem_nodes_iff]
    rintro ⟨j, x, v, hx, hv, rfl⟩
    exact ⟨.inr v, (inr_mem_view_point_iff d hx).2 ⟨v, hv, 0, rfl, .inl rfl⟩⟩

/-- **A point which is no vertex belongs to an edge.** -/
theorem IsWebPoint.isEdgePoint (h : IsWebPoint G ν z) (hz : z ∈ G) (hν : ν z z = ∅) :
    WebDrawing.IsEdgePoint S.dual G ν z := by
  obtain ⟨t, d, ψ, -, hψ⟩ := h
  have h₁ := hψ.self_of_nhds
  have h₂ := (h₁.2 hz).self_of_nhdsWithin hz
  refine (PlanarWebSignature.isEdgePoint d (h₁.1.1 hz) fun hn => ?_).comap hψ
  have := (nonempty_view_self_iff d).2 hn
  rw [← h₂, hν] at this
  exact not_nonempty_empty this

/-- The image under a homeomorphism that fixes the upper half plane. -/
theorem IsWebPoint.image (h : IsWebPoint G ν z) {φ : ℂ ≃ₜ ℂ} (hφ : ∀ w, 0 ≤ w.im → φ w = w) :
    IsWebPoint (φ '' G) (fun w w' => ν (φ.symm w) (φ.symm w')) (φ z) := by
  obtain ⟨t, d, ψ, h₁, h₂⟩ := h
  have hmem (w : ℂ) : w ∈ φ '' G ↔ φ.symm w ∈ G :=
    ⟨fun ⟨y, hy, e⟩ => by rwa [← e, φ.symm_apply_apply], fun h => ⟨_, h, φ.apply_symm_apply w⟩⟩
  have ht : Tendsto φ.symm (𝓝 (φ z)) (𝓝 z) := by
    simpa using φ.symm.continuous.tendsto (φ z)
  refine ⟨t, d, φ.symm.trans ψ, fun w hw => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, φ.symm_apply_eq.2 (hφ w hw).symm, h₁ w hw]
  · filter_upwards [ht.eventually h₂] with w hw
    refine ⟨(hmem w).trans hw.1, fun hwG => ?_⟩
    have ht' : Tendsto φ.symm (𝓝[φ '' G] w) (𝓝[G] (φ.symm w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨φ.symm.continuous.continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy using (hmem y).1 hy
    exact ht'.eventually (hw.2 ((hmem w).1 hwG))

end PlanarWebSignature

end Skein
