/-
The labels of a drawn web, and the homeomorphisms that carry them.
-/
import Canon.Lemmas.Skein.Spider.Drawing

/-!
# The labels of a drawn web

The straight strands of a drawn web have colours, read upwards, and its vertices have labels. From a
point of the drawing one sees the colours of the strands that leave it, and the label of a vertex,
read from the leg along which one looks.

A homeomorphism of the plane that fixes the upper half plane carries one drawing with its labels
onto another when one sees the same labels from corresponding points.

## Main definitions

* `Skein.PlanarWebSignature.strands`: the strands of a drawing with their colours.
* `Skein.PlanarWebSignature.strandsOf`: the points of the strands of one colour.
* `Skein.PlanarWebSignature.labels`: the vertices of a drawing with their labels.
* `Skein.PlanarWebSignature.view`: the labels that one sees from a point.
* `Skein.PlanarWebSignature.CarriesLabels`: a homeomorphism carries a labelled drawing onto another.
-/

open Complex Set Topology

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- The straight strands of a drawn layer, from their lower to their upper ends, with their
colours. -/
def layerStrands (x : S.Layer) : Set (ℂ × ℂ × S.Colour) :=
  {T | ∃ (i : ℕ) (c : S.Colour), (x.1[i]? = some c ∧ T = (i - 2 * I, (i : ℂ), c)) ∨
    (x.2.2[i]? = some c ∧ T = (x.1.length + x.2.1.dom.length + i - 2 * I,
      (x.1.length + x.2.1.cod.length + i : ℂ), c)) ∨
    (x.2.1.dom[i]? = some c ∧ T = (x.1.length + i - 2 * I, piecePoint x, c)) ∨
    (x.2.1.cod[i]? = some c ∧ T = (piecePoint x, (x.1.length + i : ℂ), c))}

/-- The straight strands of a drawn web, from their lower to their upper ends, with their
colours. -/
def strands (d : List S.Layer) : Set (ℂ × ℂ × S.Colour) :=
  d.foldl (fun E x => (fun T => (T.1 - 2 * I, T.2.1 - 2 * I, T.2.2)) '' E ∪ layerStrands x) ∅

/-- The points of the strands of one colour in a drawn web. -/
def strandsOf (c : S.Colour) (d : List S.Layer) : Set ℂ :=
  {z | ∃ T ∈ strands d, T.2.2 = c ∧ z ∈ segment ℝ T.1 T.2.1}

/-- The vertices of a drawn web with their labels, read from their first legs on the left. -/
def labels (d : List S.Layer) : Set (ℂ × S.Vertex) :=
  d.foldl (fun E x => (fun T => (T.1 - 2 * I, T.2)) '' E ∪
    {T | x.2.1 = .vertex T.2 ∧ T.1 = piecePoint x}) ∅

/-- The direction of the leg number `i` of a drawn vertex with `n` legs. -/
noncomputable def legDirection (n i : ℕ) : ℂ :=
  i - (n - 1) / 2 + I

/-- The labels that one sees from the point `z` of a drawn web when one looks at the point `w`: the
colour of a straight strand on which both lie, read from `z` to `w`, and the label of a vertex at
`z`, read from the leg on which `w` lies. From the vertex itself one sees all its turns. -/
def view (d : List S.Layer) (z w : ℂ) : Set (S.Colour ⊕ S.Vertex) :=
  {a | (∃ T ∈ strands d, z ∈ segment ℝ T.1 T.2.1 ∧ w ∈ segment ℝ T.1 T.2.1 ∧
      (z.im < w.im ∧ a = .inl T.2.2 ∨ w.im < z.im ∧ a = .inl (S.dual T.2.2))) ∨
    ∃ T ∈ labels d, z = T.1 ∧ ∃ i, a = .inr (S.turn^[i] T.2) ∧
      (w = z ∨ i < (S.legs T.2).length ∧
        w ∈ segment ℝ z (z + legDirection (S.legs T.2).length i))}

/-- The homeomorphism `ψ` of the plane fixes the upper half plane and carries the drawing of `d`
with its labels onto that of `d'`: from corresponding points one sees the same labels nearby. -/
structure CarriesLabels (ψ : ℂ ≃ₜ ℂ) (d d' : List S.Layer) : Prop where
  /-- It fixes the upper half plane. -/
  fix : ∀ z, 0 ≤ z.im → ψ z = z
  /-- It carries the drawings onto each other. -/
  image_drawing : ψ '' drawing d = drawing d'
  /-- It carries the labels. -/
  view_eq : ∀ z ∈ drawing d, ∀ᶠ w in 𝓝[drawing d] z, view d z w = view d' (ψ z) (ψ w)

namespace CarriesLabels

variable {ψ ψ' : ℂ ≃ₜ ℂ} {d d' d'' : List S.Layer}

/-- The identity carries a labelled drawing onto itself. -/
theorem refl (d : List S.Layer) : CarriesLabels (.refl ℂ) d d :=
  ⟨fun _ _ => rfl, image_id _, fun _ _ => .of_forall fun _ => rfl⟩

/-- Near points are carried to near points. -/
theorem tendsto (h : ψ '' drawing d = drawing d') (z : ℂ) :
    Filter.Tendsto ψ (𝓝[drawing d] z) (𝓝[drawing d'] (ψ z)) :=
  h ▸ ψ.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_image _ _)

/-- Labels are carried by compositions. -/
theorem trans (h : CarriesLabels ψ d d') (h' : CarriesLabels ψ' d' d'') :
    CarriesLabels (ψ.trans ψ') d d'' where
  fix z hz := by rw [Homeomorph.trans_apply, h.fix z hz, h'.fix z hz]
  image_drawing := by rw [← h'.image_drawing, ← h.image_drawing, image_image]; rfl
  view_eq z hz := by
    have h₁ := (tendsto h.image_drawing z).eventually
      (h'.view_eq (ψ z) (h.image_drawing ▸ mem_image_of_mem ψ hz))
    filter_upwards [h.view_eq z hz, h₁] with w h₂ h₃
    exact h₂.trans h₃

/-- Labels are carried by the inverse homeomorphism. -/
theorem symm (h : CarriesLabels ψ d d') : CarriesLabels ψ.symm d' d := by
  have h₀ : ψ.symm '' drawing d' = drawing d := by
    rw [← h.image_drawing, image_image]
    simp
  refine ⟨fun z hz => ψ.symm_apply_eq.2 (h.fix z hz).symm, h₀, fun z hz => ?_⟩
  filter_upwards [(tendsto h₀ z).eventually (h.view_eq _ (h₀ ▸ mem_image_of_mem _ hz))] with w hw
  rw [hw, ψ.apply_symm_apply, ψ.apply_symm_apply]

end CarriesLabels

end Skein.PlanarWebSignature
