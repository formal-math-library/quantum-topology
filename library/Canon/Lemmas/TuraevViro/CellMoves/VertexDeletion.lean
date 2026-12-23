/-
Removing a vertex at which two edges meet.
-/
import Canon.Lemmas.TuraevViro.CellMoves.EdgeDeletion

/-!
# Removing a vertex

When a vertex at which two different edges meet is removed and what is left is a 3-manifold, then it
was a 3-manifold before.

## Main results

* `TuraevViro.DartComplex.IsVertexDeletion.isManifold`
-/

namespace TuraevViro.DartComplex.IsVertexDeletion

open Function Equiv CombinatorialMapB

variable {X X' : Type*} {A : DartComplex X} {A' : DartComplex X'} {ι : X' → X} {d : X}
  (h : A.IsVertexDeletion A' ι d)
include h

theorem turn_mem_range_iff (x : X) : A.turn x ∈ Set.range ι ↔ x ∈ Set.range ι :=
  apply_mem_range_iff h.turn_apply x

theorem around_mem_range_iff (x : X) : A.around x ∈ Set.range ι ↔ x ∈ Set.range ι :=
  apply_mem_range_iff h.around_apply x

theorem rot_apply (x : X') : ι (A'.rot x) = A.rot (ι x) := by
  rw [← around_turn, h.around_apply, h.turn_apply, around_turn]

theorem step_eq {x : X} (hx : A.flip x ∉ Set.range ι) : A.step x = A.rot (A.flip x) := by
  have h₁ := h.rot_rot _ hx
  rwa [← Perm.eq_inv_iff_eq, ← step_flip, A.flip_flip, eq_comm] at h₁

theorem flip_apply_eq {x : X'} (hx : A.flip (ι x) ∉ Set.range ι) :
    ι (A'.flip x) = A.flip (A.rot (A.flip (ι x))) := by
  rw [h.flip_apply_of_notMem x hx, h.step_eq hx]

theorem rot_ne {x : X} (hx : x ∉ Set.range ι) : A.rot x ≠ x := fun hx' => by
  obtain ⟨y, hy⟩ := h.flip_mem x hx
  have hy' : A.flip (ι y) = x := by rw [hy, A.flip_flip]
  exact A'.flip_ne y (h.injective (by rw [h.flip_apply_eq (hy' ▸ hx), hy', hx', hy]))

theorem glue_flip (x : X') : A.glue (A.flip (ι (A'.flip x))) = ι (A'.glue x) := by
  have h₁ := h.around_apply (A'.glue x)
  rw [around, Perm.mul_apply, A'.glue_glue, around, Perm.mul_apply] at h₁
  rw [h₁, A.flip_flip, A.glue_glue]

theorem glue_mem_range_iff (x : X) : A.glue x ∈ Set.range ι ↔ A.flip x ∈ Set.range ι := by
  rw [h.mem_range_iff, h.mem_range_iff, vertex_glue, vertex_step]

/-- The edge of `A'` on which the removed vertex lies. -/
theorem flip_mem_iff_of_edge_eq {x y : X'} (hxy : A'.edge x = A'.edge y) :
    A.flip (ι x) ∈ Set.range ι ↔ A.flip (ι y) ∈ Set.range ι := by
  have hf : ∀ x, A.flip (ι (A'.flip x)) ∈ Set.range ι ↔ A.flip (ι x) ∈ Set.range ι := fun x => by
    by_cases hx : A.flip (ι x) ∈ Set.range ι
    · rw [h.flip_apply x hx, A.flip_flip]
      exact iff_of_true ⟨x, rfl⟩ hx
    · rw [h.flip_apply_eq hx, A.flip_flip, apply_mem_range_iff h.rot_apply]
  have hr : ∀ x, A.flip (ι (A'.around x)) ∈ Set.range ι ↔ A.flip (ι x) ∈ Set.range ι := fun x => by
    rw [h.around_apply, around, Perm.mul_apply, A.flip_flip, h.glue_mem_range_iff]
  refine iff_of_eq (apply_eq_of_edge_eq (φ := fun x => A.flip (ι x) ∈ Set.range ι)
    (fun x => propext (hf x)) (fun x => propext ?_) hxy)
  rw [← hf, ← hr x, around, Perm.mul_apply]

/-- The removed vertex lies on one edge of `A'`. -/
theorem edge_eq {x y : X'} (hx : A.flip (ι x) ∉ Set.range ι) (hy : A.flip (ι y) ∉ Set.range ι) :
    A'.edge x = A'.edge y := by
  let φ : X → Prop := fun z => z ∉ Set.range ι → ∀ v, A.flip (ι v) = z → A'.edge v = A'.edge x
  have key : ∀ {τ : X → X}, (∀ z, τ z ∈ Set.range ι ↔ z ∈ Set.range ι) →
      (∀ u v, A.flip (ι u) ∉ Set.range ι → A.flip (ι v) = τ (A.flip (ι u)) →
        A'.edge v = A'.edge u) → ∀ z, φ (τ z) = φ z := fun {τ} hτ h₁ z => propext <| by
    refine imp_congr_ctx (hτ z).not fun hz => ?_
    obtain ⟨u, hu⟩ := h.flip_mem z hz
    obtain ⟨v, hv⟩ := h.flip_mem _ ((hτ z).not.2 hz)
    have hu' : A.flip (ι u) = z := by rw [hu, A.flip_flip]
    have hv' : A.flip (ι v) = τ z := by rw [hv, A.flip_flip]
    have h₂ := h₁ u v (hu' ▸ hz) (by rw [hu', hv'])
    have h₃ : ∀ w, A.flip (ι w) = z ↔ w = u := fun w => by
      rw [← hu', A.flip.injective.eq_iff, h.injective.eq_iff]
    have h₄ : ∀ w, A.flip (ι w) = τ z ↔ w = v := fun w => by
      rw [← hv', A.flip.injective.eq_iff, h.injective.eq_iff]
    simp only [h₃, h₄, forall_eq, h₂]
  have ha := key h.around_mem_range_iff fun u v _ huv => by
    rw [around, Perm.mul_apply, A.flip.injective.eq_iff] at huv
    have h₁ : A'.around v = u := h.injective (by
      rw [h.around_apply, around, Perm.mul_apply, huv, A.glue_glue, A.flip_flip])
    rw [← h₁, around, Perm.mul_apply, edge_flip, edge_glue]
  have hr := key (apply_mem_range_iff h.rot_apply) fun u v hu huv => by
    have h₁ : A'.flip u = v := h.injective (by rw [h.flip_apply_eq hu, ← huv, A.flip_flip])
    rw [← h₁, edge_flip]
  have hv : A.vertex (A.flip (ι x)) = A.vertex (A.flip (ι y)) := by
    rw [h.mem_range_iff, not_not] at hx hy
    rw [hx, hy]
  refine ((apply_eq_of_vertex_eq (φ := φ) (fun z => ?_) ha hv).mp (fun _ v hv => ?_) hy y rfl).symm
  · rw [← ha, around_turn, hr]
  · rw [h.injective (A.flip.injective hv)]

theorem vertex_eq {x y : X'} (hxy : A.vertex (ι x) = A.vertex (ι y)) :
    A'.vertex x = A'.vertex y := by
  have hv := h.injective.extend_apply A'.vertex fun _ => A'.vertex x
  have key : ∀ {τ : Perm X} {τ' : Perm X'}, (∀ z, ι (τ' z) = τ (ι z)) →
      (∀ z, A'.vertex (τ' z) = A'.vertex z) → ∀ z, extend ι A'.vertex (fun _ => A'.vertex x) (τ z) =
        extend ι A'.vertex (fun _ => A'.vertex x) z := fun hτ hτ' z => by
    by_cases hz : z ∈ Set.range ι
    · obtain ⟨z, rfl⟩ := hz
      rw [← hτ, hv, hv, hτ']
    · rw [extend_apply' _ _ _ hz, extend_apply' _ _ _ (by
        rwa [← Set.mem_range, apply_mem_range_iff hτ])]
  rw [← hv x, ← hv y]
  exact apply_eq_of_vertex_eq (key h.turn_apply A'.vertex_turn)
    (key h.around_apply A'.vertex_around) hxy

/-- Turning at the removed vertex carries the 3-cells around one of its two edges to those around
the other one. -/
theorem sameCycle_turn {x y : X} (hxy : A.around.SameCycle x y) (hx : x ∉ Set.range ι) :
    A.around.SameCycle (A.turn x) (A.turn y) :=
  sameCycle_map (fun z => (h.around_mem_range_iff z).not) (fun z hz => by
    have h₁ := h.rot_rot (A.turn z) (by rwa [h.turn_mem_range_iff])
    rw [← around_turn, ← around_turn, A.turn_turn] at h₁
    rw [← h₁, Perm.sameCycle_apply_left]) hxy hx

/-- Two darts outside at the removed vertex are equal or follow each other. -/
theorem sameCycle_around_or {x y : X} (hx : x ∉ Set.range ι) (hxy : A.vertex x = A.vertex y) :
    A.around.SameCycle x y ∨ A.around.SameCycle (A.turn x) y := by
  have key : ∀ z, A.around.SameCycle x z ∨ A.around.SameCycle (A.turn x) z →
      A.around.SameCycle x (A.turn z) ∨ A.around.SameCycle (A.turn x) (A.turn z) := fun z hz =>
    hz.symm.imp (fun hz => by
      rw [← A.turn_turn x]
      exact h.sameCycle_turn hz (by rwa [h.turn_mem_range_iff])) fun hz => h.sameCycle_turn hz hx
  refine (apply_eq_of_vertex_eq (φ := fun z => A.around.SameCycle x z ∨
    A.around.SameCycle (A.turn x) z) (fun z => propext ⟨fun hz => ?_, key z⟩)
    (fun z => by simp only [Perm.sameCycle_apply_right]) hxy).mp (.inl (.refl _ _))
  have := key _ hz
  rwa [A.turn_turn] at this

/-- An oriented edge passes the surface outside at most once. -/
theorem eq_of_sameCycle_around [Finite X'] (hA : A'.IsManifold) {x : X} (hx : x ∈ A.outer) {y : X}
    (hy : y ∈ A.outer) (hxy : A.around.SameCycle x y) : x = y := by
  have key : ∀ {x y}, x ∈ A.outer → y ∈ A.outer → x ∈ Set.range ι → A.around.SameCycle x y →
      x = y := fun {x y} hx hy hx' hxy => by
    obtain ⟨y, rfl⟩ := (iff_of_eq (eq_of_sameCycle
      (fun z => propext (h.around_mem_range_iff z)) hxy)).1 hx'
    obtain ⟨x, rfl⟩ := hx'
    rw [h.mem_outer_iff] at hx hy
    rw [hA.eq_of_sameCycle x hx y hy ((Perm.sameCycle_iff_of_embedding
      (fun z => (h.around_apply z).symm) h.injective x y).1 hxy)]
  by_cases hx' : x ∈ Set.range ι
  · exact key hx hy hx' hxy
  · refine A.flip.injective (key ((A.flip_mem_iff x).2 hx) ((A.flip_mem_iff y).2 hy)
      (h.flip_mem x hx') (sameCycle_map (p := fun _ => True) (fun _ => .rfl) (fun z _ => ?_)
        hxy trivial))
    have h₁ : A.flip z = A.around (A.flip (A.around z)) := by
      simp only [around, Perm.mul_apply, A.flip_flip, A.glue_glue]
    rw [h₁, Perm.sameCycle_apply_left]

/-- A vertex that is removed from a complex leaves a 3-manifold only if the complex is one. -/
theorem isManifold [Finite X] [Finite X'] (hA : A'.IsManifold) : A.IsManifold where
  cells := by
    refine (isGenusZero_mul_inv_iff A.innerFlip_innerFlip).1 (IsGenusZero.of_vertices
      (ι := innerMap h.mem_outer_iff) (α' := A'.innerFlip) (σ' := A'.innerFlip * A'.innerStep⁻¹)
      (Subtype.map_injective _ h.injective) A.innerFlip_innerFlip A.innerFlip_ne
      (fun x => Subtype.ext (h.rot_apply x.1)) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_) ((isGenusZero_mul_inv_iff A'.innerFlip_innerFlip).2 hA.cells)
      A'.innerFlip_innerFlip A'.innerFlip_ne)
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.rot_rot x.1 hx)
    · rw [mem_range_innerMap_iff] at hx ⊢
      exact h.flip_mem x.1 hx
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.flip_apply x.1 hx)
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.flip_apply_eq hx)
  links := IsGenusZero.of_bigons h.injective A.turn_turn A.turn_ne hA.links h.around_apply
    h.turn_apply fun x hx => by rw [around_turn, around_turn, h.rot_rot x hx]
  sameCycle x hx y hy hxy := by
    by_cases hx' : x ∈ Set.range ι
    · obtain ⟨y, rfl⟩ := (h.mem_range_iff y).2 (hxy ▸ (h.mem_range_iff x).1 hx')
      obtain ⟨x, rfl⟩ := hx'
      rw [h.mem_outer_iff] at hx hy
      exact (Perm.sameCycle_iff_of_embedding (fun z => (h.rot_apply z).symm) h.injective x y).2
        (hA.sameCycle x hx y hy (h.vertex_eq hxy))
    · rcases h.sameCycle_around_or hx' hxy with hs | hs
      · rw [h.eq_of_sameCycle_around hA hx hy hs]
      · rw [← h.eq_of_sameCycle_around hA ((A.rot_mem_outer_iff x).2 hx) hy (by
          rwa [← around_turn, Perm.sameCycle_apply_left]), Perm.sameCycle_apply_right]
  eq_of_sameCycle _ hx _ hy := h.eq_of_sameCycle_around hA hx hy

end TuraevViro.DartComplex.IsVertexDeletion
