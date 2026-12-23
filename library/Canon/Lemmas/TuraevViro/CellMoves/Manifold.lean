/-
The darts of a combinatorial cobordism are a manifold.
-/
import Canon.Lemmas.Checks.Virtual.ClosedRealisations
import Canon.Lemmas.TuraevViro.CellMoves.Links
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.BoundaryVertices

/-!
# The darts of a cobordism

## Main results

* `TuraevViro.CombinatorialCobordism.HasDarts.isManifold`: the darts of a cobordism are a manifold.
-/

namespace CombinatorialMapB

open Equiv Function

variable {D V E F : Type*} [Finite D]

/-- The surface of a map is a sphere when the map is connected of genus zero. -/
theorem hasGenus_zero_iff (M : CombinatorialMapB D V E F) :
    M.HasGenus 0 ↔ Nonempty D ∧ Perm.SameCycle.setoid M.rot ⊔ Perm.SameCycle.setoid M.flip = ⊤ ∧
      IsGenusZero (M.rot⁻¹ * M.flip) M.flip := by
  have h₁ : M.flip * (M.rot⁻¹ * M.flip)⁻¹ = M.rot := by
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [Checks.hasGenus_iff, ← isGenusZero_mul_inv_iff M.flip_flip, h₁, isGenusZero_iff]
  refine and_congr_right fun hD => and_congr_right fun hc => ?_
  rw [hc, show Nat.card (Quotient (⊤ : Setoid D)) = 1 from Nat.card_eq_one_iff_unique.2
    ⟨⟨fun x y => Quotient.inductionOn₂ x y fun _ _ => Quotient.sound trivial⟩,
      hD.map (Quotient.mk _)⟩, mul_one, mul_zero, add_zero]

end CombinatorialMapB

namespace TuraevViro

open Function Equiv CombinatorialMapB

theorem CellGluing.flip_ne (G : CellGluing) (d : Σ p, G.Dart p) : G.flip d ≠ d := fun hd =>
  (G.sphere d.1).flip_ne d.2 (eq_of_heq (Sigma.mk.inj hd).2)

/-- The boundaries of the 3-cells of a gluing are spheres. -/
theorem CellGluing.isGenusZero_step (G : CellGluing) : IsGenusZero G.step G.flip := by
  refine isGenusZero_of_fibres Sigma.fst
    (fun d => congrArg (Sigma.mk d.1) ((G.sphere d.1).flip_flip _))
    G.flip_ne (fun _ => rfl) (fun _ => rfl) fun p => ?_
  refine IsGenusZero.of_injective (G.sphere p).flip_flip (G.sphere p).flip_ne ?_ ?_
    ((hasGenus_zero_iff _).1 (G.hasGenus_sphere p)).2.2 (fun d => d.2 ▸ d.1.2) ?_ ?_ ?_
  · rintro ⟨⟨_, d⟩, rfl⟩
    exact Subtype.ext (congrArg (Sigma.mk _) ((G.sphere _).flip_flip _))
  · rintro ⟨⟨p, d⟩, rfl⟩ hd
    exact (G.sphere p).flip_ne d (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val hd)).2)
  · rintro ⟨⟨q, d⟩, hq⟩ ⟨⟨q', d'⟩, hq'⟩ hd
    subst hq
    change q' = q at hq'
    subst hq'
    exact Subtype.ext (congrArg (Sigma.mk _) hd)
  · rintro ⟨⟨_, d⟩, rfl⟩
    rfl
  · rintro ⟨⟨_, d⟩, rfl⟩
    rfl

namespace CombinatorialCobordism.HasDarts

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W : CombinatorialCobordism N₁ N₂} {X : Type*} {A : DartComplex X}
  {κ : (Σ p, W.manifold.Dart p) → X} {out : D₁ ⊕ D₂ → X} (h : W.HasDarts A κ out)
include h

theorem toCellGluing : W.manifold.toCellGluing.HasDarts A κ where
  injective := h.injective
  range_eq := h.range_eq
  flip_apply := h.flip_apply
  step_apply := h.step_apply
  isInterior_iff x := by
    by_cases hx : W.manifold.toCellGluing.IsInterior x
    · rw [← h.glue_apply x hx, ← Set.mem_compl_iff, ← h.range_eq]
      exact iff_of_true hx ⟨_, rfl⟩
    · obtain ⟨y, hy⟩ := W.side.surjective ⟨x, hx⟩
      replace hy : (W.side y).1 = x := congrArg Subtype.val hy
      rw [← hy, h.glue_side, ← h.range_out, hy]
      exact iff_of_false hx fun hn => hn ⟨_, rfl⟩
  glue_apply := h.glue_apply

theorem out_injective : Injective out := fun x y hxy => by
  rw [← h.glue_side, ← h.glue_side] at hxy
  exact W.side.injective (Subtype.ext (h.injective (A.glue.injective hxy)))

theorem glue_out (y : D₁ ⊕ D₂) : A.glue (out y) = κ (W.side y).1 := by
  rw [← h.glue_side, A.glue_glue]

variable [Finite X]

/-- The surfaces outside pass an edge once. -/
theorem eq_of_sameCycle (x : X) (hx : x ∈ A.outer) (y : X) (hy : y ∈ A.outer)
    (hxy : A.around.SameCycle x y) : x = y := by
  have key : ∀ x, ∃ e : W.manifold.toCellGluing.OrientedEdge,
      (∀ d, κ d = x → e = Quot.mk _ d) ∧
      ∀ y, out y = x → e = Quot.mk _ (W.manifold.toCellGluing.flip (W.side y).1) := fun x => by
    by_cases hx : x ∈ A.outer
    · obtain ⟨y, rfl⟩ := h.range_out ▸ hx
      refine ⟨Quot.mk _ (W.manifold.toCellGluing.flip (W.side y).1),
        fun d hd => absurd hx (hd ▸ h.toCellGluing.notMem_outer d), fun y' hy => ?_⟩
      rw [h.out_injective hy]
    · obtain ⟨d, rfl⟩ := h.toCellGluing.exists_eq hx
      refine ⟨Quot.mk _ d, fun d' hd => ?_, fun y hy => absurd (h.range_out ▸ ⟨y, hy⟩) hx⟩
      rw [h.injective hd]
  choose g hg hg' using key
  have hr : ∀ x, g (A.around x) = g x := fun x => by
    by_cases hx : x ∈ A.outer
    · obtain ⟨y, rfl⟩ := h.range_out ▸ hx
      rw [hg' _ y rfl, DartComplex.around, Perm.mul_apply, h.glue_out, ← h.flip_apply]
      exact hg _ _ rfl
    · obtain ⟨d, rfl⟩ := h.toCellGluing.exists_eq hx
      by_cases hd : W.manifold.toCellGluing.IsInterior d
      · rw [← h.toCellGluing.around_apply hd, hg _ _ rfl, hg _ _ rfl]
        exact (Quot.sound ⟨hd, rfl⟩).symm
      · obtain ⟨y, hy⟩ := W.side.surjective ⟨d, hd⟩
        replace hy : (W.side y).1 = d := congrArg Subtype.val hy
        subst hy
        rw [DartComplex.around, Perm.mul_apply, h.glue_side, h.flip_out, hg' _ _ rfl, hg _ _ rfl]
        have := W.manifold.eqvGen_flip (W.flip_class y)
        rw [W.manifold.flip_flip'] at this
        exact Quot.eqvGen_sound this
  obtain ⟨x, rfl⟩ := h.range_out ▸ hx
  obtain ⟨y, rfl⟩ := h.range_out ▸ hy
  have h₁ := apply_eq_of_sameCycle hr hxy
  rw [hg' _ _ rfl, hg' _ _ rfl] at h₁
  have h₂ := W.manifold.eqvGen_flip (Quot.eqvGen_exact h₁)
  rw [W.manifold.flip_flip', W.manifold.flip_flip'] at h₂
  rw [W.side.injective (W.manifold.freeDart_eq_of_eqvGen h₂)]

/-- The surfaces outside come to a vertex once. -/
theorem sameCycle (x : X) (hx : x ∈ A.outer) (y : X) (hy : y ∈ A.outer)
    (hxy : A.vertex x = A.vertex y) : A.rot.SameCycle x y := by
  have key : ∀ x ∈ A.outer, ∃ d : W.manifold.FreeDart, A.turn (κ d.1) = x := fun x hx => by
    obtain ⟨d, hd, hd'⟩ := h.toCellGluing.exists_turn_eq hx
    exact ⟨⟨d, hd'⟩, by rw [hd, A.turn_turn]⟩
  obtain ⟨x, rfl⟩ := key x hx
  obtain ⟨y, rfl⟩ := key y hy
  rw [A.vertex_turn, A.vertex_turn, ← h.toCellGluing.vertexOf_eq_iff h.eq_of_sameCycle] at hxy
  refine DartComplex.sameCycle_map (φ := fun d => A.turn (κ d.1)) (p := fun _ => True)
    (fun _ => .rfl) (fun d _ => ?_)
    (CombinatorialThreeManifold.sameCycle_of_vertexOf_eq W.exists_boundaryNext hxy) trivial
  obtain ⟨d, rfl⟩ := W.side.surjective d
  obtain ⟨z, hz, hz'⟩ := W.exists_boundaryNext (W.side d)
  rw [W.manifold.freeDart_eq_of_eqvGen (hz.trans _ _ _ (.symm _ _ (W.flip_class d)))] at hz'
  have h₁ : A.turn (κ (W.side d).1) = A.step (out d) := by
    rw [DartComplex.turn, Perm.mul_apply, h.glue_side]
  have h₂ : A.turn (κ (W.boundaryNext (W.side d)).1) = A.flip (out d) := by
    rw [hz', DartComplex.turn, Perm.mul_apply]
    refine (congrArg (A.step ∘ A.glue) (h.step_apply _)).trans ?_
    rw [comp_apply, A.step_glue_step, h.glue_side, h.flip_out]
  rw [h₁, h₂, ← A.rot_step, Perm.sameCycle_apply_right]

/-- **The darts of a cobordism are a manifold.** -/
theorem isManifold : A.IsManifold where
  cells := by
    have key : ∀ x : A.Inner, ∃ d, κ d = x.1 := fun x => h.toCellGluing.exists_eq x.2
    choose g hg using key
    refine IsGenusZero.of_injective W.manifold.flip_flip' W.manifold.toCellGluing.flip_ne
      A.innerFlip_innerFlip A.innerFlip_ne W.manifold.toCellGluing.isGenusZero_step g
      (fun x y hxy => Subtype.ext (by rw [← hg, ← hg, hxy])) (fun x => h.injective ?_)
      fun x => h.injective ?_
    · rw [h.step_apply, hg, hg]
      rfl
    · rw [h.flip_apply, hg, hg]
      rfl
  links := by
    refine isGenusZero_of_fibres A.vertex A.turn_turn A.turn_ne A.vertex_around A.vertex_turn
      fun v => ?_
    obtain ⟨x, rfl⟩ := Quot.exists_rep v
    have key : ∃ d, A.vertex (κ d) = A.vertex x := by
      by_cases hx : x ∈ A.outer
      · obtain ⟨d, hd, -⟩ := h.toCellGluing.exists_turn_eq hx
        exact ⟨d, by rw [hd, A.vertex_turn]⟩
      · obtain ⟨d, rfl⟩ := h.toCellGluing.exists_eq hx
        exact ⟨d, rfl⟩
    obtain ⟨d, hd⟩ := key
    have h₁ := (h.toCellGluing.isGenusZero_link_iff h.eq_of_sameCycle h.sameCycle d).2
      (W.manifold.twiceLinkEulerChar_eq _)
    rw [hd] at h₁
    exact h₁
  sameCycle := h.sameCycle
  eq_of_sameCycle := h.eq_of_sameCycle

end CombinatorialCobordism.HasDarts

end TuraevViro
