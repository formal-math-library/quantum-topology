/-
Removing a 2-cell between two 3-cells.
-/
import Canon.Lemmas.CombinatorialMap.GenusZeroRefinement
import Canon.Lemmas.CombinatorialMap.Orientation
import Canon.Lemmas.TuraevViro.CellMoves.Darts

/-!
# Removing a 2-cell

A regular 2-cell between two different 3-cells can be removed, and when what is left is a 3-manifold
then the complex is one.

## Main results

* `TuraevViro.DartComplex.IsRegularFace.exists_isFaceDeletion`
* `TuraevViro.DartComplex.IsFaceDeletion.isManifold`
-/

namespace TuraevViro.DartComplex

open Function Equiv CombinatorialMapB

variable {X X' : Type*} {A : DartComplex X} {A' : DartComplex X'} {ι : X' → X} {d : X}

namespace IsRegularFace

variable (h : A.IsRegularFace d)
include h

/-- The darts of the 2-cell are inside. -/
theorem notMem_outer_of_sameCycle {x : X}
    (hx : A.step.SameCycle d x ∨ A.step.SameCycle (A.glue d) x) : x ∉ A.outer := by
  have key : ∀ {y}, A.step.SameCycle y x → (y ∈ A.outer ↔ x ∈ A.outer) := fun hy =>
    iff_of_eq (eq_of_sameCycle (fun z => propext (A.step_mem_iff z)) hy)
  rcases hx with hx | hx
  · rw [← key hx]
    exact h.notMem_outer
  · rw [← key hx]
    exact h.glue_notMem_outer

/-- Two darts of the 2-cell on one 3-cell lie on the same side. -/
theorem sameCycle_of_cell_eq {x y : X} (hx : A.step.SameCycle d x ∨ A.step.SameCycle (A.glue d) x)
    (hy : A.step.SameCycle d y ∨ A.step.SameCycle (A.glue d) y) (hxy : A.cell x = A.cell y) :
    A.step.SameCycle d x ∧ A.step.SameCycle d y ∨
      A.step.SameCycle d (A.glue x) ∧ A.step.SameCycle d (A.glue y) := by
  have key : ∀ {x y}, A.step.SameCycle x y → A.cell x = A.cell y := eq_of_sameCycle A.cell_step
  have key' : ∀ {x}, A.step.SameCycle (A.glue d) x → A.step.SameCycle d (A.glue x) := fun hx => by
    have := sameCycle_glue hx
    rwa [A.glue_glue] at this
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact .inl ⟨hx, hy⟩
  · exact absurd ((key hy).trans (hxy.symm.trans (key hx).symm)) h.cell_ne
  · exact absurd ((key hx).trans (hxy.trans (key hy).symm)) h.cell_ne
  · exact .inr ⟨key' hx, key' hy⟩

/-- Different darts of the 2-cell do not start at one vertex on the boundary of a 3-cell. -/
theorem eq_of_sameCycle_rot {x y : X} (hx : A.step.SameCycle d x ∨ A.step.SameCycle (A.glue d) x)
    (hy : A.step.SameCycle d y ∨ A.step.SameCycle (A.glue d) y) (hxy : A.rot.SameCycle x y) :
    y = x := by
  have hc : A.cell x = A.cell y := eq_of_sameCycle (fun z => by
    rw [rot, Perm.mul_apply, cell_flip, ← cell_step, Perm.inv_def, A.step.apply_symm_apply]) hxy
  have hv : A.vertex x = A.vertex y := eq_of_sameCycle A.vertex_rot hxy
  rcases h.sameCycle_of_cell_eq hx hy hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact h.vertex_injOn hy hx hv.symm
  · refine A.glue.injective (A.step.injective (h.vertex_injOn (Perm.sameCycle_apply_right.2 hy)
      (Perm.sameCycle_apply_right.2 hx) ?_))
    rw [← vertex_glue, ← vertex_glue, A.glue_glue, A.glue_glue, hv]

/-- The 2-cell has no edge with itself in common. -/
theorem not_sameCycle_flip {x : X} (hx : A.step.SameCycle d x ∨ A.step.SameCycle (A.glue d) x) :
    ¬ A.step.SameCycle d (A.flip x) ∧ ¬ A.step.SameCycle (A.glue d) (A.flip x) := by
  rw [← not_or]
  intro hx'
  refine A.flip_ne x ?_
  rcases h.sameCycle_of_cell_eq hx hx' (A.cell_flip x).symm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h.edge_injOn h₂ h₁ (A.edge_flip x)
  · exact A.glue.injective (h.edge_injOn h₂ h₁ (by rw [edge_glue, edge_glue, edge_flip]))

end IsRegularFace

theorem sameCycle_glue_iff {x y : X} :
    A.step.SameCycle x (A.glue y) ↔ A.step.SameCycle (A.glue x) y := by
  constructor <;> intro h <;> simpa only [A.glue_glue] using sameCycle_glue h

/-- **A regular 2-cell can be removed.** -/
theorem IsRegularFace.exists_isFaceDeletion (h : A.IsRegularFace d) :
    ∃ A' : DartComplex {x // ¬ A.step.SameCycle d x ∧ ¬ A.step.SameCycle (A.glue d) x},
      A.IsFaceDeletion A' Subtype.val d := by
  classical
  set p : X → Prop := fun x => ¬ A.step.SameCycle d x ∧ ¬ A.step.SameCycle (A.glue d) x with hp
  have hnp : ∀ {x}, ¬ p x ↔ A.step.SameCycle d x ∨ A.step.SameCycle (A.glue d) x := by
    simp [hp, imp_iff_or_not, or_comm]
  have hstep : ∀ x, p (A.step x) ↔ p x := fun x => by simp only [hp, Perm.sameCycle_apply_right]
  have hglue : ∀ x, p (A.glue x) ↔ p x := fun x => by
    simp only [hp, sameCycle_glue_iff, A.glue_glue, and_comm]
  have hflip : ∀ {x}, ¬ p x → p (A.flip x) := fun hx => h.not_sameCycle_flip (hnp.1 hx)
  let φ : {x // p x} → {x // p x} := fun x =>
    if hx : p (A.flip x.1) then ⟨A.flip x.1, hx⟩
    else ⟨A.flip (A.glue (A.flip x.1)), hflip (by rwa [hglue])⟩
  have hφ : ∀ x : {x // p x}, p (A.flip x.1) → (φ x).1 = A.flip x.1 := fun x hx => by
    simp only [φ, dif_pos hx]
  have hφ' : ∀ x : {x // p x}, ¬ p (A.flip x.1) → (φ x).1 = A.flip (A.glue (A.flip x.1)) :=
    fun x hx => by simp only [φ, dif_neg hx]
  have hφφ : Involutive φ := fun x => Subtype.ext <| by
    by_cases hx : p (A.flip x.1)
    · rw [hφ _ (by rw [hφ x hx, A.flip_flip]; exact x.2), hφ x hx, A.flip_flip]
    · rw [hφ' _ (by rwa [hφ' x hx, A.flip_flip, hglue]), hφ' x hx, A.flip_flip, A.glue_glue,
        A.flip_flip]
  refine ⟨{
    flip := hφφ.toPerm φ
    step := A.step.subtypePerm hstep
    glue := A.glue.subtypePerm hglue
    outer := Subtype.val ⁻¹' A.outer
    flip_flip := hφφ
    flip_ne := fun x hx => ?_
    glue_glue := fun x => Subtype.ext (A.glue_glue x.1)
    glue_ne := fun x hx => A.glue_ne x.1 (congrArg Subtype.val hx)
    step_glue_step := fun x => Subtype.ext (A.step_glue_step x.1)
    step_glue_ne := fun x hx => A.step_glue_ne x.1 (congrArg Subtype.val hx)
    flip_mem_iff := fun x => ?_
    step_mem_iff := fun x => A.step_mem_iff x.1
    glue_notMem := fun x => A.glue_notMem x.1 }, {
    toIsRegularFace := h
    injective := Subtype.val_injective
    mem_range_iff := fun x => by rw [Subtype.range_coe_subtype]; rfl
    mem_outer_iff := fun _ => .rfl
    glue_apply := fun _ => rfl
    step_apply := fun _ => rfl
    flip_apply := fun x hx => hφ x (by rwa [Subtype.range_coe_subtype] at hx)
    flip_apply_of_notMem := fun x hx => hφ' x (by rwa [Subtype.range_coe_subtype] at hx) }⟩
  · replace hx : (φ x).1 = x.1 := congrArg Subtype.val hx
    by_cases hx' : p (A.flip x.1)
    · rw [hφ x hx'] at hx
      exact A.flip_ne x.1 hx
    · rw [hφ' x hx'] at hx
      exact A.glue_ne (A.flip x.1) (A.flip.injective (by rw [hx, A.flip_flip]))
  · change (φ x).1 ∈ A.outer ↔ x.1 ∈ A.outer
    by_cases hx' : p (A.flip x.1)
    · rw [hφ x hx', A.flip_mem_iff]
    · rw [hφ' x hx', A.flip_mem_iff, ← A.flip_mem_iff x.1]
      exact iff_of_false (h.notMem_outer_of_sameCycle (hnp.1 (by rwa [hglue])))
        (h.notMem_outer_of_sameCycle (hnp.1 hx'))

namespace IsFaceDeletion

variable (h : A.IsFaceDeletion A' ι d)
include h

theorem step_mem_range_iff (x : X) : A.step x ∈ Set.range ι ↔ x ∈ Set.range ι :=
  apply_mem_range_iff h.step_apply x

theorem glue_mem_range_iff (x : X) : A.glue x ∈ Set.range ι ↔ x ∈ Set.range ι :=
  apply_mem_range_iff h.glue_apply x

/-- The darts that go are those of the 2-cell. -/
theorem sameCycle_of_notMem {x : X} (hx : x ∉ Set.range ι) :
    A.step.SameCycle d x ∨ A.step.SameCycle (A.glue d) x := by
  rwa [h.mem_range_iff, ← not_or, not_not] at hx

theorem eq_of_sameCycle_rot {x : X} (hx : x ∉ Set.range ι) {y : X} (hy : y ∉ Set.range ι)
    (hxy : A.rot.SameCycle x y) : y = x :=
  h.toIsRegularFace.eq_of_sameCycle_rot (h.sameCycle_of_notMem hx) (h.sameCycle_of_notMem hy) hxy

/-- The other darts of the edges of the 2-cell stay. -/
theorem flip_mem {x : X} (hx : x ∉ Set.range ι) : A.flip x ∈ Set.range ι :=
  (h.mem_range_iff _).2 (h.not_sameCycle_flip (h.sameCycle_of_notMem hx))

theorem notMem_outer_of_notMem {x : X} (hx : x ∉ Set.range ι) : x ∉ A.outer :=
  h.notMem_outer_of_sameCycle (h.sameCycle_of_notMem hx)

theorem turn_apply (x : X') : ι (A'.turn x) = A.turn (ι x) := by
  rw [turn, Perm.mul_apply, h.step_apply, h.glue_apply, turn, Perm.mul_apply]

theorem around_apply (x : X') (hx : A.around (ι x) ∈ Set.range ι) :
    ι (A'.around x) = A.around (ι x) := by
  rw [around, Perm.mul_apply, ← h.glue_apply] at hx
  rw [around, Perm.mul_apply, h.flip_apply _ hx, h.glue_apply, around, Perm.mul_apply]

theorem around_apply_of_notMem (x : X') (hx : A.around (ι x) ∉ Set.range ι) :
    ι (A'.around x) = A.around (A.around (ι x)) := by
  rw [around, Perm.mul_apply, ← h.glue_apply] at hx
  rw [around, Perm.mul_apply, h.flip_apply_of_notMem _ hx, h.glue_apply]
  rfl

theorem around_mem {x : X} (hx : x ∉ Set.range ι) : A.around x ∈ Set.range ι :=
  h.flip_mem (by rwa [h.glue_mem_range_iff])

variable [Finite X]

/-- A function of the darts that stay extends to all darts. -/
theorem exists_comp_eq {β : Type*} [Nonempty β] (u : X' → β) :
    ∃ v : X → β, (∀ x, v (ι x) = u x) ∧ (∀ x ∉ Set.range ι, v (A.around x) = v x) ∧
      ((∀ x, u (A'.around x) = u x) → ∀ x, v (A.around x) = v x) ∧
      ((∀ x, u (A'.around (A'.turn x)) = u x) → ∀ x, v (A.around (A.turn x)) = v x) :=
  exists_comp_eq_of_edges h.injective h.turn_apply (fun _ => h.around_mem) h.around_apply
    h.around_apply_of_notMem (fun x hx y hy hxy => by
      rw [around_mul_turn] at hxy
      exact h.eq_of_sameCycle_rot hx hy hxy) u

theorem vertex_eq {x y : X'} (hxy : A.vertex (ι x) = A.vertex (ι y)) :
    A'.vertex x = A'.vertex y := by
  have : Nonempty A'.Vertex := ⟨A'.vertex x⟩
  obtain ⟨v, hv, -, hσ, hα⟩ := h.exists_comp_eq A'.vertex
  rw [← hv, ← hv]
  refine apply_eq_of_vertex_eq (fun z => ?_) (hσ A'.vertex_around) hxy
  rw [← hσ A'.vertex_around, hα fun z => by rw [vertex_around, vertex_turn]]

theorem sameCycle_around {x y : X'} (hxy : A.around.SameCycle (ι x) (ι y)) :
    A'.around.SameCycle x y := by
  have : Nonempty (Quotient (Perm.SameCycle.setoid A'.around)) := ⟨⟦x⟧⟩
  obtain ⟨v, hv, -, hσ, -⟩ := h.exists_comp_eq
    fun x => (⟦x⟧ : Quotient (Perm.SameCycle.setoid A'.around))
  refine Quotient.exact (s := Perm.SameCycle.setoid A'.around) ?_
  rw [← hv, ← hv]
  exact eq_of_sameCycle (hσ fun z => Quotient.sound (s := Perm.SameCycle.setoid A'.around)
    (Perm.sameCycle_apply_left.2 (.refl _ _))) hxy

omit [Finite X] in
theorem mem_range_of_mem_outer {x : X} (hx : x ∈ A.outer) : x ∈ Set.range ι := by
  by_contra hx'
  exact h.notMem_outer_of_notMem hx' hx

/-- A 2-cell that is removed from a complex leaves a 3-manifold only if the complex is one. -/
theorem isManifold [Finite X'] (hA : A'.IsManifold) : A.IsManifold where
  cells := by
    classical
    refine IsGenusZero.of_faces (ι := innerMap h.mem_outer_iff) (α' := A'.innerFlip)
      (σ' := A'.innerStep)
      (Subtype.map_injective _ h.injective)
      A.innerFlip_innerFlip A.innerFlip_ne
      hA.cells A'.innerFlip_innerFlip
      A'.innerFlip_ne
      (fun x => Subtype.ext (h.step_apply x.1)) (fun x hx => ?_)
      (fun x => if hx : A.glue x.1 ∉ A.outer then ⟨A.glue x.1, hx⟩ else x) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => ?_) fun x hx y hy hxy => ?_
    · rw [mem_range_innerMap_iff] at hx ⊢
      exact h.flip_mem hx
    · rw [mem_range_innerMap_iff] at hx
      have hx' : A.glue x.1 ∉ Set.range ι := by rwa [h.glue_mem_range_iff]
      rw [dif_pos (h.notMem_outer_of_notMem hx'), mem_range_innerMap_iff]
      refine ⟨hx', ?_⟩
      rw [dif_pos (by simpa only [A.glue_glue] using x.2)]
      exact Subtype.ext (A.glue_glue _)
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.flip_apply x.1 hx)
    · rw [mem_range_innerMap_iff] at hx
      have hx' : A.glue (A.flip (ι x.1)) ∉ Set.range ι := by rwa [h.glue_mem_range_iff]
      rw [dif_pos (show A.glue (A.innerFlip (innerMap h.mem_outer_iff x)).1 ∉ A.outer from
        h.notMem_outer_of_notMem hx')]
      exact Subtype.ext (h.flip_apply_of_notMem x.1 hx)
    · rw [mem_range_innerMap_iff] at hx hy
      refine Subtype.ext (h.eq_of_sameCycle_rot hx hy (sameCycle_map (p := fun _ => True)
        (fun _ => .rfl) (fun z _ => ?_) hxy trivial))
      rw [← Perm.sameCycle_inv, show ((A.innerStep * A.innerFlip) z).1 = A.rot⁻¹ z.1 from
        A.step_flip z.1, Perm.sameCycle_apply_right]
  links := IsGenusZero.of_edges h.injective A.turn_turn A.turn_ne h.turn_apply
    (fun _ => h.around_mem) h.around_apply h.around_apply_of_notMem (fun x hx y hy hxy => by
      rw [around_mul_turn] at hxy
      exact h.eq_of_sameCycle_rot hx hy hxy) hA.links
  sameCycle x hx y hy hxy := by
    obtain ⟨x, rfl⟩ := h.mem_range_of_mem_outer hx
    obtain ⟨y, rfl⟩ := h.mem_range_of_mem_outer hy
    rw [h.mem_outer_iff] at hx hy
    refine sameCycle_map A'.rot_mem_outer_iff (fun z hz => ?_)
      (hA.sameCycle x hx y hy (h.vertex_eq hxy)) hx
    obtain ⟨z, rfl⟩ := A'.step.surjective z
    rw [rot_step, h.step_apply, h.flip_apply, ← rot_step, Perm.sameCycle_apply_right]
    refine h.mem_range_of_mem_outer ?_
    rwa [A.flip_mem_iff, h.mem_outer_iff, ← A'.step_mem_iff]
  eq_of_sameCycle x hx y hy hxy := by
    obtain ⟨x, rfl⟩ := h.mem_range_of_mem_outer hx
    obtain ⟨y, rfl⟩ := h.mem_range_of_mem_outer hy
    rw [h.mem_outer_iff] at hx hy
    rw [hA.eq_of_sameCycle x hx y hy (h.sameCycle_around hxy)]

end IsFaceDeletion

end TuraevViro.DartComplex
