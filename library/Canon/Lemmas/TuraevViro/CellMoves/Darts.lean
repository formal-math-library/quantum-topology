/-
Cell decompositions of 3-manifolds given by the permutations of their darts.
-/
import Canon.Lemmas.CombinatorialMap.PieceEuler
import Canon.TuraevViro.Cobordism

/-!
# Combinatorial 3-manifolds by their darts

A combinatorial 3-manifold is determined by three permutations of the sides of its 2-cells.  The
free 2-cells are closed up by the darts of one more surface outside, so that every 2-cell has two
sides and all cells are orbits.

## Main definitions

* `TuraevViro.DartComplex`: the permutations, with `DartComplex.cell`, `DartComplex.edge` and
  `DartComplex.vertex` the cells to which a dart belongs.
* `TuraevViro.DartComplex.IsManifold`: the complex is a 3-manifold inside.
* `TuraevViro.DartComplex.IsFaceDeletion`, `IsEdgeDeletion`, `IsVertexDeletion`: a 2-cell, an edge
  or a vertex is removed.
* `TuraevViro.CombinatorialCobordism.HasDarts`: the darts of a combinatorial cobordism.
-/

namespace TuraevViro

open Function Equiv

/-- A complex of 3-cells in which every 2-cell has two sides, given by its darts.  A dart is a side
of a 2-cell, seen from one of the two 3-cells at this 2-cell, and runs so that the 2-cell is to its
left. -/
structure DartComplex (X : Type*) where
  /-- The other dart of the edge on the boundary of the same 3-cell. -/
  flip : Perm X
  /-- The next side of the same 2-cell. -/
  step : Perm X
  /-- The same side of the 2-cell, seen from its other 3-cell. -/
  glue : Perm X
  /-- The darts of the 3-cells outside. -/
  outer : Set X
  flip_flip : ∀ x, flip (flip x) = x
  flip_ne : ∀ x, flip x ≠ x
  glue_glue : ∀ x, glue (glue x) = x
  glue_ne : ∀ x, glue x ≠ x
  step_glue_step : ∀ x, step (glue (step x)) = glue x
  step_glue_ne : ∀ x, step (glue x) ≠ x
  flip_mem_iff : ∀ x, flip x ∈ outer ↔ x ∈ outer
  step_mem_iff : ∀ x, step x ∈ outer ↔ x ∈ outer
  glue_notMem : ∀ x ∈ outer, glue x ∉ outer

namespace DartComplex

variable {X : Type*} (A : DartComplex X)

/-- The side of a 2-cell that starts at the same vertex as a given side, seen from the other
3-cell. -/
def turn : Perm X :=
  A.step * A.glue

/-- The dart along the same edge and in the same direction in the next 3-cell around the edge. -/
def around : Perm X :=
  A.flip * A.glue

/-- The next dart around the vertex on the boundary of the same 3-cell. -/
def rot : Perm X :=
  A.flip * A.step⁻¹

/-- The 3-cells. -/
def Cell : Type _ :=
  Quot fun x y => y = A.flip x ∨ y = A.step x

/-- The 3-cell of a dart. -/
def cell (x : X) : A.Cell :=
  Quot.mk _ x

/-- The edges. -/
def Edge : Type _ :=
  Quot fun x y => y = A.flip x ∨ y = A.glue x

/-- The edge of a dart. -/
def edge (x : X) : A.Edge :=
  Quot.mk _ x

/-- The vertices. -/
def Vertex : Type _ :=
  Quot fun x y => y = A.turn x ∨ y = A.around x

/-- The vertex at which a dart starts. -/
def vertex (x : X) : A.Vertex :=
  Quot.mk _ x

variable {A} in
/-- A function of the darts that is kept by the two permutations depends on the 3-cell alone. -/
theorem apply_eq_of_cell_eq {β : Type*} {φ : X → β} (h : ∀ x, φ (A.flip x) = φ x)
    (h' : ∀ x, φ (A.step x) = φ x) {x y : X} (e : A.cell x = A.cell y) : φ x = φ y :=
  congrArg (Quot.lift φ fun x y h₀ => by rcases h₀ with rfl | rfl <;> simp [h, h']) e

variable {A} in
/-- A function of the darts that is kept by the two permutations depends on the edge alone. -/
theorem apply_eq_of_edge_eq {β : Type*} {φ : X → β} (h : ∀ x, φ (A.flip x) = φ x)
    (h' : ∀ x, φ (A.glue x) = φ x) {x y : X} (e : A.edge x = A.edge y) : φ x = φ y :=
  congrArg (Quot.lift φ fun x y h₀ => by rcases h₀ with rfl | rfl <;> simp [h, h']) e

variable {A} in
/-- A function of the darts that is kept by the two permutations depends on the vertex alone. -/
theorem apply_eq_of_vertex_eq {β : Type*} {φ : X → β} (h : ∀ x, φ (A.turn x) = φ x)
    (h' : ∀ x, φ (A.around x) = φ x) {x y : X} (e : A.vertex x = A.vertex y) : φ x = φ y :=
  congrArg (Quot.lift φ fun x y h₀ => by rcases h₀ with rfl | rfl <;> simp [h, h']) e

theorem cell_flip (x : X) : A.cell (A.flip x) = A.cell x :=
  (Quot.sound (.inl rfl)).symm

theorem cell_step (x : X) : A.cell (A.step x) = A.cell x :=
  (Quot.sound (.inr rfl)).symm

theorem edge_flip (x : X) : A.edge (A.flip x) = A.edge x :=
  (Quot.sound (.inl rfl)).symm

theorem edge_glue (x : X) : A.edge (A.glue x) = A.edge x :=
  (Quot.sound (.inr rfl)).symm

theorem vertex_turn (x : X) : A.vertex (A.turn x) = A.vertex x :=
  (Quot.sound (.inl rfl)).symm

theorem vertex_around (x : X) : A.vertex (A.around x) = A.vertex x :=
  (Quot.sound (.inr rfl)).symm

theorem turn_turn (x : X) : A.turn (A.turn x) = x := by
  simp only [turn, Perm.mul_apply, A.step_glue_step, A.glue_glue]

theorem turn_ne (x : X) : A.turn x ≠ x :=
  A.step_glue_ne x

theorem turn_glue (x : X) : A.turn (A.glue x) = A.step x := by
  rw [turn, Perm.mul_apply, A.glue_glue]

theorem around_turn (x : X) : A.around (A.turn x) = A.rot x := by
  refine congrArg A.flip ?_
  rw [Perm.eq_inv_iff_eq]
  simp only [turn, Perm.mul_apply, A.step_glue_step, A.glue_glue]

theorem around_mul_turn : A.around * A.turn = A.rot :=
  Equiv.ext A.around_turn

theorem vertex_rot (x : X) : A.vertex (A.rot x) = A.vertex x := by
  rw [← around_turn, vertex_around, vertex_turn]

theorem vertex_glue (x : X) : A.vertex (A.glue x) = A.vertex (A.step x) := by
  rw [← vertex_turn, turn_glue]

theorem rot_step (x : X) : A.rot (A.step x) = A.flip x := by
  simp [rot]

theorem step_flip (x : X) : A.step (A.flip x) = A.rot⁻¹ x := by
  rw [Perm.eq_inv_iff_eq, rot_step, A.flip_flip]

theorem rot_mem_outer_iff (x : X) : A.rot x ∈ A.outer ↔ x ∈ A.outer := by
  rw [rot, Perm.mul_apply, A.flip_mem_iff, ← A.step_mem_iff, Perm.inv_def, A.step.apply_symm_apply]

/-- A map carries the cycles of a permutation into cycles of another one as soon as it does so for
one step, on a closed set. -/
theorem sameCycle_map {X Y : Type*} {f : Perm X} {g : Perm Y} {φ : X → Y} {p : X → Prop}
    (hp : ∀ x, p (f x) ↔ p x) (h : ∀ x, p x → g.SameCycle (φ x) (φ (f x))) {x y : X}
    (hxy : f.SameCycle x y) (hx : p x) : g.SameCycle (φ x) (φ y) :=
  (Perm.SameCycle.rel_of_forall_rel_apply
    (r := fun x y => (p x ↔ p y) ∧ (p x → g.SameCycle (φ x) (φ y)))
    ⟨fun _ => ⟨.rfl, fun _ => .refl _ _⟩, fun h₁ => ⟨h₁.1.symm, fun hy => (h₁.2 (h₁.1.2 hy)).symm⟩,
      fun h₁ h₂ => ⟨h₁.1.trans h₂.1, fun hx => (h₁.2 hx).trans (h₂.2 (h₁.1.1 hx))⟩⟩
    (fun x => ⟨(hp x).symm, h x⟩) hxy).2 hx

variable {A} in
/-- Glueing carries a 2-cell to its other side. -/
theorem sameCycle_glue {x y : X} (h : A.step.SameCycle x y) :
    A.step.SameCycle (A.glue x) (A.glue y) :=
  sameCycle_map (p := fun _ => True) (fun _ => .rfl) (fun x _ => by
    rw [← A.step_glue_step x, Perm.sameCycle_apply_left]) h trivial

/-- The two sides of a 2-cell have no dart in common. -/
theorem not_sameCycle_glue (x : X) : ¬ A.step.SameCycle x (A.glue x) := by
  rintro ⟨n, hn⟩
  have key : ∀ m : ℤ, A.glue ((A.step ^ m) x) = (A.step ^ (n - m)) x := by
    have h₁ : ∀ z, A.glue (A.step z) = A.step⁻¹ (A.glue z) := fun z => by
      rw [Perm.eq_inv_iff_eq, A.step_glue_step]
    have h₂ : ∀ z, A.glue (A.step⁻¹ z) = A.step (A.glue z) := fun z => by
      rw [← A.step_glue_step, Perm.inv_def, A.step.apply_symm_apply]
    intro m
    induction m with
    | zero => rw [zpow_zero, Perm.one_apply, sub_zero, hn]
    | succ m ih =>
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, h₁, ih, ← Perm.mul_apply, ← zpow_neg_one,
        ← zpow_add]
      congr 2
      ring
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, h₂, ih,
        ← Perm.mul_apply, ← zpow_one_add]
      congr 2
      ring
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' n
  · refine A.glue_ne ((A.step ^ m) x) ?_
    rw [key, hm]
    congr 2
    ring
  · refine A.step_glue_ne ((A.step ^ (m + 1)) x) ?_
    rw [key, hm, ← Perm.mul_apply, ← zpow_one_add]
    congr 2
    ring

/-- The darts inside. -/
abbrev Inner : Type _ :=
  {x : X // x ∉ A.outer}

/-- The next side of a 2-cell inside. -/
def innerStep : Perm A.Inner :=
  A.step.subtypePerm fun x => not_congr (A.step_mem_iff x)

/-- The other dart of an edge inside. -/
def innerFlip : Perm A.Inner :=
  A.flip.subtypePerm fun x => not_congr (A.flip_mem_iff x)

theorem innerFlip_innerFlip (x : A.Inner) : A.innerFlip (A.innerFlip x) = x :=
  Subtype.ext (A.flip_flip x.1)

theorem innerFlip_ne (x : A.Inner) : A.innerFlip x ≠ x := fun hx =>
  A.flip_ne x.1 (congrArg Subtype.val hx)

variable {A} in
/-- A map that respects the darts outside, on the darts inside. -/
def innerMap {X' : Type*} {A' : DartComplex X'} {ι : X' → X}
    (h : ∀ x, ι x ∈ A.outer ↔ x ∈ A'.outer) : A'.Inner → A.Inner :=
  Subtype.map ι fun x => (h x).not.2

variable {A} in
theorem mem_range_innerMap_iff {X' : Type*} {A' : DartComplex X'} {ι : X' → X}
    (h : ∀ x, ι x ∈ A.outer ↔ x ∈ A'.outer) (x : A.Inner) :
    x ∈ Set.range (innerMap h) ↔ x.1 ∈ Set.range ι := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨y, (h y).not.1 (hy ▸ x.2)⟩, Subtype.ext hy⟩

/-- The complex is a 3-manifold inside: the boundaries of the 3-cells inside are spheres, the links
of the vertices are spheres, and the surface outside meets the link of a vertex in one disc and
passes an edge once. -/
structure IsManifold [Finite X] : Prop where
  cells : CombinatorialMapB.IsGenusZero A.innerStep A.innerFlip
  links : CombinatorialMapB.IsGenusZero A.around A.turn
  sameCycle : ∀ x ∈ A.outer, ∀ y ∈ A.outer, A.vertex x = A.vertex y → A.rot.SameCycle x y
  eq_of_sameCycle : ∀ x ∈ A.outer, ∀ y ∈ A.outer, A.around.SameCycle x y → x = y

variable {X' : Type*} (A' : DartComplex X') (ι : X' → X) (d : X)

/-- The 2-cell with the side `d` is regular and lies between two different 3-cells inside. -/
structure IsRegularFace : Prop where
  notMem_outer : d ∉ A.outer
  glue_notMem_outer : A.glue d ∉ A.outer
  cell_ne : A.cell (A.glue d) ≠ A.cell d
  vertex_injOn : Set.InjOn A.vertex {x | A.step.SameCycle d x}
  edge_injOn : Set.InjOn A.edge {x | A.step.SameCycle d x}

/-- The complex `A'` is the complex `A` without the 2-cell with the side `d`: the move M3 of Balsam
and Kirillov.  The other darts are kept by `ι`. -/
structure IsFaceDeletion : Prop extends A.IsRegularFace d where
  injective : Injective ι
  mem_range_iff : ∀ x, x ∈ Set.range ι ↔
    ¬ A.step.SameCycle d x ∧ ¬ A.step.SameCycle (A.glue d) x
  mem_outer_iff : ∀ x, ι x ∈ A.outer ↔ x ∈ A'.outer
  glue_apply : ∀ x, ι (A'.glue x) = A.glue (ι x)
  step_apply : ∀ x, ι (A'.step x) = A.step (ι x)
  flip_apply : ∀ x, A.flip (ι x) ∈ Set.range ι → ι (A'.flip x) = A.flip (ι x)
  flip_apply_of_notMem : ∀ x, A.flip (ι x) ∉ Set.range ι →
    ι (A'.flip x) = A.flip (A.glue (A.flip (ι x)))

/-- Two different 2-cells meet at the edge of the dart `d`, which has different ends. -/
structure IsRegularEdge : Prop where
  glue_flip : A.glue (A.flip d) = A.flip (A.glue d)
  not_sameCycle_flip : ¬ A.step.SameCycle d (A.flip d)
  not_sameCycle_flip_glue : ¬ A.step.SameCycle d (A.flip (A.glue d))
  vertex_ne : A.vertex (A.flip d) ≠ A.vertex d

/-- The complex `A'` is the complex `A` without the edge of the dart `d`: the move M2 of Balsam and
Kirillov.  The edge may lie on the boundary.  The other darts are kept by `ι`. -/
structure IsEdgeDeletion : Prop extends A.IsRegularEdge d where
  injective : Injective ι
  notMem_range_iff : ∀ x, x ∉ Set.range ι ↔
    x = d ∨ x = A.flip d ∨ x = A.glue d ∨ x = A.flip (A.glue d)
  mem_outer_iff : ∀ x, ι x ∈ A.outer ↔ x ∈ A'.outer
  glue_apply : ∀ x, ι (A'.glue x) = A.glue (ι x)
  flip_apply : ∀ x, ι (A'.flip x) = A.flip (ι x)
  step_apply : ∀ x, A.step (ι x) ∈ Set.range ι → ι (A'.step x) = A.step (ι x)
  step_apply_of_notMem : ∀ x, A.step (ι x) ∉ Set.range ι →
    ι (A'.step x) = A.step (A.flip (A.step (ι x)))

/-- The complex `A'` is the complex `A` without the vertex at which the dart `d` starts, where two
different edges meet: the move M1 of Balsam and Kirillov.  The vertex may lie on the boundary.  The
other darts are kept by `ι`. -/
structure IsVertexDeletion : Prop where
  injective : Injective ι
  mem_range_iff : ∀ x, x ∈ Set.range ι ↔ A.vertex x ≠ A.vertex d
  mem_outer_iff : ∀ x, ι x ∈ A.outer ↔ x ∈ A'.outer
  rot_rot : ∀ x ∉ Set.range ι, A.rot (A.rot x) = x
  flip_mem : ∀ x ∉ Set.range ι, A.flip x ∈ Set.range ι
  turn_apply : ∀ x, ι (A'.turn x) = A.turn (ι x)
  around_apply : ∀ x, ι (A'.around x) = A.around (ι x)
  flip_apply : ∀ x, A.flip (ι x) ∈ Set.range ι → ι (A'.flip x) = A.flip (ι x)
  flip_apply_of_notMem : ∀ x, A.flip (ι x) ∉ Set.range ι → ι (A'.flip x) = A.flip (A.step (ι x))

end DartComplex

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}

/-- The combinatorial cobordism `W` has the darts `A`: the darts of its 3-cells are by `κ` those
inside, and the darts of its two surfaces are by `out` those outside. -/
structure CombinatorialCobordism.HasDarts (W : CombinatorialCobordism N₁ N₂) {X : Type*}
    (A : DartComplex X) (κ : (Σ p, W.manifold.Dart p) → X) (out : D₁ ⊕ D₂ → X) : Prop where
  injective : Injective κ
  range_eq : Set.range κ = A.outerᶜ
  range_out : Set.range out = A.outer
  flip_apply : ∀ x, κ (W.manifold.toCellGluing.flip x) = A.flip (κ x)
  step_apply : ∀ x, κ (W.manifold.toCellGluing.step x) = A.step (κ x)
  glue_apply : ∀ x, W.manifold.toCellGluing.IsInterior x → κ (W.manifold.glue x) = A.glue (κ x)
  glue_side : ∀ y, A.glue (κ (W.side y).1) = out y
  flip_out : ∀ y, A.flip (out y) = out (Sum.map N₁.flip N₂.flip y)

end TuraevViro
