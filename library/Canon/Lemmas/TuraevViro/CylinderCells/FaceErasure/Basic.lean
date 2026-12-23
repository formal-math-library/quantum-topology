/-
Removing a 2-cell between two 3-cells of a combinatorial 3-manifold.
-/
import Canon.Lemmas.TuraevViro.CobordismBoundary
import Canon.Lemmas.TuraevViro.VertexLink

/-!
# The erasure of a 2-cell

A regular 2-cell between two different 3-cells of a combinatorial 3-manifold is removed, and the two
3-cells become one.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.IsFaceErasure`: a manifold is obtained from another one in
  this way.
* `TuraevViro.CombinatorialThreeManifold.IsFaceErasure.retract`: the sides of the removed 2-cell as
  sides of the 2-cells behind them.
-/

namespace TuraevViro.CombinatorialThreeManifold

/-- A function of the sides that is kept by the two identifications of edges depends on the edge
alone. -/
theorem apply_eq_of_edgeOf_eq {M : CombinatorialThreeManifold} {β : Type*}
    {φ : (Σ p, M.Dart p) → β} (hflip : ∀ x, φ (M.toCellGluing.flip x) = φ x)
    (hglue : ∀ x, M.toCellGluing.IsInterior x → φ (M.glue x) = φ x) {x y : Σ p, M.Dart p}
    (h : M.toCellGluing.edgeOf x = M.toCellGluing.edgeOf y) : φ x = φ y := by
  have key {x y : Σ p, M.Dart p} (h : Relation.EqvGen M.toCellGluing.SameDirection x y) :
      φ x = φ y := by
    induction h with
    | rel x y h =>
      obtain ⟨hx, rfl⟩ := h
      rw [hflip, hglue x hx]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rcases M.eqvGen_or_of_edgeOf_eq h with h | h
  · exact key h
  · exact (key h).trans (hflip y)

/-- Two sides on the boundary of one 3-cell have the same 2-cell when they do on its sphere. -/
theorem faceOf_mk_eq_iff (M : CombinatorialThreeManifold) {p : M.Cell} {x y : M.Dart p} :
    M.toCellGluing.faceOf ⟨p, x⟩ = M.toCellGluing.faceOf ⟨p, y⟩ ↔
      (M.sphere p).face x = (M.sphere p).face y :=
  ⟨fun e => eq_of_heq (Sigma.mk.inj e).2, congrArg (Sigma.mk p)⟩

theorem faceOf_of_mem_sides (M : CombinatorialThreeManifold) (b : M.FirstSides) {i : Σ p, M.Face p}
    {x : Σ p, M.Dart p} (hx : x ∈ M.sides b i) : M.toCellGluing.faceOf x = i := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  simp [sides, M.faceOf_step_iterate, M.faceOf_firstSide]

/-- Every edge has a side. -/
theorem surjective_edgeOf (M : CombinatorialThreeManifold) :
    Function.Surjective M.toCellGluing.edgeOf := fun e => by
  obtain ⟨⟨p, e⟩, rfl⟩ := Quot.exists_rep e
  obtain ⟨x, rfl⟩ := (M.sphere p).edge_surjective e
  exact ⟨⟨p, x⟩, rfl⟩

/-- The manifold `M'` is the manifold `M` without the 2-cell with the side `d`: the move M3 of
Balsam and Kirillov.  The 2-cell is regular, that is, its vertices and its edges are different in
`M`, and it lies between two different 3-cells.  The other sides are kept, and where the 2-cell was,
the 2-cells that meet it on the two sides follow each other. -/
structure IsFaceErasure (M M' : CombinatorialThreeManifold)
    (ι : (Σ p, M'.Dart p) → Σ p, M.Dart p) (d : Σ p, M.Dart p) : Prop where
  fst_glue_ne : (M.glue d).1 ≠ d.1
  injOn_vertexOf : Set.InjOn M.toCellGluing.vertexOf
    {x | M.toCellGluing.faceOf x = M.toCellGluing.faceOf d}
  injOn_edgeOf : Set.InjOn M.toCellGluing.edgeOf
    {x | M.toCellGluing.faceOf x = M.toCellGluing.faceOf d}
  injective : Function.Injective ι
  mem_range_iff : ∀ x, x ∈ Set.range ι ↔ M.toCellGluing.faceOf x ≠ M.toCellGluing.faceOf d ∧
    M.toCellGluing.faceOf x ≠ M.toCellGluing.faceOf (M.glue d)
  glue_apply : ∀ x, ι (M'.glue x) = M.glue (ι x)
  step_apply : ∀ x, ι (M'.toCellGluing.step x) = M.toCellGluing.step (ι x)
  flip_apply : ∀ x, M.toCellGluing.flip (ι x) ∈ Set.range ι →
    ι (M'.toCellGluing.flip x) = M.toCellGluing.flip (ι x)
  flip_apply_of_notMem : ∀ x, M.toCellGluing.flip (ι x) ∉ Set.range ι →
    ι (M'.toCellGluing.flip x) = M.toCellGluing.flip (M.glue (M.toCellGluing.flip (ι x)))

namespace IsFaceErasure

variable {M M' : CombinatorialThreeManifold} {ι : (Σ p, M'.Dart p) → Σ p, M.Dart p}
  {d : Σ p, M.Dart p} (h : M.IsFaceErasure M' ι d)
include h

theorem isInterior : M.toCellGluing.IsInterior d := fun e => h.fst_glue_ne (congrArg Sigma.fst e)

/-- The sides that are removed. -/
theorem notMem_range_iff {x : Σ p, M.Dart p} : x ∉ Set.range ι ↔
    M.toCellGluing.faceOf x = M.toCellGluing.faceOf d ∨
      M.toCellGluing.faceOf x = M.toCellGluing.faceOf (M.glue d) := by
  rw [h.mem_range_iff, not_and_or, not_not, not_not]

theorem glue_mem_range_iff {x : Σ p, M.Dart p} : M.glue x ∈ Set.range ι ↔ x ∈ Set.range ι := by
  have key {x : Σ p, M.Dart p} (hx : x ∉ Set.range ι) : M.glue x ∉ Set.range ι := by
    rw [h.notMem_range_iff] at hx ⊢
    rcases hx with hx | hx
    · exact .inr (M.faceOf_glue_congr hx)
    · exact .inl ((M.faceOf_glue_congr hx).trans (by rw [M.glue_glue]))
  refine ⟨fun hx => by_contra fun hx' => key hx' hx, fun hx => by_contra fun hx' => key hx' ?_⟩
  rwa [M.glue_glue]

/-- The removed sides are interior. -/
theorem isInterior_of_notMem {x : Σ p, M.Dart p} (hx : x ∉ Set.range ι) :
    M.toCellGluing.IsInterior x := by
  rcases h.notMem_range_iff.1 hx with hx | hx
  · exact (M.isInterior_congr hx).2 h.isInterior
  · refine (M.isInterior_congr hx).2 fun e => h.isInterior ?_
    rw [M.glue_glue] at e
    exact e.symm

/-- The 2-cell meets itself along no edge. -/
theorem flip_mem_range {x : Σ p, M.Dart p} (hx : x ∉ Set.range ι) :
    M.toCellGluing.flip x ∈ Set.range ι := by
  have hne : M.toCellGluing.flip x ≠ x := fun e =>
    (M.sphere x.1).flip_ne x.2 (eq_of_heq (Sigma.mk.inj e).2)
  by_contra hx'
  rcases h.notMem_range_iff.1 hx with hx₁ | hx₁ <;> rcases h.notMem_range_iff.1 hx' with hx₂ | hx₂
  · exact hne (h.injOn_edgeOf hx₂ hx₁ (M.edgeOf_flip x))
  · exact h.fst_glue_ne ((congrArg Sigma.fst hx₂).symm.trans (congrArg Sigma.fst hx₁))
  · exact h.fst_glue_ne ((congrArg Sigma.fst hx₁).symm.trans (congrArg Sigma.fst hx₂))
  · have hd {y : Σ p, M.Dart p} (hy : M.toCellGluing.faceOf y = M.toCellGluing.faceOf (M.glue d)) :
        M.toCellGluing.faceOf (M.glue y) = M.toCellGluing.faceOf d :=
      (M.faceOf_glue_congr hy).trans (by rw [M.glue_glue])
    refine hne (M.glue.injective (h.injOn_edgeOf (hd hx₂) (hd hx₁) ?_))
    rw [M.edgeOf_glue (h.isInterior_of_notMem hx'), M.edgeOf_glue (h.isInterior_of_notMem hx),
      M.edgeOf_flip]

/-- The side of `M'` behind a side of `M`: a side that is kept is itself, and a removed side runs
along the 2-cell behind the other side of the removed 2-cell. -/
theorem exists_retract : ∃ κ : (Σ p, M.Dart p) → Σ p, M'.Dart p, (∀ x, κ (ι x) = x) ∧
    (∀ x, κ (M.toCellGluing.flip x) = M'.toCellGluing.flip (κ x)) ∧
    (∀ x ∈ Set.range ι, κ (M.glue x) = M'.glue (κ x)) ∧
    (∀ x ∉ Set.range ι, ι (κ x) = M.toCellGluing.flip (M.glue x)) := by
  classical
  have hκ (x : Σ p, M.Dart p) : ∃ y, (x ∈ Set.range ι → ι y = x) ∧
      (x ∉ Set.range ι → ι y = M.toCellGluing.flip (M.glue x)) := by
    by_cases hx : x ∈ Set.range ι
    · exact ⟨hx.choose, fun _ => hx.choose_spec, fun h => absurd hx h⟩
    · obtain ⟨y, hy⟩ := h.flip_mem_range (mt h.glue_mem_range_iff.1 hx)
      exact ⟨y, fun h => absurd h hx, fun _ => hy⟩
  choose κ hκ hκ' using hκ
  refine ⟨κ, fun x => h.injective (hκ _ ⟨x, rfl⟩), fun x => h.injective ?_, fun x hx =>
    h.injective ?_, hκ'⟩
  · by_cases hx : x ∈ Set.range ι
    · by_cases hx' : M.toCellGluing.flip x ∈ Set.range ι
      · rw [hκ _ hx', h.flip_apply _ (by rwa [hκ _ hx]), hκ _ hx]
      · rw [hκ' _ hx', h.flip_apply_of_notMem _ (by rwa [hκ _ hx]), hκ _ hx]
    · have hx' := h.flip_mem_range hx
      have hg := mt h.glue_mem_range_iff.1 hx
      rw [hκ _ hx', h.flip_apply_of_notMem _ (by rwa [hκ' _ hx, M.flip_flip']), hκ' _ hx,
        M.flip_flip', M.glue_glue]
  · rw [hκ _ (h.glue_mem_range_iff.2 hx), h.glue_apply, hκ _ hx]

/-- The side of `M'` behind a side of `M`. -/
noncomputable def retract : (Σ p, M.Dart p) → Σ p, M'.Dart p :=
  h.exists_retract.choose

/-- A side that is kept is itself. -/
theorem retract_apply (x : Σ p, M'.Dart p) : h.retract (ι x) = x :=
  h.exists_retract.choose_spec.1 x

theorem retract_flip (x : Σ p, M.Dart p) :
    h.retract (M.toCellGluing.flip x) = M'.toCellGluing.flip (h.retract x) :=
  h.exists_retract.choose_spec.2.1 x

theorem retract_glue {x : Σ p, M.Dart p} (hx : x ∈ Set.range ι) :
    h.retract (M.glue x) = M'.glue (h.retract x) :=
  h.exists_retract.choose_spec.2.2.1 x hx

/-- A removed side runs along the 2-cell behind the other side of the removed 2-cell. -/
theorem apply_retract {x : Σ p, M.Dart p} (hx : x ∉ Set.range ι) :
    ι (h.retract x) = M.toCellGluing.flip (M.glue x) :=
  h.exists_retract.choose_spec.2.2.2 x hx

theorem retract_glue_of_notMem {x : Σ p, M.Dart p} (hx : x ∉ Set.range ι) :
    h.retract (M.glue x) = M'.toCellGluing.flip (h.retract x) := by
  obtain ⟨y, hy⟩ := h.flip_mem_range hx
  refine h.injective ?_
  rw [← h.retract_flip, ← hy, h.retract_apply, hy, h.apply_retract (mt h.glue_mem_range_iff.1 hx),
    M.glue_glue]

theorem retract_step {x : Σ p, M.Dart p} (hx : x ∈ Set.range ι) :
    h.retract (M.toCellGluing.step x) = M'.toCellGluing.step (h.retract x) := by
  obtain ⟨x, rfl⟩ := hx
  rw [← h.step_apply, h.retract_apply, h.retract_apply]

theorem isInterior_apply_iff {x : Σ p, M'.Dart p} :
    M.toCellGluing.IsInterior (ι x) ↔ M'.toCellGluing.IsInterior x := by
  rw [CellGluing.IsInterior, CellGluing.IsInterior, ← h.glue_apply, h.injective.ne_iff]

/-- The edges of the two manifolds are the same. -/
theorem edgeOf_apply_eq_iff {x y : Σ p, M'.Dart p} :
    M.toCellGluing.edgeOf (ι x) = M.toCellGluing.edgeOf (ι y) ↔
      M'.toCellGluing.edgeOf x = M'.toCellGluing.edgeOf y := by
  constructor
  · intro e
    rw [← h.retract_apply x, ← h.retract_apply y]
    refine apply_eq_of_edgeOf_eq (φ := fun x => M'.toCellGluing.edgeOf (h.retract x))
      (fun x => by rw [h.retract_flip, M'.edgeOf_flip]) (fun x hx => ?_) e
    by_cases hx' : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx'
      rw [h.retract_glue ⟨x, rfl⟩, h.retract_apply, M'.edgeOf_glue (h.isInterior_apply_iff.1 hx)]
    · rw [h.retract_glue_of_notMem hx', M'.edgeOf_flip]
  · refine fun e => apply_eq_of_edgeOf_eq (φ := fun x => M.toCellGluing.edgeOf (ι x)) (fun x => ?_)
      (fun x hx => ?_) e
    · by_cases hx : M.toCellGluing.flip (ι x) ∈ Set.range ι
      · rw [h.flip_apply x hx, M.edgeOf_flip]
      · rw [h.flip_apply_of_notMem x hx, M.edgeOf_flip, M.edgeOf_glue (h.isInterior_of_notMem hx),
          M.edgeOf_flip]
    · rw [h.glue_apply, M.edgeOf_glue (h.isInterior_apply_iff.2 hx)]

/-- The edges of the two manifolds correspond. -/
theorem exists_edgeEquiv : ∃ ε : M'.toCellGluing.MEdge ≃ M.toCellGluing.MEdge,
    ∀ x, ε (M'.toCellGluing.edgeOf x) = M.toCellGluing.edgeOf (ι x) := by
  let s := Function.surjInv M'.surjective_edgeOf
  have hs := Function.surjInv_eq M'.surjective_edgeOf
  refine ⟨.ofBijective (fun e => M.toCellGluing.edgeOf (ι (s e))) ⟨fun a b e => ?_, fun e => ?_⟩,
    fun x => h.edgeOf_apply_eq_iff.2 (hs _)⟩
  · rw [← hs a, ← hs b]
    exact h.edgeOf_apply_eq_iff.1 e
  · obtain ⟨x, rfl⟩ := M.surjective_edgeOf e
    obtain ⟨y, hy⟩ : ∃ y, M.toCellGluing.edgeOf (ι y) = M.toCellGluing.edgeOf x := by
      by_cases hx : x ∈ Set.range ι
      · exact hx.imp fun y hy => congrArg _ hy
      · exact (h.flip_mem_range hx).imp fun y hy => (congrArg _ hy).trans (M.edgeOf_flip x)
    exact ⟨M'.toCellGluing.edgeOf y, (h.edgeOf_apply_eq_iff.2 (hs _)).trans hy⟩

/-- The 2-cell may be seen from its other side. -/
theorem symm : M.IsFaceErasure M' ι (M.glue d) := by
  have hd {x : Σ p, M.Dart p} (hx : M.toCellGluing.faceOf x = M.toCellGluing.faceOf (M.glue d)) :
      M.toCellGluing.IsInterior x ∧
        M.toCellGluing.faceOf (M.glue x) = M.toCellGluing.faceOf d :=
    ⟨h.isInterior_of_notMem (h.notMem_range_iff.2 (.inr hx)),
      (M.faceOf_glue_congr hx).trans (by rw [M.glue_glue])⟩
  refine ⟨?_, fun x hx y hy e => ?_, fun x hx y hy e => ?_, h.injective, fun x => ?_, h.glue_apply,
    h.step_apply, h.flip_apply, h.flip_apply_of_notMem⟩
  · rw [M.glue_glue]
    exact h.fst_glue_ne.symm
  · refine M.toCellGluing.opposite.injective (h.injOn_vertexOf ?_ ?_ ?_)
    · exact (M.faceOf_step _).trans (hd hx).2
    · exact (M.faceOf_step _).trans (hd hy).2
    · rw [M.toCellGluing.vertexOf_opposite (hd hx).1, M.toCellGluing.vertexOf_opposite (hd hy).1, e]
  · refine M.glue.injective (h.injOn_edgeOf (hd hx).2 (hd hy).2 ?_)
    rw [M.edgeOf_glue (hd hx).1, M.edgeOf_glue (hd hy).1, e]
  · rw [h.mem_range_iff, M.glue_glue, and_comm]

/-- The kept sides of one 2-cell are the sides of one 2-cell. -/
theorem faceOf_apply_eq_iff {x y : Σ p, M'.Dart p} :
    M.toCellGluing.faceOf (ι x) = M.toCellGluing.faceOf (ι y) ↔
      M'.toCellGluing.faceOf x = M'.toCellGluing.faceOf y := by
  have hs : Function.Semiconj ι M'.toCellGluing.step M.toCellGluing.step := h.step_apply
  constructor <;> intro e
  · obtain ⟨j, hj⟩ := M.exists_step_iterate_of_faceOf_eq e
    rw [← (hs.iterate_right j).eq] at hj
    rw [← h.injective hj, M'.faceOf_step_iterate]
  · obtain ⟨j, rfl⟩ := M'.exists_step_iterate_of_faceOf_eq e
    rw [(hs.iterate_right j).eq, M.faceOf_step_iterate]

/-- The 2-cells are those besides the removed one. -/
theorem exists_face : ∃ σ : (Σ p, M'.Face p) → Σ p, M.Face p, Function.Injective σ ∧
    (∀ x, σ (M'.toCellGluing.faceOf x) = M.toCellGluing.faceOf (ι x)) ∧
    ∀ i, i ∈ Set.range σ ↔
      i ≠ M.toCellGluing.faceOf d ∧ i ≠ M.toCellGluing.faceOf (M.glue d) := by
  obtain ⟨b⟩ := M.nonempty_firstSides
  obtain ⟨b'⟩ := M'.nonempty_firstSides
  have hσ (x : Σ p, M'.Dart p) : M.toCellGluing.faceOf
      (ι (M'.firstSide b' (M'.toCellGluing.faceOf x))) = M.toCellGluing.faceOf (ι x) :=
    h.faceOf_apply_eq_iff.2 (M'.faceOf_firstSide b' _)
  refine ⟨fun i => M.toCellGluing.faceOf (ι (M'.firstSide b' i)), fun i j e => ?_, hσ, fun i => ?_⟩
  · rw [← M'.faceOf_firstSide b' i, ← M'.faceOf_firstSide b' j]
    exact h.faceOf_apply_eq_iff.1 e
  · rw [← M.faceOf_firstSide b i, ← h.mem_range_iff]
    refine ⟨?_, fun ⟨x, hx⟩ => ⟨M'.toCellGluing.faceOf x, (hσ x).trans (congrArg _ hx)⟩⟩
    rintro ⟨j, hj⟩
    rw [h.mem_range_iff, ← hj, ← h.mem_range_iff]
    exact ⟨_, rfl⟩

/-- The removed 2-cell may be given by any of its sides. -/
theorem of_notMem {x : Σ p, M.Dart p} (hx : x ∉ Set.range ι) : M.IsFaceErasure M' ι x := by
  have key {d : Σ p, M.Dart p} (h : M.IsFaceErasure M' ι d)
      (hx : M.toCellGluing.faceOf x = M.toCellGluing.faceOf d) : M.IsFaceErasure M' ι x := by
    have hg := M.faceOf_glue_congr hx
    have hx' := congrArg Sigma.fst hx
    refine ⟨?_, hx ▸ h.injOn_vertexOf, hx ▸ h.injOn_edgeOf, h.injective, fun y => ?_, h.glue_apply,
      h.step_apply, h.flip_apply, h.flip_apply_of_notMem⟩
    · exact fun e => h.fst_glue_ne ((congrArg Sigma.fst hg).symm.trans (e.trans hx'))
    · rw [h.mem_range_iff, hx, hg]
  exact (h.notMem_range_iff.1 hx).elim (key h) (key h.symm)

end IsFaceErasure

end TuraevViro.CombinatorialThreeManifold
