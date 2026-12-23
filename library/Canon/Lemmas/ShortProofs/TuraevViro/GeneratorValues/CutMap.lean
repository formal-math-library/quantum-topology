/-
A cell decomposition cut along a set of its edges, the cut closed by root cells.
-/
import Canon.Lemmas.CombinatorialMap.Components
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.StringNet.Walk
import Canon.StringNet.Basic

/-!
# A decomposition cut along spine edges

Some 2-cells `A` of a cell decomposition and a set of spine edges `Γ` containing every edge at
another 2-cell are given.  The rim consists of the sides of cells in `A` on spine edges; the next
rim side is found by turning around a vertex up to the first spine edge.  Cutting along the spine
doubles every rim side and closes the cut by root cells, one for each cycle of the rim.

## Main definitions

* `IsCutRim`: `j` lists the rim and `ν` turns it backwards.
* `IsCutRim.cutMap`, `cutProj`, `cutEdge`: the cut decomposition over the given one.
* `IsCutRim.cutBase`, `IsCutRim.cutOrientation`: its first sides and orientation.

## Main results

* `IsCutRim.map_walk_cutMap`: the walks of the cells that are kept.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv StringNet

variable {D V E F Rm : Type t} [Finite D]

/-- `j` lists the sides of cells in `A` on edges in `Γ`, all other edges lie between two cells
in `A`, and turning around the vertex of `j b` the first dart on an edge of `Γ` is the reverse of
`j (ν b)`. -/
structure IsCutRim (M : CombinatorialMapB D V E F) (A : Set F) (Γ : Set E) (j : Rm → D)
    (ν : Perm Rm) : Prop where
  injective : Function.Injective j
  range_eq : Set.range j = {d | M.face d ∈ A ∧ M.edge d ∈ Γ}
  face_mem : ∀ d, M.edge d ∉ Γ → M.face d ∈ A
  next : ∀ b, ∃ n, M.flip (j (ν b)) = M.rot^[n + 1] (j b) ∧
    ∀ m < n, M.edge (M.rot^[m + 1] (j b)) ∉ Γ

/-- The darts of the cut decomposition: the sides of the cells in `A` and the root sides. -/
abbrev CutDart (M : CombinatorialMapB D V E F) (A : Set F) (Rm : Type t) : Type t :=
  {d : D // M.face d ∈ A} ⊕ Rm

variable {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E} {j : Rm → D} {ν : Perm Rm}

/-- The dart under a dart of the cut decomposition. -/
def cutProj (M : CombinatorialMapB D V E F) (A : Set F) (j : Rm → D) : CutDart M A Rm → D :=
  Sum.elim Subtype.val fun b => M.flip (j b)

@[simp]
theorem cutProj_inl (d : {d : D // M.face d ∈ A}) : cutProj M A j (.inl d) = d.1 :=
  rfl

@[simp]
theorem cutProj_inr (b : Rm) : cutProj M A j (.inr b) = M.flip (j b) :=
  rfl

theorem face_next (M : CombinatorialMapB D V E F) (d : D) :
    M.face ((M.rot⁻¹ * M.flip) d) = M.face d :=
  ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm

/-- The next side of a cell of the cut decomposition. -/
def cutStep (M : CombinatorialMapB D V E F) (A : Set F) (ν : Perm Rm) : Perm (CutDart M A Rm) :=
  Perm.sumCongr ((M.rot⁻¹ * M.flip).subtypePerm
    (p := fun d => M.face d ∈ A) fun d => by rw [face_next]) ν

@[simp]
theorem cutStep_inl (d : {d : D // M.face d ∈ A}) :
    cutStep M A ν (.inl d) = .inl ⟨(M.rot⁻¹ * M.flip) d.1, by rw [face_next]; exact d.2⟩ :=
  rfl

@[simp]
theorem cutStep_inr (b : Rm) : cutStep M A ν (.inr b) = .inr (ν b) :=
  rfl

namespace IsCutRim

variable (h : IsCutRim M A Γ j ν)

include h

theorem mem_range {d : D} : d ∈ Set.range j ↔ M.face d ∈ A ∧ M.edge d ∈ Γ := by
  rw [h.range_eq]
  rfl

theorem face_rim (b : Rm) : M.face (j b) ∈ A :=
  (h.mem_range.1 ⟨b, rfl⟩).1

theorem edge_rim (b : Rm) : M.edge (j b) ∈ Γ :=
  (h.mem_range.1 ⟨b, rfl⟩).2

theorem finite_rim : Finite Rm :=
  Finite.of_injective j h.injective

open Classical in
/-- The other end of an edge of the cut decomposition. -/
def cutFlipFun : CutDart M A Rm → CutDart M A Rm
  | .inl d =>
    if e : M.edge d.1 ∈ Γ then .inr (h.mem_range.2 ⟨d.2, e⟩).choose
    else .inl ⟨M.flip d.1, h.face_mem _ (by rwa [M.edge_flip_eq])⟩
  | .inr b => .inl ⟨j b, h.face_rim b⟩

theorem cutFlipFun_inl_rim {d : {d : D // M.face d ∈ A}} {b : Rm} (e : j b = d.1) :
    h.cutFlipFun (.inl d) = .inr b := by
  have he : M.edge d.1 ∈ Γ := e ▸ h.edge_rim b
  simp only [cutFlipFun, dif_pos he]
  exact congrArg Sum.inr
    (h.injective ((h.mem_range.2 ⟨d.2, he⟩).choose_spec.trans e.symm))

theorem cutFlipFun_inl_inner {d : {d : D // M.face d ∈ A}} (e : M.edge d.1 ∉ Γ) :
    h.cutFlipFun (.inl d) = .inl ⟨M.flip d.1, h.face_mem _ (by rwa [M.edge_flip_eq])⟩ := by
  simp only [cutFlipFun, dif_neg e]

/-- The other end, as a permutation. -/
def cutFlip : Perm (CutDart M A Rm) :=
  Function.Involutive.toPerm h.cutFlipFun fun x => by
    rcases x with d | b
    · by_cases e : M.edge d.1 ∈ Γ
      · obtain ⟨b, hb⟩ := h.mem_range.2 ⟨d.2, e⟩
        rw [h.cutFlipFun_inl_rim hb]
        exact congrArg Sum.inl (Subtype.ext hb)
      · rw [h.cutFlipFun_inl_inner e, h.cutFlipFun_inl_inner (by rwa [M.edge_flip_eq])]
        exact congrArg Sum.inl (Subtype.ext (M.flip_flip _))
    · exact h.cutFlipFun_inl_rim rfl

@[simp]
theorem cutFlip_inr (b : Rm) : h.cutFlip (.inr b) = .inl ⟨j b, h.face_rim b⟩ :=
  rfl

theorem cutFlip_inl_rim {d : {d : D // M.face d ∈ A}} {b : Rm} (e : j b = d.1) :
    h.cutFlip (.inl d) = .inr b :=
  h.cutFlipFun_inl_rim e

theorem cutFlip_inl_inner {d : {d : D // M.face d ∈ A}} (e : M.edge d.1 ∉ Γ) :
    h.cutFlip (.inl d) = .inl ⟨M.flip d.1, h.face_mem _ (by rwa [M.edge_flip_eq])⟩ :=
  h.cutFlipFun_inl_inner e

@[simp]
theorem cutProj_cutFlip (x : CutDart M A Rm) :
    cutProj M A j (h.cutFlip x) = M.flip (cutProj M A j x) := by
  rcases x with d | b
  · by_cases e : M.edge d.1 ∈ Γ
    · obtain ⟨b, hb⟩ := h.mem_range.2 ⟨d.2, e⟩
      rw [h.cutFlip_inl_rim hb, cutProj_inr, hb, cutProj_inl]
    · rw [h.cutFlip_inl_inner e]
      rfl
  · exact (M.flip_flip _).symm

/-- **The decomposition cut along the spine and closed by root cells.** -/
def cutMap [Finite Rm] : CombinatorialMapB (CutDart M A Rm)
    (Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹)))
    (Quotient (Perm.SameCycle.setoid h.cutFlip))
    ({f : F // f ∈ A} ⊕ Quotient (Perm.SameCycle.setoid ν)) where
  rot := h.cutFlip * (cutStep M A ν)⁻¹
  flip := h.cutFlip
  vert := Quotient.mk _
  edge := Quotient.mk _
  face := Sum.map (fun d => ⟨M.face d.1, d.2⟩) (Quotient.mk _)
  flip_flip x := h.cutFlip.injective (by
    rw [show h.cutFlip (h.cutFlip (h.cutFlip x)) = h.cutFlip x from
      (Function.Involutive.toPerm_involutive _) (h.cutFlip x)])
  flip_ne x e := by
    have := congrArg (cutProj M A j) e
    rw [cutProj_cutFlip] at this
    exact M.flip_ne _ this
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective := by
    rintro (⟨f, hf⟩ | q)
    · obtain ⟨d, rfl⟩ := M.face_surjective f
      exact ⟨.inl ⟨d, hf⟩, rfl⟩
    · obtain ⟨b, rfl⟩ := Quotient.mk_surjective q
      exact ⟨.inr b, rfl⟩
  vert_eq_iff := fun _ _ => Quotient.eq
  edge_eq_iff := fun x y => Quotient.eq.trans
    (CombinatorialMapB.sameCycle_iff_eq_or_eq_apply
      (Function.Involutive.toPerm_involutive _) x y)
  face_eq_iff := fun x y => by
    rw [show (h.cutFlip * (cutStep M A ν)⁻¹)⁻¹ * h.cutFlip = (cutStep M A ν) by
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right], cutStep,
      CombinatorialMapB.sameCycle_sumCongr]
    rcases x with d | b <;> rcases y with d' | b'
    · simp [Sum.map, Subtype.ext_iff, Perm.sameCycle_subtypePerm, M.face_eq_iff]
    · simp [Sum.map]
    · simp [Sum.map]
    · simp [Sum.map, Quotient.eq]
      rfl

variable [Finite Rm]

theorem cutMap_next : h.cutMap.rot⁻¹ * h.cutMap.flip = (cutStep M A ν) := by
  show (h.cutFlip * (cutStep M A ν)⁻¹)⁻¹ * h.cutFlip = _
  rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- Turning at a dart of a kept cell: the reverse of the last side before it. -/
theorem rot_inl (d : {d : D // M.face d ∈ A}) :
    ∃ hm, h.cutMap.rot (.inl d) = h.cutFlip (.inl ⟨M.flip (M.rot d.1), hm⟩) := by
  have hm : M.face (M.flip (M.rot d.1)) ∈ A := by
    have := d.2
    rwa [← face_next M (M.flip (M.rot d.1)), Perm.mul_apply, M.flip_flip, Perm.inv_def,
      Equiv.symm_apply_apply]
  have e : (cutStep M A ν)⁻¹ (.inl d) = .inl ⟨M.flip (M.rot d.1), hm⟩ := by
    rw [Perm.inv_def, Equiv.symm_apply_eq, cutStep_inl]
    exact congrArg Sum.inl (Subtype.ext (by simp [M.flip_flip]))
  exact ⟨hm, congrArg h.cutFlip e⟩

/-- Turning at a dart of a kept cell is turning in the decomposition below. -/
theorem cutProj_rot_inl (d : {d : D // M.face d ∈ A}) :
    cutProj M A j (h.cutMap.rot (.inl d)) = M.rot d.1 := by
  obtain ⟨hm, e⟩ := h.rot_inl d
  rw [e, cutProj_cutFlip, cutProj_inl, M.flip_flip]

/-- Turning reaches a root side at an edge of the spine. -/
theorem isLeft_rot_inl_of_mem (d : {d : D // M.face d ∈ A}) (he : M.edge (M.rot d.1) ∈ Γ) :
    (h.cutMap.rot (.inl d)).isLeft = false := by
  obtain ⟨hm, e⟩ := h.rot_inl d
  obtain ⟨b, hb⟩ := h.mem_range.2 ⟨hm, show M.edge _ ∈ Γ by rw [M.edge_flip_eq]; exact he⟩
  rw [e, h.cutFlip_inl_rim hb]
  rfl

/-- Turning stays in the kept cells at an edge off the spine. -/
theorem isLeft_rot_inl_of_notMem (d : {d : D // M.face d ∈ A}) (he : M.edge (M.rot d.1) ∉ Γ) :
    (h.cutMap.rot (.inl d)).isLeft = true := by
  obtain ⟨hm, e⟩ := h.rot_inl d
  rw [e, h.cutFlip_inl_inner (show M.edge _ ∉ Γ by rw [M.edge_flip_eq]; exact he)]
  rfl

omit [Finite Rm] in
/-- A dart of the cut decomposition is given by its dart below and its kind. -/
theorem eq_of_cutProj_eq {x y : CutDart M A Rm}
    (e : cutProj M A j x = cutProj M A j y) (e' : x.isLeft = y.isLeft) : x = y := by
  rcases x with x | a <;> rcases y with y | b
  · exact congrArg Sum.inl (Subtype.ext e)
  · simp at e'
  · simp at e'
  · exact congrArg Sum.inr (h.injective (M.flip.injective e))

/-- Turning at a root side leads to the rim. -/
theorem rot_inr (b : Rm) : h.cutMap.rot (.inr b) = .inl ⟨j (ν⁻¹ b), h.face_rim _⟩ := by
  have e : (cutStep M A ν)⁻¹ (.inr b) = .inr (ν⁻¹ b) := by
    rw [Perm.inv_def, Equiv.symm_apply_eq, cutStep_inr, Perm.inv_def, Equiv.apply_symm_apply]
  show h.cutFlip ((cutStep M A ν)⁻¹ (.inr b)) = _
  rw [e, cutFlip_inr]

/-- A turn of the cut decomposition stays over one vertex. -/
theorem vert_cutProj_rot (x : CutDart M A Rm) :
    M.vert (cutProj M A j (h.cutMap.rot x)) = M.vert (cutProj M A j x) := by
  rcases x with d | b
  · rw [h.cutProj_rot_inl]
    exact ((M.vert_eq_iff _ _).2 ⟨1, by rw [zpow_one]; rfl⟩).symm
  · obtain ⟨c, rfl⟩ := ν.surjective b
    rw [h.rot_inr, cutProj_inl, cutProj_inr, Perm.inv_def, Equiv.symm_apply_apply]
    obtain ⟨n, hn, -⟩ := h.next c
    rw [hn, (M.vert_eq_iff _ _).2]
    exact ⟨(n + 1 : ℕ), by rw [zpow_natCast, Perm.iterate_eq_pow]⟩

/-- Darts at one vertex of the cut decomposition lie over one vertex. -/
theorem vert_cutProj_eq {x y : CutDart M A Rm} (e : h.cutMap.vert x = h.cutMap.vert y) :
    M.vert (cutProj M A j x) = M.vert (cutProj M A j y) := by
  obtain ⟨i, rfl⟩ := ((h.cutMap.vert_eq_iff x y).1 e).exists_nat_pow_eq
  clear e
  induction i with
  | zero => rfl
  | succ i ih => exact ih.trans (by rw [pow_succ', Perm.mul_apply, h.vert_cutProj_rot])

/-- The edge under an edge of the cut decomposition. -/
def cutEdge : Quotient (Perm.SameCycle.setoid h.cutFlip) → E :=
  Quotient.lift (fun x => M.edge (cutProj M A j x)) fun x y hxy => by
    rcases (h.cutMap.edge_eq_iff x y).1 (Quotient.sound hxy) with rfl | rfl
    · rfl
    · exact ((congrArg M.edge (h.cutProj_cutFlip x)).trans (M.edge_flip_eq _)).symm

@[simp]
theorem cutEdge_edge (x : CutDart M A Rm) :
    h.cutEdge (h.cutMap.edge x) = M.edge (cutProj M A j x) :=
  rfl

/-- The orientation from below. -/
def cutOrientation (o : Orientation M) : Orientation h.cutMap :=
  ⟨fun x => o.1 (cutProj M A j x), fun x =>
    (congrArg o.1 (h.cutProj_cutFlip x)).trans (o.2 _)⟩

@[simp]
theorem cutOrientation_apply (o : Orientation M) (x : CutDart M A Rm) :
    (h.cutOrientation o).1 x = o.1 (cutProj M A j x) :=
  rfl

/-- The first sides: those from below, and a chosen side of every root cell. -/
def cutBase (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    {b : {f : F // f ∈ A} ⊕ Quotient (Perm.SameCycle.setoid ν) → CutDart M A Rm //
      ∀ f, h.cutMap.face (b f) = f} :=
  ⟨Sum.map (fun f => ⟨base.1 f.1, (base.2 f.1).symm ▸ f.2⟩) Quotient.out, by
    rintro (f | q)
    · exact congrArg Sum.inl (Subtype.ext (base.2 f.1))
    · exact congrArg Sum.inr (Quotient.out_eq q)⟩

/-- **The walk of a kept cell.** -/
theorem map_walk_cutMap (d : {d : D // M.face d ∈ A}) :
    (walk h.cutMap (.inl d)).map (cutProj M A j) = walk M d.1 := by
  set s := (M.rot⁻¹ * M.flip : Perm D) with hs
  have hit : ∀ (n : ℕ), ∃ e, (cutStep M A ν)^[n] (.inl d) = .inl e ∧ e.1 = s^[n] d.1 := by
    intro n
    induction n with
    | zero => exact ⟨d, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨e, he, he'⟩ := ih
      exact ⟨_, by rw [Function.iterate_succ_apply', he, cutStep_inl],
        by rw [Function.iterate_succ_apply', ← he']⟩
  have hstep : ⇑(h.cutMap.rot⁻¹ * h.cutMap.flip) = ⇑(cutStep M A ν) := congrArg _ h.cutMap_next
  have hp : Function.minimalPeriod (⇑(h.cutMap.rot⁻¹ * h.cutMap.flip)) (Sum.inl d) =
      Function.minimalPeriod (⇑s) d.1 := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
    rw [hstep]
    obtain ⟨e, he, he'⟩ := hit n
    show (cutStep M A ν)^[n] (Sum.inl d) = Sum.inl d ↔ s^[n] d.1 = d.1
    rw [he, ← he', Sum.inl.injEq, Subtype.ext_iff]
  refine List.ext_getElem (by rw [List.length_map]; simp only [walk, List.length_iterate, hp, hs]) fun i h₁ h₂ => ?_
  obtain ⟨e, he, he'⟩ := hit i
  simp only [walk, List.getElem_map, List.getElem_iterate, hstep]
  rw [he, cutProj_inl, he', hs]

/-- The walk of a root cell. -/
theorem map_walk_root (b : Rm) :
    walk h.cutMap (.inr b) =
      (List.iterate ν b (Function.minimalPeriod ν b)).map Sum.inr := by
  have hit : ∀ n : ℕ, (cutStep M A ν)^[n] (.inr b) = .inr (ν^[n] b) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, cutStep_inr, Function.iterate_succ_apply']
  have hstep : ⇑(h.cutMap.rot⁻¹ * h.cutMap.flip) = ⇑(cutStep M A ν) := congrArg _ h.cutMap_next
  have hp : Function.minimalPeriod (⇑(h.cutMap.rot⁻¹ * h.cutMap.flip)) (Sum.inr b) =
      Function.minimalPeriod ν b := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
    rw [hstep]
    show (cutStep M A ν)^[n] (Sum.inr b) = Sum.inr b ↔ ν^[n] b = b
    rw [hit, Sum.inr.injEq]
  refine List.ext_getElem (by simp only [walk, List.length_iterate, List.length_map, hp]) fun i h₁ h₂ => ?_
  simp only [walk, List.getElem_map, List.getElem_iterate, hstep, hit]

end IsCutRim

end ShortProofs.TuraevViroExtended
