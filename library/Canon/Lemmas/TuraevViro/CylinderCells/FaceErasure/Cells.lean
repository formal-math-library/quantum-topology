/-
The 3-cells after a 2-cell is removed.
-/
import Canon.Lemmas.CombinatorialMap.Renaming
import Canon.Lemmas.StringNet.FaceSum
import Canon.Lemmas.StringNet.Planar.Disc
import Canon.Lemmas.TuraevViro.CylinderCells.FaceErasure.Basic

/-!
# The 3-cells after the removal of a 2-cell

The removal of a regular 2-cell of a combinatorial 3-manifold makes one 3-cell of the two 3-cells
next to it and keeps the others. The boundary of the new 3-cell is the connected sum of the
boundaries of the two.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.IsFaceErasure.cell`: the 3-cell that contains a given one.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsFaceErasure.cell_eq_iff`: the two 3-cells, and no others,
  become one.
* `TuraevViro.CombinatorialThreeManifold.IsFaceErasure.isFaceSum`: the boundary of the new 3-cell.
* `TuraevViro.CombinatorialThreeManifold.IsFaceErasure.isRenaming`: the boundaries of the others.
-/

/-- A function of the darts of a connected map that is kept by the steps around the faces and along
the edges is constant. -/
theorem CombinatorialMapB.HasGenus.apply_eq {D V E F β : Type*} [Finite D]
    {M : CombinatorialMapB D V E F} {g : ℕ} (hM : M.HasGenus g) {f : D → β}
    (hstep : ∀ x, f ((M.rot⁻¹ * M.flip) x) = f x) (hflip : ∀ x, f (M.flip x) = f x) (x y : D) :
    f x = f y := by
  obtain ⟨s, hs, rfl⟩ := hM.2.1 x y
  refine (CombinatorialMapB.apply_closure_eq (S := {M.rot, M.flip}) ?_ hs x).symm
  rintro g (rfl | rfl) d
  · obtain ⟨z, rfl⟩ := (M.rot⁻¹ * M.flip).surjective d
    have hz : M.rot ((M.rot⁻¹ * M.flip) z) = M.flip z := M.rot.apply_symm_apply _
    rw [hz, hflip, hstep]
  · exact hflip d

namespace TuraevViro.CombinatorialThreeManifold.IsFaceErasure

variable {M M' : CombinatorialThreeManifold} {ι : (Σ p, M'.Dart p) → Σ p, M.Dart p}
  {d : Σ p, M.Dart p} (h : M.IsFaceErasure M' ι d)
include h

/-- The sides of a 3-cell besides those of the removed 2-cell are kept. -/
theorem mem_range_of_faceOf_ne {x : Σ p, M.Dart p} (hx : x.1 = d.1)
    (hx' : M.toCellGluing.faceOf x ≠ M.toCellGluing.faceOf d) : x ∈ Set.range ι :=
  (h.mem_range_iff x).2 ⟨hx', fun e => h.fst_glue_ne ((congrArg Sigma.fst e).symm.trans hx)⟩

/-- The vertices of the 2-cell on the boundary of its 3-cell are different. -/
theorem injOn_vert : Set.InjOn (M.sphere d.1).vert
    {x | (M.sphere d.1).face x = (M.sphere d.1).face d.2} := by
  intro x hx y hy e
  have e' : M.toCellGluing.vertexOf ⟨d.1, x⟩ = M.toCellGluing.vertexOf ⟨d.1, y⟩ :=
    congrArg (fun v => Quot.mk _ (Sigma.mk d.1 v)) e
  have hx' := M.faceOf_mk_eq_iff.2 hx
  have hy' := M.faceOf_mk_eq_iff.2 hy
  exact eq_of_heq (Sigma.mk.inj (h.injOn_vertexOf hx' hy' e')).2

/-- The 2-cell does not meet itself along an edge of the boundary of its 3-cell. -/
theorem face_flip_ne {x : M.Dart d.1} (hx : (M.sphere d.1).face x = (M.sphere d.1).face d.2) :
    (M.sphere d.1).face ((M.sphere d.1).flip x) ≠ (M.sphere d.1).face d.2 := by
  intro e
  have hx' := h.flip_mem_range (h.notMem_range_iff.2 (.inl (M.faceOf_mk_eq_iff.2 hx)))
  exact ((h.mem_range_iff _).1 hx').1 (M.faceOf_mk_eq_iff.2 e)

/-- The sides of one 3-cell are behind the sides of one 3-cell. -/
theorem fst_retract_eq {x y : Σ p, M.Dart p} (hxy : x.1 = y.1) :
    (h.retract x).1 = (h.retract y).1 := by
  obtain ⟨p, x⟩ := x
  obtain ⟨q, y⟩ := y
  obtain rfl : p = q := hxy
  let r (z : M.Dart p) : M'.Cell := (h.retract ⟨p, z⟩).1
  have hflip (z : M.Dart p) : r ((M.sphere p).flip z) = r z :=
    (congrArg Sigma.fst (h.retract_flip ⟨p, z⟩) :)
  -- kept sides of one 2-cell
  have hface {z w : M.Dart p} (hz : (⟨p, z⟩ : Σ p, M.Dart p) ∈ Set.range ι)
      (e : (M.sphere p).face w = (M.sphere p).face z) : r w = r z := by
    have e' := M.faceOf_mk_eq_iff.2 e
    have hw : (⟨p, w⟩ : Σ p, M.Dart p) ∈ Set.range ι := by
      rwa [h.mem_range_iff, e', ← h.mem_range_iff]
    obtain ⟨z', hz'⟩ := hz
    obtain ⟨w', hw'⟩ := hw
    simp only [r, ← hz', ← hw', h.retract_apply]
    rw [← hz', ← hw', h.faceOf_apply_eq_iff] at e'
    exact (congrArg Sigma.fst e' :)
  by_cases hp : ∃ c, (⟨p, c⟩ : Σ p, M.Dart p) ∉ Set.range ι
  · obtain ⟨c, hc⟩ := hp
    replace h := h.of_notMem hc
    have hr {z : M.Dart p} (hz : (M.sphere p).face z ≠ (M.sphere p).face c) :
        (⟨p, z⟩ : Σ p, M.Dart p) ∈ Set.range ι :=
      h.mem_range_of_faceOf_ne rfl (mt M.faceOf_mk_eq_iff.1 hz)
    have hne (z : M.Dart p) : ∃ z', (M.sphere p).face z' ≠ (M.sphere p).face c ∧ r z' = r z := by
      by_cases hz : (M.sphere p).face z = (M.sphere p).face c
      · exact ⟨_, h.face_flip_ne hz, hflip z⟩
      · exact ⟨z, hz, rfl⟩
    obtain ⟨x', hx', hx⟩ := hne x
    obtain ⟨y', hy', hy⟩ := hne y
    refine hx.symm.trans (Eq.trans ?_ hy)
    refine (StringNet.mem_of_forall_ne h.injOn_vert (fun _ hz => h.face_flip_ne hz)
      (M.hasGenus_sphere p).2.1 (S := {f | ∀ z, (M.sphere p).face z = f → r z = r x'})
      (fun z hz hz' hzS w hw => ?_) (fun z hz => hface (hr hx') hz) hx' hy' y' rfl).symm
    exact (hface (hr hz') hw).trans ((hflip z).trans (hzS z rfl))
  · push Not at hp
    exact (M.hasGenus_sphere p).apply_eq (f := r)
      (fun z => hface (hp z) (((M.sphere p).face_eq_iff _ _).2 ⟨-1, by simp⟩)) hflip x y

/-- The 3-cell that contains a given 3-cell after the removal of the 2-cell. -/
noncomputable def cell (p : M.Cell) : M'.Cell :=
  (h.retract ⟨p, (M.hasGenus_sphere p).1.some⟩).1

theorem cell_fst (x : Σ p, M.Dart p) : h.cell x.1 = (h.retract x).1 :=
  h.fst_retract_eq rfl

theorem cell_fst_apply (x : Σ p, M'.Dart p) : h.cell (ι x).1 = x.1 := by
  rw [h.cell_fst, h.retract_apply]

theorem surjective_cell : Function.Surjective h.cell := fun r =>
  ⟨_, h.cell_fst_apply ⟨r, (M'.hasGenus_sphere r).1.some⟩⟩

/-- The two 3-cells next to the removed 2-cell become one. -/
theorem cell_glue : h.cell (M.glue d).1 = h.cell d.1 := by
  have hd : d ∉ Set.range ι := h.notMem_range_iff.2 (.inl rfl)
  rw [h.cell_fst, h.cell_fst, h.retract_glue_of_notMem hd]
  rfl

/-- The removed sides lie on the two 3-cells, and each is glued to one on the other 3-cell. -/
theorem fst_of_notMem {x : Σ p, M.Dart p} (hx : x ∉ Set.range ι) :
    x.1 = d.1 ∧ (M.glue x).1 = (M.glue d).1 ∨ x.1 = (M.glue d).1 ∧ (M.glue x).1 = d.1 := by
  have key {y z : Σ p, M.Dart p} (e : M.toCellGluing.faceOf y = M.toCellGluing.faceOf z) :
      y.1 = z.1 ∧ (M.glue y).1 = (M.glue z).1 :=
    ⟨(congrArg Sigma.fst e :), (congrArg Sigma.fst (M.faceOf_glue_congr e) :)⟩
  refine (h.notMem_range_iff.1 hx).imp key fun hx => ?_
  have e := key hx
  rwa [M.glue_glue] at e

open Classical in
/-- No other 3-cells become one. -/
theorem cell_eq_iff {a b : M.Cell} : h.cell a = h.cell b ↔
    a = b ∨ (a = d.1 ∧ b = (M.glue d).1) ∨ (a = (M.glue d).1 ∧ b = d.1) := by
  constructor
  · intro e
    let φ (a : M.Cell) : M.Cell := if a = (M.glue d).1 then d.1 else a
    have hφ {x : Σ p, M.Dart p} (hx : x ∉ Set.range ι) : φ x.1 = d.1 ∧ φ (M.glue x).1 = d.1 := by
      rcases h.fst_of_notMem hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [φ, h₁, h₂]
    have hflip (x : Σ p, M'.Dart p) : φ (ι (M'.toCellGluing.flip x)).1 = φ (ι x).1 := by
      by_cases hx : M.toCellGluing.flip (ι x) ∈ Set.range ι
      · rw [h.flip_apply x hx]
        rfl
      · rw [h.flip_apply_of_notMem x hx]
        exact (hφ hx).2.trans (hφ hx).1.symm
    have key {x y : Σ p, M'.Dart p} (hxy : x.1 = y.1) : φ (ι x).1 = φ (ι y).1 := by
      obtain ⟨r, x⟩ := x
      obtain ⟨s, y⟩ := y
      obtain rfl : r = s := hxy
      exact (M'.hasGenus_sphere r).apply_eq (f := fun x => φ (ι ⟨r, x⟩).1)
        (fun x => congrArg (fun x => φ x.1) (h.step_apply ⟨r, x⟩)) (fun x => hflip ⟨r, x⟩) x y
    have hφ' (a : M.Cell) : ∃ x : Σ p, M.Dart p, x.1 = a ∧ φ (ι (h.retract x)).1 = φ a := by
      obtain ⟨x⟩ := (M.hasGenus_sphere a).1
      refine ⟨⟨a, x⟩, rfl, ?_⟩
      by_cases hx : (⟨a, x⟩ : Σ p, M.Dart p) ∈ Set.range ι
      · obtain ⟨y, hy⟩ := hx
        rw [← hy, h.retract_apply, hy]
      · rw [h.apply_retract hx]
        exact (hφ hx).2.trans (hφ hx).1.symm
    obtain ⟨x, rfl, hx⟩ := hφ' a
    obtain ⟨y, rfl, hy⟩ := hφ' b
    rw [h.cell_fst, h.cell_fst] at e
    have e' := hx.symm.trans ((key e).trans hy)
    simp only [φ] at e'
    split_ifs at e' with h₁ h₂ h₂
    · exact .inl (h₁.trans h₂.symm)
    · exact .inr (.inr ⟨h₁, e'.symm⟩)
    · exact .inr (.inl ⟨e', h₂⟩)
    · exact .inl e'
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [rfl, h.cell_glue.symm, h.cell_glue]

theorem apply_retract_of_mem {x : Σ p, M.Dart p} (hx : x ∈ Set.range ι) : ι (h.retract x) = x := by
  obtain ⟨x, rfl⟩ := hx
  rw [h.retract_apply]

/-- The sides of a 3-cell as sides of the 3-cell that contains it. -/
theorem exists_retract_eq {p : M.Cell} {r : M'.Cell} (hr : h.cell p = r) :
    ∃ κ : M.Dart p → M'.Dart r, ∀ x, h.retract ⟨p, x⟩ = ⟨r, κ x⟩ := by
  have hx (x : M.Dart p) : ∃ y, h.retract ⟨p, x⟩ = ⟨r, y⟩ := by
    rw [← hr, h.cell_fst ⟨p, x⟩]
    exact ⟨_, rfl⟩
  choose κ hκ using hx
  exact ⟨κ, hκ⟩

variable {r : M'.Cell}

/-- **The boundary of the new 3-cell** is the connected sum of the boundaries of the two 3-cells
along the removed 2-cell. -/
theorem isFaceSum (b : M.FirstSides) (hr : h.cell d.1 = r) {κ₁ : M.Dart d.1 → M'.Dart r}
    {κ₂ : M.Dart (M.glue d).1 → M'.Dart r} (hκ₁ : ∀ x, h.retract ⟨d.1, x⟩ = ⟨r, κ₁ x⟩)
    (hκ₂ : ∀ x, h.retract ⟨(M.glue d).1, x⟩ = ⟨r, κ₂ x⟩) :
    (M.sphere d.1).IsFaceSum (M.sphere (M.glue d).1) (M'.sphere r) κ₁ κ₂
      (M.firstSide b (M.toCellGluing.faceOf d)).2
      (M.firstSide b (M.toCellGluing.faceOf (M.glue d))).2 := by
  have hi := sigma_mk_injective (β := M'.Dart) (i := r)
  have hb (x : Σ p, M.Dart p) : (M.sphere x.1).face (M.firstSide b (M.toCellGluing.faceOf x)).2 =
      (M.sphere x.1).face x.2 := (b.1 x.1).2 _
  have hr₁ {x : M.Dart d.1} : (M.sphere d.1).face x ≠
      (M.sphere d.1).face (M.firstSide b (M.toCellGluing.faceOf d)).2 ↔
      (⟨d.1, x⟩ : Σ p, M.Dart p) ∈ Set.range ι := by
    rw [hb, Ne, ← M.faceOf_mk_eq_iff]
    exact ⟨h.mem_range_of_faceOf_ne rfl, fun hx => ((h.mem_range_iff _).1 hx).1⟩
  have hr₂ {x : M.Dart (M.glue d).1} : (M.sphere (M.glue d).1).face x ≠
      (M.sphere (M.glue d).1).face (M.firstSide b (M.toCellGluing.faceOf (M.glue d))).2 ↔
      (⟨(M.glue d).1, x⟩ : Σ p, M.Dart p) ∈ Set.range ι := by
    rw [hb, Ne, ← M.faceOf_mk_eq_iff]
    exact ⟨h.symm.mem_range_of_faceOf_ne rfl, fun hx => ((h.mem_range_iff _).1 hx).2⟩
  let j : M.Dart d.1 ⊕ M.Dart (M.glue d).1 → Σ p, M.Dart p := Sum.elim (Sigma.mk _) (Sigma.mk _)
  have hj (x) : h.retract (j x) = ⟨_, Sum.elim κ₁ κ₂ x⟩ := x.rec hκ₁ hκ₂
  have hjr (x) : Sum.elim (fun x => (M.sphere d.1).face x ≠
        (M.sphere d.1).face (M.firstSide b (M.toCellGluing.faceOf d)).2)
      (fun x => (M.sphere (M.glue d).1).face x ≠
        (M.sphere (M.glue d).1).face (M.firstSide b (M.toCellGluing.faceOf (M.glue d))).2) x ↔
      j x ∈ Set.range ι := x.rec (fun _ => hr₁) fun _ => hr₂
  refine ⟨fun x => hi ?_, fun x => hi ?_, fun x hx => hi ?_, fun x hx => hi ?_,
    ⟨fun _ _ => Set.mem_univ _, fun x hx y hy e => ?_, fun y _ => ?_⟩, hi.list_map ?_⟩
  · rw [← hκ₁]
    exact (h.retract_flip ⟨_, x⟩).trans (by rw [hκ₁]; rfl)
  · rw [← hκ₂]
    exact (h.retract_flip ⟨_, x⟩).trans (by rw [hκ₂]; rfl)
  · rw [← hκ₁]
    exact (h.retract_step (hr₁.1 hx)).trans (by rw [hκ₁]; rfl)
  · rw [← hκ₂]
    exact (h.retract_step (hr₂.1 hx)).trans (by rw [hκ₂]; rfl)
  · have hxy : j x = j y := by
      rw [← h.apply_retract_of_mem ((hjr x).1 hx), ← h.apply_retract_of_mem ((hjr y).1 hy), hj, hj,
        e]
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (sigma_mk_injective hxy)
    · exact absurd (congrArg Sigma.fst hxy).symm h.fst_glue_ne
    · exact absurd (congrArg Sigma.fst hxy) h.fst_glue_ne
    · exact congrArg Sum.inr (sigma_mk_injective hxy)
  · obtain ⟨x, hx⟩ : ∃ x, j x = ι ⟨_, y⟩ := by
      have hy := (h.cell_fst_apply ⟨_, y⟩).trans hr.symm
      generalize ι ⟨_, y⟩ = z at hy
      obtain ⟨p, z⟩ := z
      rcases h.cell_eq_iff.1 hy with e | ⟨-, e⟩ | ⟨e, -⟩
      · obtain rfl : p = d.1 := e
        exact ⟨.inl z, rfl⟩
      · exact absurd e.symm h.fst_glue_ne
      · obtain rfl : p = (M.glue d).1 := e
        exact ⟨.inr z, rfl⟩
    refine ⟨x, (hjr x).2 ⟨_, hx.symm⟩, hi ?_⟩
    rw [← hj, hx, h.retract_apply]
  · have h₁ : M.sides b (M.toCellGluing.faceOf (M.glue d)) =
        (M.sides b (M.toCellGluing.faceOf d)).reverse.map M.glue := by
      rw [← M.partner_faceOf b]
      refine M.sides_partner b ?_
      rw [M.partner_faceOf]
      exact M.faceOf_glue_ne d h.isInterior
    have h₂ := M.sides_eq_map_walk b (M.toCellGluing.faceOf d)
    have h₃ := M.sides_eq_map_walk b (M.toCellGluing.faceOf (M.glue d))
    have e₁ : ((StringNet.walk (M.sphere d.1) (M.firstSide b (M.toCellGluing.faceOf d)).2).map
        κ₁).map (Sigma.mk r) = (M.sides b (M.toCellGluing.faceOf d)).map h.retract := by
      rw [h₂, List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => (hκ₁ x).symm
    have e₂ : (((StringNet.walk (M.sphere (M.glue d).1)
        (M.firstSide b (M.toCellGluing.faceOf (M.glue d))).2).reverse.map
          (M.sphere (M.glue d).1).flip).map κ₂).map (Sigma.mk r) =
        (M.sides b (M.toCellGluing.faceOf (M.glue d))).reverse.map
          fun x => M'.toCellGluing.flip (h.retract x) := by
      rw [h₃, ← List.map_reverse, List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun x _ => (hκ₂ _).symm.trans (h.retract_flip ⟨_, x⟩)
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    rw [h₁, ← List.map_reverse, List.reverse_reverse, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have hx' : x ∉ Set.range ι := h.notMem_range_iff.2 (.inl (M.faceOf_of_mem_sides b hx))
    rw [Function.comp_apply, h.retract_glue_of_notMem hx', M'.flip_flip']

/-- The boundaries of the other 3-cells are kept. -/
theorem isRenaming {p : M.Cell} (hp : p ≠ d.1) (hp' : p ≠ (M.glue d).1) (hr : h.cell p = r)
    {κ : M.Dart p → M'.Dart r} (hκ : ∀ x, h.retract ⟨p, x⟩ = ⟨r, κ x⟩) :
    (M'.sphere r).IsRenaming (M.sphere p) κ := by
  have hi := sigma_mk_injective (β := M'.Dart) (i := r)
  have hk (x : M.Dart p) : (⟨p, x⟩ : Σ p, M.Dart p) ∈ Set.range ι :=
    (h.mem_range_iff _).2 ⟨fun e => hp (congrArg Sigma.fst e), fun e => hp' (congrArg Sigma.fst e)⟩
  have hflip (x : M.Dart p) : κ ((M.sphere p).flip x) = (M'.sphere r).flip (κ x) := hi <| by
    rw [← hκ]
    exact (h.retract_flip ⟨p, x⟩).trans (by rw [hκ]; rfl)
  have hstep (x : M.Dart p) : κ (((M.sphere p).rot⁻¹ * (M.sphere p).flip) x) =
      ((M'.sphere r).rot⁻¹ * (M'.sphere r).flip) (κ x) := hi <| by
    rw [← hκ]
    exact (h.retract_step (hk x)).trans (by rw [hκ]; rfl)
  refine ⟨⟨fun x y e => ?_, fun y => ?_⟩, hflip, fun x =>
    CombinatorialMapB.IsFaceSum.rot_of_step hflip fun y _ => hstep y⟩
  · have e' := (hκ x).trans ((congrArg (Sigma.mk r) e).trans (hκ y).symm)
    have e'' := congrArg ι e'
    rw [h.apply_retract_of_mem (hk x), h.apply_retract_of_mem (hk y)] at e''
    exact sigma_mk_injective e''
  · have hy := (h.cell_fst_apply ⟨r, y⟩).trans hr.symm
    have hy' := h.retract_apply ⟨r, y⟩
    generalize ι ⟨r, y⟩ = z at hy hy'
    obtain ⟨q, z⟩ := z
    obtain rfl : q = p := (h.cell_eq_iff.1 hy).resolve_right
      fun e => e.elim (fun e => hp' e.2) fun e => hp e.2
    exact ⟨z, hi ((hκ z).symm.trans hy')⟩

end TuraevViro.CombinatorialThreeManifold.IsFaceErasure
