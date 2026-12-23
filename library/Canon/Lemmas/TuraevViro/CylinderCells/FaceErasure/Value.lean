/-
The invariant of a labelled combinatorial 3-manifold after a 2-cell is removed.
-/
import Canon.Lemmas.StringNet.Planar.SphereCut
import Canon.Lemmas.StringNet.SphereRenaming
import Canon.Lemmas.TuraevViro.CylinderCells.FaceErasure.Cells
import Canon.Lemmas.TuraevViro.CylinderCells.InteriorTransfer

/-!
# The labelled invariant after the removal of a 2-cell

The removal of a regular 2-cell between two 3-cells does not change the vector of a labelled
combinatorial 3-manifold: the graph on the boundary of the new 3-cell is cut along the rim of the
removed 2-cell.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsFaceErasure.sum_prod_cellValue`: the values of the
  graphs on the boundaries of the 3-cells.
* `TuraevViro.CombinatorialThreeManifold.IsFaceErasure.dualDistrib_labelledInvariant`: the pairings
  of the two vectors agree.
-/

universe w v u

/-- Isomorphic maps have isomorphic mirror images. -/
theorem CombinatorialMapB.IsRenaming.mirror {D V E F : Type u} {D' V' E' F' : Type v} [Finite D]
    [Finite D'] {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
    (h : M.IsRenaming M' ι) : M.mirror.IsRenaming M'.mirror ι :=
  ⟨h.bijective, h.flip_apply, fun x => by
    change ι (M'.rot⁻¹ x) = M.rot⁻¹ (ι x)
    rw [Equiv.Perm.eq_inv_iff_eq, ← h.rot_apply]
    exact congrArg ι (M'.rot.apply_symm_apply x)⟩

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct

/-- The value of the graph dual to the boundary of a 3-cell, with colours in the 2-cells. -/
noncomputable abbrev cellValue (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    {M : CombinatorialThreeManifold} {o : M.EdgeOrientation} {b : M.FirstSides}
    {X : M.toCellGluing.MEdge → C} (χ : ∀ i, M.outerColours o b X i) (p : M.Cell) : k :=
  graphEvaluation k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
    (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
    (M.cellLabel X p) fun f => χ ⟨p, f⟩

/-- The letters of a 2-cell are read along its sides. -/
theorem faceLetters_eq_map_sides (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) {C : Type u} (X : M.toCellGluing.MEdge → C) (i : Σ p, M.Face p) :
    faceLetters (M.sphere i.1) (o.onCell i.1) (M.cellLabel X i.1) (b.1 i.1).1 i.2 =
      (M.sides b i).map fun d => (o.1 d, X (M.toCellGluing.edgeOf d)) := by
  rw [M.sides_eq_map_walk, List.map_map]
  rfl

namespace IsFaceErasure

variable {M M' : CombinatorialThreeManifold} {ι : (Σ p, M'.Dart p) → Σ p, M.Dart p}
  {d : Σ p, M.Dart p} (h : M.IsFaceErasure M' ι d)

section Retract

include h

/-- A side runs along the same edge as the side behind it. -/
theorem edgeOf_apply_retract (x : Σ p, M.Dart p) :
    M.toCellGluing.edgeOf (ι (h.retract x)) = M.toCellGluing.edgeOf x := by
  by_cases hx : x ∈ Set.range ι
  · rw [h.apply_retract_of_mem hx]
  · rw [h.apply_retract hx, M.edgeOf_flip, M.edgeOf_glue (h.isInterior_of_notMem hx)]

/-- A side runs in the same direction as the side behind it. -/
theorem orientation_apply_retract (o : M.EdgeOrientation) (x : Σ p, M.Dart p) :
    o.1 (ι (h.retract x)) = o.1 x := by
  by_cases hx : x ∈ Set.range ι
  · rw [h.apply_retract_of_mem hx]
  · rw [h.apply_retract hx, o.2.1, o.2.2 x (h.isInterior_of_notMem hx), Bool.not_not]

/-- The first side of a kept 2-cell. -/
theorem retract_firstSide {b : M.FirstSides} {b' : M'.FirstSides}
    (hb : ∀ x, ι (M'.firstSide b' (M'.toCellGluing.faceOf x)) =
      M.firstSide b (M.toCellGluing.faceOf (ι x))) {x : Σ p, M.Dart p} (hx : x ∈ Set.range ι) :
    h.retract (M.firstSide b (M.toCellGluing.faceOf x)) =
      M'.firstSide b' (M'.toCellGluing.faceOf (h.retract x)) := by
  obtain ⟨x, rfl⟩ := hx
  rw [← hb, h.retract_apply, h.retract_apply]

/-- The sides of a kept 2-cell. -/
theorem map_sides {b : M.FirstSides} {b' : M'.FirstSides} {i : Σ p, M'.Face p} {j : Σ p, M.Face p}
    (hb : ι (M'.firstSide b' i) = M.firstSide b j) : (M'.sides b' i).map ι = M.sides b j := by
  have hs : Function.Semiconj ι M'.toCellGluing.step M.toCellGluing.step := h.step_apply
  have hp : Function.minimalPeriod M'.toCellGluing.step (M'.firstSide b' i) =
      Function.minimalPeriod M.toCellGluing.step (M.firstSide b j) :=
    Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.IsPeriodicPt, Function.IsFixedPt,
        ← hb, ← (hs.iterate_right n).eq, h.injective.eq_iff]
  rw [sides, sides, hp, ← List.range_map_iterate, ← List.range_map_iterate, List.map_map, ← hb]
  exact List.map_congr_left fun n _ => (hs.iterate_right n).eq _

end Retract

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {o : M.EdgeOrientation} {b : M.FirstSides} {o' : M'.EdgeOrientation} {b' : M'.FirstSides}
  (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hb : ∀ x, ι (M'.firstSide b' (M'.toCellGluing.faceOf x)) =
    M.firstSide b (M.toCellGluing.faceOf (ι x)))
  {X : M.toCellGluing.MEdge → C} {X' : M'.toCellGluing.MEdge → C}
  (hX : ∀ x, X' (M'.toCellGluing.edgeOf x) = X (M.toCellGluing.edgeOf (ι x)))
include h ho hb hX

/-- The graphs on the boundaries of the other 3-cells are kept. -/
theorem cellValue_cell {p : M.Cell} (hp : p ≠ d.1) (hp' : p ≠ (M.glue d).1)
    {χ : ∀ i, M.outerColours o b X i} {χ' : ∀ i, M'.outerColours o' b' X' i}
    (hχ : ∀ x, HEq (χ (M.toCellGluing.faceOf (ι x))) (χ' (M'.toCellGluing.faceOf x))) :
    cellValue k χ p = cellValue k χ' (h.cell p) := by
  obtain ⟨κ, hκ⟩ := h.exists_retract_eq (p := p) rfl
  have hren := h.isRenaming hp hp' rfl hκ
  have hk (x : M.Dart p) : (⟨p, x⟩ : Σ p, M.Dart p) ∈ Set.range ι :=
    (h.mem_range_iff _).2 ⟨fun e => hp (congrArg Sigma.fst e), fun e => hp' (congrArg Sigma.fst e)⟩
  have hf (f : M.Face p) : (M.sphere p).face ((b.1 p).1 f) = f := (b.1 p).2 f
  have hm (f : M.Face p) : (M'.sphere (h.cell p)).mirror.face
      (κ ((mirrorBase (M.sphere p) (b.1 p)).1 f)) = (M'.sphere _).face (κ ((b.1 p).1 f)) := by
    change (M'.sphere _).mirror.face (κ ((M.sphere p).rot _)) = _
    rw [hren.rot_apply, CombinatorialMapB.face_mirror_rot]
  refine graphEvaluation_renaming k _ _ hren.mirror (fun x => ?_) (fun f => ?_) (fun x => ?_)
    fun f => ?_
  · change o.1 ⟨p, x⟩ = o'.1 ⟨_, κ x⟩
    rw [← hκ, ho, h.orientation_apply_retract]
  · rw [hm]
    refine Eq.trans ?_ (hren.rot_apply _).symm
    refine congrArg (M'.sphere (h.cell p)).rot (sigma_mk_injective (β := M'.Dart) ?_)
    have h₁ := h.retract_firstSide hb (hk ((b.1 p).1 f))
    have h₂ : M.firstSide b (M.toCellGluing.faceOf ⟨p, (b.1 p).1 f⟩) = ⟨p, (b.1 p).1 f⟩ :=
      congrArg (fun f => (⟨p, (b.1 p).1 f⟩ : Σ p, M.Dart p)) (hf f)
    rw [h₂, hκ] at h₁
    exact h₁.symm
  · change X (M.toCellGluing.edgeOf ⟨p, x⟩) = X' (M'.toCellGluing.edgeOf ⟨_, κ x⟩)
    rw [← hκ, hX, h.edgeOf_apply_retract]
  · have h₁ := hχ (h.retract ⟨p, (b.1 p).1 f⟩)
    have h₂ : M.toCellGluing.faceOf ⟨p, (b.1 p).1 f⟩ = ⟨p, f⟩ := congrArg (Sigma.mk p) (hf f)
    rw [h.apply_retract_of_mem (hk _), h₂, hκ] at h₁
    rw [hm]
    exact h₁

/-- **The graph on the boundary of the new 3-cell** is cut along the rim of the removed 2-cell. -/
theorem sum_cellValue_mul {n : ℕ} {χ : Fin n → ∀ i, M.outerColours o b X i}
    {χ' : ∀ i, M'.outerColours o' b' X' i}
    (hχ : ∀ a x, HEq (χ a (M.toCellGluing.faceOf (ι x))) (χ' (M'.toCellGluing.faceOf x)))
    (hsum : ∀ (u : M.faceColours o b X (M.toCellGluing.faceOf d))
      (v : M.faceColours o b X (M.toCellGluing.faceOf (M.glue d)))
      (z : M.outerColours o b X (M.toCellGluing.faceOf d)), HEq z v →
        M.coFaceColours k o b X _ _ z u = ∑ a,
          M.coFaceColours k o b X _ _ (χ a (M.toCellGluing.faceOf d)) u *
            M.coFaceColours k o b X _ _ (χ a (M.toCellGluing.faceOf (M.glue d))) v) :
    ∑ a, cellValue k (χ a) d.1 * cellValue k (χ a) (M.glue d).1 =
      cellValue k χ' (h.cell d.1) := by
  obtain ⟨κ₁, hκ₁⟩ := h.exists_retract_eq (p := d.1) rfl
  obtain ⟨κ₂, hκ₂⟩ := h.exists_retract_eq h.cell_glue
  have hf₁ : (M.sphere d.1).face (M.firstSide b (M.toCellGluing.faceOf d)).2 =
      (M.sphere d.1).face d.2 := (b.1 d.1).2 _
  have hf₂ : (M.sphere (M.glue d).1).face (M.firstSide b (M.toCellGluing.faceOf (M.glue d))).2 =
      (M.sphere (M.glue d).1).face (M.glue d).2 := (b.1 (M.glue d).1).2 _
  have hk₁ {x : M.Dart d.1} (hx : (M.sphere d.1).face x ≠
      (M.sphere d.1).face (M.firstSide b (M.toCellGluing.faceOf d)).2) :
      (⟨d.1, x⟩ : Σ p, M.Dart p) ∈ Set.range ι :=
    h.mem_range_of_faceOf_ne rfl (mt M.faceOf_mk_eq_iff.1 (hx.trans_eq hf₁))
  have hk₂ {x : M.Dart (M.glue d).1} (hx : (M.sphere (M.glue d).1).face x ≠
      (M.sphere (M.glue d).1).face (M.firstSide b (M.toCellGluing.faceOf (M.glue d))).2) :
      (⟨(M.glue d).1, x⟩ : Σ p, M.Dart p) ∈ Set.range ι :=
    h.symm.mem_range_of_faceOf_ne rfl (mt M.faceOf_mk_eq_iff.1 (hx.trans_eq hf₂))
  have ho' {x : Σ p, M.Dart p} {y : Σ p, M'.Dart p} (e : h.retract x = y) : o.1 x = o'.1 y := by
    rw [← e, ho, h.orientation_apply_retract]
  have hX' {x : Σ p, M.Dart p} {y : Σ p, M'.Dart p} (e : h.retract x = y) :
      X (M.toCellGluing.edgeOf x) = X' (M'.toCellGluing.edgeOf y) := by
    rw [← e, hX, h.edgeOf_apply_retract]
  have h₁ := h.isFaceSum b rfl hκ₁ hκ₂
  have hb₁ : (b.1 d.1).1 ((M.sphere d.1).face (M.firstSide b (M.toCellGluing.faceOf d)).2) =
      (M.firstSide b (M.toCellGluing.faceOf d)).2 := congrArg (b.1 d.1).1 hf₁
  have hb₂ : (b.1 (M.glue d).1).1 ((M.sphere (M.glue d).1).face
      (M.firstSide b (M.toCellGluing.faceOf (M.glue d))).2) =
        (M.firstSide b (M.toCellGluing.faceOf (M.glue d))).2 := congrArg (b.1 _).1 hf₂
  have hbase {p : M.Cell} {κ : M.Dart p → M'.Dart (h.cell d.1)}
      (hκ : ∀ x, h.retract ⟨p, x⟩ = ⟨_, κ x⟩) {x : M.Dart p}
      (hx : (⟨p, x⟩ : Σ p, M.Dart p) ∈ Set.range ι) :
      (b'.1 (h.cell d.1)).1 ((M'.sphere (h.cell d.1)).face (κ x)) =
        κ ((b.1 p).1 ((M.sphere p).face x)) := by
    have h₂ := h.retract_firstSide hb hx
    rw [hκ] at h₂
    exact sigma_mk_injective (h₂.symm.trans (hκ _))
  have hcol {p : M.Cell} {κ : M.Dart p → M'.Dart (h.cell d.1)}
      (hκ : ∀ x, h.retract ⟨p, x⟩ = ⟨_, κ x⟩) {x : M.Dart p}
      (hx : (⟨p, x⟩ : Σ p, M.Dart p) ∈ Set.range ι) (a : Fin n) :
      HEq (χ a ⟨p, (M.sphere p).face x⟩) (χ' ⟨_, (M'.sphere (h.cell d.1)).face (κ x)⟩) := by
    have h₂ := hχ a (h.retract ⟨p, x⟩)
    rw [h.apply_retract_of_mem hx, hκ] at h₂
    exact h₂
  have key (f) (hf : f = (M.sphere d.1).face d.2) (g)
      (hg : g = (M.sphere (M.glue d).1).face (M.glue d).2) (u : M.faceColours o b X ⟨d.1, f⟩)
      (v : M.faceColours o b X ⟨(M.glue d).1, g⟩) (z : M.outerColours o b X ⟨d.1, f⟩)
      (hz : HEq z v) : M.coFaceColours k o b X _ _ z u = ∑ a,
        M.coFaceColours k o b X _ _ (χ a ⟨d.1, f⟩) u *
          M.coFaceColours k o b X _ _ (χ a ⟨(M.glue d).1, g⟩) v := by
    subst hf hg
    exact hsum u v z hz
  exact sum_graphEvaluation_mul k h₁ (M.hasGenus_sphere _) (M.hasGenus_sphere _)
    (M'.hasGenus_sphere _) (o₁ := o.onCell _) (o₂ := o.onCell _) (o := o'.onCell _)
    (fun x => ho' (hκ₁ x)) (fun x => ho' (hκ₂ x)) (X₁ := M.cellLabel X _) (X₂ := M.cellLabel X _)
    (X := M'.cellLabel X' _) (fun x => hX' (hκ₁ x)) (fun x => hX' (hκ₂ x)) (base₁ := b.1 _)
    (base₂ := b.1 _) (base := b'.1 _) hb₁ hb₂ (fun x hx => hbase hκ₁ (hk₁ hx))
    (fun x hx => hbase hκ₂ (hk₂ hx)) (by rw [hf₂]; exact h.symm.injOn_vert)
    (fun x hx => by rw [hf₂] at hx ⊢; exact h.symm.face_flip_ne hx) (fun f => χ' ⟨_, f⟩)
    (fun a f => χ a ⟨_, f⟩) (fun a f => χ a ⟨_, f⟩) (fun a x hx => hcol hκ₁ (hk₁ hx) a)
    (fun a x hx => hcol hκ₂ (hk₂ hx) a) (key _ hf₁ _ hf₂)

/-- **The graphs on the boundaries of all 3-cells**, summed over dual bases of the colours of the
removed 2-cell. -/
theorem sum_prod_cellValue [Fintype M.Cell] [Fintype M'.Cell] {n : ℕ}
    {χ : Fin n → ∀ i, M.outerColours o b X i} {χ' : ∀ i, M'.outerColours o' b' X' i}
    (hχ : ∀ a x, HEq (χ a (M.toCellGluing.faceOf (ι x))) (χ' (M'.toCellGluing.faceOf x)))
    (hsum : ∀ (u : M.faceColours o b X (M.toCellGluing.faceOf d))
      (v : M.faceColours o b X (M.toCellGluing.faceOf (M.glue d)))
      (z : M.outerColours o b X (M.toCellGluing.faceOf d)), HEq z v →
        M.coFaceColours k o b X _ _ z u = ∑ a,
          M.coFaceColours k o b X _ _ (χ a (M.toCellGluing.faceOf d)) u *
            M.coFaceColours k o b X _ _ (χ a (M.toCellGluing.faceOf (M.glue d))) v) :
    ∑ a, ∏ p, cellValue k (χ a) p = ∏ r, cellValue k χ' r := by
  classical
  have hq : (M.glue d).1 ∈ Finset.univ.erase d.1 :=
    Finset.mem_erase.2 ⟨h.fst_glue_ne, Finset.mem_univ _⟩
  have hmem {p : M.Cell} (hp : p ∈ (Finset.univ.erase d.1).erase (M.glue d).1) :
      p ≠ d.1 ∧ p ≠ (M.glue d).1 := by
    simpa [and_comm] using hp
  have hrest (a : Fin n) : ∏ p ∈ (Finset.univ.erase d.1).erase (M.glue d).1, cellValue k (χ a) p =
      ∏ r ∈ Finset.univ.erase (h.cell d.1), cellValue k χ' r := by
    refine Finset.prod_nbij h.cell (fun p hp => ?_) (fun p hp q hq e => ?_) (fun r hr => ?_)
      fun p hp => h.cellValue_cell k ho hb hX (hmem hp).1 (hmem hp).2 (hχ a)
    · refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩
      rcases h.cell_eq_iff.1 e with e | ⟨e, -⟩ | ⟨e, -⟩
      exacts [(hmem hp).1 e, (hmem hp).1 e, (hmem hp).2 e]
    · rcases h.cell_eq_iff.1 e with e | ⟨e, -⟩ | ⟨e, -⟩
      exacts [e, absurd e (hmem hp).1, absurd e (hmem hp).2]
    · obtain ⟨p, rfl⟩ := h.surjective_cell r
      have hr := (Finset.mem_erase.1 hr).1
      refine ⟨p, ?_, rfl⟩
      simp only [Finset.coe_erase, Finset.coe_univ]
      exact ⟨⟨Set.mem_univ _, fun e => hr (congrArg h.cell e)⟩,
        fun e => hr ((congrArg h.cell e).trans h.cell_glue)⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (h.cell d.1)),
    ← h.sum_cellValue_mul k ho hb hX hχ hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hrest a, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d.1), ← Finset.mul_prod_erase _ _ hq,
    mul_assoc]

/-- **The removal of a 2-cell does not change the vector of a labelled manifold.** -/
theorem dualDistrib_labelledInvariant {ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1}
    {ψ' : ∀ t : M'.BoundaryFace, M'.outerColours o' b' X' t.1}
    (hψ : ∀ (t : M.BoundaryFace) (t' : M'.BoundaryFace) (x : Σ p, M'.Dart p),
      M.toCellGluing.faceOf (ι x) = t.1 → M'.toCellGluing.faceOf x = t'.1 → HEq (ψ t) (ψ' t')) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M'.BoundaryFace, M'.coFaceColours k o' b' X' t.1.1 t.1.2 (ψ' t))
        (M'.labelledInvariant k o' b' X') := by
  classical
  have := Fintype.ofFinite M.Cell
  have := Fintype.ofFinite M'.Cell
  have cast_heq : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  obtain ⟨S⟩ := M.nonempty_sideChoice b
  -- the side of the removed 2-cell that comes first
  obtain ⟨d', hd', hdS⟩ : ∃ d' ∉ Set.range ι, M.toCellGluing.faceOf d' ∈ S.chosen := by
    by_cases hS : M.toCellGluing.faceOf d ∈ S.chosen
    · exact ⟨d, h.notMem_range_iff.2 (.inl rfl), hS⟩
    · refine ⟨M.glue d, h.notMem_range_iff.2 (.inr rfl), ?_⟩
      rw [S.mem_iff _ (by rw [M.partner_faceOf]; exact M.faceOf_glue_ne d h.isInterior),
        not_not, M.partner_faceOf] at hS
      exact hS
  replace h := h.of_notMem hd'
  clear hd'
  obtain ⟨σ, hinj, hσ, hrange⟩ := h.exists_face
  have hpart (i : Σ p, M'.Face p) : σ (M'.partner b' i) = M.partner b (σ i) := by
    rw [← M'.faceOf_firstSide b' i, M'.partner_faceOf, hσ, hσ, M.partner_faceOf, h.glue_apply]
  let S' : M'.SideChoice b' := ⟨σ ⁻¹' S.chosen,
    fun i hi e => S.partner_ne _ hi (by rw [← hpart, e]), fun i hi => by
      change σ i ∈ S.chosen ↔ σ (M'.partner b' i) ∉ S.chosen
      rw [hpart]
      exact S.mem_iff _ fun e => hi (hinj ((hpart i).trans e))⟩
  let e : Option S'.chosen ≃ S.chosen := Equiv.ofBijective
    (fun t => t.elim ⟨_, hdS⟩ fun s => ⟨σ s.1, s.2⟩) ⟨fun s t hst => by
      rcases s with _ | s <;> rcases t with _ | t
      · rfl
      · exact absurd (congrArg Subtype.val hst).symm ((hrange _).1 ⟨t.1, rfl⟩).1
      · exact absurd (congrArg Subtype.val hst) ((hrange _).1 ⟨s.1, rfl⟩).1
      · exact congrArg some (Subtype.ext (hinj (congrArg Subtype.val hst))), fun s => by
      by_cases hs : s.1 = M.toCellGluing.faceOf d'
      · exact ⟨none, Subtype.ext hs.symm⟩
      · obtain ⟨j, hj⟩ := (hrange s.1).2 ⟨hs, fun e => (S.mem_iff _ (S.partner_ne _ hdS)).1 hdS
          (by rw [M.partner_faceOf, ← e]; exact s.2)⟩
        exact ⟨some ⟨j, (congrArg (· ∈ S.chosen) hj).mpr s.2⟩, Subtype.ext hj⟩⟩
  have := Fintype.ofFinite S.chosen
  have := Fintype.ofFinite S'.chosen
  choose n x y hxy using fun s : S.chosen => M.exists_copairing o b X k (S.partner_ne s.1 s.2)
  have hlet {i : Σ p, M'.Face p} {j : Σ p, M.Face p} (hj : σ i = j) :
      faceLetters (M'.sphere i.1) (o'.onCell i.1) (M'.cellLabel X' i.1) (b'.1 i.1).1 i.2 =
        faceLetters (M.sphere j.1) (o.onCell j.1) (M.cellLabel X j.1) (b.1 j.1).1 j.2 := by
    obtain rfl : M.toCellGluing.faceOf (ι (M'.firstSide b' i)) = j := by
      rw [← hσ, M'.faceOf_firstSide, hj]
    have h₁ := hb (M'.firstSide b' i)
    rw [M'.faceOf_firstSide] at h₁
    rw [M'.faceLetters_eq_map_sides, M.faceLetters_eq_map_sides, ← h.map_sides h₁, List.map_map]
    exact List.map_congr_left fun d _ => Prod.ext (ho d) (hX d)
  have hw {i : Σ p, M'.Face p} {j : Σ p, M.Face p} (hj : σ i = j) :
      boundaryWord (M.sphere j.1).mirror (mirrorOrientation (M.sphere j.1) (o.onCell j.1))
          (mirrorBase (M.sphere j.1) (b.1 j.1)).1 (M.cellLabel X j.1) j.2 =
        boundaryWord (M'.sphere i.1).mirror (mirrorOrientation (M'.sphere i.1) (o'.onCell i.1))
          (mirrorBase (M'.sphere i.1) (b'.1 i.1)).1 (M'.cellLabel X' i.1) i.2 := by
    rw [boundaryWord_mirror_eq_letters, boundaryWord_mirror_eq_letters, hlet hj]
  let x' (s : S'.chosen) (a : Fin (n (e (some s)))) : M'.outerColours o' b' X' s.1 :=
    x (e (some s)) a ≫ eqToHom (hw rfl)
  let y' (s : S'.chosen) (a : Fin (n (e (some s)))) :
      M'.outerColours o' b' X' (M'.partner b' s.1) :=
    y (e (some s)) a ≫ eqToHom (hw (hpart s.1))
  have hxy' : ∀ (s : S'.chosen) u v, M'.sidePairing o' b' X' k s.1 (S'.partner_ne s.1 s.2) u v =
      ∑ a, M'.coFaceColours k o' b' X' s.1.1 s.1.2 (x' s a) u *
        M'.coFaceColours k o' b' X' _ _ (y' s a) v := by
    intro s u v
    have hs := hlet (i := s.1) rfl
    have hs' := hlet (hpart s.1)
    let u₀ : M.faceColours o b X (e (some s)).1 := u ≫ eqToHom (by
      rw [boundaryWord_eq_letters, boundaryWord_eq_letters, hs]; rfl)
    let v₀ : M.faceColours o b X (M.partner b (e (some s)).1) := v ≫ eqToHom (by
      rw [boundaryWord_eq_letters, boundaryWord_eq_letters, hs']; rfl)
    refine Eq.trans ?_ ((hxy (e (some s)) u₀ v₀).trans (Finset.sum_congr rfl fun a _ =>
      congrArg₂ _ ?_ ?_))
    · exact faceDuality_congr k hs ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)
        (cast_heq _ _).symm
    · exact (faceDuality_congr k hs (cast_heq _ _) (cast_heq _ _).symm).symm
    · exact (faceDuality_congr k hs' (cast_heq _ _) (cast_heq _ _).symm).symm
  obtain ⟨χ, h₁, h₂, h₃⟩ := exists_colours S x y ψ
  obtain ⟨χ', h₁', h₂', h₃'⟩ := exists_colours S' x' y' ψ'
  rw [M'.dualDistrib_labelledInvariant k o' b' X' S' x' y' hxy' ψ' χ' h₁' h₂' h₃',
    M.dualDistrib_labelledInvariant k o b X S x y hxy ψ χ h₁ h₂ h₃]
  let E : (Fin (n (e none)) × ∀ s : S'.chosen, Fin (n (e (some s)))) ≃ ∀ s : S.chosen, Fin (n s) :=
    (Equiv.piOptionEquivProd (β := fun t => Fin (n (e t)))).symm.trans
      (Equiv.piCongrLeft (fun s => Fin (n s)) e)
  have hE₀ (a₀ a) : E (a₀, a) (e none) = a₀ :=
    Equiv.piCongrLeft_apply_apply (fun s => Fin (n s)) e _ none
  have hE (a₀ a) (s : S'.chosen) : E (a₀, a) (e (some s)) = a s :=
    Equiv.piCongrLeft_apply_apply (fun s => Fin (n s)) e _ (some s)
  rw [← E.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ => h.sum_prod_cellValue k ho hb hX
    (χ := fun a₀ => χ (E (a₀, a))) (χ' := χ' a) (fun a₀ c => ?_) fun u v z hz => ?_
  · by_cases hc : M'.partner b' (M'.toCellGluing.faceOf c) = M'.toCellGluing.faceOf c
    · have hc' : M.partner b (M.toCellGluing.faceOf (ι c)) = M.toCellGluing.faceOf (ι c) := by
        rw [← hσ, ← hpart, hc]
      refine (heq_of_eq (h₁ _ ⟨_, (M.partner_eq_self_iff b _).1 hc'⟩)).trans (HEq.trans ?_
        (heq_of_eq (h₁' a ⟨_, (M'.partner_eq_self_iff b' _).1 hc⟩)).symm)
      exact hψ _ _ c rfl rfl
    · rw [← hσ]
      generalize M'.toCellGluing.faceOf c = i at hc
      by_cases hS : i ∈ S'.chosen
      · refine HEq.trans ?_ (heq_of_eq (h₂' a ⟨i, hS⟩)).symm
        refine HEq.trans ?_ (cast_heq _ _).symm
        rw [← hE a₀ a]
        exact heq_of_eq (h₂ _ (e (some ⟨i, hS⟩)))
      · obtain ⟨j, rfl⟩ : ∃ j, M'.partner b' j = i := ⟨_, M'.involutive_partner b' i⟩
        have hj : j ∈ S'.chosen := by
          have h := not_not.1 (mt (S'.mem_iff _ hc).2 hS)
          rwa [M'.involutive_partner b'] at h
        refine HEq.trans ?_ (heq_of_eq (h₃' a ⟨j, hj⟩)).symm
        refine HEq.trans ?_ (cast_heq _ _).symm
        rw [← hE a₀ a, ← h₃ _ (e (some ⟨j, hj⟩)), hpart]
        rfl
  · have key {j : Σ p, M.Face p} (hj : M.partner b (e none).1 = j) (v : M.faceColours o b X j)
        (hz : HEq z v) : M.coFaceColours k o b X _ _ z u = ∑ a₀,
          M.coFaceColours k o b X _ _ (χ (E (a₀, a)) (e none).1) u *
            M.coFaceColours k o b X _ _ (χ (E (a₀, a)) j) v := by
      subst hj
      have hz' : z = v ≫ eqToHom (M.partnerWord_eq o b X (S.partner_ne _ hdS)) :=
        eq_of_heq (hz.trans (cast_heq _ _).symm)
      rw [hz']
      refine (hxy (e none) u v).trans (Finset.sum_congr rfl fun a₀ _ => ?_)
      rw [h₂ _ (e none), h₃ _ (e none), hE₀]
    exact key (M.partner_faceOf b d') v hz

end IsFaceErasure

end TuraevViro.CombinatorialThreeManifold
