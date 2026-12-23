/-
Gluing two combinatorial 3-manifolds along free 2-cells.
-/
import Canon.Lemmas.TuraevViro.GluedFaces
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Gluing along free 2-cells

Two gluings of polyhedral 3-cells are put together along some of their free 2-cells, matched side by
side with opposite orientations.

## Main definitions

* `TuraevViro.CellGluing.Seam`: free 2-cells of two gluings, matched side by side.
* `TuraevViro.CellGluing.Seam.cells`: the two gluings put together along a seam.

## Main results

* `TuraevViro.CellGluing.Seam.glue_left`, `glue_right`, `glue_inl`, `glue_inr`: how the sides of the
  2-cells are glued.
-/

open Function

namespace TuraevViro.CellGluing

variable (G H : CellGluing) (D : Type)

/-- Free 2-cells of the gluing `G`, matched with free 2-cells of the gluing `H`: the sides are named
by `D`, the side `next d` follows `d` in `G`, and `d` follows `next d` in `H`. -/
structure Seam where
  /-- The side that follows a side on its 2-cell in the first gluing. -/
  next : Equiv.Perm D
  /-- The sides in the first gluing. -/
  left : D → Σ p, G.Dart p
  /-- The sides in the second gluing. -/
  right : D → Σ p, H.Dart p
  left_injective : Injective left
  right_injective : Injective right
  free_left : ∀ d, G.glue (left d) = left d
  free_right : ∀ d, H.glue (right d) = right d
  step_left : ∀ d, G.step (left d) = left (next d)
  step_right : ∀ d, H.step (right (next d)) = right d

namespace Seam

variable {G H D} (S : Seam G H D)

/-- The darts of the two gluings, exchanged along the seam and glued as before elsewhere. -/
noncomputable def glueSum : Equiv.Perm ((Σ p, G.Dart p) ⊕ Σ p, H.Dart p) :=
  Equiv.Perm.sumCongr G.glue H.glue * Equiv.Perm.viaEmbedding (Equiv.sumComm D D)
    ⟨Sum.map S.left S.right, S.left_injective.sumMap S.right_injective⟩

theorem glueSum_left (d : D) : S.glueSum (.inl (S.left d)) = .inr (S.right d) := by
  refine (congrArg (Equiv.Perm.sumCongr G.glue H.glue) (Equiv.Perm.viaEmbedding_apply
    (Equiv.sumComm D D) ⟨Sum.map S.left S.right, S.left_injective.sumMap S.right_injective⟩
    (.inl d))).trans ?_
  exact congrArg Sum.inr (S.free_right d)

theorem glueSum_right (d : D) : S.glueSum (.inr (S.right d)) = .inl (S.left d) := by
  refine (congrArg (Equiv.Perm.sumCongr G.glue H.glue) (Equiv.Perm.viaEmbedding_apply
    (Equiv.sumComm D D) ⟨Sum.map S.left S.right, S.left_injective.sumMap S.right_injective⟩
    (.inr d))).trans ?_
  exact congrArg Sum.inl (S.free_left d)

theorem glueSum_inl {a : Σ p, G.Dart p} (ha : a ∉ Set.range S.left) :
    S.glueSum (.inl a) = .inl (G.glue a) := by
  refine congrArg (Equiv.Perm.sumCongr G.glue H.glue)
    (Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ?_)
  rintro ⟨d | d, hd⟩
  · exact ha ⟨d, Sum.inl.inj hd⟩
  · cases hd

theorem glueSum_inr {a : Σ p, H.Dart p} (ha : a ∉ Set.range S.right) :
    S.glueSum (.inr a) = .inr (H.glue a) := by
  refine congrArg (Equiv.Perm.sumCongr G.glue H.glue)
    (Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ?_)
  rintro ⟨d | d, hd⟩
  · cases hd
  · exact ha ⟨d, Sum.inr.inj hd⟩

theorem step_mem_left {a : Σ p, G.Dart p} : G.step a ∈ Set.range S.left ↔ a ∈ Set.range S.left := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨S.next.symm d, G.step.injective ?_⟩
    rw [S.step_left, Equiv.apply_symm_apply, hd]
  · rintro ⟨d, rfl⟩
    exact ⟨_, (S.step_left d).symm⟩

theorem step_mem_right {a : Σ p, H.Dart p} :
    H.step a ∈ Set.range S.right ↔ a ∈ Set.range S.right := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨S.next d, H.step.injective ((S.step_right d).trans hd)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨S.next.symm d, by rw [← S.step_right, Equiv.apply_symm_apply]⟩

variable (G H) in
/-- A dart of the first gluing. -/
def inl (d : Σ p, G.Dart p) : Σ p, Sum.elim G.Dart H.Dart p :=
  ⟨.inl d.1, d.2⟩

variable (G H) in
/-- A dart of the second gluing. -/
def inr (d : Σ p, H.Dart p) : Σ p, Sum.elim G.Dart H.Dart p :=
  ⟨.inr d.1, d.2⟩

theorem inl_injective : Injective (inl G H) := fun _ _ h =>
  Sum.inl_injective ((Equiv.sumSigmaDistrib (Sum.elim G.Dart H.Dart)).symm.injective h)

theorem inr_injective : Injective (inr G H) := fun _ _ h =>
  Sum.inr_injective ((Equiv.sumSigmaDistrib (Sum.elim G.Dart H.Dart)).symm.injective h)

theorem inl_ne_inr {a : Σ p, G.Dart p} {b : Σ p, H.Dart p} : inl G H a ≠ inr G H b :=
  fun h => Sum.inl_ne_inr (congrArg Sigma.fst h)

theorem inr_ne_inl {a : Σ p, G.Dart p} {b : Σ p, H.Dart p} : inr G H b ≠ inl G H a :=
  inl_ne_inr.symm

theorem exists_dart (d : Σ p, Sum.elim G.Dart H.Dart p) :
    (∃ a, inl G H a = d) ∨ ∃ b, inr G H b = d := by
  obtain ⟨p | p, d⟩ := d
  · exact .inl ⟨⟨p, d⟩, rfl⟩
  · exact .inr ⟨⟨p, d⟩, rfl⟩

/-- The darts are glued along the seam, and as before elsewhere. -/
theorem exists_glue : ∃ g : Equiv.Perm (Σ p, Sum.elim G.Dart H.Dart p),
    ((∀ d, g (inl G H (S.left d)) = inr G H (S.right d)) ∧
      ∀ d, g (inr G H (S.right d)) = inl G H (S.left d)) ∧
    (∀ a ∉ Set.range S.left, g (inl G H a) = inl G H (G.glue a)) ∧
      ∀ a ∉ Set.range S.right, g (inr G H a) = inr G H (H.glue a) :=
  let e := (Equiv.sumSigmaDistrib (Sum.elim G.Dart H.Dart)).symm
  ⟨e.permCongr S.glueSum, ⟨fun d => congrArg e (S.glueSum_left d),
    fun d => congrArg e (S.glueSum_right d)⟩, fun _ ha => congrArg e (S.glueSum_inl ha),
    fun _ ha => congrArg e (S.glueSum_inr ha)⟩

/-- The gluing of the darts, determined by `glue_left`, `glue_right`, `glue_inl` and `glue_inr`. -/
noncomputable def glue : Equiv.Perm (Σ p, Sum.elim G.Dart H.Dart p) :=
  S.exists_glue.choose

theorem glue_left (d : D) : S.glue (inl G H (S.left d)) = inr G H (S.right d) :=
  S.exists_glue.choose_spec.1.1 d

theorem glue_right (d : D) : S.glue (inr G H (S.right d)) = inl G H (S.left d) :=
  S.exists_glue.choose_spec.1.2 d

theorem glue_inl {a : Σ p, G.Dart p} (ha : a ∉ Set.range S.left) :
    S.glue (inl G H a) = inl G H (G.glue a) :=
  S.exists_glue.choose_spec.2.1 a ha

theorem glue_inr {a : Σ p, H.Dart p} (ha : a ∉ Set.range S.right) :
    S.glue (inr G H a) = inr G H (H.glue a) :=
  S.exists_glue.choose_spec.2.2 a ha

theorem glue_mem_left {a : Σ p, G.Dart p} (ha : a ∉ Set.range S.left) :
    G.glue a ∉ Set.range S.left := by
  rintro ⟨d, hd⟩
  refine ha ⟨d, G.glue.injective ?_⟩
  rw [S.free_left, hd]

theorem glue_mem_right {a : Σ p, H.Dart p} (ha : a ∉ Set.range S.right) :
    H.glue a ∉ Set.range S.right := by
  rintro ⟨d, hd⟩
  refine ha ⟨d, H.glue.injective ?_⟩
  rw [S.free_right, hd]

/-- A cell of either gluing has finitely many darts on its boundary. -/
instance (p : G.Cell ⊕ H.Cell) : Finite (Sum.elim G.Dart H.Dart p) :=
  Sum.rec G.finiteDart H.finiteDart p

variable (G H) in
/-- The boundary of a cell of either gluing. -/
def sphere : ∀ p, CombinatorialMapB (Sum.elim G.Dart H.Dart p) (Sum.elim G.Vertex H.Vertex p)
    (Sum.elim G.Edge H.Edge p) (Sum.elim G.Face H.Face p) :=
  Sum.rec G.sphere H.sphere

variable (G H) in
/-- The next side of the 2-cell of a dart. -/
def step (d : Σ p, Sum.elim G.Dart H.Dart p) : Σ p, Sum.elim G.Dart H.Dart p :=
  ⟨d.1, ((sphere G H d.1).rot⁻¹ * (sphere G H d.1).flip) d.2⟩

/-- The cells of two gluings, with the 2-cells of the seam glued. -/
@[reducible]
noncomputable def cells : CellGluing where
  Cell := G.Cell ⊕ H.Cell
  Dart := Sum.elim G.Dart H.Dart
  Vertex := Sum.elim G.Vertex H.Vertex
  Edge := Sum.elim G.Edge H.Edge
  Face := Sum.elim G.Face H.Face
  sphere := sphere G H
  hasGenus_sphere := Sum.rec G.hasGenus_sphere H.hasGenus_sphere
  glue := S.glue
  glue_glue d := by
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_dart d
    · by_cases ha : a ∈ Set.range S.left
      · obtain ⟨d, rfl⟩ := ha
        rw [S.glue_left, S.glue_right]
      · rw [S.glue_inl ha, S.glue_inl (S.glue_mem_left ha), G.glue_glue]
    · by_cases ha : a ∈ Set.range S.right
      · obtain ⟨d, rfl⟩ := ha
        rw [S.glue_right, S.glue_left]
      · rw [S.glue_inr ha, S.glue_inr (S.glue_mem_right ha), H.glue_glue]
  glue_next_eq_iff d := by
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_dart d
    · change S.glue (inl G H (G.step a)) = inl G H (G.step a) ↔ S.glue (inl G H a) = inl G H a
      by_cases ha : a ∈ Set.range S.left
      · obtain ⟨d, rfl⟩ := ha
        rw [S.step_left, S.glue_left, S.glue_left]
        exact iff_of_false inr_ne_inl inr_ne_inl
      · rw [S.glue_inl ha, S.glue_inl (mt S.step_mem_left.1 ha), inl_injective.eq_iff,
          inl_injective.eq_iff]
        exact G.glue_next_eq_iff a
    · change S.glue (inr G H (H.step a)) = inr G H (H.step a) ↔ S.glue (inr G H a) = inr G H a
      by_cases ha : a ∈ Set.range S.right
      · obtain ⟨d, hd⟩ := S.step_mem_right.2 ha
        obtain ⟨e, rfl⟩ := ha
        rw [← hd, S.glue_right, S.glue_right]
        exact iff_of_false inl_ne_inr inl_ne_inr
      · rw [S.glue_inr ha, S.glue_inr (mt S.step_mem_right.1 ha), inr_injective.eq_iff,
          inr_injective.eq_iff]
        exact H.glue_next_eq_iff a
  next_glue_next d hd := by
    change step G H (S.glue (step G H d)) = S.glue d
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_dart d
    · change step G H (S.glue (inl G H (G.step a))) = S.glue (inl G H a)
      by_cases ha : a ∈ Set.range S.left
      · obtain ⟨d, rfl⟩ := ha
        rw [S.step_left, S.glue_left, S.glue_left]
        exact congrArg (inr G H) (S.step_right d)
      · rw [S.glue_inl ha] at hd ⊢
        rw [S.glue_inl (mt S.step_mem_left.1 ha)]
        exact congrArg (inl G H) (G.next_glue_next a fun h => hd (congrArg _ h))
    · change step G H (S.glue (inr G H (H.step a))) = S.glue (inr G H a)
      by_cases ha : a ∈ Set.range S.right
      · obtain ⟨d, rfl⟩ := ha
        obtain ⟨d, rfl⟩ := S.next.surjective d
        rw [S.step_right, S.glue_right, S.glue_right]
        exact congrArg (inl G H) (S.step_left d)
      · rw [S.glue_inr ha] at hd ⊢
        rw [S.glue_inr (mt S.step_mem_right.1 ha)]
        exact congrArg (inr G H) (H.next_glue_next a fun h => hd (congrArg _ h))
  face_glue_ne d hd h := by
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_dart d
    · by_cases ha : a ∈ Set.range S.left
      · obtain ⟨d, rfl⟩ := ha
        rw [S.glue_left] at h
        exact Sum.inr_ne_inl (congrArg Sigma.fst h)
      · rw [S.glue_inl ha] at hd h
        refine G.face_glue_ne a (fun h => hd (congrArg _ h)) ?_
        exact Sum.inl_injective ((Equiv.sumSigmaDistrib (Sum.elim G.Face H.Face)).symm.injective h)
    · by_cases ha : a ∈ Set.range S.right
      · obtain ⟨d, rfl⟩ := ha
        rw [S.glue_right] at h
        exact Sum.inl_ne_inr (congrArg Sigma.fst h)
      · rw [S.glue_inr ha] at hd h
        refine H.face_glue_ne a (fun h => hd (congrArg _ h)) ?_
        exact Sum.inr_injective ((Equiv.sumSigmaDistrib (Sum.elim G.Face H.Face)).symm.injective h)

theorem step_symm_inl (a : Σ p, G.Dart p) :
    S.cells.step.symm (inl G H a) = inl G H (G.step.symm a) :=
  rfl

theorem step_symm_inr (a : Σ p, H.Dart p) :
    S.cells.step.symm (inr G H a) = inr G H (H.step.symm a) :=
  rfl

/-- The sides of the seam become interior. -/
theorem isInterior_inl {a : Σ p, G.Dart p} :
    S.cells.IsInterior (inl G H a) ↔ G.IsInterior a ∨ a ∈ Set.range S.left := by
  by_cases ha : a ∈ Set.range S.left
  · refine iff_of_true ?_ (.inr ha)
    obtain ⟨d, rfl⟩ := ha
    exact fun h => inr_ne_inl ((S.glue_left d).symm.trans h)
  · refine Iff.trans (not_congr ?_) (or_iff_left ha).symm
    change S.glue _ = _ ↔ _
    rw [S.glue_inl ha, inl_injective.eq_iff]

/-- The sides of the seam become interior. -/
theorem isInterior_inr {a : Σ p, H.Dart p} :
    S.cells.IsInterior (inr G H a) ↔ H.IsInterior a ∨ a ∈ Set.range S.right := by
  by_cases ha : a ∈ Set.range S.right
  · refine iff_of_true ?_ (.inr ha)
    obtain ⟨d, rfl⟩ := ha
    exact fun h => inl_ne_inr ((S.glue_right d).symm.trans h)
  · refine Iff.trans (not_congr ?_) (or_iff_left ha).symm
    change S.glue _ = _ ↔ _
    rw [S.glue_inr ha, inr_injective.eq_iff]

theorem notMem_left {a : Σ p, G.Dart p} (ha : G.IsInterior a) : a ∉ Set.range S.left := by
  rintro ⟨d, rfl⟩
  exact ha (S.free_left d)

theorem notMem_right {a : Σ p, H.Dart p} (ha : H.IsInterior a) : a ∉ Set.range S.right := by
  rintro ⟨d, rfl⟩
  exact ha (S.free_right d)

/-- Glued sides along one oriented edge of the first glued space are such in the whole. -/
theorem eqvGen_inl {a a' : Σ p, G.Dart p} (ha : Relation.EqvGen G.SameDirection a a') :
    Relation.EqvGen S.cells.SameDirection (inl G H a) (inl G H a') := by
  induction ha with
  | rel a a' ha =>
    obtain ⟨ha, rfl⟩ := ha
    refine .rel _ _ ⟨S.isInterior_inl.2 (.inl ha), ?_⟩
    exact (congrArg S.cells.flip (S.glue_inl (S.notMem_left ha))).symm
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Glued sides along one oriented edge of the second glued space are such in the whole. -/
theorem eqvGen_inr {a a' : Σ p, H.Dart p} (ha : Relation.EqvGen H.SameDirection a a') :
    Relation.EqvGen S.cells.SameDirection (inr G H a) (inr G H a') := by
  induction ha with
  | rel a a' ha =>
    obtain ⟨ha, rfl⟩ := ha
    refine .rel _ _ ⟨S.isInterior_inr.2 (.inl ha), ?_⟩
    exact (congrArg S.cells.flip (S.glue_inr (S.notMem_right ha))).symm
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A 2-cell of the first gluing. -/
def faceInl (i : Σ p, G.Face p) : Σ p, S.cells.Face p :=
  ⟨.inl i.1, i.2⟩

/-- A 2-cell of the second gluing. -/
def faceInr (i : Σ p, H.Face p) : Σ p, S.cells.Face p :=
  ⟨.inr i.1, i.2⟩

theorem faceInl_injective : Injective S.faceInl := fun _ _ h =>
  Sum.inl_injective ((Equiv.sumSigmaDistrib (Sum.elim G.Face H.Face)).symm.injective h)

theorem faceInr_injective : Injective S.faceInr := fun _ _ h =>
  Sum.inr_injective ((Equiv.sumSigmaDistrib (Sum.elim G.Face H.Face)).symm.injective h)

theorem faceInl_ne_faceInr {i : Σ p, G.Face p} {j : Σ p, H.Face p} :
    S.faceInl i ≠ S.faceInr j :=
  fun h => Sum.inl_ne_inr (congrArg Sigma.fst h)

theorem exists_face (i : Σ p, S.cells.Face p) :
    (∃ j, S.faceInl j = i) ∨ ∃ j, S.faceInr j = i := by
  obtain ⟨p | p, f⟩ := i
  · exact .inl ⟨⟨p, f⟩, rfl⟩
  · exact .inr ⟨⟨p, f⟩, rfl⟩

/-- An edge of the first glued space as an edge of the whole. -/
def edgeInl : G.MEdge → S.cells.MEdge :=
  Quot.map (fun e => ⟨.inl e.1, e.2⟩) (by
    rintro _ _ ⟨d, hd, rfl, rfl⟩
    refine ⟨inl G H d, S.isInterior_inl.2 (.inl hd), rfl, ?_⟩
    exact (congrArg (fun x : Σ p, S.cells.Dart p => (⟨x.1, (S.cells.sphere x.1).edge x.2⟩ :
      Σ p, S.cells.Edge p)) (S.glue_inl (S.notMem_left hd))).symm)

/-- An edge of the second glued space as an edge of the whole. -/
def edgeInr : H.MEdge → S.cells.MEdge :=
  Quot.map (fun e => ⟨.inr e.1, e.2⟩) (by
    rintro _ _ ⟨d, hd, rfl, rfl⟩
    refine ⟨inr G H d, S.isInterior_inr.2 (.inl hd), rfl, ?_⟩
    exact (congrArg (fun x : Σ p, S.cells.Dart p => (⟨x.1, (S.cells.sphere x.1).edge x.2⟩ :
      Σ p, S.cells.Edge p)) (S.glue_inr (S.notMem_right hd))).symm)

/-- A vertex of the first glued space as a vertex of the whole. -/
def vertexInl : G.MVertex → S.cells.MVertex :=
  Quot.map (fun w => ⟨.inl w.1, w.2⟩) (by
    rintro _ _ ⟨d, hd, rfl, rfl⟩
    refine ⟨inl G H d, S.isInterior_inl.2 (.inl hd), rfl, ?_⟩
    exact (congrArg (fun x : Σ p, S.cells.Dart p => (⟨(S.cells.flip x).1,
      (S.cells.sphere (S.cells.flip x).1).vert (S.cells.flip x).2⟩ :
        Σ p, S.cells.Vertex p)) (S.glue_inl (S.notMem_left hd))).symm)

/-- A vertex of the second glued space as a vertex of the whole. -/
def vertexInr : H.MVertex → S.cells.MVertex :=
  Quot.map (fun w => ⟨.inr w.1, w.2⟩) (by
    rintro _ _ ⟨d, hd, rfl, rfl⟩
    refine ⟨inr G H d, S.isInterior_inr.2 (.inl hd), rfl, ?_⟩
    exact (congrArg (fun x : Σ p, S.cells.Dart p => (⟨(S.cells.flip x).1,
      (S.cells.sphere (S.cells.flip x).1).vert (S.cells.flip x).2⟩ :
        Σ p, S.cells.Vertex p)) (S.glue_inr (S.notMem_right hd))).symm)

/-- An oriented edge of the first glued space as one of the whole. -/
def directionInl : G.OrientedEdge → S.cells.OrientedEdge :=
  Quot.lift (fun d => Quot.mk _ (inl G H d)) fun _ _ h =>
    Quot.eqvGen_sound (S.eqvGen_inl (.rel _ _ h))

/-- An oriented edge of the second glued space as one of the whole. -/
def directionInr : H.OrientedEdge → S.cells.OrientedEdge :=
  Quot.lift (fun d => Quot.mk _ (inr G H d)) fun _ _ h =>
    Quot.eqvGen_sound (S.eqvGen_inr (.rel _ _ h))

end Seam

end TuraevViro.CellGluing
