/-
An oriented simplicial complex as a gluing of tetrahedra.
-/
import Canon.Lemmas.StateSum.Swap
import Canon.Lemmas.StringNet.FaceDuality
import Canon.Published3.CombinatorialMap.Tetrahedron
import Canon.TuraevViro.CombinatorialManifold
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# An oriented simplicial complex as a gluing of tetrahedra

The tetrahedra of an oriented simplicial complex whose simplices are ordered are polyhedral 3-cells,
glued along the triangles that two of them share. From a side of a triangle on the boundary of a
tetrahedron the four vertices are read in a positive order: first the vertex that is not on the
triangle to the left of the side, then the start and the end of the side, and last the third vertex
of the triangle. Every positive order of a tetrahedron is read from exactly one side, and the gluing
replaces the first vertex and exchanges the two in the middle.

## Main definitions

* `PreAbstractSimplicialComplex.cellSphere`: the boundary sphere of a tetrahedron.
* `PreAbstractSimplicialComplex.sideVertices`: the vertices of a tetrahedron, read from a side.
* `PreAbstractSimplicialComplex.cellGluing`: the gluing of the tetrahedra.
-/

open Published3.CombinatorialMap (tetrahedron)

namespace PreAbstractSimplicialComplex

/-! ### The tetrahedron -/

/-- The boundary of the tetrahedron is a sphere. -/
theorem hasGenus_tetrahedron : tetrahedron.HasGenus 0 := by
  refine ⟨⟨⟨(0, 1), by decide⟩⟩, fun d d' => ?_, ?_⟩
  · have h : ∀ d d', ∃ i j : Fin 3, ∃ e : Fin 2, (tetrahedron.rot ^ (i : ℕ) *
        tetrahedron.flip ^ (e : ℕ) * tetrahedron.rot ^ (j : ℕ)) d = d' := by decide +kernel
    obtain ⟨i, j, e, h⟩ := h d d'
    have hr : tetrahedron.rot ∈ Subgroup.closure {tetrahedron.rot, tetrahedron.flip} :=
      Subgroup.subset_closure (.inl rfl)
    have hf : tetrahedron.flip ∈ Subgroup.closure {tetrahedron.rot, tetrahedron.flip} :=
      Subgroup.subset_closure (.inr rfl)
    exact ⟨_, mul_mem (mul_mem (pow_mem hr _) (pow_mem hf _)) (pow_mem hr _), h⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rfl

/-- The corners of a tetrahedron, read from a side of its boundary: the corner that is not on the
triangle to the left, the two ends of the side, and the third corner of the triangle. -/
def cornersFrom (S : CombinatorialMapB (⊤ : SimpleGraph (Fin 4)).Dart (Fin 4)
    (⊤ : SimpleGraph (Fin 4)).edgeSet (Fin 4)) (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    Fin 4 → Fin 4 :=
  ![S.face d, d.fst, d.snd, S.face (S.flip d)]

/-- The corners are read in an even order from the boundary of the tetrahedron, and in an odd order
from its mirror image. -/
theorem exists_perm_cornersFrom : ∀ (s : ℤˣ) (d), ∃ π : Equiv.Perm (Fin 4), π.sign = s ∧
    cornersFrom (if s = 1 then tetrahedron else tetrahedron.mirror) d = π := by
  decide +kernel

/-- Every even order of the corners is read from exactly one side of the tetrahedron, and every odd
one from exactly one side of its mirror image. -/
theorem existsUnique_cornersFrom : ∀ π : Equiv.Perm (Fin 4),
    ∃! d, cornersFrom (if π.sign = 1 then tetrahedron else tetrahedron.mirror) d = π := by
  unfold ExistsUnique
  decide +kernel

/-- Three corners are read from one of the two sides between the first two of them. -/
theorem exists_cornersFrom : ∀ (s : ℤˣ) (i j l : Fin 4), i ≠ j → i ≠ l → j ≠ l →
    ∃ d, let c := cornersFrom (if s = 1 then tetrahedron else tetrahedron.mirror) d
      c 0 = l ∧ (c 1 = i ∧ c 2 = j ∨ c 1 = j ∧ c 2 = i) := by
  decide +kernel

/-- The corners read from the next side of the triangle. -/
theorem cornersFrom_next : ∀ (s : ℤˣ) (d : (⊤ : SimpleGraph (Fin 4)).Dart),
    let S := if s = 1 then tetrahedron else tetrahedron.mirror
    cornersFrom S ((S.rot⁻¹ * S.flip) d) = cornersFrom S d ∘ ![0, 2, 3, 1] := by
  decide +kernel

/-! ### The sides of the tetrahedra of a complex -/

variable {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V}
  (P : Set (Fin 4 → V))

variable (K) in
/-- A side of a triangle on the boundary of a tetrahedron whose corners are numbered in their
order. -/
abbrev Side : Type _ :=
  Σ _ : K.OrdTetrahedron, (⊤ : SimpleGraph (Fin 4)).Dart

open Classical in
/-- The boundary sphere of the tetrahedron `σ` of a complex with the orientation `P`: the
tetrahedron if `σ` is positive, and else its mirror image. -/
noncomputable def cellSphere (σ : K.OrdTetrahedron) :
    CombinatorialMapB (⊤ : SimpleGraph (Fin 4)).Dart (Fin 4) (⊤ : SimpleGraph (Fin 4)).edgeSet
      (Fin 4) :=
  if σ.toFun ∈ P then tetrahedron else tetrahedron.mirror

/-- On the boundary sphere of a tetrahedron a side starts at its first corner, has its two corners
on its edge and is turned round by exchanging them. -/
theorem cellSphere_apply (σ : K.OrdTetrahedron) (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (cellSphere P σ).vert d = d.fst ∧ (cellSphere P σ).edge d = ⟨d.edge, d.edge_mem⟩ ∧
      (cellSphere P σ).flip d = d.symm := by
  rw [cellSphere]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- The next side of a triangle. -/
noncomputable def nextSide (x : K.Side) : K.Side :=
  ⟨x.1, ((cellSphere P x.1).rot⁻¹ * (cellSphere P x.1).flip) x.2⟩

/-- Every side is the next one of another side. -/
theorem surjective_nextSide : Function.Surjective (nextSide P (K := K)) := fun x =>
  ⟨⟨x.1, ((cellSphere P x.1).rot⁻¹ * (cellSphere P x.1).flip).symm x.2⟩,
    congrArg (Sigma.mk x.1) (Equiv.apply_symm_apply _ _)⟩

/-- The vertices of a tetrahedron, read from a side. -/
noncomputable def sideVertices (x : K.Side) : Fin 4 → V :=
  x.1.toFun ∘ cornersFrom (cellSphere P x.1) x.2

/-- The boundary sphere of a tetrahedron, by its sign. -/
theorem exists_cellSphere_eq (σ : K.OrdTetrahedron) : ∃ s : ℤˣ, (σ.toFun ∈ P ↔ s = 1) ∧
    cellSphere P σ = if s = 1 then tetrahedron else tetrahedron.mirror := by
  by_cases h : σ.toFun ∈ P
  exacts [⟨1, by simp [h], by simp [cellSphere, h]⟩, ⟨-1, by simp [h], by simp [cellSphere, h]⟩]

/-- The vertices read from the next side. -/
theorem sideVertices_nextSide (x : K.Side) :
    sideVertices P (nextSide P x) = sideVertices P x ∘ ![0, 2, 3, 1] := by
  obtain ⟨s, -, h⟩ := exists_cellSphere_eq P x.1
  have := cornersFrom_next s x.2
  simp only [← h] at this
  exact congrArg (x.1.toFun ∘ ·) this

/-- The vertices read from a side turned round. -/
theorem sideVertices_flip (x : K.Side) :
    sideVertices P ⟨x.1, (cellSphere P x.1).flip x.2⟩ = sideVertices P x ∘ ![3, 2, 1, 0] := by
  have h := (cellSphere_apply P x.1 x.2).2.2
  refine congrArg (x.1.toFun ∘ ·) (funext fun i => ?_)
  fin_cases i
  exacts [rfl, congrArg (·.fst) h, congrArg (·.snd) h,
    congrArg (cellSphere P x.1).face ((cellSphere P x.1).flip_flip x.2)]

/-- The vertices of a positive tetrahedron are read in the even orders, those of a negative one in
the odd orders. -/
theorem exists_perm_sideVertices (x : K.Side) : ∃ π : Equiv.Perm (Fin 4),
    (x.1.toFun ∈ P ↔ π.sign = 1) ∧ sideVertices P x = x.1.toFun ∘ π := by
  obtain ⟨s, hs, h⟩ := exists_cellSphere_eq P x.1
  obtain ⟨π, rfl, hπ⟩ := exists_perm_cornersFrom s x.2
  exact ⟨π, hs, congrArg _ (h ▸ hπ)⟩

/-- All vertices of the tetrahedron are read. -/
theorem image_sideVertices (x : K.Side) : Finset.univ.image (sideVertices P x) = x.1.verts := by
  obtain ⟨π, -, h⟩ := exists_perm_sideVertices P x
  rw [h, ← Finset.image_image, Finset.image_univ_equiv, x.1.image_toFun]

variable {P} [K.IsOrdered] (hP : K.IsOrientation P)
include hP

/-- The vertices of a tetrahedron are read in a positive order. -/
theorem sideVertices_mem (x : K.Side) : sideVertices P x ∈ P := by
  obtain ⟨π, hs, h⟩ := exists_perm_sideVertices P x
  exact h ▸ (hP.2.1 _ x.1.toFun_injective (x.1.image_toFun ▸ x.1.verts_mem) π).2 hs

/-- Every positive order is read from exactly one side. -/
theorem existsUnique_sideVertices {v : Fin 4 → V} (hv : v ∈ P) :
    ∃! x : K.Side, sideVertices P x = v := by
  obtain ⟨hinj, hmem⟩ := hP.1 v hv
  obtain ⟨σ, hσ⟩ := OrdTetrahedron.exists_verts_eq hmem
    ((Finset.card_image_of_injective _ hinj).trans (Fintype.card_fin 4))
  have hr : Set.range v = Set.range σ.toFun := by
    simpa [← σ.image_toFun] using congrArg (fun s : Finset V => (s : Set V)) hσ.symm
  obtain ⟨π, rfl⟩ : ∃ π : Equiv.Perm (Fin 4), σ.toFun ∘ π = v :=
    ⟨(Equiv.ofInjective v hinj).trans
      ((Equiv.setCongr hr).trans (Equiv.ofInjective _ σ.toFun_injective).symm),
      funext fun i => Equiv.apply_ofInjective_symm σ.toFun_injective _⟩
  have hs := (hP.2.1 _ σ.toFun_injective (σ.image_toFun ▸ σ.verts_mem) π).1 hv
  have hS : cellSphere P σ = if π.sign = 1 then tetrahedron else tetrahedron.mirror := by
    obtain ⟨s, hs', h⟩ := exists_cellSphere_eq P σ
    exact h.trans (if_congr (hs'.symm.trans hs) rfl rfl)
  obtain ⟨d, hd, hu⟩ := existsUnique_cornersFrom π
  simp only [← hS] at hd hu
  refine ⟨⟨σ, d⟩, congrArg (σ.toFun ∘ ·) hd, fun ⟨τ, e⟩ he => ?_⟩
  obtain rfl : σ = τ := OrdTetrahedron.verts_injective <|
    hσ.trans ((congrArg (Finset.univ.image ·) he).symm.trans (image_sideVertices P _))
  exact congrArg _ (hu e (σ.toFun_injective.comp_left he))

omit hP [K.IsOrdered] in
variable (P) in
/-- The sides `x` and `y` run in opposite directions along one edge of the complex, on the two sides
of one triangle. -/
def AreGlued (x y : K.Side) : Prop :=
  ∀ i : Fin 4, i ≠ 0 → sideVertices P y i = sideVertices P x (Equiv.swap 1 2 i)

omit hP [K.IsOrdered] in
/-- Gluing is symmetric. -/
theorem AreGlued.symm {x y : K.Side} (h : AreGlued P x y) : AreGlued P y x := fun i hi => by
  rw [h _ fun h0 => hi ((Equiv.swap_apply_eq_iff.1 h0).trans rfl), Equiv.swap_apply_self]

omit hP [K.IsOrdered] in
/-- Gluing reverses the order of the sides. -/
theorem areGlued_nextSide_iff {x y : K.Side} :
    AreGlued P (nextSide P x) y ↔ AreGlued P x (nextSide P y) := by
  simp [AreGlued, sideVertices_nextSide, Fin.forall_fin_succ, Equiv.swap_apply_def]
  tauto

/-- The tetrahedra of glued sides have different vertices off the triangle. -/
theorem AreGlued.ne {x y : K.Side} (h : AreGlued P x y) :
    sideVertices P y 0 ≠ sideVertices P x 0 := fun h0 => by
  have hx := sideVertices_mem hP x
  have hxy : sideVertices P y = sideVertices P x ∘ Equiv.swap 1 2 := funext fun i => by
    by_cases hi : i = 0
    exacts [hi ▸ h0, h i hi]
  have := (hP.2.1 _ (hP.1 _ hx).1 (hP.1 _ hx).2 (Equiv.swap 1 2)).1 (hxy ▸ sideVertices_mem hP y)
  exact absurd (this.1 hx) (by decide)

/-- A side is determined by the order of the vertices of its triangle. -/
theorem side_eq_of_forall_ne {x y : K.Side}
    (h : ∀ i : Fin 4, i ≠ 0 → sideVertices P x i = sideVertices P y i) : x = y := by
  have hx := sideVertices_mem hP x
  have hy := sideVertices_mem hP y
  refine (existsUnique_sideVertices hP hy).unique (funext fun i => ?_) rfl
  by_cases hi : i = 0
  · by_contra h0
    exact (hP.2.2.1 _ _ (hP.1 _ hx).1 (hP.1 _ hx).2 (hP.1 _ hy).1 (hP.1 _ hy).2 (hi ▸ h0) h).1 hx hy
  · exact h i hi

/-- A side is glued to at most one other side. -/
theorem AreGlued.unique {x y z : K.Side} (hy : AreGlued P x y) (hz : AreGlued P x z) : y = z :=
  side_eq_of_forall_ne hP fun i hi => (hy i hi).trans (hz i hi).symm

omit hP [K.IsOrdered] in
open Classical in
variable (P) in
/-- The side glued to a side, or the side itself when its triangle lies in no other tetrahedron. -/
noncomputable def glueSide (x : K.Side) : K.Side :=
  if h : ∃ y, AreGlued P x y then h.choose else x

/-- The side glued to a side. -/
theorem AreGlued.glueSide_eq {x y : K.Side} (h : AreGlued P x y) : glueSide P x = y := by
  have h' : ∃ y, AreGlued P x y := ⟨y, h⟩
  rw [glueSide, dif_pos h']
  exact h'.choose_spec.unique hP h

/-- The sides that are moved are those glued to another one. -/
theorem glueSide_ne_iff {x : K.Side} : glueSide P x ≠ x ↔ ∃ y, AreGlued P x y := by
  refine ⟨not_imp_comm.1 fun h => dif_neg h, fun ⟨y, hy⟩ h => hy.ne hP ?_⟩
  rw [← hy.glueSide_eq hP, h]

/-- Gluing twice gives the side back. -/
theorem involutive_glueSide : Function.Involutive (glueSide P (K := K)) := fun x => by
  by_cases h : glueSide P x = x
  · rw [h, h]
  · obtain ⟨y, hy⟩ := (glueSide_ne_iff hP).1 h
    rw [hy.glueSide_eq hP, hy.symm.glueSide_eq hP]

/-- The tetrahedra of an oriented complex, glued along the triangles that two of them share. -/
noncomputable def cellGluing {V : Type} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {P : Set (Fin 4 → V)} [K.IsOrdered] (hP : K.IsOrientation P) : TuraevViro.CellGluing where
  Cell := K.OrdTetrahedron
  Dart _ := (⊤ : SimpleGraph (Fin 4)).Dart
  Vertex _ := Fin 4
  Edge _ := (⊤ : SimpleGraph (Fin 4)).edgeSet
  Face _ := Fin 4
  finiteCell := finite_ordTetrahedron hP.2.2.2.1
  sphere := cellSphere P
  hasGenus_sphere σ := by
    obtain ⟨s, -, h⟩ := exists_cellSphere_eq P σ
    rw [h]
    split_ifs
    exacts [hasGenus_tetrahedron, hasGenus_tetrahedron.mirror]
  glue := (involutive_glueSide hP).toPerm
  glue_glue := involutive_glueSide hP
  glue_next_eq_iff x := by
    refine not_iff_not.1 ((glueSide_ne_iff hP (x := nextSide P x)).trans
      (Iff.trans ?_ (glueSide_ne_iff hP).symm))
    exact (exists_congr fun y => areGlued_nextSide_iff).trans (surjective_nextSide P).exists.symm
  next_glue_next x hx := by
    obtain ⟨y, hy⟩ := (glueSide_ne_iff hP).1 hx
    obtain ⟨y, rfl⟩ := surjective_nextSide P y
    exact (congrArg _ ((areGlued_nextSide_iff.2 hy).glueSide_eq hP)).trans (hy.glueSide_eq hP).symm
  face_glue_ne x hx h := by
    change (⟨(glueSide P x).1, (cellSphere P (glueSide P x).1).face (glueSide P x).2⟩ :
      Σ _ : K.OrdTetrahedron, Fin 4) = ⟨x.1, (cellSphere P x.1).face x.2⟩ at h
    obtain ⟨y, hy⟩ := (glueSide_ne_iff hP).1 hx
    rw [hy.glueSide_eq hP] at h
    exact hy.ne hP (congrArg (fun z : Σ _ : K.OrdTetrahedron, Fin 4 => z.1.toFun z.2) h)

end PreAbstractSimplicialComplex
