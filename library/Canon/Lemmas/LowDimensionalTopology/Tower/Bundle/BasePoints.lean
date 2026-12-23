/-
The points of a flag surface cut between two forests.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseForest
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.OrbitFan

/-!
# The fans at the vertices and in the faces

A point of the cut surface is a set of cells of one flag: a cell or a middle between two.  At an
edge of the dual forest the middle between edge and vertex is cut, at another edge that between
edge and face, and the middle between vertex and face everywhere.  So each flag is split into a
part at the vertex and a part in the face, which make up fans around them; where an edge is in
neither forest the vertices keep copies of its points apart.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.Point`, `FlagSurface.vertexFan`, `FlagSurface.faceFan`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.isValidOn_vertexFan`, `isValidOn_faceFan`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface

variable {Φ : Type} (B : FlagSurface Φ)

/-- Two flags with one vertex and one face are partners at the corner. -/
def HasUniqueCorners : Prop :=
  ∀ φ ψ, B.cellOf 0 φ = B.cellOf 0 ψ → B.cellOf 2 φ = B.cellOf 2 ψ → ψ = φ ∨ ψ = B.se φ

/-- A cell or a middle between two cells, with an optional owner. -/
abbrev Point : Type :=
  (Option (B.Cell 0) × Option (B.Cell 1) × Option (B.Cell 2)) × Option (B.Cell 0)

theorem vertex_ne (φ : Φ) : B.cellOf 0 (B.sv φ) ≠ B.cellOf 0 φ := by
  intro h
  refine B.sv_ne φ (B.eq_of_cells _ _ ?_ ?_ ?_)
  · have key : ∀ a b, B.SameCell 0 a b →
        Relation.EqvGen (fun a b => b = B.se a ∨ b = B.sf a) a b := fun a b hab =>
      hab.mono fun a b h => by
        rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
        exacts [absurd rfl h, .inl h, .inr h]
    exact key _ _ (B.cellOf_eq_iff.1 h)
  · exact (Relation.EqvGen.rel _ _ (.inl rfl)).symm _ _
  · exact (Relation.EqvGen.rel _ _ (.inl rfl)).symm _ _

theorem eq_of_cellOf {φ ψ : Φ} (h₀ : B.cellOf 0 φ = B.cellOf 0 ψ)
    (h₁ : B.cellOf 1 φ = B.cellOf 1 ψ) (h₂ : B.cellOf 2 φ = B.cellOf 2 ψ) : φ = ψ := by
  refine B.eq_of_cells φ ψ ?_ ?_ ?_
  · exact (B.cellOf_eq_iff.1 h₀).mono fun a b h => by
      rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      exacts [absurd rfl h, .inl h, .inr h]
  · exact (B.cellOf_eq_iff.1 h₁).mono fun a b h => by
      rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
      exacts [.inl h, absurd rfl h, .inr h]
  · exact (B.cellOf_eq_iff.1 h₂).mono fun a b h => by
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
      exacts [.inl h, .inr h, absurd rfl h]

theorem edge_ne (φ : Φ) : B.cellOf 1 (B.se φ) ≠ B.cellOf 1 φ := fun h =>
  B.se_ne φ (B.eq_of_cellOf (B.cellOf_se (by decide) φ) h (B.cellOf_se (by decide) φ))

theorem face_ne {φ : Φ} (hφ : B.sf φ ≠ φ) : B.cellOf 2 (B.sf φ) ≠ B.cellOf 2 φ := fun h =>
  hφ (B.eq_of_cellOf (B.cellOf_sf (by decide) φ) (B.cellOf_sf (by decide) φ) h)

/-- Flags with one vertex and one edge are partners across the edge. -/
theorem eq_or_sf_of_cellOf {φ ψ : Φ} (h₀ : B.cellOf 0 φ = B.cellOf 0 ψ)
    (h₁ : B.cellOf 1 φ = B.cellOf 1 ψ) : ψ = φ ∨ ψ = B.sf φ := by
  rcases B.flag_of_cellOf_one h₁ with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact absurd h₀.symm (B.vertex_ne φ)
  · exact .inr rfl
  · rw [B.sv_sf, B.cellOf_sf (by decide)] at h₀
    exact absurd h₀.symm (B.vertex_ne φ)

/-- Flags with one edge and one face are partners along the edge. -/
theorem eq_or_sv_of_cellOf {φ ψ : Φ} (h₁ : B.cellOf 1 φ = B.cellOf 1 ψ)
    (h₂ : B.cellOf 2 φ = B.cellOf 2 ψ) : ψ = φ ∨ ψ = B.sv φ := by
  rcases B.flag_of_cellOf_one h₁ with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · by_cases hφ : B.sf φ = φ
    · exact .inl hφ
    · exact absurd h₂.symm (B.face_ne hφ)
  · by_cases hφ : B.sf φ = φ
    · exact .inr (by rw [hφ])
    · rw [B.cellOf_sv (by decide)] at h₂
      exact absurd h₂.symm (B.face_ne hφ)

/-- The cell of a vertex. -/
def vertexPoint (φ : Φ) : B.Point := ((some (B.cellOf 0 φ), none, none), none)

/-- The cell of a face. -/
def facePoint (φ : Φ) : B.Point := ((none, none, some (B.cellOf 2 φ)), none)

/-- The middle between the vertex and the face. -/
def cornerMid (φ : Φ) : B.Point := ((some (B.cellOf 0 φ), none, some (B.cellOf 2 φ)), none)

/-- The middle between the vertex and the edge. -/
def vertexMid (φ : Φ) : B.Point := ((some (B.cellOf 0 φ), some (B.cellOf 1 φ), none), none)

/-- The cell of an edge, with an owner. -/
def edgePoint (o : Option (B.Cell 0)) (φ : Φ) : B.Point :=
  ((none, some (B.cellOf 1 φ), none), o)

/-- The middle between the edge and the face, with an owner. -/
def edgeMid (o : Option (B.Cell 0)) (φ : Φ) : B.Point :=
  ((none, some (B.cellOf 1 φ), some (B.cellOf 2 φ)), o)

variable (T F : Set (B.Cell 1))

open Classical in
/-- The owner of the points on an edge, seen from a vertex. -/
def owner (φ : Φ) : Option (B.Cell 0) :=
  if B.cellOf 1 φ ∈ F then none else some (B.cellOf 0 φ)

open Classical in
/-- The fan at a vertex. -/
def vertexFan (v : B.Cell 0) : FanData B.Point Φ where
  apex := ((some v, none, none), none)
  a := B.se
  b := B.sf
  c := B.cornerMid
  j φ := if B.cellOf 1 φ ∈ T then B.vertexMid φ else B.edgePoint (B.owner F φ) φ
  q φ := if B.cellOf 1 φ ∈ T then none else some (B.edgeMid (B.owner F φ) φ)
  inner φ := B.cellOf 1 φ ∈ F ∧ B.sf φ ≠ φ

open Classical in
/-- The fan in a face. -/
def faceFan (f : B.Cell 2) : FanData B.Point Φ where
  apex := ((none, none, some f), none)
  a := B.se
  b := B.sv
  c := B.cornerMid
  j φ := if B.cellOf 1 φ ∈ T then B.edgePoint none φ else B.edgeMid none φ
  q φ := if B.cellOf 1 φ ∈ T then some (B.vertexMid φ) else none
  inner φ := B.cellOf 1 φ ∈ T

variable {B T F}

theorem sv_mem_iff {φ : Φ} {S : Set (B.Cell 1)} : B.cellOf 1 (B.sv φ) ∈ S ↔ B.cellOf 1 φ ∈ S := by
  rw [B.cellOf_sv (by decide)]

/-- **The fan at a vertex is lawful.** -/
theorem isValidOn_vertexFan (hc : B.HasUniqueCorners) (hTF : Disjoint T F)
    (v : B.Cell 0) : (B.vertexFan T F v).IsValidOn {φ | B.cellOf 0 φ = v} where
  a_invol := B.se_se
  b_invol := B.sf_sf
  a_ne := B.se_ne
  b_ne_a φ _ h := B.edge_ne φ (by
    rw [show B.se φ = B.sf φ from h.symm, B.cellOf_sf (by decide)])
  c_a φ := by simp [vertexFan, cornerMid, B.cellOf_se]
  j_b φ := by
    have e₀ : B.cellOf 0 (B.sf φ) = B.cellOf 0 φ := B.cellOf_sf (by decide) φ
    have e₁ : B.cellOf 1 (B.sf φ) = B.cellOf 1 φ := B.cellOf_sf (by decide) φ
    by_cases hT : B.cellOf 1 φ ∈ T <;> by_cases hF : B.cellOf 1 φ ∈ F <;>
      simp [vertexFan, vertexMid, edgePoint, owner, e₀, e₁, hT, hF]
  c_inj φ _ ψ _ h := by
    simp only [vertexFan, cornerMid, Prod.mk.injEq, Option.some.injEq, true_and, and_true] at h
    exact hc φ ψ h.1 h.2
  j_inj φ hφ ψ hψ h := by
    refine B.eq_or_sf_of_cellOf (hφ.trans hψ.symm) ?_
    simp only [vertexFan, vertexMid, edgePoint] at h
    split_ifs at h <;> simp_all
  q_inj φ hφ ψ hψ u h h' := by
    simp only [vertexFan] at h h'
    split_ifs at h h'
    rw [← h'] at h
    simp only [Option.some.injEq, edgeMid, Prod.mk.injEq, true_and] at h
    exact B.eq_of_cellOf (hφ.trans hψ.symm) h.1.1 h.1.2
  c_ne_j φ _ ψ _ h := by
    simp only [vertexFan, cornerMid, vertexMid, edgePoint] at h
    split_ifs at h <;> simp at h
  c_ne_q φ _ ψ _ h := by
    simp only [vertexFan, cornerMid, edgeMid] at h
    split_ifs at h
    simp at h
  j_ne_q φ _ ψ _ h := by
    simp only [vertexFan, vertexMid, edgeMid, edgePoint] at h
    split_ifs at h <;> simp at h
  apex_ne φ _ := by
    refine ⟨by simp [vertexFan, cornerMid], ?_, ?_⟩ <;>
      simp only [vertexFan, vertexMid, edgeMid, edgePoint] <;> split_ifs <;> simp
  inner_b φ h := ⟨by
    show B.cellOf 1 (B.sf φ) ∈ F
    rw [B.cellOf_sf (by decide)]; exact h.1, by
    show B.sf (B.sf φ) ≠ B.sf φ
    rw [B.sf_sf]; exact h.2.symm⟩
  inner_q φ _ h := ⟨h.2, by simp [vertexFan, Set.disjoint_right.1 hTF h.1]⟩

/-- **The fan in a face is lawful.** -/
theorem isValidOn_faceFan (hc : B.HasUniqueCorners) (f : B.Cell 2) :
    (B.faceFan T f).IsValidOn {φ | B.cellOf 2 φ = f} where
  a_invol := B.se_se
  b_invol := B.sv_sv
  a_ne := B.se_ne
  b_ne_a φ _ h := B.edge_ne φ (by
    rw [show B.se φ = B.sv φ from h.symm, B.cellOf_sv (by decide)])
  c_a φ := by simp [faceFan, cornerMid, B.cellOf_se]
  j_b φ := by
    have e₁ : B.cellOf 1 (B.sv φ) = B.cellOf 1 φ := B.cellOf_sv (by decide) φ
    have e₂ : B.cellOf 2 (B.sv φ) = B.cellOf 2 φ := B.cellOf_sv (by decide) φ
    by_cases hT : B.cellOf 1 φ ∈ T <;> simp [faceFan, edgeMid, edgePoint, e₁, e₂, hT]
  c_inj φ _ ψ _ h := by
    simp only [faceFan, cornerMid, Prod.mk.injEq, Option.some.injEq, true_and, and_true] at h
    exact hc φ ψ h.1 h.2
  j_inj φ hφ ψ hψ h := by
    refine B.eq_or_sv_of_cellOf ?_ (hφ.trans hψ.symm)
    simp only [faceFan, edgeMid, edgePoint] at h
    split_ifs at h <;> simp_all
  q_inj φ hφ ψ hψ u h h' := by
    simp only [faceFan] at h h'
    split_ifs at h h'
    rw [← h'] at h
    simp only [Option.some.injEq, vertexMid, Prod.mk.injEq, and_true] at h
    exact B.eq_of_cellOf h.1 h.2 (hφ.trans hψ.symm)
  c_ne_j φ _ ψ _ h := by
    simp only [faceFan, cornerMid, edgeMid, edgePoint] at h
    split_ifs at h <;> simp at h
  c_ne_q φ _ ψ _ h := by
    simp only [faceFan, cornerMid, vertexMid] at h
    split_ifs at h
    simp at h
  j_ne_q φ _ ψ _ h := by
    simp only [faceFan, vertexMid, edgeMid, edgePoint] at h
    split_ifs at h <;> simp at h
  apex_ne φ _ := by
    refine ⟨by simp [faceFan, cornerMid], ?_, ?_⟩ <;>
      simp only [faceFan, vertexMid, edgeMid, edgePoint] <;> split_ifs <;> simp
  inner_b φ h := show B.cellOf 1 (B.sv φ) ∈ T from sv_mem_iff.2 h
  inner_q φ _ h := ⟨B.sv_ne φ, by simp [faceFan, show B.cellOf 1 φ ∈ T from h]⟩

/-- The flags at a vertex are one orbit. -/
theorem mem_pairFlags_vertex {fs : List Φ} {φ₀ φ : Φ} (h : IsOrbitList B.se B.sf fs)
    (h₀ : φ₀ ∈ pairFlags B.se fs) :
    φ ∈ pairFlags B.se fs ↔ B.cellOf 0 φ = B.cellOf 0 φ₀ := by
  rw [h.mem_iff B.se_se B.sf_sf h₀, eq_comm, B.cellOf_eq_iff]
  constructor <;> intro e <;> refine e.mono fun a b hab => ?_
  · exact hab.elim (fun h => .inr (.inl ⟨by decide, h⟩)) fun h => .inr (.inr ⟨by decide, h⟩)
  · rcases hab with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [absurd rfl h, .inl h, .inr h]

/-- The flags in a face are one orbit. -/
theorem mem_pairFlags_face {fs : List Φ} {φ₀ φ : Φ} (h : IsOrbitList B.se B.sv fs)
    (h₀ : φ₀ ∈ pairFlags B.se fs) :
    φ ∈ pairFlags B.se fs ↔ B.cellOf 2 φ = B.cellOf 2 φ₀ := by
  rw [h.mem_iff B.se_se B.sv_sv h₀, eq_comm, B.cellOf_eq_iff]
  constructor <;> intro e <;> refine e.mono fun a b hab => ?_
  · exact hab.elim (fun h => .inr (.inl ⟨by decide, h⟩)) fun h => .inl ⟨by decide, h⟩
  · rcases hab with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
    exacts [.inr h, .inl h, absurd rfl h]

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
