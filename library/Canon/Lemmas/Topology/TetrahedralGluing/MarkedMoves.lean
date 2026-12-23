/-
The four moves on gluings with marked vertices.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Bipyramid
import Canon.Lemmas.Topology.TetrahedralGluing.FourMoves
import Canon.Lemmas.Topology.TetrahedralGluing.Surgery

/-!
# The four moves with marked vertices

A gluing carries marks at corners of its tetrahedra, which stand for the vertices that a sequence
of moves must keep.  A 2–3 move keeps the marks of the five vertices of its bipyramid; a 1–4 move
acts on one of several tetrahedra and its new vertex is never marked, so that a 4–1 move never
deletes a marked vertex.
-/

open Equiv

namespace TetrahedralGluing

/-- A gluing of tetrahedra with marked corners. -/
structure MarkedGluing where
  /-- The tetrahedra. -/
  {index : Type}
  /-- The gluing. -/
  gluing : TetrahedralGluing index
  /-- The marked corners. -/
  mark : index × Fin 4 → Prop

namespace Patch

variable {α B τ : Type}

/-- The gluing assembled from a patch, with marks in the patch and outside it. -/
def withMarks (P : Patch α B) (C : Context τ B) (m : τ × Fin 4 → Prop) (μ : α × Fin 4 → Prop) :
    MarkedGluing where
  gluing := P.assemble C
  mark c := Sum.elim (fun t => m (t, c.2)) (fun i => μ (i, c.2)) c.1

/-- The five vertices of two tetrahedra with a common face: the three of the face, then the two
apices. -/
def twoVertex (c : Fin 2 × Fin 4) : Fin 5 :=
  if c.2 = 3 then (if c.1 = 0 then 3 else 4) else c.2.castSucc

/-- The five vertices of three tetrahedra around an axis, numbered as those of the two. -/
def threeVertex (c : Fin 3 × Fin 4) : Fin 5 :=
  if c.2 = 3 then 3 else if c.2 = c.1.castSucc then 4 else c.2.castSucc

/-- The four vertices of a tetrahedron among five. -/
def oneVertex (c : Fin 1 × Fin 4) : Fin 5 :=
  c.2.castSucc

/-- The five vertices of the cones over the faces of a tetrahedron, the centre the last. -/
def fourVertex (c : Fin 4 × Fin 4) : Fin 5 :=
  if c.2 = c.1 then 4 else c.2.castSucc

end Patch

open Patch in
/-- One of the four moves or a relabelling, with the marks kept. -/
inductive MarkedStep : MarkedGluing → MarkedGluing → Prop
  /-- A renaming of the tetrahedra and their corners. -/
  | relabel {σ σ' : Type} (K : TetrahedralGluing σ) (m : σ × Fin 4 → Prop) (e : σ ≃ σ')
      (π : σ → Perm (Fin 4)) (m' : σ' × Fin 4 → Prop)
      (h : ∀ c : σ × Fin 4, m' (e c.1, π c.1 c.2) ↔ m c) :
      MarkedStep ⟨K, m⟩ ⟨K.relabel e π, m'⟩
  /-- A 2–3 move. -/
  | twoThree {τ : Type} (C : Context τ (Fin 2 × Fin 3)) (m : τ × Fin 4 → Prop)
      (μ : Fin 5 → Prop) :
      MarkedStep (twoBipyramid.withMarks C m (μ ∘ twoVertex))
        (threeBipyramid.withMarks C m (μ ∘ threeVertex))
  /-- A 1–4 move at one of several tetrahedra and a vertex that is not marked. -/
  | oneFour {τ : Type} [Nonempty τ] (C : Context τ (Fin 4)) (m : τ × Fin 4 → Prop) (μ : Fin 5 → Prop)
      (h : ¬μ 4) :
      MarkedStep (tetrahedron.withMarks C m (μ ∘ oneVertex))
        (coneTetrahedra.withMarks C m (μ ∘ fourVertex))

/-- The marked gluings are joined by the four moves, none deleting a marked vertex. -/
def MarkedEquivalent : MarkedGluing → MarkedGluing → Prop :=
  Relation.EqvGen MarkedStep

namespace MarkedEquivalent

variable {X Y Z : MarkedGluing}

/-- Every marked gluing is equivalent to itself. -/
@[refl]
theorem refl (X : MarkedGluing) : MarkedEquivalent X X :=
  Relation.EqvGen.refl X

/-- Equivalence of marked gluings is symmetric. -/
theorem symm (h : MarkedEquivalent X Y) : MarkedEquivalent Y X :=
  Relation.EqvGen.symm _ _ h

/-- Equivalence of marked gluings is transitive. -/
theorem trans (h : MarkedEquivalent X Y) (h' : MarkedEquivalent Y Z) : MarkedEquivalent X Z :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A bijection of the tetrahedra and relabellings carrying gluing and marks give equivalent
marked gluings. -/
theorem of_iso {σ σ' : Type} {K : TetrahedralGluing σ} {L : TetrahedralGluing σ'}
    {m : σ × Fin 4 → Prop} {m' : σ' × Fin 4 → Prop} (e : σ ≃ σ') (π : σ → Perm (Fin 4))
    (h : ∀ f : σ × Fin 4,
      L.partner (e f.1, π f.1 f.2) = (e (K.partner f).1, π (K.partner f).1 (K.partner f).2) ∧
        L.vertexMap (e f.1, π f.1 f.2) = π (K.partner f).1 * K.vertexMap f * (π f.1)⁻¹)
    (hm : ∀ c : σ × Fin 4, m' (e c.1, π c.1 c.2) ↔ m c) :
    MarkedEquivalent ⟨K, m⟩ ⟨L, m'⟩ := by
  have hL : L = K.relabel e π := by
    refine Patch.gluing_ext (fun f => ?_) fun f => ?_
    all_goals
      obtain ⟨h1, h2⟩ := h (e.symm f.1, (π (e.symm f.1))⁻¹ f.2)
      simp only [e.apply_symm_apply, Perm.coe_inv, Equiv.apply_symm_apply] at h1 h2
    · simpa [TetrahedralGluing.relabel] using h1
    · simpa [TetrahedralGluing.relabel] using h2
  rw [hL]
  exact Relation.EqvGen.rel _ _ (.relabel K m e π m' hm)

/-- Renaming the tetrahedra of a marked gluing gives an equivalent one. -/
theorem reindex {σ σ' : Type} (K : TetrahedralGluing σ) (m : σ × Fin 4 → Prop) (e : σ ≃ σ') :
    MarkedEquivalent ⟨K, m⟩ ⟨K.reindex e, fun c => m (e.symm c.1, c.2)⟩ :=
  of_iso e (fun _ => 1) (fun f => by simp [TetrahedralGluing.reindex]) fun c => by simp

end MarkedEquivalent

namespace Patch

variable {α α' α'' B : Type}

/-- Patches with marks exchanged by the four moves in every marked surrounding. -/
def MarkedEquivalent (P : Patch α B) (μ : α × Fin 4 → Prop) (Q : Patch α' B)
    (ν : α' × Fin 4 → Prop) : Prop :=
  ∀ (τ : Type) (C : Context τ B) (m : τ × Fin 4 → Prop),
    TetrahedralGluing.MarkedEquivalent (P.withMarks C m μ) (Q.withMarks C m ν)

variable {P : Patch α B} {Q : Patch α' B} {R : Patch α'' B} {μ : α × Fin 4 → Prop}
  {ν : α' × Fin 4 → Prop} {ρ : α'' × Fin 4 → Prop}

/-- Exchange of marked patches is transitive. -/
theorem MarkedEquivalent.trans (h : P.MarkedEquivalent μ Q ν) (h' : Q.MarkedEquivalent ν R ρ) :
    P.MarkedEquivalent μ R ρ :=
  fun τ C m => (h τ C m).trans (h' τ C m)

/-- Exchange of marked patches is symmetric. -/
theorem MarkedEquivalent.symm (h : P.MarkedEquivalent μ Q ν) : Q.MarkedEquivalent ν P μ :=
  fun τ C m => (h τ C m).symm

/-- A bijection of the tetrahedra and relabellings carrying patch and marks give exchangeable
patches. -/
theorem MarkedEquivalent.of_iso (e : α ≃ α') (π : α → Perm (Fin 4))
    (h : let r : α × Fin 4 ⊕ B → (α' × Fin 4 ⊕ B) × Perm (Fin 4) :=
        Sum.elim (fun f => (.inl (e f.1, π f.1 f.2), π f.1)) fun b => (.inr b, 1)
      ∀ f : α × Fin 4, Q.partner (r (.inl f)).1 = (r (P.partner (.inl f))).1 ∧
        Q.map (r (.inl f)).1 = (r (P.partner (.inl f))).2 * P.map (.inl f) * (π f.1)⁻¹)
    (hm : ∀ c : α × Fin 4, ν (e c.1, π c.1 c.2) ↔ μ c) : P.MarkedEquivalent μ Q ν := by
  intro τ C m
  refine TetrahedralGluing.MarkedEquivalent.of_iso ((Equiv.refl τ).sumCongr e)
    (Sum.elim (fun _ => 1) π) (iso_assemble h C) ?_
  rintro ⟨t | i, a⟩
  · rfl
  · exact hm (i, a)

end Patch

end TetrahedralGluing
