/-
The induction on the number of arcs for the relabelling relation of a quantum trace.
-/
import Canon.Lemmas.QuantumTrace.Reindex.Defect
import Canon.Lemmas.QuantumTrace.Reindex.Enlarge
import Canon.Lemmas.QuantumTrace.Reindex.Links
import Canon.Lemmas.QuantumTrace.Reindex.RelTransport
import Canon.Lemmas.Surface.IdealTriangulationBoundary

/-!
# The relabelling relation, by induction on the number of arcs

Let `lam` and `lam'` be face-homotopic smooth ideal triangulations of an oriented surface, the
faces and edges of `lam'` being those of `lam` re-indexed.  The *relabelling relation* says
that a quantum trace takes, at the class of every stated tangle, values for `lam'` and for
`lam` which correspond under the relabelling map of the Chekhov–Fock algebras: the relabelling
defect `Skein.IsQuantumTrace.relabelDefect` vanishes.

By `Skein.IsQuantumTrace.coe_apply_mk_eq_relabel_of_forall_ofSideEquiv` it is enough to prove
this for *flat* pairs, where the surface is glued affinely from the triangles of `lam`.  For
these the relation is proved by induction on the number of arcs of the tangle.  A tangle
without arcs is a framed link, for which the relation holds
(`Skein.IsQuantumTrace.coe_apply_mk_ofParam_eq_relabel_of_fin_zero`).  A tangle with arcs has
either two ends over two different boundary edges, or all its ends over one boundary edge.
This file reduces the relation to the two corresponding steps:

* the *cap step*: the relation for the tangles with `m` arcs implies the relation for the
  tangles with `m + 1` arcs which have two ends over two different boundary edges;
* the *ear step*: the relation for the tangles with `m + 1` arcs which have two ends over two
  different boundary edges implies the relation for the tangles with `m + 1` arcs all of whose
  ends lie over one boundary edge.

## Main definitions and statements

* `Skein.StatedTangle.exists_eq_ofParam`: every stated tangle is the stated tangle of a
  parametrisation.
* `Skein.IsTangleParam.exists_ends_over_edges`: the two cases for the ends of a tangle with
  arcs.
* `Skein.IsQuantumTrace.RelabelsArcs`: the relabelling relation for the tangles with `m` arcs
  of flat pairs, the arcs being subject to a condition.
* `Skein.IsQuantumTrace.relabelsArcs_of_steps`: the induction.
* `Skein.IsQuantumTrace.coe_apply_mk_eq_relabel_of_steps`: the relabelling relation for all
  face-homotopic smooth pairs and all stated tangles, from the two steps.
-/

open scoped Manifold ContDiff
open Set MulOpposite

noncomputable section

universe u v t

namespace Skein

open Surface Surface.IdealTriangulation

/-- Every stated tangle is the stated tangle of a parametrisation of its bands, with the states
of the ends of the arcs. -/
theorem StatedTangle.exists_eq_ofParam {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] {X : Set S} {L : Type*} (K : StatedTangle I X L) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (hp : IsTangleParam I X c a) (st : Fin m → Bool → L), K = StatedTangle.ofParam hp st := by
  obtain ⟨n, m, c, a, st, hp, hB, he⟩ := K.2
  exact ⟨n, m, c, a, hp, st, Subtype.ext (Prod.ext hB he)⟩

/-- **The ends of a tangle with arcs lie over two different boundary edges, or all over one.**
For a tangle with at least one arc in a triangulated surface, either two of the ends of its
arcs lie over two different boundary edges of the triangulation, or all the ends of its arcs
lie over one boundary edge. -/
theorem IsTangleParam.exists_ends_over_edges {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*} (lam : IdealTriangulation S F E)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin (m + 1) → ℝ × ℝ → S × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) :
    (∃ (q₁ q₂ : Fin (m + 1) × Bool) (e₁ e₂ : E), e₁ ≠ e₂ ∧ lam.IsBoundaryEdge e₁ ∧
        lam.IsBoundaryEdge e₂ ∧ (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet e₁ ∧
        (a q₂.1 (endParam q₂.2, 0)).1 ∈ lam.edgeSet e₂) ∨
      ∃ e : E, lam.IsBoundaryEdge e ∧
        ∀ q : Fin (m + 1) × Bool, (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet e := by
  have hend : ∀ q : Fin (m + 1) × Bool, ∃ e : E, lam.IsBoundaryEdge e ∧
      (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet e := fun q => by
    have hq := (hp.2.1 q.1 _ (endParam_mem q.2) 0 ⟨by norm_num, by norm_num⟩).1
    rw [lam.boundary_eq_iUnion_edgeSet] at hq
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 hq
    exact ⟨e, he, hx⟩
  choose e he hmem using hend
  by_cases hall : ∀ q, e q = e (0, false)
  · exact Or.inr ⟨e (0, false), he _, fun q => hall q ▸ hmem q⟩
  · obtain ⟨q, hq⟩ := not_forall.1 hall
    exact Or.inl ⟨q, (0, false), e q, e (0, false), hq, he q, he _, hmem q, hmem _⟩

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)))

/-- The family `Tr` of traces *relabels the tangles with `m` arcs subject to `P`*: for every
pair of face-homotopic smooth ideal triangulations `lam`, `lam'` of an oriented surface, the
first one flat, whose faces and edges correspond through `τ`, `r` and `σ`, and for every
tangle of the surface with `m` arcs whose arcs `a` satisfy `P lam a`, the relabelling defect of
`Tr` vanishes at the tangle with every state: the value of `Tr` for `lam'` is the image of its
value for `lam` under the relabelling map of the Chekhov–Fock algebras. -/
def RelabelsArcs (m : ℕ)
    (P : ∀ {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t},
      IdealTriangulation S F E → (Fin m → ℝ × ℝ → S × ℝ) → Prop) : Prop :=
  ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F F' : Type v)
    (E E' : Type t) [Fintype F] [Fintype F'] (lam : IdealTriangulation S F E)
    (lam' : IdealTriangulation S F' E') (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k)),
    lam.IsFlat o → lam.IsFaceHomotopic lam' τ r →
    ∀ (n : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a), P lam a →
      ∀ st : Fin m → Bool → ℤˣ,
        relabelDefect Tr h h' σ τ r hside (StatedTangle.ofParam hp st) = 0

variable {Tr}

/-- **The relabelling relation for tangles without arcs.**  A quantum trace relabels the
tangles without arcs: they are framed links. -/
theorem relabelsArcs_zero (hTr : IsQuantumTrace w Tr) : RelabelsArcs Tr 0 fun _ _ => True := by
  intro S _ _ _ o F F' E E' _ _ lam lam' h h' σ τ r hside _ hhom n c a hp _ st
  exact relabelDefect_eq_zero_iff.2
    (hTr.coe_apply_mk_ofParam_eq_relabel_of_fin_zero h h' σ τ r hside hhom hp st)

/-- **The induction on the number of arcs.**  Suppose that, for a quantum trace,

* (cap step) if the tangles with `m` arcs are relabelled, then so are the tangles with `m + 1`
  arcs that have two ends over two different boundary edges of the first triangulation;
* (ear step) if the tangles with `m + 1` arcs that have two ends over two different boundary
  edges are relabelled, then so are the tangles with `m + 1` arcs all of whose ends lie over
  one boundary edge.

Then the tangles with any number of arcs are relabelled. -/
theorem relabelsArcs_of_steps (hTr : IsQuantumTrace w Tr)
    (hcap : ∀ m : ℕ, RelabelsArcs Tr m (fun _ _ => True) →
      RelabelsArcs Tr (m + 1) fun lam a =>
        ∃ (q₁ q₂ : Fin (m + 1) × Bool) (e₁ e₂ : _), e₁ ≠ e₂ ∧ lam.IsBoundaryEdge e₁ ∧
          lam.IsBoundaryEdge e₂ ∧ (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet e₁ ∧
          (a q₂.1 (endParam q₂.2, 0)).1 ∈ lam.edgeSet e₂)
    (hear : ∀ m : ℕ,
      (RelabelsArcs Tr (m + 1) fun lam a =>
        ∃ (q₁ q₂ : Fin (m + 1) × Bool) (e₁ e₂ : _), e₁ ≠ e₂ ∧ lam.IsBoundaryEdge e₁ ∧
          lam.IsBoundaryEdge e₂ ∧ (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet e₁ ∧
          (a q₂.1 (endParam q₂.2, 0)).1 ∈ lam.edgeSet e₂) →
      RelabelsArcs Tr (m + 1) fun lam a =>
        ∃ e : _, lam.IsBoundaryEdge e ∧
          ∀ q : Fin (m + 1) × Bool, (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet e)
    (m : ℕ) : RelabelsArcs Tr m fun _ _ => True := by
  induction m with
  | zero => exact relabelsArcs_zero hTr
  | succ m ih =>
    intro S _ _ _ o F F' E E' _ _ lam lam' h h' σ τ r hside hflat hhom n c a hp _ st
    rcases hp.exists_ends_over_edges lam with h2 | h1
    · exact hcap m ih S o F F' E E' lam lam' h h' σ τ r hside hflat hhom n c a hp h2 st
    · exact hear m (hcap m ih) S o F F' E E' lam lam' h h' σ τ r hside hflat hhom n c a hp h1 st

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F F' : Type v} {E E' : Type t}
  [Fintype F] [Fintype F'] {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}

/-- **The relabelling relation for flat pairs, from the two steps.**  Under the cap step and
the ear step of `Skein.IsQuantumTrace.relabelsArcs_of_steps`, the relabelling defect of a
quantum trace vanishes at every stated tangle, for every pair of face-homotopic smooth ideal
triangulations the first of which is flat. -/
theorem relabelDefect_eq_zero_of_isFlat_of_steps (hTr : IsQuantumTrace w Tr)
    (hcap : ∀ m : ℕ, RelabelsArcs Tr m (fun _ _ => True) →
      RelabelsArcs Tr (m + 1) fun lam a =>
        ∃ (q₁ q₂ : Fin (m + 1) × Bool) (e₁ e₂ : _), e₁ ≠ e₂ ∧ lam.IsBoundaryEdge e₁ ∧
          lam.IsBoundaryEdge e₂ ∧ (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet e₁ ∧
          (a q₂.1 (endParam q₂.2, 0)).1 ∈ lam.edgeSet e₂)
    (hear : ∀ m : ℕ,
      (RelabelsArcs Tr (m + 1) fun lam a =>
        ∃ (q₁ q₂ : Fin (m + 1) × Bool) (e₁ e₂ : _), e₁ ≠ e₂ ∧ lam.IsBoundaryEdge e₁ ∧
          lam.IsBoundaryEdge e₂ ∧ (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet e₁ ∧
          (a q₂.1 (endParam q₂.2, 0)).1 ∈ lam.edgeSet e₂) →
      RelabelsArcs Tr (m + 1) fun lam a =>
        ∃ e : _, lam.IsBoundaryEdge e ∧
          ∀ q : Fin (m + 1) × Bool, (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet e)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E') (τ : F ≃ F')
    (r : F → Fin 3) (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hflat : lam.IsFlat o) (hhom : lam.IsFaceHomotopic lam' τ r)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) : relabelDefect Tr h h' σ τ r hside K = 0 := by
  obtain ⟨n, m, c, a, hp, st, rfl⟩ := K.exists_eq_ofParam
  exact relabelsArcs_of_steps hTr hcap hear m S o F F' E E' lam lam' h h' σ τ r hside hflat hhom
    n c a hp trivial st

/-- **The relabelling relation, from the two steps.**  Under the cap step and the ear step of
`Skein.IsQuantumTrace.relabelsArcs_of_steps`, a quantum trace takes at the class of every
stated tangle, for two face-homotopic smooth ideal triangulations `lam`, `lam'` of an oriented
surface, values which correspond under the relabelling map of the Chekhov–Fock algebras. -/
theorem coe_apply_mk_eq_relabel_of_steps (hTr : IsQuantumTrace w Tr)
    (hcap : ∀ m : ℕ, RelabelsArcs Tr m (fun _ _ => True) →
      RelabelsArcs Tr (m + 1) fun lam a =>
        ∃ (q₁ q₂ : Fin (m + 1) × Bool) (e₁ e₂ : _), e₁ ≠ e₂ ∧ lam.IsBoundaryEdge e₁ ∧
          lam.IsBoundaryEdge e₂ ∧ (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet e₁ ∧
          (a q₂.1 (endParam q₂.2, 0)).1 ∈ lam.edgeSet e₂)
    (hear : ∀ m : ℕ,
      (RelabelsArcs Tr (m + 1) fun lam a =>
        ∃ (q₁ q₂ : Fin (m + 1) × Bool) (e₁ e₂ : _), e₁ ≠ e₂ ∧ lam.IsBoundaryEdge e₁ ∧
          lam.IsBoundaryEdge e₂ ∧ (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet e₁ ∧
          (a q₂.1 (endParam q₂.2, 0)).1 ∈ lam.edgeSet e₂) →
      RelabelsArcs Tr (m + 1) fun lam a =>
        ∃ e : _, lam.IsBoundaryEdge e ∧
          ∀ q : Fin (m + 1) × Bool, (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet e)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E') (τ : F ≃ F')
    (r : F → Fin 3) (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hhom : lam.IsFaceHomotopic lam' τ r) (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    (Tr S o F' E' lam' h' (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)) :
        ChekhovFock R w lam'.side) =
      ChekhovFock.relabel w lam.side lam'.side σ τ r hside
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)) :
          ChekhovFock R w lam.side) :=
  hTr.coe_apply_mk_eq_relabel_of_forall_ofSideEquiv
    (fun _ _ _ _ hsurj _ h₀' σ τ r hside₀ hhom₀ K₀ =>
      relabelDefect_eq_zero_iff.1 (relabelDefect_eq_zero_of_isFlat_of_steps hTr hcap hear _ h₀'
        σ τ r hside₀ (isFlat_ofSideEquiv _ hsurj) hhom₀ K₀))
    h h' σ τ r hside hhom K

end IsQuantumTrace

end Skein
