/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FoldSplice
import Canon.Lemmas.Skein.SLnCut.VertexCurves
import Canon.Lemmas.Skein.SLnCut.VertexPatch

/-!
# The edges at a vertex as germs in pushed coordinates

In a window at a vertex the `n` edges, listed by `J`, are read in the coordinates pushed by the
parameter `a` as germs of the time measured from the vertex, and curves in these coordinates are
put back into the edges.

## Main definitions

* `Skein.SLnCut.vertexPatch`: curves in pushed coordinates as edges.
* `Skein.SLnCut.IsVertexGerms`: the edges at a vertex as germs.
* `Skein.SLnCut.HasVertexDrawing`: a web with such curves put into the window.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open WallTangle

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}

/-- The edges `J i` run along the curves `Γ i`, `Φ i` in the coordinates pushed by `a`, at the
time measured from the end `b`; the other edges are those of `e`. -/
def vertexPatch (ψ : Coords → S × ℝ)
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (J : Fin n → Fin nE) (b : Bool)
    (a : ℝ × ℝ) (Γ Φ : Fin n → ℝ → Coords) :
    Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  Function.extend J (fun i t => foldPatch ψ a (Γ i) (Φ i) (depth b t)) e

/-- A window of the web at the vertex `p`, at which the ends `b` of the edges `J i` are: in the
pushed coordinates these are the germs `γ i`, `φ i`, and the set `B` is pushed back into the
window. -/
structure IsVertexGerms (ψ : Coords → S × ℝ) (U : Set Coords) (Kc : Set (S × ℝ))
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (p : S × ℝ) (b : Bool)
    (J : Fin n → Fin nE) (ρ R : ℝ) (N : Set (S × ℝ)) (a : ℝ × ℝ) (γ φ : Fin n → ℝ → Coords)
    (B : Set Coords) : Prop where
  /-- The window. -/
  window : IsVertexWindow c e p b ρ N
  /-- The radius of the changes is positive. -/
  radius_pos : 0 < R
  /-- It is less than that of the window. -/
  lt : R < ρ
  /-- The set is in the window of the sweep. -/
  subset : N ⊆ ψ '' U ∩ interior Kc
  /-- The edges are listed once. -/
  inj : Function.Injective J
  /-- They are those at the vertex. -/
  ends : ∀ j, (endFrame e (j, b)).proj = p ↔ ∃ i, J i = j
  /-- The edges are in the window of the sweep. -/
  mem_window : ∀ i, ∀ t ∈ endTimes b ρ, (e (J i) t).proj ∈ ψ '' U
  /-- The edges in pushed coordinates. -/
  eq : ∀ i, ∀ t ∈ endTimes b ρ, e (J i) t = foldPatch ψ a (γ i) (φ i) (depth b t)
  /-- The set of changes. -/
  mem : ∀ x ∈ B, ψ (pushCoords (-a) x) ∈ N

/-- The web with the curves of `x` put into the window has the drawing `x`. -/
def HasVertexDrawing (ψ : Coords → S × ℝ)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (p : S × ℝ) (b : Bool)
    (J : Fin n → Fin nE) (R : ℝ) (a : ℝ × ℝ) (x : VertexData n) (s : Fin nE → Bool → Fin n)
    (W : FramedWeb (𝓡∂ 2) S n) : Prop :=
  W.frames = webFrames c (spliceEnds e p b R (vertexPatch ψ e J b a x.2.1 x.2.2)) ∧
    W.vertices = webVertices (spliceEnds e p b R (vertexPatch ψ e J b a x.2.1 x.2.2)) ∧
    W.states = webStates (spliceEnds e p b R (vertexPatch ψ e J b a x.2.1 x.2.2)) s

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The patched edge runs along its curve. -/
theorem vertexPatch_apply (ψ : Coords → S × ℝ)
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {J : Fin n → Fin nE}
    (hJ : Function.Injective J) (b : Bool) (a : ℝ × ℝ) (Γ Φ : Fin n → ℝ → Coords) (i : Fin n) :
    vertexPatch ψ e J b a Γ Φ (J i) = fun t => foldPatch ψ a (Γ i) (Φ i) (depth b t) :=
  hJ.extend_apply _ _ i

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The germs put back give the web. -/
theorem IsVertexGerms.spliceEnds_germs {ψ : Coords → S × ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {p : S × ℝ} {b : Bool}
    {J : Fin n → Fin nE} {ρ R : ℝ} {N : Set (S × ℝ)} {a : ℝ × ℝ} {γ φ : Fin n → ℝ → Coords}
    {B : Set Coords} (h : IsVertexGerms ψ U Kc c e p b J ρ R N a γ φ B) :
    spliceEnds e p b R (vertexPatch ψ e J b a γ φ) = e := by
  funext j t
  unfold spliceEnds
  split_ifs with hj
  · obtain ⟨i, rfl⟩ := (h.ends j).1 hj.1
    rw [vertexPatch_apply ψ h.inj]
    exact (h.eq i t ⟨hj.2.1, show depth b t < ρ from lt_trans hj.2.2 h.lt⟩).symm
  · rfl

end Skein.SLnCut
