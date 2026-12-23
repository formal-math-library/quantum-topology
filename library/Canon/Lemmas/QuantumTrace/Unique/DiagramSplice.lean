/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram

/-!
# Changing a diagram along a window of one curve

A diagram of a tangle over a triangulated surface (`Skein.IsTangleDiagram`) stays a diagram
when one of its curves is changed along a window of its parameters, if the new piece stays in
a region of the face which the rest of the diagram does not enter and has itself only finitely
many transverse double points and no triple point.  This is how a curl is added to a diagram.

## Main results

* `Skein.IsFaceStrand.of_eventuallyEq_or`, `Skein.IsFaceLoop.of_eventuallyEq_or`: a regular
  strand, or a regular closed curve, changed near some times to a regular curve of the open
  triangle.
* `Skein.IsTangleDiagram.of_splice`: the crossing conditions of the changed diagram.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}

/-- A point of the plane of barycentric coordinates with positive coordinates is a point of the
ideal triangle. -/
theorem mem_idealTriangle_of_pos {p : Fin 3 → ℝ} (hsum : p 0 + p 1 + p 2 = 1)
    (hpos : ∀ i, 0 < p i) : p ∈ Surface.idealTriangle := by
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  refine ⟨⟨fun i => (hpos i).le, ?_⟩, fun i => ?_⟩
  · rw [Fin.sum_univ_three]
    exact hsum
  · fin_cases i
    · exact (show p 0 < 1 by linarith).ne
    · exact (show p 1 < 1 by linarith).ne
    · exact (show p 2 < 1 by linarith).ne

/-- **A strand changed near some times.**  Let the smooth curve `z` of barycentric coordinates
agree, near every time, with a regular strand of a face, or be at this time, which is then
not an end, a regular curve with positive barycentric coordinates.  Then `z` is a regular strand
of the face. -/
theorem IsFaceStrand.of_eventuallyEq_or {side : F → Fin 3 → E} {f : F} {x z : ℝ → Fin 3 → ℝ}
    (hx : IsFaceStrand side f x) (hz : ∀ i, ContDiff ℝ ∞ fun τ => z τ i)
    (h : ∀ τ, z =ᶠ[𝓝 τ] x ∨ (0 < τ ∧ τ < 1 ∧ z τ 0 + z τ 1 + z τ 2 = 1 ∧ (∀ i, 0 < z τ i) ∧
      ∃ i, deriv (fun s => z s i) τ ≠ 0)) :
    IsFaceStrand side f z := by
  refine ⟨hz, fun τ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun j hj => ?_,
    fun j hj => ?_⟩
  · rcases h τ with he | ⟨-, -, hs, -, -⟩
    · rw [he.eq_of_nhds]
      exact hx.sum_eq τ
    · exact hs
  · rcases h τ with he | ⟨-, -, hs, hp, -⟩
    · rw [he.eq_of_nhds]
      exact hx.mem τ hτ
    · exact mem_idealTriangle_of_pos hs hp
  · rcases h τ with he | ⟨-, -, -, -, hr⟩
    · obtain ⟨i, hi⟩ := hx.deriv_ne τ hτ
      refine ⟨i, ?_⟩
      have hev : (fun s => z s i) =ᶠ[𝓝 τ] fun s => x s i := he.mono fun s hs => congrFun hs i
      rwa [hev.deriv_eq]
    · exact hr
  · rcases h τ with he | ⟨h0, h1, -, hp, -⟩
    · rw [he.eq_of_nhds]
      exact hx.eq_zero_iff τ hτ
    · constructor
      · rintro ⟨j, hj⟩
        exact absurd hj (hp j).ne'
      · rintro (rfl | rfl)
        · exact absurd h0 (lt_irrefl _)
        · exact absurd h1 (lt_irrefl _)
  · rcases h 0 with he | ⟨h0, -⟩
    · rw [he.eq_of_nhds] at hj
      exact hx.boundary₀ j hj
    · exact absurd h0 (lt_irrefl _)
  · rcases h 1 with he | ⟨-, h1, -⟩
    · rw [he.eq_of_nhds] at hj
      exact hx.boundary₁ j hj
    · exact absurd h1 (lt_irrefl _)

/-- **A closed curve changed near some times.**  Let the smooth curve `z` of barycentric
coordinates, of period `1`, agree near every time with a regular closed curve of the open
triangle, or be at this time a regular curve with positive barycentric coordinates.  Then `z`
is a regular closed curve of the open triangle. -/
theorem IsFaceLoop.of_eventuallyEq_or {y z : ℝ → Fin 3 → ℝ} (hy : IsFaceLoop y)
    (hz : ∀ i, ContDiff ℝ ∞ fun τ => z τ i) (hper : ∀ τ, z (τ + 1) = z τ)
    (h : ∀ τ, z =ᶠ[𝓝 τ] y ∨ (z τ 0 + z τ 1 + z τ 2 = 1 ∧ (∀ i, 0 < z τ i) ∧
      ∃ i, deriv (fun s => z s i) τ ≠ 0)) :
    IsFaceLoop z := by
  refine ⟨hz, fun τ => ?_, fun τ i => ?_, hper, fun τ => ?_⟩
  · rcases h τ with he | ⟨hs, -, -⟩
    · rw [he.eq_of_nhds]
      exact hy.sum_eq τ
    · exact hs
  · rcases h τ with he | ⟨-, hp, -⟩
    · rw [he.eq_of_nhds]
      exact hy.pos τ i
    · exact hp i
  · rcases h τ with he | ⟨-, -, hr⟩
    · obtain ⟨i, hi⟩ := hy.deriv_ne τ
      refine ⟨i, ?_⟩
      have hev : (fun s => z s i) =ᶠ[𝓝 τ] fun s => y s i := he.mono fun s hs => congrFun hs i
      rwa [hev.deriv_eq]
    · exact hr

variable {lam : Surface.IdealTriangulation S F E} {g : Fin n → F}
  {y y' : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x x' : Fin m → ℝ → Fin 3 → ℝ}

/-- **A diagram changed along a window of one curve.**  Let the curves `y'`, `x'` be regular
closed curves and collared regular strands of the faces of a diagram `y`, `x`, which agree with
the curves of the diagram near every time outside a set `W` of times of the curve `k₀`.  If
the diagram enters the set `U` of barycentric points of the face of `k₀` only along `W`, the
new curve `k₀` stays in `U` along `W`, and its piece along `W` has finitely many double points,
with independent velocities, and no triple point, then the new curves form a diagram. -/
theorem IsTangleDiagram.of_splice (hd : IsTangleDiagram lam g y f x)
    (hloop : ∀ i, IsFaceLoop (y' i)) (hstrand : ∀ j, IsFaceStrand lam.side (f j) (x' j))
    (hcollar : ∀ (j : Fin m) (b : Bool), ∃ (k : Fin 3) (t c δ : ℝ), 0 < c ∧ 0 < δ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
        x' j τ = Surface.collarPoint k t (c * |τ - endParam b|))
    (k₀ : Fin n ⊕ Fin m) {W : Set ℝ}
    (hoff : ∀ k τ, τ ∈ diagramDom n m k → (k = k₀ → τ ∉ W) →
      diagramCurve y' x' k =ᶠ[𝓝 τ] diagramCurve y x k)
    {U : Set (Fin 3 → ℝ)}
    (hU : ∀ k τ, τ ∈ diagramDom n m k → diagramFace g f k = diagramFace g f k₀ →
      diagramCurve y x k τ ∈ U → k = k₀ ∧ τ ∈ W)
    (hzU : ∀ τ ∈ W, diagramCurve y' x' k₀ τ ∈ U)
    (hfin : {P | ∃ τ ∈ W, ∃ τ' ∈ W, τ ≠ τ' ∧ diagramCurve y' x' k₀ τ = P ∧
      diagramCurve y' x' k₀ τ' = P}.Finite)
    (htr : ∀ τ ∈ W, ∀ τ' ∈ W, τ ≠ τ' → diagramCurve y' x' k₀ τ = diagramCurve y' x' k₀ τ' →
      LinearIndependent ℝ
        ![deriv (diagramCurve y' x' k₀) τ, deriv (diagramCurve y' x' k₀) τ'])
    (hdbl : ∀ τ ∈ W, ∀ τ' ∈ W, ∀ τ'' ∈ W,
      diagramCurve y' x' k₀ τ = diagramCurve y' x' k₀ τ' →
      diagramCurve y' x' k₀ τ' = diagramCurve y' x' k₀ τ'' → τ = τ' ∨ τ' = τ'' ∨ τ = τ'') :
    IsTangleDiagram lam g y' f x' := by
  -- off the window the values are the old ones
  have hval : ∀ k τ, τ ∈ diagramDom n m k → ¬(k = k₀ ∧ τ ∈ W) →
      diagramCurve y' x' k τ = diagramCurve y x k τ := fun k τ hτ hW =>
    (hoff k τ hτ fun hk hτW => hW ⟨hk, hτW⟩).eq_of_nhds
  have hder : ∀ k τ, τ ∈ diagramDom n m k → ¬(k = k₀ ∧ τ ∈ W) →
      deriv (diagramCurve y' x' k) τ = deriv (diagramCurve y x k) τ := fun k τ hτ hW =>
    (hoff k τ hτ fun hk hτW => hW ⟨hk, hτW⟩).deriv_eq
  -- a point of the window meets no point off the window
  have hmix : ∀ k k' τ τ', τ' ∈ diagramDom n m k' →
      diagramFace g f k = diagramFace g f k' →
      diagramCurve y' x' k τ = diagramCurve y' x' k' τ' → (k = k₀ ∧ τ ∈ W) →
      k' = k₀ ∧ τ' ∈ W := by
    rintro k k' τ τ' hτ' hface heq ⟨rfl, hτW⟩
    by_contra hc
    rw [hval k' τ' hτ' hc] at heq
    exact hc (hU k' τ' hτ' hface.symm (heq ▸ hzU τ hτW))
  refine ⟨hloop, hstrand, hcollar, ?_, ?_, ?_⟩
  · -- finitely many crossings
    refine (hd.finite.union (hfin.image fun P => (diagramFace g f k₀, P))).subset ?_
    rintro P ⟨k, k', τ, τ', hτ, hτ', hne, hP, hP'⟩
    have hface : diagramFace g f k = diagramFace g f k' :=
      congrArg Prod.fst (hP.trans hP'.symm)
    have heq : diagramCurve y' x' k τ = diagramCurve y' x' k' τ' :=
      congrArg Prod.snd (hP.trans hP'.symm)
    by_cases hW : k = k₀ ∧ τ ∈ W
    · obtain ⟨hk', hτ'W⟩ := hmix k k' τ τ' hτ' hface heq hW
      obtain ⟨hk, hτW⟩ := hW
      rw [hk] at hP heq
      rw [hk'] at heq
      refine Or.inr ⟨diagramCurve y' x' k₀ τ, ⟨τ, hτW, τ', hτ'W, ?_, rfl, heq.symm⟩, hP⟩
      rintro rfl
      exact hne (by rw [hk, hk'])
    · have hW' : ¬(k' = k₀ ∧ τ' ∈ W) := fun h =>
        hW (hmix k' k τ' τ hτ hface.symm heq.symm h)
      refine Or.inl ⟨k, k', τ, τ', hτ, hτ', hne, ?_, ?_⟩
      · rw [← hval k τ hτ hW]
        exact hP
      · rw [← hval k' τ' hτ' hW']
        exact hP'
  · -- independent velocities at the crossings
    intro k k' τ τ' hτ hτ' hne hface heq
    by_cases hW : k = k₀ ∧ τ ∈ W
    · obtain ⟨hk', hτ'W⟩ := hmix k k' τ τ' hτ' hface heq hW
      obtain ⟨hk, hτW⟩ := hW
      rw [hk, hk'] at heq ⊢
      refine htr τ hτW τ' hτ'W ?_ heq
      rintro rfl
      exact hne (by rw [hk, hk'])
    · have hW' : ¬(k' = k₀ ∧ τ' ∈ W) := fun h =>
        hW (hmix k' k τ' τ hτ hface.symm heq.symm h)
      rw [hder k τ hτ hW, hder k' τ' hτ' hW']
      rw [hval k τ hτ hW, hval k' τ' hτ' hW'] at heq
      exact hd.transverse k k' τ τ' hτ hτ' hne hface heq
  · -- no triple point
    intro k k' k'' τ τ' τ'' hτ hτ' hτ'' hface hface' heq heq'
    by_cases hW : k = k₀ ∧ τ ∈ W
    · obtain ⟨hk', hτ'W⟩ := hmix k k' τ τ' hτ' hface heq hW
      obtain ⟨hk'', hτ''W⟩ := hmix k' k'' τ' τ'' hτ'' hface' heq' ⟨hk', hτ'W⟩
      obtain ⟨hk, hτW⟩ := hW
      rw [hk, hk'] at heq
      rw [hk', hk''] at heq'
      rcases hdbl τ hτW τ' hτ'W τ'' hτ''W heq heq' with h | h | h
      · exact Or.inl (by rw [h, hk, hk'])
      · exact Or.inr (Or.inl (by rw [h, hk', hk'']))
      · exact Or.inr (Or.inr (by rw [h, hk, hk'']))
    · have hW' : ¬(k' = k₀ ∧ τ' ∈ W) := fun h =>
        hW (hmix k' k τ' τ hτ hface.symm heq.symm h)
      have hW'' : ¬(k'' = k₀ ∧ τ'' ∈ W) := fun h =>
        hW' (hmix k'' k' τ'' τ' hτ' hface'.symm heq'.symm h)
      rw [hval k τ hτ hW, hval k' τ' hτ' hW'] at heq
      rw [hval k' τ' hτ' hW', hval k'' τ'' hτ'' hW''] at heq'
      exact hd.double k k' k'' τ τ' τ'' hτ hτ' hτ'' hface hface' heq heq'

end Skein
