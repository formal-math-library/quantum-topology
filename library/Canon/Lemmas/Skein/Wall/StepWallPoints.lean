/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TangencyWallPoints
import Canon.Lemmas.Skein.Wall.WallSlide

/-!
# The wall points of the cores at the times of a wall step

At every time of a wall step (`Skein.KRel.IsWallStep`) the cores of the family are transverse to
the wall, except at the time of a tangency event, where they are transverse away from the one
point of tangency.  Two consequences are recorded, which are the input of the straightening of
the bands at the wall: the cores have finitely many wall points at every time, and they are not
vertical at their wall points, that is, in some wall chart the shadow of the core has nonzero
velocity there.

## Main results

* `Skein.KRel.IsWallChart.deriv_chart_core_ne_zero`: the velocity of the shadow of a core, read
  in the base chart of a wall chart, is not zero as soon as the derivative of one of its two
  coordinates is not zero.
* `Skein.KRel.IsCoreTransverse.exists_isWallChart_deriv_ne_zero`: cores which cross the wall
  transversally are not vertical at their wall points.
* `Skein.KRel.IsWallStep.isCoreTransverse_or_isWallTangency`: at every time of a wall step the
  cores are transverse to the wall, or the time is that of the tangency event.
* `Skein.KRel.IsWallStep.finite_wallParams`: the cores have finitely many wall points at every
  time of a wall step.
* `Skein.KRel.IsWallStep.exists_isWallChart_deriv_ne_zero`: the cores are not vertical at their
  wall points, at every time of a wall step.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {n m : ℕ}

section Chart

variable {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The derivative of a coordinate of the shadow of a core, read in the base chart of a wall
chart, is the coordinate of the velocity of the shadow. -/
theorem IsWallChart.deriv_chart_core_apply (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core c a k s).1 ∈ e.source) (i : Fin 2) :
    deriv (fun s' => e (core c a k s').1 i) s = deriv (fun s' => e (core c a k s').1) s i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
    (hψ.differentiableAt_chart_core hg hs hsrc).hasDerivAt).deriv

/-- The shadow of a core of a germ of a tangle has nonzero velocity, read in the base chart of a
wall chart, as soon as one of its two coordinates has nonzero derivative. -/
theorem IsWallChart.deriv_chart_core_ne_zero (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core c a k s).1 ∈ e.source) {i : Fin 2}
    (hd : deriv (fun s' => e (core c a k s').1 i) s ≠ 0) :
    deriv (fun s' => e (core c a k s').1) s ≠ 0 := by
  intro h0
  rw [hψ.deriv_chart_core_apply hg hs hsrc i, h0] at hd
  exact hd rfl

/-- At a wall point of cores which cross the wall transversally, the shadow of the core has
nonzero velocity in some wall chart. -/
theorem IsCoreTransverse.exists_isWallChart_deriv_ne_zero
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (hg : IsTangleGerm I X c a) (h : IsCoreTransverse o W c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hW : (core c a k s).1 ∈ W) :
    ∃ e ψ, IsWallChart o W e ψ ∧ (core c a k s).1 ∈ e.source ∧
      deriv (fun s' => e (core c a k s').1) s ≠ 0 := by
  obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hW
  exact ⟨e, ψ, hψ, hsrc, hψ.deriv_chart_core_ne_zero hg hs hsrc
    (h e ψ hψ k s hs hsrc ((hψ.mem_wall_iff _ hsrc).1 hW))⟩

end Chart

variable {o : Manifold.Orientation I S} {W : Set S}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- At every time of a wall step the cores are transverse to the wall, or the time is that of
the tangency event of the step. -/
theorem IsWallStep.isCoreTransverse_or_isWallTangency (hG : IsWallStep o W X C A) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsCoreTransverse o W (C u) (A u) ∨
      ∃ e ψ k s₀, IsWallChart o W e ψ ∧ IsWallTangency o W e C A u k s₀ := by
  rcases hG.2 with h | ⟨e, ψ, u₀, k, s₀, hψ, -, ht⟩ | ⟨u₀, k₁, k₂, σ₁, σ₂, hx⟩
  · exact Or.inl (h u hu).1
  · rcases eq_or_ne u u₀ with rfl | hne
    · exact Or.inr ⟨e, ψ, k, s₀, hψ, ht⟩
    · exact Or.inl (ht.good u hu hne).1
  · rcases eq_or_ne u u₀ with rfl | hne
    · exact Or.inl hx.transverse
    · exact Or.inl (hx.good u hu hne).1

/-- **The wall points at a time of a wall step are finitely many.**  At every time of a wall
step the cores have finitely many wall points. -/
theorem IsWallStep.finite_wallParams (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsWallStep o W X C A) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (wallParams W (C u) (A u)).Finite := by
  rcases hG.isCoreTransverse_or_isWallTangency hu with h | ⟨e, ψ, k, s₀, hψ, h⟩
  · exact h.finite_wallParams hW.isClosed (hW.exists_isWallChart hE o)
      (hG.isTangleGermFamily.isTangleGerm hu)
  · exact h.isWallTangencyPoint.finite_wallParams hE hW hψ hG.isTangleGermFamily

/-- **The cores of a wall step are not vertical at the wall.**  At every time of a wall step, at
every wall point of the cores, the shadow of the core has nonzero velocity in some wall chart:
at a point where the core crosses the wall, because its first coordinate has nonzero derivative;
at the point of tangency, because the shadow moves along the wall. -/
theorem IsWallStep.exists_isWallChart_deriv_ne_zero (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsWallStep o W X C A) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core (C u) (A u) k s).1 ∈ W →
      ∃ e ψ, IsWallChart o W e ψ ∧ (core (C u) (A u) k s).1 ∈ e.source ∧
        deriv (fun s' => e (core (C u) (A u) k s').1) s ≠ 0 := by
  intro k s hs hsW
  have hg : IsTangleGerm I X (C u) (A u) := hG.isTangleGermFamily.isTangleGerm hu
  obtain ⟨e', ψ', hψ', hsrc'⟩ := hW.exists_isWallChart hE o _ hsW
  have h0 : e' (core (C u) (A u) k s).1 0 = 0 := (hψ'.mem_wall_iff _ hsrc').1 hsW
  by_cases hd : deriv (fun s' => e' (core (C u) (A u) k s').1 0) s = 0
  · rcases hG.isCoreTransverse_or_isWallTangency hu with htr | ⟨e, ψ, k₀, s₀, hψ, ht⟩
    · exact absurd hd (htr e' ψ' hψ' k s hs hsrc' h0)
    · -- the point is the point of tangency
      have hsame : SameParam k₀ k s₀ s := ht.unique e' ψ' hψ' k s hs hsrc' h0 hd
      have hs₀ : s₀ ∈ coreDom (n := n) (m := m) k₀ := interior_subset ht.mem_dom
      have hv : deriv (fun s' => e (core (C u) (A u) k₀ s').1) s₀ ≠ 0 :=
        hψ.deriv_chart_core_ne_zero hg hs₀ ht.mem_source ht.shadow
      have hcore : core (C u) (A u) k₀ s₀ = core (C u) (A u) k s := hsame.core_eq hg
      refine ⟨e, ψ, hψ, hcore ▸ ht.mem_source, ?_⟩
      obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := hsame
      · exact hv
      · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
        have hper : Function.Periodic (fun s' : ℝ => C u i (s', 0)) 1 :=
          fun s' => hg.closed.2.1 i s' 0
        have hfun : (fun s' : ℝ => e (core (C u) (A u) (Sum.inl i) (s' + z)).1) =
            fun s' => e (core (C u) (A u) (Sum.inl i) s').1 := by
          funext s'
          have h := hper.int_mul z s'
          simp only [mul_one] at h
          simp only [core_inl]
          rw [h]
        rw [← deriv_comp_add_const (fun s' => e (core (C u) (A u) (Sum.inl i) s').1) (z : ℝ) s₀,
          hfun]
        exact hv
  · exact ⟨e', ψ', hψ', hsrc', hψ'.deriv_chart_core_ne_zero hg hs hsrc' hd⟩

end Skein.KRel
