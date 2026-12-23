/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Wall.WallFinite
import Canon.Lemmas.Skein.Fibred.ChartFacts

/-!
# Families of germs of tangles which move only off the wall

A family of germs of tangles which moves only over a closed set `K` of the surface disjoint from
the wall `W` (`Skein.KRel.IsOffWallFamily`) does not change the position of the cores with
respect to the wall.  A parameter of a core whose point lies over the wall at some time does not
stay over `K`, so it is stationary together with its transversal; as `K` is closed, the same
holds for the nearby parameters of that core.  Hence the wall points of the cores, the
derivatives of the cores at these points and their heights are those of the beginning of the
family.

## Main results

* `Skein.KRel.IsOffWallFamily.isCoreGood`: a family which moves only off the wall and begins in
  good position is in good position at all times.
* `Skein.KRel.IsLocalTangleFamily.isOffWallFamily`: a family which moves only over the unit disc
  of a fibre chart whose domain does not meet the wall moves only off the wall.
* `Skein.KRel.IsHalfChart.isOffWallFamily`: a family which moves only over the unit half-disc of
  a half-chart whose image does not meet the wall moves only off the wall.
* `Skein.KRel.exists_isWallChart_or_isOffWallFamily`: a family which moves only in a fibre chart
  off the wall, in a wall chart, or in a half-chart off the wall, moves only in a wall chart or
  only off the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {W X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

omit [TopologicalSpace S] in
/-- The core of a component is its band on the middle line of the strip. -/
theorem core_eq_elim (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k : Fin n ⊕ Fin m) (s : ℝ) : core c a k s = Sum.elim c a k (s, 0) := by
  rcases k with i | j <;> rfl

omit [TopologicalSpace S] in
/-- In a family which moves only over the set `D`, a parameter of a core whose point is not over
`D` at some time has the core point of the beginning of the family at all times. -/
theorem IsLocalTangleFamilyOn.core_eq_of_notMem {D : Set S} (hloc : IsLocalTangleFamilyOn D C A)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hD : (core (C u) (A u) k s).1 ∉ D) {u' : ℝ}
    (hu' : u' ∈ Icc (0 : ℝ) 1) : core (C u') (A u') k s = core (C 0) (A 0) k s := by
  have h := (hloc k s hs).resolve_right fun h => hD (h u hu)
  rw [core_eq_elim, core_eq_elim]
  exact h u' hu' 0

/-- A family which moves only over a closed set disjoint from the wall moves only off the
wall. -/
theorem IsLocalTangleFamilyOn.isOffWallFamily {D : Set S} (hloc : IsLocalTangleFamilyOn D C A)
    (hD : IsClosed D) (hDW : Disjoint D W) : IsOffWallFamily W C A :=
  ⟨D, hD, hDW, hloc⟩

/-- A family which moves only over the unit half-disc of a half-chart whose image does not meet
the wall moves only off the wall. -/
theorem IsHalfChart.isOffWallFamily [T2Space S] {ε : ℝ × ℝ → S} (hε : IsHalfChart I ε)
    (hW : Disjoint (ε '' halfPlane) W)
    (hloc : IsLocalTangleFamilyOn (ε '' (halfPlane ∩ Metric.closedBall 0 1)) C A) :
    IsOffWallFamily W C A := by
  have hclosed : IsClosed halfPlane := isClosed_le continuous_const continuous_fst
  have hcomp : IsCompact (halfPlane ∩ Metric.closedBall (0 : ℝ × ℝ) 1) :=
    (isCompact_closedBall 0 1).inter_left hclosed
  exact hloc.isOffWallFamily
    (hcomp.image_of_continuousOn (hε.contMDiffOn.continuousOn.mono inter_subset_left)).isClosed
    (hW.mono_left (image_mono inter_subset_left))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S}

/-- A family which moves only over the unit disc of a fibre chart whose domain does not meet the
wall moves only off the wall. -/
theorem IsLocalTangleFamily.isOffWallFamily [T2Space S]
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hloc : IsLocalTangleFamily e C A)
    (hψ : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ)
    (hW : Disjoint e.source W) : IsOffWallFamily W C A :=
  IsLocalTangleFamilyOn.isOffWallFamily hloc
    (hψ.isCompact_symm_image (isCompact_closedBall 0 1)).isClosed
    (hW.mono_left fun _ hx => (hψ.mem_symm_image_iff.1 hx).1)

/-- The three kinds of pieces of the fragmentation of a family of germs of tangles are two: a
family which moves only in a fibre chart off the wall, in a wall chart, or in a half-chart off
the wall, moves only in a wall chart or only off the wall. -/
theorem exists_isWallChart_or_isOffWallFamily [T2Space S]
    (h : (∃ e ψ, Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ ∧
        (∀ q, (ψ q).2 = q 2) ∧ Disjoint e.source W ∧ IsLocalTangleFamily e C A) ∨
      (∃ e ψ, IsWallChart o W e ψ ∧ IsLocalTangleFamily e C A) ∨
      ∃ ε : ℝ × ℝ → S, IsHalfChart I ε ∧ Disjoint (ε '' halfPlane) W ∧
        IsLocalTangleFamilyOn (ε '' (halfPlane ∩ Metric.closedBall 0 1)) C A) :
    (∃ e ψ, IsWallChart o W e ψ ∧ IsLocalTangleFamily e C A) ∨ IsOffWallFamily W C A := by
  rcases h with ⟨e, ψ, hψ, -, hW, hloc⟩ | h | ⟨ε, hε, hW, hloc⟩
  · exact Or.inr (hloc.isOffWallFamily hψ hW)
  · exact Or.inl h
  · exact Or.inr (hε.isOffWallFamily hW hloc)

/-- **A piece off the wall keeps the wall position.**  A family of germs of tangles which moves
only off the wall and begins in good position is in good position at all times. -/
theorem IsOffWallFamily.isCoreGood (o : Manifold.Orientation I S)
    (hG : IsTangleGermFamily I X C A) (hoff : IsOffWallFamily W C A)
    (h0 : IsCoreGood o W (C 0) (A 0)) : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u) := by
  obtain ⟨K, hK, hKW, hloc⟩ := hoff
  intro u hu
  have hWK : ∀ x ∈ W, x ∉ K := fun x hxW hxK => disjoint_left.1 hKW hxK hxW
  -- a parameter whose point at the time `u` is not over `K` is stationary
  have hstat : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core (C u) (A u) k s).1 ∉ K →
      core (C u) (A u) k s = core (C 0) (A 0) k s :=
    fun k s hs hnK => hloc.core_eq_of_notMem hu hs hnK hu
  refine ⟨fun e ψ hψ k s hs hsrc hzero => ?_, fun k k' s hs s' hs' hW1 hW2 hcomp hheight => ?_⟩
  · -- transversality: near a wall point the core is the core of the beginning
    have hg := hG.isTangleGerm hu
    have hWs : (core (C u) (A u) k s).1 ∈ W := (hψ.mem_wall_iff _ hsrc).2 hzero
    have hcont : ContinuousAt (core (C u) (A u) k) s := hψ.continuousAt_core hg hs hsrc
    have h1 : ∀ᶠ s' in 𝓝 s, (core (C u) (A u) k s').1 ∉ K :=
      (continuous_fst.continuousAt.comp hcont).eventually
        (hK.isOpen_compl.mem_nhds (hWK _ hWs))
    have h2 : ∀ᶠ s' in 𝓝 s, s' ∈ coreDom (n := n) (m := m) k := by
      rcases k with i | j
      · exact Eventually.of_forall fun _ => mem_univ _
      · have h := hψ.mem_Ioo_of_arc_mem_source hg hs hsrc
        exact Icc_mem_nhds h.1 h.2
    have heq : (fun s' => e (core (C u) (A u) k s').1 0) =ᶠ[𝓝 s]
        fun s' => e (core (C 0) (A 0) k s').1 0 := by
      filter_upwards [h1, h2] with s' hs1 hs2
      rw [hstat k s' hs2 hs1]
    have hs0 := hstat k s hs (hWK _ hWs)
    rw [heq.deriv_eq]
    rw [hs0] at hsrc hzero
    exact h0.1 e ψ hψ k s hs hsrc hzero
  · -- heights: the wall points and their heights are those of the beginning
    have e1 := hstat k s hs (hWK _ hW1)
    have e2 := hstat k' s' hs' (hWK _ hW2)
    rw [e1] at hW1 hcomp hheight
    rw [e2] at hW2 hcomp hheight
    exact h0.2 k k' s hs s' hs' hW1 hW2 hcomp hheight

end Skein.KRel
