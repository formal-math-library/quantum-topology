/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.EndHeight
import Canon.Lemmas.Skein.Wall.StepWallPoints
import Canon.Lemmas.Skein.Wall.StraightenChain
import Canon.Lemmas.Skein.Wall.StraightenPoint
import Canon.Lemmas.Skein.Wall.WallHeights
import Canon.Lemmas.Skein.Wall.WallPointsNear

/-!
# Straightening the bands of a family of germs at the wall, near one time

Let `(C, A)` be a family of germs of tangles and `u₀` a time at which the cores have finitely
many wall points and are not vertical there.  The bands are replaced, with the same cores, by
bands which are germs of tangles, in the framing class of the given ones and vertical at the wall
at the times of `[0, 1]` near `u₀`.  The bands are straightened at one wall point after the other,
inside pairwise disjoint neighbourhoods of the wall points of the time `u₀`: near each of them
the transversals become vertical lines, and at the nearby times all wall points of the cores lie
in these neighbourhoods.

## Main results

* `Skein.KRel.exists_mem_wallParams_core_eq`: every wall point of the cores of a germ of a tangle
  is the point of a wall parameter.
* `Skein.KRel.exists_isVerticalAtWall_near`: the local straightening.
* `Skein.KRel.exists_isVerticalAtWall_of_isCoreTransverse`: a germ of a tangle whose cores cross
  the wall transversally has a framing in its class which is vertical at the wall.
* `Skein.KRel.IsWallStep.exists_chain_isVerticalAtWall`: a wall step is a chain of wall steps
  each of which can be straightened at the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {n m : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Every wall point of the cores of a germ of a tangle is the point of a wall parameter: of the
same parameter for an arc, of its fractional part for a closed core. -/
theorem exists_mem_wallParams_core_eq {W : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsW : (core c a k s).1 ∈ W) :
    ∃ x ∈ wallParams W c a, core c a x.1 x.2 = core c a k s := by
  rcases k with i | j
  · have hcore : core c a (Sum.inl i) (Int.fract s) = core c a (Sum.inl i) s :=
      SameParam.core_eq hg ⟨rfl, Or.inr ⟨rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩⟩
    exact ⟨(Sum.inl i, Int.fract s),
      ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun _ => Int.fract_lt_one s,
        by rw [hcore]; exact hsW⟩, hcore⟩
  · exact ⟨(Sum.inr j, s), ⟨hs, fun h => by simp at h, hsW⟩, rfl⟩

/-- **Local straightening at the wall.**  Let `(C, A)` be a family of germs of tangles and `u₀`
a time of `[0, 1]` at which the cores have finitely many wall points and are not vertical there:
in some wall chart the shadow of the core has nonzero velocity.  Then there is a family
`(C', A')`, jointly smooth, with the same cores, which at the times of `[0, 1]` near `u₀`
consists of germs of tangles, vertical at the wall, framings in the class of the given ones; a
transversal of `(C', A')` depends only on the transversal of `(C, A)` at the same parameter, not
on the time. -/
theorem exists_isVerticalAtWall_near [T2Space S] (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsClosed W) {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I X C A) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hfin : (wallParams W (C u₀) (A u₀)).Finite)
    (hnv : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core (C u₀) (A u₀) k s).1 ∈ W →
      ∃ e ψ, IsWallChart o W e ψ ∧ (core (C u₀) (A u₀) k s).1 ∈ e.source ∧
        deriv (fun s' => e (core (C u₀) (A u₀) k s').1) s ≠ 0) :
    ∃ δ > 0, ∃ (C' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C' q.1 i q.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => A' q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) ∧
      (∀ u, core (C' u) (A' u) = core (C u) (A u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → IsTangleGerm I X (C' u) (A' u) ∧
        IsVerticalAtWall o W (C' u) (A' u) ∧ FramingHomotopic I X (C u) (C' u) (A u) (A' u)) ∧
      ∀ u u' k, ∀ s ∈ coreDom (n := n) (m := m) k,
        (∀ t, Sum.elim (C u) (A u) k (s, t) = Sum.elim (C u') (A u') k (s, t)) →
        ∀ t, Sum.elim (C' u) (A' u) k (s, t) = Sum.elim (C' u') (A' u') k (s, t) := by
  classical
  have hg₀ : IsTangleGerm I X (C u₀) (A u₀) := hG.isTangleGerm hu₀
  -- the wall points at the time `u₀`, indexed by the wall parameters
  set ι : Type := ↥(wallParams W (C u₀) (A u₀)) with hι
  have : Finite ι := hfin.to_subtype
  have : Fintype ι := Fintype.ofFinite ι
  set P : ι → S × ℝ := fun x => core (C u₀) (A u₀) x.1.1 x.1.2 with hP
  have hdom : ∀ x : ι, x.1.2 ∈ coreDom (n := n) (m := m) x.1.1 := fun x =>
    mem_coreDom_of_mem_wallParams x.2
  have hPinj : Injective P := by
    intro x y hxy
    obtain ⟨h12, h | ⟨hk, z, hz⟩⟩ := hg₀.sameParam_of_core_eq (hdom x) (hdom y) hxy
    · exact Subtype.ext (Prod.ext h12 h)
    · -- two parameters in `[0, 1)` of a closed core which differ by an integer
      have hx := x.2
      have hy := y.2
      have h1 : x.1.2 < 1 := hx.2.1 hk
      have h2 : y.1.2 < 1 := hy.2.1 (h12 ▸ hk)
      have hz0 : z = 0 := by
        have h3 : (z : ℝ) < 1 := by linarith [hx.1.1]
        have h4 : (-1 : ℝ) < z := by linarith [hy.1.1]
        have h5 : z < 1 := by exact_mod_cast h3
        have h6 : -1 < z := by exact_mod_cast h4
        omega
      refine Subtype.ext (Prod.ext h12 ?_)
      rw [hz, hz0]
      simp
  -- pairwise disjoint open neighbourhoods of the wall points
  obtain ⟨U, hUo, hPU, hUd⟩ := exists_isOpen_pairwise_disjoint (K := fun x : ι => {P x})
    (fun _ => isCompact_singleton)
    (fun x y hxy => disjoint_singleton.2 fun h => hxy (hPinj h))
  have hPU' : ∀ x, P x ∈ U x := fun x => hPU x rfl
  -- the bands are straightened at the wall points of a finite set, one after the other
  have key : ∀ F : Finset ι, ∃ δ > 0, ∃ (V : ι → Set (S × ℝ))
      (C' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C' q.1 i q.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => A' q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) ∧
      (∀ u, core (C' u) (A' u) = core (C u) (A u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → IsTangleGerm I X (C' u) (A' u) ∧
        FramingHomotopic I X (C u) (C' u) (A u) (A' u)) ∧
      (∀ x ∈ F, V x ∈ 𝓝 (P x) ∧ V x ⊆ U x) ∧
      (∀ x ∈ F, ∀ u k, ∀ s ∈ coreDom (n := n) (m := m) k, core (C u) (A u) k s ∈ V x →
        ∀ t, Sum.elim (C' u) (A' u) k (s, t) =
          ((core (C u) (A u) k s).1, (core (C u) (A u) k s).2 + t)) ∧
      ∀ u u' k, ∀ s ∈ coreDom (n := n) (m := m) k,
        (∀ t, Sum.elim (C u) (A u) k (s, t) = Sum.elim (C u') (A u') k (s, t)) →
        ∀ t, Sum.elim (C' u) (A' u) k (s, t) = Sum.elim (C' u') (A' u') k (s, t) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨1, one_pos, fun _ => univ, C, A, hG.1, hG.2.1, fun _ => rfl,
        fun u hu _ => ⟨hG.isTangleGerm hu, FramingHomotopic.refl (hG.isTangleGerm hu)⟩,
        fun x hx => absurd hx (Finset.notMem_empty x),
        fun x hx => absurd hx (Finset.notMem_empty x), fun _ _ _ _ _ h => h⟩
    | insert x₀ F hx₀ ih =>
      obtain ⟨δ, hδ, V, C', A', h1, h2, h3, h4, h5, h6, h7⟩ := ih
      -- the wall chart at the new wall point, read on the family obtained so far
      obtain ⟨e, ψ, hψ, hsrc, hd⟩ := hnv x₀.1.1 x₀.1.2 (hdom x₀) x₀.2.2.2
      rw [← h3 u₀] at hsrc hd
      have hU₀ : U x₀ ∈ 𝓝 (core (C' u₀) (A' u₀) x₀.1.1 x₀.1.2) := by
        rw [h3 u₀]
        exact (hUo x₀).mem_nhds (hPU' x₀)
      obtain ⟨δ₁, hδ₁, V₁, hV₁, C'', A'', g1, g2, g3, g4, g5, g6, g7⟩ :=
        exists_straighten_of_isWallChart (o := o) (W := W) h1 h2
          (T := {u | u ∈ Icc (0 : ℝ) 1 ∧ |u - u₀| ≤ δ}) (fun u hu => (h4 u hu.1 hu.2).1)
          (u₀ := u₀) ⟨hu₀, by simpa using hδ.le⟩ (hdom x₀) hψ hsrc hd hU₀
      rw [h3 u₀] at hV₁
      refine ⟨min δ δ₁, lt_min hδ hδ₁, Function.update V x₀ (V₁ ∩ U x₀), C'', A'', g1, g2,
        fun u => (g3 u).trans (h3 u), fun u hu hu' => ?_, fun x hx => ?_,
        fun x hx u k s hs hq t => ?_, fun u u' k s hs hst => g7 u u' k s hs (h7 u u' k s hs hst)⟩
      · have hu1 : |u - u₀| ≤ δ := hu'.trans (min_le_left _ _)
        have hu2 : |u - u₀| ≤ δ₁ := hu'.trans (min_le_right _ _)
        obtain ⟨hg', hf'⟩ := g4 u ⟨hu, hu1⟩ hu2
        exact ⟨hg', (h4 u hu hu1).2.trans hf'⟩
      · rcases Finset.mem_insert.1 hx with rfl | hxF
        · rw [Function.update_self]
          exact ⟨Filter.inter_mem hV₁ ((hUo x).mem_nhds (hPU' x)), inter_subset_right⟩
        · have hne : x ≠ x₀ := fun h => hx₀ (h ▸ hxF)
          rw [Function.update_of_ne hne]
          exact h5 x hxF
      · rcases Finset.mem_insert.1 hx with rfl | hxF
        · rw [Function.update_self] at hq
          have h := g6 u k s hs (by rw [h3 u]; exact hq.1) t
          rwa [h3 u] at h
        · have hne : x ≠ x₀ := fun h => hx₀ (h ▸ hxF)
          rw [Function.update_of_ne hne] at hq
          have hnot : core (C' u) (A' u) k s ∉ U x₀ := by
            rw [h3 u]
            exact fun h => (Set.disjoint_left.1 (hUd hne) ((h5 x hxF).2 hq)) h
          rw [g5 u k s hs hnot t]
          exact h6 x hxF u k s hs hq t
  obtain ⟨δ, hδ, V, C', A', h1, h2, h3, h4, h5, h6, h7⟩ := key Finset.univ
  -- at the nearby times the wall points of the cores lie in the neighbourhoods `V x`
  obtain ⟨δ₂, hδ₂, hnear⟩ := hG.exists_pos_forall_wallPoint_mem hW hu₀
    (V := ⋃ x : ι, interior (V x)) (isOpen_iUnion fun _ => isOpen_interior) (by
      intro k s hs hsW
      obtain ⟨x, hx, hcore⟩ := exists_mem_wallParams_core_eq hg₀ hs hsW
      rw [← hcore]
      exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (h5 ⟨x, hx⟩ (Finset.mem_univ _)).1⟩)
  -- hence the transversals at the wall points are vertical lines
  have hline : ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ₂ → ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C u) (A u) k s).1 ∈ W → ∀ t, Sum.elim (C' u) (A' u) k (s, t) =
        ((core (C u) (A u) k s).1, (core (C u) (A u) k s).2 + t) := by
    intro u hu hu' k s hs hsW t
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hnear u hu hu' k s hs hsW)
    exact h6 x (Finset.mem_univ _) u k s hs (interior_subset hx) t
  have hvert : ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ₂ → ∀ e ψ, IsWallChart o W e ψ →
      ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core (C' u) (A' u) k s).1 ∈ e.source →
      e (core (C' u) (A' u) k s).1 0 = 0 →
      deriv (fun t => e (Sum.elim (C' u) (A' u) k (s, t)).1) 0 = 0 ∧
        0 < deriv (fun t => (Sum.elim (C' u) (A' u) k (s, t)).2) 0 := by
    intro u hu hu' e ψ hψ k s hs hsrc h0
    rw [h3 u] at hsrc h0
    have hl := hline u hu hu' k s hs ((hψ.mem_wall_iff _ hsrc).2 h0)
    simp only [hl]
    refine ⟨deriv_const _ _, ?_⟩
    rw [deriv_const_add, deriv_id'']
    exact one_pos
  refine ⟨min δ δ₂, lt_min hδ hδ₂, C', A', h1, h2, h3, fun u hu hu' => ?_, h7⟩
  have hu1 : |u - u₀| ≤ δ := hu'.trans (min_le_left _ _)
  have hu2 : |u - u₀| ≤ δ₂ := hu'.trans (min_le_right _ _)
  refine ⟨(h4 u hu hu1).1, fun e ψ hψ => ⟨fun i s hsrc h0 => ?_, fun j s hs hsrc h0 => ?_⟩,
    (h4 u hu hu1).2⟩
  · exact hvert u hu hu2 e ψ hψ (Sum.inl i) s (mem_univ _) hsrc h0
  · exact hvert u hu hu2 e ψ hψ (Sum.inr j) s hs hsrc h0

/-- **Straightening one germ at the wall.**  A germ of a tangle whose cores cross the wall
transversally has a framing of the same cores, in the class of the given one, which is vertical
at the wall. -/
theorem exists_isVerticalAtWall_of_isCoreTransverse [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (htr : IsCoreTransverse o W c a) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ), IsTangleGerm I X c' a' ∧
      core c' a' = core c a ∧ IsVerticalAtWall o W c' a' ∧ FramingHomotopic I X c c' a a' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hchart := hW.exists_isWallChart hE o
  obtain ⟨δ, hδ, C', A', -, -, hcore, hall, -⟩ :=
    exists_isVerticalAtWall_near o hW.isClosed hg.isTangleGermFamily_const h0
      (htr.finite_wallParams hW.isClosed hchart hg)
      fun k s hs hsW => htr.exists_isWallChart_deriv_ne_zero hchart hg hs hsW
  obtain ⟨hg', hv, hf⟩ := hall 0 h0 (by simpa using hδ.le)
  exact ⟨C' 0, A' 0, hg', hcore 0, hv, hf⟩

/-- **Straightening a wall step at the wall.**  A wall step is a chain of wall steps, its pieces
between the times of a subdivision of `[0, 1]` which avoids the time of the event, each of which
can be straightened: there is a wall step with the same cores, vertical at the wall at all
times, which moves where the piece does, and whose two ends are framings in the class of the two
ends of the piece. -/
theorem IsWallStep.exists_chain_isVerticalAtWall [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsWallStep o W X C A) :
    IsChain (fun K L => IsWallStep o W X K L ∧
      ∃ (K' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
        IsWallStep o W X K' L' ∧ (∀ u ∈ Icc (0 : ℝ) 1, SameCores (K' u) (K u) (L' u) (L u)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K' u) (L' u)) ∧
        (∀ e, IsLocalTangleFamily e K L → IsLocalTangleFamily e K' L') ∧
        FramingHomotopic I X (K 0) (K' 0) (L 0) (L' 0) ∧
        FramingHomotopic I X (K 1) (K' 1) (L 1) (L' 1))
      (C 0) (C 1) (A 0) (A 1) :=
  hG.isChain_isVerticalAtWall_of_near fun _ hu₀ =>
    exists_isVerticalAtWall_near o hW.isClosed hG.isTangleGermFamily hu₀
      (hG.finite_wallParams hE o hW hu₀) (hG.exists_isWallChart_deriv_ne_zero hE o hW hu₀)

end Skein.KRel
