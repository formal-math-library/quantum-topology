import Canon.Other.Proofs.Lemmas.Manifold.LevelCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.CoreEdge

/-!
# The bottom of a square

A square meets one core only, and it meets its edge in an arc whose ends are its points on the edge
of the piece: a circle there would be the rim of a disc in the edge of the core with the piece on
both sides.

## Main results

* `Canon.Sutured.Frame.core_neg_of_mem_square`
* `Canon.Sutured.Frame.exists_bottom_arc`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {O : Set N} {P : Piece N} (F : Frame O P)
  {D : Set N} (hD : D ∈ F.discs) {i : Fin F.card} {x : N} (hx : x ∈ D) (hk : F.core i x = 0)
include hD hx hk

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A square lies outside all cores but one, and off these. -/
theorem core_neg_of_mem_square {y : N} (hy : y ∈ D) {j : Fin F.card} (hj : j ≠ i) :
    F.core j y < 0 := by
  refine ((F.subset_discSet hD hy).1.2 j).lt_of_ne fun hy0 => ?_
  have hxs := F.subset_discSet hD hx
  obtain ⟨z, ⟨-, -⟩, hzi, hzo⟩ := isPreconnected_closed_iff.1 (F.isPreconnected_bottom x hxs)
    {z | F.core i z = 0} (⋃ k ∈ {k | k ≠ i}, {z | F.core k z = 0})
    (isClosed_eq (F.continuous_core i) continuous_const)
    ((toFinite _).isClosed_biUnion fun k _ => isClosed_eq (F.continuous_core k) continuous_const)
    (fun z hz => by
      obtain ⟨k, hk⟩ := hz.2
      by_cases h : k = i
      · exact .inl (h ▸ hk)
      · exact .inr (mem_biUnion (show k ∈ {k | k ≠ i} from h) hk))
    ⟨x, ⟨mem_connectedComponentIn hxs, i, hk⟩, hk⟩
    ⟨y, ⟨by rwa [F.eq_of_mem_discs hD hx], j, hy0⟩, mem_biUnion (show j ∈ {k | k ≠ i} from hj) hy0⟩
  obtain ⟨k, hki, hkz⟩ := mem_iUnion₂.1 hzo
  exact (F.disjoint hki).le_bot ⟨(show F.core k z = 0 from hkz).ge,
    (show F.core i z = 0 from hzi).ge⟩

variable [SigmaCompactSpace N]

/-- A square meets the edge of its core in an arc whose ends are its points on the edge of the
piece. -/
theorem exists_bottom_arc :
    ∃ e : Icc (0 : ℝ) 1 ≃ₜ ↥(D ∩ {y | F.core i y = 0}),
      ∀ t, P.height (e t) = 0 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  set C := D ∩ {y | F.core i y = 0}
  have hk' := (F.isStage i).isCompactSide.contMDiff
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hh := P.isCompactSide.contMDiff
  have hCs : C ⊆ discSet P F.core F.disc := inter_subset_left.trans (F.subset_discSet hD)
  let U := interior {y | F.core i y = 0 → (F.disc y).im = 0 → 0 ≤ P.height y → y ∈ C}
  have hCU : C ⊆ U := fun z hz => mem_interior_iff_mem_nhds.2 <| by
    filter_upwards [F.eventually_mem_iff hD hz.1] with y hy h1 h2 h3
    refine ⟨hy.2 ⟨h3, fun j hj => ?_, h2⟩, h1⟩
    rcases eq_or_ne j i with rfl | hne
    exacts [h1.le, absurd hj (F.core_neg_of_mem_square hD hx hk hz.1 hne).ne]
  have hC : C = {y | y ∈ U ∧ F.core i y = 0 ∧ (F.disc y).im = 0 ∧ 0 ≤ P.height y} := by
    ext y
    refine ⟨fun h => ⟨hCU h, h.2, ?_, (hCs h).1.1⟩, fun ⟨h, h1, h2, h3⟩ =>
      (interior_subset h) h1 h2 h3⟩
    simp [show F.disc y = 1 from (hCs h).2]
  have hone := oneManifoldBoundary_pairLevel hk' hd hh isOpen_interior hC
    (fun z hz => F.transverse_core i z (hCs hz) hz.2) fun z hz h0 => by
      let σ := ContinuousLinearEquiv.prodComm ℝ ℝ (ℝ × ℝ)
      have hc := σ.hasFDerivAt.hasMFDerivAt.comp z
        ((hh.prodMk_space (hk'.prodMk_space hd)).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [show (fun y => ((F.core i y, (F.disc y).im), P.height y)) =
        σ ∘ fun y => (P.height y, F.core i y, (F.disc y).im) from rfl, hc.mfderiv]
      exact σ.surjective.comp (F.transverse_mouth i z (hCs hz) h0 hz.2)
  have hcomp : IsCompact C :=
    (F.isCompact_of_mem_discs hD).inter_right (isClosed_eq hk'.continuous continuous_const)
  have hpre : IsPreconnected C := by
    have h := F.isPreconnected_bottom x (F.subset_discSet hD hx)
    rw [F.eq_of_mem_discs hD hx] at h
    convert h using 1
    exact Subset.antisymm (fun y hy => ⟨hy.1, i, hy.2⟩) fun y ⟨hy, j, hj⟩ => ⟨hy, by
      rcases eq_or_ne j i with rfl | hne
      exacts [hj, absurd hj (F.core_neg_of_mem_square hD hx hk hy hne).ne]⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hcomp
  have : PreconnectedSpace C := Subtype.preconnectedSpace hpre
  have huniv : connectedComponent (⟨x, hx, hk⟩ : C) = univ :=
    PreconnectedSpace.connectedComponent_eq_univ _
  let eC := (Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ C)
  rcases hone.arc_or_circle ⟨x, hx, hk⟩ with ⟨e, he⟩ | ⟨⟨ψ⟩, hpos⟩
  · exact ⟨e.trans eC, he⟩
  -- no circle
  exfalso
  obtain ⟨z₀, hz₀, rfl⟩ := id hD
  obtain ⟨d⟩ := F.isDisc z₀ hz₀
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := inferInstance
  have := d.toHomotopyEquiv.simplyConnectedSpace
  let γ : C(Circle, connectedComponentIn (discSet P F.core F.disc) z₀) :=
    ⟨fun u => ⟨(eC (ψ.symm u)).1, (eC (ψ.symm u)).2.1⟩, by fun_prop⟩
  obtain ⟨g, hg, hgD, hge⟩ :=
    Chartwise.exists_disc_of_nullhomotopic γ (nullhomotopic_of_simplyConnectedSpace γ)
  have hcir : ∀ z ∈ sphere (0 : ℂ) 1, ∃ u : Circle, (u : ℂ) = z := fun z hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 (by simpa using hz)⟩, rfl⟩
  have h1 : g 1 = γ 1 := by simpa using hge 1
  refine (hpos _ (ψ.symm (1 : Circle)).2).ne' ?_
  show P.height (γ 1 : N) = 0
  rw [← h1]
  refine F.height_eq_zero_of_injOn_rim i hg
    (fun z hz => (F.subset_discSet hD (hgD hz)).1.1) (fun a ha b hb hab => ?_) (fun z hz => ?_)
    (fun z hz _ => (F.subset_discSet hD (hgD (sphere_subset_closedBall hz))).2) 1 (by simp)
  · obtain ⟨u, rfl⟩ := hcir a ha
    obtain ⟨v, rfl⟩ := hcir b hb
    rw [hge, hge] at hab
    rw [ψ.symm.injective (eC.injective (Subtype.ext hab) : ψ.symm u = ψ.symm v)]
  · obtain ⟨u, rfl⟩ := hcir z hz
    rw [hge]
    exact (eC (ψ.symm u)).2.2

end Canon.Sutured.Frame

end
