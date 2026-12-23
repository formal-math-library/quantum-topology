/-
A flat surface in a three-manifold is made smooth by a homeomorphism with small support.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Marks.Bicollar
import Canon.Lemmas.Manifold3.Proofs.SurfaceSmoothing.Family
import Canon.Lemmas.Manifold3.Proofs.SurfaceSmoothing.Transfer
import Canon.Lemmas.Surface.RelativeSmoothStructure
import Canon.Lemmas.TopManifold.FlatSide

/-!
# Locally flat surfaces in three-manifolds can be made smooth

Let the boundary of a closed set `P` in a smooth three-manifold be a locally flat surface, smooth
off a compact set `B`.  Then a homeomorphism with compact support near `B` makes it smooth.

Route: near `B` the surface has a bicollar, which can be chosen to follow a smooth flow where the
surface is smooth.  The surface has a smooth structure that is the given one there, and with the
bicollar it gives charts in which the surface is a plane.  They extend to a smooth structure of the
manifold, which is the given one away from `B`, and the two structures are diffeomorphic.

## Main results

* `Manifold3.exists_homeomorph_isSmoothSideAt`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace SurfaceSmoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] {P : Set M}

/-- A flat side in a chart to space, the height being the first coordinate. -/
theorem exists_chart_of_flatSide {x : M} (h : TopManifold.IsFlatSideAt 2 P x) :
    ∃ φ : OpenPartialHomeomorph M E3, x ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ P ↔ 0 ≤ φ y 0) ∧ (y ∈ frontier P ↔ φ y 0 = 0) := by
  obtain ⟨φ, hxφ, -, hφ⟩ := h
  have h1 : (φ.transHomeomorph (TopManifold.consCoord 2)).IsImage P {v | 0 ≤ v 0} := fun y hy => by
    refine Iff.trans ?_ (hφ hy)
    show 0 ≤ TopManifold.consCoord 2 (φ y) 0 ↔ 0 ≤ (φ y).2
    rw [TopManifold.consCoord_apply_zero]
  refine ⟨_, hxφ, fun y hy => ⟨(h1 hy).symm, ?_⟩⟩
  have := h1.frontier hy
  rw [frontier_halfSpace] at this
  exact this.symm.trans (by simp [eq_comm])

end SurfaceSmoothing

namespace Manifold3

open SurfaceSmoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [SecondCountableTopology M] {P B W : Set M}

/-- **A flat surface is made smooth near a compact set.**  Let the boundary of a closed set in a
smooth three-manifold be locally flat, and smooth off a compact set `B`.  Then a homeomorphism with
compact support in a given neighbourhood of `B` makes it smooth. -/
theorem exists_homeomorph_isSmoothSideAt (hP : IsClosed P)
    (h : ∀ x ∈ frontier P, TopManifold.IsFlatSideAt 2 P x) (hB : IsCompact B) (hW : IsOpen W)
    (hBW : B ⊆ W) (hs : ∀ x ∈ frontier P, x ∉ B → Manifold.IsSmoothSideAt 3 P x) :
    ∃ (g : M ≃ₜ M) (C : Set M), IsCompact C ∧ C ⊆ W ∧ (∀ x ∉ C, g x = x) ∧
      ∀ x ∈ frontier P, Manifold.IsSmoothSideAt 3 (g '' P) (g x) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E3 M
  obtain ⟨u, hu1, hu0, huc, -⟩ := exists_continuous_one_zero_of_isCompact hB hW.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hBW)
  have hsub : ∀ c : ℝ, 0 < c → {x | c ≤ u x} ⊆ tsupport u ∩ W := fun c hc x hx =>
    ⟨subset_tsupport _ (hc.trans_le hx).ne', not_not.1 fun hxW => (hc.trans_le hx).ne' (hu0 hxW)⟩
  have hcomp : ∀ c : ℝ, 0 < c → IsCompact {x | c ≤ u x} := fun c hc =>
    huc.isCompact.of_isClosed_subset (isClosed_le continuous_const u.continuous)
      ((hsub c hc).trans inter_subset_left)
  have hsm : ∀ x ∈ frontier P, u x < 1 → Manifold.IsSmoothSideAt 3 P x := fun x hx hux =>
    hs x hx fun hxB => hux.ne (hu1 hxB)
  -- the flow across the smooth part
  set K : Set M := frontier P ∩ {x | 1 / 4 ≤ u x ∧ u x ≤ 3 / 4} with hK'
  have hK : IsCompact K := (hcomp (1 / 4) (by norm_num)).of_isClosed_subset
    (isClosed_frontier.inter ((isClosed_le continuous_const u.continuous).inter
      (isClosed_le u.continuous continuous_const))) fun x hx => hx.2.1
  set Y : Set M := frontier P ∩ {x | 1 / 8 ≤ u x} with hY'
  have hY : IsCompact Y := (hcomp (1 / 8) (by norm_num)).inter_left isClosed_frontier
  obtain ⟨f, Θ, O, ε, hf, hΘ, hΘ0, hΘadd, hO, hKO, hε, hflow⟩ :=
    Manifold.exists_flow_across_side hK fun x hx => hsm x hx.1 (hx.2.2.trans_lt (by norm_num))
  have hflow : TopManifold.IsSideFlow P f Θ O ε :=
    ⟨hf.continuous, hΘ.continuous, hΘ0, hΘadd, hO, hε, fun x hx s hs => (hflow x hx s hs).1,
      fun x hx s hs => (hflow x hx s hs).2.1, fun x hx s hs => (hflow x hx s hs).2.2⟩
  -- the bicollar
  have hfr : frontier (closure Pᶜ) = frontier P :=
    Subset.antisymm (frontier_closure_subset.trans (frontier_compl P).subset) fun x hx =>
      (h x hx).closure_compl.mem_frontier
  obtain ⟨U, c, hU, hYU, hc, hc0, hcP⟩ := FieldTheoryResults.RTDefect.exists_bicollar (m := 2)
    (S := frontier P) (F := P) (eq_univ_of_forall fun x => ⟨chartAt E3 x, mem_chart_source E3 x⟩)
    hY inter_subset_left fun x hx => by
      obtain ⟨φ, hxφ, hφ⟩ := exists_chart_of_flatSide (h x hx)
      exact ⟨φ, hxφ, fun y hy => ⟨(hφ y hy).2, fun h0 => (hφ y hy).1.2 h0.le,
        fun h0 hyP => h0.not_ge ((hφ y hy).1.1 hyP)⟩⟩
  have hKY : K ⊆ Y := fun x hx => ⟨hx.1, le_trans (by norm_num) hx.2.1⟩
  let ι : Y → U := fun y => ⟨⟨y, y.2.1⟩, hYU _ y.2⟩
  have hι : Continuous ι := by fun_prop
  have hcS : ∀ (x : U) r, (c (x, r) ∈ P ↔ 0 ≤ r) ∧ (c (x, r) ∈ frontier P ↔ r = 0) := fun x r => by
    rcases lt_trichotomy r 0 with h0 | rfl | h0
    · have h1 := (hcP x r).2 h0
      exact ⟨iff_of_false h1.1 h0.not_ge, iff_of_false h1.2 h0.ne⟩
    · rw [hc0]
      exact ⟨iff_of_true (hP.frontier_subset x.1.2) le_rfl, iff_of_true x.1.2 rfl⟩
    · have h1 := (hcP x r).1 h0
      exact ⟨iff_of_true h1.1 h0.le, iff_of_false h1.2 h0.ne'⟩
  obtain ⟨b, μ, δ, hμ, hδ, hb, hbi, hb0, hbP, hbK⟩ := hflow.exists_bicollar hP hfr hY
    inter_subset_left (c := fun q => c (ι q.1, q.2)) (hc.continuous.comp (by fun_prop))
    (fun q q' hq => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective hq)
      exact Prod.ext (Subtype.ext (congrArg (fun x : U => (x : M)) h1)) h2)
    (fun y => hc0 _) (fun q => (hcS _ _).1) (fun q => (hcS _ _).2)
    (G := c '' ({x : U | 1 / 8 < u x} ×ˢ Ioo (-1) 1))
    (hc.isOpenMap _ ((isOpen_lt continuous_const (by fun_prop)).prod isOpen_Ioo))
    (by
      rintro _ ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
      have hx : 1 / 8 < u x := hx
      exact ⟨(⟨x, x.1.2, hx.le⟩, r), ⟨mem_univ _, Ioo_subset_Icc_self hr⟩, rfl⟩) hK
    (fun x hx => ⟨(ι ⟨x, hKY hx⟩, 0), ⟨lt_of_lt_of_le (by norm_num) hx.2.1, by norm_num⟩, hc0 _⟩)
    hKO
  -- the smooth structure of the surface
  have hcl : IsClosedEmbedding (Subtype.val : frontier P → M) :=
    isClosed_frontier.isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace (frontier P) := hcl.locallyCompactSpace
  have hX (x : frontier P) : ∃ χ : OpenPartialHomeomorph (frontier P) ℂ, x ∈ χ.source := by
    obtain ⟨φ, hxφ, hφ⟩ := exists_chart_of_flatSide (h x x.2)
    obtain ⟨χ, hχ, -⟩ := exists_sliceChart (fun y hy => (hφ y hy).2) hxφ
    exact ⟨χ, hχ⟩
  have hslice : ∀ x : frontier P, u x < 1 → ∃ χ ∈ sliceCharts M (frontier P), x ∈ χ.source := by
    intro x hx
    obtain ⟨φ, hφ, hxφ, -, hPφ⟩ := hsm x x.2 hx
    obtain ⟨χ, hχ, hs⟩ := exists_sliceChart (fun y hy => by
      have := hPφ.frontier hy
      rw [frontier_halfSpace] at this
      exact this.symm.trans (by simp [eq_comm])) hxφ
    exact ⟨χ, ⟨φ, hφ, hs⟩, hχ⟩
  have hK₀ : IsCompact {x : frontier P | 3 / 8 ≤ u x} :=
    hcl.isCompact_preimage (hcomp _ (by norm_num))
  obtain ⟨A, W', hW', hA, hCW, hAW, hAcov⟩ := Surface.exists_smoothCharts_extend hX
    (contDiffAt_sliceCharts (M := M) (S := frontier P)) (C := {x | u x ≤ 5 / 8})
    (isClosed_le (by fun_prop) continuous_const) (fun x hx => hslice x (lt_of_le_of_lt hx
      (by norm_num))) hK₀
  obtain ⟨E, hE, hE1, hE2⟩ := exists_smoothCharts_of_bicollar u.continuous hb hbi hb0 hbP hf hΘ
    hflow hKO hμ hδ (fun y hy => hbK y (hKY hy) hy) hA (fun x hx => hAcov x hx.le)
    fun x _ hx => by
      obtain ⟨χ, ⟨φ, hφ, hs⟩, hxχ⟩ := hslice x (hx.trans (by norm_num))
      exact ⟨_, hAW χ ⟨φ, hφ, hs⟩, ⟨hxχ, hCW hx.le⟩, φ, hφ, fun z hz => hs z hz.1⟩
  obtain ⟨g, hg, hg'⟩ := exists_homeomorph_of_smoothCharts u.continuous
    (by norm_num : (3 / 8 : ℝ) < 1 / 2) hE hE1 fun x hx => by
      rcases lt_or_ge (3 / 8) (u x) with hux | hux
      · exact hE2 x hx hux
      · obtain ⟨φ, hφ, hxφ, h0, hPφ⟩ := hsm x hx (hux.trans_lt (by norm_num))
        exact ⟨_, hE1 ⟨φ, hφ, rfl⟩, ⟨hxφ, hux.trans_lt (by norm_num)⟩, h0, fun y hy => hPφ hy.1⟩
  exact ⟨g, {x | 3 / 8 ≤ u x}, hcomp _ (by norm_num),
    (hsub _ (by norm_num)).trans inter_subset_right, fun x hx => hg x (not_le.1 hx).le, hg'⟩

end Manifold3
