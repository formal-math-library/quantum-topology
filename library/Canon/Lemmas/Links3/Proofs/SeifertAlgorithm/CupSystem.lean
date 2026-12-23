/-
Discs under the Seifert circles: the cups of the proofs and the discs of the official surfaces.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Cups
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Surface.MarkedConvex

/-!
# Discs under the Seifert circles

The surfaces of Seifert's algorithm cap the Seifert circles by disjoint discs.  Officially these are
closed topological discs on one side of the plane.  The proofs use systems of cups, smooth discs
under the plane.  The cups are those among the official discs under the plane which are smooth and
meet the plane at a right angle.

## Main definition

* `Published3.Links.CupSystem.withWalls A C`: the set `A` with walls that rise from the curve `C`.

## Main results

* `Published3.Links.CupSystem.exists_discs`: the cups are closed discs that cap the curves.
* `Published3.Links.CupSystem.isCupSystem_range_iff`: which closed discs are cups.
-/

open scoped Manifold ContDiff
open Set Diagram Knot.SeifertAlgorithm

namespace Published3.Links.CupSystem

variable {ι : Type*} {C : ι → Set E2}

/-- A set with the walls that rise from its rim: the part above the plane of the vertical cylinder
over the curve `C`. -/
def withWalls (A : Set E3) (C : Set E2) : Set E3 := A ∪ {q | vertProj q ∈ C ∧ 0 ≤ q 2}

/-- A smooth surface near a point is the zero set of a smooth function without critical point
there. -/
theorem exists_equation {A : Set E3} {p : E3} (h : Knot.IsSurfaceAt A p) :
    ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f p ≠ 0 ∧
      A ∩ U = {q | f q = 0} ∩ U := by
  obtain ⟨φ, hφ, hp, hA⟩ := h
  have h1 : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have h2 : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  have d1 : DifferentiableAt ℝ φ p :=
    (h1.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ φ.symm (φ p) :=
    (h2.contDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).differentiableAt (by simp)
  let π : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨φ.source, fun q => φ q 0, φ.open_source, hp, π.contDiff.comp_contDiffOn h1, fun h0 => ?_,
    ?_⟩
  · have h3 : HasFDerivAt (fun y => φ (φ.symm y)) ((fderiv ℝ φ p).comp (fderiv ℝ φ.symm (φ p)))
        (φ p) := HasFDerivAt.comp (φ p) (by rw [φ.left_inv hp]; exact d1.hasFDerivAt) d2.hasFDerivAt
    have h4 : HasFDerivAt (fun y => φ (φ.symm y)) (ContinuousLinearMap.id ℝ E3) (φ p) :=
      (hasFDerivAt_id _).congr_of_eventuallyEq (by
        filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with y hy using φ.right_inv hy)
    have h5 := DFunLike.congr_fun (h3.unique h4) (EuclideanSpace.single 0 1)
    have h6 : fderiv ℝ (fun q => φ q 0) p = π.comp (fderiv ℝ φ p) :=
      (π.hasFDerivAt.comp p d1.hasFDerivAt).fderiv
    have h7 := DFunLike.congr_fun (h6.symm.trans h0)
      (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 0 1))
    have h8 : π (fderiv ℝ φ p (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 0 1))) = 1 := by
      refine (congrArg π h5).trans ?_
      simp [π]
    exact one_ne_zero (h8.symm.trans h7)
  · ext q
    constructor
    · rintro ⟨hq, hqs⟩
      exact ⟨(hA.subset ⟨q, ⟨hqs, hq⟩, rfl⟩).2, hqs⟩
    · rintro ⟨hq, hqs⟩
      obtain ⟨q', ⟨h3, h4⟩, h5⟩ := hA.superset ⟨φ.map_source hqs, hq⟩
      exact ⟨φ.injOn h3 hqs h5 ▸ h4, hqs⟩

/-- **Cups are discs.**  The cups are disjoint closed discs that cap the curves, with their insides
under the plane. -/
theorem exists_discs {cup : ι → Set E3} (h : IsCupSystem C cup) :
    ∃ δ : ι → Metric.closedBall (0 : ℂ) 1 → E3, (∀ i, range (δ i) = cup i) ∧
      (∀ i, Topology.IsEmbedding (δ i) ∧ δ i '' {z | ‖(z : ℂ)‖ = 1} = (fun q => lift q 0) '' C i) ∧
      Pairwise (fun i j => Disjoint (range (δ i)) (range (δ j))) ∧
      ∀ i (z : Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → δ i z 2 < 0 := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  choose δ hδ hr h0 using h.exists_disc
  have hmem : ∀ i z, δ i z ∈ cup i := fun i z => hr i ▸ mem_range_self z
  refine ⟨fun i => δ i, hr, fun i => ⟨((δ i).continuous.isClosedEmbedding (hδ i)).isEmbedding, ?_⟩,
    fun i j hij => ?_, fun i z hz => (h.le i _ (hmem i z)).lt_of_ne (mt (h0 i z).1 hz.ne)⟩
  · ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz := (h0 i z).2 hz
      exact ⟨_, (h.rim i _ hz).1 (hmem i z), by
        show lift (vertProj (δ i z)) 0 = δ i z
        rw [← hz, lift_vertProj]⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, hz⟩ := (hr i).superset ((h.rim i (lift q 0) rfl).2 (by rwa [vertProj_lift]))
      exact ⟨z, (h0 i z).1 (congrArg (fun q : E3 => q 2) hz), hz⟩
  · show Disjoint (range (δ i)) (range (δ j))
    rw [hr, hr]
    exact h.disjoint hij

/-- **Cups.**  Let the curves `C i` be capped from below by disjoint closed discs.  The discs are a
system of cups of the proofs exactly when they are smooth surfaces that meet the plane at a right
angle, so that the walls over the curves continue them smoothly. -/
theorem isCupSystem_range_iff {δ : ι → Metric.closedBall (0 : ℂ) 1 → E3}
    (hδ : ∀ i, Topology.IsEmbedding (δ i) ∧
      δ i '' {z | ‖(z : ℂ)‖ = 1} = (fun q => lift q 0) '' C i)
    (hd : Pairwise fun i j => Disjoint (range (δ i)) (range (δ j)))
    (hn : ∀ i (z : Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → δ i z 2 < 0) :
    IsCupSystem C (fun i => range (δ i)) ↔
      ∀ i, ∀ q ∈ range (δ i), Knot.IsSurfaceAt (withWalls (range (δ i)) (C i)) q := by
  have hrim : ∀ i (q : E3), q 2 = 0 → (q ∈ range (δ i) ↔ vertProj q ∈ C i) := fun i q hq => by
    constructor
    · rintro ⟨z, rfl⟩
      have hz : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2)
        (not_lt.1 fun h => (hn i z h).ne hq)
      obtain ⟨p, hp, e⟩ := (hδ i).2.subset ⟨z, hz, rfl⟩
      rw [← e]
      exact (vertProj_lift p 0).symm ▸ hp
    · intro h
      obtain ⟨z, -, e⟩ := (hδ i).2.superset ⟨_, h, rfl⟩
      exact ⟨z, e.trans (by show lift (vertProj q) 0 = q; rw [← hq, lift_vertProj])⟩
  have hle : ∀ i, ∀ q ∈ range (δ i), q 2 ≤ 0 := by
    rintro i _ ⟨z, rfl⟩
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
    · exact (hn i z h).le
    · obtain ⟨p, -, e⟩ := (hδ i).2.subset ⟨z, h, rfl⟩
      rw [← e]
      exact le_rfl
  have hbelow : IsOpen {q : E3 | q 2 < 0} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const
  have hwalls : ∀ i, withWalls (range (δ i)) (C i) ∩ {q : E3 | q 2 < 0} =
      range (δ i) ∩ {q : E3 | q 2 < 0} := fun i => by
    ext q
    refine and_congr_left fun hq => or_iff_left fun h => ?_
    exact absurd h.2 (not_le.2 hq)
  constructor
  · intro h i q hq
    rcases (hle i q hq).lt_or_eq with h0 | h0
    · exact (h.isSurfaceAt i q hq h0).of_inter_eq hbelow h0 (hwalls i).symm
    · obtain ⟨U, f, hU, hqU, hf, hdf, -, h1, h2⟩ := h.exists_chart i _ ((hrim i q h0).1 hq)
      rw [← h0, lift_vertProj] at hqU hdf
      refine Knot.isSurfaceAt_of_levelSet hU hqU (contMDiffOn_iff_contDiffOn.2 hf)
        (by rwa [mfderiv_eq_fderiv]) ?_
      rw [withWalls, union_inter_distrib_right, h1, ← h2, ← union_inter_distrib_right]
      ext q
      refine and_congr_left fun _ => ?_
      constructor
      · rintro (h | h) <;> exact h.1
      · exact fun h => (le_total (q 2) 0).imp (⟨h, ·⟩) (⟨h, ·⟩)
  · intro h
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    refine ⟨fun i => isCompact_range (hδ i).1.continuous, hle, hrim, hd,
      fun i q hq h0 => (h i q hq).of_inter_eq hbelow h0 (hwalls i), fun i p hp => ?_, fun i => ?_,
      fun i l hl hlC => ?_⟩
    · have hp' : vertProj (lift p 0) ∈ C i := (vertProj_lift p 0).symm ▸ hp
      obtain ⟨U, f, hU, hpU, hf, hdf, hA⟩ := exists_equation (h i _ ((hrim i (lift p 0) rfl).2 hp'))
      have hmem : ∀ q ∈ U, (q ∈ withWalls (range (δ i)) (C i) ↔ f q = 0) := fun q hq =>
        ⟨fun h => (hA.subset ⟨h, hq⟩).1, fun h => (hA.superset ⟨h, hq⟩).1⟩
      refine ⟨U, f, hU, hpU, hf, hdf, ?_, ?_, ?_⟩
      · -- the wall over the point lies in the zero set
        have hc : HasDerivAt (fun t : ℝ => lift p t) (EuclideanSpace.single 2 1) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => lift p 0 + t • (EuclideanSpace.single 2 1 : E3))
              (EuclideanSpace.single 2 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single 2 1 : E3)).const_add (lift p 0)
          refine h1.congr_of_eventuallyEq (.of_forall fun t => ?_)
          ext i
          fin_cases i <;> simp [lift]
        have h1 : HasDerivAt (fun t : ℝ => f (lift p t))
            (fderiv ℝ f (lift p 0) (EuclideanSpace.single 2 1)) 0 :=
          ((hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            (0 : ℝ) hc
        have h2 : HasDerivWithinAt (fun t : ℝ => f (lift p t)) 0 (Ici 0) 0 := by
          refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [self_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hpU))]
              with t ht htU
            exact (hmem _ htU).1 (Or.inr ⟨(vertProj_lift p t).symm ▸ hp, ht⟩)
          · exact (hmem _ hpU).1 (Or.inr ⟨hp', le_rfl⟩)
        exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1.hasDerivWithinAt h2
      · ext q
        refine and_congr_left fun hq => ⟨fun h1 => ⟨(hmem q hq).1 (Or.inl h1), hle i q h1⟩, ?_⟩
        rintro ⟨h1, h2⟩
        exact ((hmem q hq).2 h1).elim id fun h3 => (hrim i q (le_antisymm h2 h3.2)).2 h3.1
      · ext q
        refine and_congr_left fun hq => ⟨fun ⟨h1, h2⟩ => ?_, fun h1 => ⟨(hmem q hq).1 (Or.inr h1),
          h1.2⟩⟩
        exact ((hmem q hq).2 h1).elim
          (fun h3 => ⟨(hrim i q (le_antisymm (hle i q h3) h2)).1 h3, h2⟩) id
    · refine ⟨⟨δ i, (hδ i).1.continuous⟩, (hδ i).1.injective, rfl,
        fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun h' => (hn i z h').ne h)
      · obtain ⟨p, -, e⟩ := (hδ i).2.subset ⟨z, h, rfl⟩
        exact (congrArg (fun q : E3 => q 2) e).symm
    · have hl' : Surface.IsClosedChain (l.map liftArc) :=
        Surface.IsClosedChain.of_map hl (by simp) vertProj
          (fun x hx y hy hxy => by
            obtain ⟨_, hc, s, rfl⟩ := mem_iUnion₂.1 hx
            obtain ⟨_, hc', t, rfl⟩ := mem_iUnion₂.1 hy
            obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
            obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc'
            exact congrArg (fun q => lift q 0)
              ((vertProj_lift (a s) 0).symm.trans (hxy.trans (vertProj_lift (b t) 0))))
          fun j hj s => by
            simp only [List.getElem_map]
            exact vertProj_lift _ 0
      refine Surface.isMarked_range_of_convex (convex_closedBall 0 1) (isCompact_closedBall 0 1)
        (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, Metric.mem_ball_self one_pos⟩) (δ i)
        (hδ i).1.continuous (hδ i).1.injective hl' fun c hc => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      rintro _ ⟨s, rfl⟩
      obtain ⟨z, hz, e⟩ := (hδ i).2.superset ⟨a s, hlC ▸ mem_biUnion ha (mem_range_self s), rfl⟩
      refine ⟨z, ?_, e⟩
      show (z : ℂ) ∈ frontier (Metric.closedBall (0 : ℂ) 1)
      rw [frontier_closedBall _ one_ne_zero]
      exact mem_sphere_zero_iff_norm.2 hz

end Published3.Links.CupSystem
