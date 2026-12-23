import Canon.Other.Proofs.Lemmas.Manifold.CorneredLevel
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CutCores
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CutDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.CoreFlows
import Canon.Other.Proofs.Lemmas.Topology.ClosedUnionConnected

/-!
# The edge of a core in and out of the piece

The mouth of a core is a disc, so its rim is connected. As the edge of the core in the piece less
the discs is connected and dense, that edge is connected, and so is the rest of its component in the
edge of the core, and so is the open part of the core in the piece. So no disc has its whole rim on
the cores: the rim would bound a disc in the edge of a core with the piece on both sides.

## Main results

* `Canon.Sutured.Frame.isConnected_edge_core`, `Canon.Sutured.Frame.isConnected_rim`
* `Canon.Sutured.Frame.isPreconnected_core_out`, `Canon.Sutured.Frame.isConnected_core_pos`
* `Canon.Sutured.Frame.isSurface_core_component`
* `Canon.Sutured.Frame.height_eq_zero_of_injOn_rim`, `Canon.Sutured.Frame.inter_edge_nonempty`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A point where a map is submersive and has a value in the closure of a convex set is in the
closure of the points with values in the set. -/
theorem mem_closure_preimage_of_surjective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : N → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {z : N}
    (hz : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G z)) {C : Set V} (hC : Convex ℝ C)
    (hzC : G z ∈ closure C) : z ∈ closure (G ⁻¹' C) := by
  obtain ⟨W, -, hzW, -, -, -, hbox⟩ := exists_submersion_box hG hz univ_mem
  exact closure_mono inter_subset_right ((hbox C hC).2 z hzW hzC)

/-- Near a regular zero the zeros are preconnected. -/
theorem exists_preconnected_zeros {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {z : N}
    (hz : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f z ≠ 0) {U : Set N} (hU : U ∈ 𝓝 z) :
    ∃ W : Set N, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ IsPreconnected (W ∩ {y | f y = 0}) := by
  obtain ⟨W, hW, hzW, hWU, -, -, hbox⟩ :=
    exists_submersion_box hf (fun t => exists_mfderiv_single hz t) hU
  exact ⟨W, hW, hzW, hWU, (hbox {0} (convex_singleton 0)).1⟩

/-- Near a point of a component of regular zeros all zeros are in the component. -/
theorem eventually_mem_component_zeros {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {x z : N} (hz : z ∈ connectedComponentIn {y | f y = 0} x)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f z ≠ 0) :
    ∀ᶠ y in 𝓝 z, f y = 0 → y ∈ connectedComponentIn {w | f w = 0} x := by
  obtain ⟨W, hW, hzW, -, hconn⟩ := exists_preconnected_zeros hf hd univ_mem
  filter_upwards [hW.mem_nhds hzW] with y hy hy0
  rw [connectedComponentIn_eq hz]
  exact hconn.subset_connectedComponentIn ⟨hzW, connectedComponentIn_subset {w | f w = 0} x hz⟩
    inter_subset_right ⟨hy, hy0⟩

namespace Sutured.Frame

variable {O : Set N} {P : Piece N} (F : Frame O P) (i : Fin F.card)

omit [IsManifold (𝓡 3) ∞ N] in
private theorem contMDiff_core' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) :=
  (F.isStage i).isCompactSide.contMDiff

omit [IsManifold (𝓡 3) ∞ N] in
private theorem mdifferentiableAt_core (x : N) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x :=
  (F.contMDiff_core' i x).mdifferentiableAt (by simp)

omit [IsManifold (𝓡 3) ∞ N] in
private theorem offCores_of_core_eq_zero {x : N} (hx : 0 ≤ P.height x) (hk : F.core i x = 0) :
    x ∈ offCores P F.core := ⟨hx, fun j => by
  rcases eq_or_ne j i with rfl | hne
  · exact hk.le
  · exact le_of_not_gt fun hj => (F.disjoint hne).le_bot ⟨hj.le, hk.ge⟩⟩

variable [T2Space N] [SigmaCompactSpace N]

omit [T2Space N] [SigmaCompactSpace N] in
/-- The edge of a core in the open piece less the discs is dense in that in the piece. -/
theorem subset_closure_collar :
    {x | 0 ≤ P.height x ∧ F.core i x = 0} ⊆
      closure {x | 0 < P.height x ∧ F.core i x = 0 ∧ F.disc x ≠ 1} := by
  rintro z ⟨h0, hk⟩
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hne : ∀ {y}, 0 < (F.disc y).im → F.disc y ≠ 1 := fun h h' => by simp [h'] at h
  have hd : F.disc z = 1 → z ∈ discSet P F.core F.disc := fun h =>
    ⟨F.offCores_of_core_eq_zero i h0 hk, h⟩
  rcases h0.eq_or_lt with hz | hz
  · by_cases h1 : F.disc z = 1
    · refine closure_mono ?_ (mem_closure_preimage_of_surjective
        (P.isCompactSide.contMDiff.prodMk_space ((F.contMDiff_core' i).prodMk_space him))
        (F.transverse_mouth i z (hd h1) hz.symm hk) ((convex_Ioi 0).prod
          ((convex_singleton 0).prod (convex_Ioi 0))) ?_)
      · rintro y ⟨hy1, hy2, hy3⟩
        exact ⟨hy1, hy2, hne hy3⟩
      · simp [closure_prod_eq, hz.symm, hk, h1]
    · refine closure_mono (fun y hy => ?_)
        ((isOpen_compl_singleton.preimage F.contMDiff.continuous).inter_closure ⟨h1,
          mem_closure_preimage_of_surjective
            (P.isCompactSide.contMDiff.prodMk_space (F.contMDiff_core' i))
            (F.core_transverse i z hz.symm hk) ((convex_Ioi 0).prod (convex_singleton 0))
            (by simp [closure_prod_eq, hz.symm, hk])⟩)
      exact ⟨hy.2.1, hy.2.2, hy.1⟩
  · by_cases h1 : F.disc z = 1
    · refine closure_mono (fun y hy => ?_)
        ((isOpen_lt continuous_const P.continuous_height).inter_closure ⟨hz,
          mem_closure_preimage_of_surjective ((F.contMDiff_core' i).prodMk_space him)
            (F.transverse_core i z (hd h1) hk) ((convex_singleton 0).prod (convex_Ioi 0))
            (by simp [closure_prod_eq, hk, h1])⟩)
      exact ⟨hy.1, hy.2.1, hne hy.2.2⟩
    · exact subset_closure ⟨hz, hk, h1⟩

/-- The edge of a core in the piece is connected and meets the edge of the piece in a connected
set. -/
theorem isConnected_rim : IsConnected {x | P.height x = 0 ∧ F.core i x = 0} := by
  obtain ⟨d⟩ := F.mouth i
  set M : Set N := {x | P.height x = 0 ∧ 0 ≤ F.core i x}
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨-, hbd⟩ := isTopologicalManifoldWithBoundary_corneredLevel (A := M) (ι := Unit)
    P.isCompactSide.contMDiff (σ := fun _ => F.core i) (fun _ => F.contMDiff_core' i)
    (fun x hx => by
      rcases hx.2.eq_or_lt with h | h
      · exact Eventually.of_forall fun y => ⟨fun hy => ⟨hy.1, fun _ _ => hy.2⟩,
          fun hy => ⟨hy.1, hy.2 () h.symm⟩⟩
      · filter_upwards [(F.continuous_core i).continuousAt.eventually_const_lt h] with y hy
        exact ⟨fun hy' => ⟨hy'.1, fun _ _ => hy'.2⟩, fun hy' => ⟨hy'.1, hy.le⟩⟩)
    fun x hx c v => by
      by_cases h : F.core i x = 0
      · obtain ⟨w, h1, h2⟩ := exists_mfderiv_pair (P.isCompactSide.contMDiff.mdifferentiableAt
          (by simp)) (F.mdifferentiableAt_core i x) (F.core_transverse i x hx.1 h) c (v ())
        exact ⟨w, h1, fun _ _ => h2⟩
      · obtain ⟨w, hw⟩ := exists_mfderiv_single (P.isCompactSide.regular x hx.1) c
        exact ⟨w, hw, fun _ h' => absurd h' h⟩
  obtain ⟨f, hf, -, hfM, hfs⟩ := exists_map_of_homeomorph_disc d
  have hr : f '' sphere 0 1 = {x | P.height x = 0 ∧ F.core i x = 0} := by
    rw [hfs, hbd]
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, hx.1, hx.2.ge⟩, ⟨(), hx.2⟩, rfl⟩⟩
    rintro ⟨y, ⟨-, hy⟩, rfl⟩
    exact ⟨y.2.1, hy⟩
  rw [← hr]
  exact ((isPathConnected_sphere (by simp) (0 : ℂ) zero_le_one).isConnected).image f
    (hf.mono sphere_subset_closedBall)

/-- The edge of a core in the piece is connected. -/
theorem isConnected_edge_core : IsConnected {x | 0 ≤ P.height x ∧ F.core i x = 0} := by
  refine ⟨(F.isConnected_rim i).1.mono fun x hx => ⟨hx.1.ge, hx.2⟩,
    (F.isPreconnected_collar i).subset_closure (fun x hx => ⟨hx.1.le, hx.2.1⟩)
      (F.subset_closure_collar i)⟩

/-- A component of the edge of a core is a closed surface, no sphere. -/
theorem isSurface_core_component {x : N} (hx : F.core i x = 0) :
    IsTopologicalManifoldWithBoundary 2 (connectedComponentIn {y | F.core i y = 0} x) ∧
      manifoldInterior 2 (connectedComponentIn {y | F.core i y = 0} x) = univ ∧
      IsCompact (connectedComponentIn {y | F.core i y = 0} x) ∧
      IsEmpty (connectedComponentIn {y | F.core i y = 0} x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  set Z : Set N := {y | F.core i y = 0}
  obtain ⟨hY, hYb⟩ := isTopologicalManifoldWithBoundary_corneredLevel
    (A := connectedComponentIn Z x) (ι := Empty) (σ := fun j => j.elim) (F.contMDiff_core' i)
    (fun j => j.elim) (fun z hz => by
      filter_upwards [eventually_mem_component_zeros (F.contMDiff_core' i) hz
        ((F.isStage i).isCompactSide.regular z (connectedComponentIn_subset Z x hz))] with y hy
      exact ⟨fun h => ⟨connectedComponentIn_subset Z x h, fun j => j.elim⟩, fun h => hy h.1⟩)
    fun z hz c _ => (exists_mfderiv_single ((F.isStage i).isCompactSide.regular z
      (connectedComponentIn_subset Z x hz)) c).imp fun w hw => ⟨hw, fun j => j.elim⟩
  refine ⟨hY, compl_empty_iff.1 (ext fun y => ⟨fun hy => ?_, fun h => absurd h (notMem_empty y)⟩),
    ?_, (F.isStage i).not_sphere x hx⟩
  · obtain ⟨j, -⟩ := (Set.ext_iff.1 hYb y).1 hy
    exact j.elim
  · have hc : IsClosed Z := isClosed_eq (F.continuous_core i) continuous_const
    exact (F.isStage i).isCompactSide.isCompact_zeros.of_isClosed_subset
      (isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
        |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
          (closure_minimal (connectedComponentIn_subset Z x) hc)))
      (connectedComponentIn_subset Z x)

/-- The component of the edge of a core that meets the piece is connected outside of it. -/
theorem isPreconnected_core_out {x : N} (hx : F.core i x = 0) (hx0 : 0 ≤ P.height x) :
    IsPreconnected (connectedComponentIn {y | F.core i y = 0} x ∩ {y | P.height y < 0}) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  set Y := connectedComponentIn {y | F.core i y = 0} x
  set E : Set N := {y | 0 ≤ P.height y ∧ F.core i y = 0}
  have hEY : E ⊆ Y := (F.isConnected_edge_core i).2.subset_connectedComponentIn ⟨hx0, hx⟩
    fun y hy => hy.2
  have hYk : ∀ y ∈ Y, F.core i y = 0 := connectedComponentIn_subset {y | F.core i y = 0} x
  obtain ⟨-, -, hYc, -⟩ := F.isSurface_core_component i hx
  set A : Set N := Y ∩ {y | P.height y ≤ 0}
  have hA : IsPreconnected A := by
    refine isPreconnected_of_union_of_inter (B := E)
      (hYc.isClosed.inter (isClosed_le P.continuous_height continuous_const))
      ((isClosed_le continuous_const P.continuous_height).inter
        (isClosed_eq (F.continuous_core i) continuous_const)) ?_ ?_
    · convert isPreconnected_connectedComponentIn (F := {y | F.core i y = 0}) (x := x) using 1
      exact Subset.antisymm (union_subset inter_subset_left hEY) fun y hy =>
        (le_total (P.height y) 0).imp (fun h => ⟨hy, h⟩) fun h => ⟨h, hYk y hy⟩
    · convert (F.isConnected_rim i).2 using 1
      exact Subset.antisymm (fun y hy => ⟨le_antisymm hy.1.2 hy.2.1, hy.2.2⟩)
        fun y hy => ⟨⟨hEY ⟨hy.1.ge, hy.2⟩, hy.1.le⟩, hy.1.ge, hy.2⟩
  obtain ⟨hM, hMb⟩ := isTopologicalManifoldWithBoundary_corneredLevel (A := A) (ι := Unit)
    (σ := fun _ y => -P.height y) (F.contMDiff_core' i)
    (fun _ => P.isCompactSide.contMDiff.neg) (fun z hz => by
      have hmem := eventually_mem_component_zeros (F.contMDiff_core' i) hz.1
        ((F.isStage i).isCompactSide.regular z (hYk z hz.1))
      rcases (show P.height z ≤ 0 from hz.2).eq_or_lt with h | h
      · filter_upwards [hmem] with y hy
        exact ⟨fun hy' => ⟨hYk y hy'.1, fun _ _ => neg_nonneg.2 hy'.2⟩,
          fun hy' => ⟨hy hy'.1, neg_nonneg.1 (hy'.2 () (by simp [h]))⟩⟩
      · filter_upwards [hmem, P.continuous_height.continuousAt.eventually_lt_const h] with y hy hy0
        exact ⟨fun hy' => ⟨hYk y hy'.1, fun _ h' => absurd (neg_eq_zero.1 h') h.ne⟩,
          fun hy' => ⟨hy hy'.1, hy0.le⟩⟩)
    fun z hz c v => by
      by_cases h : P.height z = 0
      · obtain ⟨w, h1, h2⟩ := exists_mfderiv_pair (P.isCompactSide.contMDiff.mdifferentiableAt
          (by simp)) (F.mdifferentiableAt_core i z) (F.core_transverse i z h (hYk z hz.1))
          (-v ()) c
        refine ⟨w, h2, fun _ _ => ?_⟩
        let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z
        rw [show (fun y => -P.height y) = -P.height from rfl,
          ((P.isCompactSide.contMDiff z).mdifferentiableAt
            (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.neg.mfderiv]
        show -D w = v ()
        rw [show D w = -v () from h1, neg_neg]
      · obtain ⟨w, hw⟩ := exists_mfderiv_single
          ((F.isStage i).isCompactSide.regular z (hYk z hz.1)) c
        exact ⟨w, hw, fun _ h' => absurd (neg_eq_zero.1 h') h⟩
  have : PreconnectedSpace A := Subtype.preconnectedSpace hA
  convert hM.isPreconnected_manifoldInterior.image _ continuous_subtype_val.continuousOn using 1
  ext y
  refine ⟨fun hy => ⟨⟨y, hy.1, show P.height y ≤ 0 from le_of_lt hy.2⟩, not_not.1 fun h => ?_,
    rfl⟩, ?_⟩
  · obtain ⟨-, hj⟩ := (Set.ext_iff.1 hMb _).1 h
    exact hy.2.ne (neg_eq_zero.1 hj)
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.2.1, show P.height z < 0 from lt_of_le_of_ne z.2.2 fun h => ?_⟩
    exact ((Set.ext_iff.1 hMb z).2 ⟨(), by simp [h]⟩) hz

/-- The open part of a core in the piece is connected. -/
theorem isConnected_core_pos : IsConnected {x | 0 < P.height x ∧ 0 < F.core i x} := by
  obtain ⟨Φ, hΦ, hΦ0, hΦh, -, hΦk, -⟩ := F.exists_coreFlow
  obtain ⟨Ψ, hΨ, hΨ0, hΨmono, hΨh, hΨk⟩ := F.exists_edgeFlow
  let f : ℝ × N → N := fun p => Ψ p.1 (Φ p.1 p.2)
  have hf : Continuous f := hΨ.comp (continuous_fst.prodMk hΦ)
  have hconn := (F.isConnected_core_side i).image (fun x => f (1, x))
    (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hsub : (fun x => f (1, x)) '' {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} ⊆
      {x | 0 < P.height x ∧ 0 < F.core i x} := by
    rintro _ ⟨x, ⟨h0, hk⟩, rfl⟩
    refine ⟨hΨh 1 _ one_pos ?_, (hΨk i 1 _).2.1 (hΦk i 1 x one_pos hk)⟩
    rcases h0.eq_or_lt with h | h
    exacts [((hΦh 1 x).2.2 h.symm).ge, ((hΦh 1 x).1.2 h).le]
  refine ⟨hconn.1.mono hsub, isPreconnected_of_forall_pair fun x hx y hy => ?_⟩
  have hpath : ∀ z ∈ {x | 0 < P.height x ∧ 0 < F.core i x},
      (fun t => f (t, z)) '' Icc 0 1 ⊆ {x | 0 < P.height x ∧ 0 < F.core i x} := by
    rintro z ⟨h0, hk⟩ _ ⟨t, ht, rfl⟩
    refine ⟨((hΦh t z).1.2 h0).trans_le (hΨmono t _ ht.1), (hΨk i t _).2.1 ?_⟩
    rcases ht.1.eq_or_lt with h | h
    · rwa [← h, hΦ0]
    · exact hΦk i t z h hk.le
  have hf0 : ∀ z, f (0, z) = z := fun z => by simp [f, hΦ0, hΨ0]
  have hp : ∀ z, IsPreconnected ((fun t => f (t, z)) '' Icc (0 : ℝ) 1) := fun z =>
    isPreconnected_Icc.image _ (hf.comp (continuous_id.prodMk continuous_const)).continuousOn
  refine ⟨(fun t => f (t, x)) '' Icc 0 1 ∪ (fun x => f (1, x)) ''
    {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} ∪ (fun t => f (t, y)) '' Icc 0 1,
    union_subset (union_subset (hpath x hx) hsub) (hpath y hy),
    .inl (.inl ⟨0, ⟨le_rfl, zero_le_one⟩, hf0 x⟩), .inr ⟨0, ⟨le_rfl, zero_le_one⟩, hf0 y⟩, ?_⟩
  have hend : ∀ z ∈ {x | 0 < P.height x ∧ 0 < F.core i x},
      f (1, z) ∈ (fun x => f (1, x)) '' {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} :=
    fun z hz => ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩
  have hm : ∀ z, f (1, z) ∈ (fun t => f (t, z)) '' Icc (0 : ℝ) 1 := fun z =>
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  exact ((hp x).union (f (1, x)) (hm x) (hend x hx) hconn.2).union
    (f (1, y)) (.inr (hend y hy)) (hm y) (hp y)

/-- A simple closed curve of the edge of a core in the piece that follows the discs away from the
edge of the piece and spans a singular disc in the piece stays in the edge of the piece. -/
theorem height_eq_zero_of_injOn_rim {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1))
    (hfP : MapsTo f (closedBall 0 1) P.side) (hfi : InjOn f (sphere 0 1))
    (hall : ∀ z ∈ sphere (0 : ℂ) 1, F.core i (f z) = 0)
    (hd : ∀ z ∈ sphere (0 : ℂ) 1, 0 < P.height (f z) → F.disc (f z) = 1) :
    ∀ z ∈ sphere (0 : ℂ) 1, P.height (f z) = 0 := by
  -- the rim bounds a disc in the edge of the core
  intro z₀ hz₀
  by_contra hne
  have h0 : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ P.height (f z) := fun z hz =>
    hfP (sphere_subset_closedBall hz)
  have hpos : 0 < P.height (f z₀) := (h0 z₀ hz₀).lt_of_ne' hne
  obtain ⟨f₁, hf₁, hf₁C, he₁⟩ := F.discsRetreat i f hf hfP
    fun z hz => ⟨h0 z hz, (hall z hz).ge⟩
  obtain ⟨f₂, hf₂, hf₂Z, he₂⟩ := (F.isStage i).hasInjectiveEdge.discsRetreat f₁ hf₁
    (fun z hz => (hf₁C hz).2) fun z hz => by
      show F.core i (f₁ z) = 0
      rw [he₁ hz]
      exact hall z hz
  set Y := connectedComponentIn {y | F.core i y = 0} (f z₀)
  have hf₂Y : MapsTo f₂ (closedBall 0 1) Y := fun z hz =>
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hf₂).subset_connectedComponentIn
      ⟨z₀, sphere_subset_closedBall hz₀, (he₂ hz₀).trans (he₁ hz₀)⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hf₂Z hw) (mem_image_of_mem f₂ hz)
  have hEY : {x | 0 ≤ P.height x ∧ F.core i x = 0} ⊆ Y :=
    (F.isConnected_edge_core i).2.subset_connectedComponentIn ⟨h0 z₀ hz₀,
      hall z₀ hz₀⟩ fun y hy => hy.2
  obtain ⟨-, hYi, hYc, -⟩ := F.isSurface_core_component i (hall z₀ hz₀)
  have hP := hasPlaneCharts_of_manifoldInterior_eq_univ hYi
  classical
  let g : ℂ → Y := fun z => if h : f₂ z ∈ Y then ⟨f₂ z, h⟩ else ⟨f z₀, hEY ⟨h0 z₀ hz₀, hall z₀ hz₀⟩⟩
  have hg : ∀ z ∈ closedBall (0 : ℂ) 1, (g z : N) = f₂ z := fun z hz =>
    by simp [g, hf₂Y hz]
  have hgf : ∀ z ∈ sphere (0 : ℂ) 1, (g z : N) = f z := fun z hz => by
    rw [hg z (sphere_subset_closedBall hz), he₂ hz, he₁ hz]
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hP (F := g)
    (IsInducing.subtypeVal.continuousOn_iff.2 (hf₂.congr hg))
    fun a ha b hb h => hfi ha hb (by rw [← hgf a ha, ← hgf b hb, h])
  set K := G '' closedBall 0 1
  set B := G '' ball 0 1
  set T : Set Y := Subtype.val ⁻¹' {x | 0 < P.height x ∧ F.core i x = 0 ∧ F.disc x ≠ 1}
  have hTimg : Subtype.val '' T = {x | 0 < P.height x ∧ F.core i x = 0 ∧ F.disc x ≠ 1} :=
    image_preimage_eq_of_subset fun y hy => ⟨⟨y, hEY ⟨hy.1.le, hy.2.1⟩⟩, rfl⟩
  have hT : IsPreconnected T :=
    IsInducing.subtypeVal.isPreconnected_image.1 (hTimg.symm ▸ F.isPreconnected_collar i)
  have hTcl : ∀ y : Y, 0 < P.height y → y ∈ closure T := fun y hy => by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, hTimg]
    exact F.subset_closure_collar i
      ⟨hy.le, connectedComponentIn_subset {w | F.core i w = 0} (f z₀) y.2⟩
  have hKB : K = B ∪ G '' sphere 0 1 := by rw [← image_union, ball_union_sphere]
  have hBo : IsOpen B := hG.isOpen_image_ball hP
  have hKc : IsClosed K := hG.isCompact_image.isClosed
  have hcov : T ⊆ B ∪ Kᶜ := fun y hy => by
    by_cases hyK : y ∈ K
    · rw [hKB] at hyK
      refine .inl (hyK.resolve_right fun hys => ?_)
      obtain ⟨z, hz, hzy⟩ := hGs.le hys
      refine hy.2.2 ?_
      have hyf : (y : N) = f z := hzy ▸ hgf z hz
      rw [hyf]
      exact hd z hz (hyf ▸ hy.1)
    · exact .inr hyK
  have hdis : Disjoint B Kᶜ := disjoint_left.2 fun y hy h => h (hKB ▸ .inl hy)
  -- near a point of the rim both sides of the disc meet the collar
  obtain ⟨z, hz, hzy⟩ := hGs.ge (mem_image_of_mem g hz₀)
  have hU : IsOpen {y : Y | 0 < P.height y} :=
    isOpen_lt continuous_const (P.continuous_height.comp continuous_subtype_val)
  have hzU : 0 < P.height (G z) := by
    rw [hzy, hgf z₀ hz₀]
    exact hpos
  have hmeetB : (T ∩ B).Nonempty := by
    obtain ⟨b, hbU, hbB⟩ := mem_closure_iff.1
      (hG.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le) _ hU hzU
    obtain ⟨b', hb', hb'T⟩ := mem_closure_iff.1 (hTcl b hbU) B hBo hbB
    exact ⟨b', hb'T, hb'⟩
  have hmeetO : (T ∩ Kᶜ).Nonempty := by
    obtain ⟨b, hbU, hbK⟩ : ({y : Y | 0 < P.height y} ∩ Kᶜ).Nonempty := by
      refine mem_closure_iff.1 ?_ _ hU hzU
      rw [closure_compl]
      exact hG.notMem_interior hP (mem_sphere_zero_iff_norm.1 hz)
    obtain ⟨b', hb', hb'T⟩ := mem_closure_iff.1 (hTcl b hbU) _ hKc.isOpen_compl hbK
    exact ⟨b', hb'T, hb'⟩
  obtain ⟨y, -, hy, hy'⟩ := hT B Kᶜ hBo hKc.isOpen_compl hcov hmeetB hmeetO
  exact disjoint_left.1 hdis hy hy'

omit i in
/-- Each disc meets the edge of the piece. -/
theorem inter_edge_nonempty {D : Set N} (hD : D ∈ F.discs) : (D ∩ P.edge).Nonempty := by
  by_contra hne
  obtain ⟨x₀, hx₀, rfl⟩ := hD
  set S := discSet P F.core F.disc
  set D := connectedComponentIn S x₀
  obtain ⟨hX, hXb⟩ := F.isTopologicalManifoldWithBoundary_discSet
  obtain ⟨d⟩ := F.isDisc x₀ hx₀
  obtain ⟨f, hf, hfi, hfD, hfs⟩ := exists_map_of_homeomorph_disc d
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hDo : IsOpen (Subtype.val ⁻¹' D : Set S) := by
    have := hX.locallyPathConnectedSpace
    rw [show Subtype.val ⁻¹' D = connectedComponent (⟨x₀, hx₀⟩ : S) by
      rw [show D = _ from connectedComponentIn_eq_image hx₀,
        preimage_image_eq _ Subtype.val_injective]]
    exact isOpen_connectedComponent
  have hDS : D ⊆ S := connectedComponentIn_subset _ _
  have hemb : IsOpenEmbedding (inclusion hDS) :=
    ⟨IsEmbedding.inclusion hDS, by
      rw [range_inclusion]
      exact hDo⟩
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, ∃ j, F.core j (f z) = 0 := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hfs.le (mem_image_of_mem f hz)
    have hb := (Set.ext_iff.1 hXb (inclusion hDS w)).1
      ((mem_manifoldBoundary_iff_of_isOpenEmbedding hemb w).2 hw)
    refine (hb.resolve_left fun h => hne ⟨f z, hwz ▸ w.2, ?_⟩).imp fun j hj => hwz ▸ hj
    rw [← hwz]
    exact h
  have hcl : ∀ j, IsClosed {y | F.core j y = 0} := fun j =>
    isClosed_eq (F.continuous_core j) continuous_const
  have hC : IsPreconnected (f '' sphere 0 1) :=
    (isPathConnected_sphere (by simp) (0 : ℂ) zero_le_one).isConnected.isPreconnected.image f
      (hf.mono sphere_subset_closedBall)
  obtain ⟨i, hi⟩ := hrim 1 (by simp)
  have hall : ∀ z ∈ sphere (0 : ℂ) 1, F.core i (f z) = 0 := by
    intro z hz
    by_contra hne'
    obtain ⟨j, hj⟩ := hrim z hz
    obtain ⟨w, -, hwi, hwu⟩ := isPreconnected_closed_iff.1 hC _
      (⋃ k ∈ {k | k ≠ i}, {w | F.core k w = 0}) (hcl i)
      ((toFinite _).isClosed_biUnion fun k _ => hcl k)
      (by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨k, hk⟩ := hrim w hw
        by_cases h : k = i
        · exact .inl (h ▸ hk)
        · exact .inr (mem_biUnion (show k ∈ {k | k ≠ i} from h) hk))
      ⟨f 1, mem_image_of_mem f (by simp), hi⟩
      ⟨f z, mem_image_of_mem f hz,
        mem_biUnion (show j ∈ {k | k ≠ i} from fun (h : j = i) => hne' (h ▸ hj)) hj⟩
    obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 hwu
    exact (F.disjoint hk).le_bot ⟨(show F.core k w = 0 from hwk).ge,
      (show F.core i w = 0 from hwi).ge⟩
  have hfS : MapsTo f (closedBall 0 1) S := fun z hz => hDS (hfD.le (mem_image_of_mem f hz))
  have hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < P.height (f z) := fun z hz =>
    (hfS (sphere_subset_closedBall hz)).1.1.lt_of_ne fun h =>
      hne ⟨f z, hfD.le (mem_image_of_mem f (sphere_subset_closedBall hz)), h.symm⟩
  obtain ⟨z, hz⟩ : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  exact (hpos z hz).ne' (F.height_eq_zero_of_injOn_rim i hf (fun z hz => (hfS hz).1.1)
    (hfi.mono sphere_subset_closedBall) hall
    (fun z hz _ => (hfS (sphere_subset_closedBall hz)).2) z hz)

end Sutured.Frame

end Canon

end
