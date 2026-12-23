/-
The core of an irreducible manifold cut along discs is a ball.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold.OrientationCover.SimplyConnected
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.FrameBand
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.CutCore
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.BoundaryCohomology
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Components

/-!
# Cutting along discs down to a ball

In a compact irreducible 3-manifold, orientable or not, a system of discs, each meeting the
boundary, with path connected complement in which every loop is null-homotopic in the manifold,
has a ball as core: the rounded core is simply connected, so orientable with a sphere in its
boundary, and the ball that this sphere bounds cannot reach the boundary of the manifold.

## Main results

* `Manifold3.exists_halfCharts_superlevel`: a regular superlevel in the interior.
* `Manifold3.exists_cutCore_homeomorph_closedBall`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Manifold3

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X]

/-- A superlevel in the interior of a smooth function, regular at the level, is the upper half in
a smooth chart round each of its points, with exactly the level on the bounding plane. -/
theorem exists_halfCharts_superlevel {g : X → ℝ} (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g) {c : ℝ}
    (hint : {x | c ≤ g x} ⊆ (𝓡∂ 3).interior X)
    (hreg : ∀ x, g x = c → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x v ≠ (0 : ℝ))
    {x : X} (hx : c ≤ g x) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ e.source ∧
      ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ e.symm e.target ∧
      (g x = c → e x 0 = 0) ∧ ∀ y ∈ e.source, y ∈ {x | c ≤ g x} ↔ 0 ≤ e y 0 := by
  -- a chart of the interior, moved by a translation of the half-space
  obtain ⟨d, hd, hxd, hd0, hcoord⟩ : ∃ d ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ X, x ∈ d.source ∧
      0 < (d x).val 0 ∧ (g x = c → ∀ y ∈ d.source, (d y).val 2 = g y) := by
    have hxi := hint hx
    have hnb : x ∉ (𝓡∂ 3).boundary X := fun h =>
      (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3) (M := X)).le_bot ⟨hxi, h⟩
    by_cases hgx : g x = c
    · obtain ⟨v, hv⟩ := hreg x hgx
      obtain ⟨d, hd, hxd, -, hy⟩ := Canon.exists_levelChart isOpen_univ hg.contMDiffOn (mem_univ x)
        ⟨v, fun h => absurd h hnb, hv⟩
      exact ⟨d, hd, hxd, lt_of_le_of_ne (d x).2 fun h =>
        hnb ((Canon.mem_boundary_iff_chart_zero d hxd).2 h.symm), fun _ => hy⟩
    · exact ⟨_, IsManifold.chart_mem_maximalAtlas x, mem_chart_source _ x,
        lt_of_le_of_ne (chartAt (EuclideanHalfSpace 3) x x).2 fun h =>
          hnb ((Canon.mem_boundary_iff_chart_zero _ (mem_chart_source _ x)).2 h.symm),
        fun h => absurd h hgx⟩
  set J := 𝓡∂ 3
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {z | 0 < z 0}
  have hU : IsOpen U := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have hval : ∀ z ∈ U, (J.symm z).val = z := fun z hz => J.right_inv (by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (le_of_lt hz : (0 : ℝ) ≤ z 0))
  let m : OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := Subtype.val
      invFun := J.symm
      source := Subtype.val ⁻¹' U
      target := U
      map_source' := fun z hz => hz
      map_target' := fun z hz => show (J.symm z).val ∈ U by rwa [hval z hz]
      left_inv' := fun z _ => J.left_inv z
      right_inv' := hval
      open_source := hU.preimage continuous_subtype_val
      open_target := hU
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := J.continuous_symm.continuousOn }
  let A : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    if g x = c then
      { toFun := fun z => !₂[z 2 - c, z 1, z 0]
        invFun := fun z => !₂[z 2, z 1, z 0 + c]
        left_inv := fun z => by ext i; fin_cases i <;> simp
        right_inv := fun z => by ext i; fin_cases i <;> simp
        continuous_toFun := (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
        continuous_invFun := (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop) }
    else Homeomorph.refl _
  have hA : ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ A.symm := by
    by_cases hgx : g x = c
    · simp only [A, if_pos hgx]
      refine ⟨contDiff_euclidean.2 fun i => ?_, contDiff_euclidean.2 fun i => ?_⟩ <;>
        fin_cases i
      exacts [(contDiff_euclidean.1 contDiff_id 2).sub contDiff_const,
        contDiff_euclidean.1 contDiff_id 1, contDiff_euclidean.1 contDiff_id 0,
        contDiff_euclidean.1 contDiff_id 2, contDiff_euclidean.1 contDiff_id 1,
        (contDiff_euclidean.1 contDiff_id 0).add contDiff_const]
    · simp only [A, if_neg hgx]
      exact ⟨contDiff_id, contDiff_id⟩
  let e₀ := (d.trans m).trans A.toOpenPartialHomeomorph
  have hs₀ : ContMDiffOn J (𝓡 3) ∞ e₀ e₀.source :=
    hA.1.contMDiff.comp_contMDiffOn (J.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hd).mono fun y hy => hy.1.1))
  have hs₁ : ContMDiffOn (𝓡 3) J ∞ e₀.symm e₀.target := by
    refine (contMDiffOn_symm_of_mem_maximalAtlas hd).comp
      (J.contMDiffOn_symm.comp hA.2.contMDiff.contMDiffOn fun z hz => ?_) fun z hz => hz.2.2
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (le_of_lt hz.2.1 : (0 : ℝ) ≤ (A.symm z) 0)
  have hx₀ : x ∈ e₀.source := ⟨⟨hxd, hd0⟩, trivial⟩
  by_cases hgx : g x = c
  · have he : ∀ y ∈ e₀.source, e₀ y 0 = g y - c := fun y hy => by
      show A ((d y).val) 0 = _
      simp only [A, if_pos hgx]
      show (d y).val 2 - c = _
      rw [hcoord hgx y hy.1.1]
    exact ⟨e₀, hx₀, hs₀, hs₁, fun _ => by rw [he x hx₀, hgx, sub_self], fun y hy => by
      rw [he y hy]; exact (sub_nonneg (α := ℝ)).symm⟩
  · have hxc : c < g x := lt_of_le_of_ne hx (Ne.symm hgx)
    refine ⟨e₀.restrOpen {y | c < g y} (isOpen_lt continuous_const hg.continuous),
      ⟨hx₀, hxc⟩, hs₀.mono fun y hy => hy.1, hs₁.mono fun z hz => hz.1, fun h => absurd h hgx,
      fun y hy => iff_of_true (show c ≤ g y from le_of_lt hy.2) ?_⟩
    show 0 ≤ A ((d y).val) 0
    simp only [A, if_neg hgx]
    exact (d y).2

open Canon

omit [IsManifold (𝓡∂ 3) ∞ X] in
/-- A point below one half of the cut function is joined to the boundary by a connected set below
one half, if every component of the surface meets the boundary. -/
private theorem exists_preconnected_lt_to_boundary {S : Set X}
    (D : CutFrame S) (hrim : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 X).Nonempty)
    {y : X} (hy : D.cutFunction y < 1 / 2) :
    ∃ C : Set X, IsPreconnected C ∧ y ∈ C ∧ (∀ z ∈ C, D.cutFunction z < 1 / 2) ∧
      ∃ z ∈ C, z ∈ manifoldBoundary 3 X := by
  by_cases hlow : ∃ q, D.collar q = y ∧ (q.2 : ℝ) ≤ D.depth
  · -- down the collar
    obtain ⟨q, rfl, hq⟩ := hlow
    let c : unitInterval → X := fun t => D.collar (q.1, ⟨t * q.2, mul_nonneg t.2.1 q.2.2.1,
      (mul_le_of_le_one_left q.2.2.1 t.2.2).trans_lt q.2.2.2⟩)
    refine ⟨range c, isPreconnected_range (D.isCollar.isOpenEmbedding.continuous.comp
      (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))), ⟨1, by simp [c]⟩,
      forall_mem_range.2 fun t => lt_of_le_of_lt ?_ hy, c 0, mem_range_self _, ?_⟩
    · have ht : (t * q.2 : ℝ) ≤ q.2 := mul_le_of_le_one_left q.2.2.1 t.2.2
      simp only [c]
      rw [CutFrame.cutFunction, CutFrame.cutFunction, D.collarFactor_collar,
        D.collarFactor_collar, D.slabFactor_collar (ht.trans hq), D.slabFactor_collar hq]
      refine mul_le_mul_of_nonneg_right ?_ (D.slabFactor_mem _).1
      exact Real.smoothTransition.monotone (sub_le_sub_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht zero_le_two) D.depth_pos.le) 1)
    · simp only [c, Set.Icc.coe_zero, zero_mul]
      rw [D.isCollar.apply_zero]
      exact q.1.2
  · -- across the slab and along the surface
    have h1 : D.collarFactor y = 1 := by
      by_cases hr : y ∈ range D.collar
      · obtain ⟨q, rfl⟩ := hr
        rw [D.collarFactor_collar]
        exact collarProfile_eq_one D.depth_pos (le_of_not_ge fun h => hlow ⟨q, rfl, h⟩)
      · exact if_neg hr
    rw [CutFrame.cutFunction, h1, one_mul] at hy
    obtain ⟨p, rfl⟩ : y ∈ range D.slab := by
      by_contra hr
      rw [CutFrame.slabFactor, if_neg hr] at hy
      norm_num at hy
    obtain ⟨z, hz, hzb⟩ := hrim p.1 p.1.2
    let c : unitInterval → X := fun t => D.slab (p.1, ⟨t * p.2, abs_lt.1
      ((abs_mul _ _).trans_lt ((mul_le_of_le_one_left (abs_nonneg _)
        (by rw [abs_of_nonneg t.2.1]; exact t.2.2)).trans_lt (abs_lt.2 p.2.2)))⟩)
    refine ⟨range c ∪ connectedComponentIn S p.1, IsPreconnected.union (p.1 : X) ⟨0, ?_⟩
      (mem_connectedComponentIn p.1.2) (isPreconnected_range (D.isOpenEmbedding.continuous.comp
        (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))))
      isPreconnected_connectedComponentIn, .inl ⟨1, by simp [c]⟩, ?_, z, .inr hz, hzb⟩
    · simp only [c, Set.Icc.coe_zero, zero_mul]
      exact D.slab_zero _
    rintro w (⟨t, rfl⟩ | hw)
    · refine ((mul_le_of_le_one_left (D.slabFactor_mem _).1 (D.collarFactor_mem _).2).trans
        ?_).trans_lt hy
      simp only [c]
      rw [D.slabFactor_slab, D.slabFactor_slab]
      refine Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sq_le_sq.2 ?_) zero_le_two)
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (abs_nonneg _) t.2.2
    · rw [D.cutFunction_eq_zero (connectedComponentIn_subset _ _ hw)]
      norm_num

/-- **The core of an irreducible manifold cut along discs is a ball**, if every disc meets the
boundary, the complement is path connected and its loops are null-homotopic in the manifold. -/
theorem exists_cutCore_homeomorph_closedBall [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hirr : IsIrreducible X) {S : Set X} (hS : IsSmoothTwoSidedSurface S) (D : CutFrame S)
    (hdisc : ∀ x ∈ S,
      Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hrim : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 X).Nonempty)
    (hconn : IsPathConnected Sᶜ)
    (hloop : ∀ (x : X) (l : Path x x), (∀ t, l t ∉ S) → l.Homotopic (Path.refl x))
    (hbd : (manifoldBoundary 3 X).Nonempty) :
    Nonempty (D.cutCore ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hX3 : IsTopologicalManifoldWithBoundary 3 X :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  -- the core is simply connected
  let u := D.surfaceBand hS.1
  have hu : u.core = D.cutCore := D.surfaceBand_core hS.1
  have hcoreS : D.cutCore ⊆ Sᶜ := hu ▸ u.core_subset_compl
  have hinj : Canon.IsPi1Injective S := .of_components fun x hx => by
    obtain ⟨f⟩ := hdisc x hx
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    exact f.toHomotopyEquiv.simplyConnectedSpace
  have hpc : IsPathConnected D.cutCore := by
    have h := hconn.image' (f := fun z => u.slide SurfaceBand.pushOut (1, z))
      (u.continuousOn_slide_pushOut.comp (f := fun z : X => ((1 : unitInterval), z))
        (by fun_prop) fun z hz => ⟨mem_univ _, hz⟩)
    convert h using 1
    refine Subset.antisymm (fun z hz => ⟨z, hcoreS hz, u.slide_pushOut_of_mem_core (hu ▸ hz) 1⟩) ?_
    rintro _ ⟨z, -, rfl⟩
    exact hu ▸ u.slide_pushOut_one_mem_core z
  have : PathConnectedSpace D.cutCore := isPathConnected_iff_pathConnectedSpace.1 hpc
  have : SimplyConnectedSpace D.cutCore := by
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x l => ?_⟩
    refine Path.Homotopic.Quotient.eq.1 (D.injective_map_cutCore hS hinj
      (fun y hy => .inl (hrim y hy)) x x ?_)
    show (Path.Homotopic.Quotient.mk l).map _ = (Path.Homotopic.Quotient.mk (Path.refl x)).map _
    exact Path.Homotopic.Quotient.eq.2
      (hloop x (l.map continuous_subtype_val) fun t => hcoreS (l t).2)
  -- the rounded core is a smooth manifold with boundary
  let g := D.cutFunction
  have hg := D.contMDiff_cutFunction hS.1
  have hKint : {x | 1 / 2 ≤ g x} ⊆ (𝓡∂ 3).interior X := fun x (hx : 1 / 2 ≤ g x) =>
    D.tsupport_cutFunction_subset (subset_tsupport _ (show g x ≠ 0 by linarith))
  set K : Set X := {x | 1 / 2 ≤ g x}
  have hreg : ∀ x, g x = 1 / 2 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x v ≠ (0 : ℝ) := fun x hx =>
    D.exists_mfderiv_cutFunction_ne_zero hS.1 hx
  have hhalf := fun (x : X) (hx : x ∈ K) => exists_halfCharts_superlevel hg hKint hreg hx
  obtain ⟨cs, hK, -, hKi, -⟩ := exists_isManifold_of_halfCharts (I := 𝓡∂ 3) (L := K) (n := 3)
    fun x hx => (hhalf x hx).imp fun e ⟨h1, h2, h3, _, h4⟩ => ⟨h1, h2, h3, h4⟩
  obtain ⟨Φ, -⟩ := D.exists_homeomorph_core hS.1
  have hKc : IsClosed K := isClosed_le continuous_const hg.continuous
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : SimplyConnectedSpace K := Φ.symm.toHomotopyEquiv.simplyConnectedSpace
  have hK3 : IsTopologicalManifoldWithBoundary 3 K :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have hKedge : ∀ x : K, x ∈ manifoldBoundary 3 K ↔ g x = 1 / 2 := fun x => by
    rw [manifoldBoundary_eq_boundary, ← ModelWithCorners.compl_interior, mem_compl_iff,
      show x ∈ (𝓡∂ 3).interior K ↔ (x : X) ∈ interior K from hKi x]
    refine ⟨fun h => le_antisymm (not_lt.1 fun hlt => h (mem_interior.2
      ⟨{y | 1 / 2 < g y}, fun y hy => show 1 / 2 ≤ g y from le_of_lt hy,
        isOpen_lt continuous_const hg.continuous, hlt⟩)) x.2, fun h hi => ?_⟩
    obtain ⟨e, hxe, -, -, he0, he⟩ := hhalf x x.2
    have hW : IsOpen ((fun z : EuclideanSpace ℝ (Fin 3) => z 0) ''
        (e '' (e.source ∩ interior K))) := by
      refine (ContinuousLinearMap.isOpenMap (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ?_) _
        (e.isOpen_image_of_subset_source (e.open_source.inter isOpen_interior) inter_subset_left)
      exact fun t => ⟨EuclideanSpace.single 0 t, by simp⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW (e x 0)
      ⟨e x, ⟨x, ⟨hxe, hi⟩, rfl⟩, rfl⟩
    obtain ⟨_, ⟨y, ⟨hye, hyi⟩, rfl⟩, hy⟩ := hball (show -(δ / 2) ∈ ball (e x 0) δ by
      rw [he0 h, mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
      linarith)
    have hy' : e y 0 = -(δ / 2) := hy
    linarith [(he y hye).1 (interior_subset hyi)]
  -- its boundary has a sphere
  have : LocallyPathConnectedSpace K := hK3.locallyPathConnectedSpace
  have : IsManifold (𝓡∂ 3) 1 K := .of_le (n := ∞) (by simp)
  have hor : Canon.IsOrientableManifold 3 K := Bridge.isOrientableManifold_of_isOrientableB_halfSpace
    Manifold.nonempty_orientation_of_simplyConnectedSpace
  have : Subsingleton (FirstCohomology K) := by
    obtain ⟨a⟩ : Nonempty K := inferInstance
    have : Subsingleton (FundamentalGroup K a) := inferInstanceAs
      (Subsingleton (Path.Homotopic.Quotient a a))
    have : Subsingleton (Canon.AbelianizedFundamentalGroup ↥K a) :=
      (Quotient.mk''_surjective (α := FundamentalGroup ↥K a)).subsingleton
    have : Subsingleton (singularHomology 1 ↥K) :=
      (Canon.Hurewicz.hurewiczIso (X := ↥K) a).toLinearEquiv.toEquiv.symm.subsingleton
    exact ⟨fun φ ψ => AddMonoidHom.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
  obtain ⟨p, hp⟩ : D.cutCore.Nonempty := hpc.nonempty
  have hKne : (Φ ⟨p, hp⟩ : X) ∈ K := (Φ _).2
  have hKb : (manifoldBoundary 3 K).Nonempty := by
    by_contra hb
    rw [not_nonempty_iff_eq_empty] at hb
    have hopen : IsOpen K := by
      rw [isOpen_iff_forall_mem_open]
      exact fun x hx => ⟨{y | 1 / 2 < g y}, fun y hy => show 1 / 2 ≤ g y from le_of_lt hy,
        isOpen_lt continuous_const hg.continuous, lt_of_le_of_ne hx fun h =>
          hb.subset ((hKedge ⟨x, hx⟩).2 h.symm)⟩
    obtain ⟨w, hw⟩ := hbd
    exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3) (M := X)).le_bot
      ⟨hKint ((IsClopen.eq_univ ⟨hKc, hopen⟩ ⟨_, hKne⟩).ge (mem_univ w)),
        (manifoldBoundary_eq_boundary (n := 3) (M := X)).le hw⟩
  obtain ⟨z, hz, ⟨σ⟩⟩ : ∃ z ∈ manifoldBoundary 3 K, Nonempty
      (connectedComponentIn (manifoldBoundary 3 K) z ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    by_contra! hno
    exact not_nontrivial (FirstCohomology K)
      (nontrivial_firstCohomology_of_boundary hor hKb hno)
  -- the sphere in the manifold
  set Z : Set X := {x | g x = 1 / 2}
  have hZsub : Z ⊆ K := fun x hx => (show g x = 1 / 2 from hx).ge
  have hZs : IsSmoothTwoSidedSurface Z :=
    ⟨isClosed_eq hg.continuous continuous_const, univ, fun x => g x - 1 / 2, isOpen_univ,
      (hg.sub contMDiff_const).contMDiffOn, by ext x; simp [Z, sub_eq_zero], fun x hx => by
        obtain ⟨v, hv⟩ := hreg x hx
        refine ⟨v, fun hb => absurd hb ?_, fun h0 => hv ?_⟩
        · exact fun h => (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3) (M := X)).le_bot
            ⟨hKint (hZsub hx), h⟩
        · have := (((hg.mdifferentiableAt (by simp)).hasMFDerivAt).sub
            (hasMFDerivAt_const (1 / 2 : ℝ) x)).mfderiv
          exact (DFunLike.congr_fun this v).symm.trans h0 |> (sub_zero _).symm.trans⟩
  set Z₀ := Subtype.val '' connectedComponentIn (manifoldBoundary 3 K) z
  have hval : Subtype.val '' manifoldBoundary 3 K = Z := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (hKedge y).1 hy, fun hx =>
      ⟨⟨x, hZsub hx⟩, (hKedge _).2 hx, rfl⟩⟩
  have hZ₀ : Z₀ = connectedComponentIn Z z := by
    rw [← hval]
    refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨z, mem_connectedComponentIn hz, rfl⟩ (image_mono (connectedComponentIn_subset _ _)))
      fun y hy => ?_
    obtain ⟨v, hv, rfl⟩ := connectedComponentIn_subset _ _ hy
    have hpre : IsPreconnected ((Subtype.val : K → X) ⁻¹'
        connectedComponentIn (Subtype.val '' manifoldBoundary 3 K) z) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans
          (image_subset_range _ _))]
        exact isPreconnected_connectedComponentIn)
    refine ⟨v, hpre.subset_connectedComponentIn (mem_connectedComponentIn ⟨z, hz, rfl⟩)
      (fun w hw => ?_) hy, rfl⟩
    obtain ⟨w', hw', hww⟩ := connectedComponentIn_subset _ _ hw
    rwa [← Subtype.ext hww]
  obtain ⟨f, hf, hfo, hfS⟩ := hirr.boundsBall_of_isTwoSided
    ((hZ₀ ▸ hZs.component z).isTwoSided).toManifold3
    (((IsEmbedding.subtypeVal (p := (· ∈ K))).homeomorphImage _).symm.trans σ)
  set Bo := f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1}
  have hBint : Bo ⊆ manifoldInterior 3 X := by
    let F : EuclideanSpace ℝ (Fin 3) → X := fun v =>
      if hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then f ⟨v, hv⟩ else p
    have hF : ∀ q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, F q = f q := fun q => dif_pos q.2
    have hc : ContinuousOn F (ball 0 1) := by
      refine ContinuousOn.mono ?_ ball_subset_closedBall
      rw [continuousOn_iff_continuous_domRestrict]
      exact hf.continuous.congr fun q => (hF q).symm
    rintro _ ⟨q, hq, rfl⟩
    refine (isOpen_image_and_subset_manifoldInterior hX3 isOpen_ball hc fun v hv w hw h => ?_).2
      ⟨q, mem_ball_zero_iff.2 hq, hF q⟩
    rw [hF ⟨v, ball_subset_closedBall hv⟩, hF ⟨w, ball_subset_closedBall hw⟩] at h
    exact congrArg Subtype.val (hf.injective h)
  have hB : range f = Bo ∪ Z₀ := by
    refine Subset.antisymm ?_ (union_subset (image_subset_range _ _)
      (hfS.symm.le.trans (image_subset_range _ _)))
    rintro _ ⟨q, rfl⟩
    exact (mem_closedBall_zero_iff.1 q.2).lt_or_eq.imp (fun h => mem_image_of_mem f h)
      fun h => hfS.le (mem_image_of_mem f h)
  have hBc : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hsplit : ∀ C : Set X, IsPreconnected C → Disjoint C Z₀ → (C ∩ Bo).Nonempty → C ⊆ Bo :=
    fun C hC hCZ hne => hC.subset_left_of_subset_union hfo hBc.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (image_subset_range _ _ hy)) (fun y hy => by
        by_cases hy' : y ∈ range f
        · exact .inl ((hB.le hy').resolve_right (disjoint_left.1 hCZ hy))
        · exact .inr hy') hne
  have hZ₀Z : Z₀ ⊆ Z := hZ₀ ▸ connectedComponentIn_subset Z z
  -- the open ball stays in the rounded core
  have hBK : Bo ⊆ K := fun y hy => by
    by_contra hyK
    have hyK' : g y < 1 / 2 := not_le.1 hyK
    obtain ⟨C, hC, hyC, hle, w, hwC, hwb⟩ := exists_preconnected_lt_to_boundary D hrim hyK'
    exact hwb (hBint (hsplit C hC (disjoint_left.2 fun v hv hvZ =>
      ((hle v hv).ne (hZ₀Z hvZ))) ⟨y, hyC, hy⟩ hwC))
  -- and fills it
  have hKB : K ⊆ range f := by
    have hI := hK3.isPreconnected_manifoldInterior.image Subtype.val
      continuous_subtype_val.continuousOn
    set I₀ := Subtype.val '' manifoldInterior 3 K
    have hIB : I₀ ⊆ Bo := by
      refine hsplit I₀ hI (disjoint_left.2 ?_) ?_
      · rintro _ ⟨v, hv, rfl⟩ hvZ
        exact (hKedge v).2 (hZ₀Z hvZ) hv
      · have hq : (0 : EuclideanSpace ℝ (Fin 3)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
          mem_closedBall_self zero_le_one
        have hy : f ⟨0, hq⟩ ∈ Bo := ⟨⟨0, hq⟩, by simp, rfl⟩
        refine ⟨f ⟨0, hq⟩, ⟨⟨f ⟨0, hq⟩, hBK hy⟩, not_not.1 fun hb => ?_, rfl⟩, hy⟩
        have hb' : (⟨f ⟨0, hq⟩, hBK hy⟩ : K) ∈ (𝓡∂ 3).boundary K :=
          (manifoldBoundary_eq_boundary (n := 3) (M := K)).le hb
        exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3) (M := K)).le_bot
          ⟨(hKi _).2 (mem_interior.2 ⟨Bo, hBK, hfo, hy⟩), hb'⟩
    intro y hy
    exact (closure_minimal (hIB.trans (image_subset_range _ _)) hBc)
      (image_closure_subset_closure_image continuous_subtype_val
        ⟨⟨y, hy⟩, hK3.dense_manifoldInterior _, rfl⟩)
  have hKeq : range f = K :=
    Subset.antisymm (hB.le.trans (union_subset hBK (hZ₀Z.trans hZsub))) hKB
  exact ⟨Φ.trans ((Homeomorph.setCongr hKeq.symm).trans hf.toHomeomorph.symm)⟩

end Manifold3
