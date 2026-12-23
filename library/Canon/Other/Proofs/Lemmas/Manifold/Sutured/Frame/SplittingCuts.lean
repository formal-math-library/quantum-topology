import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarPieceDisc
import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.DiscCuts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.DiscSurface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SmallWidths
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# A child cut along the pieces of a disc system

A sheet in general position to a disc system meets it in arcs with ends on the edge. At small
widths every point of a disc off the cut is joined off it to the rim of the disc, so the pieces of
the discs in the cut are discs and the map is a disc system of every child. A child is then cut
along them, one after another, to a side that misses the ones of the map.

## Main results

* `Canon.Sutured.Piece.IsDiscSystem.eventually_isDisc_pieces`
* `Canon.Sutured.Piece.IsDiscSystem.eventually_isDiscSystem_child`
* `Canon.Sutured.Piece.IsDiscSystem.exists_cuts`
* `Canon.Sutured.Piece.IsDiscSystem.eventually_exists_cuts`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece.IsDiscSystem

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {ψ φ : N → ℂ}

variable [SigmaCompactSpace N] (hψ : P.IsDiscSystem ψ)
include hψ

/-- The ones of the map above a further function transversal to it form a surface whose boundary
is at the zeros of that function. -/
private theorem isSurface_inter {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hside : ∀ y, 0 ≤ f y → 0 ≤ P.height y)
    (htr : ∀ x ∈ P.sheet ψ, f x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, (ψ y).im)) x)) :
    IsTopologicalManifoldWithBoundary 2 (P.sheet ψ ∩ {y | 0 ≤ f y} : Set N) ∧
      manifoldBoundary 2 (P.sheet ψ ∩ {y | 0 ≤ f y} : Set N) =
        {x : (P.sheet ψ ∩ {y | 0 ≤ f y} : Set N) | f x = 0} := by
  rw [Piece.sheet_eq_discSet] at htr ⊢
  obtain ⟨h1, h2⟩ := isTopologicalManifoldWithBoundary_ones_inter (k := fun i : Fin 0 => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) hψ.contMDiff (fun x hx => hψ.norm_eq_one x hx.1)
    (fun x hx => hψ.regular x ((Piece.sheet_eq_discSet P ψ).superset hx)) (fun i => i.elim0)
      hf hside htr
    fun i => i.elim0
  exact ⟨h1, h2.trans (by ext x; simp)⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The discs together are compact. -/
theorem isCompact_sheet : IsCompact (P.sheet ψ) :=
  P.isCompact_side.inter_right (isClosed_singleton.preimage hψ.contMDiff.continuous)

variable (hφ : P.IsSheet φ) (hpos : IsTransversal P ψ φ)
include hφ hpos

omit [T2Space N] [SigmaCompactSpace N] in
/-- At small widths the edge of the cut is transversal to the discs. -/
theorem eventually_transverse_cut :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ P.sheet ψ, cutGauge φ x * P.height x = δ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (cutGauge φ y * P.height y, (ψ y).im)) x) :=
  eventually_surjective_cutGauge_mul hφ.contMDiff hφ.norm_eq_one
    (Complex.imCLM.contMDiff.comp hψ.contMDiff) hψ.isCompact_sheet (fun _ hx => hx.1)
    (fun x hx h0 _ => hψ.transverse_edge x hx h0) (fun x hx _ h1 => hpos.transverse x hx h1)
    hpos.transverse_edge

omit [T2Space N] [SigmaCompactSpace N] in
/-- Below a width up to which all widths are transversal to the discs, each point of a disc off
the cut is joined off it to the edge. -/
private theorem reaches_edge {η δ : ℝ} (hδ : 0 < δ) (hδη : δ < η)
    (hreg : ∀ x ∈ P.sheet ψ, 0 < cutGauge φ x * P.height x → cutGauge φ x * P.height x < η →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (cutGauge φ y * P.height y, (ψ y).im)) x))
    {z : N} (hz : z ∈ P.sheet ψ) (hzδ : cutGauge φ z * P.height z < δ) :
    (connectedComponentIn (P.sheet ψ ∩ {y | cutGauge φ y * P.height y < δ}) z ∩
      P.edge).Nonempty := by
  set u : N → ℝ := fun y => cutGauge φ y * P.height y
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u :=
    (contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff
  have hu0 : ∀ y ∈ P.sheet ψ, 0 ≤ u y := fun y hy => mul_nonneg (Complex.normSq_nonneg _) hy.1
  set S := P.sheet ψ ∩ {y | u y ≤ u z}
  have hzS : z ∈ S := ⟨hz, le_refl (u z)⟩
  set K := connectedComponentIn S z
  have hzK : z ∈ K := mem_connectedComponentIn hzS
  have hS : IsCompact S :=
    hψ.isCompact_sheet.inter_right (isClosed_le hu.continuous continuous_const)
  have hK : IsCompact K := by
    have := isCompact_iff_compactSpace.1 hS
    rw [show K = _ from connectedComponentIn_eq_image hzS]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hKS : K ⊆ S := connectedComponentIn_subset _ _
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨z, hzK⟩ hu.continuous.continuousOn
  have hlt : ∀ w ∈ S, u w < δ := fun w hw => lt_of_le_of_lt hw.2 hzδ
  by_cases hy0 : u y = 0
  swap
  · -- above zero a box about the least point has a lower point
    exfalso
    have hy' := (hKS hy)
    have hpos' : 0 < u y := (hu0 y hy'.1).lt_of_ne' hy0
    have hh0 : 0 < P.height y := pos_of_mul_pos_right hpos' (Complex.normSq_nonneg _)
    have hU : IsOpen {w | 0 < P.height w ∧ 0 < (ψ w).re} :=
      (isOpen_lt continuous_const P.continuous_height).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp hψ.contMDiff.continuous))
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun w => (u w, (ψ w).im) :=
      hu.prodMk_space (Complex.imCLM.contMDiff.comp hψ.contMDiff)
    obtain ⟨W, -, hyW, hWU, hWo, -, hconv⟩ := exists_submersion_box hG
      (hreg y hy'.1 hpos' ((hlt y hy').trans hδη))
      (hU.mem_nhds ⟨hh0, by simp [hy'.1.2]⟩)
    set C : Set (ℝ × ℝ) := Iic (u z) ×ˢ {0}
    have hWS : W ∩ (fun w => (u w, (ψ w).im)) ⁻¹' C ⊆ S := by
      rintro w ⟨hw, hwu, hwi : (ψ w).im = 0⟩
      have hn := hψ.norm_eq_one w (hWU hw).1.le
      refine ⟨⟨(hWU hw).1.le, Complex.ext ?_ hwi⟩, hwu⟩
      have h1 : (ψ w).re * (ψ w).re + (ψ w).im * (ψ w).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
      rw [hwi, mul_zero, add_zero] at h1
      rw [Complex.one_re]
      nlinarith [(hWU hw).2]
    have hWK : W ∩ (fun w => (u w, (ψ w).im)) ⁻¹' C ⊆ K := by
      rw [show K = connectedComponentIn S y from connectedComponentIn_eq hy]
      have hyC : y ∈ W ∩ (fun w => (u w, (ψ w).im)) ⁻¹' C :=
        ⟨hyW, hy'.2, show (ψ y).im = 0 by simp [hy'.1.2]⟩
      exact (hconv C ((convex_Iic _).prod (convex_singleton 0))).1.subset_connectedComponentIn
        hyC hWS
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hWo _ (mem_image_of_mem _ hyW)
    obtain ⟨w, hw, hwG⟩ := hball (show (u y - r / 2, (0 : ℝ)) ∈ ball (u y, (ψ y).im) r by
      rw [mem_ball, Prod.dist_eq, hy'.1.2, Complex.one_im, dist_self, Real.dist_eq, max_lt_iff]
      exact ⟨by rw [show u y - r / 2 - u y = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr)]
                linarith, hr⟩)
    obtain ⟨hwu : u w = u y - r / 2, hwi : (ψ w).im = 0⟩ := Prod.ext_iff.1 hwG
    have hwC : w ∈ W ∩ (fun w => (u w, (ψ w).im)) ⁻¹' C :=
      ⟨hw, show u w ≤ u z by linarith [show u y ≤ u z from hy'.2], hwi⟩
    linarith [show u y ≤ u w from hmin (hWK hwC)]
  -- at zero the edge or an arc of the sheet is reached
  have hsub : K ⊆ connectedComponentIn (P.sheet ψ ∩ {y | u y < δ}) z :=
    connectedComponentIn_mono z fun w hw => ⟨hw.1, hlt w hw⟩
  rcases mul_eq_zero.1 (show cutGauge φ y * P.height y = 0 from hy0) with h | h
  · have h1 : φ y = 1 := sub_eq_zero.1 (Complex.normSq_eq_zero.1 h)
    obtain ⟨w, hw, hwE⟩ := hpos.arcs y (hKS hy).1 h1
    refine ⟨w, ?_, hwE⟩
    rw [connectedComponentIn_eq (hsub hy)]
    have harc : P.sheet ψ ∩ φ ⁻¹' {1} ⊆ P.sheet ψ ∩ {y | u y < δ} := fun v hv => by
      refine ⟨hv.1, ?_⟩
      simpa [u, cutGauge, show φ v = 1 from hv.2] using hδ
    exact connectedComponentIn_mono y harc hw
  · exact ⟨y, hsub hy, h⟩

/-- At small widths the pieces of the discs in the cut are discs. -/
theorem eventually_isDisc_pieces :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ P.sheet ψ ∩ {y | 0 ≤ P.cutHeight φ δ y},
      Nonempty (connectedComponentIn (P.sheet ψ ∩ {y | 0 ≤ P.cutHeight φ δ y}) x ≃ₜ
        closedBall (0 : ℂ) 1) := by
  obtain ⟨η, hη, hreg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hψ.eventually_transverse_cut hφ hpos)
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ x hx
  have hreg' : ∀ y ∈ P.sheet ψ, 0 < cutGauge φ y * P.height y → cutGauge φ y * P.height y < η →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun w => (cutGauge φ w * P.height w, (ψ w).im)) y) :=
    fun y hy h1 h2 => hreg ⟨h1, h2.le⟩ y hy rfl
  -- the surface in the cut
  have hu : ∀ z, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => cutGauge φ y * P.height y) z :=
    fun z => (((contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff) z).mdifferentiableAt
      (by simp)
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contMDiff.comp hψ.contMDiff
  obtain ⟨hA, -⟩ := hψ.isSurface_inter (contMDiff_cutHeight hφ.contMDiff δ)
    (fun y hy => (pos_of_mul_pos_right (hδ.1.trans_le (sub_nonneg.1 hy))
      (Complex.normSq_nonneg _)).le)
    fun z hz h0 => surjective_mfderiv_shift .rfl (hu z) ((ht z).mdifferentiableAt (by simp))
      (hreg' z hz ((sub_eq_zero.1 h0).symm ▸ hδ.1) ((sub_eq_zero.1 h0).symm ▸ hδ.2))
  set A := P.sheet ψ ∩ {y | 0 ≤ P.cutHeight φ δ y}
  -- the disc through the point
  obtain ⟨hX, hXb⟩ := hψ.isSurface_inter P.isCompactSide.contMDiff (fun _ h => h)
    hψ.transverse_edge
  rw [inter_eq_left.2 fun y hy => hy.1] at hX hXb
  have := hX.locallyPathConnectedSpace
  set D := connectedComponentIn (P.sheet ψ) x
  obtain ⟨d⟩ := hψ.isDisc x hx.1
  obtain ⟨g, hgc, hgi, hgD, hgb⟩ := exists_map_of_homeomorph_disc d
  have hDsub : D ⊆ P.sheet ψ := connectedComponentIn_subset _ _
  have hDeq : D = Subtype.val '' connectedComponent (⟨x, hx.1⟩ : P.sheet ψ) :=
    connectedComponentIn_eq_image hx.1
  have hDo : IsOpenEmbedding (inclusion hDsub) := by
    refine ⟨IsEmbedding.inclusion hDsub, ?_⟩
    convert isOpen_connectedComponent (x := (⟨x, hx.1⟩ : P.sheet ψ))
    rw [range_inclusion hDsub]
    ext z
    exact ⟨fun h => by
      obtain ⟨w, hw, hwz⟩ := hDeq.subset h
      exact Subtype.ext hwz ▸ hw, fun h => hDeq.superset ⟨z, h, rfl⟩⟩
  have hrim : ∀ y ∈ D, P.height y = 0 → y ∈ g '' sphere 0 1 := fun y hy h0 => by
    rw [hgb]
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hDo, hXb]
    exact h0
  -- in the plane
  set A' : Set ℂ := closedBall 0 1 ∩ g ⁻¹' {y | 0 ≤ P.cutHeight φ δ y}
  have hA'c : IsClosed A' := hgc.preimage_isClosed_of_isClosed isClosed_closedBall
    (isClosed_le continuous_const (continuous_cutHeight hφ.contMDiff.continuous δ))
  have hgA : ∀ z ∈ A', g z ∈ A := fun z hz => ⟨hDsub (hgD.subset (mem_image_of_mem g hz.1)), hz.2⟩
  have hA'k : IsCompact A' := (isCompact_closedBall 0 1).of_isClosed_subset hA'c inter_subset_left
  have hA'S : IsTopologicalManifoldWithBoundary 2 A' := by
    have : CompactSpace A' := isCompact_iff_compactSpace.1 hA'k
    let ι : A' → A := fun z => ⟨g z, hgA z z.2⟩
    have hι : IsEmbedding ι := (Continuous.isClosedEmbedding
      ((hgc.mono inter_subset_left).domRestrict.subtype_mk _)
      fun a b hab => Subtype.ext (hgi a.2.1 b.2.1 (congrArg Subtype.val hab))).isEmbedding
    refine hA.of_isOpenEmbedding (f := ι) ⟨hι, ?_⟩
    have hr : range ι = Subtype.val ⁻¹' D := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact hgD.subset (mem_image_of_mem g z.2.1)
      · intro hy
        obtain ⟨z, hz, hzy⟩ := hgD.superset hy
        exact ⟨⟨z, hz, show 0 ≤ P.cutHeight φ δ (g z) by rw [hzy]; exact y.2.2⟩, Subtype.ext hzy⟩
    rw [hr]
    have hop := hDo.isOpen_range.preimage
      (continuous_inclusion (inter_subset_left : A ⊆ P.sheet ψ))
    rwa [range_inclusion hDsub] at hop
  set g' := invFunOn g (closedBall 0 1)
  have hg'c : ContinuousOn g' (g '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hgc hgi
  have hg'g : ∀ z ∈ closedBall (0 : ℂ) 1, g' (g z) = z := fun z hz =>
    hgi.leftInvOn_invFunOn hz
  have hg'm : ∀ y ∈ D, g' y ∈ closedBall (0 : ℂ) 1 ∧ g (g' y) = y := fun y hy =>
    ⟨invFunOn_mem (hgD.superset hy), invFunOn_eq (hgD.superset hy)⟩
  have hreach : ∀ z ∈ closedBall (0 : ℂ) 1 \ A',
      (connectedComponentIn (closedBall 0 1 \ A') z ∩ sphere 0 1).Nonempty := by
    rintro z ⟨hz, hzA⟩
    have hgz : g z ∈ D := hgD.subset (mem_image_of_mem g hz)
    have hlt : cutGauge φ (g z) * P.height (g z) < δ :=
      not_le.1 fun h => hzA ⟨hz, sub_nonneg.2 h⟩
    obtain ⟨y, hyT, hyE⟩ := hψ.reaches_edge hφ hpos hδ.1 hδ.2 hreg' (hDsub hgz) hlt
    set T := connectedComponentIn (P.sheet ψ ∩ {w | cutGauge φ w * P.height w < δ}) (g z)
    have hTD : T ⊆ D := (connectedComponentIn_mono _ inter_subset_left).trans
      (connectedComponentIn_eq hgz).superset
    have hzT : z ∈ g' '' T :=
      ⟨g z, mem_connectedComponentIn ⟨hDsub hgz, hlt⟩, hg'g z hz⟩
    refine ⟨g' y, (isPreconnected_connectedComponentIn.image g' (hg'c.mono (hgD ▸ hTD))
      ).subset_connectedComponentIn hzT ?_ (mem_image_of_mem g' hyT), ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨(hg'm w (hTD hw)).1, fun h => ?_⟩
      have h1 : δ ≤ cutGauge φ (g (g' w)) * P.height (g (g' w)) := sub_nonneg.1 h.2
      rw [(hg'm w (hTD hw)).2] at h1
      exact h1.not_gt (connectedComponentIn_subset _ _ hw).2
    · obtain ⟨v, hv, hvy⟩ := hrim y (hTD hyT) hyE
      rwa [← hvy, hg'g v (sphere_subset_closedBall hv)]
  obtain ⟨x', hx', hx'g⟩ := hgD.superset (mem_connectedComponentIn hx.1)
  have hx'A : x' ∈ A' := ⟨hx', show 0 ≤ P.cutHeight φ δ (g x') from hx'g.symm ▸ hx.2⟩
  obtain ⟨d'⟩ := nonempty_homeomorph_closedBall_connectedComponentIn hA'c inter_subset_left hA'S
    hreach hx'A
  set E' := connectedComponentIn A' x'
  have hE'A : E' ⊆ A' := connectedComponentIn_subset _ _
  have himg : g '' E' = connectedComponentIn A x := by
    refine Subset.antisymm ?_ ?_
    · exact (isPreconnected_connectedComponentIn.image g
        (hgc.mono (hE'A.trans inter_subset_left))).subset_connectedComponentIn
          ⟨x', mem_connectedComponentIn hx'A, hx'g⟩ (image_subset_iff.2 fun z hz => hgA z (hE'A hz))
    · have hCD : connectedComponentIn A x ⊆ D := connectedComponentIn_mono x inter_subset_left
      intro y hy
      refine ⟨g' y, (isPreconnected_connectedComponentIn.image g'
        (hg'c.mono (hgD ▸ hCD))).subset_connectedComponentIn
          ⟨x, mem_connectedComponentIn hx, hx'g ▸ hg'g x' hx'⟩ ?_ (mem_image_of_mem g' hy),
        (hg'm y (hCD hy)).2⟩
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨(hg'm w (hCD hw)).1, show 0 ≤ P.cutHeight φ δ (g (g' w)) from
        (hg'm w (hCD hw)).2.symm ▸ (connectedComponentIn_subset _ _ hw).2⟩
  have : CompactSpace E' := d'.symm.compactSpace
  have hh : IsEmbedding (E'.domRestrict g) := ((hgc.mono (hE'A.trans inter_subset_left)).domRestrict
    |>.isClosedEmbedding ((hgi.mono (hE'A.trans inter_subset_left)).injective)).isEmbedding
  exact ⟨((hh.toHomeomorph.trans (Homeomorph.setCongr (by
    rw [range_domRestrict, himg]))).symm.trans d')⟩

/-- At small widths the map is a disc system of every child. -/
theorem eventually_isDiscSystem_child :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' → P'.IsDiscSystem ψ := by
  filter_upwards [hψ.eventually_isDisc_pieces hφ hpos, hψ.eventually_transverse_cut hφ hpos,
    self_mem_nhdsWithin] with ε hdisc htr (hε : 0 < ε) P' hP'
  obtain ⟨-, ⟨x₀, -, hside⟩, ⟨U, hU, hsU, heq⟩, -, -⟩ := hP'
  have hcut : ∀ x ∈ P'.side, 0 ≤ P.cutHeight φ ε x := fun x hx => by
    rw [hside] at hx
    exact connectedComponentIn_subset {x | 0 ≤ P.cutHeight φ ε x} x₀ hx
  have hsubside : ∀ x ∈ P'.side, x ∈ P.side := fun x hx =>
    (pos_of_mul_pos_right (hε.trans_le (sub_nonneg.1 (hcut x hx)))
      (Complex.normSq_nonneg _)).le
  have hsheet : P'.sheet ψ ⊆ P.sheet ψ := fun x hx => ⟨hsubside x hx.1, hx.2⟩
  refine ⟨hψ.contMDiff, fun x hx => hψ.norm_eq_one x (hsubside x hx),
    fun x hx => hψ.regular x (hsheet hx), fun x hx h0 => ?_, fun x hx => ?_⟩
  · have h1 : cutGauge φ x * P.height x = ε :=
      sub_eq_zero.1 ((heq (hsU hx.1)).symm.trans h0)
    exact surjective_mfderiv_shift
      (Filter.eventuallyEq_of_mem (hU.mem_nhds (hsU hx.1)) fun y hy => heq hy)
      ((((contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff) x).mdifferentiableAt
        (by simp)) (((Complex.imCLM.contMDiff.comp hψ.contMDiff) x).mdifferentiableAt (by simp))
      (htr x (hsheet hx) h1)
  · set A := P.sheet ψ ∩ {y | 0 ≤ P.cutHeight φ ε y}
    have hxA : x ∈ A := ⟨hsheet hx, hcut x hx.1⟩
    have hC : connectedComponentIn A x ⊆ P'.side := by
      rw [hside, connectedComponentIn_eq (hside.subset hx.1)]
      exact connectedComponentIn_mono x inter_subset_right
    have heqC : connectedComponentIn (P'.sheet ψ) x = connectedComponentIn A x :=
      Subset.antisymm (connectedComponentIn_mono x fun y hy => ⟨hsheet hy, hcut y hy.1⟩)
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hxA)
          fun y hy => ⟨hC hy, (connectedComponentIn_subset _ _ hy).1.2⟩)
    rw [heqC]
    exact hdisc x hxA

omit hφ hpos in
/-- A piece is cut along the discs of a system, one after another, to a side that misses the ones
of the map. -/
theorem exists_cuts :
    ∃ l, Relation.ReflTransGen Chartwise.IsDiscCut P.height l ∧ Chartwise.IsCompactSide l ∧
      ∀ x, 0 ≤ l x → x ∈ P.side ∧ ψ x ≠ 1 := by
  obtain ⟨hX, hXb⟩ := hψ.isSurface_inter P.isCompactSide.contMDiff (fun _ h => h)
    hψ.transverse_edge
  rw [inter_eq_left.2 fun y hy => hy.1] at hX hXb
  have := hX.locallyPathConnectedSpace
  set S := P.sheet ψ
  have : CompactSpace S := isCompact_iff_compactSpace.1 hψ.isCompact_sheet
  have : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents S)
  let K : Fin n → Set N := fun i => Subtype.val '' (ConnectedComponents.mk ⁻¹' {σ.symm i})
  have hKc : ∀ i, IsCompact (K i) := fun i =>
    (isClosed_singleton.preimage ConnectedComponents.continuous_coe).isCompact.image
      continuous_subtype_val
  have hKd : Pairwise fun i k => Disjoint (K i) (K k) := fun i k hik => disjoint_left.2 <| by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl := Subtype.ext hab
    exact hik (σ.symm.injective (ha.symm.trans hb))
  have hKcov : ∀ y (hy : y ∈ S), y ∈ K (σ (ConnectedComponents.mk ⟨y, hy⟩)) := fun y hy =>
    ⟨⟨y, hy⟩, (σ.symm_apply_apply _).symm, rfl⟩
  obtain ⟨O₀, hO₀, hO₀d⟩ := exists_pairwise_disjoint_open hKc hKd
  let O : Fin n → Set N := fun i => O₀ i ∩ {y | 0 < (ψ y).re}
  have hone : ∀ y, 0 ≤ P.height y → 0 < (ψ y).re → (ψ y).im = 0 → ψ y = 1 := fun y h0 hre hi => by
    have h1 : (ψ y).re * (ψ y).re + (ψ y).im * (ψ y).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hψ.norm_eq_one y h0, one_pow]
    rw [hi, mul_zero, add_zero] at h1
    exact Complex.ext (by rw [Complex.one_re]; nlinarith) (by simpa using hi)
  have hO : ∀ i y, y ∈ O i ∧ (ψ y).im = 0 ∧ 0 ≤ P.height y ↔ y ∈ K i := fun i y => by
    constructor
    · rintro ⟨⟨hy, hre⟩, hi, h0⟩
      have hyS : y ∈ S := ⟨h0, hone y h0 hre hi⟩
      by_contra hne
      refine disjoint_left.1 (hO₀d fun e => hne ?_) hy ((hO₀ _).2 (hKcov y hyS))
      exact e ▸ hKcov y hyS
    · intro hy
      obtain ⟨⟨w, hw⟩, -, rfl⟩ := id hy
      exact ⟨⟨(hO₀ i).2 hy, by simp [hw.2]⟩, by simp [hw.2], hw.1⟩
  have hdisc : ∀ i, ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N, Continuous f ∧
      Injective f ∧ range f = {y | y ∈ O i ∧ (ψ y).im = 0 ∧ 0 ≤ P.height y} ∧
      ∀ p, P.height (f p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun i => by
    obtain ⟨y₀, hy₀⟩ := ConnectedComponents.surjective_coe (σ.symm i)
    set C : Set S := ConnectedComponents.mk ⁻¹' {σ.symm i}
    have hC : C = connectedComponent y₀ := by
      simp only [C, ← hy₀, connectedComponents_preimage_singleton]
    have hD : connectedComponentIn S (y₀ : N) = K i := by
      rw [connectedComponentIn_eq_image y₀.2, ← hC]
    obtain ⟨d₀⟩ := hψ.isDisc y₀ y₀.2
    let e₁ : C ≃ₜ connectedComponentIn S (y₀ : N) :=
      (IsEmbedding.subtypeVal.homeomorphImage C).trans (Homeomorph.setCongr hD.symm)
    let L : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun w => by simp
    let d : C ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := (e₁.trans d₀).trans L
    have hopen : IsOpenEmbedding (Subtype.val : C → S) :=
      (hC ▸ isOpen_connectedComponent : IsOpen C).isOpenEmbedding_subtypeVal
    refine ⟨fun p => (d.symm p).1.1, continuous_subtype_val.comp
      (continuous_subtype_val.comp d.symm.continuous),
      fun a b hab => d.symm.injective (Subtype.ext (Subtype.ext hab)), ?_, fun p => ?_⟩
    · ext y
      rw [mem_ofPred_eq, hO]
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨_, (d.symm p).2, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨d ⟨z, hz⟩, by simp only [d.symm_apply_apply]⟩
    · rw [← mem_manifoldBoundary_closedBall_iff, ← image_manifoldBoundary (n := 2) d]
      conv_rhs => rw [← d.apply_symm_apply p, d.injective.mem_set_image,
        ← mem_manifoldBoundary_iff_of_isOpenEmbedding hopen, hXb]
      rfl
  obtain ⟨l, hl, hlc, hls, hlO⟩ := P.isCompactSide.exists_discCuts
    (Complex.imCLM.contMDiff.comp hψ.contMDiff) (O := O)
    (fun i => (hO₀ i).1.inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hψ.contMDiff.continuous)))
    (fun i k hik => (hO₀d hik).mono inter_subset_left inter_subset_left)
    (fun i y h0 hy hi => hψ.regular y ⟨h0, hone y h0 hy.2 hi⟩) hdisc
    fun i y hy hi h0 => hψ.transverse_edge y ⟨h0.ge, hone y h0.ge hy.2 hi⟩ h0
  refine ⟨l, hl, hlc, fun x hx => ⟨hls hx, fun h1 => ?_⟩⟩
  obtain ⟨hy, hi, -⟩ := (hO _ x).2 (hKcov x ⟨hls hx, h1⟩)
  exact (hlO _ x hy hi).not_ge hx

/-- At small widths each child is cut along discs to a side that misses the ones of a disc system
in general position to the sheet. -/
theorem eventually_exists_cuts :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' →
      ∃ l, Relation.ReflTransGen Chartwise.IsDiscCut P'.height l ∧ Chartwise.IsCompactSide l ∧
        ∀ x, 0 ≤ l x → x ∈ P'.side ∧ ψ x ≠ 1 :=
  (hψ.eventually_isDiscSystem_child hφ hpos).mono fun _ h P' hP' => (h P' hP').exists_cuts

end Canon.Sutured.Piece.IsDiscSystem

end
