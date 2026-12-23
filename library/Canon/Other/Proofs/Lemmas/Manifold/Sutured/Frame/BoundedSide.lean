import Canon.Other.Proofs.Lemmas.Manifold.Surface.EmbeddedDiscMap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Closure
import Canon.Other.Proofs.Lemmas.Topology.SidedPart
import Canon.Other.Proofs.Lemmas.Topology.SphereFrontier
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The part a disc off the cores bounds with a disc of the edge

A disc of the piece off the cores whose rim bounds a disc in the edge off the sutures bounds with it
a part of the piece on one side. This part holds no suture and, as its frontier is a sphere, no
core.

## Main results

* `Canon.Sutured.Frame.exists_boundedSide`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {O : Set N} {P : Piece N} (F : Frame O P)

/-- A disc off the cores and a disc of the edge with the same rim bound a part of the piece on the
side read by `B`, free of sutures and cores, locally constant in the piece off the disc. -/
theorem exists_boundedSide (hE : IsConnected P.edge) {f g : ℂ → N} (hf : IsDiscMap f)
    (hside : ∀ y ∈ f '' closedBall 0 1, y ∈ P.side ∧ ∀ i, F.core i y < 0)
    (hrimT : f '' sphere 0 1 = f '' closedBall 0 1 ∩ P.edge) (hg : IsDiscMap g)
    (hgm : MapsTo g (closedBall 0 1) (P.edge \ P.sutures))
    (hgrim : g '' sphere 0 1 = f '' sphere 0 1) {B : Set N}
    (hB : ∀ᶠ v in 𝓝ˢ (f '' closedBall 0 1), 0 ≤ P.height v → v ∉ f '' closedBall 0 1 →
      ∀ᶠ w in 𝓝 v, 0 ≤ P.height w → (w ∈ B ↔ v ∈ B))
    (hBrim : ∀ y ∈ g '' sphere 0 1, ∀ᶠ v in 𝓝 y, v ∈ P.edge → v ∉ g '' sphere 0 1 →
      (v ∈ g '' closedBall 0 1 ↔ v ∈ B)) :
    ∃ W, IsClosed W ∧ W ⊆ P.side ∧ f '' closedBall 0 1 ⊆ W ∧
      W ∩ P.edge = g '' closedBall 0 1 ∧ Disjoint W P.sutures ∧
      (∀ i, Disjoint W {y | 0 ≤ P.height y ∧ 0 ≤ F.core i y}) ∧
      (∀ y ∈ f '' closedBall 0 1, ∀ᶠ v in 𝓝 y, 0 ≤ P.height v → v ∉ f '' closedBall 0 1 →
        (v ∈ W ↔ v ∈ B)) ∧
      (∀ y ∈ P.side, y ∉ f '' closedBall 0 1 →
        ∀ᶠ v in 𝓝 y, 0 ≤ P.height v → (v ∈ W ↔ y ∈ W)) ∧
      ∀ S : Set N, IsPreconnected S → S ⊆ P.side → Disjoint S (f '' closedBall 0 1) →
        (S ∩ W).Nonempty → S ⊆ W := by
  have := Manifold.metrizableSpace (𝓡 3) N
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  set T := f '' closedBall 0 1
  have hge : MapsTo g (closedBall 0 1) P.edge := fun w hw => (hgm hw).1
  have hedgeT : T ∩ P.edge = g '' sphere 0 1 := hrimT.symm.trans hgrim.symm
  obtain ⟨W, hWc, hWs, hTW, hWe, hWB, hWloc⟩ := exists_sidedPart (A := B)
    (E := g '' closedBall 0 1) P.continuous_height hE.isPreconnected hf.isCompact_image.isClosed
    (fun y hy => (hside y hy).1) hf.isPreconnected_image
    (hedgeT.symm ▸ (NormedSpace.sphere_nonempty.2 zero_le_one).image g) hB
    (fun v hv hvn => by
      obtain ⟨V, hV, hVe⟩ := hg.exists_isOpen_inter_eq P.hasPlaneCharts_edge hge
      by_cases hvg : v ∈ g '' closedBall 0 1
      · have hvb : v ∈ g '' ball 0 1 := by
          rw [← ball_union_sphere, image_union] at hvg
          exact hvg.resolve_right fun h' => hvn (hedgeT.ge h').1
        filter_upwards [hV.mem_nhds (hVe.ge hvb).2] with w hw hw0
        exact iff_of_true (image_mono ball_subset_closedBall (hVe.subset ⟨hw0, hw⟩)) hvg
      · filter_upwards [hg.isCompact_image.isClosed.isOpen_compl.mem_nhds hvg] with w hw _
        exact iff_of_false hw hvg)
    (fun v hv hv0 => (hBrim v (hedgeT.le ⟨hv, hv0⟩)).mono fun w hw hw0 hwn =>
      hw hw0 fun h' => hwn (hedgeT.ge h').1)
  have hgW : g '' closedBall 0 1 ⊆ W := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases h' : g w ∈ T
    exacts [hTW h', (hWe _ (hge hw) h').2 (mem_image_of_mem g hw)]
  have hWedge : W ∩ P.edge = g '' closedBall 0 1 := by
    refine Subset.antisymm (fun y hy => ?_)
      (subset_inter hgW (image_subset_iff.2 hge))
    by_cases hyT : y ∈ T
    · exact image_mono sphere_subset_closedBall (hedgeT.le ⟨hyT, hy.2⟩)
    · exact (hWe y hy.2 hyT).1 hy.1
  have hWs' : Disjoint W P.sutures := disjoint_left.2 fun y hy hys => by
    obtain ⟨w, hw, rfl⟩ := hWedge.le ⟨hy, hys.1⟩
    exact (hgm hw).2 hys
  -- it takes along what is connected to it off the disc
  have hsub : ∀ S : Set N, IsPreconnected S → S ⊆ P.side → Disjoint S T →
      (S ∩ W).Nonempty → S ⊆ W := fun S hS hSs hST ⟨a, haS, haW⟩ b hb => by
    by_contra hbW
    obtain ⟨v, hvS, hv1, hv2⟩ := hS (interior {v | 0 ≤ P.height v → v ∈ W}) Wᶜ isOpen_interior
      hWc.isOpen_compl
      (fun v hv => (em (v ∈ W)).imp (fun hvW => mem_interior_iff_mem_nhds.2 <|
        (hWloc v (hSs hv) fun hT => disjoint_left.1 hST hv hT).mono
          fun w hw hw0 => (hw hw0).2 hvW) id)
      ⟨a, haS, mem_interior_iff_mem_nhds.2 <|
        (hWloc a (hSs haS) fun hT => disjoint_left.1 hST haS hT).mono
          fun w hw hw0 => (hw hw0).2 haW⟩ ⟨b, hb, hbW⟩
    exact hv2 (interior_subset hv1 (hSs hvS))
  refine ⟨W, hWc, hWs, hTW, hWedge, hWs', fun i => disjoint_left.2 fun y hy hyi => ?_, hWB,
    fun y hy hyn => hWloc y hy hyn, hsub⟩
  -- its frontier is a sphere, so it holds no core
  obtain ⟨sph⟩ := hf.nonempty_homeomorph_sphere_union hg hgrim.symm fun w hw hwg => by
    obtain ⟨v, hv, hvw⟩ := hwg
    obtain ⟨r, hr, hrw⟩ := hrimT.ge
      ⟨mem_image_of_mem f hw, (hvw ▸ hge hv : f w ∈ P.edge)⟩
    exact mem_sphere_zero_iff_norm.1 (hf.injOn (sphere_subset_closedBall hr) hw hrw ▸ hr)
  have hfr : frontier W ⊆ T ∪ g '' closedBall 0 1 := by
    intro v hv
    by_contra hn
    rw [mem_union, not_or] at hn
    have hvW : v ∈ W := hWc.frontier_subset hv
    have hv0 : 0 < P.height v := lt_of_le_of_ne (hWs hvW) fun h' =>
      hn.2 (hWedge.le ⟨hvW, h'.symm⟩)
    refine hv.2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [hWloc v (hWs hvW) hn.1,
      (isOpen_lt continuous_const P.continuous_height).mem_nhds hv0] with w hw hw'
    exact (hw (le_of_lt hw')).2 hvW
  have hret : Chartwise.DiscsRetreat univ W :=
    Chartwise.discsRetreat_of_frontier_subset_sphere hWc
      (hf.isCompact_image.union hg.isCompact_image).isClosed (union_subset hTW hgW) hfr sph
  have hCW := hsub _ (F.isPreconnected_core i) (fun v hv => hv.1)
    (disjoint_left.2 fun v hv hvT => ((hside v hvT).2 i).not_ge hv.2) ⟨y, hyi, hy⟩
  obtain ⟨l, hl, hlC, hno⟩ := F.exists_loop i
  have hS : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  let γ : C(Circle, N) := ⟨fun u => l u, hl.comp_continuous continuous_subtype_val hS⟩
  let γu : C(Circle, (univ : Set N)) := ⟨fun u => ⟨γ u, trivial⟩, γ.continuous.subtype_mk _⟩
  obtain ⟨d, hd, -, hde⟩ := Chartwise.exists_disc_of_nullhomotopic γu
    ((nullhomotopic_of_simplyConnectedSpace γ).comp_right
      ⟨fun v => (⟨v, trivial⟩ : (univ : Set N)), continuous_id.subtype_mk _⟩)
  obtain ⟨d', hd', hdW, hd'e⟩ := hret d hd (fun v _ => trivial) fun v hv => by
    rw [show d v = l v from hde ⟨v, mem_sphere_zero_iff_norm.2 (by simpa using hv)⟩]
    exact hCW (hlC hv)
  exact hno ⟨d', hd', fun v hv => hWs (hdW hv), fun v hv =>
    (hd'e hv).trans (hde ⟨v, mem_sphere_zero_iff_norm.2 (by simpa using hv)⟩)⟩

end Canon.Sutured.Frame

end
