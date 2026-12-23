import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCap
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.RankWeight
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.NotchSurface
import Canon.Other.Proofs.Lemmas.Topology.BridgeExtension
import Canon.Other.Proofs.Lemmas.Topology.CircleLift
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The rank weight falls at a notch

As the arc of a notch is essential, a simply connected piece of the cut surface has both edges,
unless the surface had one. Homomorphisms to `ℤ/2` of the groups of the pieces at the edges extend
over the band about the arc, in two ways if both edges are in one piece. So the rank weight of
the cut surface is less than that of a lean surface.

## Main results

* `Canon.Carving.Notch.cutEdge_subset_of_subsingleton`
* `Canon.Carving.Notch.surfaceRankWeight_cut_lt`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

/-- A map carries a composite of classes of paths to the composite. -/
private theorem quotient_map_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b c : X} (γ : Quotient a b) (δ : Quotient b c) :
    (γ.trans δ).map f = (γ.map f).trans (δ.map f) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk p =>
  induction δ using Path.Homotopic.Quotient.ind with | mk q =>
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans]

/-- An arc of the circle has a path round the other way between its ends. -/
theorem exists_path_circle_avoiding {γ : I → Circle} (hγ : Continuous γ) (hi : Injective γ) :
    ∃ η : Path (γ 0) (γ 1), ∀ t s, η t = γ s → s = 0 ∨ s = 1 := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L, hL, hLγ⟩ := exists_circleExp_lift hγ 0
  have hexp : ∀ {a b : ℝ} {k : ℤ}, a = b + k → Circle.exp (2 * Real.pi * a) =
      Circle.exp (2 * Real.pi * b) := fun {a b k} h => by
    rw [Circle.exp_eq_exp]
    exact ⟨k, by rw [h]; ring⟩
  have hLi : Injective L := fun s t h => hi (by rw [← hLγ s, ← hLγ t, h])
  -- a lift of an arc has no two values a whole number apart
  have hgap : ∀ s t (k : ℤ), L s = L t + k → k = 0 := fun s t k h => by
    obtain rfl := hi (by rw [← hLγ s, ← hLγ t, hexp h] : γ s = γ t)
    exact_mod_cast (by linarith : (k : ℝ) = 0)
  have hmono : StrictMono L ∨ StrictAnti L := hL.strictMono_of_inj hLi
  obtain ⟨k, hk, hout⟩ : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ (t : I) (s : I) (j : ℤ),
      (1 - (t : ℝ)) * L 0 + t * (L 1 + k) = L s + j → s = 0 ∨ s = 1 := by
    have hspan : |L 1 - L 0| < 1 := by
      by_contra hge
      rw [not_lt, le_abs] at hge
      have hmem : ∀ v ∈ uIcc (L 0) (L 1), ∃ s, L s = v := fun v hv =>
        (isPreconnected_range hL).ordConnected.uIcc_subset (mem_range_self 0) (mem_range_self 1) hv
      rcases hge with h | h
      · obtain ⟨s, hs⟩ := hmem (L 0 + 1) (mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩))
        simpa using hgap s 0 1 (by simpa using hs)
      · obtain ⟨s, hs⟩ := hmem (L 0 - 1) (mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩))
        simpa using hgap s 0 (-1) (by simpa [sub_eq_add_neg] using hs)
    rw [abs_lt] at hspan
    have hint : ∀ {j : ℤ}, (j : ℝ) < 1 → (-1 : ℝ) < j → j = 0 := fun {j} h1 h2 => by
      have : j < 1 := by exact_mod_cast h1
      have : -1 < j := by exact_mod_cast h2
      omega
    rcases hmono with hm | hm
    · refine ⟨-1, .inr rfl, fun t s j h => ?_⟩
      by_contra hs
      rw [not_or] at hs
      have h1 := hm (unitInterval.pos_iff_ne_zero.2 hs.1)
      have h2 := hm (unitInterval.lt_one_iff_ne_one.2 hs.2)
      push_cast at h
      have := t.2.1
      have := t.2.2
      have hj : j = 0 ∨ j = -1 := by
        have ha : (j : ℝ) < 0 := by nlinarith
        have hb : (-2 : ℝ) < j := by nlinarith
        have : j < 0 := by exact_mod_cast ha
        have : -2 < j := by exact_mod_cast hb
        omega
      rcases hj with rfl | rfl <;> push_cast at h <;> nlinarith
    · refine ⟨1, .inl rfl, fun t s j h => ?_⟩
      by_contra hs
      rw [not_or] at hs
      have h1 := hm (unitInterval.pos_iff_ne_zero.2 hs.1)
      have h2 := hm (unitInterval.lt_one_iff_ne_one.2 hs.2)
      push_cast at h
      have := t.2.1
      have := t.2.2
      have hj : j = 0 ∨ j = 1 := by
        have ha : (0 : ℝ) < j := by nlinarith
        have hb : (j : ℝ) < 2 := by nlinarith
        have : 0 < j := by exact_mod_cast ha
        have : j < 2 := by exact_mod_cast hb
        omega
      rcases hj with rfl | rfl <;> push_cast at h <;> nlinarith
  refine ⟨{ toFun := fun t => Circle.exp (2 * Real.pi * ((1 - (t : ℝ)) * L 0 + t * (L 1 + k)))
            continuous_toFun := by fun_prop
            source' := by simp [hLγ]
            target' := by
              rw [← hLγ 1]
              exact hexp (k := k) (by simp) }, fun t s h => ?_⟩
  change Circle.exp _ = γ s at h
  rw [← hLγ s, Circle.exp_eq_exp] at h
  obtain ⟨j, hj⟩ := h
  exact hout t s j (mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hj))

namespace Carving.Notch

variable {W : Type} [TopologicalSpace W] {K : Carving W} (n : K.Notch)

theorem compactSpace_cut : CompactSpace n.cut :=
  have := K.isSurface.t2Space
  isCompact_iff_compactSpace.1 n.isClosed_cut.isCompact

/-- The components of the cut are clopen in it. -/
theorem isClopen_connectedComponent_cut (x : n.cut) : IsClopen (connectedComponent x) :=
  have := n.isTopologicalManifoldWithBoundary_cut.locallyPathConnectedSpace
  isClopen_connectedComponent

/-- An end of an edge. -/
private def edgePt (b : Bool) : n.cut :=
  ⟨n.arc (0, 2 * (faceLevel b : ℝ)),
    n.cutEdge_subset_cut b ⟨(0, _), ⟨left_mem_Icc.2 zero_le_one, rfl⟩, rfl⟩⟩

private theorem edgePt_mem (b : Bool) : (n.edgePt b : K.surface) ∈ n.cutEdge b :=
  ⟨(0, _), ⟨left_mem_Icc.2 zero_le_one, rfl⟩, rfl⟩

private theorem mem_component_of_mem_cutEdge {b : Bool} {y : n.cut}
    (hy : (y : K.surface) ∈ n.cutEdge b) :
    y ∈ connectedComponent (n.edgePt b) := by
  refine IsPreconnected.subset_connectedComponent (s := Subtype.val ⁻¹' n.cutEdge b) ?_
    (n.edgePt_mem b) hy
  rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 (n.cutEdge_subset_cut b)]
  exact n.isPreconnected_cutEdge b

private theorem arc_zero_notMem_cut : n.arc (0, 0) ∉ n.cut := fun h => by
  have := (n.arc_mem_cut_iff (p := (0, 0)) (by norm_num [arcDomain])).1 h
  norm_num at this

/-- A piece of the cut without an end of an edge is a piece of the surface. -/
private theorem image_component_eq {x : n.cut}
    (h : ∀ b, n.edgePt b ∉ connectedComponent x) :
    Subtype.val '' connectedComponent x = connectedComponent (x : K.surface) := by
  have := K.isSurface.t2Space
  set C := connectedComponent x
  set O : Set K.surface := (n.arc '' (Icc 0 1 ×ˢ Icc (-2) 2))ᶜ
  have hO : IsOpen O :=
    (n.isClosed_arc_image isClosed_Icc (Icc_subset_Icc (by norm_num) (by norm_num))).isOpen_compl
  have hCO : ∀ z ∈ C, (z : K.surface) ∈ O := by
    rintro z hz ⟨⟨t, s⟩, ⟨ht, hs⟩, he⟩
    have h2 := (n.arc_mem_cut_iff (show (t, s) ∈ arcDomain from
      ⟨ht, by linarith [hs.1], by linarith [hs.2]⟩)).1 (he ▸ z.2)
    have hedge : ∀ b, s = 2 * (faceLevel b : ℝ) → False := fun b hb => by
      refine h b ?_
      rw [show C = connectedComponent z from connectedComponent_eq hz,
        ← connectedComponent_eq (n.mem_component_of_mem_cutEdge (b := b) (y := z)
          ⟨(t, s), ⟨ht, hb⟩, he⟩)]
      exact mem_connectedComponent
    rcases (abs_eq (two_pos.le (α := ℝ))).1 (le_antisymm (abs_le.2 hs) h2) with rfl | rfl
    · exact hedge true (by simp [faceLevel])
    · exact hedge false (by simp [faceLevel])
  refine Subset.antisymm ?_ ?_
  · exact (continuous_subtype_val.image_connectedComponent_subset x)
  · refine isPreconnected_connectedComponent.subset_isClopen ⟨?_, ?_⟩
      ⟨x, mem_connectedComponent, mem_image_of_mem _ mem_connectedComponent⟩
    · exact n.isClosed_cut.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    · obtain ⟨V, hV, hVC⟩ := isOpen_induced_iff.1 (n.isClopen_connectedComponent_cut x).isOpen
      rw [show Subtype.val '' C = V ∩ O from ?_]
      · exact hV.inter hO
      refine Subset.antisymm ?_ fun z ⟨hzV, hzO⟩ => ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨(hVC.symm ▸ hz : z ∈ Subtype.val ⁻¹' V), hCO z hz⟩
      · have hzc : z ∈ n.cut :=
          compl_subset_compl.2 (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)) hzO
        exact ⟨⟨z, hzc⟩, hVC.subset (show (⟨z, hzc⟩ : n.cut) ∈ Subtype.val ⁻¹' V from hzV), rfl⟩

private theorem exists_edgePt_mem {x : n.cut}
    (hx : (x : K.surface) ∈ connectedComponent (n.arc (0, 0))) :
    ∃ b, n.edgePt b ∈ connectedComponent x := by
  by_contra h
  rw [not_exists] at h
  obtain ⟨z, -, hz⟩ := (n.image_component_eq h).ge
    ((connectedComponent_eq hx) ▸ mem_connectedComponent)
  exact n.arc_zero_notMem_cut (hz ▸ z.2)

/-- A piece of the cut of trivial group is simply connected. -/
theorem simplyConnectedSpace_component {x : n.cut}
    [Subsingleton (FundamentalGroup n.cut x)] : SimplyConnectedSpace (connectedComponent x) := by
  have := n.isTopologicalManifoldWithBoundary_cut.locallyPathConnectedSpace
  have hp : PathConnectedSpace (connectedComponent x) := isPathConnected_iff_pathConnectedSpace.1
    ((n.isClopen_connectedComponent_cut x).isOpen.isConnected_iff_isPathConnected.1
      isConnected_connectedComponent)
  obtain ⟨e⟩ := exists_fundamentalGroup_mulEquiv_of_isClopen (n.isClopen_connectedComponent_cut x)
    ⟨x, mem_connectedComponent⟩
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun y γ => ?_⟩
  have h0 : Subsingleton (FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩) :=
    e.toEquiv.subsingleton
  have : Subsingleton (FundamentalGroup (connectedComponent x) y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (hp.somePath ⟨x, mem_connectedComponent⟩ y)).toEquiv.symm.subsingleton
  exact Path.Homotopic.Quotient.eq.1
    (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))

/-- A piece of the cut of trivial group has both edges, as no piece of the surface has trivial
group and the arc is essential. -/
theorem cutEdge_subset_of_subsingleton (hK : K.IsLean) {x : n.cut}
    [Subsingleton (FundamentalGroup n.cut x)] (b : Bool) {y : n.cut}
    (hy : (y : K.surface) ∈ n.cutEdge b) : y ∈ connectedComponent x := by
  suffices h : n.edgePt b ∈ connectedComponent x by
    rw [connectedComponent_eq h]
    exact n.mem_component_of_mem_cutEdge hy
  have := K.isSurface.t2Space
  have := n.isTopologicalManifoldWithBoundary_cut.locallyPathConnectedSpace
  have := n.simplyConnectedSpace_component (x := x)
  have hCc := n.isClopen_connectedComponent_cut x
  by_contra hb
  by_cases hb' : n.edgePt (!b) ∈ connectedComponent x
  swap
  · -- the piece would be one of the surface
    have hC := n.image_component_eq (x := x) fun c => by
      rcases Bool.eq_or_eq_not c b with rfl | rfl
      exacts [hb, hb']
    have : Subsingleton (FundamentalGroup K.surface x) := by
      refine ⟨fun c d => ?_⟩
      suffices ∀ c : FundamentalGroup K.surface x, c = 1 from (this c).trans (this d).symm
      intro c
      induction c using Path.Homotopic.Quotient.ind with | mk γ =>
      have hin : ∀ t, (γ t : K.surface) ∈ Subtype.val '' connectedComponent x := fun t =>
        hC.symm.subset
        ((isPreconnected_range γ.continuous).subset_connectedComponent
          ⟨0, γ.source⟩ (mem_range_self t))
      choose z hz hze using hin
      have hzc : Continuous fun t => (⟨z t, hz t⟩ : connectedComponent x) := by
        refine (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).continuous_iff.2 ?_
        rw [show (Subtype.val ∘ Subtype.val) ∘ (fun t => (⟨z t, hz t⟩ : connectedComponent x)) = γ
          from funext hze]
        exact γ.continuous
      let δ : Path (⟨x, mem_connectedComponent⟩ : connectedComponent x)
          ⟨x, mem_connectedComponent⟩ :=
        { toFun := fun t => ⟨z t, hz t⟩
          continuous_toFun := hzc
          source' := Subtype.ext (Subtype.ext ((hze 0).trans γ.source))
          target' := Subtype.ext (Subtype.ext ((hze 1).trans γ.target)) }
      have h1 := (SimplyConnectedSpace.paths_homotopic δ (Path.refl _)).map
        ⟨fun v : connectedComponent x => (v : K.surface),
          continuous_subtype_val.comp continuous_subtype_val⟩
      refine Path.Homotopic.Quotient.eq.2 ?_
      obtain ⟨F⟩ := h1
      exact ⟨F.cast (Path.ext (funext fun t => hze t)) (Path.ext rfl)⟩
    have := hK (x : K.surface)
    exact not_subsingleton (FundamentalGroup K.surface x) inferInstance
  -- the piece is a disc with one edge
  set c := !b
  set C := connectedComponent x
  have hCm := n.isTopologicalManifoldWithBoundary_cut.of_isOpenEmbedding
    hCc.isOpen.isOpenEmbedding_subtypeVal
  have := n.compactSpace_cut
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc.isClosed.isCompact
  have hbd : ∀ z : C, z ∈ manifoldBoundary 2 C ↔
      ((z : n.cut) : K.surface) ∈ manifoldBoundary 2 K.surface ∨
        ((z : n.cut) : K.surface) ∈ n.cutEdge c := fun z => by
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hCc.isOpen.isOpenEmbedding_subtypeVal,
      n.mem_manifoldBoundary_cut_iff]
    refine or_congr_right ⟨fun ⟨d, hd⟩ => ?_, fun h => ⟨c, h⟩⟩
    rcases Bool.eq_or_eq_not d b with rfl | rfl
    · refine absurd ?_ hb
      show n.edgePt d ∈ C
      rw [show C = connectedComponent (z : n.cut) from connectedComponent_eq z.2,
        ← connectedComponent_eq (n.mem_component_of_mem_cutEdge hd)]
      exact mem_connectedComponent
    · exact hd
  have hside : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (t, 2 * (faceLevel c : ℝ)) ∈ arcDomain := fun ht =>
    ⟨ht, by cases c <;> norm_num [faceLevel]⟩
  have hmem : ∀ t : I, n.arc ((t : ℝ), 2 * (faceLevel c : ℝ)) ∈ n.cutEdge c := fun t =>
    mem_image_of_mem n.arc ⟨t.2, Set.mem_singleton _⟩
  let edge : I → C := fun t => ⟨⟨n.arc (t, 2 * (faceLevel c : ℝ)),
      n.cutEdge_subset_cut c (hmem t)⟩, by
    show _ ∈ C
    rw [show C = connectedComponent (n.edgePt c) from connectedComponent_eq hb']
    exact n.mem_component_of_mem_cutEdge (hmem t)⟩
  have hedge : Continuous edge := Continuous.subtype_mk (Continuous.subtype_mk
    (n.continuousOn_arc.comp_continuous (by fun_prop) fun t : I => hside t.2) _) _
  have hedgei : Injective edge := fun s t h => Subtype.ext (congrArg Prod.fst
    (n.injOn_arc (hside s.2) (hside t.2) (congrArg (fun v : C => (v.1 : K.surface)) h :)) :)
  have hb0 : edge 0 ∈ manifoldBoundary 2 C := (hbd _).2 (.inr (hmem 0))
  obtain ⟨φ⟩ := nonempty_homeomorph_closedBall_of_simplyConnected hCm ⟨_, hb0⟩
  have hφ : ∀ z : C, z ∈ manifoldBoundary 2 C ↔ ‖(φ z : ℂ)‖ = 1 := fun z => by
    let ψ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
    rw [← (φ.trans ψ).injective.mem_set_image (s := manifoldBoundary 2 C),
      image_manifoldBoundary (φ.trans ψ), mem_manifoldBoundary_closedBall_iff,
      ← Complex.orthonormalBasisOneI.repr.norm_map]
    rfl
  have hne : ∀ t, ‖(φ (edge t) : ℂ)‖ = 1 := fun t =>
    (hφ _).1 ((hbd _).2 (.inr (hmem t)))
  let γc : I → Circle := fun t => ⟨φ (edge t), mem_sphere_zero_iff_norm.2 (hne t)⟩
  have hγc : Continuous γc := Continuous.subtype_mk (by fun_prop) _
  obtain ⟨η, hη⟩ := exists_path_circle_avoiding hγc
    fun s t h => hedgei (φ.injective (Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) h :)))
  let rim : Path (edge 0) (edge 1) :=
    { toFun := fun t => φ.symm ⟨η t, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
      continuous_toFun := φ.symm.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp η.continuous) _)
      source' := φ.injective (Subtype.ext (by simp [γc]))
      target' := φ.injective (Subtype.ext (by simp [γc])) }
  have hrim : ∀ t, ((rim t : n.cut) : K.surface) ∈ manifoldBoundary 2 K.surface := fun t => by
    have hmem : rim t ∈ manifoldBoundary 2 C := (hφ _).2 (by simp [rim, Circle.norm_coe])
    refine ((hbd _).1 hmem).elim id fun ⟨⟨u, s⟩, ⟨hu, hs⟩, he⟩ => ?_
    obtain rfl : s = 2 * (faceLevel c : ℝ) := hs
    have hre : rim t = edge ⟨u, hu⟩ := Subtype.ext (Subtype.ext he.symm)
    have := hη t ⟨u, hu⟩ (Subtype.ext (by
      have := congrArg (fun v => (φ v : ℂ)) hre
      simpa [rim] using this))
    rw [hre, n.arc_mem_boundary_iff _ (hside hu)]
    exact this.imp (fun h => congrArg Subtype.val h) fun h => congrArg Subtype.val h
  let low : Path (edge 0) (edge 1) := ⟨⟨edge, hedge⟩, rfl, rfl⟩
  let val : C(C, K.surface) := ⟨fun v => ((v : n.cut) : K.surface),
    continuous_subtype_val.comp continuous_subtype_val⟩
  have h2 : (rim.map val.continuous).Homotopic (low.map val.continuous) :=
    (SimplyConnectedSpace.paths_homotopic rim low).map val
  -- the edge is pushed onto the arc in the band
  have hcv : Convex ℝ arcDomain := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (-3 : ℝ) 3)
  have : ContractibleSpace arcDomain :=
    hcv.contractibleSpace ⟨(0, 0), by norm_num [arcDomain]⟩
  let m : C(arcDomain, K.surface) := ⟨fun q => n.arc q,
    n.continuousOn_arc.comp_continuous continuous_subtype_val fun q => q.2⟩
  set σ' : ℝ := 2 * (faceLevel c : ℝ)
  have hσ : σ' ∈ Icc (-3 : ℝ) 3 := (hside (left_mem_Icc.2 zero_le_one)).2
  have h03 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  let up : ∀ u : I, Path (⟨((u : ℝ), 0), u.2, h03⟩ : arcDomain) ⟨((u : ℝ), σ'), u.2, hσ⟩ :=
    fun u =>
    { toFun := fun t => ⟨((u : ℝ), σ' * t), u.2, by
        simpa [mul_comm] using (convex_Icc (-3 : ℝ) 3).smul_mem_of_zero_mem h03 hσ t.2⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let edge' : Path (⟨(0, σ'), left_mem_Icc.2 zero_le_one, hσ⟩ : arcDomain)
      ⟨(1, σ'), right_mem_Icc.2 zero_le_one, hσ⟩ :=
    { toFun := fun t => ⟨((t : ℝ), σ'), t.2, hσ⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let mid : Path (⟨(0, 0), left_mem_Icc.2 zero_le_one, h03⟩ : arcDomain)
      ⟨(1, 0), right_mem_Icc.2 zero_le_one, h03⟩ :=
    { toFun := fun t => ⟨((t : ℝ), 0), t.2, h03⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h3 : ((((up 0).trans edge').trans (up 1).symm).map m.continuous).Homotopic
      (mid.map m.continuous) :=
    (SimplyConnectedSpace.paths_homotopic (((up 0).trans edge').trans (up 1).symm) mid).map m
  refine n.essential ((((up 0).map m.continuous).trans
    ((rim.map val.continuous).cast rfl rfl)).trans
    ((up 1).map m.continuous).symm) (mid.map m.continuous) (fun t => rfl) (fun t => ?_) ?_
  · have hu : ∀ (u : I) s, (u = 0 ∨ u = 1) → m (up u s) ∈ manifoldBoundary 2 K.surface :=
      fun u s hu => (n.arc_mem_boundary_iff _ (up u s).2).2 (hu.imp
        (fun h => congrArg Subtype.val h) fun h => congrArg Subtype.val h)
    simp only [Path.trans_apply, Path.symm_apply, Path.map_coe, comp_apply, Path.cast_coe]
    split_ifs
    exacts [hu 0 _ (.inl rfl), hrim _, hu 1 _ (.inr rfl)]
  · refine Path.Homotopic.trans ?_ h3
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact ((Path.Homotopic.refl _).hcomp h2).hcomp (Path.Homotopic.refl _)

/-- Values on the paths of the neighbourhood of the cut extend to the surface, with any value
across the band. -/
private theorem exists_pathValue_extension {G : Type*} [Group G]
    (Φ : ∀ a b : n.cutNhd, Quotient a b → G)
    (hΦ : ∀ (a b c : n.cutNhd) (γ : Quotient a b) (δ : Quotient b c),
      Φ a c (γ.trans δ) = Φ b c δ * Φ a b γ) (ε : G) :
    ∃ Ψ : ∀ a b : K.surface, Quotient a b → G,
      (∀ (a b c : K.surface) (γ : Quotient a b) (δ : Quotient b c),
        Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ) ∧
      (∀ (a b : n.cutNhd) (γ : Quotient a b),
        Ψ a b (Path.Homotopic.Quotient.map γ ⟨Subtype.val, continuous_subtype_val⟩) = Φ a b γ) ∧
      ∀ (a b : n.strip) (γ : Quotient a b), (a : K.surface) = n.arc (0, 3 / 2) →
        (b : K.surface) = n.arc (0, -(3 / 2)) →
        Ψ a b (Path.Homotopic.Quotient.map γ ⟨Subtype.val, continuous_subtype_val⟩) = ε :=
  have := K.isSurface.t2Space
  have := K.isSurface.locallyPathConnectedSpace
  exists_pathValue_of_bridge K.isSurface.exists_isSimplyConnected_nhds n.isOpen_cutNhd
    n.isOpen_strip (fun x => n.cutNhd_union_strip.superset (mem_univ x)) n.cutNhd_inter_strip
    (n.isOpen_shore true) (n.isOpen_shore false) n.disjoint_shore (n.isSimplyConnected_shore true)
    (n.isSimplyConnected_shore false) Φ hΦ (p := n.arc (0, 3 / 2)) (m := n.arc (0, -(3 / 2)))
    ⟨(0, 3 / 2), ⟨left_mem_Icc.2 zero_le_one, by norm_num [faceLevel]⟩, rfl⟩
    ⟨(0, -(3 / 2)), ⟨left_mem_Icc.2 zero_le_one, by norm_num [faceLevel]⟩, rfl⟩ ε

/-- The piece of the surface of the arc. -/
private abbrev arcPiece : Set K.surface := connectedComponent (n.arc (0, 0))

private theorem edgePt_mem_arcPiece (b : Bool) : (n.edgePt b : K.surface) ∈ n.arcPiece := by
  refine IsPreconnected.subset_connectedComponent (s := n.arc '' arcDomain) ?_
    ⟨(0, 0), by norm_num [arcDomain], rfl⟩
    ⟨(0, _), ⟨left_mem_Icc.2 zero_le_one, by cases b <;> norm_num [faceLevel]⟩, rfl⟩
  exact (isPreconnected_Icc.prod isPreconnected_Icc).image _ n.continuousOn_arc

private theorem component_subset_arcPiece (b : Bool) :
    ∀ z ∈ connectedComponent (n.edgePt b), (z : K.surface) ∈ n.arcPiece := fun z hz => by
  show (z : K.surface) ∈ connectedComponent (n.arc (0, 0))
  rw [connectedComponent_eq (n.edgePt_mem_arcPiece b)]
  exact continuous_subtype_val.image_connectedComponent_subset _ (mem_image_of_mem _ hz)

private theorem pathConnectedSpace_component (x : n.cut) :
    PathConnectedSpace (connectedComponent x) :=
  have := n.isTopologicalManifoldWithBoundary_cut.locallyPathConnectedSpace
  isPathConnected_iff_pathConnectedSpace.1
    ((n.isClopen_connectedComponent_cut x).isOpen.isConnected_iff_isPathConnected.1
      isConnected_connectedComponent)

/-- A homomorphism of the group of a piece of the cut gives values on the paths of the cut,
trivial off the piece. -/
private theorem exists_pathValue_of_piece {x : n.cut}
    (φ : FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩ →*
      Multiplicative (ZMod 2)) :
    ∃ Φ : ∀ a b : n.cut, Quotient a b → Multiplicative (ZMod 2),
      (∀ (a b c : n.cut) (γ : Quotient a b) (δ : Quotient b c),
        Φ a c (γ.trans δ) = Φ b c δ * Φ a b γ) ∧
      (∀ γ : FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩,
        Φ x x (Path.Homotopic.Quotient.map γ ⟨Subtype.val, continuous_subtype_val⟩) = φ γ) ∧
      ∀ (a : n.cut) (γ : Quotient a a), a ∉ connectedComponent x → Φ a a γ = 1 := by
  classical
  let x' : connectedComponent x := ⟨x, mem_connectedComponent⟩
  have hC := n.isClopen_connectedComponent_cut x
  have := n.pathConnectedSpace_component x
  obtain ⟨Φ₀, h₀, h₀'⟩ := exists_pathValue_of_hom φ
    (fun z => PathConnectedSpace.somePath x' z) 1
  let r : C(n.cut, connectedComponent x) :=
    ⟨fun z => if h : z ∈ connectedComponent x then ⟨z, h⟩ else x', by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ (connectedComponent x)
    · refine (IsEmbedding.subtypeVal.isInducing.continuousAt_iff).2
        (continuousAt_id.congr ?_)
      filter_upwards [hC.isOpen.mem_nhds hz] with w hw
      simp [show w ∈ connectedComponent x from hw]
    · refine (continuousAt_const (y := x')).congr ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hz] with w hw
      simp [dif_neg (show w ∉ (connectedComponent x) from hw)]⟩
  refine ⟨fun a b γ => Φ₀ (r a) (r b) (γ.map r),
    fun a b c γ δ => (congrArg (Φ₀ _ _) (quotient_map_trans r γ δ)).trans (h₀ _ _ _ _ _),
    fun γ => ?_, fun a γ ha => ?_⟩
  · induction γ using Path.Homotopic.Quotient.ind with | mk q =>
    have key : ∀ {a' : (connectedComponent x)} (q' : Path a' a'), a' = x' → (∀ t, q' t = q t) →
        Φ₀ a' a' (qmk q') = φ (FundamentalGroup.fromPath (qmk q)) := by
      rintro a' q' rfl h
      rw [show q' = q from Path.ext (funext h), h₀']
      simp only [Pi.one_apply, inv_one, mul_one, one_mul]
      rw [show ((qmk (PathConnectedSpace.somePath x' x')).trans (qmk q)).trans
          (qmk (PathConnectedSpace.somePath x' x')).symm =
          (FundamentalGroup.fromPath (qmk (PathConnectedSpace.somePath x' x')))⁻¹ *
            FundamentalGroup.fromPath (qmk q) *
            FundamentalGroup.fromPath (qmk (PathConnectedSpace.somePath x' x')) from
        (Path.Homotopic.Quotient.trans_assoc _ _ _)]
      rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
    refine Eq.trans ?_ (key ((q.map continuous_subtype_val).map r.continuous)
      (dif_pos mem_connectedComponent) fun t => dif_pos (q t).2)
    simp only [← Path.Homotopic.Quotient.mk_map]
  · induction γ using Path.Homotopic.Quotient.ind with | mk q =>
    have hq : ∀ t, q t ∉ (connectedComponent x) := fun t ht => ha ((connectedComponent_eq ht).symm ▸
      (isPreconnected_range q.continuous).subset_connectedComponent (mem_range_self t)
        ⟨0, q.source⟩)
    have key : ∀ {a' : (connectedComponent x)} (q' : Path a' a'), a' = x' → (∀ t, q' t = x') →
        Φ₀ a' a' (qmk q') = 1 := by
      rintro a' q' rfl h
      rw [show q' = Path.refl x' from Path.ext (funext h)]
      have h1 := h₀ x' x' x' (qmk (Path.refl x')) (qmk (Path.refl x'))
      rwa [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl, left_eq_mul,
        ← Path.Homotopic.Quotient.mk_refl] at h1
    exact key (q.map r.continuous) (dif_neg ha) fun t => dif_neg (hq t)

/-- Values on the paths of the surface give a homomorphism of the group of the piece of the
arc. -/
private def pieceHom (x : n.arcPiece)
    (Ψ : ∀ a b : K.surface, Quotient a b → Multiplicative (ZMod 2))
    (hΨ : ∀ (a b c : K.surface) (γ : Quotient a b) (δ : Quotient b c),
      Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ) :
    FundamentalGroup n.arcPiece x →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun γ => Ψ x x
    (Path.Homotopic.Quotient.map γ ⟨Subtype.val, continuous_subtype_val⟩)) fun p q => by
    rw [FundamentalGroup.mul_def, quotient_map_trans]
    exact hΨ _ _ _ _ _

/-- A loop of the surface at a point of the piece of the arc is one of the piece. -/
private theorem exists_loop_arcPiece (x : n.arcPiece) (l : Path (x : K.surface) x) :
    ∃ γ : FundamentalGroup n.arcPiece x,
      Path.Homotopic.Quotient.map γ ⟨Subtype.val, continuous_subtype_val⟩ = qmk l := by
  have hin : ∀ t, l t ∈ n.arcPiece := fun t => by
    show l t ∈ connectedComponent (n.arc (0, 0))
    rw [connectedComponent_eq x.2]
    exact (isPreconnected_range l.continuous).subset_connectedComponent ⟨0, l.source⟩
      (mem_range_self t)
  let l' : Path x x :=
    { toFun := fun t => ⟨l t, hin t⟩
      continuous_toFun := l.continuous.subtype_mk _
      source' := Subtype.ext l.source
      target' := Subtype.ext l.target }
  refine ⟨qmk l', ?_⟩
  rw [← Path.Homotopic.Quotient.mk_map]
  rfl

/-- The rank weight of the cut surface is less than that of the surface, if it is lean. -/
theorem surfaceRankWeight_cut_lt (hK : K.IsLean) :
    surfaceRankWeight n.cut < surfaceRankWeight K.surface := by
  classical
  have := K.isSurface.t2Space
  have := K.isSurface.locallyPathConnectedSpace
  have := n.compactSpace_cut
  have := n.isTopologicalManifoldWithBoundary_cut.locallyPathConnectedSpace
  have hcutm := n.isTopologicalManifoldWithBoundary_cut
  set Γ := n.arcPiece
  have hΓ : IsClopen Γ := isClopen_connectedComponent
  set R : Set n.cut := Subtype.val ⁻¹' Γ
  have hR : IsClopen R := hΓ.preimage continuous_subtype_val
  rw [surfaceRankWeight_eq_add_of_isClopen hcutm hR,
    surfaceRankWeight_eq_add_of_isClopen K.isSurface hΓ]
  have hout : ∀ z : K.surface, z ∉ Γ → z ∈ n.cut := fun z hz => by
    rintro ⟨p, hp, rfl⟩
    exact hz (IsPreconnected.subset_connectedComponent (s := n.arc '' arcDomain)
      ((isPreconnected_Icc.prod isPreconnected_Icc).image _ n.continuousOn_arc)
      ⟨(0, 0), by norm_num [arcDomain], rfl⟩
      ⟨p, ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, rfl⟩)
  let e : (Rᶜ : Set n.cut) ≃ₜ (Γᶜ : Set K.surface) :=
    { toFun := fun z => ⟨(z : n.cut), z.2⟩
      invFun := fun z => ⟨⟨z, hout z z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [surfaceRankWeight_congr e, Nat.add_lt_add_iff_right]
  -- the rank of the piece of the arc
  have hΓp : PathConnectedSpace Γ := isPathConnected_iff_pathConnectedSpace.1
    (hΓ.isOpen.isConnected_iff_isPathConnected.1 isConnected_connectedComponent)
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hΓ.isClosed.isCompact
  have hΓm := K.isSurface.of_isOpenEmbedding hΓ.isOpen.isOpenEmbedding_subtypeVal
  set g₀ : Γ := ⟨n.edgePt true, n.edgePt_mem_arcPiece true⟩
  have := hΓm.finite_hom g₀
  rw [surfaceRankWeight_of_connectedSpace (X := Γ), homTwoCard_eq g₀]
  set A := connectedComponent (n.edgePt true)
  set B := connectedComponent (n.edgePt false)
  have hA := n.isClopen_connectedComponent_cut (n.edgePt true)
  have hB := n.isClopen_connectedComponent_cut (n.edgePt false)
  have hRAB : ∀ z : n.cut, z ∈ R ↔ z ∈ A ∨ z ∈ B := fun z => by
    refine ⟨fun hz => ?_, fun hz => hz.elim (n.component_subset_arcPiece true z)
      (n.component_subset_arcPiece false z)⟩
    obtain ⟨b, hb⟩ := n.exists_edgePt_mem hz
    have hz' : z ∈ connectedComponent (n.edgePt b) :=
      connectedComponent_eq hb ▸ mem_connectedComponent
    cases b
    exacts [.inr hz', .inl hz']
  have := n.pathConnectedSpace_component (n.edgePt true)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isClosed.isCompact
  have hAm := hcutm.of_isOpenEmbedding hA.isOpen.isOpenEmbedding_subtypeVal
  set a₀ : A := ⟨n.edgePt true, mem_connectedComponent⟩
  have := hAm.finite_hom a₀
  obtain ⟨Rt, hRt⟩ := n.exists_retraction
  -- values on the neighbourhood from values on the cut, and loops of the cut in the piece
  let inN : C(n.cut, n.cutNhd) :=
    ⟨inclusion n.cut_subset_cutNhd, continuous_inclusion n.cut_subset_cutNhd⟩
  have hpull : ∀ {Φ : ∀ a b : n.cut, Quotient a b → Multiplicative (ZMod 2)}
      {Ψ : ∀ a b : K.surface, Quotient a b → Multiplicative (ZMod 2)},
      (∀ (a b : n.cutNhd) (γ : Quotient a b),
        Ψ a b (Path.Homotopic.Quotient.map γ ⟨Subtype.val, continuous_subtype_val⟩) =
          Φ (Rt a) (Rt b) (γ.map Rt)) →
      ∀ {a b : n.cut} (q : Path a b),
        Ψ a b (qmk (q.map continuous_subtype_val)) = Φ a b (qmk q) := fun {Φ Ψ} h {a b} q => by
    refine Eq.trans (h (inN a) (inN b) (qmk (q.map inN.continuous))) ?_
    have key : ∀ {a' b' : n.cut} (q' : Path a' b'), a' = a → b' = b → (∀ t, q' t = q t) →
        Φ a' b' (qmk q') = Φ a b (qmk q) := by
      rintro a' b' q' rfl rfl h
      rw [Path.ext (funext h)]
    exact key ((q.map inN.continuous).map Rt.continuous) (hRt a _) (hRt b _) fun t => hRt (q t) _
  have hmk : ∀ {Φ : ∀ a b : n.cut, Quotient a b → Multiplicative (ZMod 2)},
      (∀ (a b c : n.cut) (γ : Quotient a b) (δ : Quotient b c),
        Φ a c (γ.trans δ) = Φ b c δ * Φ a b γ) →
      ∀ (a b c : n.cutNhd) (γ : Quotient a b) (δ : Quotient b c),
        Φ (Rt a) (Rt c) ((γ.trans δ).map Rt) =
          Φ (Rt b) (Rt c) (δ.map Rt) * Φ (Rt a) (Rt b) (γ.map Rt) := fun hΦ a b c γ δ => by
    rw [quotient_map_trans]
    exact hΦ _ _ _ _ _
  let toΓ : C(A, Γ) := ⟨fun z => ⟨(z : n.cut), n.component_subset_arcPiece true _ z.2⟩, by fun_prop⟩
  by_cases hAB : n.edgePt false ∈ A
  · -- both edges in one piece: two homomorphisms over each
    have hRA : R = A := Set.ext fun z => (hRAB z).trans
      ⟨fun h => h.elim id (fun h => (connectedComponent_eq hAB).symm.subset h), .inl⟩
    rw [hRA, surfaceRankWeight_of_connectedSpace (X := A), homTwoCard_eq a₀]
    -- a loop over the band
    obtain ⟨w⟩ : Nonempty (Path (n.edgePt false : n.cut) (n.edgePt true)) :=
      ⟨(PathConnectedSpace.somePath (⟨n.edgePt false, hAB⟩ : A) a₀).map continuous_subtype_val⟩
    have hseg : ∀ {u v : ℝ} (t : I), u ∈ Icc (-3 : ℝ) 3 → v ∈ Icc (-3 : ℝ) 3 →
        ((0 : ℝ), (1 - (t : ℝ)) * u + t * v) ∈ arcDomain := fun t hu hv =>
      ⟨left_mem_Icc.2 zero_le_one,
        convex_Icc (-3 : ℝ) 3 hu hv (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩
    let seg : ∀ u v : ℝ, u ∈ Icc (-3 : ℝ) 3 → v ∈ Icc (-3 : ℝ) 3 →
        Path (n.arc (0, u)) (n.arc (0, v)) := fun u v hu hv =>
      { toFun := fun t => n.arc (0, (1 - (t : ℝ)) * u + t * v)
        continuous_toFun := n.continuousOn_arc.comp_continuous (by fun_prop) fun t : I =>
          hseg t hu hv
        source' := by simp
        target' := by simp }
    have h2 : (2 : ℝ) * faceLevel true = 2 := by simp [faceLevel]
    have h2' : (2 : ℝ) * faceLevel false = -2 := by simp [faceLevel]
    let side₁ : Path (g₀ : K.surface) (n.arc (0, 3 / 2)) :=
      (seg 2 (3 / 2) (by norm_num) (by norm_num)).cast
        (congrArg (fun v => n.arc (0, v)) h2) rfl
    let side₂ : Path (n.arc (0, -(3 / 2))) (n.edgePt false : K.surface) :=
      (seg (-(3 / 2)) (-2) (by norm_num) (by norm_num)).cast
        rfl (congrArg (fun v => n.arc (0, v)) h2')
    let over := seg (3 / 2) (-(3 / 2)) (by norm_num) (by norm_num)
    have hover : ∀ t, over t ∈ n.strip := fun t => mem_image_of_mem _
      ⟨left_mem_Icc.2 zero_le_one,
        convex_Ioo (-2 : ℝ) 2 (by norm_num : (3 / 2 : ℝ) ∈ Ioo (-2 : ℝ) 2)
        (by norm_num : (-(3 / 2) : ℝ) ∈ Ioo (-2 : ℝ) 2) (sub_nonneg.2 t.2.2) t.2.1
        (sub_add_cancel _ _)⟩
    have hnhd : ∀ (u v : ℝ) (hu : u ∈ Icc (-3 : ℝ) 3) (hv : v ∈ Icc (-3 : ℝ) 3),
        (1 < u ∧ 1 < v ∨ u < -1 ∧ v < -1) → ∀ t, seg u v hu hv t ∈ n.cutNhd := by
      intro u v hu hv h t ⟨q, hq, he⟩
      have hq' := n.injOn_arc ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩ (hseg t hu hv) he
      rw [hq'] at hq
      rcases h with h | h
      · have : (1 : ℝ) < (1 - (t : ℝ)) * u + t * v :=
          convex_Ioi (1 : ℝ) h.1 h.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
        exact this.not_ge hq.2.2
      · have : (1 - (t : ℝ)) * u + t * v < -1 :=
          convex_Iio (-1 : ℝ) h.1 h.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
        exact this.not_ge hq.2.1
    have hin₁ : ∀ t, side₁ t ∈ n.cutNhd :=
      hnhd 2 (3 / 2) (by norm_num) (by norm_num) (.inl (by norm_num))
    have hin₂ : ∀ t, side₂ t ∈ n.cutNhd :=
      hnhd (-(3 / 2)) (-2) (by norm_num) (by norm_num) (.inr (by norm_num))
    let loop : Path (g₀ : K.surface) g₀ :=
      ((side₁.trans over).trans side₂).trans (w.map continuous_subtype_val)
    obtain ⟨cross, hcross⟩ := n.exists_loop_arcPiece g₀ loop
    choose Φ hΦ hΦA hΦ' using n.exists_pathValue_of_piece (x := n.edgePt true)
    choose Ψ hΨ hΨN hΨε using fun (φ : FundamentalGroup A a₀ →* Multiplicative (ZMod 2))
      (ε : Multiplicative (ZMod 2)) => n.exists_pathValue_extension
        (fun a b γ => Φ φ (Rt a) (Rt b) (γ.map Rt)) (hmk (hΦ φ)) ε
    let ρ : (FundamentalGroup A a₀ →* Multiplicative (ZMod 2)) × Multiplicative (ZMod 2) →
        (FundamentalGroup Γ g₀ →* Multiplicative (ZMod 2)) := fun p =>
      n.pieceHom g₀ (Ψ p.1 p.2) (hΨ p.1 p.2)
    have hρA : ∀ p γ, ρ p (FundamentalGroup.map toΓ _ γ) = p.1 γ := fun p γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk q =>
      refine (hpull (Φ := Φ p.1) (Ψ := Ψ p.1 p.2) (hΨN p.1 p.2)
        (q.map continuous_subtype_val)).trans ?_
      exact hΦA p.1 (FundamentalGroup.fromPath (qmk q))
    have hρc : ∀ φ ε, ∃ c₁ c₂ c₃, (∀ ε', Ψ φ ε' _ _ (qmk side₁) = c₁ ∧ Ψ φ ε' _ _ (qmk side₂) = c₂ ∧
        Ψ φ ε' _ _ (qmk (w.map continuous_subtype_val)) = c₃) ∧
        ρ (φ, ε) cross = c₃ * (c₂ * (ε * c₁)) := fun φ ε => by
      let q₁ : Path (⟨g₀, by simpa using hin₁ 0⟩ : n.cutNhd) ⟨_, by simpa using hin₁ 1⟩ :=
        pathInSet side₁ hin₁
      let q₂ : Path (⟨_, by simpa using hin₂ 0⟩ : n.cutNhd) ⟨_, by simpa using hin₂ 1⟩ :=
        pathInSet side₂ hin₂
      let qo : Path (⟨n.arc (0, 3 / 2), by simpa using hover 0⟩ : n.strip)
          ⟨n.arc (0, -(3 / 2)), by simpa using hover 1⟩ := pathInSet over hover
      refine ⟨_, _, _, fun ε' => ⟨hΨN φ ε' _ _ (qmk q₁), hΨN φ ε' _ _ (qmk q₂),
        hpull (Φ := Φ φ) (Ψ := Ψ φ ε') (hΨN φ ε') w⟩, ?_⟩
      show Ψ φ ε (g₀ : K.surface) g₀
        (Path.Homotopic.Quotient.map cross ⟨Subtype.val, continuous_subtype_val⟩) = _
      rw [hcross]
      simp only [loop, Path.Homotopic.Quotient.mk_trans, hΨ]
      rw [show Ψ φ ε _ _ (qmk side₁) = _ from hΨN φ ε _ _ (qmk q₁),
        show Ψ φ ε _ _ (qmk side₂) = _ from hΨN φ ε _ _ (qmk q₂),
        show Ψ φ ε _ _ (qmk over) = ε from hΨε φ ε _ _ (qmk qo) rfl rfl,
        show Ψ φ ε _ _ (qmk (w.map continuous_subtype_val)) = _ from
          hpull (Φ := Φ φ) (Ψ := Ψ φ ε) (hΨN φ ε) w]
    have hρi : Injective ρ := fun ⟨φ, ε⟩ ⟨φ', ε'⟩ h => by
      obtain rfl : φ = φ' := MonoidHom.ext fun γ => by
        have := DFunLike.congr_fun h (FundamentalGroup.map toΓ _ γ)
        rwa [hρA, hρA] at this
      obtain ⟨c₁, c₂, c₃, hc, he⟩ := hρc φ ε
      obtain ⟨d₁, d₂, d₃, hd, he'⟩ := hρc φ ε'
      have h' := DFunLike.congr_fun h cross
      rw [he, he', ← (hd ε).1, ← (hd ε).2.1, ← (hd ε).2.2, (hc ε).1, (hc ε).2.1, (hc ε).2.2] at h'
      exact Prod.ext rfl (mul_right_cancel (mul_left_cancel (mul_left_cancel h')))
    have hle := Nat.card_le_card_of_injective ρ hρi
    rw [Nat.card_prod, show Nat.card (Multiplicative (ZMod 2)) = 2 by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]] at hle
    refine Nat.pow_lt_pow_left ?_ two_ne_zero
    calc Nat.log 2 (Nat.card (FundamentalGroup A a₀ →* Multiplicative (ZMod 2)))
        < Nat.log 2 (Nat.card (FundamentalGroup A a₀ →* Multiplicative (ZMod 2))) + 1 :=
          Nat.lt_succ_self _
      _ = Nat.log 2 (Nat.card (FundamentalGroup A a₀ →* Multiplicative (ZMod 2)) * 2) :=
          (Nat.log_mul_base one_lt_two Nat.card_pos.ne').symm
      _ ≤ _ := Nat.log_mono_right hle
  · -- the edges in two pieces of positive rank
    have hdAB : Disjoint A B :=
      connectedComponent_disjoint fun h => hAB (h.symm.subset mem_connectedComponent)
    have := n.pathConnectedSpace_component (n.edgePt false)
    have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isClosed.isCompact
    have hBm := hcutm.of_isOpenEmbedding hB.isOpen.isOpenEmbedding_subtypeVal
    set b₀ : B := ⟨n.edgePt false, mem_connectedComponent⟩
    have := hBm.finite_hom b₀
    have hRsub : CompactSpace R := isCompact_iff_compactSpace.1 hR.isClosed.isCompact
    have hRm := hcutm.of_isOpenEmbedding hR.isOpen.isOpenEmbedding_subtypeVal
    set A' : Set R := Subtype.val ⁻¹' A
    have hA' : IsClopen A' := hA.preimage continuous_subtype_val
    let eA : A' ≃ₜ A :=
      { toFun := fun z => ⟨(z : R), z.2⟩
        invFun := fun z => ⟨⟨z, (hRAB z).2 (.inl z.2)⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let eB : (A'ᶜ : Set R) ≃ₜ B :=
      { toFun := fun z => ⟨(z : R), ((hRAB _).1 z.1.2).resolve_left z.2⟩
        invFun := fun z => ⟨⟨z, (hRAB z).2 (.inr z.2)⟩, fun h => disjoint_left.1 hdAB h z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    rw [surfaceRankWeight_eq_add_of_isClopen hRm hA', surfaceRankWeight_congr eA,
      surfaceRankWeight_congr eB, surfaceRankWeight_of_connectedSpace (X := A),
      surfaceRankWeight_of_connectedSpace (X := B), homTwoCard_eq a₀, homTwoCard_eq b₀]
    -- both pieces have positive rank
    have hpos : ∀ b : Bool, 2 ≤ homTwoCard (connectedComponent (n.edgePt b)) := fun b => by
      have hc := n.isClopen_connectedComponent_cut (n.edgePt b)
      have hm := hcutm.of_isOpenEmbedding hc.isOpen.isOpenEmbedding_subtypeVal
      have : CompactSpace (connectedComponent (n.edgePt b)) :=
        isCompact_iff_compactSpace.1 hc.isClosed.isCompact
      have : ConnectedSpace (connectedComponent (n.edgePt b)) :=
        isConnected_iff_connectedSpace.1 isConnected_connectedComponent
      set z : connectedComponent (n.edgePt b) := ⟨n.edgePt b, mem_connectedComponent⟩
      obtain ⟨e⟩ := exists_fundamentalGroup_mulEquiv_of_isClopen hc z
      have : Nontrivial (FundamentalGroup (connectedComponent (n.edgePt b)) z) := by
        by_contra hn
        rw [not_nontrivial_iff_subsingleton] at hn
        have : Subsingleton (FundamentalGroup n.cut (n.edgePt b)) := e.toEquiv.symm.subsingleton
        have h := n.cutEdge_subset_of_subsingleton hK (x := n.edgePt b) (!b) (n.edgePt_mem _)
        cases b
        · exact disjoint_left.1 hdAB mem_connectedComponent h
        · exact disjoint_left.1 hdAB h mem_connectedComponent
      refine hm.two_le_homTwoCard ⟨z, ?_⟩ z
      rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hc.isOpen.isOpenEmbedding_subtypeVal,
        n.mem_manifoldBoundary_cut_iff]
      exact .inr ⟨b, n.edgePt_mem b⟩
    choose Φa hΦa hΦaA hΦa' using n.exists_pathValue_of_piece (x := n.edgePt true)
    choose Φb hΦb hΦbB hΦb' using n.exists_pathValue_of_piece (x := n.edgePt false)
    choose Ψ hΨ hΨN hΨε using fun p : (FundamentalGroup A a₀ →* Multiplicative (ZMod 2)) ×
        (FundamentalGroup B b₀ →* Multiplicative (ZMod 2)) => n.exists_pathValue_extension
      (fun a b γ => (fun a b γ => Φa p.1 a b γ * Φb p.2 a b γ) (Rt a) (Rt b) (γ.map Rt))
      (hmk (Φ := fun a b γ => Φa p.1 a b γ * Φb p.2 a b γ) fun a b c γ δ => by
        rw [hΦa, hΦb]; ac_rfl) 1
    let ρ := fun p => n.pieceHom g₀ (Ψ p) (hΨ p)
    -- a path in the surface from one base point to the other
    obtain ⟨δ⟩ : Nonempty (Path (g₀ : K.surface) (n.edgePt false)) :=
      ⟨(PathConnectedSpace.somePath g₀ ⟨_, n.edgePt_mem_arcPiece false⟩).map continuous_subtype_val⟩
    have hρA : ∀ p γ, ρ p (FundamentalGroup.map toΓ _ γ) = p.1 γ := fun p γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk q =>
      refine (hpull (Φ := fun a b γ => Φa p.1 a b γ * Φb p.2 a b γ) (Ψ := Ψ p) (hΨN p)
        (q.map continuous_subtype_val)).trans ?_
      show Φa p.1 _ _ (qmk (q.map continuous_subtype_val)) *
        Φb p.2 _ _ (qmk (q.map continuous_subtype_val)) = _
      rw [hΦb' p.2 (n.edgePt true) _ (disjoint_left.1 hdAB mem_connectedComponent), mul_one]
      exact hΦaA p.1 (FundamentalGroup.fromPath (qmk q))
    have hρB : ∀ (γ : FundamentalGroup B b₀), ∃ γ' : FundamentalGroup Γ g₀,
        ∀ p, ρ p γ' = p.2 γ := fun γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk q =>
      obtain ⟨γ', hγ'⟩ := n.exists_loop_arcPiece g₀
        ((δ.trans ((q.map continuous_subtype_val).map continuous_subtype_val)).trans δ.symm)
      refine ⟨γ', fun p => ?_⟩
      show Ψ p (g₀ : K.surface) g₀
        (Path.Homotopic.Quotient.map γ' ⟨Subtype.val, continuous_subtype_val⟩) = _
      rw [hγ', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hΨ, hΨ,
        ← mul_assoc, mul_right_comm, ← hΨ, ← Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reflTransSymm δ).symm⟩]
      have h1 : Ψ p _ _ (qmk (Path.refl (g₀ : K.surface))) = 1 := by
        have := hΨ p _ _ _ (qmk (Path.refl (g₀ : K.surface))) (qmk (Path.refl (g₀ : K.surface)))
        rwa [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl, left_eq_mul,
          ← Path.Homotopic.Quotient.mk_refl] at this
      rw [h1, one_mul]
      refine (hpull (Φ := fun a b γ => Φa p.1 a b γ * Φb p.2 a b γ) (Ψ := Ψ p) (hΨN p)
        (q.map continuous_subtype_val)).trans ?_
      show Φa p.1 _ _ (qmk (q.map continuous_subtype_val)) *
        Φb p.2 _ _ (qmk (q.map continuous_subtype_val)) = _
      rw [hΦa' p.1 (n.edgePt false) _ (disjoint_right.1 hdAB mem_connectedComponent), one_mul]
      exact hΦbB p.2 (FundamentalGroup.fromPath (qmk q))
    have hρi : Injective ρ := fun p p' h => by
      refine Prod.ext (MonoidHom.ext fun γ => ?_) (MonoidHom.ext fun γ => ?_)
      · have := DFunLike.congr_fun h (FundamentalGroup.map toΓ _ γ)
        rwa [hρA, hρA] at this
      · obtain ⟨γ', hγ'⟩ := hρB γ
        rw [← hγ' p, h, hγ' p']
    have hle := Nat.card_le_card_of_injective ρ hρi
    rw [Nat.card_prod] at hle
    have h2a := hpos true
    have h2b := hpos false
    rw [homTwoCard_eq a₀] at h2a
    rw [homTwoCard_eq b₀] at h2b
    have hlog :=
      (log_add_log_le_log_mul (by omega) (by omega)).trans (Nat.log_mono_right (b := 2) hle)
    have ha1 := Nat.log_pos one_lt_two h2a
    have hb1 := Nat.log_pos one_lt_two h2b
    have := Nat.pow_le_pow_left hlog 2
    nlinarith [Nat.mul_le_mul ha1 hb1]

end Carving.Notch

end Canon

end
