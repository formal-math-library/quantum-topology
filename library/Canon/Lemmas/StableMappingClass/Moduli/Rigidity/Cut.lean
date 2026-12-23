/-
Embedded cores of a Riemann surface as cell data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.CellData
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.PlanarGenus
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Cuts by an embedded core

The core of a compact Riemann surface outside coordinate discs, embedded into a space, cuts it
into the images of the components of the core and pieces beyond their rims.  If each component
of genus zero has three real rims, no component of the core goes into a planar region, and no
rim of a real piece into a disc free of special points.

## Main results

* `StableMappingClass.Moduli.IsCutBy.not_image_cell_subset`
* `StableMappingClass.Moduli.IsCutBy.rim_subset_disc`
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A closed preconnected set less an open disc is preconnected if the closed disc has a
preconnected rim there. -/
theorem isPreconnected_sdiff_of_rim {X : Type*} [TopologicalSpace X] {A B R : Set X}
    (hA : IsClosed A) (hAc : IsPreconnected A) (hB : IsOpen B) (hR : IsPreconnected R)
    (hRne : R.Nonempty) (hRA : R ⊆ A \ B) (hBR : IsClosed (B ∪ R)) :
    IsPreconnected (A \ B) := by
  have hcl : IsClosed (A \ B) := hA.sdiff hB
  refine isPreconnected_closed_iff.2 fun P Q hP hQ hPQ hPne hQne => ?_
  by_contra hne
  wlog hRP : R ⊆ P generalizing P Q
  · obtain ⟨x, hxR, hxP⟩ := not_subset.1 hRP
    refine this Q P hQ hP (union_comm P Q ▸ hPQ) hQne hPne (inter_comm P Q ▸ hne) fun y hy => ?_
    by_contra hyQ
    obtain ⟨w, hw, hw'⟩ := isPreconnected_closed_iff.1 hR P Q hP hQ (hRA.trans hPQ)
      ⟨y, hy, (hPQ (hRA hy)).resolve_right hyQ⟩
      ⟨x, hxR, (hPQ (hRA hxR)).resolve_left hxP⟩
    exact hne ⟨w, hRA hw, hw'⟩
  obtain ⟨x, hx⟩ := hRne
  obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 hAc
    ((A \ B) ∩ P ∪ A ∩ (B ∪ R)) ((A \ B) ∩ Q) ((hcl.inter hP).union (hA.inter hBR))
    (hcl.inter hQ)
    (fun w hw => by
      by_cases hwB : w ∈ B
      · exact Or.inl (Or.inr ⟨hw, Or.inl hwB⟩)
      · exact (hPQ ⟨hw, hwB⟩).imp (fun h => Or.inl ⟨⟨hw, hwB⟩, h⟩) fun h => ⟨⟨hw, hwB⟩, h⟩)
    ⟨x, (hRA hx).1, Or.inl ⟨hRA hx, hRP hx⟩⟩ (hQne.imp fun w hw => ⟨hw.1.1, hw⟩)
  rcases hy1 with ⟨-, hyP⟩ | ⟨-, hyB | hyR⟩
  · exact hne ⟨y, hy2.1, hyP, hy2.2⟩
  · exact hy2.1.2 hyB
  · exact hne ⟨y, hy2.1, hRP hyR, hy2.2⟩

/-- The points of norm in an order-connected set of nonnegative reals form a preconnected set. -/
theorem isPreconnected_norm_preimage {I : Set ℝ} (hI : I.OrdConnected) (h0 : I ⊆ Ici 0) :
    IsPreconnected (norm ⁻¹' I : Set ℂ) := by
  have hcirc : IsPreconnected (univ : Set Circle) := isPreconnected_univ
  have h : (fun w : Circle × ℝ => (w.2 : ℂ) * w.1) '' (univ ×ˢ I) = norm ⁻¹' I := by
    ext v
    refine ⟨?_, fun hv => ⟨(Jordan.dir v, ‖v‖), ⟨mem_univ _, hv⟩, norm_mul_dir v⟩⟩
    rintro ⟨w, ⟨-, hw⟩, rfl⟩
    show ‖_‖ ∈ I
    rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (h0 hw)]
  rw [← h]
  exact (hcirc.prod hI.isPreconnected).image _ (by fun_prop)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {σ : Type*} {p : σ → X}
  {z : σ → OpenPartialHomeomorph X ℂ}

/-- The part of a core in a component. -/
def cell (z : σ → OpenPartialHomeomorph X ℂ) (r : ℝ) (c : ConnectedComponents X) : Set X :=
  core z r ∩ ConnectedComponents.mk ⁻¹' {c}

namespace IsCoordinateSystem

/-- A closed disc lies in the component of its centre. -/
theorem closedDisc_subset (hz : IsCoordinateSystem p z) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (s : σ) : (z s).symm '' closedBall 0 r ⊆ connectedComponent (p s) := by
  refine ((convex_closedBall 0 r).isPreconnected.image _ ((z s).continuousOn_symm.mono
    ((closedBall_subset_closedBall hr).trans (hz.1 s).2.2.2))).subset_connectedComponent
    ⟨0, mem_closedBall_self hr0, ?_⟩
  rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]

/-- A component less discs of radii below one is preconnected. -/
theorem isPreconnected_component_sdiff [Finite σ] [T2Space X]
    (hz : IsCoordinateSystem p z) (x : X) {R : σ → ℝ} (hR : ∀ s, 0 < R s ∧ R s ≤ 1) :
    IsPreconnected (connectedComponent x ∩ {y | ∀ s, y ∉ (z s).symm '' ball 0 (R s)}) := by
  suffices ∀ t : Set σ, t.Finite → IsClosed (connectedComponent x ∩
      {y | ∀ s ∈ t, y ∉ (z s).symm '' ball 0 (R s)}) ∧ IsPreconnected (connectedComponent x ∩
      {y | ∀ s ∈ t, y ∉ (z s).symm '' ball 0 (R s)}) by
    simpa using (this univ finite_univ).2
  intro t ht
  induction t, ht using Set.Finite.induction_on with
  | empty => simpa using ⟨isClosed_connectedComponent, isPreconnected_connectedComponent⟩
  | @insert a t ha _ ih =>
    set A := connectedComponent x ∩ {y | ∀ s ∈ t, y ∉ (z s).symm '' ball 0 (R s)}
    set B := (z a).symm '' ball 0 (R a)
    have hB : IsOpen B := hz.isOpen_disc (hR a).2 a
    have hset : connectedComponent x ∩
        {y | ∀ s ∈ insert a t, y ∉ (z s).symm '' ball 0 (R s)} = A \ B := by
      ext y
      simp only [A, B, mem_inter_iff, mem_ofPred_eq, forall_mem_insert, mem_sdiff]
      tauto
    rw [hset]
    refine ⟨ih.1.sdiff hB, ?_⟩
    by_cases hx : p a ∈ connectedComponent x
    · have hsub : (z a).symm '' closedBall 0 (R a) ⊆ A := fun y hy =>
        ⟨connectedComponent_eq hx ▸ hz.closedDisc_subset (hR a).1.le (hR a).2 a hy,
          fun s hs hys => disjoint_left.1 (hz.2 fun h : a = s => ha (h ▸ hs))
            (image_mono (closedBall_subset_closedBall (hR a).2) hy)
            (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (hR s).2))
              hys)⟩
      have hT := (closedBall_subset_closedBall (hR a).2).trans (hz.1 a).2.2.2
      refine isPreconnected_sdiff_of_rim ih.1 ih.2 hB (R := rim (z a) (R a)) ?_
        (((NormedSpace.sphere_nonempty).2 (hR a).1.le).image _) ?_ ?_
      · refine IsPreconnected.image ?_ _
          ((z a).continuousOn_symm.mono (sphere_subset_closedBall.trans hT))
        convert isPreconnected_norm_preimage (I := {R a}) ordConnected_singleton
          (singleton_subset_iff.2 (hR a).1.le) using 1
        ext v
        simp
      · rintro _ ⟨v, hv, rfl⟩
        refine ⟨hsub ⟨v, sphere_subset_closedBall hv, rfl⟩, fun ⟨w, hw, he⟩ => ?_⟩
        rw [(z a).symm.injOn (hT (ball_subset_closedBall hw)) (hT (sphere_subset_closedBall hv)) he,
          mem_ball_zero_iff] at hw
        exact hw.ne (mem_sphere_zero_iff_norm.1 hv)
      · rw [rim, ← image_union, ball_union_sphere]
        exact (hz.isCompact_closedDisc (hR a).2 a).isClosed
    · have : A \ B = A := by
        refine sdiff_eq_self_iff_disjoint.2 (disjoint_left.2 fun y hy hyA => hx ?_)
        have := hz.closedDisc_subset (hR a).1.le (hR a).2 a
          (image_mono ball_subset_closedBall hy)
        exact connectedComponent_eq hyA.1 ▸ connectedComponent_eq this ▸ mem_connectedComponent
      rw [this]
      exact ih.2

/-- A component of the core less one of its rims is preconnected. -/
theorem isPreconnected_cell_sdiff [Finite σ] [T2Space X]
    (hz : IsCoordinateSystem p z) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (s : σ) :
    IsPreconnected (cell z r (ConnectedComponents.mk (p s)) \ rim (z s) r) := by
  classical
  set R : σ → ℝ := fun t => if t = s then 1 else r
  have hR : ∀ t, 0 < R t ∧ R t ≤ 1 := fun t => by
    simp only [R]
    split_ifs
    exacts [⟨one_pos, le_rfl⟩, ⟨hr0, hr.le⟩]
  set P := connectedComponent (p s) ∩ {y | ∀ t, y ∉ (z t).symm '' ball 0 (R t)}
  set Q := (z s).symm '' (norm ⁻¹' Ioc r 1)
  have hT : norm ⁻¹' Ioc r 1 ⊆ (z s).target := fun v hv =>
    (hz.1 s).2.2.2 (mem_closedBall_zero_iff.2 hv.2)
  have heq : cell z r (ConnectedComponents.mk (p s)) \ rim (z s) r = P ∪ Q := by
    ext y
    simp only [cell, mem_sdiff, mem_inter_iff, mem_preimage, mem_singleton_iff,
      ConnectedComponents.coe_eq_coe']
    constructor
    · rintro ⟨⟨hy, hyc⟩, hyr⟩
      by_cases hys : y ∈ (z s).symm '' closedBall 0 1
      · obtain ⟨v, hv, rfl⟩ := hys
        rw [mem_closedBall_zero_iff] at hv
        exact Or.inr ⟨v, ⟨((hz.symm_mem_core_iff hr.le hv).1 hy).lt_of_ne fun h =>
          hyr ⟨v, mem_sphere_zero_iff_norm.2 h.symm, rfl⟩, hv⟩, rfl⟩
      · refine Or.inl ⟨hyc, fun t ht => ?_⟩
        by_cases hts : t = s
        · subst hts
          simp only [R, if_true] at ht
          exact hys (image_mono ball_subset_closedBall ht)
        · simp only [R, if_neg hts] at ht
          exact hy t ht
    · rintro (⟨hyc, hy⟩ | ⟨v, ⟨hv, hv1⟩, rfl⟩)
      · refine ⟨⟨fun t ht => hy t (image_mono (ball_subset_ball ?_) ht), hyc⟩, fun hyr => ?_⟩
        · simp only [R]
          split_ifs
          exacts [hr.le, le_rfl]
        · refine hy s ?_
          simp only [R, if_true]
          exact image_mono (fun w hw => mem_ball_zero_iff.2
            ((mem_sphere_zero_iff_norm.1 hw).trans_lt hr)) hyr
      · refine ⟨⟨(hz.symm_mem_core_iff hr.le hv1).2 hv.le, hz.closedDisc_subset zero_le_one le_rfl
          s ⟨v, mem_closedBall_zero_iff.2 hv1, rfl⟩⟩, fun ⟨w, hw, he⟩ => ?_⟩
        rw [mem_sphere_zero_iff_norm] at hw
        obtain ⟨-, rfl⟩ := hz.eq_of_symm_eq (hw.le.trans hr.le) hv1 he
        exact hv.ne hw.symm
  rw [heq]
  have h1 : (z s).symm 1 ∈ P ∩ Q := by
    refine ⟨⟨hz.closedDisc_subset zero_le_one le_rfl s ⟨1, by simp, rfl⟩, fun t ⟨w, hw, he⟩ => ?_⟩,
      1, by simp [hr], rfl⟩
    rw [mem_ball_zero_iff] at hw
    obtain ⟨rfl, rfl⟩ := hz.eq_of_symm_eq (hw.le.trans (hR t).2) (by simp) he
    simp [R] at hw
  exact (hz.isPreconnected_component_sdiff _ hR).union _ h1.1 h1.2
    ((isPreconnected_norm_preimage ordConnected_Ioc (Ioc_subset_Ioi_self.trans
      (Ioi_subset_Ici hr0.le))).image _ ((z s).continuousOn_symm.mono hT))

/-- A component of the core is preconnected. -/
theorem isPreconnected_cell [Finite σ] [T2Space X]
    (hz : IsCoordinateSystem p z) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (c : ConnectedComponents X) : IsPreconnected (cell z r c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  convert hz.isPreconnected_component_sdiff x (R := fun _ => r) fun _ => ⟨hr0, hr⟩ using 1
  ext y
  exact ⟨fun h => ⟨ConnectedComponents.coe_eq_coe'.1 h.2, h.1⟩,
    fun h => ⟨h.2, ConnectedComponents.coe_eq_coe'.2 h.1⟩⟩

/-- The components of a core are compact. -/
theorem isCompact_cell [CompactSpace X] [LocallyConnectedSpace X] (hz : IsCoordinateSystem p z)
    {r : ℝ} (hr : r ≤ 1) (c : ConnectedComponents X) : IsCompact (cell z r c) := by
  exact ((hz.isClosed_core hr).inter
    (isClosed_singleton.preimage ConnectedComponents.continuous_coe)).isCompact

/-- A component of the core has the rims of its points in it. -/
theorem rim_subset_cell (hz : IsCoordinateSystem p z) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (s : σ) : rim (z s) r ⊆ cell z r (ConnectedComponents.mk (p s)) := fun _ hy =>
  ⟨hz.rim_subset_core hr s hy, ConnectedComponents.coe_eq_coe'.2
    (hz.closedDisc_subset hr0 hr s (image_mono sphere_subset_closedBall hy))⟩

end IsCoordinateSystem

variable {D : Type*} [TopologicalSpace D]

/-- The core outside the discs of radius `r` is embedded by `h`, open at its points, with the
pieces `piece` beyond its rims; those in `real` hold special points or lead on. -/
structure IsCutBy (p : σ → X) (z : σ → OpenPartialHomeomorph X ℂ) (r : ℝ) (special : Set D)
    (h : X → D) (piece : σ → Set D) (real : Set σ) : Prop where
  /-- The coordinates. -/
  coordinates : IsCoordinateSystem p z
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The radius is below one. -/
  radius_lt : r < 1
  /-- The map is continuous. -/
  continuousOn : ContinuousOn h (core z r)
  /-- The map is injective. -/
  injOn : InjOn h (core z r)
  /-- The map is open at the core. -/
  map_nhds : ∀ x ∈ core z r, Filter.map h (𝓝 x) = 𝓝 (h x)
  /-- The core misses the special points. -/
  disjoint_special : Disjoint (h '' core z r) special
  /-- A piece is preconnected. -/
  isPreconnected_piece : ∀ s, IsPreconnected (piece s)
  /-- Pieces avoid the core. -/
  disjoint_piece : ∀ s, Disjoint (piece s) (h '' core z r)
  /-- A rim has its cell and its piece round it. -/
  mem_nhds : ∀ s, ∀ y ∈ h '' rim (z s) r,
    h '' cell z r (ConnectedComponents.mk (p s)) ∪ piece s ∈ 𝓝 y
  /-- A real piece has a special point or leads to another rim. -/
  step : ∀ s ∈ real, (piece s ∩ special).Nonempty ∨
    ∃ t, t ≠ s ∧ h '' rim (z t) r ⊆ closure (piece s)

namespace IsCutBy

variable [RiemannSurface X] [CompactSpace X] [Finite σ] {r : ℝ} {special : Set D} {h : X → D}
  {piece : σ → Set D} {real : Set σ}

/-- A cut as cell data. -/
theorem exists_cellData (hh : IsCutBy p z r special h piece real) :
    ∃ d : CellData D special (ConnectedComponents X) σ,
      (∀ c, d.cell c = h '' cell z r c) ∧ d.owner = ConnectedComponents.mk ∘ p ∧
      (∀ s, range (d.rim s) = h '' rim (z s) r) ∧ d.piece = piece ∧ d.real = real := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨hz, hr0, hr1⟩ := hh.coordinates, hh.radius_pos, hh.radius_lt
  have hcr : ∀ ζ : Circle, ‖(r : ℂ) * ζ‖ = r := fun ζ => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hmem : ∀ s (ζ : Circle), (z s).symm (r * ζ) ∈ rim (z s) r := fun s ζ =>
    ⟨_, mem_sphere_zero_iff_norm.2 (hcr ζ), rfl⟩
  have hrange : ∀ s, range (fun ζ : Circle => h ((z s).symm (r * ζ))) = h '' rim (z s) r := by
    refine fun s => Subset.antisymm (range_subset_iff.2 fun ζ => ⟨_, hmem s ζ, rfl⟩) ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨Jordan.dir v, ?_⟩
    simp only [← mem_sphere_zero_iff_norm.1 hv, norm_mul_dir]
  have hT : ∀ s (ζ : Circle), (r : ℂ) * ζ ∈ (z s).target := fun s ζ =>
    (hz.1 s).2.2.2 (mem_closedBall_zero_iff.2 ((hcr ζ).trans_le hr1.le))
  refine ⟨{
    cell := fun c => h '' cell z r c
    owner := ConnectedComponents.mk ∘ p
    rim := fun s ζ => h ((z s).symm (r * ζ))
    piece := piece
    real := real
    isCompact_cell := fun c => (hz.isCompact_cell hr1.le c).image_of_continuousOn
      (hh.continuousOn.mono inter_subset_left)
    isPreconnected_cell := fun c => (hz.isPreconnected_cell hr0 hr1.le c).image _
      (hh.continuousOn.mono inter_subset_left)
    disjoint_cell := fun c c' hne => disjoint_left.2 ?_
    continuous_rim := fun s => hh.continuousOn.comp_continuous
      ((z s).continuousOn_symm.comp_continuous (by fun_prop) (hT s))
      fun ζ => hz.rim_subset_core hr1.le s (hmem s ζ)
    injective_rim := fun s ζ ζ' he => Subtype.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 hr0.ne') ((z s).symm.injOn (hT s ζ) (hT s ζ')
        (hh.injOn (hz.rim_subset_core hr1.le s (hmem s ζ))
          (hz.rim_subset_core hr1.le s (hmem s ζ')) he)))
    rim_subset := fun s => (hrange s).subset.trans (image_mono (hz.rim_subset_cell hr0.le hr1.le s))
    disjoint_rim := fun s t hne => by
      show Disjoint (range _) (range _)
      rw [hrange, hrange, disjoint_left]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, he⟩
      rw [mem_sphere_zero_iff_norm] at hv hw
      exact hne (hz.eq_of_symm_eq (hv.le.trans hr1.le) (hw.le.trans hr1.le)
        (hh.injOn (hz.rim_subset_core hr1.le t ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩)
          (hz.rim_subset_core hr1.le s ⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩) he).symm).1
    isPreconnected_sdiff := fun s => by
      rw [hrange, comp_apply, ← InjOn.image_sdiff_subset (s := cell z r _)
        (hh.injOn.mono inter_subset_left)
        (hz.rim_subset_cell hr0.le hr1.le s)]
      exact (hz.isPreconnected_cell_sdiff hr0 hr1 s).image _
        (hh.continuousOn.mono (sdiff_subset.trans inter_subset_left))
    isPreconnected_piece := hh.isPreconnected_piece
    disjoint_piece := fun s c => (hh.disjoint_piece s).mono_right (image_mono inter_subset_left)
    mem_nhds := fun s y hy => hh.mem_nhds s y ((hrange s).subset hy)
    step := fun s hs => (hh.step s hs).imp_right fun ⟨t, ht, hsub⟩ =>
      ⟨t, ht, (hrange t).subset.trans hsub⟩ }, fun _ => rfl, rfl, hrange, rfl, rfl⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
  obtain rfl := hh.injOn hx'.1 hx.1 he
  exact hne (hx.2.symm.trans hx'.2)

/-- A component whose core goes into the plane has genus zero. -/
theorem genus_eq_zero (hh : IsCutBy p z r special h piece real) {x : X}
    {φ : OpenPartialHomeomorph D ℂ}
    (hsub : h '' cell z r (ConnectedComponents.mk x) ⊆ φ.source) :
    Surface.genus (connectedComponent x) = 0 := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨hz, hr0, hr1⟩ := hh.coordinates, hh.radius_pos, hh.radius_lt
  set T := cell z r (ConnectedComponents.mk x)
  have hTc : T ⊆ connectedComponent x := fun y hy => ConnectedComponents.coe_eq_coe'.1 hy.2
  have hdisc : ∀ s : {s // p s ∈ connectedComponent x},
      (z s).symm '' closedBall 0 r ⊆ connectedComponent x := fun s => by
    exact (hz.closedDisc_subset hr0.le hr1.le s).trans (connectedComponent_eq s.2).ge
  have hT' : ∀ s, closedBall (0 : ℂ) r ⊆ (z s).target := fun s =>
    (closedBall_subset_closedBall hr1.le).trans (hz.1 s).2.2.2
  have hin : ∀ y ∈ connectedComponent x, ∀ s, y ∈ (z s).symm '' closedBall 0 r →
      p s ∈ connectedComponent x := fun y hy s hys => by
    rw [connectedComponent_eq hy,
      ← connectedComponent_eq (hz.closedDisc_subset hr0.le hr1.le s hys)]
    exact mem_connectedComponent
  refine genus_eq_zero_of_planar (T := T)
    (P := fun s : {s // p s ∈ connectedComponent x} => (z s).symm '' closedBall 0 r)
    isClosed_connectedComponent.isCompact (hz.isCompact_cell hr1.le _) ?_ (fun s => ⟨
      hz.isCompact_closedDisc hr1.le s, Jordan.isLogTrivial_image (isCompact_closedBall 0 r)
        (convex_closedBall 0 r) ((z s).continuousOn_symm.mono (hT' s))
        ((z s).symm.injOn.mono (hT' s))⟩)
    (fun s t hne => (hz.2 fun e => hne (Subtype.ext e)).mono
      (image_mono (closedBall_subset_closedBall hr1.le))
      (image_mono (closedBall_subset_closedBall hr1.le)))
    (fun s => ?_) (φ := φ ∘ h) (φ.continuousOn.comp (hh.continuousOn.mono inter_subset_left)
      (mapsTo_iff_image_subset.2 hsub))
    (φ.injOn.comp (hh.injOn.mono inter_subset_left) (mapsTo_iff_image_subset.2 hsub)) ?_
  · refine Subset.antisymm (union_subset hTc (iUnion_subset hdisc)) fun y hy => ?_
    by_cases hyc : y ∈ core z r
    · exact Or.inl ⟨hyc, ConnectedComponents.coe_eq_coe'.2 hy⟩
    · simp only [core, mem_ofPred_eq, not_forall, not_not] at hyc
      obtain ⟨s, hs⟩ := hyc
      have hs' := image_mono ball_subset_closedBall hs
      exact Or.inr (mem_iUnion.2 ⟨⟨s, hin y hy s hs'⟩, hs'⟩)
  · have : T ∩ (z s).symm '' closedBall 0 r = rim (z s) r := by
      refine Subset.antisymm ?_ fun y hy => ⟨?_, image_mono sphere_subset_closedBall hy⟩
      · rintro _ ⟨hyT, v, hv, rfl⟩
        rw [mem_closedBall_zero_iff] at hv
        exact ⟨v, mem_sphere_zero_iff_norm.2 (le_antisymm hv
          ((hz.symm_mem_core_iff hr1.le (hv.trans hr1.le)).1 hyT.1)), rfl⟩
      · exact ⟨hz.rim_subset_core hr1.le s hy,
          ConnectedComponents.coe_eq_coe'.2 (hdisc s (image_mono sphere_subset_closedBall hy))⟩
    rw [this]
    refine IsPreconnected.image ?_ _
      ((z s).continuousOn_symm.mono (sphere_subset_closedBall.trans (hT' s)))
    convert isPreconnected_norm_preimage (I := {r}) ordConnected_singleton
      (singleton_subset_iff.2 hr0.le) using 1
    ext v
    simp
  · intro y hy hyP
    have hU : T ∈ 𝓝 y := by
      refine Filter.mem_of_superset (Filter.inter_mem
        (isOpen_connectedComponent.mem_nhds (hTc hy)) ((isOpen_iInter_of_finite fun s =>
          (hz.isCompact_closedDisc hr1.le s).isClosed.isOpen_compl).mem_nhds
            (mem_iInter.2 fun s hs => hyP ⟨s, hin y (hTc hy) s hs⟩ hs))) ?_
      exact fun w hw => ⟨fun s hs => mem_iInter.1 hw.2 s (image_mono ball_subset_closedBall hs),
        ConnectedComponents.coe_eq_coe'.2 hw.1⟩
    rw [image_comp]
    exact φ.image_mem_nhds (hsub (mem_image_of_mem h hy))
      (hh.map_nhds y hy.1 ▸ Filter.image_mem_map hU)

/-- With three real rims on each component of genus zero, planar cells have three. -/
theorem three_le_ncard (hh : IsCutBy p z r special h piece real)
    (hst : ∀ x : X, Surface.genus (connectedComponent x) = 0 →
      3 ≤ {s | s ∈ real ∧ ConnectedComponents.mk (p s) = ConnectedComponents.mk x}.ncard)
    {φ : OpenPartialHomeomorph D ℂ} {c : ConnectedComponents X}
    (hc : h '' cell z r c ⊆ φ.source) :
    3 ≤ {s | s ∈ real ∧ ConnectedComponents.mk (p s) = c}.ncard := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact hst x (hh.genus_eq_zero hc)

/-- **No component of the core is planar.**  The region may have one hole, covered by `H`. -/
theorem not_image_cell_subset [T2Space D] [Finite (ConnectedComponents X)]
    (hh : IsCutBy p z r special h piece real)
    (hst : ∀ x : X, Surface.genus (connectedComponent x) = 0 →
      3 ≤ {s | s ∈ real ∧ ConnectedComponents.mk (p s) = ConnectedComponents.mk x}.ncard)
    {c : ConnectedComponents X} {φ : OpenPartialHomeomorph D ℂ} {R : ℝ} {H : Set ℂ}
    (hR : 0 ≤ R) (hH : IsPreconnected H) (hT : φ.target ⊆ ball 0 R)
    (hcov : ball 0 R \ φ.target ∪ φ '' (φ.source ∩ special) ⊆ H)
    (hHT : H ∩ φ.target ⊆ φ '' (φ.source ∩ special)) :
    ¬ h '' cell z r c ⊆ φ.source := by
  obtain ⟨d, hcell, howner, -, -, hreal⟩ := hh.exists_cellData
  intro hc
  have hball : (ball (0 : ℂ) R)ᶜ = norm ⁻¹' Ici R := by
    ext w
    simp
  refine CellData.not_cell_subset (d := d) (φ := φ) (c := c) (fun c' hc' => ?_)
    (hball ▸ isPreconnected_norm_preimage ordConnected_Ici (Ici_subset_Ici.2 hR))
    (fun hb => NormedSpace.unbounded_univ ℝ ℂ (by
      rw [← compl_union_self (ball (0 : ℂ) R)]
      exact hb.union isBounded_ball)) hH ?_ ?_ (by rwa [hcell])
  · rw [hreal, howner]
    exact hh.three_le_ncard hst (hcell c' ▸ hc')
  · rw [hcell]
    refine disjoint_left.2 ?_
    rintro _ hwH ⟨y, hy, rfl⟩
    have hyT := φ.map_source (hc hy)
    rcases hwH with hwH | hwH
    · exact hwH (hT hyT)
    · obtain ⟨y', hy', he⟩ := hHT ⟨hwH, hyT⟩
      exact disjoint_left.1 hh.disjoint_special (image_mono inter_subset_left hy)
        (φ.injOn hy'.1 (hc hy) he ▸ hy'.2)
  · refine union_subset (fun w hw => ?_) fun w hw => Or.inr (hcov (Or.inr hw))
    by_cases hwR : w ∈ ball (0 : ℂ) R
    exacts [Or.inr (hcov (Or.inl ⟨hwR, hw⟩)), Or.inl hwR]

/-- A rim in a disc free of special points bounds its piece there and is not real. -/
theorem rim_subset_disc [T2Space D] [Finite (ConnectedComponents X)]
    (hh : IsCutBy p z r special h piece real)
    (hst : ∀ x : X, Surface.genus (connectedComponent x) = 0 →
      3 ≤ {s | s ∈ real ∧ ConnectedComponents.mk (p s) = ConnectedComponents.mk x}.ncard)
    {φ : OpenPartialHomeomorph D ℂ} {a : ℂ} {R : ℝ} (hT : φ.target = ball a R)
    (hsp : Disjoint φ.source special) {s : σ} (hs : h '' rim (z s) r ⊆ φ.source) :
    piece s ⊆ φ.source ∧ s ∉ real := by
  obtain ⟨d, hcell, howner, hrim, hpiece, hreal⟩ := hh.exists_cellData
  have h2 := CellData.rim_subset_disc (d := d) (φ := φ) (fun c' hc' => by
    rw [hreal, howner]
    exact hh.three_le_ncard hst (hcell c' ▸ hc')) hT hsp (s := s) (by rwa [hrim])
  rwa [hpiece, hreal] at h2

omit [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [Finite σ] in
/-- The three real rims survive a further hole. -/
theorem three_le_ncard_extend {real : Set σ} {p : σ → X} {x₀ : X}
    (hst : ∀ x : X, Surface.genus (connectedComponent x) = 0 →
      3 ≤ {s | s ∈ real ∧ ConnectedComponents.mk (p s) = ConnectedComponents.mk x}.ncard)
    (x : X) (hx : Surface.genus (connectedComponent x) = 0) :
    3 ≤ {s | s ∈ (Sum.inl '' real : Set (σ ⊕ Unit)) ∧
      ConnectedComponents.mk (Sum.elim p (fun _ => x₀) s) = ConnectedComponents.mk x}.ncard := by
  refine (hst x hx).trans (le_of_eq ?_)
  rw [← ncard_image_of_injective _ (Sum.inl_injective (β := Unit))]
  congr 1
  ext (s | u) <;> simp

omit [CompactSpace X] in
/-- A further coordinate disc off the others is a further hole, with the image of the disc as its
piece; it is not real. -/
theorem extend [T2Space D] {e : OpenPartialHomeomorph X ℂ} {x₀ : X}
    (hh : IsCutBy p z r special h piece real)
    (hz : IsCoordinateSystem (Sum.elim p fun _ : Unit => x₀) (Sum.elim z fun _ : Unit => e)) :
    IsCutBy (Sum.elim p fun _ : Unit => x₀) (Sum.elim z fun _ : Unit => e) r special h
      (Sum.elim piece fun _ : Unit => h '' (e.symm '' ball 0 r)) (Sum.inl '' real) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨hr0, hr1⟩ := hh.radius_pos, hh.radius_lt
  have hsub : core (Sum.elim z fun _ : Unit => e) r ⊆ core z r := fun x hx s => hx (.inl s)
  have hcl : e.symm '' closedBall 0 r ⊆ core z r := fun x hx s hs =>
    disjoint_left.1 (hz.2 (i := .inl s) (j := .inr ()) (by simp))
      (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hr1.le)) hs)
      (image_mono (closedBall_subset_closedBall hr1.le) hx)
  have hball : e.symm '' ball 0 r ⊆ core z r := (image_mono ball_subset_closedBall).trans hcl
  have hcell : ∀ c, cell z r c ⊆
      cell (Sum.elim z fun _ : Unit => e) r c ∪ e.symm '' ball 0 r := fun c x hx => by
    by_cases hxe : x ∈ e.symm '' ball 0 r
    · exact Or.inr hxe
    · exact Or.inl ⟨fun s => s.casesOn hx.1 fun _ => hxe, hx.2⟩
  refine ⟨hz, hr0, hr1, hh.continuousOn.mono hsub, hh.injOn.mono hsub,
    fun x hx => hh.map_nhds x (hsub hx), hh.disjoint_special.mono_left (image_mono hsub),
    ?_, ?_, ?_, ?_⟩
  · rintro (s | u)
    · exact hh.isPreconnected_piece s
    · exact ((convex_ball 0 r).isPreconnected.image _ (e.continuousOn_symm.mono
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr1.le)).trans
          (hz.1 (.inr ())).2.2.2))).image _ (hh.continuousOn.mono hball)
  · rintro (s | u)
    · exact (hh.disjoint_piece s).mono_right (image_mono hsub)
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      exact hy (.inr ()) (hh.injOn (hball hx) (hsub hy) he.symm ▸ hx)
  · rintro (s | u) y hy
    · have hK : IsClosed (h '' (e.symm '' closedBall 0 r)) :=
        ((hz.isCompact_closedDisc hr1.le (.inr ())).image_of_continuousOn
          (hh.continuousOn.mono hcl)).isClosed
      have hyK : y ∉ h '' (e.symm '' closedBall 0 r) := by
        rintro ⟨x, hx, rfl⟩
        obtain ⟨x', hx', he⟩ := hy
        have hx'' := hh.coordinates.rim_subset_core hr1.le s hx'
        obtain rfl := hh.injOn hx'' (hcl hx) he
        exact disjoint_left.1 (hz.2 (i := .inl s) (j := .inr ()) (by simp))
          (image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hr1.le)) hx')
          (image_mono (closedBall_subset_closedBall hr1.le) hx)
      filter_upwards [hh.mem_nhds s y hy, hK.isOpen_compl.mem_nhds hyK] with w hw hwK
      rcases hw with ⟨x, hx, rfl⟩ | hw
      · exact Or.inl ⟨x, (hcell _ hx).resolve_right fun hxe =>
          hwK (mem_image_of_mem h (image_mono ball_subset_closedBall hxe)), rfl⟩
      · exact Or.inr hw
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨v, hv, rfl⟩ := hx
      have hv1 : ‖v‖ ≤ 1 := ((mem_sphere_zero_iff_norm.1 hv).trans_le hr1.le)
      set K := (⋃ s, (z s).symm '' closedBall 0 r)
      have hK : IsClosed K := isClosed_iUnion_of_finite fun s =>
        (hh.coordinates.isCompact_closedDisc hr1.le s).isClosed
      have hvK : e.symm v ∉ K := by
        simp only [K, mem_iUnion, not_exists]
        exact fun s hs => disjoint_left.1 (hz.2 (i := .inl s) (j := .inr ()) (by simp))
          (image_mono (closedBall_subset_closedBall hr1.le) hs)
          ⟨v, mem_closedBall_zero_iff.2 hv1, rfl⟩
      have hvc : e.symm v ∈ connectedComponent x₀ :=
        hz.closedDisc_subset zero_le_one le_rfl (.inr ()) ⟨v, mem_closedBall_zero_iff.2 hv1, rfl⟩
      have hN : cell z r (ConnectedComponents.mk x₀) ∈ 𝓝 (e.symm v) := by
        refine Filter.mem_of_superset (Filter.inter_mem (hK.isOpen_compl.mem_nhds hvK)
          (isOpen_connectedComponent.mem_nhds hvc)) fun w hw => ⟨fun s hs => ?_,
          ConnectedComponents.coe_eq_coe'.2 hw.2⟩
        exact hw.1 (mem_iUnion.2 ⟨s, image_mono ball_subset_closedBall hs⟩)
      have himg : h '' cell z r (ConnectedComponents.mk x₀) ∈ 𝓝 (h (e.symm v)) := by
        rw [← hh.map_nhds _ (hcl ⟨v, sphere_subset_closedBall hv, rfl⟩)]
        exact Filter.image_mem_map hN
      refine Filter.mem_of_superset himg ((image_mono (hcell _)).trans ?_)
      rw [image_union]
      exact Subset.rfl
  · rintro _ ⟨s, hs, rfl⟩
    exact (hh.step s hs).imp id fun ⟨t, hts, ht⟩ => ⟨.inl t, by simpa using hts, ht⟩

end IsCutBy

end StableMappingClass.Moduli
