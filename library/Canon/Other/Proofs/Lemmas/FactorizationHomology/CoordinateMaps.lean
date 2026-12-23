import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternCharts
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Topology.Separation.Hausdorff

/-!
# Maps of the coordinates of an embedded disc

An embedded disc gives coordinates at its centre. A map of the coordinates which moves nothing
from distance `3/4` on is carried to a map of the surface which moves nothing outside the disc.
Where it is continuous, injective and orientation preserving, so is the carried map.

## Main definitions

* `Canon.DiscEmbeddings.coord`: the coordinates given by an embedded disc.
* `Canon.DiscEmbeddings.carry`: a map of the coordinates carried to the surface.
-/

open Set Metric Topology Filter

noncomputable section

namespace Canon.DiscEmbeddings

universe u

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} (d : DiscEmbeddings o 1)

/-- The embedded disc, as a map of the unit disc. -/
def slice : C(PlaneDisc, S) :=
  d.1.comp ⟨Prod.mk 0, Continuous.prodMk_right 0⟩

theorem isOpenEmbedding_slice : IsOpenEmbedding d.slice :=
  d.2.1.comp (Homeomorph.uniqueProd (Fin 1) PlaneDisc).symm.isOpenEmbedding

instance : Nonempty (ball (0 : ℂ) 1) :=
  ⟨planeDiscCentre⟩

/-- The coordinates given by the embedded disc. -/
def coord : OpenPartialHomeomorph S ℂ :=
  planeChart isOpen_ball d.isOpenEmbedding_slice

theorem coord_source : d.coord.source = range d.slice :=
  planeChart_source _ _

theorem coord_target : d.coord.target = ball 0 1 := by
  ext z
  simp [coord, planeChart]

theorem continuousOn_coord_symm : ContinuousOn d.coord.symm (ball 0 1) :=
  d.coord_target ▸ d.coord.continuousOn_symm

theorem injOn_coord_symm : InjOn d.coord.symm (ball 0 1) :=
  d.coord_target ▸ d.coord.symm.injOn

theorem coord_slice (z : PlaneDisc) : d.coord (d.slice z) = z :=
  planeChart_apply _ _ z

theorem coord_symm_apply (z : PlaneDisc) : d.coord.symm z = d.slice z :=
  planeChart_symm_apply _ _ z

theorem isPositiveAt_coord_symm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    o.IsPositiveAt d.coord.symm z := by
  refine (d.2.2 0 z hz).congr ?_
  filter_upwards [isOpen_ball.eventually_mem hz] with u hu
  rw [discToPlane, dif_pos hu]
  exact (d.coord_symm_apply ⟨u, hu⟩).symm

theorem centrePoint_mem : d.centrePoint ∈ d.coord.source :=
  d.coord_source ▸ mem_range_self planeDiscCentre

theorem coord_centrePoint : d.coord d.centrePoint = 0 :=
  d.coord_slice planeDiscCentre

theorem coord_symm_ne_centrePoint {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h0 : z ≠ 0) :
    d.coord.symm z ≠ d.centrePoint := fun h => h0 <| by
  rw [← d.coord.right_inv (x := z) (d.coord_target.symm ▸ hz), h, coord_centrePoint]

theorem coord_ne_zero {y : S} (hy : y ∈ d.coord.source) (hne : y ≠ d.centrePoint) :
    d.coord y ≠ 0 := fun h =>
  hne (d.coord.injOn hy d.centrePoint_mem (h.trans d.coord_centrePoint.symm))

theorem coord_mem_ball {y : S} (hy : y ∈ d.coord.source) : d.coord y ∈ ball (0 : ℂ) 1 :=
  d.coord_target ▸ d.coord.map_source hy

theorem isClosed_image_closedBall [T2Space S] :
    IsClosed (d.coord.symm '' closedBall (0 : ℂ) (3 / 4)) :=
  ((isCompact_closedBall (0 : ℂ) (3 / 4)).image_of_continuousOn
    (d.coord.continuousOn_symm.mono (d.coord_target.symm ▸ closedBall_subset_ball
        (by norm_num)))).isClosed

open scoped Classical in
/-- A map of the coordinates carried to the surface, the identity outside the embedded disc. -/
def carry (f : ℂ → ℂ) (y : S) : S :=
  if y ∈ d.coord.source then d.coord.symm (f (d.coord y)) else y

theorem carry_of_mem (f : ℂ → ℂ) {y : S} (hy : y ∈ d.coord.source) :
    d.carry f y = d.coord.symm (f (d.coord y)) :=
  if_pos hy

theorem carry_of_notMem (f : ℂ → ℂ) {y : S} (hy : y ∉ d.coord.source) : d.carry f y = y :=
  if_neg hy

theorem carry_id (y : S) : d.carry id y = y := by
  by_cases h : y ∈ d.coord.source
  · rw [d.carry_of_mem id h, id, d.coord.left_inv h]
  · exact d.carry_of_notMem id h

variable {f : ℂ → ℂ}

theorem carry_of_notMem_image (hfix : ∀ z : ℂ, 3 / 4 ≤ ‖z‖ → f z = z) {y : S}
    (hy : y ∉ d.coord.symm '' closedBall (0 : ℂ) (3 / 4)) : d.carry f y = y := by
  by_cases h : y ∈ d.coord.source
  · rw [d.carry_of_mem f h, hfix, d.coord.left_inv h]
    exact not_lt.1 fun hlt => hy ⟨d.coord y, mem_closedBall_zero_iff.2 hlt.le, d.coord.left_inv h⟩
  · exact d.carry_of_notMem f h

theorem image_closedBall_subset_source :
    d.coord.symm '' closedBall (0 : ℂ) (3 / 4) ⊆ d.coord.source := by
  rintro _ ⟨z, hz, rfl⟩
  exact d.coord.map_target (d.coord_target.symm ▸ closedBall_subset_ball (by norm_num) hz)

variable {V : Set ℂ}

/-- The carried map is injective where the map of the coordinates is. -/
theorem injOn_carry (hmem : ∀ z ∈ ball (0 : ℂ) 1, z ∈ V → f z ∈ ball (0 : ℂ) 1)
    (hinj : InjOn f V) : InjOn (d.carry f) {y | y ∈ d.coord.source → d.coord y ∈ V} := by
  have key : ∀ {y : S} (hy : y ∈ d.coord.source), d.coord y ∈ V →
      d.carry f y ∈ d.coord.source := fun {y} hy hv => by
    rw [d.carry_of_mem f hy]
    exact d.coord.map_target (d.coord_target.symm ▸ hmem _ (d.coord_mem_ball hy) hv)
  intro y hy z hz e
  by_cases h : y ∈ d.coord.source <;> by_cases h' : z ∈ d.coord.source
  · rw [d.carry_of_mem f h, d.carry_of_mem f h'] at e
    exact d.coord.injOn h h' (hinj (hy h) (hz h') (d.injOn_coord_symm
      (hmem _ (d.coord_mem_ball h) (hy h)) (hmem _ (d.coord_mem_ball h') (hz h')) e))
  · exact absurd ((d.carry_of_notMem f h') ▸ e ▸ key h (hy h)) h'
  · exact absurd ((d.carry_of_notMem f h) ▸ e.symm ▸ key h' (hz h')) h
  · rwa [d.carry_of_notMem f h, d.carry_of_notMem f h'] at e

variable [T2Space S]

/-- The carried maps of a continuous family depend continuously on parameter and point. -/
theorem continuousAt_carry {α : Type*} [TopologicalSpace α] {F : α → ℂ → ℂ}
    (hfix : ∀ a, ∀ z : ℂ, 3 / 4 ≤ ‖z‖ → F a z = z) {a : α} {y : S}
    (hc : y ∈ d.coord.source → ContinuousAt (fun p : α × ℂ => F p.1 p.2) (a, d.coord y))
    (hmem : y ∈ d.coord.source → F a (d.coord y) ∈ ball (0 : ℂ) 1) :
    ContinuousAt (fun p : α × S => d.carry (F p.1) p.2) (a, y) := by
  by_cases h : y ∈ d.coord.source
  · have h1 : ContinuousAt (fun p : α × S => (p.1, d.coord p.2)) (a, y) :=
      continuousAt_fst.prodMk ((d.coord.continuousAt h).comp continuousAt_snd)
    have h2 := (hc h).comp_of_eq h1 rfl
    have h3 : F a (d.coord y) ∈ d.coord.symm.source := by
      simpa [coord_target] using hmem h
    refine ((d.coord.symm.continuousAt h3).comp_of_eq h2 rfl).congr ?_
    filter_upwards [(continuous_snd.tendsto (a, y)).eventually
      (d.coord.open_source.eventually_mem h)] with p hp
    exact (d.carry_of_mem _ hp).symm
  · refine continuousAt_snd.congr ?_
    filter_upwards [(continuous_snd.tendsto (a, y)).eventually
      (d.isClosed_image_closedBall.isOpen_compl.eventually_mem
        fun hK => h (d.image_closedBall_subset_source hK))] with p hp
    exact (d.carry_of_notMem_image (hfix p.1) hp).symm

/-- The carried map is open where the map of the coordinates is continuous and injective. -/
theorem isOpen_image_carry (hfix : ∀ z : ℂ, 3 / 4 ≤ ‖z‖ → f z = z)
    (hmem : ∀ z ∈ ball (0 : ℂ) 1, z ∈ V → f z ∈ ball (0 : ℂ) 1) (hc : ContinuousOn f V)
    (hinj : InjOn f V) {W : Set S} (hW : IsOpen W)
    (hWV : ∀ y ∈ W, y ∈ d.coord.source → d.coord y ∈ V) : IsOpen (d.carry f '' W) := by
  set K := d.coord.symm '' closedBall (0 : ℂ) (3 / 4)
  have e : d.carry f '' W =
      d.coord.symm '' (f '' (d.coord '' (W ∩ d.coord.source))) ∪ W \ K := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      by_cases h : y ∈ d.coord.source
      · exact .inl ⟨_, ⟨_, ⟨y, ⟨hy, h⟩, rfl⟩, rfl⟩, (d.carry_of_mem f h).symm⟩
      · exact .inr ⟨(d.carry_of_notMem f h).symm ▸ hy,
          (d.carry_of_notMem f h).symm ▸ fun h' => h (d.image_closedBall_subset_source h')⟩
    · rintro _ ⟨_, ⟨_, ⟨y, ⟨hy, h⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨y, hy, d.carry_of_mem f h⟩
    · rintro y ⟨hy, hyK⟩
      exact ⟨y, hy, d.carry_of_notMem_image hfix hyK⟩
  rw [e]
  refine IsOpen.union ?_ (hW.sdiff d.isClosed_image_closedBall)
  have hW' := d.coord.isOpen_image_of_subset_source (hW.inter d.coord.open_source)
    inter_subset_right
  have hsub : d.coord '' (W ∩ d.coord.source) ⊆ V := by
    rintro _ ⟨y, ⟨hy, h⟩, rfl⟩
    exact hWV y hy h
  refine d.coord.symm.isOpen_image_of_subset_source
    (isOpen_image_of_continuousOn_injOn hW' (hc.mono hsub) (hinj.mono hsub)) ?_
  rintro _ ⟨_, ⟨y, ⟨hy, h⟩, rfl⟩, rfl⟩
  simpa [coord_target] using hmem _ (d.coord_mem_ball h) (hWV y hy h)

/-- The carried map preserves orientation where the map of the coordinates does. -/
theorem isPositiveAt_carry_comp (hfix : ∀ z : ℂ, 3 / 4 ≤ ‖z‖ → f z = z)
    (hmem : ∀ z ∈ ball (0 : ℂ) 1, z ∈ V → f z ∈ ball (0 : ℂ) 1) (hV : IsOpen V)
    (hc : ContinuousOn f V) (hinj : InjOn f V)
    (hpres : ∀ z ∈ V, IsPlaneOrientationPreservingAt f z) {h : ℂ → S} {p : ℂ}
    (hh : o.IsPositiveAt h p) (hp : h p ∈ d.coord.source → d.coord (h p) ∈ V) :
    o.IsPositiveAt (fun z => d.carry f (h z)) p := by
  have hc' : ContinuousAt h p := hh.2.1
  by_cases hs : h p ∈ d.coord.source
  · have hU : V ∈ 𝓝 (d.coord (h p)) := hV.mem_nhds (hp hs)
    have hb := hmem _ (d.coord_mem_ball hs) (hp hs)
    have hf : IsPlaneOrientationPreservingAt (d.coord ∘ h) p :=
      SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp
        (d.isPositiveAt_coord_symm (d.coord_mem_ball hs)) hh hs
    have hfc : ContinuousAt (d.coord ∘ h) p := (d.coord.continuousAt hs).comp hc'
    have hg : IsPlaneOrientationPreservingAt (f ∘ (d.coord ∘ h)) p :=
      ((SurfaceOrientation.isPositiveAt_plane (hc.continuousAt hU) (hpres _ (hp hs))).comp hf hfc
        hU hc hinj).preserves
    refine ((d.isPositiveAt_coord_symm hb).comp (f := f ∘ (d.coord ∘ h)) hg
      ((hc.continuousAt hU).comp_of_eq hfc rfl) (isOpen_ball.mem_nhds hb)
      d.continuousOn_coord_symm d.injOn_coord_symm).congr ?_
    filter_upwards [hc'.eventually (d.coord.open_source.eventually_mem hs)] with z hz
    exact (d.carry_of_mem f hz).symm
  · refine hh.congr ?_
    filter_upwards [hc'.eventually (d.isClosed_image_closedBall.isOpen_compl.eventually_mem
      fun hK => hs (d.image_closedBall_subset_source hK))] with z hz
    exact (d.carry_of_notMem_image hfix hz).symm

end Canon.DiscEmbeddings

end
