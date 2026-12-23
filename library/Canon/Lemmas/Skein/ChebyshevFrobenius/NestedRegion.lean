/-
The closed region between two nested discs around a puncture of a surface.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureCharacter
import Canon.Lemmas.Surface.PlanarPoint

/-!
# The region between two nested discs around a puncture

Let `f`, `f'` be two embedded closed discs of a closed surface around a puncture `v` of the
surface `F`, the disc of `f'` inside the open disc of `f`.  The points of the disc of `f` off the
open disc of `f'` form, in `F`, a closed annulus between the two boundary curves.

## Main definitions and results

* `Skein.KCF.nestedRegion ι f f'`: the region, as a subset of `F`.
* `Skein.KCF.disjoint_of_nested`: the two boundary curves are disjoint.
* `Skein.KCF.isCompact_nestedRegion`: the region is compact.
* `Skein.KCF.frontier_nestedRegion_subset`,
  `Skein.KCF.union_subset_closure_interior_nestedRegion`,
  `Skein.KCF.union_subset_closure_compl_nestedRegion`: the frontier of the region lies on the
  two curves, and every point of the curves is a limit of interior points of the region and of
  points off the region.
* `Skein.KCF.nonempty_homeomorph_nestedRegion`: the region is homeomorphic to the closed annulus
  `Circle × [0, 1]`.
-/

open Set Metric

namespace Skein.KCF

variable {F : Type*} [TopologicalSpace F] {Sbar : Type*} [TopologicalSpace Sbar]

/-- The closed region between two nested discs `f ⊇ f'` around a puncture of the surface `F`,
seen in `F`: the points of the disc `f` off the open disc of `f'`. -/
def nestedRegion (ι : F → Sbar) (f f' : ↥(closedBall (0 : ℂ) 1) → Sbar) : Set F :=
  ι ⁻¹' (range f \ f' '' {z | ‖(z : ℂ)‖ < 1})

variable {g s : ℕ} {ι : F → Sbar} {v : Sbar} {c c' : Set F}
  {f f' : ↥(closedBall (0 : ℂ) 1) → Sbar}

omit [TopologicalSpace F] in
/-- The two boundary curves of two nested discs are disjoint: the second lies in the open disc
of the first, and the first on its circle. -/
theorem disjoint_of_nested (hf : Topology.IsEmbedding f)
    (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = ι '' c) (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' c')
    (hnest : range f' ⊆ f '' {z | ‖(z : ℂ)‖ < 1}) : Disjoint c c' := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : ι x ∈ f '' {z | ‖(z : ℂ)‖ = 1} := by
    rw [hfC]
    exact mem_image_of_mem ι hx
  have h2 : ι x ∈ f' '' {z | ‖(z : ℂ)‖ = 1} := by
    rw [hfC']
    exact mem_image_of_mem ι hx'
  obtain ⟨z, hz, hzx⟩ := h1
  obtain ⟨z', hz', hzx'⟩ := hnest (image_subset_range _ _ h2)
  have h3 : z = z' := hf.injective (hzx.trans hzx'.symm)
  subst h3
  exact absurd hz (ne_of_lt hz')

omit [TopologicalSpace F] [TopologicalSpace Sbar] in
/-- The puncture inside an embedded closed disc whose boundary circle lies in the surface is a
point of the open disc. -/
theorem mem_image_ball_of_inter_eq (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' c')
    (hfV' : range f' ∩ (range ι)ᶜ = {v}) : v ∈ f' '' {z | ‖(z : ℂ)‖ < 1} := by
  have hv : v ∈ range f' ∩ (range ι)ᶜ := by
    rw [hfV']
    rfl
  obtain ⟨z, hz⟩ := hv.1
  have hz1 : ‖(z : ℂ)‖ ≠ 1 := fun h => hv.2 (by
    have h1 : v ∈ ι '' c' := by
      rw [← hfC']
      exact ⟨z, h, hz⟩
    exact image_subset_range _ _ h1)
  exact ⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hz1, hz⟩

omit [TopologicalSpace F] [TopologicalSpace Sbar] in
/-- The disc of `f` off the open disc of `f'` lies in the surface: the only point of the disc of
`f` off the surface is the puncture, a point of the open disc of `f'`. -/
theorem diff_image_ball_subset_range (hfV : range f ∩ (range ι)ᶜ = {v})
    (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' c') (hfV' : range f' ∩ (range ι)ᶜ = {v}) :
    range f \ f' '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι := by
  intro y hy
  by_contra hcon
  have h1 : y ∈ range f ∩ (range ι)ᶜ := ⟨hy.1, hcon⟩
  rw [hfV, mem_singleton_iff] at h1
  rw [h1] at hy
  exact hy.2 (mem_image_ball_of_inter_eq hfC' hfV')

/-- The region between two nested discs around a puncture is compact: it is a closed subset of
the disc of `f`, and it lies in the surface. -/
theorem isCompact_nestedRegion (hS : Surface.IsPuncturedSurface ι g s)
    (hf : Topology.IsEmbedding f) (hfV : range f ∩ (range ι)ᶜ = {v})
    (hf' : Topology.IsEmbedding f') (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' c')
    (hfV' : range f' ∩ (range ι)ᶜ = {v}) : IsCompact (nestedRegion ι f f') := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have hR : IsCompact (range f \ f' '' {z | ‖(z : ℂ)‖ < 1}) :=
    (isCompact_range hf.continuous).diff (isOpen_image_ball hS.1 hf')
  rw [hS.2.1.isEmbedding.isCompact_iff, nestedRegion,
    image_preimage_eq_of_subset (diff_image_ball_subset_range hfV hfC' hfV')]
  exact hR

/-- The points of the surface in the open disc of `f` and off the closed disc of `f'` form an
open set inside the region between the two discs. -/
theorem isOpen_preimage_image_ball_diff_range (hS : Surface.IsPuncturedSurface ι g s)
    (hf : Topology.IsEmbedding f) (hf' : Topology.IsEmbedding f') :
    IsOpen (ι ⁻¹' (f '' {z | ‖(z : ℂ)‖ < 1} \ range f')) ∧
      ι ⁻¹' (f '' {z | ‖(z : ℂ)‖ < 1} \ range f') ⊆ interior (nestedRegion ι f f') := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have hU : IsOpen (ι ⁻¹' (f '' {z | ‖(z : ℂ)‖ < 1} \ range f')) :=
    ((isOpen_image_ball hS.1 hf).sdiff (isCompact_range hf'.continuous).isClosed).preimage
      hS.2.1.continuous
  exact ⟨hU, interior_maximal (fun y hy =>
    ⟨image_subset_range _ _ hy.1, fun h => hy.2 (image_subset_range _ _ h)⟩) hU⟩

/-- The frontier of the region between two discs lies on the two boundary curves: the points of
the open disc of `f` off the closed disc of `f'` are interior points of the region. -/
theorem frontier_nestedRegion_subset (hS : Surface.IsPuncturedSurface ι g s)
    (hf : Topology.IsEmbedding f) (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = ι '' c)
    (hf' : Topology.IsEmbedding f') (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' c') :
    frontier (nestedRegion ι f f') ⊆ c ∪ c' := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have hclosed : IsClosed (nestedRegion ι f f') :=
    ((isCompact_range hf.continuous).isClosed.sdiff (isOpen_image_ball hS.1 hf')).preimage
      hS.2.1.continuous
  intro x hx
  have hxR : x ∈ nestedRegion ι f f' := hclosed.frontier_subset hx
  by_contra hcon
  refine hx.2 ((isOpen_preimage_image_ball_diff_range hS hf hf').2 ?_)
  obtain ⟨z, hz⟩ := hxR.1
  have hz1 : ‖(z : ℂ)‖ ≠ 1 := fun h => hcon (Or.inl (by
    have h1 : ι x ∈ ι '' c := by
      rw [← hfC]
      exact ⟨z, h, hz⟩
    exact hS.2.1.injective.mem_set_image.1 h1))
  refine ⟨⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hz1, hz⟩, ?_⟩
  rintro ⟨z', hz'⟩
  have hz1' : ‖(z' : ℂ)‖ ≠ 1 := fun h => hcon (Or.inr (by
    have h1 : ι x ∈ ι '' c' := by
      rw [← hfC']
      exact ⟨z', h, hz'⟩
    exact hS.2.1.injective.mem_set_image.1 h1))
  exact hxR.2 ⟨z', lt_of_le_of_ne (mem_closedBall_zero_iff.1 z'.2) hz1', hz'⟩

/-- A point of the boundary circle of an embedded closed disc of a closed surface is not an
interior point of the disc: invariance of domain. -/
theorem notMem_interior_range_of_norm_eq_one (hbar : Surface.IsOfType Sbar g 0 0)
    (hf : Topology.IsEmbedding f) {z : ↥(closedBall (0 : ℂ) 1)} (hz : ‖(z : ℂ)‖ = 1) :
    f z ∉ interior (range f) := by
  intro hint
  have h1 : Surface.IsPlanarAt (⟨f z, interior_subset hint⟩ : range f) :=
    Surface.IsPlanarAt.of_mem_interior hint (hbar.isPlanarAt (f z))
  have h2 : Surface.IsPlanarAt z := (Surface.isPlanarAt_homeomorph_iff hf.toHomeomorph).1 h1
  have hC : Surface.IsPlanarAt (z : ℂ) :=
    (Surface.isPlanarAt_homeomorph_iff Complex.orthonormalBasisOneI.repr.toHomeomorph).1
      (Surface.isPlanarAt_euclideanSpace _)
  refine Surface.not_isPlanarAt_of_mem_closure_compl z.2 hC ?_ h2
  rw [closure_compl, interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff]
  exact not_lt.2 hz.ge

omit [TopologicalSpace F] in
/-- Every open set that contains a point of an embedded closed disc contains a point of the open
disc. -/
theorem exists_norm_lt_one_mem (hf : Topology.IsEmbedding f) {M : Set Sbar} (hM : IsOpen M)
    {z : ↥(closedBall (0 : ℂ) 1)} (hz : f z ∈ M) :
    ∃ w : ↥(closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ < 1 ∧ f w ∈ M := by
  have hdense : z ∈ closure {w : ↥(closedBall (0 : ℂ) 1) | ‖(w : ℂ)‖ < 1} := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have h1 : (Subtype.val '' {w : ↥(closedBall (0 : ℂ) 1) | ‖(w : ℂ)‖ < 1}) = ball (0 : ℂ) 1 := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mem_ball_zero_iff.2 hy
      · intro hw
        exact ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩
    rw [h1, closure_ball (0 : ℂ) one_ne_zero]
    exact z.2
  obtain ⟨w, hwM, hw⟩ := _root_.mem_closure_iff.1 hdense _ (hM.preimage hf.continuous) hz
  exact ⟨w, hw, hwM⟩

/-- Every point of the two boundary curves is a limit of interior points of the region between
two nested discs: of points of the open disc of `f` off the closed disc of `f'`. -/
theorem union_subset_closure_interior_nestedRegion (hS : Surface.IsPuncturedSurface ι g s)
    (hf : Topology.IsEmbedding f) (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = ι '' c)
    (hf' : Topology.IsEmbedding f') (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' c')
    (hnest : range f' ⊆ f '' {z | ‖(z : ℂ)‖ < 1}) :
    c ∪ c' ⊆ closure (interior (nestedRegion ι f f')) := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have hcl' : IsClosed (range f') := (isCompact_range hf'.continuous).isClosed
  obtain ⟨-, hUsub⟩ := isOpen_preimage_image_ball_diff_range hS hf hf'
  intro x hx
  rw [_root_.mem_closure_iff]
  intro O hO hxO
  have hN : IsOpen (ι '' O) := hS.2.1.isOpenMap O hO
  suffices h : ∃ y ∈ ι '' O, y ∈ f '' {z | ‖(z : ℂ)‖ < 1} \ range f' by
    obtain ⟨_, ⟨x', hx', rfl⟩, hy⟩ := h
    exact ⟨x', hx', hUsub hy⟩
  rcases hx with hx | hx
  · have h1 : ι x ∈ f '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [hfC]
      exact mem_image_of_mem ι hx
    obtain ⟨z, hz, hzx⟩ := h1
    have hz' : f z ∉ range f' := fun h2 => by
      obtain ⟨z', hz', hzz'⟩ := hnest h2
      have h3 : z' = z := hf.injective hzz'
      subst h3
      exact absurd hz (ne_of_lt hz')
    obtain ⟨w, hw, hwM⟩ := exists_norm_lt_one_mem hf (hN.inter hcl'.isOpen_compl)
      (z := z) ⟨by rw [hzx]; exact mem_image_of_mem ι hxO, hz'⟩
    exact ⟨f w, hwM.1, ⟨w, hw, rfl⟩, hwM.2⟩
  · have h1 : ι x ∈ f' '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [hfC']
      exact mem_image_of_mem ι hx
    obtain ⟨z, hz, hzx⟩ := h1
    have hM : IsOpen (ι '' O ∩ f '' {z | ‖(z : ℂ)‖ < 1}) :=
      hN.inter (isOpen_image_ball hS.1 hf)
    have hzM : f' z ∈ ι '' O ∩ f '' {z | ‖(z : ℂ)‖ < 1} :=
      ⟨by rw [hzx]; exact mem_image_of_mem ι hxO, hnest (mem_range_self z)⟩
    by_contra hcon
    refine notMem_interior_range_of_norm_eq_one hS.1 hf' hz
      (mem_interior.2 ⟨_, fun y hy => ?_, hM, hzM⟩)
    by_contra hy'
    exact hcon ⟨y, hy.1, hy.2, hy'⟩

/-- Every point of the two boundary curves is a limit of points off the region between two
discs: of points off the disc of `f`, and of points of the open disc of `f'`. -/
theorem union_subset_closure_compl_nestedRegion (hS : Surface.IsPuncturedSurface ι g s)
    (hf : Topology.IsEmbedding f) (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = ι '' c)
    (hf' : Topology.IsEmbedding f') (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' c') :
    c ∪ c' ⊆ closure (nestedRegion ι f f')ᶜ := by
  intro x hx
  rw [_root_.mem_closure_iff]
  intro O hO hxO
  have hN : IsOpen (ι '' O) := hS.2.1.isOpenMap O hO
  rcases hx with hx | hx
  · have h1 : ι x ∈ f '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [hfC]
      exact mem_image_of_mem ι hx
    obtain ⟨z, hz, hzx⟩ := h1
    by_contra hcon
    refine notMem_interior_range_of_norm_eq_one hS.1 hf hz
      (mem_interior.2 ⟨_, ?_, hN, by rw [hzx]; exact mem_image_of_mem ι hxO⟩)
    rintro _ ⟨x', hx', rfl⟩
    by_contra hy'
    exact hcon ⟨x', hx', fun h => hy' h.1⟩
  · have h1 : ι x ∈ f' '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [hfC']
      exact mem_image_of_mem ι hx
    obtain ⟨z, hz, hzx⟩ := h1
    obtain ⟨w, hw, ⟨x', hx', hx'w⟩⟩ := exists_norm_lt_one_mem hf' hN
      (z := z) (by rw [hzx]; exact mem_image_of_mem ι hxO)
    exact ⟨x', hx', fun h => h.2 ⟨w, hw, hx'w.symm⟩⟩

/-- **The region between two nested discs around a puncture is a closed annulus.**  In the disc
`f` the region is the closed unit disc minus the image of the open disc under the embedding
`f⁻¹ ∘ f'` of the closed disc into the open disc.  After a homeomorphism of the closed disc that
moves the image of the centre to the origin, the image of the circle is a Jordan curve around a
small round disc about the origin, its inside is the image of the open disc, and the region
between this curve and the unit circle is mapped continuously and injectively onto
`Circle × [0, 1]`; the region is compact. -/
theorem nonempty_homeomorph_nestedRegion (hS : Surface.IsPuncturedSurface ι g s)
    (hf : Topology.IsEmbedding f) (hfV : range f ∩ (range ι)ᶜ = {v})
    (hf' : Topology.IsEmbedding f') (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' c')
    (hfV' : range f' ∩ (range ι)ᶜ = {v}) (hnest : range f' ⊆ f '' {z | ‖(z : ℂ)‖ < 1}) :
    Nonempty (↥(nestedRegion ι f f') ≃ₜ Circle × unitInterval) := by
  classical
  have hmemC : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun ζ =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
  -- the disc of `f'` in the coordinates of `f`
  let ef : ↥(closedBall (0 : ℂ) 1) ≃ₜ range f := hf.toHomeomorph
  have hfef : ∀ y : range f, f (ef.symm y) = y := fun y =>
    congrArg Subtype.val (ef.apply_symm_apply y)
  let θ : ↥(closedBall (0 : ℂ) 1) → ↥(closedBall (0 : ℂ) 1) := fun z =>
    ef.symm ⟨f' z, image_subset_range _ _ (hnest (mem_range_self z))⟩
  have hθc : Continuous θ := ef.symm.continuous.comp (hf'.continuous.subtype_mk _)
  have hfθ : ∀ z, f (θ z) = f' z := fun z => hfef _
  have hθi : Function.Injective θ := fun x y hxy =>
    hf'.injective (by rw [← hfθ x, ← hfθ y, hxy])
  have hθlt : ∀ z, ‖(θ z : ℂ)‖ < 1 := fun z => by
    obtain ⟨y, hy, hyz⟩ := hnest (mem_range_self z)
    have h1 : θ z = y := hf.injective ((hfθ z).trans hyz.symm)
    rw [h1]
    exact hy
  -- a homeomorphism of the closed disc that moves the image of the centre to the origin
  obtain ⟨T, hTfix, hT0⟩ :=
    Jordan.exists_homeomorph_center (hθlt ⟨0, mem_closedBall_self zero_le_one⟩)
  have hSfix : ∀ z, 1 ≤ ‖z‖ → T.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hTfix z hz]
  let φ : ℂ → ℂ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then T (θ ⟨z, hz⟩) else 0
  have hφ : ∀ z : ↥(closedBall (0 : ℂ) 1), φ z = T (θ z) := fun z => dif_pos z.2
  have hφc : ContinuousOn φ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (closedBall (0 : ℂ) 1).domRestrict φ = fun z => T (θ z) := funext fun z => hφ z
    rw [h1]
    exact T.continuous.comp (continuous_subtype_val.comp hθc)
  have hφi : InjOn φ (closedBall 0 1) := by
    intro x hx y hy hxy
    rw [hφ ⟨x, hx⟩, hφ ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (hθi (Subtype.ext (T.injective hxy)))
  have hφlt : ∀ z ∈ closedBall (0 : ℂ) 1, ‖φ z‖ < 1 := fun z hz => by
    rw [hφ ⟨z, hz⟩]
    exact (norm_apply_of_fix hTfix _).2 (hθlt _)
  have hφ0 : φ 0 = 0 := by
    rw [hφ ⟨0, mem_closedBall_self zero_le_one⟩]
    exact hT0
  -- the image of the circle is a Jordan curve around the origin, inside the unit circle
  let J : Circle → ℂ := fun ζ => φ ζ
  have hJc : Continuous J := hφc.comp_continuous continuous_subtype_val hmemC
  have hJi : Function.Injective J := fun x y hxy =>
    Circle.coe_injective (hφi (hmemC x) (hmemC y) hxy)
  have hJr : range J = φ '' sphere 0 1 := by
    rw [← Jordan.range_coe_circle, ← range_comp]
    rfl
  have hin : Jordan.inside (range J) = φ '' ball 0 1 := by
    rw [hJr]
    exact Jordan.inside_image_sphere hφc hφi
  have h0in : (0 : ℂ) ∈ Jordan.inside (range J) := by
    rw [hin]
    exact ⟨0, mem_ball_self one_pos, hφ0⟩
  have hopen : IsOpen (Jordan.inside (range J)) :=
    Jordan.isOpen_inside (isCompact_range hJc).isClosed
  obtain ⟨a, ha, hab⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds h0in)
  have hb : range J ⊆ ball 0 1 := by
    rintro _ ⟨ζ, rfl⟩
    exact mem_ball_zero_iff.2 (hφlt ζ (hmemC ζ))
  obtain ⟨G, hGc, hGi, hGimg, -, -⟩ := Jordan.exists_annulus_map_outer hJc hJi ha hab hb
  -- the annulus between the curve and the unit circle, as a product
  let A : Set ℂ := closedBall 0 1 \ Jordan.inside (range J)
  have hGmem : ∀ z : A, (G z).2 ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 : G z ∈ G '' A := mem_image_of_mem G z.2
    rw [hGimg] at h1
    exact h1.2
  let Gs : A → Circle × unitInterval := fun z => ((G z).1, ⟨(G z).2, hGmem z⟩)
  have hGsc : Continuous Gs := by
    have h1 : Continuous fun z : A => G z := continuousOn_iff_continuous_domRestrict.1 hGc
    exact (continuous_fst.comp h1).prodMk ((continuous_snd.comp h1).subtype_mk _)
  have hGsi : Function.Injective Gs := fun x y hxy => by
    have e1 : (G x).1 = (G y).1 := congrArg (fun p : Circle × unitInterval => p.1) hxy
    have e2 : (G x).2 = (G y).2 := congrArg (fun p : Circle × unitInterval => (p.2 : ℝ)) hxy
    exact Subtype.ext (hGi x.2 y.2 (Prod.ext e1 e2))
  have hGss : Function.Surjective Gs := fun p => by
    have h1 : (p.1, (p.2 : ℝ)) ∈ G '' A := by
      rw [hGimg]
      exact ⟨mem_univ _, p.2.2⟩
    obtain ⟨z, hz, hzp⟩ := h1
    have e1 : (G z).1 = p.1 := congrArg Prod.fst hzp
    have e2 : (G z).2 = p.2 := congrArg Prod.snd hzp
    exact ⟨⟨z, hz⟩, Prod.ext e1 (Subtype.ext e2)⟩
  -- the region in these coordinates
  have hxf : ∀ x : nestedRegion ι f f', ι x ∈ range f := fun x => x.2.1
  have hreg : ∀ x : nestedRegion ι f f', T (ef.symm ⟨ι x, hxf x⟩) ∈ A := fun x => by
    refine ⟨mem_closedBall_zero_iff.2 ((norm_apply_of_fix hTfix _).1
      (mem_closedBall_zero_iff.1 (ef.symm ⟨ι x, hxf x⟩).2)), fun h => ?_⟩
    rw [hin] at h
    obtain ⟨w, hw, hwx⟩ := h
    rw [hφ ⟨w, ball_subset_closedBall hw⟩] at hwx
    have h1 : θ ⟨w, ball_subset_closedBall hw⟩ = ef.symm ⟨ι x, hxf x⟩ :=
      Subtype.ext (T.injective hwx)
    have h2 : f' ⟨w, ball_subset_closedBall hw⟩ = ι x := by
      rw [← hfθ, h1]
      exact hfef _
    exact x.2.2 ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, h2⟩
  let Ψ : nestedRegion ι f f' → Circle × unitInterval := fun x =>
    Gs ⟨T (ef.symm ⟨ι x, hxf x⟩), hreg x⟩
  have hΨc : Continuous Ψ := hGsc.comp ((T.continuous.comp (continuous_subtype_val.comp
    (ef.symm.continuous.comp
      ((hS.2.1.continuous.comp continuous_subtype_val).subtype_mk _)))).subtype_mk _)
  have hΨi : Function.Injective Ψ := fun x y hxy => by
    have h1 : T (ef.symm ⟨ι x, hxf x⟩) = T (ef.symm ⟨ι y, hxf y⟩) :=
      congrArg (fun z : A => (z : ℂ)) (hGsi hxy)
    have h2 : (⟨ι x, hxf x⟩ : range f) = ⟨ι y, hxf y⟩ :=
      ef.symm.injective (Subtype.ext (T.injective h1))
    exact Subtype.ext (hS.2.1.injective (congrArg Subtype.val h2))
  have hΨs : Function.Surjective Ψ := fun p => by
    obtain ⟨w, hw⟩ := hGss p
    have hu : T.symm w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
      ((norm_apply_of_fix hSfix _).1 (mem_closedBall_zero_iff.1 w.2.1))
    have hy1 : f ⟨T.symm w, hu⟩ ∉ f' '' {z | ‖(z : ℂ)‖ < 1} := by
      rintro ⟨w', hw', hww'⟩
      have h1 : θ w' = ⟨T.symm w, hu⟩ := hf.injective ((hfθ w').trans hww')
      refine w.2.2 ?_
      rw [hin]
      refine ⟨w', mem_ball_zero_iff.2 hw', ?_⟩
      rw [hφ w', h1]
      exact T.apply_symm_apply w
    obtain ⟨x, hx⟩ := diff_image_ball_subset_range hfV hfC' hfV' ⟨mem_range_self _, hy1⟩
    have hxR : x ∈ nestedRegion ι f f' := by
      show ι x ∈ range f \ f' '' {z | ‖(z : ℂ)‖ < 1}
      rw [hx]
      exact ⟨mem_range_self _, hy1⟩
    refine ⟨⟨x, hxR⟩, ?_⟩
    rw [← hw]
    have h1 : ef.symm ⟨ι x, hxf ⟨x, hxR⟩⟩ = ⟨T.symm w, hu⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext hx
    have h2 : T (ef.symm ⟨ι x, hxf ⟨x, hxR⟩⟩) = w := by
      rw [h1]
      exact T.apply_symm_apply w
    exact congrArg Gs (Subtype.ext h2)
  have : CompactSpace ↥(nestedRegion ι f f') :=
    isCompact_iff_compactSpace.1 (isCompact_nestedRegion hS hf hfV hf' hfC' hfV')
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hΨi, hΨs⟩) hΨc⟩

end Skein.KCF
