/-
Implanting a self-map of a manifold into another manifold along a family of disjoint
parametrisations.
-/
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Implanting a self-map along a family of disjoint parametrisations

Let `q j : N → M` be a family of maps between manifolds which, on an open set `W` of `N`, are
injective local diffeomorphisms with pairwise disjoint images: the `q j` parametrise disjoint
open sets `q j '' W` of `M` by `W`.  A self-map `k` of `N` defines a self-map of `M`: read `k`
through each `q j` on `q j '' W`, and take the identity elsewhere.  If `k` is the identity
outside a subset `C` of `W` such that the union of the sets `q j '' C` is closed in `M`, this map
is as smooth as `k`, it is injective, or a local diffeomorphism, when `k` is, and its range is
the complement of the sets `q j '' W` together with the sets `q j '' (k '' W)`.

Unlike `Manifold.implantOn`, the parameter space `N` is a manifold, there may be several
parametrisations, and `C` need not be compact: the self-map may move a whole end of `W`.

## Main definitions and results

* `Manifold.implantFamily q W k`: the implanted map.
* `Manifold.contMDiff_implantFamily`, `Manifold.injective_implantFamily`,
  `Manifold.isLocalDiffeomorphAt_implantFamily`, `Manifold.range_implantFamily`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

section Defs

variable {M N ι : Type*} [Nonempty N]

open Classical in
/-- The self-map of `M` which on the image of the set `W` under each parametrisation `q j` reads
as the self-map `k` of `N`, `q j z ↦ q j (k z)`, and which is the identity outside these
images. -/
def implantFamily (q : ι → N → M) (W : Set N) (k : N → N) (x : M) : M :=
  if h : ∃ j, x ∈ q j '' W then q h.choose (k (invFunOn (q h.choose) W x)) else x

variable {q : ι → N → M} {W : Set N}

/-- Outside the images of `W` the implanted map is the identity. -/
theorem implantFamily_of_notMem (k : N → N) {x : M} (hx : ∀ j, x ∉ q j '' W) :
    implantFamily q W k x = x :=
  dif_neg fun ⟨j, hj⟩ => hx j hj

/-- At the image of a point of `W` the implanted map is the given map read through the
parametrisation. -/
theorem implantFamily_apply (hinj : ∀ j, InjOn (q j) W)
    (hdisj : Pairwise fun i j => Disjoint (q i '' W) (q j '' W)) (k : N → N) (j : ι) {z : N}
    (hz : z ∈ W) : implantFamily q W k (q j z) = q j (k z) := by
  have h : ∃ j', q j z ∈ q j' '' W := ⟨j, mem_image_of_mem _ hz⟩
  have hc : h.choose = j := by
    by_contra hne
    exact (hdisj hne).le_bot ⟨h.choose_spec, mem_image_of_mem _ hz⟩
  rw [implantFamily, dif_pos h, hc, (hinj j).leftInvOn_invFunOn hz]

/-- The implant of a map which is the identity outside a subset `C` is the identity outside the
images of `C`. -/
theorem implantFamily_of_notMem_image (hinj : ∀ j, InjOn (q j) W)
    (hdisj : Pairwise fun i j => Disjoint (q i '' W) (q j '' W)) {C : Set N} {k : N → N}
    (hk : ∀ z ∉ C, k z = z) {x : M} (hx : ∀ j, x ∉ q j '' C) : implantFamily q W k x = x := by
  by_cases hxW : ∃ j, x ∈ q j '' W
  · obtain ⟨j, z, hz, rfl⟩ := hxW
    rw [implantFamily_apply hinj hdisj k j hz, hk z fun hzC => hx j (mem_image_of_mem _ hzC)]
  · exact implantFamily_of_notMem k fun j hj => hxW ⟨j, hj⟩

/-- The implanted map carries the image of `W` under each parametrisation into itself when the
given map preserves `W`. -/
theorem implantFamily_mem_image (hinj : ∀ j, InjOn (q j) W)
    (hdisj : Pairwise fun i j => Disjoint (q i '' W) (q j '' W)) {k : N → N}
    (hW : MapsTo k W W) {j : ι} {x : M} (hx : x ∈ q j '' W) :
    implantFamily q W k x ∈ q j '' W := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [implantFamily_apply hinj hdisj k j hz]
  exact mem_image_of_mem _ (hW hz)

/-- The implant of a map which is injective on `W` and preserves `W` is injective. -/
theorem injective_implantFamily (hinj : ∀ j, InjOn (q j) W)
    (hdisj : Pairwise fun i j => Disjoint (q i '' W) (q j '' W)) {k : N → N}
    (hk : InjOn k W) (hW : MapsTo k W W) : Injective (implantFamily q W k) := by
  intro x y hxy
  by_cases hx : ∃ j, x ∈ q j '' W
  · obtain ⟨j, hxj⟩ := hx
    have hGx := implantFamily_mem_image hinj hdisj hW hxj
    by_cases hy : ∃ i, y ∈ q i '' W
    · obtain ⟨i, hyi⟩ := hy
      have hGy := implantFamily_mem_image hinj hdisj hW hyi
      have hij : i = j := by
        by_contra hne
        exact (hdisj hne).le_bot ⟨hGy, hxy ▸ hGx⟩
      subst hij
      obtain ⟨z, hz, rfl⟩ := hxj
      obtain ⟨z', hz', rfl⟩ := hyi
      rw [implantFamily_apply hinj hdisj k i hz, implantFamily_apply hinj hdisj k i hz'] at hxy
      rw [hk hz hz' (hinj i (hW hz) (hW hz') hxy)]
    · rw [implantFamily_of_notMem k fun i hi => hy ⟨i, hi⟩] at hxy
      exact absurd ⟨j, hxy ▸ hGx⟩ hy
  · rw [implantFamily_of_notMem k fun j hj => hx ⟨j, hj⟩] at hxy
    by_cases hy : ∃ i, y ∈ q i '' W
    · obtain ⟨i, hyi⟩ := hy
      exact absurd ⟨i, hxy ▸ implantFamily_mem_image hinj hdisj hW hyi⟩ hx
    · rwa [implantFamily_of_notMem k fun i hi => hy ⟨i, hi⟩] at hxy

/-- The range of the implanted map: the complement of the images of `W`, together with the
images of `k '' W`. -/
theorem range_implantFamily (hinj : ∀ j, InjOn (q j) W)
    (hdisj : Pairwise fun i j => Disjoint (q i '' W) (q j '' W)) (k : N → N) :
    range (implantFamily q W k) = (⋃ j, q j '' W)ᶜ ∪ ⋃ j, q j '' (k '' W) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : ∃ j, x ∈ q j '' W
    · obtain ⟨j, z, hz, rfl⟩ := hx
      rw [implantFamily_apply hinj hdisj k j hz]
      exact Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ (mem_image_of_mem _ hz)⟩)
    · rw [implantFamily_of_notMem k fun j hj => hx ⟨j, hj⟩]
      exact Or.inl fun hmem => hx (mem_iUnion.1 hmem)
  · rintro (hy | hy)
    · exact ⟨y, implantFamily_of_notMem k fun j hj => hy (mem_iUnion.2 ⟨j, hj⟩)⟩
    · obtain ⟨j, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion.1 hy
      exact ⟨q j z, implantFamily_apply hinj hdisj k j hz⟩

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ι : Type*} {q : ι → N → M} {W : Set N} {n : WithTop ℕ∞}

/-- The image of an open set of a manifold under a map which is a local diffeomorphism at its
points is open. -/
theorem isOpen_image_of_forall_isLocalDiffeomorphAt {f : N → M} (hW : IsOpen W)
    (hf : ∀ z ∈ W, IsLocalDiffeomorphAt J I n f z) : IsOpen (f '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := hf z hz
  have ho : IsOpen (Φ '' (Φ.source ∩ W)) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hW)
      inter_subset_left
  refine mem_of_superset (ho.mem_nhds ⟨z, ⟨hzΦ, hz⟩, (hΦ hzΦ).symm⟩) ?_
  rintro _ ⟨z', ⟨hz'Φ, hz'⟩, rfl⟩
  exact ⟨z', hz', hΦ hz'Φ⟩

variable [Nonempty N]

/-- Near the image of a point of `W` under the parametrisation `q j` the implanted map is the
given map read through `q j` and its inverse on `W`. -/
theorem implantFamily_eventuallyEq (hW : IsOpen W)
    (hq : ∀ j, ∀ z ∈ W, IsLocalDiffeomorphAt J I n (q j) z) (hinj : ∀ j, InjOn (q j) W)
    (hdisj : Pairwise fun i j => Disjoint (q i '' W) (q j '' W)) (k : N → N) {j : ι} {x : M}
    (hx : x ∈ q j '' W) :
    implantFamily q W k =ᶠ[𝓝 x] fun y => q j (k (invFunOn (q j) W y)) := by
  filter_upwards [(isOpen_image_of_forall_isLocalDiffeomorphAt hW (hq j)).mem_nhds hx] with y hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [implantFamily_apply hinj hdisj k j hz, (hinj j).leftInvOn_invFunOn hz]

/-- The implant of a map which is smooth at the points of `W`, preserves `W` and is the identity
outside a subset `C` of `W` whose images form a closed set, is smooth. -/
theorem contMDiff_implantFamily (hW : IsOpen W)
    (hq : ∀ j, ∀ z ∈ W, IsLocalDiffeomorphAt J I n (q j) z) (hinj : ∀ j, InjOn (q j) W)
    (hdisj : Pairwise fun i j => Disjoint (q i '' W) (q j '' W)) {C : Set N} (hCW : C ⊆ W)
    (hC : IsClosed (⋃ j, q j '' C)) {k : N → N} (hk : ∀ z ∈ W, ContMDiffAt J J n k z)
    (hid : ∀ z ∉ C, k z = z) (hmaps : MapsTo k W W) :
    ContMDiff I I n (implantFamily q W k) := by
  intro x
  by_cases hx : ∃ j, x ∈ q j '' W
  · obtain ⟨j, z, hz, rfl⟩ := hx
    have hz' : invFunOn (q j) W (q j z) = z := (hinj j).leftInvOn_invFunOn hz
    have h1 : ContMDiffAt I J n (invFunOn (q j) W) (q j z) :=
      (isLocalDiffeomorphAt_invFunOn hW (hinj j) hz (hq j z hz)).contMDiffAt
    have h2 : ContMDiffAt I J n (k ∘ invFunOn (q j) W) (q j z) :=
      ContMDiffAt.comp (q j z) (by rw [hz']; exact hk z hz) h1
    have h3 : ContMDiffAt I I n (q j ∘ (k ∘ invFunOn (q j) W)) (q j z) :=
      ContMDiffAt.comp (q j z) (by
        change ContMDiffAt J I n (q j) (k (invFunOn (q j) W (q j z)))
        rw [hz']
        exact (hq j _ (hmaps hz)).contMDiffAt) h2
    exact h3.congr_of_eventuallyEq
      (implantFamily_eventuallyEq hW hq hinj hdisj k (mem_image_of_mem _ hz))
  · have hx' : x ∉ ⋃ j, q j '' C := fun hmem => by
      obtain ⟨j, z, hz, hzx⟩ := mem_iUnion.1 hmem
      exact hx ⟨j, z, hCW hz, hzx⟩
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hx'] with y hy
    exact implantFamily_of_notMem_image hinj hdisj hid fun j hj => hy (mem_iUnion.2 ⟨j, hj⟩)

/-- The implant of a map which is a local diffeomorphism at the points of `W`, preserves `W` and
is the identity outside a subset `C` of `W` whose images form a closed set, is a local
diffeomorphism at every point. -/
theorem isLocalDiffeomorphAt_implantFamily (hW : IsOpen W)
    (hq : ∀ j, ∀ z ∈ W, IsLocalDiffeomorphAt J I n (q j) z) (hinj : ∀ j, InjOn (q j) W)
    (hdisj : Pairwise fun i j => Disjoint (q i '' W) (q j '' W)) {C : Set N} (hCW : C ⊆ W)
    (hC : IsClosed (⋃ j, q j '' C)) {k : N → N}
    (hk : ∀ z ∈ W, IsLocalDiffeomorphAt J J n k z) (hid : ∀ z ∉ C, k z = z)
    (hmaps : MapsTo k W W) (x : M) : IsLocalDiffeomorphAt I I n (implantFamily q W k) x := by
  by_cases hx : ∃ j, x ∈ q j '' W
  · obtain ⟨j, z, hz, rfl⟩ := hx
    have hz' : invFunOn (q j) W (q j z) = z := (hinj j).leftInvOn_invFunOn hz
    have h1 : IsLocalDiffeomorphAt I J n (invFunOn (q j) W) (q j z) :=
      isLocalDiffeomorphAt_invFunOn hW (hinj j) hz (hq j z hz)
    have h2 : IsLocalDiffeomorphAt I J n (k ∘ invFunOn (q j) W) (q j z) :=
      IsLocalDiffeomorphAt.comp J N h1 (g := k) (by rw [hz']; exact hk z hz)
    have h3 : IsLocalDiffeomorphAt I I n (q j ∘ (k ∘ invFunOn (q j) W)) (q j z) :=
      IsLocalDiffeomorphAt.comp I M h2 (g := q j) (by
        change IsLocalDiffeomorphAt J I n (q j) (k (invFunOn (q j) W (q j z)))
        rw [hz']
        exact hq j _ (hmaps hz))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ?_
    exact (implantFamily_eventuallyEq hW hq hinj hdisj k (mem_image_of_mem _ hz)).symm
  · have hx' : x ∉ ⋃ j, q j '' C := fun hmem => by
      obtain ⟨j, z, hz, hzx⟩ := mem_iUnion.1 hmem
      exact hx ⟨j, z, hCW hz, hzx⟩
    have hid' : IsLocalDiffeomorphAt I I n (id : M → M) x :=
      (Diffeomorph.refl I M n).isLocalDiffeomorph x
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hid' ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hx'] with y hy
    exact (implantFamily_of_notMem_image hinj hdisj hid
      fun j hj => hy (mem_iUnion.2 ⟨j, hj⟩)).symm

end Manifold
