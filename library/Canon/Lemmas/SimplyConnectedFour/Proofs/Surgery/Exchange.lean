import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic

/-!
# Simultaneous exchanges of topological tubes

Open embeddings of `ℝ³ × S¹` in `X` and of `S² × ℝ²` in `M` are exchanged by a map that is a
homeomorphism of the complements of their cores and swaps the meridians by the formula of surgery
on a circle.  A map of `M` collapsing each sphere to a point then gives one of `X`.

## Main definitions

* `TopManifold.SphereSurgery.circles`, `TopManifold.SphereSurgery.spheres`: the unions of cores.
* `TopManifold.SphereSurgery.IsExchange`: simultaneous exchanges.

## Main results

* `TopManifold.SphereSurgery.IsExchange.exists_collapseMap`: the map of `X` induced by a collapse.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (CircleModel SphereModel)
open Manifold.CircleSurgery (circleVector)

noncomputable section

namespace TopManifold.SphereSurgery

variable {ι X M M' : Type*}

/-- The union of the cores of a family of circle tubes. -/
def circles (T : ι → CircleModel → X) : Set X := ⋃ i, T i '' {p | p.1 = 0}

/-- The union of the cores of a family of sphere tubes. -/
def spheres (F : ι → SphereModel → M) : Set M := ⋃ i, F i '' {q | q.2 = 0}

variable [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace M']

/-- The map `h` exchanges the circle tubes `T` in `X` with the sphere tubes `F` in `M`: off the
cores it is a homeomorphism, and it sends `(a, θ)` to `(a / ‖a‖, ‖a‖ θ)`. -/
structure IsExchange (T : ι → CircleModel → X) (F : ι → SphereModel → M) (h : X → M) : Prop where
  circleTube : ∀ i, IsOpenEmbedding (T i)
  sphereTube : ∀ i, IsOpenEmbedding (F i)
  disjoint_circles : Pairwise fun i j =>
    Disjoint (T i '' {p | p.1 = 0}) (T j '' {p | p.1 = 0})
  disjoint_spheres : Pairwise fun i j =>
    Disjoint (F i '' {q | q.2 = 0}) (F j '' {q | q.2 = 0})
  map_nhds : ∀ x ∉ circles T, map h (𝓝 x) = 𝓝 (h x)
  injOn : InjOn h (circles T)ᶜ
  image_eq : h '' (circles T)ᶜ = (spheres F)ᶜ
  map_tube : ∀ i (a : EuclideanSpace ℝ (Fin 3)), a ≠ 0 → ∀ θ : Circle,
    h (T i (a, θ)) = F i (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ)

variable {T : ι → CircleModel → X} {F : ι → SphereModel → M} {h : X → M}

omit [TopologicalSpace X] in
/-- A point of a circle tube lies on its core exactly when its normal coordinate vanishes. -/
theorem mem_core_iff {U : CircleModel → X} (hU : Injective U) {p : CircleModel} :
    U p ∈ U '' {p | p.1 = 0} ↔ p.1 = 0 :=
  hU.mem_set_image

/-- About a compact core an open set holds a uniform tube. -/
theorem exists_radius {E K : Type*} [NormedAddCommGroup E] [TopologicalSpace K] [CompactSpace K]
    {O : Set (E × K)} (hO : IsOpen O) (h0 : ∀ k, ((0 : E), k) ∈ O) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a : E, ‖a‖ ≤ r → ∀ k, (a, k) ∈ O := by
  obtain ⟨u, v, hu, -, hu0, huv, hsub⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : E)))
    (isCompact_univ (X := K)) hO (by rintro ⟨a, k⟩ ⟨rfl, -⟩; exact h0 k)
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds he)] with r hr a ha k
  exact hsub ⟨hball (mem_ball_zero_iff.2 (ha.trans_lt hr)), huv (mem_univ k)⟩

namespace IsExchange

/-- The exchange avoids the spheres. -/
theorem apply_notMem (E : IsExchange T F h) {x : X} (hx : x ∉ circles T) : h x ∉ spheres F :=
  E.image_eq.subset ⟨x, hx, rfl⟩

/-- Every point off the spheres is a value of the exchange off the circles. -/
theorem exists_apply_eq (E : IsExchange T F h) {y : M} (hy : y ∉ spheres F) :
    ∃ x, x ∉ circles T ∧ h x = y :=
  E.image_eq.symm.subset hy

/-- The exchange is continuous off the circles. -/
theorem continuousAt (E : IsExchange T F h) {x : X} (hx : x ∉ circles T) : ContinuousAt h x :=
  (E.map_nhds x hx).le

/-- A homeomorphism of the target carries an exchange to one. -/
theorem trans_homeomorph (E : IsExchange T F h) (φ : M ≃ₜ M') :
    IsExchange T (fun i => φ ∘ F i) (φ ∘ h) := by
  have hs : spheres (fun i => φ ∘ F i) = φ '' spheres F := by
    simp only [spheres, image_iUnion]
    exact iUnion_congr fun i => image_comp φ (F i) _
  refine ⟨E.circleTube, fun i => φ.isOpenEmbedding.comp (E.sphereTube i), E.disjoint_circles,
    fun i j hij => ?_, fun x hx => ?_, φ.injective.comp_injOn E.injOn, ?_, fun i a ha θ => ?_⟩
  · simp only [image_comp]
    exact (E.disjoint_spheres hij).image φ.injective.injOn (subset_univ _) (subset_univ _)
  · rw [← Filter.map_map, E.map_nhds x hx, φ.map_nhds_eq]
    rfl
  · rw [image_comp, E.image_eq, hs, image_compl_eq φ.bijective]
  · exact congrArg φ (E.map_tube i a ha θ)

variable [T2Space X] [T2Space M] [Finite ι]

omit [T2Space M] in
/-- The union of the circles is closed. -/
theorem isClosed_circles (E : IsExchange T F h) : IsClosed (circles T) :=
  isClosed_iUnion_of_finite fun i => by
    have : {p : CircleModel | p.1 = 0} = ({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ univ := by
      ext p; simp
    rw [this]
    exact ((isCompact_singleton.prod isCompact_univ).image (E.circleTube i).continuous).isClosed

omit [T2Space X] in
/-- The union of the spheres is closed. -/
theorem isClosed_spheres (E : IsExchange T F h) : IsClosed (spheres F) :=
  isClosed_iUnion_of_finite fun i => by
    have : {q : SphereModel | q.2 = 0} = univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext q; simp
    rw [this]
    exact ((isCompact_univ.prod isCompact_singleton).image (E.sphereTube i).continuous).isClosed

omit [T2Space M] in
/-- The exchange is an open partial homeomorphism off the cores. -/
theorem exists_openPartialHomeomorph [Nonempty X] (E : IsExchange T F h) :
    ∃ e : OpenPartialHomeomorph X M,
      e.source = (circles T)ᶜ ∧ e.target = (spheres F)ᶜ ∧ ⇑e = h := by
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (E.injOn.toPartialEquiv h _)
    (fun x hx => (E.continuousAt hx).continuousWithinAt) (fun W hW => isOpen_iff_mem_nhds.2 ?_)
    E.isClosed_circles.isOpen_compl, rfl, E.image_eq, rfl⟩
  rintro _ ⟨⟨x, hx⟩, hxW, rfl⟩
  have hV : IsOpen (Subtype.val '' W : Set X) :=
    E.isClosed_circles.isOpen_compl.isOpenMap_subtype_val W hW
  show _ ∈ 𝓝 (h x)
  rw [← E.map_nhds x hx]
  exact mem_of_superset (image_mem_map (hV.mem_nhds ⟨⟨x, hx⟩, hxW, rfl⟩))
    (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩)

omit [T2Space M] in
/-- Close to a circle, and off it, there are no points of any circle. -/
theorem eventually_notMem_circles (E : IsExchange T F h) (i : ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a : EuclideanSpace ℝ (Fin 3), ‖a‖ ≤ r → a ≠ 0 →
      ∀ θ : Circle, T i (a, θ) ∉ circles T := by
  set C := ⋃ j : {j : ι // j ≠ i}, T j.1 '' {p | p.1 = 0}
  have hC : IsClosed C := isClosed_iUnion_of_finite fun j => by
    have : {p : CircleModel | p.1 = 0} = ({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ univ := by
      ext p; simp
    rw [this]
    exact ((isCompact_singleton.prod isCompact_univ).image (E.circleTube j.1).continuous).isClosed
  filter_upwards [exists_radius (hC.isOpen_compl.preimage (E.circleTube i).continuous)
    fun θ hm => by
      obtain ⟨⟨j, hj⟩, hm⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (E.disjoint_circles hj) hm ⟨(0, θ), rfl, rfl⟩] with r hr a ha ha0 θ hm
  obtain ⟨j, hm⟩ := mem_iUnion.1 hm
  by_cases hj : j = i
  · subst hj
    exact ha0 ((mem_core_iff (E.circleTube j).injective).1 hm)
  · exact hr a ha θ (mem_iUnion.2 ⟨⟨j, hj⟩, hm⟩)

omit [T2Space M] in
/-- **The collapse of the other side.**  A map of `M` constant on each sphere induces a continuous
map of `X` constant on each circle with the same value. -/
theorem exists_collapseMap {Q : Type*} [TopologicalSpace Q] (E : IsExchange T F h) (π : M → Q)
    (hπ : Continuous π) (c : ι → Q) (hc : ∀ i, ∀ y ∈ F i '' {q | q.2 = 0}, π y = c i) :
    ∃ p : X → Q, Continuous p ∧ (Surjective π → Surjective p) ∧
      (∀ x ∉ circles T, p x = π (h x)) ∧ ∀ i, ∀ x ∈ T i '' {p | p.1 = 0}, p x = c i := by
  classical
  let p : X → Q := fun x => if hx : x ∈ circles T then c (mem_iUnion.1 hx).choose else π (h x)
  have hoff : ∀ x ∉ circles T, p x = π (h x) := fun x hx => dif_neg hx
  have hon : ∀ i, ∀ x ∈ T i '' {p | p.1 = 0}, p x = c i := fun i x hx => by
    have hx' : x ∈ circles T := mem_iUnion.2 ⟨i, hx⟩
    simp only [p, dif_pos hx']
    refine congrArg c (by_contra fun hne => ?_)
    exact disjoint_left.1 (E.disjoint_circles hne) (mem_iUnion.1 hx').choose_spec hx
  refine ⟨p, continuous_iff_continuousAt.2 fun x => ?_, fun hs y => ?_, hoff, hon⟩
  · by_cases hx : x ∈ circles T
    · obtain ⟨i, ⟨⟨a, θ⟩, ha, rfl⟩⟩ := mem_iUnion.1 hx
      obtain rfl : a = 0 := ha
      rw [← (E.circleTube i).continuousAt_iff]
      intro V hV
      rw [comp_apply, hon i _ ⟨(0, θ), rfl, rfl⟩] at hV
      obtain ⟨V', hV', hV'o, hcV⟩ := mem_nhds_iff.1 hV
      have hO : IsOpen ((fun z : EuclideanSpace ℝ (Fin 2) × _ => F i (z.2, z.1)) ⁻¹' (π ⁻¹' V')) :=
        (hV'o.preimage hπ).preimage ((E.sphereTube i).continuous.comp continuous_swap)
      obtain ⟨r, ⟨hr, hr'⟩, hr0⟩ := ((exists_radius hO fun s => by
        show π (F i (s, 0)) ∈ V'
        rwa [hc i _ ⟨(s, 0), rfl, rfl⟩]).and (E.eventually_notMem_circles i)).and
          self_mem_nhdsWithin |>.exists
      refine mem_map.2 (mem_of_superset (prod_mem_nhds (closedBall_mem_nhds 0 hr0) univ_mem) ?_)
      rintro ⟨a, θ'⟩ ⟨ha, -⟩
      rw [mem_closedBall_zero_iff] at ha
      refine hV' ?_
      show p (T i (a, θ')) ∈ V'
      by_cases ha0 : a = 0
      · rwa [hon i _ ⟨(a, θ'), ha0, rfl⟩]
      · rw [hoff _ (hr' a ha ha0 θ'), E.map_tube i a ha0 θ']
        exact hr _ (by rw [norm_smul, norm_norm, Manifold.CircleSurgery.norm_circleVector, mul_one];
                       exact ha) _
    · exact ((hπ.continuousAt).comp (E.continuousAt hx)).congr
        (eventually_of_mem (E.isClosed_circles.isOpen_compl.mem_nhds hx)
          fun z hz => (hoff z hz).symm)
  · obtain ⟨m, rfl⟩ := hs y
    by_cases hm : m ∈ spheres F
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact ⟨T i (0, 1), (hon i _ ⟨(0, 1), rfl, rfl⟩).trans (hc i m hi).symm⟩
    · obtain ⟨x, hx, rfl⟩ := E.exists_apply_eq hm
      exact ⟨x, hoff x hx⟩

end IsExchange

end TopManifold.SphereSurgery
