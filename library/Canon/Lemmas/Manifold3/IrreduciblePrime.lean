/-
Irreducible 3-manifolds are prime.
-/
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Lemmas.Topology.BallGluing
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Irreducible 3-manifolds are prime

If an irreducible 3-manifold `P` is a connected sum of connected 3-manifolds `M` and `N`, then `M`
or `N` is homeomorphic to the 3-sphere.  The connected sum enters through its topological content
only: `P` is covered by a copy of `M` minus a point and a copy of `N` minus a point, which overlap
in a punctured coordinate ball, and the two punctured balls are matched by the inversion in the
unit sphere.

The sphere along which the sum is formed has a collar, so it bounds a ball in `P`.  The sphere
cuts `P` into two connected open sides, the images of `M` and of `N` minus the closed balls of
their charts; the open ball is connected, and open and closed in the complement of the sphere, so
it is one of the two sides.  Pulled back to that summand, the ball is the complement of the open
ball of the chart; the summand is therefore a union of two closed balls that meet in their
boundary spheres, hence a sphere.

## Main results

* `Manifold3.isPreconnected_compl_image_closedBall`: in a connected Hausdorff space the complement
  of a closed coordinate ball of dimension at least two is connected.
* `Manifold3.exists_isEmbedding_range_eq_compl_image_ball_of_sum`: the topological statement, for
  spaces glued from two punctured spaces by the inversion in the unit sphere.
* `Manifold3.nonempty_homeomorph_sphere_of_isEmbedding_closedBall`: a Hausdorff space that is the
  union of two embedded closed 3-balls meeting in their boundary spheres is a 3-sphere.
* `Manifold3.nonempty_homeomorph_sphere_of_sum`: irreducible 3-manifolds are prime.

Irreducibility is written out in terms of Mathlib alone: every bicollared 2-sphere, the image of
`S² × {0}` under an open embedding `c : S² × ℝ → P`, is the image of the unit sphere under an
embedding of the closed unit ball of `ℝ³` which carries the open unit ball onto an open set.
-/

open Set Metric Topology

namespace Manifold3

section LocalHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A local homeomorphism on a set maps the open subsets of that set to open sets. -/
theorem isOpen_image_of_isLocalHomeomorphOn {j : X → Y} {s : Set X} (hj : IsLocalHomeomorphOn j s)
    {U : Set X} (hU : IsOpen U) (hUs : U ⊆ s) : IsOpen (j '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← hj.map_nhds_eq (hUs hx)]
  exact Filter.image_mem_map (hU.mem_nhds hx)

/-- A local homeomorphism on an open set that is injective there restricts to an open embedding
of that set. -/
theorem isOpenEmbedding_restrict_of_isLocalHomeomorphOn {j : X → Y} {s : Set X}
    (hj : IsLocalHomeomorphOn j s) (hinj : InjOn j s) (hs : IsOpen s) :
    IsOpenEmbedding (s.domRestrict j) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1 hj.continuousOn) hinj.injective fun V hV => ?_
  have : s.domRestrict j '' V = j '' (Subtype.val '' V) := by
    rw [image_image]
    rfl
  rw [this]
  refine isOpen_image_of_isLocalHomeomorphOn hj (hs.isOpenMap_subtype_val V hV) ?_
  rintro _ ⟨x, -, rfl⟩
  exact x.2

end LocalHomeomorph

section ComplBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M]

/-- In a connected Hausdorff space, the complement of a closed coordinate ball is connected: if
`i` is an open embedding of a normed space of dimension at least two, the complement of the image
of the closed unit ball is preconnected. -/
theorem isPreconnected_compl_image_closedBall [PreconnectedSpace M] (hE : 1 < Module.rank ℝ E)
    {i : E → M} (hi : IsOpenEmbedding i) : IsPreconnected (i '' closedBall 0 1)ᶜ := by
  have hXo : IsOpen (i '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall 0 1).image hi.continuous).isClosed.isOpen_compl
  have hW : IsPreconnected (i '' {x : E | 1 < ‖x‖}) :=
    (RoundSphere.isPreconnected_exteriorBall hE).image _ hi.continuous.continuousOn
  have hWX : i '' {x : E | 1 < ‖x‖} ⊆ (i '' closedBall 0 1)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    rw [hi.injective hyx, mem_closedBall_zero_iff] at hy
    exact absurd hx (not_lt.2 hy)
  have hXW : ∀ z, i z ∈ (i '' closedBall 0 1)ᶜ → i z ∈ i '' {x : E | 1 < ‖x‖} := by
    intro z hz
    refine ⟨z, ?_, rfl⟩
    by_contra hlt
    exact hz ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 hlt), rfl⟩
  -- if the exterior of the ball lies in `u`, then so does the whole complement
  have key : ∀ u v : Set M, IsOpen u → IsOpen v → (i '' closedBall 0 1)ᶜ ⊆ u ∪ v →
      (i '' closedBall 0 1)ᶜ ∩ (u ∩ v) = ∅ → i '' {x : E | 1 < ‖x‖} ⊆ u →
      (i '' closedBall 0 1)ᶜ ⊆ u := by
    intro u v hu hv huv hdisj hWu x hx
    by_contra hxu
    have hpre := isPreconnected_univ (α := M)
    rw [isPreconnected_iff_subset_of_disjoint] at hpre
    have h1 : univ ⊆
        ((u ∩ (i '' closedBall 0 1)ᶜ) ∪ range i) ∪ (v ∩ (i '' closedBall 0 1)ᶜ) := by
      intro m _
      by_cases hm : m ∈ (i '' closedBall 0 1)ᶜ
      · rcases huv hm with h' | h'
        · exact Or.inl (Or.inl ⟨h', hm⟩)
        · exact Or.inr ⟨h', hm⟩
      · rw [notMem_compl_iff] at hm
        exact Or.inl (Or.inr (image_subset_range _ _ hm))
    have h2 : univ ∩
        (((u ∩ (i '' closedBall 0 1)ᶜ) ∪ range i) ∩ (v ∩ (i '' closedBall 0 1)ᶜ)) = ∅ := by
      rw [univ_inter, ← subset_empty_iff, ← hdisj]
      rintro m ⟨⟨hmu, hmX⟩ | ⟨z, rfl⟩, hmv, hmX'⟩
      · exact ⟨hmX, hmu, hmv⟩
      · exact ⟨hmX', hWu (hXW z hmX'), hmv⟩
    rcases hpre _ _ ((hu.inter hXo).union hi.isOpen_range) (hv.inter hXo) h1 h2 with h | h
    · rcases h (mem_univ x) with h' | ⟨z, rfl⟩
      · exact hxu h'.1
      · exact hxu (hWu (hXW z hx))
    · exact (h (mem_univ (i 0))).2 ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hdisj
  have hW' := hW
  rw [isPreconnected_iff_subset_of_disjoint] at hW'
  rcases hW' u v hu hv (hWX.trans huv) (by
      rw [← subset_empty_iff, ← hdisj]
      exact inter_subset_inter_left _ hWX) with h | h
  · exact Or.inl (key u v hu hv huv hdisj h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

end ComplBall

section PullBack

variable {E : Type*} [NormedAddCommGroup E]
  {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]

/-- Pulling a ball back along a gluing map.  Let `j : M → P` be an injective local homeomorphism
away from the centre `i 0` of a chart `i : E → M`, and let `f` be an embedded closed ball in `P`
whose image is the image under `j` of the complement of the open unit ball of the chart, its
boundary sphere being the image of the unit sphere.  Then the complement in `M` of the open unit
ball of the chart is an embedded closed ball, with boundary sphere the unit sphere of the
chart. -/
theorem exists_isEmbedding_range_eq_compl_image_ball [T1Space M] {i : E → M} {j : M → P}
    (hi : Function.Injective i) (hj : IsLocalHomeomorphOn j {i 0}ᶜ) (hj' : InjOn j {i 0}ᶜ)
    {f : closedBall (0 : E) 1 → P} (hf : IsEmbedding f)
    (hrange : range f = j '' (i '' ball 0 1)ᶜ)
    (hS : f '' {x | ‖(x : E)‖ = 1} = j '' (i '' sphere 0 1)) :
    ∃ φ : closedBall (0 : E) 1 → M, IsEmbedding φ ∧ range φ = (i '' ball 0 1)ᶜ ∧
      φ '' {x | ‖(x : E)‖ = 1} = i '' sphere 0 1 := by
  have hopen : IsOpen ({i 0}ᶜ : Set M) := isOpen_compl_singleton
  have hemb := isOpenEmbedding_restrict_of_isLocalHomeomorphOn hj hj' hopen
  let e := hemb.isEmbedding.toHomeomorph
  have hsub : (i '' ball 0 1)ᶜ ⊆ ({i 0}ᶜ : Set M) := fun m hm hm0 =>
    hm ⟨0, mem_ball_self one_pos, hm0.symm⟩
  have hsph : i '' sphere 0 1 ⊆ ({i 0}ᶜ : Set M) := by
    rintro _ ⟨u, hu, rfl⟩ h0
    rw [hi h0] at hu
    simp at hu
  have hmem : ∀ y, f y ∈ range (({i 0}ᶜ : Set M).domRestrict j) := by
    intro y
    have : f y ∈ j '' (i '' ball 0 1)ᶜ := hrange ▸ mem_range_self y
    obtain ⟨m, hm, hmy⟩ := this
    exact ⟨⟨m, hsub hm⟩, hmy⟩
  let φ : closedBall (0 : E) 1 → M := fun y => (e.symm ⟨f y, hmem y⟩ : M)
  have hφj : ∀ y, j (φ y) = f y := by
    intro y
    have h1 : (e (e.symm ⟨f y, hmem y⟩) : P) = f y := by rw [e.apply_symm_apply]
    exact h1
  have hφ0 : ∀ y, φ y ∈ ({i 0}ᶜ : Set M) := fun y => (e.symm ⟨f y, hmem y⟩).2
  have hφ : IsEmbedding φ :=
    IsEmbedding.subtypeVal.comp (e.symm.isEmbedding.comp (hf.codRestrict _ hmem))
  refine ⟨φ, hφ, ?_, ?_⟩
  · ext m
    constructor
    · rintro ⟨y, rfl⟩
      have : f y ∈ j '' (i '' ball 0 1)ᶜ := hrange ▸ mem_range_self y
      obtain ⟨m, hm, hmy⟩ := this
      have : m = φ y := hj' (hsub hm) (hφ0 y) (by rw [hmy, hφj])
      rwa [← this]
    · intro hm
      have : j m ∈ range f := hrange ▸ mem_image_of_mem j hm
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hj' (hφ0 y) (hsub hm) (by rw [hφj, hy])⟩
  · ext m
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : f y ∈ j '' (i '' sphere 0 1) := hS ▸ mem_image_of_mem f hy
      obtain ⟨m, hm, hmy⟩ := this
      have : m = φ y := hj' (hsph hm) (hφ0 y) (by rw [hmy, hφj])
      rwa [← this]
    · intro hm
      have : j m ∈ f '' {x | ‖(x : E)‖ = 1} := hS ▸ mem_image_of_mem j hm
      obtain ⟨y, hy, hym⟩ := this
      exact ⟨y, hy, hj' (hφ0 y) (hsph hm) (by rw [hφj, hym])⟩

end PullBack

section Sum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The norm of the inversion in the unit sphere. -/
theorem norm_inversion_zero_one (x : E) :
    ‖EuclideanGeometry.inversion (0 : E) 1 x‖ = 1 / ‖x‖ := by
  have := EuclideanGeometry.dist_inversion_center (0 : E) x 1
  rwa [dist_zero_right, dist_zero_right, one_pow] at this

/-- The inversion in the unit sphere maps nonzero vectors to nonzero vectors. -/
theorem inversion_zero_one_ne_zero {x : E} (hx : x ≠ 0) :
    EuclideanGeometry.inversion (0 : E) 1 x ≠ 0 := by
  simpa [EuclideanGeometry.inversion_eq_center'] using hx

/-- **A sphere that bounds a ball in a sum cuts off a ball from a summand.**  Let `P` be glued
from `M` minus the centre of a chart `i₁ : E → M` and `N` minus the centre of a chart
`i₂ : E → N` by the inversion in the unit sphere, `M` and `N` being connected Hausdorff spaces
and `E` of dimension at least two.  If the image in `P` of the unit sphere of the chart is the
boundary sphere of an embedded closed ball with open interior, then the complement of the open
unit ball of the chart is an embedded closed ball in `M`, or the same holds in `N`. -/
theorem exists_isEmbedding_range_eq_compl_image_ball_of_sum [ProperSpace E] [T2Space M]
    [T2Space N] [T2Space P] [PreconnectedSpace M] [PreconnectedSpace N] (hE : 1 < Module.rank ℝ E)
    {i₁ : E → M} {i₂ : E → N} {j₁ : M → P} {j₂ : N → P}
    (hi₁ : IsOpenEmbedding i₁) (hi₂ : IsOpenEmbedding i₂)
    (hj₁ : IsLocalHomeomorphOn j₁ {i₁ 0}ᶜ) (hj₁' : InjOn j₁ {i₁ 0}ᶜ)
    (hj₂ : IsLocalHomeomorphOn j₂ {i₂ 0}ᶜ) (hj₂' : InjOn j₂ {i₂ 0}ᶜ)
    (hcover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ)
    (hinter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ))
    (hglue : ∀ x : E, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x)))
    {f : closedBall (0 : E) 1 → P} (hf : IsEmbedding f)
    (ho : IsOpen (f '' {x | ‖(x : E)‖ < 1}))
    (hS : f '' {x | ‖(x : E)‖ = 1} = j₁ '' (i₁ '' sphere 0 1)) :
    (∃ φ : closedBall (0 : E) 1 → M, IsEmbedding φ ∧ range φ = (i₁ '' ball 0 1)ᶜ ∧
        φ '' {x | ‖(x : E)‖ = 1} = i₁ '' sphere 0 1) ∨
    (∃ φ : closedBall (0 : E) 1 → N, IsEmbedding φ ∧ range φ = (i₂ '' ball 0 1)ᶜ ∧
        φ '' {x | ‖(x : E)‖ = 1} = i₂ '' sphere 0 1) := by
  -- notation and first facts
  have hne₁ : ∀ x : E, x ≠ 0 → i₁ x ∈ ({i₁ 0}ᶜ : Set M) := fun x hx h0 =>
    hx (hi₁.injective h0)
  have hne₂ : ∀ x : E, x ≠ 0 → i₂ x ∈ ({i₂ 0}ᶜ : Set N) := fun x hx h0 =>
    hx (hi₂.injective h0)
  have hsub₁ : (i₁ '' closedBall 0 1)ᶜ ⊆ ({i₁ 0}ᶜ : Set M) := fun m hm hm0 =>
    hm ⟨0, mem_closedBall_self zero_le_one, hm0.symm⟩
  have hsub₂ : (i₂ '' closedBall 0 1)ᶜ ⊆ ({i₂ 0}ᶜ : Set N) := fun m hm hm0 =>
    hm ⟨0, mem_closedBall_self zero_le_one, hm0.symm⟩
  have hsph0 : ∀ u : E, u ∈ sphere (0 : E) 1 → u ≠ 0 := by
    rintro u hu rfl
    simp at hu
  have hsph : ∀ u ∈ sphere (0 : E) 1, j₁ (i₁ u) = j₂ (i₂ u) := by
    intro u hu
    have := hglue u (hsph0 u hu)
    rwa [EuclideanGeometry.inversion_of_mem_sphere hu] at this
  have hS₂ : j₁ '' (i₁ '' sphere 0 1) = j₂ '' (i₂ '' sphere 0 1) := by
    rw [image_image, image_image]
    exact image_congr hsph
  -- the two open sides
  have hA₁o : IsOpen (j₁ '' (i₁ '' closedBall 0 1)ᶜ) :=
    isOpen_image_of_isLocalHomeomorphOn hj₁
      ((isCompact_closedBall 0 1).image hi₁.continuous).isClosed.isOpen_compl hsub₁
  have hA₂o : IsOpen (j₂ '' (i₂ '' closedBall 0 1)ᶜ) :=
    isOpen_image_of_isLocalHomeomorphOn hj₂
      ((isCompact_closedBall 0 1).image hi₂.continuous).isClosed.isOpen_compl hsub₂
  have hA₁p : IsPreconnected (j₁ '' (i₁ '' closedBall 0 1)ᶜ) :=
    (isPreconnected_compl_image_closedBall hE hi₁).image _ (hj₁.continuousOn.mono hsub₁)
  have hA₂p : IsPreconnected (j₂ '' (i₂ '' closedBall 0 1)ᶜ) :=
    (isPreconnected_compl_image_closedBall hE hi₂).image _ (hj₂.continuousOn.mono hsub₂)
  -- the sides miss the sphere
  have hA₁S : Disjoint (j₁ '' (i₁ '' closedBall 0 1)ᶜ) (j₁ '' (i₁ '' sphere 0 1)) := by
    rw [disjoint_left]
    rintro _ ⟨m, hm, rfl⟩ ⟨_, ⟨u, hu, rfl⟩, hum⟩
    have : i₁ u = m := hj₁' (hne₁ u (hsph0 u hu)) (hsub₁ hm) hum
    exact hm ⟨u, sphere_subset_closedBall hu, this⟩
  have hA₂S : Disjoint (j₂ '' (i₂ '' closedBall 0 1)ᶜ) (j₁ '' (i₁ '' sphere 0 1)) := by
    rw [hS₂, disjoint_left]
    rintro _ ⟨m, hm, rfl⟩ ⟨_, ⟨u, hu, rfl⟩, hum⟩
    have : i₂ u = m := hj₂' (hne₂ u (hsph0 u hu)) (hsub₂ hm) hum
    exact hm ⟨u, sphere_subset_closedBall hu, this⟩
  -- the sides are disjoint
  have hA₁A₂ :
      Disjoint (j₁ '' (i₁ '' closedBall 0 1)ᶜ) (j₂ '' (i₂ '' closedBall 0 1)ᶜ) := by
    rw [disjoint_left]
    rintro _ ⟨m, hm, rfl⟩ ⟨n, hn, hnm⟩
    have hp : j₁ m ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ :=
      ⟨⟨m, hsub₁ hm, rfl⟩, ⟨n, hsub₂ hn, hnm⟩⟩
    rw [hinter] at hp
    obtain ⟨_, ⟨x, hx, rfl⟩, hxm⟩ := hp
    have hxm' : i₁ x = m := hj₁' (hne₁ x hx) (hsub₁ hm) hxm
    have hnx : n = i₂ (EuclideanGeometry.inversion 0 1 x) :=
      hj₂' (hsub₂ hn) (hne₂ _ (inversion_zero_one_ne_zero hx))
        (by rw [hnm, ← hxm, hglue x hx])
    have hx1 : 1 < ‖x‖ := by
      by_contra hle
      exact hm ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 hle), hxm'⟩
    refine hn ⟨_, mem_closedBall_zero_iff.2 ?_, hnx.symm⟩
    rw [norm_inversion_zero_one]
    exact (div_le_one (by linarith)).2 hx1.le
  -- the sides and the sphere cover
  have hcov : ∀ p : P, p ∈ j₁ '' (i₁ '' closedBall 0 1)ᶜ ∨
      p ∈ j₂ '' (i₂ '' closedBall 0 1)ᶜ ∨ p ∈ j₁ '' (i₁ '' sphere 0 1) := by
    intro p
    have hp : p ∈ j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ := hcover ▸ mem_univ p
    rcases hp with ⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩
    · by_cases hmD : m ∈ i₁ '' closedBall 0 1
      · obtain ⟨x, hx, rfl⟩ := hmD
        have hx0 : x ≠ 0 := fun h0 => hm (by rw [h0]; rfl)
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hx) with hlt | heq
        · refine Or.inr (Or.inl
            ⟨i₂ (EuclideanGeometry.inversion 0 1 x), ?_, (hglue x hx0).symm⟩)
          rintro ⟨y, hy, hyx⟩
          rw [hi₂.injective hyx, mem_closedBall_zero_iff, norm_inversion_zero_one,
            div_le_one (norm_pos_iff.2 hx0)] at hy
          linarith
        · exact Or.inr (Or.inr ⟨i₁ x, ⟨x, mem_sphere_zero_iff_norm.2 heq, rfl⟩, rfl⟩)
      · exact Or.inl ⟨m, hmD, rfl⟩
    · by_cases hnD : n ∈ i₂ '' closedBall 0 1
      · obtain ⟨y, hy, rfl⟩ := hnD
        have hy0 : y ≠ 0 := fun h0 => hn (by rw [h0]; rfl)
        have hxy : j₁ (i₁ (EuclideanGeometry.inversion 0 1 y)) = j₂ (i₂ y) := by
          rw [hglue _ (inversion_zero_one_ne_zero hy0),
            EuclideanGeometry.inversion_inversion _ one_ne_zero]
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hy) with hlt | heq
        · refine Or.inl ⟨i₁ (EuclideanGeometry.inversion 0 1 y), ?_, hxy⟩
          rintro ⟨z, hz, hzy⟩
          rw [hi₁.injective hzy, mem_closedBall_zero_iff, norm_inversion_zero_one,
            div_le_one (norm_pos_iff.2 hy0)] at hz
          linarith
        · refine Or.inr (Or.inr ⟨i₁ y, ⟨y, mem_sphere_zero_iff_norm.2 heq, rfl⟩, ?_⟩)
          exact hsph y (mem_sphere_zero_iff_norm.2 heq)
      · exact Or.inr (Or.inl ⟨n, hnD, rfl⟩)
  -- the closed sides
  have hR₁ : j₁ '' (i₁ '' ball 0 1)ᶜ =
      j₁ '' (i₁ '' closedBall 0 1)ᶜ ∪ j₁ '' (i₁ '' sphere 0 1) := by
    rw [← image_union]
    congr 1
    ext m
    constructor
    · intro hm
      by_cases hmD : m ∈ i₁ '' closedBall 0 1
      · obtain ⟨x, hx, rfl⟩ := hmD
        refine Or.inr ⟨x, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
        refine le_antisymm (mem_closedBall_zero_iff.1 hx) (not_lt.1 fun hlt => ?_)
        exact hm ⟨x, mem_ball_zero_iff.2 hlt, rfl⟩
      · exact Or.inl hmD
    · rintro (hm | ⟨u, hu, rfl⟩)
      · exact fun ⟨x, hx, hxm⟩ => hm ⟨x, ball_subset_closedBall hx, hxm⟩
      · rintro ⟨x, hx, hxu⟩
        rw [hi₁.injective hxu, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hu] at hx
        exact lt_irrefl _ hx
  have hR₂ : j₂ '' (i₂ '' ball 0 1)ᶜ =
      j₂ '' (i₂ '' closedBall 0 1)ᶜ ∪ j₂ '' (i₂ '' sphere 0 1) := by
    rw [← image_union]
    congr 1
    ext m
    constructor
    · intro hm
      by_cases hmD : m ∈ i₂ '' closedBall 0 1
      · obtain ⟨x, hx, rfl⟩ := hmD
        refine Or.inr ⟨x, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
        refine le_antisymm (mem_closedBall_zero_iff.1 hx) (not_lt.1 fun hlt => ?_)
        exact hm ⟨x, mem_ball_zero_iff.2 hlt, rfl⟩
      · exact Or.inl hmD
    · rintro (hm | ⟨u, hu, rfl⟩)
      · exact fun ⟨x, hx, hxm⟩ => hm ⟨x, ball_subset_closedBall hx, hxm⟩
      · rintro ⟨x, hx, hxu⟩
        rw [hi₂.injective hxu, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hu] at hx
        exact lt_irrefl _ hx
  -- the open ball of `f` is one of the two sides
  have hOp : IsPreconnected (f '' {x | ‖(x : E)‖ < 1}) :=
    (RoundSphere.isPreconnected_setOf_norm_lt_one E).image f hf.continuous.continuousOn
  have hOS : Disjoint (f '' {x | ‖(x : E)‖ < 1}) (j₁ '' (i₁ '' sphere 0 1)) := by
    rw [← hS, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [hf.injective hxy] at hy
    exact absurd hy (ne_of_lt hx)
  have hOsub : f '' {x | ‖(x : E)‖ < 1} ⊆
      j₁ '' (i₁ '' closedBall 0 1)ᶜ ∪ j₂ '' (i₂ '' closedBall 0 1)ᶜ := by
    intro p hp
    rcases hcov p with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (disjoint_left.1 hOS hp)
  have hrange : range f = f '' {x | ‖(x : E)‖ < 1} ∪ f '' {x | ‖(x : E)‖ = 1} := by
    rw [← image_union, ← image_univ]
    congr 1
    ext x
    simp only [mem_univ, mem_union, true_iff]
    exact lt_or_eq_of_le (mem_closedBall_zero_iff.1 x.2)
  let z : closedBall (0 : E) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hz : f z ∈ f '' {x | ‖(x : E)‖ < 1} := ⟨z, by simp [z], rfl⟩
  rcases hOp.subset_or_subset hA₁o hA₂o hA₁A₂ hOsub with h | h
  · left
    rcases subset_image_or_disjoint_range hf ho hA₁p (hS ▸ hA₁S) with h' | h'
    · refine exists_isEmbedding_range_eq_compl_image_ball hi₁.injective hj₁ hj₁' hf ?_ hS
      rw [hrange, hR₁, hS, subset_antisymm h h']
    · exact absurd (mem_range_self z) (disjoint_left.1 h' (h hz))
  · right
    rcases subset_image_or_disjoint_range hf ho hA₂p (hS ▸ hA₂S) with h' | h'
    · refine exists_isEmbedding_range_eq_compl_image_ball hi₂.injective hj₂ hj₂' hf ?_
        (hS.trans hS₂)
      rw [hrange, hR₂, hS, hS₂, subset_antisymm h h']
    · exact absurd (mem_range_self z) (disjoint_left.1 h' (h hz))

end Sum

section Prime

/-- A Hausdorff space that is the union of two embedded closed 3-balls meeting exactly in their
boundary spheres is homeomorphic to the 3-sphere. -/
theorem nonempty_homeomorph_sphere_of_isEmbedding_closedBall {X : Type*} [TopologicalSpace X]
    [T2Space X] {φ ψ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hφ : IsEmbedding φ)
    (hψ : IsEmbedding ψ) (hcover : range φ ∪ range ψ = univ)
    (h₁ : ∀ y, φ y ∈ range ψ ↔ ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1)
    (h₂ : ∀ y, ψ y ∈ range φ ↔ ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 := by simp
  have hv : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ))‖ = 1 := by simp
  have ha₁ : ∀ x : range φ, (x : X) ∈ range ψ ↔
      ‖(hφ.toHomeomorph.symm x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rintro ⟨_, y, rfl⟩
    rw [hφ.toHomeomorph_symm_apply]
    exact h₁ y
  have ha₂ : ∀ x : range ψ, (x : X) ∈ range φ ↔
      ‖(hψ.toHomeomorph.symm x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rintro ⟨_, y, rfl⟩
    rw [hψ.toHomeomorph_symm_apply]
    exact h₂ y
  obtain ⟨G, -, -⟩ := exists_homeomorph_sphere_of_ballGluing hd _ hv hcover
    hφ.toHomeomorph.symm ha₁ hψ.toHomeomorph.symm ha₂
  exact ⟨G⟩

/-- A Hausdorff space in which the complement of an open coordinate ball is an embedded closed
3-ball, with the sphere of the chart as its boundary sphere, is homeomorphic to the 3-sphere. -/
theorem nonempty_homeomorph_sphere_of_compl_image_ball {X : Type*} [TopologicalSpace X]
    [T2Space X] {i : EuclideanSpace ℝ (Fin 3) → X} (hi : IsOpenEmbedding i)
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hφ : IsEmbedding φ)
    (hφr : range φ = (i '' ball 0 1)ᶜ)
    (hφS : φ '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = i '' sphere 0 1) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hψ : IsEmbedding fun y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => i y :=
    hi.isEmbedding.comp IsEmbedding.subtypeVal
  refine nonempty_homeomorph_sphere_of_isEmbedding_closedBall hφ hψ ?_ (fun y => ?_)
    fun y => ?_
  · refine eq_univ_of_forall fun m => ?_
    by_cases hm : m ∈ i '' ball 0 1
    · obtain ⟨x, hx, rfl⟩ := hm
      exact Or.inr ⟨⟨x, ball_subset_closedBall hx⟩, rfl⟩
    · exact Or.inl (hφr ▸ hm)
  · constructor
    · rintro ⟨x, hx⟩
      have hx : i x = φ y := hx
      have hx' : i x ∈ (i '' ball 0 1)ᶜ := by
        rw [← hφr, hx]
        exact mem_range_self y
      have hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 x.2)
          (not_lt.1 fun hlt => hx' ⟨x, mem_ball_zero_iff.2 hlt, rfl⟩)
      have : φ y ∈ φ '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
        rw [hφS, ← hx]
        exact ⟨x, mem_sphere_zero_iff_norm.2 hx1, rfl⟩
      obtain ⟨y', hy', hyy'⟩ := this
      rwa [hφ.injective hyy'] at hy'
    · intro hy
      have : φ y ∈ i '' sphere 0 1 := hφS ▸ mem_image_of_mem φ hy
      obtain ⟨x, hx, hxy⟩ := this
      exact ⟨⟨x, sphere_subset_closedBall hx⟩, hxy⟩
  · rw [hφr]
    constructor
    · intro hy
      exact le_antisymm (mem_closedBall_zero_iff.1 y.2)
        (not_lt.1 fun hlt => hy ⟨y, mem_ball_zero_iff.2 hlt, rfl⟩)
    · rintro hy ⟨x, hx, hxy⟩
      rw [hi.injective hxy, mem_ball_zero_iff, hy] at hx
      exact lt_irrefl _ hx

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- **Irreducible 3-manifolds are prime.**  Let the Hausdorff space `P`, in which every bicollared
2-sphere bounds a ball, be glued from two connected Hausdorff spaces `M` and `N` as a connected
sum is: `i₁` and `i₂` are open embeddings of `ℝ³` in `M` and `N`, the maps `j₁` and `j₂` are
injective local homeomorphisms away from the centres `i₁ 0` and `i₂ 0`, their images cover `P` and
meet in the image of the punctured ball of `i₁`, where they are matched by the inversion in the
unit sphere.  Then `M` or `N` is homeomorphic to the 3-sphere: the sphere along which the sum is
formed bounds a ball, and that ball is one of the two summands with its open ball removed; gluing
the ball back gives a sphere. -/
theorem nonempty_homeomorph_sphere_of_sum [T2Space M] [T2Space N] [T2Space P]
    [PreconnectedSpace M] [PreconnectedSpace N]
    (hP : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → P, IsOpenEmbedding c →
      ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → P, IsEmbedding f ∧
        IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
          f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0))
    {i₁ : EuclideanSpace ℝ (Fin 3) → M} {i₂ : EuclideanSpace ℝ (Fin 3) → N} {j₁ : M → P}
    {j₂ : N → P} (hi₁ : IsOpenEmbedding i₁) (hi₂ : IsOpenEmbedding i₂)
    (hj₁ : IsLocalHomeomorphOn j₁ {i₁ 0}ᶜ) (h7 : InjOn j₁ {i₁ 0}ᶜ)
    (hj₂ : IsLocalHomeomorphOn j₂ {i₂ 0}ᶜ) (h9 : InjOn j₂ {i₂ 0}ᶜ)
    (h12 : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ)
    (h13 : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ))
    (h14 : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      Nonempty (N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have h2 : Function.Injective i₁ := hi₁.injective
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  -- the sphere of the sum has a collar
  obtain ⟨r, hr, hrexp, hrange⟩ := RoundSphere.exists_isOpenEmbedding_radial
    (EuclideanSpace ℝ (Fin 3))
  have hr0 : ∀ q, i₁ (r q) ∈ ({i₁ 0}ᶜ : Set M) := by
    intro q h0
    have : r q ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := hrange ▸ mem_range_self q
    exact this (h2 h0)
  have hc : IsOpenEmbedding fun q => j₁ (i₁ (r q)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ fun V hV => ?_
    · exact hj₁.continuousOn.comp_continuous (hi₁.continuous.comp hr.continuous) hr0
    · intro q q' hqq'
      exact hr.injective (h2 (h7 (hr0 q) (hr0 q') hqq'))
    · have : (fun q => j₁ (i₁ (r q))) '' V = j₁ '' (i₁ '' (r '' V)) := by
        rw [image_image, image_image]
      rw [this]
      refine isOpen_image_of_isLocalHomeomorphOn hj₁
        (hi₁.isOpenMap _ (hr.isOpenMap _ hV)) ?_
      rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
      exact hr0 q
  obtain ⟨f, hf, ho, hS⟩ := hP _ hc
  have hS' : f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} =
      j₁ '' (i₁ '' sphere 0 1) := by
    rw [hS, image_image]
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x, x.2, ?_⟩
      simp [hrexp]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx⟩, ?_⟩
      simp [hrexp]
  rcases exists_isEmbedding_range_eq_compl_image_ball_of_sum hE hi₁ hi₂ hj₁ h7 hj₂ h9 h12 h13
    h14 hf ho hS' with h | h
  · obtain ⟨φ, hφ, hφr, hφS⟩ := h
    exact Or.inl (nonempty_homeomorph_sphere_of_compl_image_ball hi₁ hφ hφr hφS)
  · obtain ⟨φ, hφ, hφr, hφS⟩ := h
    exact Or.inr (nonempty_homeomorph_sphere_of_compl_image_ball hi₂ hφ hφr hφS)

end Prime

end Manifold3
