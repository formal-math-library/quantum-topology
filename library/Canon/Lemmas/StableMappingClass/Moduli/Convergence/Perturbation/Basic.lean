/-
Curves converging to nodal data, and bounds on functions with simple poles on them.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarFunctions
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Separation.Hausdorff

/-!
# Functions with simple poles on curves near a nodal curve

A family of glued surfaces `Y a` converges along a filter to a glued surface `X` by maps `h a`
when these are nearly holomorphic coordinate changes near every point off the finite set `B` of
special points, injective on compact sets there, and leave out a linked piece between small
circles at each pair of glued points.  Small closed discs round chosen points `p j` off `B` then
carry coordinates of the `Y a`, and a function with simple poles at points `q a j` tending to the
`p j` is bounded, away from them, by its values on the circles of a quarter radius.

## Main definitions

* `StableMappingClass.Moduli.IsCoordinateLimit`, `StableMappingClass.Moduli.IsCurveLimit`.
* `StableMappingClass.Moduli.PoleCoordinates`, `StableMappingClass.Moduli.IsPoleFamily`.

## Main results

* `StableMappingClass.Moduli.PoleCoordinates.eventually_exists_eq_div`,
  `StableMappingClass.Moduli.PoleCoordinates.exists_coordinate_bound`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {κ : Type*} {κ' : α → Type*}
  {ι : Type*} {l : Filter α} {h : ∀ a, X → Y a} {node : κ → X × X}
  {nodeY : ∀ a, κ' a → Y a × Y a} {p : ι → X} {B : Set X}

/-- The coordinates `φ a` of the surfaces `Y a` follow the coordinate `z` of `X` on the disc of
radius `r` round `c`: read in them, `h a` tends uniformly to the identity there, and each disc of
half the radius comes from the disc. -/
structure IsCoordinateLimit (l : Filter α) (h : ∀ a, X → Y a) (z : OpenPartialHomeomorph X ℂ)
    (c : ℂ) (r : ℝ) (φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ) : Prop where
  mem_atlas : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X
  pos : 0 < r
  subset_target : closedBall c r ⊆ z.target
  eventually_chart : ∀ᶠ a in l, φ a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Y a) ∧
    MapsTo (fun w => h a (z.symm w)) (ball c r) (φ a).source ∧
    ball c (r / 2) ⊆ (φ a).target ∧
    (φ a).symm '' ball c (r / 2) ⊆ h a '' (z.symm '' ball c r)
  tendsto : TendstoUniformlyOn (fun a w => φ a (h a (z.symm w))) id l (ball c r)

/-- A coordinate limit restricts to smaller discs. -/
theorem IsCoordinateLimit.mono {z : OpenPartialHomeomorph X ℂ} {c : ℂ} {r r' : ℝ}
    {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ} (hz : IsCoordinateLimit l h z c r φ) (hr : 0 < r')
    (hle : r' ≤ r) : IsCoordinateLimit l h z c r' φ where
  mem_atlas := hz.mem_atlas
  pos := hr
  subset_target := (closedBall_subset_closedBall hle).trans hz.subset_target
  eventually_chart := by
    filter_upwards [hz.eventually_chart,
      Metric.tendstoUniformlyOn_iff.1 hz.tendsto (r' / 2) (by linarith)] with a ha hu
    obtain ⟨hat, hmap, htgt, himg⟩ := ha
    have h2 : ball c (r' / 2) ⊆ ball c (r / 2) := ball_subset_ball (by linarith)
    refine ⟨hat, hmap.mono_left (ball_subset_ball hle), h2.trans htgt, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hvw⟩ := himg (mem_image_of_mem _ (h2 hw))
    refine ⟨z.symm v, mem_image_of_mem _ (mem_ball.2 ?_), hvw⟩
    have h3 := hu v hv
    rw [id, show φ a (h a (z.symm v)) = w by rw [hvw, (φ a).right_inv (htgt (h2 hw))]] at h3
    linarith [dist_triangle v w c, mem_ball.1 hw]
  tendsto := hz.tendsto.mono (ball_subset_ball hle)

/-- The piece `N` of a glued surface links `A₀` to `A₁` and avoids `E`: it is closed, contains
with each glued point its partner, does not fall into two closed such parts, has its frontier in
`A₀ ∪ A₁` and contains both. -/
def IsLinkedPiece {Z κ₀ : Type*} [TopologicalSpace Z] (node₀ : κ₀ → Z × Z) (A₀ A₁ E N : Set Z) :
    Prop :=
  IsClosed N ∧ (∀ k, (node₀ k).1 ∈ N ↔ (node₀ k).2 ∈ N) ∧
    (∀ A ⊆ N, IsClosed A → IsClosed (N \ A) →
      (∀ k, (node₀ k).1 ∈ A ↔ (node₀ k).2 ∈ A) → A = ∅ ∨ A = N) ∧
    (frontier N).Nonempty ∧ frontier N ⊆ A₀ ∪ A₁ ∧ A₀ ⊆ N ∧ A₁ ⊆ N ∧ Disjoint N E

/-- The glued surfaces `Y a` **converge** to the glued surface `X` with finite set `B` of special
points, by the maps `h a`: off `B` these follow coordinates, are injective on compact sets and
miss the glued points, the glued `Y a` are connected, and at every pair of glued points of `X`
fixed small compact sets off `B` are eventually joined by linked pieces avoiding the images of
the compact sets away from the pair. -/
structure IsCurveLimit (l : Filter α) (node : κ → X × X) (nodeY : ∀ a, κ' a → Y a × Y a)
    (h : ∀ a, X → Y a) (B : Set X) : Prop where
  finite_special : B.Finite
  node_mem : ∀ k, (node k).1 ∈ B ∧ (node k).2 ∈ B
  exists_coordinates : ∀ x ∉ B, ∃ (z : OpenPartialHomeomorph X ℂ) (r : ℝ)
    (φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ), x ∈ z.source ∧ IsCoordinateLimit l h z (z x) r φ
  eventually_injOn : ∀ K, IsCompact K → Disjoint K B → ∀ᶠ a in l, InjOn (h a) K ∧
    ∀ k, (nodeY a k).1 ∉ h a '' K ∧ (nodeY a k).2 ∉ h a '' K
  eventually_connected : ∀ᶠ a in l,
    ConnectedSpace (Quot fun x y => ∃ k, nodeY a k = (x, y))
  exists_neck : ∀ k, ∀ V₀ ∈ 𝓝 (node k).1, ∀ V₁ ∈ 𝓝 (node k).2,
    ∃ R₀ R₁ : Set X, IsCompact R₀ ∧ IsCompact R₁ ∧ R₀.Nonempty ∧ R₁.Nonempty ∧
      R₀ ⊆ V₀ \ B ∧ R₁ ⊆ V₁ \ B ∧
      ∀ K, IsCompact K → Disjoint K B → Disjoint K V₀ → Disjoint K V₁ →
        ∀ᶠ a in l, ∃ N, IsLinkedPiece (nodeY a) (h a '' R₀) (h a '' R₁) (h a '' K) N

/-- Near a point off `B`, arbitrarily small coordinate discs. -/
theorem IsCurveLimit.exists_coordinates_subset (H : IsCurveLimit l node nodeY h B) {x : X}
    (hx : x ∉ B) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ (z : OpenPartialHomeomorph X ℂ) (r : ℝ) (φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ),
      x ∈ z.source ∧ IsCoordinateLimit l h z (z x) r φ ∧
      z.symm '' closedBall (z x) r ⊆ W := by
  obtain ⟨z, r, φ, hxz, hz⟩ := H.exists_coordinates x hx
  have h1 : z.symm ⁻¹' W ∈ 𝓝 (z x) :=
    (z.continuousAt_symm (z.map_source hxz)).preimage_mem_nhds (by rwa [z.left_inv hxz])
  obtain ⟨ε, hε, hεW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  exact ⟨z, min r ε, φ, hxz, hz.mono (lt_min hz.pos hε) (min_le_left _ _),
    image_subset_iff.2 ((closedBall_subset_closedBall (min_le_right _ _)).trans hεW)⟩

/-- The points `q a j` of the surfaces `Y a` tend to the points `p j`: eventually they are images
of points in any neighbourhood of these. -/
def IsPoleFamily (l : Filter α) (h : ∀ a, X → Y a) (p : ι → X) (q : ∀ a, ι → Y a) : Prop :=
  ∀ j, ∀ V ∈ 𝓝 (p j), ∀ᶠ a in l, q a j ∈ h a '' V

omit [ChartedSpace ℂ X] [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] in
/-- Images of points tending to the points tend to them. -/
theorem isPoleFamily_of_tendsto {p' : α → ι → X}
    (hp' : ∀ j, Tendsto (fun a => p' a j) l (𝓝 (p j))) :
    IsPoleFamily l h p fun a j => h a (p' a j) :=
  fun j _ hV => ((hp' j).eventually hV).mono fun _ ha => mem_image_of_mem _ ha

omit [ChartedSpace ℂ X] [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] in
/-- The images of the points themselves tend to them. -/
theorem isPoleFamily_comp : IsPoleFamily l h p fun a => h a ∘ p :=
  isPoleFamily_of_tendsto fun _ => tendsto_const_nhds

/-- Coordinates on disjoint closed discs round the points `p j`, off `B`, followed by coordinates
of the surfaces `Y a`. -/
structure PoleCoordinates (l : Filter α) (h : ∀ a, X → Y a) (p : ι → X) (B : Set X) where
  /-- The coordinate at each point. -/
  chart : ι → OpenPartialHomeomorph X ℂ
  /-- The radius of each disc. -/
  radius : ι → ℝ
  /-- The following coordinates. -/
  coord : ι → ∀ a, OpenPartialHomeomorph (Y a) ℂ
  mem_source : ∀ j, p j ∈ (chart j).source
  isLimit : ∀ j, IsCoordinateLimit l h (chart j) (chart j (p j)) (radius j) (coord j)
  disjoint_special : ∀ j,
    Disjoint ((chart j).symm '' closedBall (chart j (p j)) (radius j)) B
  pairwise_disjoint : Pairwise fun i j =>
    Disjoint ((chart i).symm '' closedBall (chart i (p i)) (radius i))
      ((chart j).symm '' closedBall (chart j (p j)) (radius j))

/-- Distinct points off `B` have pole coordinates. -/
theorem IsCurveLimit.nonempty_poleCoordinates [T2Space X] [Finite ι]
    (H : IsCurveLimit l node nodeY h B) (hp : Function.Injective p) (hpB : ∀ j, p j ∉ B) :
    Nonempty (PoleCoordinates l h p B) := by
  obtain ⟨U, hU, hdisj⟩ := ((finite_range p).union H.finite_special).t2_separation
  choose z r φ hz hlim hsub using fun j =>
    H.exists_coordinates_subset (hpB j) ((hU (p j)).2.mem_nhds (hU (p j)).1)
  refine ⟨⟨z, r, φ, hz, hlim, fun j => ?_, fun i j hij => ?_⟩⟩
  · refine Set.disjoint_left.2 fun y hy hyB => ?_
    exact Set.disjoint_left.1 (hdisj (Or.inl (mem_range_self j)) (Or.inr hyB)
      fun he => hpB j (he ▸ hyB)) (hsub j hy) (hU y).1
  · exact (hdisj (Or.inl (mem_range_self i)) (Or.inl (mem_range_self j)) (hp.ne hij)).mono
      (hsub i) (hsub j)

namespace PoleCoordinates

variable (P : PoleCoordinates l h p B)

/-- The centre of a disc in its coordinate. -/
def centre (j : ι) : ℂ :=
  P.chart j (p j)

/-- The closed disc round a pole. -/
def disc (j : ι) : Set X :=
  (P.chart j).symm '' closedBall (P.centre j) (P.radius j)

/-- The pole of the `a`-th surface in its coordinate. -/
def pole (q : ∀ a, ι → Y a) (j : ι) (a : α) : ℂ :=
  P.coord j a (q a j)

/-- A function on `Y a` is bounded by `M` on the circles of a quarter radius. -/
def IsBoundedOnCircles (a : α) (F : Y a → ℂ) (M : ℝ) : Prop :=
  ∀ j, ∀ w ∈ sphere (P.centre j) (P.radius j / 4), ‖F ((P.coord j a).symm w)‖ ≤ M

/-- The centre of a disc is the point. -/
theorem mem_disc (j : ι) : p j ∈ P.disc j :=
  ⟨P.centre j, mem_closedBall_self (P.isLimit j).pos.le, (P.chart j).left_inv (P.mem_source j)⟩

/-- The discs are compact. -/
theorem isCompact_disc (j : ι) : IsCompact (P.disc j) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((P.chart j).continuousOn_symm.mono (P.isLimit j).subset_target)

include P in
/-- The points avoid the special points. -/
theorem notMem_special (j : ι) : p j ∉ B :=
  fun hj => Set.disjoint_left.1 (P.disjoint_special j) (P.mem_disc j) hj

variable {q : ∀ a, ι → Y a}

/-- The poles in their coordinates tend to the centres. -/
theorem tendsto_pole (hq : IsPoleFamily l h p q) (j : ι) :
    Tendsto (fun a => P.pole q j a) l (𝓝 (P.centre j)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hr := (P.isLimit j).pos
  filter_upwards [hq j _ (((P.chart j).isOpen_image_symm_of_subset_target isOpen_ball
      ((ball_subset_ball (min_le_right (ε / 2) _)).trans
        (ball_subset_closedBall.trans (P.isLimit j).subset_target))).mem_nhds
      ⟨P.centre j, mem_ball_self (lt_min (by linarith) hr),
        (P.chart j).left_inv (P.mem_source j)⟩),
    Metric.tendstoUniformlyOn_iff.1 (P.isLimit j).tendsto (ε / 2) (by linarith)] with a ha hu
  obtain ⟨_, ⟨v, hv, rfl⟩, hvq⟩ := ha
  have h1 := hu v (ball_subset_ball (min_le_right _ _) hv)
  rw [id, hvq, dist_comm] at h1
  have h2 : dist v (P.centre j) < ε / 2 := lt_of_lt_of_le hv (min_le_left _ _)
  have h3 : dist (P.pole q j a) v < ε / 2 := h1
  linarith [dist_triangle (P.pole q j a) v (P.centre j)]

/-- Eventually every pole comes from the disc of its point of any given radius. -/
theorem eventually_mem_image [Finite ι] (hq : IsPoleFamily l h p q) {η : ι → ℝ}
    (hη : ∀ j, 0 < η j) :
    ∀ᶠ a in l, ∀ j, ∃ v ∈ ball (P.centre j) (min (η j) (P.radius j)),
      h a ((P.chart j).symm v) = q a j := by
  refine eventually_all.2 fun j => ?_
  have hr := (P.isLimit j).pos
  refine (hq j _ (((P.chart j).isOpen_image_symm_of_subset_target isOpen_ball
      ((ball_subset_ball (min_le_right _ _)).trans
        (ball_subset_closedBall.trans (P.isLimit j).subset_target))).mem_nhds
      ⟨P.centre j, mem_ball_self (lt_min (hη j) hr),
        (P.chart j).left_inv (P.mem_source j)⟩)).mono fun a ⟨_, ⟨v, hv, rfl⟩, hvq⟩ =>
          ⟨v, hv, hvq⟩

variable [Finite ι]

/-- The discs together form a compact set off `B`. -/
theorem isCompact_iUnion_disc :
    IsCompact (⋃ j, P.disc j) ∧ Disjoint (⋃ j, P.disc j) B :=
  ⟨isCompact_iUnion P.isCompact_disc, Set.disjoint_iUnion_left.2 P.disjoint_special⟩

/-- Eventually the coordinate at a pole sends it within an eighth of the radius of the centre,
and meets no other pole and no glued point on the disc of half the radius. -/
theorem eventually_pole (H : IsCurveLimit l node nodeY h B) (hq : IsPoleFamily l h p q) :
    ∀ᶠ a in l, ∀ j, P.coord j a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Y a) ∧
      ball (P.centre j) (P.radius j / 2) ⊆ (P.coord j a).target ∧
      q a j ∈ (P.coord j a).source ∧
      P.pole q j a ∈ ball (P.centre j) (P.radius j / 8) ∧
      ∀ w ∈ ball (P.centre j) (P.radius j / 2),
        (∀ i, (P.coord j a).symm w = q a i → i = j ∧ w = P.pole q j a) ∧
        ∀ k, (P.coord j a).symm w ≠ (nodeY a k).1 ∧ (P.coord j a).symm w ≠ (nodeY a k).2 := by
  obtain ⟨hK, hKB⟩ := P.isCompact_iUnion_disc
  refine eventually_all.2 fun j => ?_
  filter_upwards [(P.isLimit j).eventually_chart, H.eventually_injOn _ hK hKB,
    P.eventually_mem_image hq (η := P.radius) (fun i => (P.isLimit i).pos),
    (P.tendsto_pole hq j).eventually (ball_mem_nhds _
      (show 0 < P.radius j / 8 by linarith [(P.isLimit j).pos]))] with a ha hinj hq' hb
  obtain ⟨hat, hmap, htgt, himg⟩ := ha
  obtain ⟨vj, hvj, hvjq⟩ := hq' j
  refine ⟨hat, htgt, hvjq ▸ hmap (ball_subset_ball (min_le_right _ _) hvj), hb, fun w hw => ?_⟩
  obtain ⟨x, ⟨v, hv, hvx⟩, hxw⟩ := himg (mem_image_of_mem _ hw)
  have hxd : x ∈ P.disc j := ⟨v, ball_subset_closedBall hv, hvx⟩
  refine ⟨fun i hi => ?_, fun k => ⟨fun he => (hinj.2 k).1 ⟨x, mem_iUnion.2 ⟨j, hxd⟩,
    hxw.trans he⟩, fun he => (hinj.2 k).2 ⟨x, mem_iUnion.2 ⟨j, hxd⟩, hxw.trans he⟩⟩⟩
  obtain ⟨vi, hvi, hviq⟩ := hq' i
  have hid : (P.chart i).symm vi ∈ P.disc i :=
    mem_image_of_mem _ (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hvi))
  have hxi : x = (P.chart i).symm vi := hinj.1 (mem_iUnion.2 ⟨j, hxd⟩) (mem_iUnion.2 ⟨i, hid⟩)
    (hxw.trans (hi.trans hviq.symm))
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (P.pairwise_disjoint hne) hid (hxi ▸ hxd)
  subst hij
  exact ⟨rfl, by rw [pole, ← hi, (P.coord i a).right_inv (htgt hw)]⟩

variable [∀ a, CompactSpace (Y a)] [∀ a, T2Space (Y a)]
  [∀ a, IsManifold 𝓘(ℂ) ω (Y a)] [Nonempty ι]

/-- Eventually a function with simple poles at the tending points is bounded off the open
discs of a quarter radius by its bound on their circles. -/
theorem eventually_norm_le_outside (H : IsCurveLimit l node nodeY h B)
    (hq : IsPoleFamily l h p q) : ∀ᶠ a in l, ∀ F ∈ polarFunctions (nodeY a) (q a), ∀ M,
      P.IsBoundedOnCircles a F M → ∀ y,
        (∀ j, y ∉ (P.coord j a).symm '' ball (P.centre j) (P.radius j / 4)) → ‖F y‖ ≤ M := by
  filter_upwards [P.eventually_pole H hq, H.eventually_connected] with a ha hconn F hF M hM y hy
  let O : Set (Y a) := ⋃ j, (P.coord j a).symm '' ball (P.centre j) (P.radius j / 4)
  have h4 : ∀ j, closedBall (P.centre j) (P.radius j / 4) ⊆
      ball (P.centre j) (P.radius j / 2) := fun j =>
    closedBall_subset_ball (by linarith [(P.isLimit j).pos])
  have h4' := fun j => ball_subset_closedBall.trans (h4 j)
  have hO : IsOpen O := isOpen_iUnion fun j =>
    (P.coord j a).isOpen_image_symm_of_subset_target isOpen_ball ((h4' j).trans (ha j).2.1)
  have hpO : ∀ i, q a i ∈ O := fun i => by
    refine mem_iUnion.2 ⟨i, P.pole q i a, ?_, (P.coord i a).left_inv (ha i).2.2.1⟩
    exact ball_subset_ball (by linarith [(P.isLimit i).pos]) (ha i).2.2.2.1
  have hS : Oᶜ ⊆ (range (q a))ᶜ := by
    rintro x hx ⟨i, rfl⟩
    exact hx (hpO i)
  refine norm_le_of_glued hconn hO.isClosed_compl (fun he => ?_) (fun k => ?_)
    (hF.1.mono (interior_subset.trans hS)) (hF.1.continuousOn.mono hS) hF.2.2.2 (fun x hx => ?_)
    y (by simpa [O] using hy)
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact (he.symm.subset (mem_univ _) : q a i ∈ Oᶜ) (hpO i)
  · constructor <;> rintro hk <;> obtain ⟨j, w, hw, hwk⟩ := mem_iUnion.1 hk
    · exact (((ha j).2.2.2.2 w (h4' j hw)).2 k).1 hwk
    · exact (((ha j).2.2.2.2 w (h4' j hw)).2 k).2 hwk
  · rw [frontier_compl, hO.frontier_eq] at hx
    have hcl : closure O ⊆
        ⋃ j, (P.coord j a).symm '' closedBall (P.centre j) (P.radius j / 4) :=
      closure_minimal (iUnion_mono fun j => image_mono ball_subset_closedBall)
        (isCompact_iUnion fun j => (isCompact_closedBall _ _).image_of_continuousOn
          ((P.coord j a).continuousOn_symm.mono ((h4 j).trans (ha j).2.1))).isClosed
    obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 (hcl hx.1)
    refine hM j w ((mem_closedBall.1 hw).eq_or_lt.resolve_right fun hlt => ?_)
    exact hx.2 (mem_iUnion.2 ⟨j, w, mem_ball.2 hlt, rfl⟩)

omit [∀ a, CompactSpace (Y a)] [∀ a, T2Space (Y a)] [Nonempty ι] in
/-- Eventually, near each pole, a function with simple poles is a holomorphic function over the
coordinate, bounded on the disc of a quarter radius by the radius times the bound on the
circles. -/
theorem eventually_exists_eq_div (H : IsCurveLimit l node nodeY h B)
    (hq : IsPoleFamily l h p q) : ∀ᶠ a in l, ∀ F ∈ polarFunctions (nodeY a) (q a), ∀ M,
      P.IsBoundedOnCircles a F M → ∀ j, ∃ G : ℂ → ℂ,
        DifferentiableOn ℂ G (ball (P.centre j) (P.radius j / 2)) ∧
        (∀ w ∈ ball (P.centre j) (P.radius j / 2), w ≠ P.pole q j a →
          F ((P.coord j a).symm w) = G w / (w - P.pole q j a)) ∧
        ∀ w ∈ closedBall (P.centre j) (P.radius j / 4), ‖G w‖ ≤ P.radius j * M := by
  filter_upwards [P.eventually_pole H hq] with a ha F hF M hM j
  have hpos := (P.isLimit j).pos
  set c := P.centre j with hc
  set r := P.radius j with hr
  obtain ⟨G, hGd, hG⟩ := polarFunctions.exists_eq_div hF (j := j) (ha j).1 (ha j).2.2.1
    (U := ball c (r / 2)) isOpen_ball
    (ball_subset_ball (by linarith) (ha j).2.2.2.1) (ha j).2.1
    (fun w hw hne hwp => by
      obtain ⟨i, hi⟩ := hwp
      exact hne (((ha j).2.2.2.2 w hw).1 i hi.symm).2)
  refine ⟨G, hGd, hG, fun w hw => ?_⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c (r / 4)) isBounded_ball
    (DifferentiableOn.diffContOnCl
      (hGd.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith)))))
    (fun v hv => ?_) (by rwa [closure_ball c (by linarith : r / 4 ≠ 0)])
  have hv' := frontier_ball_subset_sphere hv
  have hb : dist (P.pole q j a) c < r / 8 := (ha j).2.2.2.1
  have hvc : dist v c = r / 4 := hv'
  have hne : v ≠ P.pole q j a := fun he => by
    rw [he] at hvc
    linarith
  have h1 : F ((P.coord j a).symm v) = G v / (v - P.pole q j a) :=
    hG v (mem_ball.2 (by linarith)) hne
  rw [eq_div_iff (sub_ne_zero.2 hne)] at h1
  rw [← h1, norm_mul]
  have h2 : ‖v - P.pole q j a‖ ≤ r := by
    rw [← dist_eq_norm]
    linarith [dist_triangle v c (P.pole q j a), dist_comm c (P.pole q j a)]
  calc ‖F ((P.coord j a).symm v)‖ * ‖v - P.pole q j a‖ ≤ M * r :=
        mul_le_mul (hM j v hv') h2 (norm_nonneg _) ((norm_nonneg _).trans (hM j v hv'))
    _ = r * M := mul_comm _ _

omit [Finite ι] [∀ a, CompactSpace (Y a)] [∀ a, T2Space (Y a)]
  [∀ a, IsManifold 𝓘(ℂ) ω (Y a)] in
/-- A bound on the circles is nonnegative. -/
theorem nonneg_of_isBoundedOnCircles {a : α} {F : Y a → ℂ} {M : ℝ}
    (hM : P.IsBoundedOnCircles a F M) : 0 ≤ M := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := P.centre j)).2
    (show 0 ≤ P.radius j / 4 by linarith [(P.isLimit j).pos])
  exact (norm_nonneg _).trans (hM j w hw)

/-- **Uniform bounds off the poles.**  Round a point off `B` and off the poles there is a
coordinate disc, avoiding both, on whose followers functions with simple poles at the tending
points are bounded by a fixed multiple of their bound on the circles. -/
theorem exists_coordinate_bound [T2Space X] (H : IsCurveLimit l node nodeY h B)
    (hq : IsPoleFamily l h p q) {x : X}
    (hx : x ∉ B ∪ range p) :
    ∃ (z : OpenPartialHomeomorph X ℂ) (r C : ℝ) (φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ),
      x ∈ z.source ∧ IsCoordinateLimit l h z (z x) r φ ∧
      Disjoint (z.symm '' closedBall (z x) r) (B ∪ range p) ∧
      ∀ᶠ a in l, ∀ w ∈ ball (z x) (r / 2), (φ a).symm w ∉ range (q a) ∧
        ∀ F ∈ polarFunctions (nodeY a) (q a), ∀ M, P.IsBoundedOnCircles a F M →
          ‖F ((φ a).symm w)‖ ≤ C * M := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨U, hU, hdisj⟩ :=
    (((H.finite_special.union (finite_range p))).insert x).t2_separation
  obtain ⟨z, r, φ, hxz, hz, hsub⟩ :=
    H.exists_coordinates_subset (fun h => hx (Or.inl h)) ((hU x).2.mem_nhds (hU x).1)
  have hoff : Disjoint (z.symm '' closedBall (z x) r) (B ∪ range p) :=
    Set.disjoint_left.2 fun y hy hy' =>
      Set.disjoint_left.1 (hdisj (mem_insert _ _) (mem_insert_of_mem _ hy')
        fun he => hx (he ▸ hy')) (hsub hy) (hU y).1
  have hη : ∀ j, ∃ η > 0, η ≤ P.radius j ∧
      Disjoint (z.symm '' closedBall (z x) r)
        ((P.chart j).symm '' closedBall (P.centre j) η) := by
    intro j
    have hj := P.mem_source j
    obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((P.chart j).continuousAt_symm ((P.chart j).map_source hj)).preimage_mem_nhds
        (by rw [(P.chart j).left_inv hj]; exact (hU (p j)).2.mem_nhds (hU (p j)).1))
    refine ⟨min ε (P.radius j), lt_min hε (P.isLimit j).pos, min_le_right _ _, ?_⟩
    exact (hdisj (mem_insert _ _) (mem_insert_of_mem _ (Or.inr (mem_range_self j)))
      fun he => hx (Or.inr ⟨j, he.symm⟩)).mono hsub
      (image_subset_iff.2 ((closedBall_subset_closedBall (min_le_left _ _)).trans hεU))
  choose η hη hηr hηd using hη
  refine ⟨z, r, 1 + ∑ j, 2 * P.radius j / η j, φ, hxz, hz, hoff, ?_⟩
  have hK : IsCompact ((⋃ j, P.disc j) ∪ z.symm '' closedBall (z x) r) :=
    P.isCompact_iUnion_disc.1.union ((isCompact_closedBall _ _).image_of_continuousOn
      (z.continuousOn_symm.mono hz.subset_target))
  have hKB : Disjoint ((⋃ j, P.disc j) ∪ z.symm '' closedBall (z x) r) B :=
    P.isCompact_iUnion_disc.2.union_left (hoff.mono_right subset_union_left)
  have hu : ∀ᶠ a in l, ∀ j, ∀ v ∈ ball (P.centre j) (P.radius j),
      dist v (P.coord j a (h a ((P.chart j).symm v))) < η j / 4 :=
    eventually_all.2 fun j =>
      Metric.tendstoUniformlyOn_iff.1 (P.isLimit j).tendsto _ (by linarith [hη j])
  filter_upwards [hz.eventually_chart, H.eventually_injOn _ hK hKB, P.eventually_pole H hq,
    P.eventually_norm_le_outside H hq, P.eventually_exists_eq_div H hq, hu,
    P.eventually_mem_image hq hη,
    eventually_all.2 fun j => (P.tendsto_pole hq j).eventually
      (ball_mem_nhds _ (show 0 < η j / 4 by linarith [hη j])),
    eventually_all.2 fun j => (P.isLimit j).eventually_chart]
    with a ha hinj hpole hout hdiv hu hq' hb' hc
  intro w hw
  obtain ⟨x', ⟨v, hv, hvx⟩, hxw⟩ := ha.2.2.2 (mem_image_of_mem _ hw)
  have hx' : x' ∈ z.symm '' closedBall (z x) r := ⟨v, ball_subset_closedBall hv, hvx⟩
  refine ⟨?_, fun F hF M hM => ?_⟩
  · rintro ⟨i, hi⟩
    obtain ⟨vi, hvi, hviq⟩ := hq' i
    have hxi : x' = (P.chart i).symm vi := hinj.1 (Or.inr hx') (Or.inl (mem_iUnion.2
        ⟨i, mem_image_of_mem _ (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hvi))⟩))
      (hxw.trans (hi.symm.trans hviq.symm))
    exact Set.disjoint_left.1 (hηd i) hx' (hxi ▸ mem_image_of_mem _
      (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hvi)))
  have hM0 := P.nonneg_of_isBoundedOnCircles hM
  have hterm : ∀ i, 0 ≤ 2 * P.radius i / η i := fun i =>
    div_nonneg (by linarith [(P.isLimit i).pos]) (hη i).le
  by_cases hcase : ∀ j, (φ a).symm w ∉
      (P.coord j a).symm '' ball (P.centre j) (P.radius j / 4)
  · refine (hout F hF M hM _ hcase).trans (le_mul_of_one_le_left hM0 ?_)
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hterm i]
  obtain ⟨j, u, hu4, huw⟩ := (not_forall_not.1 hcase)
  have hpos := (P.isLimit j).pos
  have hu2 : u ∈ ball (P.centre j) (P.radius j / 2) := ball_subset_ball (by linarith) hu4
  obtain ⟨x'', ⟨v', hv', hvx'⟩, hxu⟩ := (hc j).2.2.2 (mem_image_of_mem _ hu2)
  obtain rfl : x' = x'' := hinj.1 (Or.inr hx')
    (Or.inl (mem_iUnion.2 ⟨j, v', ball_subset_closedBall hv', hvx'⟩))
    (hxw.trans (huw.symm.trans hxu.symm))
  have hfar : η j < dist v' (P.centre j) := not_le.1 fun hle =>
    Set.disjoint_left.1 (hηd j) hx' ⟨v', hle, hvx'⟩
  have hclose : dist v' u < η j / 4 := by
    have h1 := hu j v' hv'
    rwa [hvx', hxu, (P.coord j a).right_inv ((hpole j).2.1 hu2)] at h1
  have hb : dist (P.pole q j a) (P.centre j) < η j / 4 := hb' j
  have hub : η j / 2 ≤ ‖u - P.pole q j a‖ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle4 v' u (P.pole q j a) (P.centre j)]
  obtain ⟨G, -, hG, hGM⟩ := hdiv F hF M hM j
  have hne : u ≠ P.pole q j a := fun he => by
    rw [he, sub_self, norm_zero] at hub
    linarith [hη j]
  calc ‖F ((φ a).symm w)‖ = ‖G u‖ / ‖u - P.pole q j a‖ := by
        rw [← huw, hG u hu2 hne, norm_div]
    _ ≤ P.radius j * M / (η j / 2) :=
        div_le_div₀ (mul_nonneg hpos.le hM0) (hGM u (ball_subset_closedBall hu4))
          (by linarith [hη j]) hub
    _ = 2 * P.radius j / η j * M := by field_simp
    _ ≤ (1 + ∑ i, 2 * P.radius i / η i) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM0
        linarith [Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ j)]

end PoleCoordinates

end StableMappingClass.Moduli
