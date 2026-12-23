/-
Pushing a surface across the region of a returning piece.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Innermost
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Region
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.FromCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceClosure
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.OfPosition

/-!
# Pushing across the region of a returning piece

Let two compact two-sided π₁-injective surfaces of a side with irreducible interior cross in
π₁-injective circles, the first having any number of components, and let every vertex of its tree
have two neighbours.  A piece of the second off the first with its paths between rim points
homotopic into the first is a side of a filled pinch, whose push loses common circles, unless
the piece carries the group of a component of the first surface that it does not meet.  For
tori no piece does so, its group being cyclic.

## Main results

* `NormalSurfaces.TorusPosition.exists_loops_into_piece_of_swallowed`
* `NormalSurfaces.TorusPosition.exists_filling_of_returning`
-/

noncomputable section

open Set Function Topology Filter Canon
open scoped Manifold ContDiff Topology.Homotopy unitInterval

namespace NormalSurfaces.TorusPosition

/-- The rim of a piece is joined within the region to its open part. -/
theorem exists_joinedIn_open_of_rim {M : Type} [TopologicalSpace M] {S T E : Set M}
    (C : SideCrossing S T E) (hT : IsClosed T) {y₀ : M} {W : Set M}
    (hrim : ∀ p ∈ C.rim (pathComponentIn (T \ S) y₀), ∃ G ∈ 𝓝 p, ∃ ε : ℝ,
      0 < ε ∧ ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ ((p : M) ∈ E → 0 < s ∧ 0 < t) ∧
      ∀ q : SideCrossingDomain S T E, q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
        (C.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2))
    {z₁ : M} (hz₁ : z₁ ∈ closure (pathComponentIn (T \ S) y₀) ∩ S) :
    ∃ u ∈ W \ (S ∪ closure (pathComponentIn (T \ S) y₀)), JoinedIn W z₁ u := by
  have hKT : closure (pathComponentIn (T \ S) y₀) ⊆ T :=
    hT.closure_subset_iff.2 fun y hy => (pathComponentIn_subset hy).1
  let p : ↥(S ∩ T) := ⟨z₁, hz₁.2, hKT hz₁.1⟩
  obtain ⟨G, hG, ε, hε, sa, sb, hsa, hsb, hE, hq⟩ := hrim p hz₁.1
  obtain ⟨c, hc, hcε⟩ : ∃ c : ℝ, 0 < c ∧ c * (|sa| + |sb|) < min ε 1 := by
    have h0 : 0 < |sa| + |sb| := add_pos (abs_pos.2 hsa) (abs_pos.2 hsb)
    refine ⟨min ε 1 / 2 / (|sa| + |sb|), by positivity, ?_⟩
    rw [div_mul_cancel₀ _ h0.ne']
    exact half_lt_self (lt_min hε one_pos)
  have hb : ∀ t : I, |c * (t : ℝ) * sa| < min ε 1 ∧ |c * (t : ℝ) * sb| < min ε 1 := fun t => by
    have h1 := mul_nonneg (mul_nonneg hc.le (abs_nonneg sa)) (sub_nonneg.2 t.2.2)
    have h2 := mul_nonneg (mul_nonneg hc.le (abs_nonneg sb)) (sub_nonneg.2 t.2.2)
    have h3 := mul_nonneg hc.le (abs_nonneg sa)
    have h4 := mul_nonneg hc.le (abs_nonneg sb)
    constructor <;>
      rw [abs_mul, abs_of_nonneg (mul_nonneg hc.le t.2.1)] <;> nlinarith
  have hdom : ∀ t : I, |c * (t : ℝ) * sa| < 1 ∧ |c * (t : ℝ) * sb| < 1 ∧
      ((p : M) ∈ E → 0 ≤ c * (t : ℝ) * sa + c * (t : ℝ) * sb) := fun t =>
    ⟨(hb t).1.trans_le (min_le_right _ _), (hb t).2.trans_le (min_le_right _ _), fun h => by
      nlinarith [mul_nonneg (mul_nonneg hc.le t.2.1) (hE h).1.le,
        mul_nonneg (mul_nonneg hc.le t.2.1) (hE h).2.le]⟩
  let cz : C(I, M) := ⟨fun t => C.tube ⟨(p, c * (t : ℝ) * sa, c * (t : ℝ) * sb), hdom t⟩,
    C.isOpenEmbedding_tube.continuous.comp ((continuous_const.prodMk
      ((by fun_prop : Continuous fun t : I => c * (t : ℝ) * sa).prodMk
        (by fun_prop : Continuous fun t : I => c * (t : ℝ) * sb))).subtype_mk _)⟩
  have hczW : ∀ t, cz t ∈ W := fun t => (hq ⟨(p, c * (t : ℝ) * sa, c * (t : ℝ) * sb), hdom t⟩
      (mem_of_mem_nhds hG) ((hb t).1.trans_le (min_le_left _ _))
      ((hb t).2.trans_le (min_le_left _ _))).2
    ⟨by nlinarith [mul_nonneg (mul_nonneg hc.le t.2.1) (mul_self_nonneg sa)],
      by nlinarith [mul_nonneg (mul_nonneg hc.le t.2.1) (mul_self_nonneg sb)]⟩
  have hz0 : cz 0 = z₁ := by
    refine (congrArg C.tube ?_).trans (C.tube_zero p)
    exact Subtype.ext (Prod.ext rfl (Prod.ext (by simp) (by simp)))
  refine ⟨cz 1, ?_, ⟨⟨cz, hz0, rfl⟩, hczW⟩⟩
  have hz1 : cz 1 ∈ W \ (S ∪ closure (pathComponentIn (T \ S) y₀)) := by
    have h1 : ∀ x : ℝ, x ≠ 0 → c * ((1 : I) : ℝ) * x ≠ 0 := fun x hx => by
      simp [hc.ne', hx]
    refine ⟨hczW 1, fun h => h.elim (fun hS => ?_) fun hK => ?_⟩
    · exact h1 sa hsa ((C.mem_left _).1 hS)
    · exact h1 sb hsb ((C.mem_right _).1 (hKT hK))
  exact hz1

/-- A component of the first surface inside the region of a piece and off the closed piece has
its loops, carried to the rim along a path, homotopic into the closed piece. -/
theorem exists_loops_into_piece_of_swallowed {M : Type} [TopologicalSpace M]
    [LocallyPathConnectedSpace M] {D : TwoSidedCut M} {T E : Set M}
    (C : SideCrossing D.surface T E) (hT : IsClosed T) {y₀ : M} {W : Set M} {a : ℝ} (ha : a ≠ 0)
    (hUo : IsOpen (W \ (D.surface ∪ closure (pathComponentIn (T \ D.surface) y₀))))
    (hUc : IsConnected (W \ (D.surface ∪ closure (pathComponentIn (T \ D.surface) y₀))))
    (hQside : ∀ s ∈ W ∩ D.surface, s ∉ closure (pathComponentIn (T \ D.surface) y₀) →
      ∀ᶠ u in 𝓝 s, (u ∈ W ↔ ∃ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2))
    (hrim : ∀ p ∈ C.rim (pathComponentIn (T \ D.surface) y₀), ∃ G ∈ 𝓝 p, ∃ ε : ℝ,
      0 < ε ∧ ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ ((p : M) ∈ E → 0 < s ∧ 0 < t) ∧
      ∀ q : SideCrossingDomain D.surface T E, q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
        (C.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2))
    (hWpaths : ∀ z ∈ closure (pathComponentIn (T \ D.surface) y₀),
      ∀ z' ∈ closure (pathComponentIn (T \ D.surface) y₀), ∀ η : Path z z', (∀ u, η u ∈ W) →
        ∃ θ : Path z z', (∀ u, θ u ∈ closure (pathComponentIn (T \ D.surface) y₀)) ∧
          η.Homotopic θ)
    {z₁ : M} (hz₁ : z₁ ∈ closure (pathComponentIn (T \ D.surface) y₀) ∩ D.surface)
    {s : M} (hs : s ∈ D.surface) (hsW : pathComponentIn D.surface s ⊆ W)
    (hsK : Disjoint (pathComponentIn D.surface s)
      (closure (pathComponentIn (T \ D.surface) y₀))) :
    ∃ δw : Path z₁ s, ∀ l : Path s s, (∀ t, l t ∈ D.surface) → ∃ θ : Path z₁ z₁,
      (∀ t, θ t ∈ closure (pathComponentIn (T \ D.surface) y₀)) ∧
        ((δw.trans l).trans δw.symm).Homotopic θ := by
  let S := D.surface
  let K := closure (pathComponentIn (T \ S) y₀)
  have hKT : K ⊆ T := hT.closure_subset_iff.2 fun y hy => (pathComponentIn_subset hy).1
  let U := W \ (S ∪ K)
  have hUp : IsPathConnected U := hUo.isConnected_iff_isPathConnected.1 hUc
  have hUW : U ⊆ W := sdiff_subset
  have hsK' : s ∉ K := disjoint_left.1 hsK (mem_pathComponentIn_self hs)
  have hsW' : s ∈ W := hsW (mem_pathComponentIn_self hs)
  -- from the surface into the open part
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
    ((Continuous.tendsto' (f := fun t : ℝ => D.collar (⟨s, hs⟩, t * a))
      (D.isOpenEmbedding.continuous.comp (by fun_prop)) 0 s (by simpa using D.collar_zero ⟨s, hs⟩)
      ).eventually ((hQside s ⟨hsW', hs⟩ hsK').and (isClosed_closure.isOpen_compl.mem_nhds hsK')))
  have hS' : ∀ t : I, 0 < (t : ℝ) → D.collar (⟨s, hs⟩, (r / 2 * t : ℝ) * a) ∈ U := fun t ht => by
    have h2 : dist (r / 2 * t : ℝ) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (half_pos hr).le t.2.1)]
      nlinarith [t.2.2]
    obtain ⟨hW', hK'⟩ := hr' h2
    refine ⟨hW'.2 ⟨mem_range_self _, ?_⟩, fun h => h.elim (fun hS => ?_) hK'⟩
    · rw [show D.coord ⟨_, mem_range_self _⟩ = (⟨s, hs⟩, (r / 2 * t : ℝ) * a) from
        D.isOpenEmbedding.injective (D.collar_coord _)]
      nlinarith [mul_nonneg (mul_nonneg (half_pos hr).le t.2.1) (mul_self_nonneg a)]
    · exact mul_ne_zero (mul_pos (half_pos hr) ht).ne' ha (D.collar_mem_surface_iff.1 hS)
  let cs : C(I, M) := ⟨fun t => D.collar (⟨s, hs⟩, (r / 2 * t : ℝ) * a),
    D.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have hs0 : cs 0 = s := by simp [cs, D.collar_zero]
  have hsJ : JoinedIn W s (cs 1) := by
    refine ⟨⟨cs, hs0, rfl⟩, fun t => ?_⟩
    rcases t.2.1.eq_or_lt with h | h
    · rw [show t = 0 from Subtype.ext h.symm]
      exact hs0.symm ▸ hsW'
    · exact hUW (hS' t h)
  obtain ⟨u, hu, hzJ⟩ := exists_joinedIn_open_of_rim C hT hrim hz₁
  obtain ⟨δw, hδw⟩ : JoinedIn W z₁ s :=
    (hzJ.trans ((hUp.joinedIn _ hu _ (hS' 1 (by simp))).mono hUW)).trans hsJ.symm
  refine ⟨δw, fun l hl => hWpaths _ hz₁.1 _ hz₁.1 _ fun t => ?_⟩
  have hlW : ∀ u, l u ∈ W := fun u => hsW ⟨(l.subpath 0 u).cast l.source.symm rfl, fun v => by
    obtain ⟨r, -, hr⟩ := (Path.range_subpath l 0 u) ▸ mem_range_self (f := l.subpath 0 u) v
    exact hr ▸ hl r⟩
  simp only [Path.trans_apply, Path.symm_apply, comp_apply]
  split_ifs
  exacts [hδw _, hlW _, hδw _]

/-- Next to a point of the rim off the edge the surface goes on outside the closed piece. -/
theorem exists_notMem_piece_of_rim {M : Type} [TopologicalSpace M] {S T E : Set M}
    (C : SideCrossing S T E) {K W : Set M} (p : ↥(S ∩ T)) (hpE : (p : M) ∉ E)
    (hrim : ∃ G ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ ((p : M) ∈ E → 0 < s ∧ 0 < t) ∧
      ∀ q : SideCrossingDomain S T E, q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
        (C.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2) ∧
        (C.tube q ∈ K ↔ q.1.2.2 = 0 ∧ 0 ≤ s * q.1.2.1) ∧
        (C.tube q ∈ W ∩ S ↔ q.1.2.1 = 0 ∧ 0 ≤ t * q.1.2.2)) :
    ∃ b, JoinedIn T p b ∧ b ∉ K := by
  obtain ⟨G, hG, ε, hε, sa, sb, hsa, -, -, hq⟩ := hrim
  obtain ⟨c, hc, hcε⟩ : ∃ c : ℝ, 0 < c ∧ c * |sa| < min ε 1 := by
    refine ⟨min ε 1 / 2 / |sa|, by positivity, ?_⟩
    rw [div_mul_cancel₀ _ (abs_ne_zero.2 hsa)]
    exact half_lt_self (lt_min hε one_pos)
  have hb : ∀ t : I, |-(c * (t : ℝ) * sa)| < min ε 1 := fun t => by
    rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hc.le t.2.1)]
    nlinarith [mul_nonneg (mul_nonneg hc.le (abs_nonneg sa)) (sub_nonneg.2 t.2.2)]
  let cz : C(I, M) := ⟨fun t => C.tube ⟨(p, -(c * (t : ℝ) * sa), 0),
      (hb t).trans_le (min_le_right _ _), by simp, fun h => (hpE h).elim⟩,
    C.isOpenEmbedding_tube.continuous.comp ((continuous_const.prodMk
      ((by fun_prop : Continuous fun t : I => -(c * (t : ℝ) * sa)).prodMk
        continuous_const)).subtype_mk _)⟩
  have h0 : cz 0 = p := by
    refine (congrArg C.tube ?_).trans (C.tube_zero p)
    exact Subtype.ext (Prod.ext rfl (Prod.ext (by simp) rfl))
  refine ⟨cz 1, ⟨⟨cz, h0, rfl⟩, fun t => (C.mem_right _).2 rfl⟩, fun hK => ?_⟩
  have h := ((hq ⟨(p, -(c * ((1 : I) : ℝ) * sa), 0), (hb 1).trans_le (min_le_right _ _), by simp,
    fun h => (hpE h).elim⟩ (mem_of_mem_nhds hG) ((hb 1).trans_le (min_le_left _ _))
    (by simpa using hε)).2.1.1 hK).2
  simp only [Set.Icc.coe_one, mul_one] at h
  nlinarith [mul_pos hc (mul_self_pos.2 hsa)]

/-- No point of a surface with the region on one side of its collar is interior to the region. -/
theorem notMem_interior_of_eventually_side {M : Type} [TopologicalSpace M] {D : TwoSidedCut M}
    {W : Set M} {y : M} (hy : y ∈ D.surface) {c : ℝ} (hc : c ≠ 0)
    (hev : ∀ᶠ u in 𝓝 y, (u ∈ W ↔ ∃ h : u ∈ range D.collar, 0 ≤ c * (D.coord ⟨u, h⟩).2)) :
    y ∉ interior W := fun hint => by
  have ht : Tendsto (fun t : ℝ => D.collar (⟨y, hy⟩, -(c * t))) (𝓝[>] 0) (𝓝 y) :=
    ((D.isOpenEmbedding.continuous.comp (by fun_prop)).tendsto' 0 y
      (by simpa using D.collar_zero ⟨y, hy⟩)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨hin, hmem⟩, ht0⟩ := ((ht.eventually (hev.and (mem_interior_iff_mem_nhds.1
    hint))).and self_mem_nhdsWithin).exists
  obtain ⟨hR, hpos⟩ := hin.1 hmem
  rw [show D.coord ⟨_, hR⟩ = (⟨y, hy⟩, -(c * t)) from
    D.isOpenEmbedding.injective (D.collar_coord _)] at hpos
  nlinarith [mul_pos (mul_self_pos.2 hc) (show (0 : ℝ) < t from ht0)]

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- In a crossing position of two surfaces of a side, a piece of the second whose paths between
rim points are homotopic into the first is paired in a filled pinch with a connected part of the
first, if it does not carry the group of a component of the first surface off it. -/
theorem exists_filling_of_returning (o : ManifoldOrientation (𝓡 3) N) (hh : Continuous h)
    [ConnectedSpace {x // 0 ≤ h x}] (hM : IsTopologicalManifoldWithBoundary 3 {x // 0 ≤ h x})
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0})
    (hπ₂ : ∀ x, Subsingleton (π_ 2 {x // 0 ≤ h x} x))
    (hb : Chartwise.SpheresBoundBalls {x | 0 < h x}) {D D' : TwoSidedCut {x // 0 ≤ h x}}
    (hSm : IsTopologicalManifoldWithBoundary 2 D.surface)
    (hTm : IsTopologicalManifoldWithBoundary 2 D'.surface)
    (hSinj : IsPi1Injective D.surface) (hTinj : IsPi1Injective D'.surface)
    (hTE : D'.surface ∩ {x | h x.1 = 0} ⊆ D.surface)
    (hbig : ∀ (b : {x // 0 ≤ h x}) {v w : Piece b D.surfaceᶜ}, (D.graph b).Adj v w →
      ∃ w', (D.graph b).Adj v w' ∧ w' ≠ w)
    {O S' T' : Set N} (hsub : {x | 0 ≤ h x} ⊆ O)
    (hS' : Subtype.val ⁻¹' S' = D.surface) (hT' : Subtype.val ⁻¹' T' = D'.surface)
    (hY : HasPlaneCharts ↥(S' ∩ O)) (hTY : HasPlaneCharts ↥(T' ∩ O))
    (hcirc : ∀ p ∈ S' ∩ T' ∩ O,
      ∃ γ : C(Circle, N), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S' ∩ T' ∩ O)
    {C : Crossing S' T' O} (hC : C.IsEdgeAdapted h)
    (hinj : IsPi1Injective ((D.surface ∩ D'.surface) \ {x | h x.1 = 0}))
    {y₀ : {x // 0 ≤ h x}} (hy₀ : y₀ ∈ D'.surface \ D.surface)
    {z₁ : {x // 0 ≤ h x}}
    (hz₁ : z₁ ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface)
    (hpaths : ∀ z ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface,
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ D.surface) ∧ θ.Homotopic η)
    (hthick : ∀ s ∈ D.surface, Disjoint (pathComponentIn D.surface s)
        (closure (pathComponentIn (D'.surface \ D.surface) y₀)) →
      IsPi1Injective (closure (pathComponentIn (D'.surface \ D.surface) y₀)) →
      (h z₁.1 ≠ 0 → ∃ b, JoinedIn D'.surface z₁ b ∧
        b ∉ closure (pathComponentIn (D'.surface \ D.surface) y₀)) →
      ¬ ∃ δw : Path z₁ s, ∀ l : Path s s, (∀ t, l t ∈ D.surface) → ∃ θ : Path z₁ z₁,
        (∀ t, θ t ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀)) ∧
          ((δw.trans l).trans δw.symm).Homotopic θ) :
    ∃ C' : Crossing S' T' O, C'.IsEdgeAdapted h ∧
      ∃ (P : C'.Pinch) (f : (S' ∩ O : Set N) × ℝ → N), P.IsFilling f ∧
        ∃ W : Set {x // 0 ≤ h x}, f '' P.region = Subtype.val '' W ∧
          Subtype.val '' P.part = Subtype.val '' (W ∩ D.surface) ∧
          Subtype.val '' P.rim = Subtype.val ''
            (closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface) ∧
          (∀ x ∈ f '' P.region, h x = 0 → ∃ p ∈ P.rim, (p : N) = x) ∧
          (∀ z ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface, h z.1 ≠ 0 →
            ∃ b, JoinedIn D'.surface z b ∧
              b ∉ closure (pathComponentIn (D'.surface \ D.surface) y₀)) ∧
          IsSegmentRegion D.surface (closure (pathComponentIn (D'.surface \ D.surface) y₀))
            W := by
  have := hM.locallyPathConnectedSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : SideCrossing D.surface D'.surface
      (manifoldBoundary 3 {x // 0 ≤ h x}), C.IsSideTube C₁ := by
    rw [hbd]
    exact C.exists_sideCrossing hh hC hsub hS' hT'
  rw [← hbd] at hinj hTE
  have : PathConnectedSpace {x // 0 ≤ h x} := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : {x // 0 ≤ h x}, ∃ U ∈ 𝓝 x, ∀ (b : {x // 0 ≤ h x}) (l : Path b b),
      range l ⊆ U → l.Homotopic (Path.refl b) :=
    letI := hM.atlas
    fun x => exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) x
  obtain ⟨a, ha, hside⟩ := isOneSided_of_returning hloc C₁ hpaths
  obtain ⟨W, hW, hUo, hUc, hUne, hclU, -, hKW, hWE, hPside, hQside, -, hrim, hWpaths⟩ :=
    exists_pieceRegion_of_neighbours hM hπ₂ C₁ hSinj hbig hTm hTE hy₀ ha hside hpaths hz₁
  have hTc : IsClosed D'.surface := D'.isCompact.isClosed
  have hKinj := C₁.isPi1Injective_closure_piece D.isCompact.isClosed hTm hTinj hinj hTE
    ⟨D, a, rfl, ha, hside⟩
  -- each component of the first surface has a point outside or in the closed piece
  have hout : ∀ z ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface,
      h z.1 ≠ 0 → ∃ b, JoinedIn D'.surface z b ∧
        b ∉ closure (pathComponentIn (D'.surface \ D.surface) y₀) := fun z hz hz0 => by
    have hzT := hTc.closure_subset_iff.2 (fun u hu => (pathComponentIn_subset hu).1) hz.1
    exact exists_notMem_piece_of_rim C₁ ⟨z, hz.2, hzT⟩ (fun hE => hz0 (hbd.le hE))
      (hrim ⟨z, hz.2, hzT⟩ hz.1)
  have hmeet : ∀ s ∈ D.surface, ∃ b, JoinedIn D.surface s b ∧
      (b ∈ W → b ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀)) := fun s hs => by
    by_contra! hno
    have hsW : pathComponentIn D.surface s ⊆ W := fun b hb => (hno b hb).1
    have hsK : Disjoint (pathComponentIn D.surface s)
        (closure (pathComponentIn (D'.surface \ D.surface) y₀)) :=
      disjoint_left.2 fun b hb => (hno b hb).2
    exact hthick s hs hsK hKinj (hout z₁ hz₁) (exists_loops_into_piece_of_swallowed C₁ hTc ha
      hUo ⟨hUne, hUc⟩ hQside
      (fun p hp => by
        obtain ⟨G, hG, ε, hε, sa, sb, hsa, hsb, hE, hq⟩ := hrim p hp
        exact ⟨G, hG, ε, hε, sa, sb, hsa, hsb, hE, fun q h1 h2 h3 => (hq q h1 h2 h3).1⟩)
      hWpaths hz₁ hs hsW hsK)
  obtain ⟨hQ, hpaths'⟩ := exists_path_homotopic_into_rimRegion_of_neighbours hM hπ₂ C₁ hSm hbig
    hTm hy₀ ha hside hKinj hW hclU hKW hWE hPside hQside hrim hpaths hWpaths hz₁ hmeet
  obtain ⟨C', hC', R, hin, hleft, -, hRrim, hU, hedge, ⟨n, ⟨e⟩⟩, hball, hQi, hPi, hclass⟩ :=
    Crossing.exists_pieceRegion_of_piece hh hM hbd hsub hY hTY hC hcirc hS' hT' hC₁ hSm hTm
      hSinj hTinj hinj hy₀ hz₁ hW ha hUo ⟨hUne, hUc⟩ hclU hKW hWE hPside hQside hrim hQ hpaths'
  obtain ⟨P, f, hf, hpart, hPrim, hfW⟩ := R.exists_isFilling
    (isOrientableManifold_of_manifoldOrientation o) hY hTY e
    (isOpen_lt continuous_const hh) (hb.isIrreducible o (isOpen_lt continuous_const hh)) hU hball
    hQi hPi hclass
  refine ⟨C', hC', P, f, hf, W, hfW.trans hin, hpart ▸ hleft, hPrim ▸ hRrim,
    hPrim ▸ hfW ▸ hedge, hout, hW, hKW, ?_, hKinj, hUo, ⟨hUne, hUc⟩, hclU, hQ,
    ?_, ?_, ?_, hpaths', hWpaths⟩
  · exact (closure_minimal sdiff_subset isClosed_closure).antisymm
      (closure_mono fun y hy => ⟨subset_closure hy, (pathComponentIn_subset hy).2⟩)
  · intro y hy hyS
    have := hTm.locallyPathConnectedSpace
    have hyP := (closure_piece_sdiff D.isCompact.isClosed hTc y₀).le ⟨hy, hyS⟩
    obtain ⟨c, hc, hev⟩ := hPside y hyP
    exact notMem_interior_of_eventually_side (pathComponentIn_subset hyP).1 hc hev
  · intro x hx
    obtain ⟨u, hu, hj⟩ := exists_joinedIn_open_of_rim C₁ hTc (fun p hp => by
      obtain ⟨G, hG, ε, hε, sa, sb, hsa, hsb, hE, hq⟩ := hrim p hp
      exact ⟨G, hG, ε, hε, sa, sb, hsa, hsb, hE, fun q h1 h2 h3 => (hq q h1 h2 h3).1⟩) hz₁
    exact ⟨z₁, hz₁, (((hUo.isConnected_iff_isPathConnected.1 ⟨hUne, hUc⟩).joinedIn x hx u hu).mono
      sdiff_subset).trans hj.symm⟩
  · intro y hy
    by_cases hyS : y ∈ D.surface
    · exact ⟨y, ⟨hy, hyS⟩, JoinedIn.refl hy⟩
    have := hTm.locallyPathConnectedSpace
    have hyP := (closure_piece_sdiff D.isCompact.isClosed hTc y₀).le ⟨hy, hyS⟩
    let p : ↥(D.surface ∩ D'.surface) :=
      ⟨z₁, hz₁.2, hTc.closure_subset_iff.2 (fun u hu => (pathComponentIn_subset hu).1) hz₁.1⟩
    obtain ⟨u, hu, huP⟩ := mem_closure_iff_nhds.1 hz₁.1 _
      (exists_rim_segment C₁ (y₀ := y₀) p univ_mem)
    obtain ⟨z, hz, η, hη⟩ := hu huP
    obtain ⟨γ, hγ⟩ := JoinedIn.trans hyP.symm huP
    refine ⟨z, hz, JoinedIn.trans ⟨γ, fun t => subset_closure ?_⟩
      (JoinedIn.symm ⟨η, fun t => (hη t).1⟩)⟩
    exact JoinedIn.trans hyP ⟨(γ.subpath 0 t).cast γ.source.symm rfl, fun v => by
      obtain ⟨r, -, hr⟩ := (γ.range_subpath 0 t).le (mem_range_self v)
      exact hr ▸ hγ r⟩

end NormalSurfaces.TorusPosition

end
