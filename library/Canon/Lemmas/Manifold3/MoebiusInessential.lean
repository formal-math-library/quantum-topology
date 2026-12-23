/-
The compact Möbius band of the solid torus is not an essential surface.
-/
import Canon.Manifold3.TubularBoundary
import Canon.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.BranchedCover.EvenlyCovered
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The compact Möbius band of the solid torus has no boundary-incompressible double

The Möbius band `Manifold3.moebiusBandIn (Metric.closedBall 0 1)` of the closed solid torus
`D² × S¹` is one-sided.  The boundary of a tubular neighbourhood of it is an annulus parallel to
the boundary torus, and such an annulus is not boundary-incompressible.  This file proves it for
every subset `D` that is the boundary of a tubular neighbourhood of the band in the sense of
`Manifold3.IsTubularBoundary` and is properly embedded.

The proof has four steps.  The map of `D` onto the band along the segments of the neighbourhood
is a covering map with two sheets, so it lifts paths and matches the boundary points of `D` with
those of the band.  The arc across the band in the meridian disc `w = 1` lifts to a path of `D`
between two boundary points.  In the solid torus every path between two points of the boundary
torus can be pushed into the boundary torus, since the disc is convex.  But the projection to
the band of a path in the boundary of `D` lies in the boundary circle of the band, where the disc
coordinate `z` is a square root of the circle coordinate `w`; lifting through the squaring map of
the circle shows that such a path is not homotopic, with fixed end points, to the arc across the
band.

## Main statements

* `TopManifold.mem_boundary_iff_of_isLocalHomeomorph`: a local homeomorphism preserves and
  reflects boundary points.
* `Manifold3.exists_isCoveringMap_of_isTubularBoundary`: the boundary of a tubular neighbourhood
  covers the surface.
* `Manifold3.exists_homotopic_norm_eq_one`: paths of the solid torus between points of the
  boundary torus can be pushed into the boundary torus.
* `Manifold3.isCoveringMap_circle_sq`: the squaring map of the circle is a covering map.
* `Manifold3.fst_eq_of_homotopic_moebiusBandIn`: the arcs across the compact Möbius band are not
  parallel to its boundary.
* `Manifold3.not_isBoundaryIncompressible_of_isTubularBoundary_moebiusBandIn`: the boundary of a
  tubular neighbourhood of the compact Möbius band is not boundary-incompressible.
-/

open Set Topology unitInterval Metric

namespace TopManifold

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A local homeomorphism preserves and reflects boundary points. -/
theorem mem_boundary_iff_of_isLocalHomeomorph {f : X → Y} (hf : IsLocalHomeomorph f) (x : X) :
    f x ∈ boundary n Y ↔ x ∈ boundary n X := by
  obtain ⟨e, hx, rfl⟩ := hf x
  constructor
  · rintro ⟨Φ, hΦ, h0⟩
    exact ⟨e.trans Φ, ⟨hx, hΦ⟩, h0⟩
  · rintro ⟨Φ, hΦ, h0⟩
    have hinv : e.symm (e x) = x := e.left_inv hx
    refine ⟨e.symm.trans Φ, ⟨e.map_source hx, ?_⟩, ?_⟩
    · change e.symm (e x) ∈ Φ.source
      rw [hinv]
      exact hΦ
    · change (Φ (e.symm (e x))).1 0 = 0
      rw [hinv]
      exact h0

end TopManifold

namespace Manifold3

section General

variable {M : Type*} [TopologicalSpace M]

/-- The boundary of a tubular neighbourhood covers the surface: the map of `D` onto `S` along the
segments is a covering map. -/
theorem exists_isCoveringMap_of_isTubularBoundary [T2Space M] {S D : Set M}
    (hSD : IsTubularBoundary S D) :
    ∃ p : D → S, IsCoveringMap p ∧ Function.Surjective p := by
  obtain ⟨τ, h, hτ, hfix, hh, hcl, -, hinj, hS, -⟩ := hSD
  have hmem : ∀ x : D, h (x, 0) ∈ S := fun x => hS ▸ mem_range_self x
  have hcont : Continuous fun x : D => h (x, 0) := by fun_prop
  set p : D → S := fun x => ⟨h (x, 0), hmem x⟩ with hp
  have hpc : Continuous p := hcont.subtype_mk _
  have hpcl : IsClosedMap p := by
    intro C hC
    have himg : (Subtype.val : S → M) '' (p '' C) =
        h '' {q : D × unitInterval | q.1 ∈ C ∧ q.2 = 0} := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have ht' : t = 0 := ht
        exact ⟨_, ⟨x, hx, rfl⟩, by rw [ht']⟩
    have hcl' : IsClosed (h '' {q : D × unitInterval | q.1 ∈ C ∧ q.2 = 0}) :=
      hcl _ ((hC.preimage continuous_fst).inter (isClosed_eq continuous_snd continuous_const))
    rw [← himg] at hcl'
    exact (Topology.IsInducing.subtypeVal.isClosed_iff).2 ⟨_, hcl', by
      rw [preimage_image_eq _ Subtype.val_injective]⟩
  have hsurj : Function.Surjective p := by
    rintro ⟨s, hs⟩
    rw [← hS] at hs
    obtain ⟨x, rfl⟩ := hs
    exact ⟨x, rfl⟩
  have hq : IsQuotientMap p := hpcl.isQuotientMap hpc hsurj
  have hpτ : ∀ x, p (τ x) = p x := fun x =>
    Subtype.ext ((hinj x (τ x) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
  have hfib : ∀ x y, p x = p y ↔ y = x ∨ y = τ x := by
    intro x y
    constructor
    · intro hxy
      rcases ((hinj x y 0 0).1 (congrArg Subtype.val hxy)).2 with h2 | ⟨-, h2⟩
      · exact Or.inl h2.symm
      · exact Or.inr h2
    · rintro (rfl | rfl)
      · rfl
      · exact (hpτ x).symm
  have hττ : ∀ x, τ (τ x) = x := by
    intro x
    rcases (hfib (τ x) x).1 (hpτ x) with h2 | h2
    · exact absurd h2.symm (hfix x)
    · exact h2.symm
  refine ⟨p, fun s => ?_, hsurj⟩
  obtain ⟨x, rfl⟩ := hsurj s
  exact (isEvenlyCovered_fin_two_of_involution hq hτ hττ hfib (hfix x)).to_isEvenlyCovered_preimage

end General

/-- In the solid torus `D² × S¹`, a path with both end points on the boundary torus is homotopic,
with fixed end points, to a path on the boundary torus: the disc is convex. -/
theorem exists_homotopic_norm_eq_one {x y : closedBall (0 : ℂ) 1 × Circle} (α : Path x y)
    (hx : ‖(x.1 : ℂ)‖ = 1) (hy : ‖(y.1 : ℂ)‖ = 1) :
    ∃ β : Path x y, (∀ t, ‖((β t).1 : ℂ)‖ = 1) ∧ α.Homotopic β := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hpc : IsPathConnected (sphere (0 : ℂ) 1) := isPathConnected_sphere hrank 0 zero_le_one
  have hj : JoinedIn (sphere (0 : ℂ) 1) (x.1 : ℂ) (y.1 : ℂ) :=
    hpc.joinedIn _ (by simpa using hx) _ (by simpa using hy)
  obtain ⟨γ, hγ⟩ := hj
  have hγn : ∀ t, ‖γ t‖ = 1 := fun t => by simpa using hγ t
  have hmem : ∀ q : I × I, (1 - (q.1 : ℝ) : ℂ) * ((α q.2).1 : ℂ) + (q.1 : ℝ) * γ q.2 ∈
      closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖((α q.2).1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (α q.2).1.2
    have h2 : ‖(1 - (q.1 : ℝ) : ℂ)‖ = 1 - (q.1 : ℝ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [q.1.2.2])]
    have h3 : ‖((q.1 : ℝ) : ℂ)‖ = (q.1 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q.1.2.1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, h2, h3, hγn]
    nlinarith [q.1.2.1, q.1.2.2]
  let β : Path x y :=
    { toFun := fun t => (⟨γ t, by simp [hγn t]⟩, (α t).2)
      continuous_toFun := by fun_prop
      source' := by
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp
        · simp
      target' := by
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp
        · simp }
  refine ⟨β, fun t => hγn t, ⟨{
    toFun := fun q => (⟨(1 - (q.1 : ℝ) : ℂ) * ((α q.2).1 : ℂ) + (q.1 : ℝ) * γ q.2, hmem q⟩,
      (α q.2).2)
    continuous_toFun := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
      · fun_prop
      · fun_prop
    map_zero_left := fun t => by
      refine Prod.ext (Subtype.ext ?_) rfl
      simp
    map_one_left := fun t => by
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [β]
    prop' := ?_ }⟩⟩
  intro s t ht
  rcases ht with rfl | ht
  · refine Prod.ext (Subtype.ext ?_) ?_
    · simp
      ring
    · simp
  · have ht' : t = 1 := ht
    subst ht'
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp
      ring
    · simp

/-- The squaring map of the circle is a covering map. -/
theorem isCoveringMap_circle_sq : IsCoveringMap (fun z : Circle => z ^ 2) := by
  have hc : Continuous (fun z : Circle => z ^ 2) := by fun_prop
  have hsurj : Function.Surjective (fun z : Circle => z ^ 2) := fun w => exists_circle_sq_eq w
  have hq : IsQuotientMap (fun z : Circle => z ^ 2) := hc.isClosedMap.isQuotientMap hc hsurj
  have hfib : ∀ x y : Circle, x ^ 2 = y ^ 2 ↔ y = x ∨ y = -x := by
    intro x y
    constructor
    · intro h
      have h2 : (y : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
        rw [← Circle.coe_pow, ← Circle.coe_pow, h]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact Or.inl (Circle.ext h3)
      · exact Or.inr (Circle.ext (by rw [h3, Circle.coe_neg]))
    · rintro (rfl | rfl)
      · rfl
      · rw [neg_sq]
  intro w
  obtain ⟨z, rfl⟩ := hsurj w
  exact (isEvenlyCovered_fin_two_of_involution (τ := fun z : Circle => -z) hq continuous_neg
    (fun z => neg_neg z) hfib (Circle.neg_ne_self z)).to_isEvenlyCovered_preimage

/-- On the boundary circle of the compact Möbius band the point `(z, w)` satisfies `z² = w`. -/
theorem sq_eq_of_mem_moebiusBandIn_of_norm_eq_one {p : closedBall (0 : ℂ) 1 × Circle}
    (hp : p ∈ moebiusBandIn (closedBall (0 : ℂ) 1)) (hn : ‖(p.1 : ℂ)‖ = 1) :
    (p.1 : ℂ) ^ 2 = p.2 := by
  rw [moebiusBandIn_eq] at hp
  obtain ⟨r, u, h1, h2⟩ := hp
  have hr : r ^ 2 = 1 := by
    have h3 : ‖(r : ℂ) * u‖ = 1 := h1 ▸ hn
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at h3
    rw [← sq_abs, h3, one_pow]
  rw [h1, h2, mul_pow, Circle.coe_pow, ← Complex.ofReal_pow, hr, Complex.ofReal_one, one_mul]

/-- **The spanning arcs of the compact Möbius band are not parallel to its boundary.**  Let two
paths of the Möbius band of the solid torus, with the same end points, be homotopic with fixed
end points.  If the first stays in the meridian disc `w = 1` and the second on the boundary
circle of the band, then the two end points have the same disc coordinate. -/
theorem fst_eq_of_homotopic_moebiusBandIn {a b : moebiusBandIn (closedBall (0 : ℂ) 1)}
    (γ₀ γ₁ : Path a b) (h : γ₀.Homotopic γ₁)
    (h₀ : ∀ t, (γ₀ t : closedBall (0 : ℂ) 1 × Circle).2 = 1)
    (h₁ : ∀ t, ‖((γ₁ t : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1) :
    ((a : closedBall (0 : ℂ) 1 × Circle).1 : ℂ) = ((b : closedBall (0 : ℂ) 1 × Circle).1 : ℂ) := by
  have cov := isCoveringMap_circle_sq
  let ρ : C(moebiusBandIn (closedBall (0 : ℂ) 1), Circle) :=
    ⟨fun s => (s : closedBall (0 : ℂ) 1 × Circle).2, by fun_prop⟩
  have hmap : (γ₀.map ρ.continuous).Homotopic (γ₁.map ρ.continuous) := h.map _
  have hrel : ContinuousMap.HomotopicRel (γ₀.map ρ.continuous).toContinuousMap
      (γ₁.map ρ.continuous).toContinuousMap {0, 1} := hmap
  -- the disc coordinate along the boundary path is a lift of the circle coordinate
  let ζ : C(I, Circle) :=
    ⟨fun t => ⟨((γ₁ t : closedBall (0 : ℂ) 1 × Circle).1 : ℂ), mem_sphere_zero_iff_norm.2 (h₁ t)⟩,
      by
        refine Continuous.subtype_mk ?_ _
        fun_prop⟩
  have hζ : ∀ t, ζ t ^ 2 = ρ (γ₁ t) := fun t =>
    Circle.ext (by
      rw [Circle.coe_pow]
      exact sq_eq_of_mem_moebiusBandIn_of_norm_eq_one (γ₁ t).2 (h₁ t))
  have ha1 : ρ a = 1 := by
    have := h₀ 0
    rwa [γ₀.source] at this
  have hζ0 : ζ 0 ^ 2 = 1 := by
    rw [hζ 0, γ₁.source, ha1]
  have e₀ : (γ₀.map ρ.continuous).toContinuousMap 0 = (fun z : Circle => z ^ 2) (ζ 0) := by
    simp [ha1, hζ0]
  have e₁ : (γ₁.map ρ.continuous).toContinuousMap 0 = (fun z : Circle => z ^ 2) (ζ 0) := by
    simp [ha1, hζ0]
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel (ζ 0) e₀ e₁
  have l₁ : ζ = cov.liftPath (γ₁.map ρ.continuous).toContinuousMap (ζ 0) e₁ := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => hζ t, rfl⟩
  have l₀ : ContinuousMap.const I (ζ 0) =
      cov.liftPath (γ₀.map ρ.continuous).toContinuousMap (ζ 0) e₀ := by
    rw [cov.eq_liftPath_iff']
    refine ⟨funext fun t => ?_, rfl⟩
    change ζ 0 ^ 2 = ρ (γ₀ t)
    rw [hζ0]
    exact (h₀ t).symm
  rw [← l₀, ← l₁] at key
  have h2 : ζ 0 = ζ 1 := key
  have h3 := congrArg (fun u : Circle => (u : ℂ)) h2
  have h4 : ((γ₁ 0 : closedBall (0 : ℂ) 1 × Circle).1 : ℂ) =
      ((γ₁ 1 : closedBall (0 : ℂ) 1 × Circle).1 : ℂ) := h3
  rwa [γ₁.source, γ₁.target] at h4

/-- **The compact Möbius band of the solid torus has no boundary-incompressible tubular
boundary.**  If `D` is the boundary of a tubular neighbourhood of the Möbius band of the solid
torus `D² × S¹` and `D` is properly embedded, then `D` is not boundary-incompressible: the lift to
`D` of the arc across the band, in a meridian disc, can be pushed into the boundary torus, since
the meridian disc is convex, but it cannot be pushed into the boundary of `D`, since its image in
the band is not parallel to the boundary circle of the band. -/
theorem not_isBoundaryIncompressible_of_isTubularBoundary_moebiusBandIn
    {D : Set (closedBall (0 : ℂ) 1 × Circle)}
    (hSD : IsTubularBoundary (moebiusBandIn (closedBall (0 : ℂ) 1)) D)
    (hD : TopManifold.IsProperSubmanifold 3 2 D) : ¬ IsBoundaryIncompressible D := by
  intro hb
  obtain ⟨π, hπ, hsurj⟩ := exists_isCoveringMap_of_isTubularBoundary hSD
  -- the arc across the band, in the meridian disc `w = 1`
  have hmemI : ∀ t : I, ((2 * (t : ℝ) - 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  have hmemS : ∀ t : I, ((⟨((2 * (t : ℝ) - 1 : ℝ) : ℂ), hmemI t⟩, 1) :
      closedBall (0 : ℂ) 1 × Circle) ∈ moebiusBandIn (closedBall (0 : ℂ) 1) := fun t => by
    rw [moebiusBandIn_eq]
    exact ⟨2 * (t : ℝ) - 1, 1, by simp, by simp⟩
  let a : C(I, moebiusBandIn (closedBall (0 : ℂ) 1)) :=
    ⟨fun t => ⟨(⟨((2 * (t : ℝ) - 1 : ℝ) : ℂ), hmemI t⟩, 1), hmemS t⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
      · fun_prop
      · fun_prop⟩
  -- its lift to `D`
  obtain ⟨x, hx⟩ := hsurj (a 0)
  let Γ : C(I, D) := hπ.liftPath a x hx.symm
  have hΓ : ∀ t, π (Γ t) = a t := fun t => congrFun (hπ.liftPath_lifts a x hx.symm) t
  have hΓ0 : Γ 0 = x := hπ.liftPath_zero a x hx.symm
  let α : Path x (Γ 1) := ⟨Γ, hΓ0, rfl⟩
  -- boundary points of `D` lie over boundary points of the band
  have hbD : ∀ d : D, d ∈ TopManifold.boundary 2 D ↔
      ‖((π d : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1 := fun d => by
    rw [← TopManifold.mem_boundary_iff_of_isLocalHomeomorph hπ.isLocalHomeomorph d,
      boundary_moebiusBandIn_closedBall]
    rfl
  have hbV : ∀ d : D, d ∈ TopManifold.boundary 2 D ↔
      ‖((d : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1 := fun d => by
    rw [hD.mem_boundary_subtype_iff, TopManifold.boundary_solidTorus]
    rfl
  have hxb : x ∈ TopManifold.boundary 2 D := by
    rw [hbD, hx]
    simp [a]
  have hyb : Γ 1 ∈ TopManifold.boundary 2 D := by
    rw [hbD, hΓ 1]
    simp [a]
    norm_num
  -- push the lifted arc into the boundary torus
  obtain ⟨β, hβ, hαβ⟩ := exists_homotopic_norm_eq_one (α.map continuous_subtype_val)
    ((hbV x).1 hxb) ((hbV (Γ 1)).1 hyb)
  have hβ' : Set.range β ⊆ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) := by
    rw [TopManifold.boundary_solidTorus]
    rintro _ ⟨t, rfl⟩
    exact hβ t
  -- the lifted arc is embedded: it lies over an injective arc of the band
  have hinj : Function.Injective α := fun s t hst => by
    have h1 : a s = a t := by rw [← hΓ s, ← hΓ t]; exact congrArg π hst
    have h2 : ((2 * (s : ℝ) - 1 : ℝ) : ℂ) = ((2 * (t : ℝ) - 1 : ℝ) : ℂ) :=
      congrArg (fun q : moebiusBandIn (closedBall (0 : ℂ) 1) =>
        ((q : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)) h1
    exact Subtype.ext (by linarith [Complex.ofReal_injective h2])
  obtain ⟨β', hβb, hh⟩ := hb.exists_homotopic_of_injective α hinj hxb hyb ⟨β, hβ', hαβ⟩
  -- project to the band
  have key := fst_eq_of_homotopic_moebiusBandIn (α.map hπ.continuous) (β'.map hπ.continuous)
    (hh.map ⟨π, hπ.continuous⟩) (fun t => by
      change (π (Γ t) : closedBall (0 : ℂ) 1 × Circle).2 = 1
      rw [hΓ t]
      rfl)
    (fun t => (hbD (β' t)).1 (hβb t))
  rw [hx, hΓ 1] at key
  have key' : (((2 * ((0 : I) : ℝ) - 1 : ℝ) : ℂ)) = (((2 * ((1 : I) : ℝ) - 1 : ℝ) : ℂ)) := key
  norm_num at key'

end Manifold3
