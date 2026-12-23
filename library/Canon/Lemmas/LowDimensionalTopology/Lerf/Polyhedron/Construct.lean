/-
Outer families of half-spaces for hulls of cobounded sets.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.HullProduct
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Covector
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Outer polyhedra of cobounded hulls

Let a group act properly on hyperbolic 3-space, the points between two orbit points staying near
the orbit, and let `S` be an invariant set near the orbit with the base point in it.  For every
`η > 0` there is an invariant family of half-spaces of the Klein model, locally finite in the
ball, each holding the closed hull of `S` in its interior, whose intersection lies within `η` of
the hull and has no further ideal points.

The shell of points at distance `η` from the hull is cobounded, so finitely many separating
half-spaces and their translates cover it; a segment from the base point out of the
`η`-neighbourhood crosses the shell.

## Main results

* `LowDimensionalTopology.Polyhedron.exists_dist_le_of_mem_hullPoints`: the hull stays near the orbit.
* `LowDimensionalTopology.Polyhedron.apply_mem_hullPoints_image`: the hull is equivariant.
* `LowDimensionalTopology.Polyhedron.IsOuterFamily`, `LowDimensionalTopology.Polyhedron.exists_isOuterFamily`
-/

open Real Set Metric Metric.FourPoint Hyperbolic Hyperbolic.UpperHalfSpace
open scoped RealInnerProductSpace Topology

noncomputable section

namespace LowDimensionalTopology.Polyhedron

/-- The points whose Klein coordinates lie in the closed hull of those of `S`. -/
def hullPoints (S : Set UpperHalfSpace) : Set UpperHalfSpace :=
  klein ⁻¹' closure (convexHull ℝ (klein '' S))

/-- The hull is closed. -/
theorem isClosed_hullPoints (S : Set UpperHalfSpace) : IsClosed (hullPoints S) :=
  isClosed_closure.preimage lipschitzWith_klein.continuous

/-- A set is in its hull. -/
theorem subset_hullPoints (S : Set UpperHalfSpace) : S ⊆ hullPoints S := fun _ hs =>
  subset_closure (subset_convexHull ℝ _ (mem_image_of_mem klein hs))

/-- A linear bound on a set holds on its closed convex hull. -/
theorem inner_le_of_mem_closure_convexHull {a : EuclideanSpace ℝ (Fin 3)}
    {s : Set (EuclideanSpace ℝ (Fin 3))} {b : ℝ} (h : ∀ y ∈ s, ⟪a, y⟫ ≤ b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ closure (convexHull ℝ s)) : ⟪a, x⟫ ≤ b := by
  have hc : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | ⟪a, y⟫ ≤ b} :=
    convex_halfSpace_le ⟨fun v w => inner_add_right a v w,
      fun c v => real_inner_smul_right a v c⟩ b
  have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 3) | ⟪a, y⟫ ≤ b} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  exact closure_minimal (convexHull_min h hc) hcl hx

/-- A closed convex set containing the centre is separated from any other point by a covector
with a margin. -/
theorem exists_covector_of_notMem {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : Convex ℝ K) (hKc : IsClosed K)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ K) :
    ∃ a : EuclideanSpace ℝ (Fin 3), ∃ c > 0, 1 < ⟪a, x⟫ ∧ ∀ y ∈ K, ⟪a, y⟫ ≤ 1 - c := by
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point hK hKc hx
  have hu : 0 < u := by simpa using hfu 0 h0
  set m := (u + f x) / 2 with hm
  have hum : u < m := by rw [hm]; linarith
  have hm0 : 0 < m := hu.trans hum
  refine ⟨m⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm f, 1 - u / m,
    sub_pos.2 ((div_lt_one hm0).2 hum), ?_, fun y hy => ?_⟩
  · rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, inv_mul_eq_div,
      lt_div_iff₀ hm0, hm]
    linarith
  · rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, inv_mul_eq_div, sub_sub_cancel]
    exact div_le_div_of_nonneg_right (hfu y hy).le hm0.le

/-- A point of the unit sphere in the closed hull of a set of Klein coordinates is in the closure
of the set. -/
theorem mem_closure_of_norm_eq_one {S : Set UpperHalfSpace} {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1)
    (h : u ∈ closure (convexHull ℝ (klein '' S))) : u ∈ closure (klein '' S) := by
  by_contra hn
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ y ∈ klein '' S, ε ≤ dist u y := by
    simpa [Metric.mem_closure_iff] using hn
  have hbound : ∀ y ∈ klein '' S, ⟪u, y⟫ ≤ 1 - ε ^ 2 / 2 := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 := hball _ (mem_image_of_mem klein hp)
    rw [dist_eq_norm] at h1
    have h2 := pow_le_pow_left₀ hε.le h1 2
    rw [norm_sub_sq_real, hu] at h2
    nlinarith [norm_klein_lt_one p, norm_nonneg (klein p)]
  have h3 := inner_le_of_mem_closure_convexHull hbound h
  rw [real_inner_self_eq_norm_sq, hu] at h3
  nlinarith

/-- The Klein coordinates of points at bounded distance are close near the sphere. -/
theorem norm_klein_sub_sq_le (p q : UpperHalfSpace) :
    ‖klein p - klein q‖ ^ 2 ≤ 2 * cosh (dist p q) / toHyperboloid p 0 := by
  have hP := toHyperboloid_zero_pos p
  have hQ := one_le_toHyperboloid_zero q
  rw [norm_sub_sq_real, norm_klein_sq, norm_klein_sq, inner_klein]
  have h1 : 2 * cosh (dist p q) / (toHyperboloid p 0 * toHyperboloid q 0) ≤
      2 * cosh (dist p q) / toHyperboloid p 0 :=
    div_le_div_of_nonneg_left (by positivity) hP (le_mul_of_one_le_right hP.le hQ)
  have h2 : 0 ≤ 1 / toHyperboloid p 0 ^ 2 := by positivity
  have h3 : 0 ≤ 1 / toHyperboloid q 0 ^ 2 := by positivity
  linarith [mul_div_assoc 2 (cosh (dist p q)) (toHyperboloid p 0 * toHyperboloid q 0)]

/-- A point of the sphere adherent to a set is adherent to every set at bounded distance. -/
theorem mem_closure_of_forall_exists_dist_le {S T : Set UpperHalfSpace} {d : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (h : u ∈ closure (klein '' S)) (hd : ∀ s ∈ S, ∃ t ∈ T, dist s t ≤ d) :
    u ∈ closure (klein '' T) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcont : Continuous fun r : ℝ => r + √(2 * cosh d * √(1 - (1 - r) ^ 2)) := by fun_prop
  obtain ⟨r, ⟨hrε, hr1⟩, hr0 : 0 < r⟩ :=
    ((((hcont.tendsto 0).eventually_lt_const (by simpa using hε)).and
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  obtain ⟨_, ⟨p, hp, rfl⟩, hup⟩ := Metric.mem_closure_iff.1 h r hr0
  obtain ⟨q, hq, hpq⟩ := hd p hp
  refine ⟨klein q, ⟨q, hq, rfl⟩, lt_of_le_of_lt ((dist_triangle u (klein p) (klein q)).trans
    (add_le_add hup.le ?_)) hrε⟩
  have hP := toHyperboloid_zero_pos p
  have hnorm : 1 - r ≤ ‖klein p‖ := by
    rw [dist_eq_norm] at hup
    linarith [norm_sub_norm_le u (klein p)]
  have hsq : (1 / toHyperboloid p 0) ^ 2 ≤ 1 - (1 - r) ^ 2 := by
    have := norm_klein_sq p
    rw [one_div_pow]
    nlinarith
  rw [dist_eq_norm]
  refine Real.le_sqrt_of_sq_le ((norm_klein_sub_sq_le p q).trans ?_)
  rw [div_eq_mul_one_div _ (toHyperboloid p 0)]
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (cosh_le_cosh.2 (abs_le_abs_of_nonneg dist_nonneg hpq)) two_pos.le)
    ((Real.le_sqrt (by positivity) ((sq_nonneg _).trans hsq)).2 hsq) (by positivity) (by positivity)

variable {G : Type*} [Group G] {ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {S : Set UpperHalfSpace} {R d η : ℝ}

/-- The closed hull of a set near an orbit whose segments stay near it is near the orbit. -/
theorem exists_dist_le_of_mem_hullPoints
    (hR : ∀ g h : G, ∀ x, dist (ρ g basePoint) x + dist x (ρ h basePoint) =
      dist (ρ g basePoint) (ρ h basePoint) → ∃ k, dist x (ρ k basePoint) ≤ R)
    (hd : ∀ s ∈ S, ∃ g, dist s (ρ g basePoint) ≤ d) :
    ∃ R' : ℝ, ∀ x ∈ hullPoints S, ∃ g, dist x (ρ g basePoint) ≤ R' := by
  refine ⟨14 + 2 * d + 6 + R, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := exists_product_le_of_mem_closure_convexHull hx
  obtain ⟨ga, hga⟩ := hd a ha
  obtain ⟨gb, hgb⟩ := hd b hb
  have happ : ∀ (g : G) (y : UpperHalfSpace), ρ g (ρ g⁻¹ y) = y := fun g y => by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hseg : ∀ a b : UpperHalfSpace, ∃ f : ℝ → UpperHalfSpace, f 0 = a ∧ f (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (f s) (f t) = |s - t| := fun a b =>
    let ⟨f, hf, h0, h1⟩ := exists_isometry_geodesic a b
    ⟨f, h0, h1, fun s _ t _ => by rw [hf.dist_eq, Real.dist_eq]⟩
  have hmove : ∀ {g : G} {y : UpperHalfSpace}, dist y (ρ g basePoint) ≤ d →
      dist (ρ g⁻¹ y) basePoint ≤ d := fun {g y} h => by
    rwa [← (ρ g).dist_eq, happ]
  obtain ⟨k, -, hk⟩ := exists_near_orbit_of_product_le (φ := ρ) (o := basePoint) (B := ⊤) (R := R)
    (c := 14)
    dist_add_dist_le_max hseg (fun g _ h _ f h0 h1 hf t ht => by
      obtain ⟨k, hk⟩ := hR g h (f t) (by
        have e1 := hf 0 ⟨le_rfl, dist_nonneg⟩ t ht
        have e2 := hf t ht _ ⟨dist_nonneg, le_rfl⟩
        rw [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at e1
        rw [h1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at e2
        rw [e1, e2]
        ring)
      exact ⟨k, Subgroup.mem_top _, hk⟩)
    (Subgroup.mem_top ga) (Subgroup.mem_top gb) (hmove hga) (hmove hgb)
    (by rw [happ, happ]; exact hab)
  exact ⟨k, hk⟩

/-- The hull is equivariant under every isometry. -/
theorem apply_mem_hullPoints_image (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) {S : Set UpperHalfSpace}
    {x : UpperHalfSpace} (hx : x ∈ hullPoints S) :
    g x ∈ hullPoints (g '' S) := by
  by_contra hn
  obtain ⟨f, u, hfu, hux⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hn
  set a := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm f with ha
  have hf : ∀ y : EuclideanSpace ℝ (Fin 3), f y = ⟪a, y⟫ := fun y => by
    rw [ha, InnerProductSpace.toDual_symm_apply]
  set M := lorentzMap g.symm ![u, a 0, a 1, a 2]
  have hM : ∀ y : UpperHalfSpace, lorentz (toHyperboloid y) M =
      toHyperboloid (g y) 0 * (⟪a, klein (g y)⟫ - u) := fun y => by
    have h := lorentz_lorentzMap g.symm (toHyperboloid (g y)) ![u, a 0, a 1, a 2]
    rw [lorentzMap_toHyperboloid, g.symm_apply_apply] at h
    rw [h, lorentz_toHyperboloid_eq]
    have e : WithLp.toLp 2 ![a 0, a 1, a 2] = a := PiLp.ext fun i => by fin_cases i <;> rfl
    simp [e]
  have hle : ∀ y ∈ klein '' S, ⟪WithLp.toLp 2 ![M 1, M 2, M 3], y⟫ ≤ M 0 := by
    rintro _ ⟨y, hy, rfl⟩
    have h := hfu _ (subset_hullPoints _ (mem_image_of_mem g hy))
    rw [hf] at h
    have h2 := hM y
    rw [lorentz_toHyperboloid_eq] at h2
    nlinarith [toHyperboloid_zero_pos y, toHyperboloid_zero_pos (g y)]
  have h1 := inner_le_of_mem_closure_convexHull hle hx
  have h2 := hM x
  rw [lorentz_toHyperboloid_eq] at h2
  rw [hf] at hux
  nlinarith [toHyperboloid_zero_pos x, toHyperboloid_zero_pos (g x)]

/-- The hull of an invariant set is invariant. -/
theorem mem_hullPoints_apply (hinv : ∀ g, ∀ s ∈ S, ρ g s ∈ S) (g : G) {x : UpperHalfSpace}
    (hx : x ∈ hullPoints S) : ρ g x ∈ hullPoints S :=
  closure_mono (convexHull_mono (image_mono (image_subset_iff.2 fun s hs => hinv g s hs)))
    (apply_mem_hullPoints_image (ρ g) hx)

/-- A family of covectors whose half-spaces `⟪a, ·⟫ ≤ 1` cut out an invariant polyhedron within
`η` of the hull of `S`: the planes meet the ball and miss the closed hull, those that come near
the centre are finitely many, and the polyhedron has no ideal points beside those of `S`. -/
structure IsOuterFamily (ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (S : Set UpperHalfSpace)
    (η : ℝ) (A : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  one_lt_norm : ∀ a ∈ A, 1 < ‖a‖
  finite_le_norm : ∀ r : ℝ, 1 < r → {a ∈ A | r ≤ ‖a‖}.Finite
  inner_lt_one : ∀ a ∈ A, ∀ x ∈ closure (convexHull ℝ (klein '' S)), ⟪a, x⟫ < 1
  exists_transport : ∀ g, ∀ a ∈ A, ∃ a' ∈ A, ∀ p, ∃ k > 0,
    ⟪a', klein (ρ g p)⟫ - 1 = k * (⟪a, klein p⟫ - 1)
  mem_closure : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → (∀ a ∈ A, ⟪a, u⟫ ≤ 1) →
    u ∈ closure (klein '' S)
  exists_dist_le : ∀ p, (∀ a ∈ A, ⟪a, klein p⟫ ≤ 1) → ∃ q ∈ hullPoints S, dist p q ≤ η

/-- The polyhedron of an outer family is invariant. -/
theorem IsOuterFamily.forall_inner_le_one_apply {A : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsOuterFamily ρ S η A)
    (g : G) (p : UpperHalfSpace) :
    (∀ a ∈ A, ⟪a, klein (ρ g p)⟫ ≤ 1) ↔ ∀ a ∈ A, ⟪a, klein p⟫ ≤ 1 := by
  have key : ∀ (g : G) (p : UpperHalfSpace), (∀ a ∈ A, ⟪a, klein (ρ g p)⟫ ≤ 1) →
      ∀ a ∈ A, ⟪a, klein p⟫ ≤ 1 := fun g p hp a ha => by
    obtain ⟨a', ha', hk⟩ := h.exists_transport g a ha
    obtain ⟨k, hk0, e⟩ := hk p
    nlinarith [hp a' ha']
  refine ⟨key g p, fun hp => key g⁻¹ (ρ g p) ?_⟩
  rwa [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]

/-- **Outer polyhedra exist within every distance of the hull.** -/
theorem exists_isOuterFamily
    (hfin : ∀ r : ℝ, {g : G | dist basePoint (ρ g basePoint) ≤ r}.Finite)
    (hR : ∀ g h : G, ∀ x, dist (ρ g basePoint) x + dist x (ρ h basePoint) =
      dist (ρ g basePoint) (ρ h basePoint) → ∃ k, dist x (ρ k basePoint) ≤ R)
    (ho : basePoint ∈ S) (hinv : ∀ g, ∀ s ∈ S, ρ g s ∈ S)
    (hd : ∀ s ∈ S, ∃ g, dist s (ρ g basePoint) ≤ d) (hη : 0 < η) :
    ∃ A : Set (EuclideanSpace ℝ (Fin 3)), IsOuterFamily ρ S η A := by
  classical
  obtain ⟨R', hR'⟩ := exists_dist_le_of_mem_hullPoints hR hd
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ closure (convexHull ℝ (klein '' S)) :=
    klein_basePoint ▸ subset_hullPoints S ho
  have happ : ∀ (g : G) (y : UpperHalfSpace), ρ g (ρ g⁻¹ y) = y := fun g y => by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hne : (hullPoints S).Nonempty := ⟨_, subset_hullPoints S ho⟩
  have himg : ∀ g, ρ g '' hullPoints S = hullPoints S := fun g => by
    refine subset_antisymm (image_subset_iff.2 fun x hx => mem_hullPoints_apply hinv g hx)
      fun x hx => ⟨ρ g⁻¹ x, mem_hullPoints_apply hinv _ hx, happ g x⟩
  -- the compact part of the shell and its finitely many separating covectors
  set C := {x : UpperHalfSpace | infDist x (hullPoints S) = η} ∩ closedBall basePoint (η + R')
  have hCc : IsCompact C :=
    (isCompact_closedBall _ _).inter_left
      (isClosed_eq (continuous_infDist_pt _) continuous_const)
  have hsep : ∀ x ∈ C, ∃ a : EuclideanSpace ℝ (Fin 3), ∃ c > 0, 1 < ⟪a, klein x⟫ ∧
      ∀ y ∈ closure (convexHull ℝ (klein '' S)), ⟪a, y⟫ ≤ 1 - c := by
    intro x hx
    refine exists_covector_of_notMem (convex_convexHull ℝ _).closure isClosed_closure h0
      fun h => ?_
    have h1 : infDist x (hullPoints S) = η := hx.1
    rw [infDist_zero_of_mem (s := hullPoints S) h] at h1
    linarith
  choose! α c hc hα1 hαK using hsep
  obtain ⟨t, htC, htcover⟩ := hCc.elim_nhds_subcover (fun x => {y | 1 < ⟪α x, klein y⟫})
    fun x hx => (isOpen_lt continuous_const
      (continuous_const.inner lipschitzWith_klein.continuous)).mem_nhds (hα1 x hx)
  have hS : ∀ x ∈ t, ∀ s ∈ S, ⟪α x, klein s⟫ ≤ 1 - c x := fun x hx s hs =>
    hαK x (htC x hx) _ (subset_hullPoints S hs)
  have hlt : ∀ x ∈ t, ∀ g, ⟪α x, klein ((ρ g).symm basePoint)⟫ < 1 := fun x hx g => by
    have := hS x hx _ (hinv g⁻¹ _ ho)
    rw [map_inv] at this
    exact this.trans_lt (by linarith [hc x (htC x hx)])
  set A := {b : EuclideanSpace ℝ (Fin 3) | ∃ g : G, ∃ x ∈ t, b = covectorMap (ρ g) (α x)}
  have hpos : ∀ x ∈ t, ∀ g p,
      0 < toHyperboloid p 0 / (toHyperboloid (ρ g p) 0 * lorentzMap (ρ g) (covectorVec (α x)) 0) :=
    fun x hx g p => div_pos (toHyperboloid_zero_pos p)
      (mul_pos (toHyperboloid_zero_pos _) (lorentzMap_covectorVec_zero_pos (hlt x hx g)))
  have hnear : ∀ p, (∀ a ∈ A, ⟪a, klein p⟫ ≤ 1) → ∃ q ∈ hullPoints S, dist p q ≤ η := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := (isClosed_hullPoints S).exists_infDist_eq_dist hne p
    refine ⟨q, hq, hpq ▸ le_of_not_gt fun hlt' => ?_⟩
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_isometry_geodesic basePoint p
    obtain ⟨s, hs, hsη⟩ : η ∈ (fun s => infDist (γ s) (hullPoints S)) ''
        Icc 0 (dist basePoint p) := by
      refine intermediate_value_Icc dist_nonneg
        ((continuous_infDist_pt _).comp hγ.continuous).continuousOn ⟨?_, ?_⟩
      · show infDist (γ 0) (hullPoints S) ≤ η
        rw [hγ0, infDist_zero_of_mem (subset_hullPoints S ho)]
        exact hη.le
      · show η ≤ infDist (γ (dist basePoint p)) (hullPoints S)
        rw [hγ1]
        exact hlt'.le
    simp only at hsη
    obtain ⟨k, hk, hxk⟩ := (isClosed_hullPoints S).exists_infDist_eq_dist hne (γ s)
    obtain ⟨g, hg⟩ := hR' k hk
    have hyC : ρ g⁻¹ (γ s) ∈ C := by
      refine ⟨?_, ?_⟩
      · rw [mem_ofPred_eq, ← himg g⁻¹, infDist_image (ρ g⁻¹).isometry, hsη]
      · rw [mem_closedBall, ← (ρ g).dist_eq, happ]
        linarith [dist_triangle (γ s) k (ρ g basePoint)]
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (htcover hyC)
    have h := inner_covectorMap_sub_one (hlt x hx g) (ρ g⁻¹ (γ s))
    have hk0 := hpos x hx g (ρ g⁻¹ (γ s))
    rw [happ] at h hk0
    have hgt : 1 < ⟪covectorMap (ρ g) (α x), klein (γ s)⟫ := by
      simp only [mem_ofPred_eq] at hxy
      nlinarith
    have hseg : klein (γ s) ∈ segment ℝ (klein basePoint) (klein p) :=
      klein_mem_segment_of_between (by
        conv_lhs => rw [← hγ0, ← hγ1]
        rw [hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (by linarith [hs.1]), abs_of_nonpos (by linarith [hs.2])]
        ring)
    refine absurd ((convex_halfSpace_le ⟨fun v w => inner_add_right _ v w,
      fun r v => real_inner_smul_right _ v r⟩ 1).segment_subset ?_ ?_ hseg) (not_le.2 hgt)
    · simp [klein_basePoint]
    · exact hp _ ⟨g, x, hx, rfl⟩
  refine ⟨A, ?_, ?_, ?_, ?_, fun u hu h => ?_, hnear⟩
  · rintro _ ⟨g, x, hx, rfl⟩
    have h := inner_covectorMap_sub_one (hlt x hx g) x
    have hx1 := hα1 x (htC x hx)
    have h1 : 1 < ⟪covectorMap (ρ g) (α x), klein (ρ g x)⟫ := by nlinarith [hpos x hx g x]
    nlinarith [real_inner_le_norm (covectorMap (ρ g) (α x)) (klein (ρ g x)),
      norm_klein_lt_one (ρ g x), norm_nonneg (covectorMap (ρ g) (α x)), norm_nonneg (klein (ρ g x))]
  · intro r hr
    set M := 2 * (r ^ 2 / (r ^ 2 - 1)) with hM
    refine (t.finite_toSet.biUnion fun x _ =>
      (hfin (2 * (sinh M * √(‖α x‖ ^ 2 - 1) / c x))).image
        fun g => covectorMap (ρ g) (α x)).subset ?_
    rintro _ ⟨⟨g, x, hx, rfl⟩, hb⟩
    refine mem_biUnion hx ⟨g, ?_, rfl⟩
    set b := covectorMap (ρ g) (α x)
    have hb0 : 0 < ‖b‖ := by linarith
    obtain ⟨p, hp⟩ := exists_klein_eq (v := (‖b‖ ^ 2)⁻¹ • b) (by
      rw [norm_smul, norm_inv, norm_pow, norm_norm]
      field_simp
      linarith)
    have hbp : ⟪b, klein p⟫ = 1 := by
      rw [hp, real_inner_smul_right, real_inner_self_eq_norm_sq,
        inv_mul_cancel₀ (by positivity)]
    have hr1 : 0 < r ^ 2 - 1 := by nlinarith
    have hpM : dist p basePoint ≤ M := by
      have hP := one_le_toHyperboloid_zero p
      have hn := norm_klein_sq p
      rw [hp, norm_smul, norm_inv, norm_pow, norm_norm] at hn
      have hn2 : 1 / toHyperboloid p 0 ^ 2 = 1 - 1 / ‖b‖ ^ 2 := by
        field_simp at hn ⊢
        linarith
      have h2 : toHyperboloid p 0 ^ 2 ≤ r ^ 2 / (r ^ 2 - 1) := by
        have hle : 1 - 1 / r ^ 2 ≤ 1 / toHyperboloid p 0 ^ 2 := by
          rw [hn2]
          exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by linarith) hb 2)) _
        rw [le_div_iff₀ hr1]
        field_simp at hle
        linarith
      have h3 : dist basePoint p ≤ 2 * toHyperboloid p 0 := by
        rw [toHyperboloid_zero_eq, cosh_eq]
        linarith [Real.add_one_le_exp (dist basePoint p), Real.exp_pos (-dist basePoint p)]
      rw [dist_comm, hM]
      nlinarith
    have hq : ⟪α x, klein (ρ g⁻¹ p)⟫ = 1 := by
      have h := inner_covectorMap_sub_one (hlt x hx g) (ρ g⁻¹ p)
      rw [happ, hbp, sub_self, eq_comm, mul_eq_zero, sub_eq_zero] at h
      refine h.resolve_left ?_
      have := hpos x hx g (ρ g⁻¹ p)
      rw [happ] at this
      exact this.ne'
    have h := cosh_dist_mul_le hq ((ρ g⁻¹).dist_eq p basePoint ▸ hpM)
      (hS x hx _ (hinv g⁻¹ _ ho))
    show dist basePoint (ρ g basePoint) ≤ _
    have hd2 : dist basePoint (ρ g basePoint) = dist basePoint (ρ g⁻¹ basePoint) := by
      rw [← (ρ g⁻¹).dist_eq, ← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        dist_comm]
      rfl
    rw [hd2]
    have hcx := hc x (htC x hx)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_div_iff₀ hcx).2 h) two_pos.le)
    rw [cosh_eq]
    linarith [Real.add_one_le_exp (dist basePoint (ρ g⁻¹ basePoint)),
      Real.exp_pos (-dist basePoint (ρ g⁻¹ basePoint))]
  · rintro _ ⟨g, x, hx, rfl⟩ y hy
    have hN := lorentzMap_covectorVec_zero_pos (hlt x hx g)
    set m := Real.exp (-dist basePoint (ρ g basePoint)) /
      lorentzMap (ρ g) (covectorVec (α x)) 0 with hm
    have hbound : ∀ z ∈ klein '' S, ⟪covectorMap (ρ g) (α x), z⟫ ≤ 1 - m * c x := by
      rintro _ ⟨s, hs, rfl⟩
      have h := inner_covectorMap_sub_one (hlt x hx g) (ρ g⁻¹ s)
      have hk : m ≤ toHyperboloid (ρ g⁻¹ s) 0 / (toHyperboloid (ρ g (ρ g⁻¹ s)) 0 *
          lorentzMap (ρ g) (covectorVec (α x)) 0) := by
        rw [← div_div, hm]
        exact div_le_div_of_nonneg_right (exp_neg_le_toHyperboloid_div _ _) hN.le
      rw [happ] at h hk
      have hm0 : 0 < m := div_pos (Real.exp_pos _) hN
      have hs' := hS x hx _ (hinv g⁻¹ s hs)
      have hcx := hc x (htC x hx)
      nlinarith [mul_le_mul hk (show c x ≤ 1 - ⟪α x, klein (ρ g⁻¹ s)⟫ by linarith) hcx.le
        (hm0.le.trans hk)]
    have := inner_le_of_mem_closure_convexHull hbound hy
    nlinarith [hc x (htC x hx), div_pos (Real.exp_pos (-dist basePoint (ρ g basePoint))) hN]
  · rintro g _ ⟨g', x, hx, rfl⟩
    refine ⟨covectorMap (ρ (g * g')) (α x), ⟨_, x, hx, rfl⟩, fun p => ?_⟩
    have e1 := inner_covectorMap_sub_one (hlt x hx (g * g')) (ρ g'⁻¹ p)
    have e2 := inner_covectorMap_sub_one (hlt x hx g') (ρ g'⁻¹ p)
    have k1 := hpos x hx (g * g') (ρ g'⁻¹ p)
    have k2 := hpos x hx g' (ρ g'⁻¹ p)
    rw [happ] at e2 k2
    rw [map_mul, IsometryEquiv.mul_apply, happ, ← map_mul] at e1 k1
    refine ⟨_, div_pos k1 k2, ?_⟩
    rw [e1, e2, ← mul_assoc, div_mul_cancel₀ _ k2.ne']
  · have hin : u ∈ closure (klein '' {p : UpperHalfSpace | ∀ a ∈ A, ⟪a, klein p⟫ ≤ 1}) := by
      have hlim : Filter.Tendsto (fun r : ℝ => r • u) (𝓝[<] 1) (𝓝 u) :=
        (Continuous.tendsto' (by fun_prop) 1 u (one_smul _ u)).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin,
        (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
        with r (hr1 : r < 1) hr0
      obtain ⟨p, hp⟩ := exists_klein_eq (v := r • u) (by
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
      refine ⟨p, fun a ha => ?_, hp⟩
      rw [hp, real_inner_smul_right]
      nlinarith [h a ha]
    refine mem_closure_of_norm_eq_one hu (closure_closure.subset (closure_mono ?_
      (mem_closure_of_forall_exists_dist_le hu hin hnear)))
    rintro _ ⟨q, hq, rfl⟩
    exact hq

end LowDimensionalTopology.Polyhedron
