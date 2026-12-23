/-
Walls from Jordan curves of the Riemann sphere and their cocompactness.
-/
import Canon.Hyperbolic.LimitSet
import Canon.Lemmas.Hyperbolic.VisualSphere.OnePoint
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere
import Canon.Lemmas.SurfaceSubgroups.Walls.Orbits

/-!
# Walls from limit curves

A Jordan curve of the Riemann sphere that has two points on different sides gives a wall that
separates the corresponding points of the sphere of null directions. An isometry that preserves
the curve preserves or exchanges its sides. The wall is cocompact as soon as a group that
preserves the curve moves all geodesics with both ends on the curve into a compact set, since a
point that sees two points of the curve at visual distance at least `ε` is within
`arcosh (1 / ε)` of the geodesic between them.

* `SurfaceSubgroups.Walls.exists_jordan_wall`: the wall.
* `SurfaceSubgroups.Walls.exists_dist_geodesic_le`: the nearby point of the geodesic.
* `SurfaceSubgroups.Walls.isCocompactWall_of_geodesics`: the criterion.
* `SurfaceSubgroups.Walls.image_idealHomeo_limitSet`: limit sets are invariant.
-/

open Set Metric Filter Topology
open scoped OnePoint

namespace SurfaceSubgroups.Walls

open Hyperbolic UpperHalfSpace

/-- A homeomorphism that preserves the frontier of a wall with connected sides preserves or
exchanges the sides. -/
theorem image_eq_or_eq_outside {U : Set IdealSphere} (hU : IsWallSide U)
    (hc : IsPreconnected U) (hc' : IsPreconnected (outside U)) (f : IdealSphere ≃ₜ IdealSphere)
    (hf : f '' frontier U = frontier U) : f '' U = U ∨ f '' U = outside U := by
  have hcompl : f '' U ∪ f '' outside U = U ∪ outside U := by
    rw [← image_union, ← hU.compl_frontier, f.image_compl, hf]
  have key : ∀ A : Set IdealSphere, IsPreconnected A → A ⊆ U ∪ outside U →
      A ⊆ U ∨ A ⊆ outside U := fun A hA hAs =>
    hA.subset_or_subset hU.isOpen (isOpen_outside U) (disjoint_outside U) hAs
  have hdisj : ∀ x, x ∈ f '' U → x ∉ f '' outside U := fun x hx hx' =>
    Set.disjoint_left.1 ((disjoint_image_iff f.injective).2 (disjoint_outside U)) hx hx'
  rcases key _ (hc.image f f.continuous.continuousOn) (hcompl ▸ subset_union_left) with h | h <;>
    rcases key _ (hc'.image f f.continuous.continuousOn) (hcompl ▸ subset_union_right) with h' | h'
  · obtain ⟨x, hx⟩ := hU.outside_nonempty
    have hx' : x ∈ f '' U ∪ f '' outside U := hcompl ▸ Or.inr hx
    exact absurd hx (Set.disjoint_left.1 (disjoint_outside U) (hx'.elim (@h x) (@h' x)))
  · refine Or.inl (subset_antisymm h fun x hx => ?_)
    rcases (hcompl ▸ Or.inl hx : x ∈ f '' U ∪ f '' outside U) with hx' | hx'
    · exact hx'
    · exact absurd (h' hx') (Set.disjoint_left.1 (disjoint_outside U) hx)
  · refine Or.inr (subset_antisymm h fun x hx => ?_)
    rcases (hcompl ▸ Or.inr hx : x ∈ f '' U ∪ f '' outside U) with hx' | hx'
    · exact hx'
    · exact absurd hx (Set.disjoint_left.1 (disjoint_outside U) (h' hx'))
  · obtain ⟨x, hx⟩ := hU.nonempty
    have hx' : x ∈ f '' U ∪ f '' outside U := hcompl ▸ Or.inl hx
    exact absurd (hx'.elim (@h x) (@h' x)) (Set.disjoint_left.1 (disjoint_outside U) hx)

/-- A Jordan curve with two points in different components of its complement gives a wall
separating them. -/
theorem exists_jordan_wall {J : Set (OnePoint ℂ)} (hJ : Surface.IsSimpleClosedCurve J)
    {p q : OnePoint ℂ} (hp : p ∉ J) (hq : q ∉ J)
    (hpq : connectedComponentIn Jᶜ p ≠ connectedComponentIn Jᶜ q) :
    ∃ U, IsWallSide U ∧ IsPreconnected U ∧ IsPreconnected (outside U) ∧
      frontier U = toIdealSphere '' J ∧ toIdealSphere p ∈ U ∧ toIdealSphere q ∈ outside U := by
  obtain ⟨U, V, hU, hV, hUc, hVc, hUV, hunion, hfU, hfV⟩ :=
    Kleinian.Uniformisation.exists_jordan_pair hJ
  have hUp : IsPreconnected U := hUc.isPathConnected.isConnected.isPreconnected
  have hVp : IsPreconnected V := hVc.isPathConnected.isConnected.isPreconnected
  have key : ∀ A B : Set (OnePoint ℂ), IsOpen A → IsOpen B → IsPreconnected A →
      IsPreconnected B → Disjoint A B → A ∪ B = Jᶜ → frontier A = J → frontier B = J →
      p ∈ A → ∃ U, IsWallSide U ∧ IsPreconnected U ∧ IsPreconnected (outside U) ∧
        frontier U = toIdealSphere '' J ∧ toIdealSphere p ∈ U ∧ toIdealSphere q ∈ outside U := by
    intro A B hA hB hAp hBp hAB hu hfA hfB hpA
    have hqB : q ∈ B := ((hu ▸ hq : q ∈ A ∪ B)).resolve_left fun hqA =>
      hpq (connectedComponentIn_eq
        (hAp.subset_connectedComponentIn hpA (hu ▸ subset_union_left) hqA))
    have hJc : IsPreconnected J := by
      obtain ⟨γ, hγ, rfl⟩ := hJ
      exact isPreconnected_range hγ.continuous
    have hC : (toIdealSphere '' A ∪ toIdealSphere '' B)ᶜ = toIdealSphere '' J := by
      rw [← image_union, ← toIdealSphere.image_compl, hu, compl_compl]
    have hcl : ∀ A : Set (OnePoint ℂ), frontier A = J →
        toIdealSphere '' J ⊆ closure (toIdealSphere '' A) := fun A h => by
      rw [← toIdealSphere.image_closure, ← h]
      exact image_mono frontier_subset_closure
    obtain ⟨hw, hout, hfr⟩ := isWallSide_of_disjoint (toIdealSphere.isOpenMap _ hA)
      (toIdealSphere.isOpenMap _ hB) ⟨_, mem_image_of_mem _ hpA⟩ ⟨_, mem_image_of_mem _ hqB⟩
      ((disjoint_image_iff toIdealSphere.injective).2 hAB) hC (hcl A hfA) (hcl B hfB)
      (hJc.image _ toIdealSphere.continuous.continuousOn)
    exact ⟨_, hw, hAp.image _ toIdealSphere.continuous.continuousOn,
      hout.symm ▸ hBp.image _ toIdealSphere.continuous.continuousOn, hfr,
      mem_image_of_mem _ hpA, hout.symm ▸ mem_image_of_mem _ hqB⟩
  rcases (hunion ▸ hp : p ∈ U ∪ V) with h | h
  · exact key U V hU hV hUp hVp hUV hunion hfU hfV h
  · exact key V U hV hU hVp hUp hUV.symm (by rw [union_comm, hunion]) hfV hfU h

/-- A point that sees `a` and `b` at visual distance `v > 0` is at a distance with hyperbolic
cosine `1 / v` from a point of the geodesic between them. -/
theorem exists_dist_geodesic_le {x : UpperHalfSpace} {a b : IdealSphere}
    (h : 0 < visualDist x a b) :
    ∃ y, visualDist y a b = 1 ∧ Real.cosh (dist x y) = 1 / visualDist x a b := by
  have ha := visualHeight_pos x a
  have hb := visualHeight_pos x b
  set v := visualDist x a b
  set P := visualHeight x a with hP
  set Q := visualHeight x b with hQ
  set D := -lorentz (sphereNullVector a) (sphereNullVector b) with hD
  have hv : v ^ 2 = D / (2 * (P * Q)) := visualDist_sq x a b
  have hDv : D = v ^ 2 * (2 * (P * Q)) := by rw [hv]; field_simp
  have hsymm : lorentz (sphereNullVector b) (sphereNullVector a) = -D := by
    rw [hD, neg_neg, lorentz_apply, lorentz_apply]; ring
  have hsymm' : lorentz (sphereNullVector a) (sphereNullVector b) = -D := by rw [hD, neg_neg]
  set X := (2 * v)⁻¹ • (P⁻¹ • sphereNullVector a + Q⁻¹ • sphereNullVector b) with hX
  have hX1 : lorentz X X = -1 := by
    simp only [hX, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      lorentz_sphereNullVector_self, hsymm, hsymm']
    rw [hDv]
    field_simp
    ring
  obtain ⟨y, hy⟩ := exists_toHyperboloid_eq hX1 (by simp [hX, sphereNullVector]; positivity)
  have hxa : lorentz (toHyperboloid x) (sphereNullVector a) = -P := (neg_neg _).symm
  have hxb : lorentz (toHyperboloid x) (sphereNullVector b) = -Q := (neg_neg _).symm
  refine ⟨y, ?_, ?_⟩
  · have h1 : visualHeight y a = D / (2 * v * Q) := by
      rw [visualHeight, hy]
      simp only [hX, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
        lorentz_sphereNullVector_self, hsymm]
      field_simp
      ring
    have h2 : visualHeight y b = D / (2 * v * P) := by
      rw [visualHeight, hy]
      simp only [hX, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
        lorentz_sphereNullVector_self, hsymm']
      field_simp
      ring
    rw [← pow_eq_one_iff_of_nonneg (visualDist_nonneg _ _ _) two_ne_zero, visualDist_sq, h1, h2,
      hsymm', hDv]
    field_simp
  · have h3 := lorentz_toHyperboloid x y
    rw [hy] at h3
    simp only [hX, map_smul, map_add, smul_eq_mul, hxa, hxb] at h3
    rw [← neg_inj, ← h3]
    field_simp
    ring

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- A wall with connected sides is cocompact if a subgroup that preserves its frontier moves
every geodesic with both ends on the frontier into a compact set. -/
theorem isCocompactWall_of_geodesics {U : Set IdealSphere} (hU : IsWallSide U)
    (hc : IsPreconnected U) (hc' : IsPreconnected (outside U))
    {H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hH : H ≤ Γ)
    (hinv : ∀ g ∈ H, idealHomeo g '' frontier U = frontier U) {B : Set UpperHalfSpace}
    (hB : IsCompact B)
    (hgeo : ∀ y, (∃ a ∈ frontier U, ∃ b ∈ frontier U, visualDist y a b = 1) →
      ∃ g ∈ H, g y ∈ B) :
    IsCocompactWall Γ U := by
  intro ε hε
  refine ⟨cthickening (1 / ε) B, hB.cthickening, fun x ⟨a, ha, b, hb, hab⟩ => ?_⟩
  obtain ⟨y, hy, hdist⟩ := exists_dist_geodesic_le (hε.trans_le hab)
  obtain ⟨g, hg, hgy⟩ := hgeo y ⟨a, ha, b, hb, hy⟩
  refine ⟨g, hH hg, mem_cthickening_of_dist_le _ (g y) _ _ hgy ?_,
    image_eq_or_eq_outside hU hc hc' (idealHomeo g) (hinv g hg)⟩
  rw [g.dist_eq]
  calc dist x y ≤ Real.sinh (dist x y) := Real.self_le_sinh_iff.2 dist_nonneg
    _ ≤ Real.cosh (dist x y) := (Real.sinh_lt_cosh _).le
    _ = 1 / visualDist x a b := hdist
    _ ≤ 1 / ε := one_div_le_one_div_of_le hε hab

/-- A point of the Riemann sphere is in the limit set exactly when its point of the sphere of null
directions is a limit of orbit points in the projective model. -/
theorem mem_limitSet_iff_ballPoint {H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {w : OnePoint ℂ} :
    w ∈ limitSet H ↔ ∃ γ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ n, γ n ∈ H) ∧
      Tendsto (fun n => ballPoint (γ n basePoint)) atTop
        (𝓝 (toIdealSphere w : EuclideanSpace ℝ (Fin 3))) := by
  constructor
  · intro h
    have hle : idealNhds w ≤ comap ballPoint (𝓝 (toIdealSphere w : EuclideanSpace ℝ (Fin 3))) :=
      map_le_iff_le_comap.1 (tendsto_idealNhds_iff_ballPoint.1 tendsto_id)
    obtain ⟨s, hs⟩ := (𝓝 (toIdealSphere w : EuclideanSpace ℝ (Fin 3))).exists_antitone_basis
    have : ∀ n, ∃ γ, γ ∈ H ∧ ballPoint (γ basePoint) ∈ s n := fun n => by
      have hev : ∀ᶠ x in idealNhds w, ballPoint x ∈ s n :=
        hle (preimage_mem_comap (hs.mem n))
      obtain ⟨x, ⟨γ, hγ, rfl⟩, hx⟩ := (Frequently.and_eventually h hev).exists
      exact ⟨γ, hγ, hx⟩
    choose γ hγ hγs using this
    exact ⟨γ, hγ, hs.tendsto hγs⟩
  · rintro ⟨γ, hγ, hlim⟩
    exact (tendsto_idealNhds_iff_ballPoint.2 hlim).frequently
      (Frequently.of_forall fun n => ⟨γ n, hγ n, rfl⟩)

/-- The limit set of a subgroup is invariant under it. -/
theorem image_idealHomeo_limitSet {H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ H) :
    idealHomeo g '' (toIdealSphere '' limitSet H) = toIdealSphere '' limitSet H := by
  have key : ∀ g ∈ H, idealHomeo g '' (toIdealSphere '' limitSet H) ⊆
      toIdealSphere '' limitSet H := by
    rintro g hg _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨γ, hγ, hlim⟩ := mem_limitSet_iff_ballPoint.1 hw
    refine ⟨toIdealSphere.symm (idealMap g (toIdealSphere w)),
      mem_limitSet_iff_ballPoint.2 ⟨fun n => g * γ n, fun n => H.mul_mem hg (hγ n), ?_⟩,
      toIdealSphere.apply_symm_apply _⟩
    rw [toIdealSphere.apply_symm_apply]
    exact tendsto_ballPoint_apply g hlim
  refine subset_antisymm (key g hg) fun x hx => ⟨idealHomeo g⁻¹ x, key g⁻¹ (H.inv_mem hg)
    (mem_image_of_mem _ hx), ?_⟩
  rw [idealHomeo_apply, idealHomeo_apply, ← idealMap_mul, mul_inv_cancel, idealMap_one]

end SurfaceSubgroups.Walls
