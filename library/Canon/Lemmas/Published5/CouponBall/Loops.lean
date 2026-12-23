/-
Loops of the ball without a coupon and its legs can be moved to the sphere.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeValues
import Canon.Lemmas.FundamentalGroup.Generation
import Canon.Lemmas.Published5.CouponBall.Side
import Mathlib.Analysis.Convex.Contractible

/-!
# Loops of the ball without a coupon

The ball without a coupon and its legs is the union of the part outside the coupon, from which loops
move to the sphere along rays, and a part that is star-shaped about the centre.  So every loop moves
to the sphere without the marked points, and a class which vanishes there is zero.

## Main results

* `Published5.CouponModel.eq_zero_of_map_eq_zero`: a class that restricts to zero on the sphere is
  zero.
-/

open AlgebraicTopology CGP CGP.DecoratedSurface BordismB Set
open scoped Topology

noncomputable section

namespace Published5.CouponModel

/-- The points of the sphere in the directions of a path of space that avoids the centre. -/
theorem joinedIn_of_path {F : Set (ClosedOrientedManifold.sphere 2).carrier}
    {v : unitInterval → EuclideanSpace ℝ (Fin 3)} (hv : Continuous v) (h0 : ∀ s, v s ≠ 0)
    (hF : ∀ s, ∀ x : (ClosedOrientedManifold.sphere 2).carrier, x.1 = ‖v s‖⁻¹ • v s → x ∈ F)
    {x y : (ClosedOrientedManifold.sphere 2).carrier} (hx : x.1 = ‖v 0‖⁻¹ • v 0)
    (hy : y.1 = ‖v 1‖⁻¹ • v 1) : JoinedIn F x y := by
  have hn : ∀ s, ‖v s‖⁻¹ • v s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun s => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 s))]
  exact ⟨⟨⟨fun s => ⟨_, hn s⟩, ((hv.norm.inv₀ fun s => norm_ne_zero_iff.2 (h0 s)).smul
    hv).subtype_mk _⟩, Subtype.ext hx.symm, Subtype.ext hy.symm⟩, fun s => hF s _ rfl⟩

/-- The sphere without points of the great circle `y = 0` other than `(0, 0, -1)` is
path-connected. -/
theorem isPathConnected_compl {Q : Set (ClosedOrientedManifold.sphere 2).carrier}
    (hQ : ∀ x ∈ Q, x.1 1 = 0) (hb : bottomPole ∉ Q) : IsPathConnected Qᶜ := by
  have h1 : ∀ x : (ClosedOrientedManifold.sphere 2).carrier, ‖x.1‖⁻¹ • x.1 = x.1 := fun x => by
    rw [mem_sphere_zero_iff_norm.1 x.2, inv_one, one_smul]
  -- points off the great circle are joined to the point `(0, 0, -1)`
  have h2 : ∀ x : (ClosedOrientedManifold.sphere 2).carrier, x.1 1 ≠ 0 →
      JoinedIn Qᶜ bottomPole x := fun x hx => by
    have hy : ∀ s : unitInterval,
        (((s : ℝ) • x.1 + (1 - (s : ℝ)) • bottomPole.1 : EuclideanSpace ℝ (Fin 3))) 1 =
          s * x.1 1 := fun s => by simp [bottomPole]
    have h0 : ∀ s : unitInterval, (s : ℝ) • x.1 + (1 - (s : ℝ)) • bottomPole.1 ≠ 0 := fun s h => by
      have h3 := hy s
      rw [h] at h3
      have h4 : (s : ℝ) = 0 := (mul_eq_zero.1 h3.symm).resolve_right hx
      rw [h4] at h
      simp [bottomPole] at h
    refine joinedIn_of_path (F := Qᶜ) (v := fun s => (s : ℝ) • x.1 + (1 - (s : ℝ)) • bottomPole.1)
      (by fun_prop) h0 (fun s y hys hyQ => ?_) ?_ ?_
    · have h3 := hQ y hyQ
      rw [hys, PiLp.smul_apply, hy, smul_eq_mul] at h3
      have h4 : (s : ℝ) = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.2 (h0 s))))).resolve_right hx
      rw [h4] at hys
      refine hb ?_
      convert hyQ
      refine Subtype.ext ?_
      rw [hys]
      simpa using (h1 bottomPole).symm
    · simpa using (h1 bottomPole).symm
    · simpa using (h1 x).symm
  refine ⟨bottomPole, hb, fun {x} hx => ?_⟩
  by_cases hx1 : x.1 1 = 0
  · -- a point of the great circle moves off it
    let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    have hy : ∀ s : unitInterval, (x.1 + (s : ℝ) • e) 1 = s := fun s => by simp [e, hx1]
    have h0 : ∀ s : unitInterval, x.1 + (s : ℝ) • e ≠ 0 := fun s h => by
      have h3 := hy s
      rw [h] at h3
      rw [← h3] at h
      simp only [PiLp.zero_apply, zero_smul, add_zero] at h
      exact one_ne_zero ((mem_sphere_zero_iff_norm.1 x.2).symm.trans (by rw [h, norm_zero]))
    let z : (ClosedOrientedManifold.sphere 2).carrier := ⟨‖x.1 + e‖⁻¹ • (x.1 + e), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (by simpa using h0 1))]⟩
    have hz : z.1 1 ≠ 0 := by
      have h3 : (x.1 + e) 1 = 1 := by simpa using hy 1
      change (‖x.1 + e‖⁻¹ • (x.1 + e)) 1 ≠ 0
      rw [PiLp.smul_apply, h3, smul_eq_mul, mul_one]
      exact inv_ne_zero (norm_ne_zero_iff.2 (by simpa using h0 1))
    refine (h2 z hz).trans (joinedIn_of_path (F := Qᶜ) (v := fun s => x.1 + (s : ℝ) • e)
      (by fun_prop) h0 (fun s y hys hyQ => ?_) (by simpa using (h1 x).symm) (by simp [z])).symm
    have h3 := hQ y hyQ
    rw [hys, PiLp.smul_apply, hy, smul_eq_mul] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (h0 s)))
    rw [h4] at hys
    refine hx ?_
    convert hyQ
    refine Subtype.ext ?_
    rw [hys]
    simpa using (h1 x).symm
  · exact h2 x hx1

variable {n : ℕ}

/-- The points of the rays depend continuously on the distance and the direction. -/
theorem continuous_spherePoint : Continuous
    fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => spherePoint 0 q.1 q.2 := by
  have hx : ∀ i, Continuous fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => q.2.1 i :=
    fun i => (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_snd)
  exact (continuous_const.add (continuous_fst.mul (hx 0))).prodMk
    ((continuous_fst.mul (hx 1)).prodMk (continuous_fst.mul (hx 2)))

/-- The marked points lie over the coupon. -/
theorem point_mem_arc (k : Fin n) : IsStandardSphere.point n k ∈ arc n :=
  ⟨place n k, ⟨(place_mem k).1.le, (place_mem k).2.le⟩, direction_place n k⟩

/-- The points over the coupon lie on the great circle `y = 0`. -/
theorem arc_apply_one {x : (ClosedOrientedManifold.sphere 2).carrier} (hx : x ∈ arc n) :
    x.1 1 = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  change stereoVector _ _ 1 = 0
  rw [stereoVector_apply_one, coordB]
  simp

/-- The point `(0, 0, -1)` does not lie over the coupon. -/
theorem bottomPole_notMem_arc : bottomPole ∉ arc n := by
  rintro ⟨y, -, h⟩
  exact stereoVector_ne_bottom _ _ (congrArg Subtype.val h)

/-- The points of the ball on or above the coupon. -/
def wall (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => spherePoint 0 q.1 q.2) ''
    Icc (1 / 4) 1 ×ˢ arc n

/-- The points on or above the coupon form a closed set. -/
theorem isClosed_wall : IsClosed (wall n) :=
  ((isCompact_Icc.prod (isCompact_Icc.image ((contMDiff_direction n).continuous.comp
    (continuous_const.prodMk continuous_id)))).image continuous_spherePoint).isClosed

/-- The coupon and its legs lie on or above the coupon. -/
theorem graphSet_subset_wall : graphSet n ⊆ wall n := by
  rintro p (⟨ρ, hρ, x, hx, rfl⟩ | ⟨k, ρ, hρ, rfl⟩)
  · exact ⟨(ρ, x), ⟨⟨hρ.1, hρ.2.trans (by norm_num)⟩, hx⟩, rfl⟩
  · exact ⟨(ρ, _), ⟨⟨le_trans (by norm_num) hρ.1, hρ.2⟩, point_mem_arc k⟩, rfl⟩

/-- The part of the ball which is neither on nor above the coupon is star-shaped. -/
theorem starConvex_compl_wall : StarConvex ℝ 0 {p | radius p ≤ 1 ∧ p ∉ wall n} := by
  refine starConvex_zero_iff.2 fun p hp a ha0 ha1 => ?_
  obtain ⟨x, hx⟩ := exists_eq_spherePoint p
  have hr : 0 ≤ radius p := Real.sqrt_nonneg _
  have h1 : a • p = spherePoint 0 (a * radius p) x := by
    rw [hx, radius_spherePoint hr]
    simp [spherePoint, mul_assoc]
  have h2 : a * radius p ≤ radius p := mul_le_of_le_one_left hr ha1
  refine ⟨?_, ?_⟩
  · rw [h1, radius_spherePoint (mul_nonneg ha0 hr)]
    exact h2.trans hp.1
  · rintro ⟨⟨ρ, y⟩, ⟨hρ, hy⟩, h⟩
    rw [h1] at h
    obtain ⟨rfl, rfl⟩ := (spherePoint_inj (by linarith [hρ.1]) (mul_nonneg ha0 hr)).1 h
    exact hp.2 ⟨(radius p, y), ⟨⟨hρ.1.trans h2, hp.1⟩, hy⟩, hx.symm⟩

/-- The two parts cover the ball without the coupon and its legs. -/
theorem outside_union_compl_wall {X : Type} {κ : X → ℝ × ℝ × ℝ}
    (hr : ∀ p, p ∈ range κ ↔ radius p ≤ 1 ∧ p ∉ graphSet n) :
    {w | 1 / 2 < radius (κ w)} ∪ {w | κ w ∉ wall n} = univ := by
  refine eq_univ_of_forall fun w => ?_
  by_contra h
  rw [mem_union, not_or] at h
  obtain ⟨⟨ρ, x⟩, ⟨hρ, hx⟩, hp⟩ := not_not.1 h.2
  have h1 : radius (κ w) = ρ := hp ▸ radius_spherePoint (by linarith [hρ.1]) x
  exact ((hr _).1 (mem_range_self w)).2 (Or.inl ⟨ρ, ⟨hρ.1, h1 ▸ not_lt.1 h.1⟩, x, hx, hp.symm⟩)

variable {X : Type} [TopologicalSpace X] {κ : X → ℝ × ℝ × ℝ} (hκ : Topology.IsEmbedding κ)
  (hr : ∀ p, p ∈ range κ ↔ radius p ≤ 1 ∧ p ∉ graphSet n)

include hκ hr

/-- The part outside the ball of radius `1 / 2` is path-connected. -/
theorem isPathConnected_outside : IsPathConnected {w | 1 / 2 < radius (κ w)} := by
  have hU : κ '' {w | 1 / 2 < radius (κ w)} =
      (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => spherePoint 0 q.1 q.2) ''
        Ioc (1 / 2) 1 ×ˢ (range fun k : Fin n => IsStandardSphere.point n k)ᶜ := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := (hr _).1 (mem_range_self w)
      obtain ⟨x, hx⟩ := exists_eq_spherePoint (κ w)
      refine ⟨(radius (κ w), x), ⟨⟨hw, h1⟩, fun ⟨k, hk⟩ => h2 ?_⟩, hx.symm⟩
      rw [hx]
      exact (spherePoint_mem_graphSet_iff ⟨hw, h1⟩ x).2 ⟨k, hk.symm⟩
    · rintro ⟨⟨ρ, x⟩, ⟨hρ, hx⟩, rfl⟩
      have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
      obtain ⟨w, hw⟩ := (hr (spherePoint 0 ρ x)).2 ⟨(radius_spherePoint hρ0 x).trans_le hρ.2,
        fun h => hx (by
          obtain ⟨k, hk⟩ := (spherePoint_mem_graphSet_iff hρ x).1 h
          exact ⟨k, hk.symm⟩)⟩
      exact ⟨w, by rw [mem_ofPred_eq, hw, radius_spherePoint hρ0]; exact hρ.1, hw⟩
  rw [hκ.isInducing.isPathConnected_iff, hU]
  refine (((convex_Ioc _ _).isPathConnected ⟨1, by norm_num⟩).prod
    (isPathConnected_compl ?_ ?_)).image continuous_spherePoint
  · rintro _ ⟨k, rfl⟩
    exact IsStandardSphere.point_apply_one n k
  · rintro ⟨k, hk⟩
    exact IsStandardSphere.bottomPole_ne_point n k hk.symm

/-- The part outside the ball of radius `1 / 2` and not above the coupon is path-connected. -/
theorem isPathConnected_outside_inter :
    IsPathConnected ({w | 1 / 2 < radius (κ w)} ∩ {w | κ w ∉ wall n}) := by
  have hUV : κ '' ({w | 1 / 2 < radius (κ w)} ∩ {w | κ w ∉ wall n}) =
      (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => spherePoint 0 q.1 q.2) ''
        Ioc (1 / 2) 1 ×ˢ (arc n)ᶜ := by
    ext p
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      obtain ⟨h1, h2⟩ := (hr _).1 (mem_range_self w)
      obtain ⟨x, hx⟩ := exists_eq_spherePoint (κ w)
      exact ⟨(radius (κ w), x), ⟨⟨hw, h1⟩, fun hk => hw' ⟨(radius (κ w), x),
        ⟨⟨le_trans (by norm_num) (le_of_lt hw), h1⟩, hk⟩, hx.symm⟩⟩, hx.symm⟩
    · rintro ⟨⟨ρ, x⟩, ⟨hρ, hx⟩, rfl⟩
      have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
      have h3 : spherePoint 0 ρ x ∉ wall n := by
        rintro ⟨⟨ρ', y⟩, ⟨hρ', hy⟩, h⟩
        obtain ⟨rfl, rfl⟩ := (spherePoint_inj (by linarith [hρ'.1]) hρ0).1 h
        exact hx hy
      obtain ⟨w, hw⟩ := (hr (spherePoint 0 ρ x)).2 ⟨(radius_spherePoint hρ0 x).trans_le hρ.2,
        fun h => h3 (graphSet_subset_wall h)⟩
      refine ⟨w, ⟨?_, ?_⟩, hw⟩
      · rw [mem_ofPred_eq, hw, radius_spherePoint hρ0]
        exact hρ.1
      · rw [mem_ofPred_eq, hw]
        exact h3
  rw [hκ.isInducing.isPathConnected_iff, hUV]
  exact (((convex_Ioc _ _).isPathConnected ⟨1, by norm_num⟩).prod
    (isPathConnected_compl (fun _ => arc_apply_one) bottomPole_notMem_arc)).image
      continuous_spherePoint

/-- The part which is neither on nor above the coupon is simply connected. -/
theorem isSimplyConnected_compl_wall : IsSimplyConnected {w | κ w ∉ wall n} := by
  have hV : κ '' {w | κ w ∉ wall n} = {p | radius p ≤ 1 ∧ p ∉ wall n} := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨((hr _).1 (mem_range_self w)).1, hw⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨w, rfl⟩ := (hr p).2 ⟨h1, fun h => h2 (graphSet_subset_wall h)⟩
      exact ⟨w, h2, rfl⟩
  rw [← hκ.isSimplyConnected_image, hV]
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ {p | radius p ≤ 1 ∧ p ∉ wall n} := by
    refine ⟨by simp [radius], ?_⟩
    rintro ⟨⟨ρ, x⟩, ⟨hρ, -⟩, h⟩
    have h1 := radius_spherePoint (ρ := ρ) (by linarith [hρ.1]) x
    rw [show spherePoint 0 ρ x = 0 from h] at h1
    have h2 : (0 : ℝ) = ρ := by simpa [radius] using h1
    linarith [hρ.1]
  have := (starConvex_compl_wall (n := n)).contractibleSpace ⟨0, h0⟩
  exact SimplyConnectedSpace.ofContractible _

universe v

variable {A : Type v} [AddCommGroup A] {T : Set X}
  {P : Set (ClosedOrientedManifold.sphere 2).carrier}
  (hP : ∀ x ∈ P, ∃ k : Fin n, x = IsStandardSphere.point n k) (j : C(↥Pᶜ, X))
  (hj : ∀ x, κ (j x) = spherePoint 0 1 x.1) {T₀ : Set ↥Pᶜ} (hm : MapsTo j T₀ T)
  (c : relativeCohomology ℤ X A T 1) (hc : relativeCohomology.map ℤ A 1 j hm c = 0)

include hP hj hc

/-- A class that restricts to zero on the sphere vanishes on the loops outside the ball of radius
`1 / 2`. -/
theorem evalLoop_eq_zero_of_outside {w : X} (q : Path w w)
    (hq : ∀ t, 1 / 2 < radius (κ (q t))) : relativeCohomology.evalLoop ℤ A T q c = 0 := by
  have h0 : ∀ t, radius (κ (q t)) ≠ 0 := fun t => by linarith [hq t]
  have h1 : ∀ t, radius (κ (q t)) ∈ Ioc (1 / 2) 1 := fun t =>
    ⟨hq t, ((hr _).1 (mem_range_self _)).1⟩
  have h2 : ∀ t, ¬ ∃ k : Fin n, pointOf (h0 t) = IsStandardSphere.point n k := fun t h =>
    ((hr _).1 (mem_range_self (q t))).2
      (spherePoint_pointOf (h0 t) ▸ (spherePoint_mem_graphSet_iff (h1 t) _).2 h)
  have hx : Continuous fun t : unitInterval => pointOf (h0 t) :=
    (((continuous_radius.comp (hκ.continuous.comp q.continuous)).inv₀ h0).smul
      (continuous_toVector.comp (hκ.continuous.comp q.continuous))).subtype_mk _
  have h01 : pointOf (h0 1) = pointOf (h0 0) := by
    have e : ∀ {p p' : ℝ × ℝ × ℝ} (h : radius p ≠ 0) (h' : radius p' ≠ 0), p = p' →
        pointOf h = pointOf h' := by
      rintro p _ _ _ rfl
      rfl
    exact e _ _ (by rw [q.source, q.target])
  let δ : Path (⟨pointOf (h0 0), fun h => h2 0 (hP _ h)⟩ : ↥Pᶜ) ⟨pointOf (h0 0), fun h =>
      h2 0 (hP _ h)⟩ :=
    ⟨⟨fun t => ⟨pointOf (h0 t), fun h => h2 t (hP _ h)⟩, hx.subtype_mk _⟩, rfl,
      Subtype.ext h01⟩
  -- the loop moves along rays to the sphere
  let R : unitInterval × unitInterval → ℝ := fun p => (1 - p.1) * radius (κ (q p.2)) + p.1
  have hR : ∀ p, R p ∈ Ioc (1 / 2) 1 := fun p => by
    have h3 := mul_nonneg p.1.2.1 (sub_nonneg.2 (h1 p.2).2)
    have h4 := mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_nonneg.2 (h1 p.2).2)
    exact ⟨by simp only [R]; linarith [(h1 p.2).1], by simp only [R]; linarith⟩
  have hg : ∀ p, spherePoint 0 (R p) (pointOf (h0 p.2)) ∈ range κ := fun p =>
    (hr _).2 ⟨(radius_spherePoint (by linarith [(hR p).1]) _).trans_le (hR p).2,
      fun h => h2 p.2 ((spherePoint_mem_graphSet_iff (hR p) _).1 h)⟩
  choose g hg using hg
  have hgc : Continuous g := by
    rw [hκ.isInducing.continuous_iff]
    refine (continuous_congr hg).2 (continuous_spherePoint.comp (Continuous.prodMk ?_
      (hx.comp continuous_snd)))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_radius.comp (hκ.continuous.comp (q.continuous.comp continuous_snd)))).add
        (continuous_subtype_val.comp continuous_fst)
  refine (relativeCohomology.evalLoop_eq_of_freeHomotopy T ⟨g, hgc⟩ (fun τ => hκ.injective ?_) q
    (δ.map j.continuous) (fun t => hκ.injective ?_) (fun t => hκ.injective ?_) c).trans ?_
  · change κ (g (τ, 0)) = κ (g (τ, 1))
    rw [hg, hg]
    simp only [R, q.source, q.target]
  · change κ (q t) = κ (g (0, t))
    rw [hg]
    simp [R, spherePoint_pointOf]
  · change κ (j (δ t)) = κ (g (1, t))
    rw [hg, hj]
    simp [R, δ]
  · rw [← relativeCohomology.evalLoop_map j hm, hc, map_zero]

/-- **A class that restricts to zero on the sphere is zero**, relative to at most one point. -/
theorem eq_zero_of_map_eq_zero (hT : T.Subsingleton) : c = 0 := by
  have hX : ∀ (x : X) (γ : Path x x), relativeCohomology.evalLoop ℤ A T γ c = 0 := by
    intro x γ
    obtain ⟨w, hw⟩ := (isPathConnected_outside_inter hκ hr).nonempty
    have hj : Joined x w := by
      rcases (outside_union_compl_wall hr).ge (mem_univ x) with hx | hx
      · exact ((isPathConnected_outside hκ hr).joinedIn x hx w hw.1).joined
      · exact ((isSimplyConnected_compl_wall hκ hr).isPathConnected.joinedIn x hx w hw.2).joined
    obtain ⟨δ⟩ := hj
    obtain ⟨q, hq, hγq⟩ := Path.exists_homotopic_forall_mem_of_isOpen_union
      (isOpen_lt continuous_const (continuous_radius.comp hκ.continuous))
      (isClosed_wall.isOpen_compl.preimage hκ.continuous) (outside_union_compl_wall hr)
      (isPathConnected_outside hκ hr) (isSimplyConnected_compl_wall hκ hr)
      (isPathConnected_outside_inter hκ hr) hw (δ.symm.trans (γ.trans δ))
    rw [relativeCohomology.evalLoop_eq_of_conj T γ q δ hγq]
    exact evalLoop_eq_zero_of_outside hκ hr hP j hj hm c hc q hq
  refine relativeCohomology.eq_zero_of_evalLoop_of_evalPath T c hX fun x y hx hy γ => ?_
  obtain rfl := hT hx hy
  rw [relativeCohomology.evalPath_eq_evalLoop]
  exact hX _ _

end Published5.CouponModel
