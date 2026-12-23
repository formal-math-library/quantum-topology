/-
Piecewise-linear surfaces in the boundary of a piecewise-linear 3-manifold.
-/
import Canon.PL.Subsurface
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.PL.CodimensionTwo
import Canon.Lemmas.PL.HalfSpaceAffine
import Canon.Lemmas.PL.HomogeneousGerm
import Canon.Lemmas.PL.PlaneSector
import Canon.Published2.Polyhedra.Submanifold

/-!
# Subsurfaces of the boundary are the piecewise-linear surfaces in the boundary

A subsurface of the boundary of a piecewise-linear 3-manifold (`PL.IsBoundarySubsurface`) is flat:
some chart carries it to a half plane of the boundary plane.  Every piecewise-linear surface in the
boundary has such charts, with boundary or without.

Close to a point a piecewise-linearly embedded square in the plane is a cone, that is the plane or a
sector, and a sector is flattened by a piecewise-linear homeomorphism of the plane, which moves the
half-space keeping the heights.

## Main results

* `PL.isBoundarySubsurface_iff_isSubmanifold`: the subsurfaces of the boundary are the piecewise-linear surfaces
  which lie in the boundary.
-/

open Set Filter Topology Module Published2
open scoped Manifold

noncomputable section

namespace PL

namespace PlaneSector

section Square

variable (z : Polyhedra.ball 2)

/-- Close to one of its points the square consists of segments of one length. -/
theorem exists_star : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ (q : Polyhedra.ball 2) (t : ℝ), 0 ≤ t →
    ‖t • ((q : Fin 2 → ℝ) - z)‖ ≤ ρ → (z : Fin 2 → ℝ) + t • ((q : Fin 2 → ℝ) - z) ∈
      Polyhedra.ball 2 := by
  have h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 ∧ ∀ i, (z.1 i < 1 → ρ ≤ 1 - z.1 i) ∧
      (-1 < z.1 i → ρ ≤ z.1 i + 1) := by
    have h1 : ∀ c : ℝ, 0 < c → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ c := fun c hc =>
      (eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds
    refine (h1 1 one_pos).and (eventually_all.2 fun i => ?_)
    refine (eventually_imp_distrib_left.2 fun hi => h1 _ (by linarith)).and
      (eventually_imp_distrib_left.2 fun hi => h1 _ (by linarith))
  obtain ⟨ρ, ⟨h1, h2⟩, hρ⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ, h1, fun q t ht hq => ⟨fun i => ?_, fun i => ?_⟩⟩
  · have h3 := abs_le.1 ((norm_le_pi_norm _ i).trans hq)
    have h4 := q.2.1 i
    have h5 := z.2.1 i
    simp only [Pi.neg_apply, Pi.one_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      smul_eq_mul] at *
    rcases h5.eq_or_lt with h6 | h6
    · nlinarith
    · linarith [(h2 i).2 h6]
  · have h3 := abs_le.1 ((norm_le_pi_norm _ i).trans hq)
    have h4 := q.2.2 i
    have h5 := z.2.2 i
    simp only [Pi.one_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at *
    rcases h5.eq_or_lt with h6 | h6
    · nlinarith
    · linarith [(h2 i).1 h6]

/-- Close to one of its points the square has two directions. -/
theorem exists_directions {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) : ∃ q₁ q₂ : Polyhedra.ball 2,
    dist q₁ z = ρ ∧ dist q₂ z = ρ ∧
      ∀ t : ℝ, (q₂ : Fin 2 → ℝ) - z ≠ t • ((q₁ : Fin 2 → ℝ) - z) := by
  let σ (i : Fin 2) : ℝ := if z.1 i ≤ 0 then ρ else -ρ
  have hσ : ∀ i, |σ i| = ρ := fun i => by
    simp only [σ]
    split_ifs <;> simp [abs_of_pos hρ]
  have hm : ∀ i, z.1 + Pi.single i (σ i) ∈ Polyhedra.ball 2 := fun i => by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have h2 := z.2.1 j
      have h3 := z.2.2 j
      simp only [Pi.neg_apply, Pi.one_apply, Pi.add_apply, Pi.single_apply, σ] at *
      split_ifs <;> (try subst_vars) <;> linarith
    · have h2 := z.2.1 j
      have h3 := z.2.2 j
      simp only [Pi.neg_apply, Pi.one_apply, Pi.add_apply, Pi.single_apply, σ] at *
      split_ifs <;> (try subst_vars) <;> linarith
  have hd : ∀ i, dist (⟨_, hm i⟩ : Polyhedra.ball 2) z = ρ := fun i => by
    rw [Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, hσ]
  refine ⟨⟨_, hm 0⟩, ⟨_, hm 1⟩, hd 0, hd 1, fun t ht => ?_⟩
  have h2 := congrFun ht 1
  have h3 := hσ 1
  simp only [add_sub_cancel_left, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at h2
  rw [h2] at h3
  simp at h3
  exact hρ.ne h3

/-- The square without one of its points is connected close to the point. -/
theorem isPreconnected_punctured {r : ℝ} (hr : 0 < r) :
    IsPreconnected {q : Polyhedra.ball 2 | q ≠ z ∧ dist q z ≤ r} := by
  have hc : Convex ℝ (Polyhedra.ball 2) := convex_Icc _ _
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h := isPreconnected_diff_of_affineSubspace (S := {z.1})
    (hc.inter (convex_closedBall z.1 r)) ?_ (𝒜 := {AffineSubspace.mk' z.1 ⊥})
    (finite_singleton _) ?_ ?_
  · refine (congrArg IsPreconnected (Set.ext fun x => ?_)).mpr h
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨q.2, h2⟩, fun h => h1 (Subtype.ext h)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨x, h1⟩, ⟨fun h => h3 (congrArg Subtype.val h), h2⟩, rfl⟩
  · have h1 : (interior (Polyhedra.ball 2)).Nonempty :=
      ⟨0, mem_interior_iff_mem_nhds.2 (pi_Icc_mem_nhds (by simp) (by simp))⟩
    have h2 : z.1 ∈ closure (interior (Polyhedra.ball 2)) :=
      hc.closure_interior_eq_closure_of_nonempty_interior h1 ▸ subset_closure z.2
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 h2 _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    refine ⟨x, ?_⟩
    rw [interior_inter]
    exact ⟨hx', Metric.ball_subset_interior_closedBall hx⟩
  · simp
  · rintro x ⟨hx, -⟩
    rw [mem_singleton_iff.1 hx]
    simp

/-- **Piecewise-linear squares in the plane are half planes close to their points**, up to a
piecewise-linear homeomorphism of the plane. -/
theorem exists_halfPlane {c : Polyhedra.ball 2 → ℂ} {U : Set (Polyhedra.ball 2)} (hU : U ∈ 𝓝 z)
    (hc : ∀ q ∈ U, ContinuousAt c q) (hi : InjOn c U)
    (hs : IsAffineSelectionAt (Subtype.val : Polyhedra.ball 2 → Fin 2 → ℝ) c z) :
    ∃ G : ℂ ≃ₜ ℂ, IsPlaneSelection G ∧ IsPlaneSelection G.symm ∧ ∃ R > 0,
      (∀ q, dist q z ≤ R → q ∈ U) ∧
      ∀ᶠ w in 𝓝 (c z), (∃ q, dist q z ≤ R ∧ c q = w) ↔ 0 ≤ (G w).re := by
  obtain ⟨r, hr, hhom⟩ := hs.exists_homogeneous (convex_Icc _ _) (mem_of_superset hU hc)
  obtain ⟨ρ, hρ, hρ1, hstar⟩ := exists_star z
  obtain ⟨r', hr', hU'⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨R, hR, hRρ, hRr, hRr'⟩ : ∃ R > 0, R ≤ ρ ∧ R < r ∧ R < r' :=
    ⟨min ρ (min (r / 2) (r' / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)),
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr'))⟩
  have hRU : ∀ q, dist q z ≤ R → q ∈ U := fun q hq => hU' (hq.trans_lt hRr')
  -- moving on the segments from `z`
  have key : ∀ (q : Polyhedra.ball 2) (t : ℝ), dist q z ≤ R → 0 < t → t * dist q z ≤ R →
      ∃ q' : Polyhedra.ball 2, dist q' z = t * dist q z ∧
        (q' : Fin 2 → ℝ) - z = t • ((q : Fin 2 → ℝ) - z) ∧ c q' - c z = t * (c q - c z) := by
    intro q t hq ht htq
    have h1 : ‖t • ((q : Fin 2 → ℝ) - z)‖ = t * dist q z := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, Subtype.dist_eq, dist_eq_norm]
    let q' : Polyhedra.ball 2 := ⟨_, hstar q t ht.le (h1.trans_le (htq.trans hRρ))⟩
    have h2 : dist q' z = t * dist q z := by
      rw [Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, h1]
    have h3 : (q' : Fin 2 → ℝ) - z = t • ((q : Fin 2 → ℝ) - z) := add_sub_cancel_left _ _
    refine ⟨q', h2, h3, ?_⟩
    rcases le_total t 1 with h4 | h4
    · rw [hhom q (hq.trans_lt hRr) t ⟨ht, h4⟩ q' rfl, add_sub_cancel_left, Complex.real_smul]
    · have h5 := hhom q' ((h2.trans_le htq).trans_lt hRr) t⁻¹
        ⟨inv_pos.2 ht, inv_le_one_of_one_le₀ h4⟩ q (by
          rw [h3, inv_smul_smul₀ ht.ne', add_sub_cancel])
      rw [h5, add_sub_cancel_left, ← Complex.real_smul, smul_inv_smul₀ ht.ne']
  have hne : ∀ q, dist q z ≤ R → q ≠ z → c q - c z ≠ 0 := fun q hq h h' =>
    h (hi (hRU q hq) (mem_of_mem_nhds hU) (sub_eq_zero.1 h'))
  let S : Set ℂ := {w | ∃ q, (q ≠ z ∧ dist q z ≤ R) ∧ ∃ t : ℝ, 0 < t ∧ w = t * (c q - c z)}
  let K : Set ℂ := (fun q => c q - c z) '' {q | dist q z = R}
  have hzne : ∀ q, dist q z = R → q ≠ z := fun q hq h => hR.ne (by rw [← hq, h, dist_self])
  have hS0 : (0 : ℂ) ∉ S := fun ⟨q, hq, t, ht, h⟩ =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') (hne q hq.2 hq.1) h.symm
  have hcont : ∀ q, dist q z ≤ R → ContinuousAt (fun q => c q - c z) q := fun q hq =>
    (hc q (hRU q hq)).sub continuousAt_const
  have hSc : IsPreconnected S := by
    have h1 := (isPreconnected_Ioi (a := (0 : ℝ))).prod (isPreconnected_punctured z hR)
    refine (congrArg IsPreconnected (Set.ext fun w => ?_)).mpr (h1.image
      (fun p => (p.1 : ℂ) * (c p.2 - c z)) fun p hp => ContinuousAt.continuousWithinAt ?_)
    · constructor
      · rintro ⟨q, hq, t, ht, rfl⟩
        exact ⟨(t, q), ⟨ht, hq⟩, rfl⟩
      · rintro ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩
        exact ⟨q, hq, t, ht, rfl⟩
    · exact (Complex.continuous_ofReal.comp continuous_fst).continuousAt.mul
        (ContinuousAt.comp (g := fun q => c q - c z) (hcont p.2 hp.2.2) continuousAt_snd)
  have hK : IsCompact K := by
    have : CompactSpace (Polyhedra.ball 2) := isCompact_iff_compactSpace.1 isCompact_Icc
    refine (isClosed_eq (continuous_id.dist continuous_const)
      continuous_const).isCompact.image_of_continuousOn fun q hq => ?_
    exact (hcont q (le_of_eq hq)).continuousWithinAt
  have hSK : ∀ w ∈ S, ∃ t : ℝ, 0 < t ∧ (t : ℂ) * w ∈ K := by
    rintro _ ⟨q, ⟨hqz, hq⟩, t, ht, rfl⟩
    have h1 : 0 < dist q z := dist_pos.2 hqz
    obtain ⟨q', h2, -, h3⟩ := key q (R / dist q z) hq (by positivity)
      (div_mul_cancel₀ _ h1.ne').le
    rw [div_mul_cancel₀ _ h1.ne'] at h2
    refine ⟨R / dist q z / t, by positivity, q', h2, h3.trans ?_⟩
    have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    push_cast
    field_simp
  have h2 : ∃ v ∈ S, ∃ w ∈ S, ∀ t : ℝ, 0 < t → w ≠ t * v := by
    obtain ⟨q₁, q₂, h1, h2, h3⟩ := exists_directions z hR (hRρ.trans hρ1)
    have hmem : ∀ q, dist q z = R → c q - c z ∈ S := fun q hq =>
      ⟨q, ⟨hzne q hq, hq.le⟩, 1, one_pos, by simp⟩
    refine ⟨_, hmem q₁ h1, _, hmem q₂ h2, fun t ht h => ?_⟩
    have heq : ∀ q q' : Polyhedra.ball 2, dist q z ≤ R → dist q' z ≤ R →
        c q - c z = c q' - c z → q = q' := fun q q' hq hq' h =>
      hi (hRU q hq) (hRU q' hq') (sub_left_injective h)
    rcases le_total t 1 with h4 | h4
    · have h5 : t * dist q₁ z ≤ R := h1 ▸ mul_le_of_le_one_left dist_nonneg h4
      obtain ⟨q, h6, h7, h8⟩ := key q₁ t h1.le ht h5
      obtain rfl := heq q q₂ (h6.trans_le h5) h2.le (h8.trans h.symm)
      exact h3 t h7
    · have h5 : t⁻¹ * dist q₂ z ≤ R :=
        h2 ▸ mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ h4)
      obtain ⟨q, h6, h7, h8⟩ := key q₂ t⁻¹ h2.le (inv_pos.2 ht) h5
      have h9 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      obtain rfl := heq q q₁ (h6.trans_le h5) h1.le (h8.trans (by
        rw [h, Complex.ofReal_inv, inv_mul_cancel_left₀ h9]))
      exact h3 t (by rw [h7, smul_inv_smul₀ ht.ne'])
  obtain ⟨G, hG, hG', h⟩ := exists_flattening (c z) (exists_sector hS0 hSc (by
    rintro _ ⟨q, hq, s, hs, rfl⟩ t ht
    exact ⟨q, hq, t * s, mul_pos ht hs, by push_cast; ring⟩) hK (by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨hzne q hq, le_of_eq hq⟩, 1, one_pos, by simp⟩) hSK h2)
  refine ⟨G, hG, hG', R, hR, hRU, ?_⟩
  -- the base of the cone keeps away from its vertex
  have hm : ∀ᶠ w in 𝓝 (c z), ∀ k ∈ K, ‖w - c z‖ ≤ ‖k‖ := by
    have h0K : (0 : ℂ) ∈ Kᶜ := by
      rintro ⟨q, hq, h0⟩
      exact hne q (le_of_eq hq) (hzne q hq) h0
    obtain ⟨m, hm, hmK⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds h0K)
    filter_upwards [Metric.ball_mem_nhds (c z) hm] with w hw k hk
    have h1 : ¬‖k‖ < m := fun h => hmK (mem_ball_zero_iff.2 h) hk
    rw [Metric.mem_ball, dist_eq_norm] at hw
    exact hw.le.trans (not_lt.1 h1)
  filter_upwards [h, hm] with w hw hwm
  rw [← hw]
  constructor
  · rintro ⟨q, hq, rfl⟩
    by_cases hqz : q = z
    · exact .inl (congrArg c hqz)
    · exact .inr ⟨q, ⟨hqz, hq⟩, 1, one_pos, by simp⟩
  · rintro (rfl | hwS)
    · exact ⟨z, by simpa using hR.le, rfl⟩
    · obtain ⟨t, ht, q, hq, h3⟩ := hSK _ hwS
      have hw0 : 0 < ‖w - c z‖ := norm_pos_iff.2 fun h => hS0 (h ▸ hwS)
      have h4 := hwm _ ⟨q, hq, h3⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at h4
      have h5 : t⁻¹ * dist q z ≤ R := (mul_le_of_le_one_left dist_nonneg
        (inv_le_one_of_one_le₀ ((le_mul_iff_one_le_left hw0).1 h4))).trans (le_of_eq hq)
      obtain ⟨q', h6, -, h7⟩ := key q t⁻¹ (le_of_eq hq) (inv_pos.2 ht) h5
      refine ⟨q', h6.trans_le h5, sub_left_injective (h7.trans ?_)⟩
      rw [show c q - c z = t * (w - c z) from h3, Complex.ofReal_inv,
        inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 ht.ne')]

end Square

section HalfSpace

/-- The coordinates of a point of the half-space along its boundary plane, as a complex number. -/
def planePart (y : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨y 1, y 2⟩

/-- The point with given height above the boundary plane and given coordinates along it. -/
def ofPlane (h : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[h, z.re, z.im]

theorem ofPlane_planePart (y : EuclideanSpace ℝ (Fin 3)) : ofPlane (y 0) (planePart y) = y := by
  ext i
  fin_cases i <;> rfl

theorem continuous_planePart : Continuous planePart :=
  Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)

theorem continuous_ofPlane {X : Type*} [TopologicalSpace X] {h : X → ℝ} {z : X → ℂ}
    (hh : Continuous h) (hz : Continuous z) : Continuous fun x => ofPlane (h x) (z x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hh
  · exact Complex.continuous_re.comp hz
  · exact Complex.continuous_im.comp hz

/-- A homeomorphism of the boundary plane moves the whole half-space, keeping the heights. -/
def liftPlane (G : ℂ ≃ₜ ℂ) : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 where
  toFun y := ⟨ofPlane (y.1 0) (G (planePart y.1)), y.2⟩
  invFun y := ⟨ofPlane (y.1 0) (G.symm (planePart y.1)), y.2⟩
  left_inv y := Subtype.ext ((congrArg (ofPlane (y.1 0)) (G.symm_apply_apply _)).trans
    (ofPlane_planePart _))
  right_inv y := Subtype.ext ((congrArg (ofPlane (y.1 0)) (G.apply_symm_apply _)).trans
    (ofPlane_planePart _))
  continuous_toFun := (continuous_ofPlane
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val)
    (G.continuous.comp (continuous_planePart.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := (continuous_ofPlane
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val)
    (G.symm.continuous.comp (continuous_planePart.comp continuous_subtype_val))).subtype_mk _

/-- The plane coordinates as a linear map. -/
def planePartLinear : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ where
  toFun := planePart
  map_add' _ _ := rfl
  map_smul' r y := by simp [planePart, Complex.ext_iff]

theorem ofPlane_add (h k : ℝ) (z w : ℂ) : ofPlane (h + k) (z + w) = ofPlane h z + ofPlane k w := by
  ext i
  fin_cases i <;> simp [ofPlane]

theorem ofPlane_smul (r h : ℝ) (z : ℂ) : ofPlane (r * h) (r • z) = r • ofPlane h z := by
  ext i
  fin_cases i <;> simp [ofPlane]

/-- An affine map of the boundary plane, extended to space so that heights are kept. -/
def liftAffine (a : ℂ →ᵃ[ℝ] ℂ) : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := ofPlane (y 0) (a (planePart y))
  linear :=
    { toFun := fun y => ofPlane (y 0) (a.linear (planePart y))
      map_add' := fun y z => (congrArg (ofPlane _) ((congrArg a.linear
        (planePartLinear.map_add y z)).trans (map_add _ _ _))).trans (ofPlane_add _ _ _ _)
      map_smul' := fun r y => (congrArg (ofPlane _) ((congrArg a.linear
        (planePartLinear.map_smul r y)).trans (map_smul _ _ _))).trans (ofPlane_smul _ _ _) }
  map_vadd' y v := (congrArg (ofPlane _) ((congrArg a (planePartLinear.map_add v y)).trans
    (a.map_vadd _ _))).trans (ofPlane_add _ _ _ _)

/-- A piecewise-linear homeomorphism of the boundary plane moves the half-space piecewise
linearly. -/
theorem liftPlane_mem_plGroupoid {G : ℂ ≃ₜ ℂ} {A B : Finset (ℂ →ᵃ[ℝ] ℂ)}
    (hA : ∀ z, ∃ a ∈ A, G z = a z) (hB : ∀ z, ∃ b ∈ B, G.symm z = b z) :
    (liftPlane G).toOpenPartialHomeomorph ∈ plGroupoid (𝓡∂ 3) := by
  classical
  refine ⟨fun x _ => ⟨univ, univ_mem, A.image liftAffine, fun y _ => ?_⟩,
    fun x _ => ⟨univ, univ_mem, B.image liftAffine, fun y _ => ?_⟩⟩
  · obtain ⟨a, ha, h⟩ := hA (planePart y.1)
    exact ⟨_, Finset.mem_image_of_mem _ ha, congrArg (ofPlane (y.1 0)) h⟩
  · obtain ⟨b, hb, h⟩ := hB (planePart y.1)
    exact ⟨_, Finset.mem_image_of_mem _ hb, congrArg (ofPlane (y.1 0)) h⟩

/-- The point of the boundary plane of the half-space with given coordinates. -/
def planePoint (z : ℂ) : EuclideanHalfSpace 3 := ⟨ofPlane 0 z, le_rfl⟩

theorem continuous_planePoint : Continuous planePoint :=
  (continuous_ofPlane continuous_const continuous_id).subtype_mk _

theorem planePoint_planePart {y : EuclideanHalfSpace 3} (h : y.1 0 = 0) :
    planePoint (planePart y.1) = y :=
  Subtype.ext ((congrArg (fun t => ofPlane t (planePart y.1)) h.symm).trans (ofPlane_planePart _))

/-- The square of size `r` about a point of the boundary plane, as an affine map to the plane. -/
def squareMap (d : ℂ) (r : ℝ) : (Fin 2 → ℝ) →ᵃ[ℝ] ℂ where
  toFun q := d + r • ⟨q 0, q 1⟩
  linear :=
    { toFun := fun q => r • ⟨q 0, q 1⟩
      map_add' := fun q q' => by simp [Complex.ext_iff, mul_add]
      map_smul' := fun t q => by simp [Complex.ext_iff, mul_left_comm] }
  map_vadd' q v := by simp [Complex.ext_iff, mul_add]; constructor <;> ring

theorem squareMap_re (d : ℂ) (r : ℝ) (q : Fin 2 → ℝ) : (squareMap d r q).re = d.re + r * q 0 := by
  simp [squareMap]

theorem squareMap_im (d : ℂ) (r : ℝ) (q : Fin 2 → ℝ) : (squareMap d r q).im = d.im + r * q 1 := by
  simp [squareMap]

/-- The boundary plane in space. -/
def planeInclusion : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := ofPlane 0
  map_add' z w := by rw [← ofPlane_add, add_zero]
  map_smul' r z := (congrArg (fun t => ofPlane t (r • z)) (mul_zero r).symm).trans
    (ofPlane_smul r 0 z)

end HalfSpace

/-- A chart and a piecewise-linear homeomorphism of the boundary plane flatten a set close to a
point. -/
theorem exists_chart_of_eventually {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {F : Set M} {p : M}
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ (plGroupoid (𝓡∂ 3)).maximalAtlas M) (hp : p ∈ e.source) {G : ℂ ≃ₜ ℂ}
    (hG : IsPlaneSelection G) (hG' : IsPlaneSelection G.symm)
    (h : ∀ᶠ x in 𝓝 p, x ∈ F ↔ (e x).1 0 = 0 ∧ 0 ≤ (G (planePart (e x).1)).re) :
    ∃ e ∈ (plGroupoid (𝓡∂ 3)).maximalAtlas M, p ∈ e.source ∧
      e '' (F ∩ e.source) = e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} := by
  obtain ⟨A, hA⟩ := hG
  obtain ⟨B, hB⟩ := hG'
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 h
  let e' := (e ≫ₕ (liftPlane G).toOpenPartialHomeomorph).restr U
  have he' : ∀ x, x ∈ e'.source ↔ x ∈ e.source ∧ x ∈ U := fun x => by
    simp [e', hUo.interior_eq]
  have h1 : ∀ x, (e' x).1 0 = (e x).1 0 ∧ (e' x).1 1 = (G (planePart (e x).1)).re :=
    fun x => ⟨rfl, rfl⟩
  refine ⟨e', restr_mem_maximalAtlas _ (trans_mem_maximalAtlas he
    (liftPlane_mem_plGroupoid hA hB)) hUo, (he' p).2 ⟨hp, hpU⟩, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, ⟨hxF, hx⟩, rfl⟩
    refine ⟨e'.map_source hx, ?_⟩
    obtain ⟨h2, h3⟩ := (hU x ((he' x).1 hx).2).1 hxF
    exact ⟨(h1 x).1.trans h2, h3.trans_eq (h1 x).2.symm⟩
  · rintro ⟨hy, h2, h3⟩
    have hx := e'.map_target hy
    have h4 := h1 (e'.symm y)
    rw [e'.right_inv hy] at h4
    exact ⟨e'.symm y, ⟨(hU _ ((he' _).1 hx).2).2 ⟨h4.1.symm.trans h2, h3.trans_eq h4.2⟩, hx⟩,
      e'.right_inv hy⟩

end PlaneSector

open PlaneSector

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [HasGroupoid M (plGroupoid (𝓡∂ 3))]

/-- **Piecewise-linear surfaces in the boundary are subsurfaces of the boundary.**  A set in the
boundary of a piecewise-linear 3-manifold which is a piecewise-linear surface, with or without
boundary, is flat near its points. -/
theorem isBoundarySubsurface_of_isSubmanifold {F : Set M} (hb : F ⊆ (𝓡∂ 3).boundary M)
    (hF : Polyhedra.IsSubmanifold (𝓡∂ 3) 2 F) : IsBoundarySubsurface F := by
  intro p hp
  obtain ⟨g, ⟨⟨hgc, hga⟩, hge⟩, hgF, hgn⟩ := hF p hp
  obtain ⟨z, rfl⟩ : p ∈ range g := mem_of_mem_nhdsWithin hp hgn
  have he := (plGroupoid (𝓡∂ 3)).chart_mem_maximalAtlas (M := M) (g z)
  have hz := mem_chart_source (EuclideanHalfSpace 3) (g z)
  generalize chartAt (EuclideanHalfSpace 3) (g z) = e at he hz
  have hb0 : ∀ q, g q ∈ e.source → (e (g q)).1 0 = 0 := fun q hq =>
    (Brouwer.isBoundaryPoint_halfSpace_iff e hq).1 (hb (hgF ⟨q, rfl⟩))
  -- points of the boundary plane with the same coordinates are equal
  have hext : ∀ x ∈ e.source, ∀ y ∈ e.source, (e x).1 0 = (e y).1 0 →
      planePart (e x).1 = planePart (e y).1 → x = y := fun x hx y hy h0 h => by
    refine e.injOn hx hy (Subtype.ext ?_)
    rw [← ofPlane_planePart (e x).1, h0, h, ofPlane_planePart]
  have hU : {q | g q ∈ e.source} ∈ 𝓝 z := hgc.continuousAt.eventually (e.open_source.mem_nhds hz)
  obtain ⟨u, hu, A, hA⟩ := hga e he z hz
  classical
  obtain ⟨G, hG, hG', R, hR, hRU, h⟩ := exists_halfPlane z (c := fun q => planePart (e (g q)).1) hU
    (fun q hq => continuous_planePart.continuousAt.comp (continuous_subtype_val.continuousAt.comp
      ((e.continuousAt hq).comp hgc.continuousAt)))
    (fun q hq q' hq' h => hge.injective (hext _ hq _ hq' ((hb0 q hq).trans (hb0 q' hq').symm) h))
    ⟨u, hu, A.image fun a => planePartLinear.toAffineMap.comp a, fun q hq => by
      obtain ⟨a, ha, h⟩ := hA q hq
      exact ⟨_, Finset.mem_image_of_mem _ ha, congrArg planePart h⟩⟩
  refine exists_chart_of_eventually he hz hG hG' ?_
  have h1 : ∀ᶠ x in 𝓝 (g z), x ∈ F → ∃ q, dist q z ≤ R ∧ g q = x := by
    have h2 : g '' Metric.closedBall z R ∈ 𝓝[range g] (g z) := by
      rw [← hge.map_nhds_eq]
      exact image_mem_map (Metric.closedBall_mem_nhds z hR)
    rw [← inter_eq_left.2 hgF, nhdsWithin_inter_of_mem hgn] at h2
    exact eventually_nhdsWithin_iff.1 h2
  have h3 : ContinuousAt (fun x => planePart (e x).1) (g z) :=
    continuous_planePart.continuousAt.comp
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hz))
  filter_upwards [e.open_source.mem_nhds hz, h1, h3.eventually h] with x hx hxF hxh
  rw [← hxh]
  constructor
  · intro hF
    obtain ⟨q, hq, rfl⟩ := hxF hF
    exact ⟨hb0 q hx, q, hq, rfl⟩
  · rintro ⟨h0, q, hq, hqx⟩
    exact hext _ (hRU q hq) x hx ((hb0 q (hRU q hq)).trans h0.symm) hqx ▸ hgF ⟨q, rfl⟩

/-- A subsurface of the boundary is a piecewise-linear surface. -/
theorem IsBoundarySubsurface.isSubmanifold {F : Set M} (hF : IsBoundarySubsurface F) :
    Polyhedra.IsSubmanifold (𝓡∂ 3) 2 F := by
  intro p hp
  obtain ⟨e, he, hpe, himg⟩ := hF p hp
  have hy : e p ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} := himg ▸ mem_image_of_mem e ⟨hp, hpe⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((e.open_target.preimage
    continuous_planePoint).mem_nhds (show planePoint (planePart (e p).1) ∈ e.target from
      (planePoint_planePart hy.2.1).symm ▸ hy.1))
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r < ε := ⟨ε / 4, by positivity, by linarith⟩
  set z := planePart (e p).1 with hz
  have hz0 : 0 ≤ z.re := hy.2.2
  let d : ℂ := ⟨max z.re r, z.im⟩
  have hd : z.re ≤ d.re ∧ r ≤ d.re ∧ d.re ≤ z.re + r :=
    ⟨le_max_left _ _, le_max_right _ _, max_le (by linarith) (by linarith)⟩
  let s : Polyhedra.ball 2 → EuclideanHalfSpace 3 := fun q => planePoint (squareMap d r q)
  have hs : Continuous s := continuous_planePoint.comp
    ((squareMap d r).continuous_of_finiteDimensional.comp continuous_subtype_val)
  have hst : ∀ q, s q ∈ e.target := fun q => by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, squareMap_re, squareMap_im]
    have h0 := q.2.1 0
    have h1 := q.2.2 0
    have h2 := q.2.1 1
    have h3 := q.2.2 1
    simp only [Pi.neg_apply, Pi.one_apply] at h0 h1 h2 h3
    have h4 : |d.re + r * q.1 0 - z.re| ≤ 2 * r := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have h5 : |d.im + r * q.1 1 - z.im| ≤ r := by
      show |z.im + r * q.1 1 - z.im| ≤ r
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith
  have hsF : ∀ q, e.symm (s q) ∈ F := fun q => by
    have h0 := q.2.1 0
    simp only [Pi.neg_apply, Pi.one_apply] at h0
    obtain ⟨x, ⟨hxF, hxe⟩, hx⟩ : s q ∈ e '' (F ∩ e.source) := himg ▸ ⟨hst q, rfl, by
      show 0 ≤ (squareMap d r q).re
      rw [squareMap_re]
      nlinarith⟩
    rwa [← hx, e.left_inv hxe]
  refine ⟨fun q => e.symm (s q), ⟨⟨?_, fun e' he' q hq => ?_⟩, ?_⟩, range_subset_iff.2 hsF, ?_⟩
  · exact e.continuousOn_symm.comp_continuous hs hst
  · have hτ := (plGroupoid (𝓡∂ 3)).compatible_of_mem_maximalAtlas he he'
    exact (hτ.1 (s q) ⟨hst q, hq⟩).comp (isAffineSelectionAt_of_eventually_eq_affine
      (planeInclusion.toAffineMap.comp (squareMap d r)) (Eventually.of_forall fun _ => rfl))
      hs.continuousAt
  · have : CompactSpace (Polyhedra.ball 2) := isCompact_iff_compactSpace.1 isCompact_Icc
    have : T2Space (EuclideanHalfSpace 3) :=
      inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
    have hi : Function.Injective s := fun q q' h => by
      have h1 : squareMap d r q = squareMap d r q' :=
        congrArg (fun y : EuclideanHalfSpace 3 => planePart y.1) h
      have h2 := congrArg Complex.re h1
      have h3 := congrArg Complex.im h1
      rw [squareMap_re, squareMap_re, add_right_inj, mul_right_inj' hr.ne'] at h2
      rw [squareMap_im, squareMap_im, add_right_inj, mul_right_inj' hr.ne'] at h3
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i
      exacts [h2, h3]
    exact e.symm.isOpenEmbedding_restrict.isEmbedding.comp
      ((hs.isClosedEmbedding hi).isEmbedding.codRestrict e.target hst)
  · have h1 : ContinuousAt (fun x => planePart (e x).1) p :=
      continuous_planePart.continuousAt.comp
        (continuous_subtype_val.continuousAt.comp (e.continuousAt hpe))
    refine mem_of_superset (inter_mem_nhdsWithin F (inter_mem (e.open_source.mem_nhds hpe)
      (h1.eventually (Metric.ball_mem_nhds z hr)))) ?_
    rintro x ⟨hxF, hxe, hx⟩
    obtain ⟨-, h2, h3⟩ : e x ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} :=
      himg ▸ mem_image_of_mem e ⟨hxF, hxe⟩
    have h4 : ‖planePart (e x).1 - z‖ < r := by rwa [← dist_eq_norm]
    have h5 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h4)
    have h6 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h4)
    rw [Complex.sub_re] at h5
    rw [Complex.sub_im] at h6
    have h7 : 0 ≤ (planePart (e x).1).re := h3
    let q : Fin 2 → ℝ := ![((planePart (e x).1).re - d.re) / r, ((planePart (e x).1).im - d.im) / r]
    have hq : ∀ i, -1 ≤ q i ∧ q i ≤ 1 := fun i => by
      have h8 : d.re - r ≤ (planePart (e x).1).re := by
        rcases max_choice z.re r with h | h
        · show max z.re r - r ≤ _
          rw [h]
          linarith
        · show max z.re r - r ≤ _
          rw [h, sub_self]
          exact h7
      fin_cases i
      · show -1 ≤ ((planePart (e x).1).re - d.re) / r ∧ ((planePart (e x).1).re - d.re) / r ≤ 1
        rw [le_div_iff₀ hr, div_le_iff₀ hr]
        constructor <;> linarith
      · show -1 ≤ ((planePart (e x).1).im - z.im) / r ∧ ((planePart (e x).1).im - z.im) / r ≤ 1
        rw [le_div_iff₀ hr, div_le_iff₀ hr]
        constructor <;> linarith
    have hqx : squareMap d r q = planePart (e x).1 := Complex.ext
      (by rw [squareMap_re]; exact (congrArg _ (mul_div_cancel₀ _ hr.ne')).trans (by ring))
      (by rw [squareMap_im]; exact (congrArg _ (mul_div_cancel₀ _ hr.ne')).trans (by ring))
    refine ⟨⟨q, fun i => (hq i).1, fun i => (hq i).2⟩, ?_⟩
    show e.symm (planePoint (squareMap d r q)) = x
    rw [hqx, planePoint_planePart h2, e.left_inv hxe]

/-- **Subsurfaces of the boundary** of a piecewise-linear 3-manifold are the piecewise-linear
surfaces, with or without boundary, which lie in the boundary. -/
theorem isBoundarySubsurface_iff_isSubmanifold {F : Set M} : IsBoundarySubsurface F ↔
    F ⊆ (𝓡∂ 3).boundary M ∧ Polyhedra.IsSubmanifold (𝓡∂ 3) 2 F := by
  refine ⟨fun h => ⟨fun p hp => ?_, h.isSubmanifold⟩, fun h =>
    isBoundarySubsurface_of_isSubmanifold h.1 h.2⟩
  obtain ⟨e, -, hpe, himg⟩ := h p hp
  exact (Brouwer.isBoundaryPoint_halfSpace_iff e hpe).2 (himg ▸ mem_image_of_mem e ⟨hp, hpe⟩ :
    e p ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1}).2.1

end PL
