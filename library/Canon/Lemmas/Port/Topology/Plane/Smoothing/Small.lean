import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion
import Canon.Lemmas.Port.Topology.Plane.Smoothing.Region
import Mathlib.Topology.UnitInterval

/-!
# A small smoothing of a plane embedding, by a motion of the plane

An embedding of an open set `V` of the plane, regular near a relatively closed set `K`, is made
regular near `K` and a compact `C ⊆ V` by an arbitrarily small change: it is preceded by the end of
a motion of the plane with compact support in `V`. The change is done in small round windows about
the points of a square grid, in four classes of windows pairwise apart, and the motion in a window
is the contraction of the change towards its centre.

Route: the smoothing in one disc is `exists_isSmoothingOf_ball`; no approximation theorem is used.

## Main definitions

* `Port.IsPlaneMotion V τ`: a motion of the plane with compact support in `V`.

## Main results

* `Port.exists_small_motion_regular`: the small smoothing.
-/

noncomputable section

open Complex Set Metric Function Filter
open scoped Topology unitInterval

namespace Port

/-- A continuous family of bijections of the plane, starting at the identity and supported in a
compact subset of `V`. -/
structure IsPlaneMotion (V : Set ℂ) (τ : I → ℂ → ℂ) : Prop where
  continuous : Continuous fun p : I × ℂ => τ p.1 p.2
  bijective : ∀ t, Bijective (τ t)
  zero : ∀ z, τ 0 z = z
  exists_support : ∃ S, IsCompact S ∧ S ⊆ V ∧ ∀ t z, z ∉ S → τ t z = z

namespace IsPlaneMotion

variable {V W : Set ℂ} {τ τ' : I → ℂ → ℂ}

/-- The constant family at the identity is a plane motion. -/
theorem id (V : Set ℂ) : IsPlaneMotion V fun _ z => z :=
  ⟨continuous_snd, fun _ => bijective_id, fun _ => rfl, ∅, isCompact_empty, empty_subset _,
    fun _ _ _ => rfl⟩

/-- A plane motion supported in a set is one for a larger set. -/
theorem mono (h : IsPlaneMotion W τ) (hWV : W ⊆ V) : IsPlaneMotion V τ :=
  ⟨h.continuous, h.bijective, h.zero, h.exists_support.imp fun _ hS =>
    ⟨hS.1, hS.2.1.trans hWV, hS.2.2⟩⟩

/-- The pointwise composition of two motions. -/
theorem comp (h : IsPlaneMotion V τ) (h' : IsPlaneMotion V τ') :
    IsPlaneMotion V fun t z => τ t (τ' t z) := by
  obtain ⟨S, hS, hSV, hSe⟩ := h.exists_support
  obtain ⟨S', hS', hSV', hSe'⟩ := h'.exists_support
  refine ⟨h.continuous.comp (continuous_fst.prodMk h'.continuous),
    fun t => (h.bijective t).comp (h'.bijective t), fun z => by rw [h'.zero, h.zero],
    S ∪ S', hS.union hS', union_subset hSV hSV', fun t z hz => ?_⟩
  rw [mem_union, not_or] at hz
  rw [hSe' t z hz.2, hSe t z hz.1]

/-- A plane motion fixes the points outside its set. -/
theorem apply_of_notMem (h : IsPlaneMotion V τ) (t : I) {z : ℂ} (hz : z ∉ V) : τ t z = z :=
  let ⟨_, _, hSV, hSe⟩ := h.exists_support
  hSe t z fun hzS => hz (hSV hzS)

/-- A plane motion preserves its set. -/
theorem mapsTo (h : IsPlaneMotion V τ) (t : I) : MapsTo (τ t) V V := fun z hz => by
  by_contra hV
  exact hV (((h.bijective t).1 (h.apply_of_notMem t hV)).symm ▸ hz)

end IsPlaneMotion

/-- The contraction of a bijection of the plane, the identity off a closed disc, to the identity,
within that disc. -/
theorem exists_motion_of_bijective {ψ : ℂ → ℂ} (hc : Continuous ψ) (hb : Bijective ψ) {a : ℂ}
    {r : ℝ} (hψ : ∀ z, r < ‖z - a‖ → ψ z = z) {W : Set ℂ} (hW : closedBall a r ⊆ W) :
    ∃ τ, IsPlaneMotion W τ ∧ τ 1 = ψ := by
  set d : ℂ → ℂ := fun z => ψ z - z with hd
  have hd0 : ∀ z, r < ‖z - a‖ → d z = 0 := fun z hz => by simp [hd, hψ z hz]
  obtain ⟨B, hB⟩ : ∃ B, ∀ z, ‖d z‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn
      (hc.sub continuous_id).continuousOn
    refine ⟨max B 0, fun z => ?_⟩
    rcases le_or_gt ‖z - a‖ r with h | h
    · exact (hB z (mem_closedBall_iff_norm.2 h)).trans (le_max_left _ _)
    · rw [hd0 z h, norm_zero]
      exact le_max_right _ _
  set τ : I → ℂ → ℂ := fun t z => z + (t : ℝ) • d (a + (t : ℝ)⁻¹ • (z - a)) with hτ
  have hτc : Continuous fun p : I × ℂ => τ p.1 p.2 := by
    refine continuous_snd.add (continuous_iff_continuousAt.2 fun p => ?_)
    rcases eq_or_ne (p.1 : ℝ) 0 with h0 | h0
    · rw [ContinuousAt, h0, zero_smul]
      refine squeeze_zero_norm (a := fun q : I × ℂ => (q.1 : ℝ) * B) (fun q => ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg q.1.2.1]
        exact mul_le_mul_of_nonneg_left (hB _) q.1.2.1
      · exact Continuous.tendsto' (by fun_prop) p 0 (by simp [h0])
    · have h1 : ContinuousAt (fun q : I × ℂ => (q.1 : ℝ)) p := by fun_prop
      refine h1.smul ((hc.sub continuous_id).continuousAt.comp ?_)
      exact continuousAt_const.add ((h1.inv₀ h0).smul (by fun_prop))
  refine ⟨τ, ⟨hτc, fun t => ?_, fun z => by simp [hτ], closedBall a r, isCompact_closedBall a r,
    hW, fun t z hz => ?_⟩, funext fun z => by simp [hτ, hd]⟩
  · rcases t.2.1.eq_or_lt with h0 | hpos
    · have : τ t = id := funext fun z => by simp [hτ, ← h0]
      rw [this]
      exact bijective_id
    · let A : ℂ ≃ ℂ :=
        { toFun := fun z => a + (t : ℝ) • (z - a)
          invFun := fun z => a + (t : ℝ)⁻¹ • (z - a)
          left_inv := fun z => by simp [hpos.ne']
          right_inv := fun z => by simp [hpos.ne'] }
      have : τ t = A ∘ ψ ∘ A.symm := funext fun z => by
        show z + (t : ℝ) • d _ = a + (t : ℝ) • (ψ (a + (t : ℝ)⁻¹ • (z - a)) - a)
        simp only [hd, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        abel
      rw [this]
      exact A.bijective.comp (hb.comp A.symm.bijective)
  · rw [mem_closedBall_iff_norm, not_le] at hz
    rcases t.2.1.eq_or_lt with h0 | hpos
    · simp [hτ, ← h0]
    · show z + (t : ℝ) • d _ = z
      rw [hd0, smul_zero, add_zero]
      rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
      exact hz.trans_le (le_mul_of_one_le_left (norm_nonneg _)
        (one_le_inv_iff₀.2 ⟨hpos, t.2.2⟩))

variable {V O K : Set ℂ} {g : ℂ → ℂ}

/-- Smoothing in a round window by a motion supported there. -/
theorem exists_window_motion (hg : ContinuousOn g V) (hi : InjOn g V)
    (hO : IsOpen O) (hOV : O ⊆ V) (hreg : ∀ z ∈ O, IsRegularAt g z) (hK : closure K ∩ V ⊆ K)
    (hKO : K ⊆ O) {a : ℂ} {R r : ℝ} (hR : 0 < R) (hRr : R < r) (hrV : ball a r ⊆ V) :
    ∃ τ, IsPlaneMotion (ball a r) τ ∧
      ∃ O', IsOpen O' ∧ O' ⊆ V ∧ K ∪ ball a R ⊆ O' ∧ ∀ z ∈ O', IsRegularAt (g ∘ τ 1) z := by
  classical
  set W := ball a r
  have hgW : ContinuousOn g W := hg.mono hrV
  have hiW : InjOn g W := hi.mono hrV
  obtain ⟨g₁, ⟨S, hS, hSW, hSe⟩, hc₁, hi₁, him, O₁, hO₁, hO₁W, hK₁, hreg₁⟩ :=
    exists_isSmoothingOf_ball (V := W) (K := K ∩ W) isOpen_ball hgW hiW (hO.inter isOpen_ball)
      inter_subset_right (fun z hz => hreg z hz.1)
      (fun z hz => ⟨hK ⟨closure_mono inter_subset_left hz.1, hrV hz.2⟩, hz.2⟩)
      (inter_subset_inter_left _ hKO) hR (closedBall_subset_ball hRr)
  let e : OpenPartialHomeomorph ℂ ℂ :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hiW.toPartialEquiv _ W) hgW
      (fun U hU => by
        rw [domRestrict_eq, image_comp]
        refine isOpen_image_of_planeCharts hasPlaneCharts_plane hasPlaneCharts_plane ?_ ?_ ?_
        · exact isOpen_ball.isOpenMap_subtype_val U hU
        · exact hgW.mono (Subtype.coe_image_subset _ _)
        · exact hiW.mono (Subtype.coe_image_subset _ _)) isOpen_ball
  have hes : e.source = W := rfl
  have het : e.target = g '' W := rfl
  have hef : ∀ z, e z = g z := fun z => rfl
  set ψ : ℂ → ℂ := fun z => if z ∈ W then e.symm (g₁ z) else z with hψd
  have hm : ∀ z ∈ W, g₁ z ∈ e.target := fun z hz => het ▸ him ▸ mem_image_of_mem g₁ hz
  have hψW : ∀ z ∈ W, ψ z ∈ W ∧ g (ψ z) = g₁ z := fun z hz => by
    rw [show ψ z = e.symm (g₁ z) from if_pos hz]
    exact ⟨hes ▸ e.map_target (hm z hz), by rw [← hef, e.right_inv (hm z hz)]⟩
  have hψS : ∀ z, z ∉ S → ψ z = z := fun z hz => by
    by_cases h : z ∈ W
    · exact hiW (hψW z h).1 h (by rw [(hψW z h).2, hSe z hz])
    · exact if_neg h
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ W
    · refine ((e.continuousOn_symm.comp hc₁ hm).congr fun w hw => ?_).continuousAt
        (isOpen_ball.mem_nhds hz)
      exact if_pos hw
    · exact continuousAt_id.congr
        (eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds fun h => hz (hSW h))
          fun w hw => (hψS w hw).symm)
  have hψb : Bijective ψ := by
    refine ⟨fun x y h => ?_, fun w => ?_⟩
    · by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
      · exact hi₁ hx hy (by rw [← (hψW x hx).2, ← (hψW y hy).2, h])
      · exact absurd ((hψS y fun hyS => hy (hSW hyS)) ▸ h ▸ (hψW x hx).1) hy
      · exact absurd ((hψS x fun hxS => hx (hSW hxS)) ▸ h.symm ▸ (hψW y hy).1) hx
      · rwa [hψS x fun hxS => hx (hSW hxS), hψS y fun hyS => hy (hSW hyS)] at h
    · by_cases hw : w ∈ W
      · obtain ⟨z, hz, hze⟩ := him.superset (mem_image_of_mem g hw)
        exact ⟨z, hiW (hψW z hz).1 hw ((hψW z hz).2.trans hze)⟩
      · exact ⟨w, hψS w fun h => hw (hSW h)⟩
  obtain ⟨r₀, hr₀, hS₀⟩ : ∃ r₀ < r, S ⊆ closedBall a r₀ := by
    obtain ⟨r₀, hr₀, h⟩ := exists_lt_subset_ball hS.isClosed hSW
    exact ⟨r₀, hr₀, h.trans ball_subset_closedBall⟩
  obtain ⟨τ, hτ, hτ1⟩ := exists_motion_of_bijective hψc hψb (a := a) (r := r₀)
    (fun z hz => hψS z fun h => (mem_closedBall_iff_norm.1 (hS₀ h)).not_gt hz)
    (closedBall_subset_ball hr₀ : closedBall a r₀ ⊆ W)
  refine ⟨τ, hτ, O₁ ∪ O \ S, hO₁.union (hO.sdiff hS.isClosed),
    union_subset (hO₁W.trans hrV) (sdiff_subset.trans hOV), ?_, ?_⟩
  · rintro z (hz | hz)
    · by_cases h : z ∈ W
      · exact .inl (hK₁ (.inl ⟨hz, h⟩))
      · exact .inr ⟨hKO hz, fun h' => h (hSW h')⟩
    · exact .inl (hK₁ (.inr hz))
  · rw [hτ1]
    rintro z (hz | hz)
    · exact (hreg₁ z hz).congr_of_eventuallyEq (eventually_of_mem
        (isOpen_ball.mem_nhds (hO₁W hz)) fun w hw => (hψW w hw).2)
    · exact (hreg z hz.1).congr_of_eventuallyEq (eventually_of_mem
        (hS.isClosed.isOpen_compl.mem_nhds hz.2) fun w hw => congrArg g (hψS w hw))

/-- Smoothing in finitely many windows pairwise apart moves a point within one window only. -/
theorem exists_motion_apart (hg : ContinuousOn g V) (hi : InjOn g V)
    (hO : IsOpen O) (hOV : O ⊆ V) (hreg : ∀ z ∈ O, IsRegularAt g z) (hK : closure K ∩ V ⊆ K)
    (hKO : K ⊆ O) {ι : Type*} {a : ι → ℂ} {R' R r : ℝ} (hR : 0 < R) (hR' : R' < R) (hRr : R < r)
    (t : Finset ι) (hrV : ∀ i ∈ t, ball (a i) r ⊆ V)
    (hd : (t : Set ι).PairwiseDisjoint fun i => ball (a i) r) :
    ∃ τ, IsPlaneMotion V τ ∧
      (∀ s z, τ s z = z ∨ ∃ i ∈ t, z ∈ ball (a i) r ∧ τ s z ∈ ball (a i) r) ∧
      ∃ O', IsOpen O' ∧ O' ⊆ V ∧ (K ∪ ⋃ i ∈ t, closedBall (a i) R') ⊆ O' ∧
        ∀ z ∈ O', IsRegularAt (g ∘ τ 1) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨_, .id V, fun _ _ => .inl rfl, O, hO, hOV, by simpa using hKO, hreg⟩
  | insert j t hj ih =>
    obtain ⟨τ, hτ, hτw, O₁, hO₁, hO₁V, hK₁, hreg₁⟩ :=
      ih (fun i hi => hrV i (Finset.mem_insert_of_mem hi))
        (hd.subset (Finset.coe_subset.2 (Finset.subset_insert j t)))
    have hc : ContinuousOn (g ∘ τ 1) V :=
      hg.comp (hτ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (hτ.mapsTo 1)
    have hi₁ : InjOn (g ∘ τ 1) V := hi.comp (hτ.bijective 1).1.injOn (hτ.mapsTo 1)
    obtain ⟨ν, hν, O₂, hO₂, hO₂V, hK₂, hreg₂⟩ := exists_window_motion hc hi₁ hO₁ hO₁V hreg₁
      (K := K ∪ ⋃ i ∈ t, closedBall (a i) R')
      (by
        rw [closure_union, (isClosed_biUnion_finset fun x _ => isClosed_closedBall).closure_eq,
          union_inter_distrib_right]
        exact union_subset_union hK inter_subset_left)
      hK₁ hR hRr (hrV j (Finset.mem_insert_self j t))
    refine ⟨fun s z => τ s (ν s z), hτ.comp (hν.mono (hrV j (Finset.mem_insert_self j t))),
      fun s z => ?_, O₂, hO₂, hO₂V, ?_, hreg₂⟩
    · dsimp only
      by_cases hz : z ∈ ball (a j) r
      · refine .inr ⟨j, Finset.mem_insert_self j t, hz, ?_⟩
        rcases hτw s (ν s z) with h | ⟨i, hi', hm, -⟩
        · rw [h]; exact hν.mapsTo s hz
        · exact absurd hm (disjoint_left.1 (hd (Finset.mem_coe.2 (Finset.mem_insert_self j t))
            (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi')) fun h => hj (h ▸ hi'))
            (hν.mapsTo s hz))
      · rw [hν.apply_of_notMem s hz]
        exact (hτw s z).imp_right fun ⟨i, hi', h⟩ => ⟨i, Finset.mem_insert_of_mem hi', h⟩
    · rw [Finset.set_biUnion_insert]
      refine union_subset (subset_union_left.trans (subset_union_left.trans hK₂)) (union_subset
        ((closedBall_subset_ball hR').trans (subset_union_right.trans hK₂)) ?_)
      exact subset_union_right.trans (subset_union_left.trans hK₂)

/-- A point of the square grid of mesh `δ`. -/
private def gridPoint (δ : ℝ) (p : ℤ × ℤ) : ℂ := ⟨δ * p.1, δ * p.2⟩

/-- Every point is within three quarters of the mesh of the grid. -/
private theorem exists_gridPoint_near {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ∃ p, z ∈ ball (gridPoint δ p) (3 / 4 * δ) := by
  refine ⟨(round (z.re / δ), round (z.im / δ)), ?_⟩
  have key : ∀ x : ℝ, |x - δ * round (x / δ)| ≤ δ / 2 := fun x => by
    have h := abs_sub_round (x / δ)
    calc |x - δ * round (x / δ)| = δ * |x / δ - round (x / δ)| := by
          rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub, mul_div_cancel₀ _ hδ.ne']
      _ ≤ δ / 2 := by nlinarith
  have h1 := sq_abs (z.re - δ * round (z.re / δ))
  have h2 := sq_abs (z.im - δ * round (z.im / δ))
  rw [mem_ball, dist_eq, ← sq_lt_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, normSq_apply]
  simp only [gridPoint, sub_re, sub_im]
  nlinarith [key z.re, key z.im, abs_nonneg (z.re - δ * round (z.re / δ)),
    abs_nonneg (z.im - δ * round (z.im / δ))]

/-- Windows about distinct grid points of one class are apart. -/
private theorem disjoint_ball_gridPoint {δ : ℝ} (hδ : 0 < δ) {p q : ℤ × ℤ} (hne : p ≠ q)
    (h : ((p.1 : ZMod 2), (p.2 : ZMod 2)) = ((q.1 : ZMod 2), (q.2 : ZMod 2))) :
    Disjoint (ball (gridPoint δ p) (9 / 10 * δ)) (ball (gridPoint δ q) (9 / 10 * δ)) := by
  refine ball_disjoint_ball ?_
  have key : ∀ i j : ℤ, (i : ZMod 2) = j → i ≠ j → (2 : ℝ) ≤ |(i : ℝ) - j| := fun i j h hne => by
    have h' := (ZMod.intCast_eq_intCast_iff' i j 2).1 h
    exact_mod_cast (show (2 : ℤ) ≤ |i - j| by
      rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega)
  rw [Prod.mk.injEq] at h
  rw [dist_eq]
  rcases eq_or_ne p.1 q.1 with h1 | h1
  · have h2 := key _ _ h.2 fun h2 => hne (Prod.ext h1 h2)
    refine le_trans ?_ (abs_im_le_norm _)
    simp only [gridPoint, sub_im, ← mul_sub, abs_mul, abs_of_pos hδ]
    nlinarith
  · have h2 := key _ _ h.1 h1
    refine le_trans ?_ (abs_re_le_norm _)
    simp only [gridPoint, sub_re, ← mul_sub, abs_mul, abs_of_pos hδ]
    nlinarith

/-- An embedding regular near `K` becomes regular near `K ∪ C` after a motion of the plane with
compact support in the domain which changes it as little as wanted. -/
theorem exists_small_motion_regular (hV : IsOpen V) (hg : ContinuousOn g V) (hi : InjOn g V)
    (hO : IsOpen O) (hOV : O ⊆ V) (hreg : ∀ z ∈ O, IsRegularAt g z) (hK : closure K ∩ V ⊆ K)
    (hKO : K ⊆ O) {C : Set ℂ} (hC : IsCompact C) (hCV : C ⊆ V) {η : ℝ} (hη : 0 < η) :
    ∃ τ, IsPlaneMotion V τ ∧ (∀ z, ‖g (τ 1 z) - g z‖ < η) ∧
      ∃ O', IsOpen O' ∧ O' ⊆ V ∧ K ∪ C ⊆ O' ∧ ∀ z ∈ O', IsRegularAt (g ∘ τ 1) z := by
  classical
  obtain ⟨ρ, hρ, hρV⟩ := hC.exists_cthickening_subset_open hV hCV
  set N := cthickening ρ C
  obtain ⟨θ, hθ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hC.cthickening.uniformContinuousOn_of_continuous (hg.mono hρV)) (η / 100) (by positivity)
  obtain ⟨δ, hδ, hδρ, hδθ⟩ : ∃ δ > 0, 2 * δ ≤ ρ ∧ 2 * δ ≤ θ :=
    ⟨min ρ θ / 2, by positivity, by linarith [min_le_left ρ θ], by linarith [min_le_right ρ θ]⟩
  obtain ⟨P, hP⟩ := hC.elim_finite_subcover
    (fun p : {p : ℤ × ℤ // (ball (gridPoint δ p) (3 / 4 * δ) ∩ C).Nonempty} =>
      ball (gridPoint δ p) (3 / 4 * δ)) (fun _ => isOpen_ball) fun z hz => by
        obtain ⟨p, hp⟩ := exists_gridPoint_near hδ z
        exact mem_iUnion.2 ⟨⟨p, z, hp, hz⟩, hp⟩
  have hN : ∀ p ∈ P, ball (gridPoint δ p.1) (9 / 10 * δ) ⊆ N := fun p _ z hz => by
    obtain ⟨y, hy, hyC⟩ := p.2
    refine mem_cthickening_of_dist_le z y ρ C hyC ?_
    linarith [dist_triangle_right z y (gridPoint δ p.1), mem_ball.1 hy, mem_ball.1 hz]
  -- one class after another
  let cls : {p : ℤ × ℤ // (ball (gridPoint δ p) (3 / 4 * δ) ∩ C).Nonempty} → ZMod 2 × ZMod 2 :=
    fun p => ((p.1.1 : ZMod 2), (p.1.2 : ZMod 2))
  suffices h : ∀ s : Finset (ZMod 2 × ZMod 2), ∃ τ, IsPlaneMotion V τ ∧
      (∀ z, ‖g (τ 1 z) - g z‖ ≤ (3 ^ s.card - 1) * (η / 100)) ∧
      ∃ O', IsOpen O' ∧ O' ⊆ V ∧
        K ∪ ⋃ p ∈ P.filter (cls · ∈ s), closedBall (gridPoint δ p.1) (3 / 4 * δ) ⊆ O' ∧
        ∀ z ∈ O', IsRegularAt (g ∘ τ 1) z by
    obtain ⟨τ, hτ, hsmall, O', hO', hO'V, hsub, hr⟩ := h Finset.univ
    refine ⟨τ, hτ, fun z => (hsmall z).trans_lt ?_, O', hO', hO'V, (union_subset_union_right K
      (hP.trans ?_)).trans hsub, hr⟩
    · simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]
      linarith
    · simp only [Finset.mem_univ, Finset.filter_true_of_mem fun _ _ => trivial]
      exact iUnion₂_mono fun p _ => ball_subset_closedBall
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .id V, fun z => by simp, O, hO, hOV, by simpa using hKO, hreg⟩
  | insert c s hc ih =>
    obtain ⟨τ, hτ, hsmall, O₁, hO₁, hO₁V, hsub, hr⟩ := ih
    obtain ⟨ν, hν, hνw, O₂, hO₂, hO₂V, hK₂, hr₂⟩ := exists_motion_apart
      (hg.comp (hτ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (hτ.mapsTo 1))
      (hi.comp (hτ.bijective 1).1.injOn (hτ.mapsTo 1)) hO₁ hO₁V hr
      (K := K ∪ ⋃ p ∈ P.filter (cls · ∈ s), closedBall (gridPoint δ p.1) (3 / 4 * δ))
      (by
        rw [closure_union, (isClosed_biUnion_finset fun x _ => isClosed_closedBall).closure_eq,
          union_inter_distrib_right]
        exact union_subset_union hK inter_subset_left)
      hsub (a := fun p : {p : ℤ × ℤ // (ball (gridPoint δ p) (3 / 4 * δ) ∩ C).Nonempty} =>
        gridPoint δ p.1) (R' := 3 / 4 * δ) (R := 4 / 5 * δ) (r := 9 / 10 * δ) (by positivity)
      (by linarith) (by linarith) (P.filter (cls · = c))
      (fun p hp => (hN p (Finset.mem_filter.1 hp).1).trans hρV)
      (fun p hp q hq hpq => disjoint_ball_gridPoint hδ (fun h => hpq (Subtype.ext h))
        ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm))
    refine ⟨fun t z => τ t (ν t z), hτ.comp hν, fun z => ?_, O₂, hO₂, hO₂V, ?_, hr₂⟩
    · dsimp only
      have h0 : (0 : ℝ) ≤ (3 ^ s.card - 1) * (η / 100) :=
        mul_nonneg (sub_nonneg.2 (one_le_pow₀ (by norm_num))) (by positivity)
      rw [Finset.card_insert_of_notMem hc, pow_succ]
      rcases hνw 1 z with h | ⟨p, hp, hz, hνz⟩
      · rw [h]
        refine (hsmall z).trans ?_
        nlinarith
      · have hd := hu _ (hN p (Finset.mem_filter.1 hp).1 hνz) z
          (hN p (Finset.mem_filter.1 hp).1 hz)
          (by linarith [dist_triangle_right (ν 1 z) z (gridPoint δ p.1), mem_ball.1 hνz,
            mem_ball.1 hz])
        rw [dist_eq] at hd
        calc ‖g (τ 1 (ν 1 z)) - g z‖
            = ‖(g (τ 1 (ν 1 z)) - g (ν 1 z)) + (g (ν 1 z) - g z)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ + _ := norm_add_le _ _
          _ ≤ (3 ^ s.card * 3 - 1) * (η / 100) := by nlinarith [hsmall (ν 1 z)]
    · refine union_subset ((subset_union_left.trans subset_union_left).trans hK₂)
        (iUnion₂_subset fun p hp => ?_)
      simp only [Finset.mem_filter, Finset.mem_insert] at hp
      rcases hp.2 with h | h
      · exact (subset_biUnion_of_mem (u := fun p : {p : ℤ × ℤ //
          (ball (gridPoint δ p) (3 / 4 * δ) ∩ C).Nonempty} =>
            closedBall (gridPoint δ p.1) (3 / 4 * δ))
          (Finset.mem_filter.2 ⟨hp.1, h⟩)).trans (subset_union_right.trans hK₂)
      · exact (subset_biUnion_of_mem (u := fun p : {p : ℤ × ℤ //
          (ball (gridPoint δ p) (3 / 4 * δ) ∩ C).Nonempty} =>
            closedBall (gridPoint δ p.1) (3 / 4 * δ))
          (Finset.mem_filter.2 ⟨hp.1, h⟩)).trans
          (subset_union_right.trans (subset_union_left.trans hK₂))

end Port
