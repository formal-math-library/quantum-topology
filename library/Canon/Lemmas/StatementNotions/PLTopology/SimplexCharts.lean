import Canon.Lemmas.StatementNotions.PLTopology.HalfSpace
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Simplices in manifolds

Every point of a compact piecewise-linear manifold has a neighbourhood that is a simplex, of which
only one face lies in the boundary.

## Main results

* `FurtherNotions.SimplexCharts.exists_simplex`: the simplex.
-/

open Set Topology PLBlob PLTopology Function

noncomputable section

namespace FurtherNotions.SimplexCharts

variable {k : ℕ}

/-- The coordinates of a point of a simplex, without that of one vertex; the first one is that of
the vertex `l`. -/
def coord (l : Fin (k + 2)) : (Fin (k + 2) → ℝ) →ₗ[ℝ] Fin (k + 1) → ℝ :=
  .funLeft ℝ ℝ (Fin.cons l fun j ↦ l.succAbove j.succ)

/-- The vector with sum zero that has the given coordinates. -/
def ofCoord (l : Fin (k + 2)) (w : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ :=
  l.insertNth (w 0) (Fin.cons (-∑ j, w j) fun j ↦ w j.succ)

theorem coord_ofCoord (l : Fin (k + 2)) (w : Fin (k + 1) → ℝ) : coord l (ofCoord l w) = w :=
  funext <| Fin.cases (by simp [coord, ofCoord]) fun j ↦ by simp [coord, ofCoord]

theorem sum_ofCoord (l : Fin (k + 2)) (w : Fin (k + 1) → ℝ) : ∑ m, ofCoord l w m = 0 := by
  rw [Fin.sum_univ_succAbove _ l, Fin.sum_univ_succ]
  simp [ofCoord, Fin.sum_univ_succ w]

theorem ofCoord_coord {l : Fin (k + 2)} {v : Fin (k + 2) → ℝ} (hv : ∑ m, v m = 0) :
    ofCoord l (coord l v) = v := by
  rw [Fin.sum_univ_succAbove _ l, Fin.sum_univ_succ] at hv
  refine funext <| (Fin.forall_iff_succAbove l).2
    ⟨by simp [coord, ofCoord], Fin.cases ?_ fun j ↦ ?_⟩
  · simp [coord, ofCoord, Fin.sum_univ_succ]
    linarith
  · simp [coord, ofCoord]

theorem continuous_ofCoord (l : Fin (k + 2)) : Continuous (ofCoord l) := by
  refine continuous_pi <| (Fin.forall_iff_succAbove l).2 ⟨?_, Fin.cases ?_ fun j ↦ ?_⟩
  all_goals simp only [ofCoord, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Fin.cons_zero, Fin.cons_succ]; fun_prop

/-- A small simplex in a half space around one of its points; only the face opposite to the vertex
`l` lies in the boundary. -/
theorem exists_simplex_halfSpace (l : Fin (k + 2)) {p : Fin (k + 1) → ℝ} (hp : p ∈ halfSpace k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ stdSimplex ℝ (Fin (k + 2)), ∃ a : (Fin (k + 2) → ℝ) →ᵃ[ℝ] Fin (k + 1) → ℝ, a b = p ∧
      InjOn a (stdSimplex ℝ (Fin (k + 2))) ∧ a '' stdSimplex ℝ (Fin (k + 2)) ∈ 𝓝[halfSpace k] p ∧
        (∀ m ≠ l, 0 < b m) ∧ ∀ c ∈ stdSimplex ℝ (Fin (k + 2)), dist (a c) p < ε ∧
          a c ∈ halfSpace k ∧ (a c 0 = 0 ↔ b l = 0 ∧ c l = 0) := by
  have hp' : 0 ≤ p 0 := hp
  obtain ⟨t, ht0, ht1, htp⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (p 0 = 0 ∧ t = 0 ∨ 0 < p 0 ∧ 0 < t) := by
    rcases hp'.eq_or_lt with h | h
    exacts [⟨0, le_rfl, one_pos, .inl ⟨h.symm, rfl⟩⟩, ⟨2⁻¹, by norm_num, by norm_num, .inr ⟨h,
      by norm_num⟩⟩]
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hd : 0 < (1 - t) / (k + 1) := div_pos (sub_pos.2 ht1) hk
  let b : Fin (k + 2) → ℝ := l.insertNth t fun _ ↦ (1 - t) / (k + 1)
  have hbl : b l = t := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) _ _ _
  have hb (j) : b (l.succAbove j) = (1 - t) / (k + 1) :=
    Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) _ _ _ _
  have hbΔ : b ∈ stdSimplex ℝ (Fin (k + 2)) :=
    ⟨(Fin.forall_iff_succAbove l).2 ⟨hbl ▸ ht0, fun j ↦ hb j ▸ hd.le⟩, by
      simp [Fin.sum_univ_succAbove _ l, hbl, hb, mul_div_cancel₀ _ hk.ne']⟩
  obtain ⟨r, hr, hrε, hrp⟩ : ∃ r : ℝ, 0 < r ∧ r < ε ∧ (p 0 = 0 ∨ r ≤ p 0) := by
    rcases hp'.eq_or_lt with h | h
    · exact ⟨ε / 2, half_pos hε, half_lt_self hε, .inl h.symm⟩
    · exact ⟨min (ε / 2) (p 0), lt_min (half_pos hε) h, (min_le_left _ _).trans_lt
        (half_lt_self hε), .inr (min_le_right _ _)⟩
  let a : (Fin (k + 2) → ℝ) →ᵃ[ℝ] Fin (k + 1) → ℝ :=
    .const ℝ _ p + (r • coord l).toAffineMap.comp (.id ℝ _ - .const ℝ _ b)
  have ha (c) : a c = p + r • coord l (c - b) := rfl
  refine ⟨b, hbΔ, a, by simp [ha], fun c hc c' hc' h ↦ ?_, ?_,
    (Fin.forall_iff_succAbove l).2 ⟨fun h ↦ absurd rfl h, fun j _ ↦ hb j ▸ hd⟩, fun c hc ↦ ?_⟩
  · have h1 {c} (hc : c ∈ stdSimplex ℝ (Fin (k + 2))) : ofCoord l (coord l (c - b)) = c - b :=
      ofCoord_coord (by simp [Finset.sum_sub_distrib, hc.2, hbΔ.2])
    refine sub_left_injective ((h1 hc).symm.trans (.trans (congrArg _ ?_) (h1 hc')))
    exact smul_right_injective _ hr.ne' (add_left_cancel h)
  · let F (u : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ := b + ofCoord l (r⁻¹ • (u - p))
    have hF : Continuous F := by have := continuous_ofCoord l; fun_prop
    have hFp : F p = b := by
      have := ofCoord_coord (l := l) (v := 0) (by simp)
      rw [map_zero] at this
      simp [F, this]
    have hpos {m} (hm : 0 < b m) : ∀ᶠ u in 𝓝 p, 0 < F u m :=
      ((continuous_apply m).comp hF).continuousAt.eventually_const_lt (by simpa [hFp])
    have hl : ∀ᶠ u in 𝓝[halfSpace k] p, 0 ≤ F u l := by
      rcases htp with ⟨h0, rfl⟩ | ⟨-, h0⟩
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have h1 : F u l = r⁻¹ * u 0 := by simp [F, ofCoord, hbl, h0]
        exact h1 ▸ mul_nonneg (inv_nonneg.2 hr.le) hu
      · filter_upwards [nhdsWithin_le_nhds (hpos (hbl ▸ h0))] with u hu using hu.le
    filter_upwards [hl, nhdsWithin_le_nhds (Filter.eventually_all.2 fun j ↦ hpos (hb j ▸ hd))]
      with u h h'
    refine ⟨F u, ⟨(Fin.forall_iff_succAbove l).2 ⟨h, fun j ↦ (h' j).le⟩, ?_⟩, ?_⟩
    · simp [F, Finset.sum_add_distrib, hbΔ.2, sum_ofCoord]
    · simp [ha, F, coord_ofCoord, smul_smul, mul_inv_cancel₀ hr.ne']
  · have h0 : a c 0 = p 0 + r * (c l - t) := by
      rw [ha, ← hbl]
      rfl
    have hcl : 0 ≤ c l := hc.1 l
    refine ⟨?_, ?_⟩
    · have h1 (m) : |c m - b m| ≤ 1 := (abs_sub_le_of_le_of_le (hc.1 m)
        (stdSimplex.le_one ⟨c, hc⟩ m) (hbΔ.1 m) (stdSimplex.le_one ⟨b, hbΔ⟩ m)).trans_eq
          (sub_zero 1)
      rw [ha, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
      refine (mul_le_of_le_one_right hr.le ?_).trans_lt hrε
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ h1 _
    · rcases htp with ⟨hp0, rfl⟩ | ⟨hp0, ht⟩
      · rw [hp0, sub_zero, zero_add] at h0
        refine ⟨(mul_nonneg hr.le hcl).trans_eq h0.symm, ?_⟩
        rw [h0, hbl, mul_eq_zero, or_iff_right hr.ne', eq_self_iff_true, true_and]
      · have h1 : 0 < a c 0 := by
          rw [h0]
          nlinarith [hrp.resolve_left hp0.ne']
        exact ⟨h1.le, iff_of_false h1.ne' fun h ↦ ht.ne' (hbl.symm.trans h.1)⟩

/-- **Every point of a manifold lies in a small simplex**, of which only the face opposite to the
vertex `l` lies in the boundary, if the point does. -/
theorem exists_simplex {Y : Manifold k} (y : Y) (l : Fin (k + 1)) :
    ∃ (b : stdSimplex ℝ (Fin (k + 1))) (i : stdSimplex ℝ (Fin (k + 1)) → Y), IsPL i ∧ Injective i ∧
      i b = y ∧ range i ∈ 𝓝 y ∧ (∀ m ≠ l, 0 < b.1 m) ∧
        ∀ c, i c ∈ Y.rim ↔ b.1 l = 0 ∧ c.1 l = 0 := by
  cases k with
  | zero =>
    obtain ⟨B, hBY, hB, ⟨e⟩⟩ := Y.isLocallyCube y y.2
    refine ⟨default, fun _ ↦ y, isPL_of_affine continuous_const (.const ℝ _ y.1) fun _ ↦ rfl,
      injective_of_subsingleton _, rfl, ?_, fun m h ↦ absurd (Subsingleton.elim (α := Fin 1) m l) h,
      fun c ↦ ?_⟩
    · filter_upwards [preimage_coe_mem_nhds_subtype.2 hB] with z hz
      have : (⟨z, hz⟩ : B) = ⟨y, mem_of_mem_nhdsWithin y.2 hB⟩ :=
        EquivLike.injective e (Subtype.ext (Subsingleton.elim _ _))
      exact ⟨default, Subtype.ext (congrArg Subtype.val this).symm⟩
    · exact iff_of_false id fun h ↦ one_ne_zero h.1
  | succ k =>
    obtain ⟨p, hp⟩ := exists_sameGerm_halfSpace y
    obtain ⟨B, hBY, D, hDH, hB, hD, e, hyB, rfl⟩ := sameGerm_iff.1 hp
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhdsWithin_iff.1
      (mem_nhdsWithin_germ hDH hBY e.symm (e ⟨y, hyB⟩) hD (by simpa using hB))
    obtain ⟨b, hb, a, hab, ha, haH, hbl, hc⟩ := exists_simplex_halfSpace l (hDH (e ⟨y, hyB⟩).2) hε
    have hmem (c : stdSimplex ℝ (Fin (k + 2))) := hεS ⟨(hc c c.2).1, (hc c c.2).2.1⟩
    let j (c : stdSimplex ℝ (Fin (k + 2))) : D := ⟨a c, (hmem c).choose⟩
    have hj : IsPL j := isPL_of_affine (Continuous.subtype_mk
      (a.continuous_of_finiteDimensional.comp continuous_subtype_val) _) a fun _ ↦ rfl
    refine ⟨⟨b, hb⟩, inclusion hBY ∘ e.symm ∘ j, (isPL_inclusion hBY).comp (e.symm.isPL.comp hj),
      ?_, ?_, ?_, hbl, fun c ↦ ?_⟩
    · exact (inclusion_injective hBY).comp ((EquivLike.injective e.symm).comp fun c c' h ↦
        Subtype.ext (ha c.2 c'.2 (congrArg Subtype.val h)))
    · have : j ⟨b, hb⟩ = e ⟨y, hyB⟩ := Subtype.ext hab
      simp [this]
    · obtain ⟨S, hSB, hS, hSa, -⟩ := exists_restrict hBY hB e hyB (S := a '' stdSimplex ℝ _)
        (by rintro _ ⟨c, hc, rfl⟩; exact (hmem ⟨c, hc⟩).choose) (nhdsWithin_mono _ hDH haH)
      filter_upwards [preimage_coe_mem_nhds_subtype.2 hS] with z hz
      obtain ⟨c, hc, hcz⟩ := (hSa ⟨z, hSB hz⟩).1 hz
      have : j ⟨c, hc⟩ = e ⟨z, hSB hz⟩ := Subtype.ext hcz
      exact ⟨⟨c, hc⟩, by simp [this]⟩
    · have h := (mem_boundarySet_iff_of_germ (k := k + 1) hDH hBY e.symm.toHomeomorph (j c)
        (hmem c).choose_spec.1 (hmem c).choose_spec.2).symm.trans
          (mem_boundarySet_halfSpace_iff (hDH (j c).2))
      exact (Manifold.mem_range_incl_iff.trans (mem_boundarySet_iff _).symm).trans
        (h.trans (hc c c.2).2.2)

end FurtherNotions.SimplexCharts
