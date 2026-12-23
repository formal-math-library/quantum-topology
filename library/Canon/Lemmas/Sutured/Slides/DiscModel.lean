/-
A punctured disc model about one side of a circle of a family.
-/
import Canon.Lemmas.FloerAnalysis.MOV.RadialIsotopy
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Sutured.Slides.Systems

/-!
# Punctured disc models

Let disjoint circles `γ` be given in a surface. A disc model at the circle `γ i` is a map of a
part of the plane to the surface without the circles that has one side of `γ i` at the origin and
sides of other circles at the further axis points inside a round circle, outside of which the
other side of `γ i` remains. The rim, the image of the round circle, is to replace `γ i`.

## Main definitions

* `Sutured.Slides.DiscModel γ i`, its rim `Sutured.Slides.DiscModel.circle` and the models
  `Sutured.Slides.DiscModel.restrict` of the smaller nested circles.

## Main results

* `Sutured.Slides.DiscModel.exists_radius`: the punctures are near their circles.
* `Sutured.Slides.DiscModel.exists_compact`: the punctured disc has compact closure.
* `Sutured.Slides.DiscModel.range_subset_closure`: the circle at the origin adheres to it.
-/

open Set Function Filter Topology Metric FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}

/-- A punctured disc of the surface without `γ` with one side of `γ i` at the centre and the
other side outside. -/
structure DiscModel (γ : Fin n → Circle → X) (i : Fin n) where
  /-- The chart. -/
  f : ℂ → X
  /-- The points outside the domain of the chart. -/
  P : Set ℂ
  /-- The number of punctures besides the origin. -/
  m : ℕ
  /-- The circles at the punctures. -/
  idx : ℕ → Fin n
  /-- The ends at the punctures. -/
  A : ℕ → ℂ → X
  /-- The widths of the ends. -/
  ε : ℕ → ℝ
  isClosed_P : IsClosed P
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f Pᶜ
  injective_mfderiv : ∀ z ∈ Pᶜ, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
  injOn : InjOn f Pᶜ
  image_subset : f '' Pᶜ ⊆ (⋃ l, range (γ l))ᶜ
  isSmoothEnd : ∀ k ≤ m, IsSmoothEnd 𝓘(ℝ, ℂ) f (axisPoint k) 0 (A k) (ε k)
  axisPoint_mem : ∀ k ≤ m, axisPoint k ∈ P
  idx_zero : idx 0 = i
  idx_ne : ∀ k, 1 ≤ k → k ≤ m → idx k ≠ i
  image_end : ∀ k ≤ m, A k '' sphere 0 1 = range (γ (idx k))
  eq_axisPoint : ∀ z ∈ P, ‖z‖ ≤ nestedRadius m → ∃ k ≤ m, z = axisPoint k
  subset_closure_outside :
    range (γ i) ⊆ closure ((f '' (closedBall 0 (nestedRadius m) \ P))ᶜ \ ⋃ l, range (γ l))

/-- The norm of an axis point of index at most `k` is less than the `k`th radius. -/
theorem norm_axisPoint_le {l k : ℕ} (h : l ≤ k) : ‖axisPoint l‖ ≤ nestedRadius k / 3 := by
  rcases l with _ | l
  · rw [axisPoint, if_pos rfl, norm_zero]
    linarith [nestedRadius_pos k]
  · rw [norm_axisPoint_succ, nestedRadius]
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) h]

/-- An axis point inside the `k`th circle has index at most `k`. -/
theorem le_of_norm_axisPoint_le {l k : ℕ} (h : ‖axisPoint l‖ ≤ nestedRadius k) : l ≤ k := by
  rcases l with _ | l
  · exact Nat.zero_le k
  by_contra hlk
  rw [norm_axisPoint_succ, nestedRadius] at h
  have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) (show k + 1 ≤ l + 1 by omega)
  have h3 : (0 : ℝ) < 12 ^ k := by positivity
  rw [pow_succ (12 : ℝ) k] at h2
  linarith

/-- Axis points at distance at most one are equal. -/
theorem eq_of_norm_axisPoint_sub_le {k l : ℕ} (h : ‖axisPoint k - axisPoint l‖ ≤ 1) : k = l := by
  by_contra hne
  wlog hkl : k < l generalizing k l
  · exact this (by rwa [norm_sub_rev]) (Ne.symm hne) (by omega)
  obtain ⟨l, rfl⟩ : ∃ q, l = q + 1 := ⟨l - 1, by omega⟩
  have h1 := norm_sub_norm_le (axisPoint (l + 1)) (axisPoint k)
  rw [norm_sub_rev, norm_axisPoint_succ] at h1
  have h2 := norm_axisPoint_le (show k ≤ l by omega)
  rw [nestedRadius] at h2
  have h3 : (1 : ℝ) ≤ 12 ^ l := one_le_pow₀ (by norm_num)
  rw [pow_succ (12 : ℝ) l] at h1
  linarith

namespace DiscModel

variable {γ : Fin n → Circle → X} {i : Fin n} (M : DiscModel γ i)

/-- The rim of the model. -/
def circle : Circle → X := fun u => M.f ((nestedRadius M.m : ℂ) * u)

/-- The rim as a set. -/
theorem range_circle : range M.circle = M.f '' sphere 0 (nestedRadius M.m) :=
  range_comp_mul_circle M.f (nestedRadius_pos M.m)

/-- The model of the `k`th nested circle. -/
def restrict (k : ℕ) (hk : k ≤ M.m) : DiscModel γ i :=
  { M with
    m := k
    isSmoothEnd := fun l hl => M.isSmoothEnd l (hl.trans hk)
    axisPoint_mem := fun l hl => M.axisPoint_mem l (hl.trans hk)
    idx_ne := fun l h hl => M.idx_ne l h (hl.trans hk)
    image_end := fun l hl => M.image_end l (hl.trans hk)
    eq_axisPoint := fun z hz hle => by
      obtain ⟨l, -, rfl⟩ := M.eq_axisPoint z hz (hle.trans (nestedRadius_mono hk))
      exact ⟨l, le_of_norm_axisPoint_le hle, rfl⟩
    subset_closure_outside := M.subset_closure_outside.trans (closure_mono
      (sdiff_subset_sdiff_left (compl_subset_compl.2 (image_mono (sdiff_subset_sdiff_left
        (closedBall_subset_closedBall (nestedRadius_mono hk))))))) }

/-- The rim of the model of the `k`th nested circle, in place of `γ i`. -/
theorem update_circle_restrict {k : ℕ} (hk : k + 1 ≤ M.m) :
    update γ i (M.restrict (k + 1) hk).circle = nestedFamily M.f γ i (k + 1) := by
  rw [nestedFamily, if_neg k.succ_ne_zero]
  rfl

/-- The round circle misses the punctures. -/
theorem sphere_subset : sphere (0 : ℂ) (nestedRadius M.m) ⊆ M.Pᶜ := fun z hz hzP => by
  rw [mem_sphere_zero_iff_norm] at hz
  obtain ⟨l, hl, rfl⟩ := M.eq_axisPoint z hzP hz.le
  linarith [norm_axisPoint_le hl, nestedRadius_pos M.m]

/-- The rim is off the circles. -/
theorem range_circle_subset : range M.circle ⊆ (⋃ l, range (γ l))ᶜ := by
  rw [range_circle]
  exact (image_mono M.sphere_subset).trans M.image_subset

/-- The rim is disjoint from each circle. -/
theorem disjoint_range_circle (l : Fin n) : Disjoint (range M.circle) (range (γ l)) :=
  disjoint_left.2 fun _ hx hl => M.range_circle_subset hx (mem_iUnion.2 ⟨l, hl⟩)

/-- The circles are off the chart. -/
theorem disjoint_image (l : Fin n) : Disjoint (range (γ l)) (M.f '' M.Pᶜ) :=
  disjoint_left.2 fun _ hl hx => M.image_subset hx (mem_iUnion.2 ⟨l, hl⟩)

/-- The rim is a smoothly embedded circle. -/
theorem isSmoothEmbedding_circle [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ M.circle :=
  isSmoothEmbedding_roundCircle M.isClosed_P.isOpen_compl (nestedRadius_pos M.m) M.sphere_subset
    M.contMDiffOn M.injective_mfderiv (M.injOn.mono M.sphere_subset)

/-- A point near a puncture is the point of its end. -/
theorem end_eq {k : ℕ} (hk : k ≤ M.m) {v : ℂ} (hv : v ≠ 0) (hv' : ‖v‖ < M.ε k) :
    M.f (axisPoint k + v) = M.A k (((1 + ‖v‖) / ‖v‖) • v) := by
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hn : ‖((1 + ‖v‖) / ‖v‖) • v‖ = 1 + ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
  rw [(M.isSmoothEnd k hk).eq _ (show |‖_‖ - 1| < _ by
    rw [hn, add_sub_cancel_left, abs_of_pos h0]; exact hv') (by rw [hn]; linarith), radialMap, hn,
    smul_smul, add_zero, add_sub_cancel_left]
  have h1 : (1 + ‖v‖) ≠ 0 := by positivity
  rw [show ‖v‖ / (1 + ‖v‖) * ((1 + ‖v‖) / ‖v‖) = 1 by field_simp, one_smul]

/-- Every neighbourhood of the circle of a puncture holds the points near the puncture. -/
theorem exists_radius {k : ℕ} (hk : k ≤ M.m) {N : Set X} (hN : IsOpen N)
    (hkN : range (γ (M.idx k)) ⊆ N) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ v, v ≠ 0 → ‖v‖ < δ → M.f (axisPoint k + v) ∈ N := by
  have he := M.isSmoothEnd k hk
  have hsub : sphere (0 : ℂ) 1 ⊆ unitAnnulus (M.ε k) ∩ M.A k ⁻¹' N := fun ζ hζ =>
    ⟨show |‖ζ‖ - 1| < _ by simp [mem_sphere_zero_iff_norm.1 hζ, he.pos],
      hkN (M.image_end k hk ▸ mem_image_of_mem _ hζ)⟩
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open
    (he.contMDiffOn.continuousOn.isOpen_inter_preimage (isOpen_unitAnnulus _) hN) hsub
  refine ⟨min δ (min (1 / 2) (M.ε k / 2)), lt_min hδ (lt_min (by norm_num) (half_pos he.pos)),
    (min_le_right _ _).trans (min_le_left _ _), fun v hv hlt => ?_⟩
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [M.end_eq hk hv (hlt.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans
    (half_le_self he.pos.le)))]
  refine (hδN (mem_cthickening_of_dist_le _ (‖v‖⁻¹ • v) _ _ ?_ ?_)).2
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  · rw [dist_eq_norm, ← sub_smul, norm_smul,
      show (1 + ‖v‖) / ‖v‖ - ‖v‖⁻¹ = 1 by field_simp; ring, norm_one, one_mul]
    exact (hlt.le.trans (min_le_left _ _))

/-- Near the centre of a puncture there is no other point outside the chart. -/
theorem notMem_P {k : ℕ} (hk : k ≤ M.m) {v : ℂ} (hv : v ≠ 0) (hv' : ‖v‖ ≤ 1) :
    axisPoint k + v ∉ M.P ∧ ‖axisPoint k + v‖ < nestedRadius M.m := by
  have hR : (3 : ℝ) ≤ nestedRadius M.m := by
    have := one_le_pow₀ (n := M.m) (by norm_num : (1 : ℝ) ≤ 12)
    rw [nestedRadius]
    linarith
  have hlt : ‖axisPoint k + v‖ < nestedRadius M.m := by
    linarith [norm_add_le (axisPoint k) v, norm_axisPoint_le hk]
  refine ⟨fun hP => ?_, hlt⟩
  obtain ⟨l, -, hl⟩ := M.eq_axisPoint _ hP hlt.le
  obtain rfl : l = k := eq_of_norm_axisPoint_sub_le (by rw [← hl, add_sub_cancel_left]; exact hv')
  exact hv (by simpa using hl)

/-- The punctured closed disc is inside a compact set that adds circles only. -/
theorem exists_compact [T2Space X] :
    ∃ K, IsCompact K ∧ M.f '' (closedBall 0 (nestedRadius M.m) \ M.P) ⊆ K ∧
      K ⊆ M.f '' (closedBall 0 (nestedRadius M.m) \ M.P) ∪ ⋃ l, range (γ l) := by
  set R := nestedRadius M.m
  set δ : ℕ → ℝ := fun k => min (1 / 2) (M.ε k / 2)
  have hδ : ∀ k ≤ M.m, 0 < δ k ∧ δ k < M.ε k := fun k hk =>
    ⟨lt_min (by norm_num) (half_pos (M.isSmoothEnd k hk).pos),
      (min_le_right _ _).trans_lt (half_lt_self (M.isSmoothEnd k hk).pos)⟩
  set B := ⋃ k ∈ Iic M.m, ball (axisPoint k) (δ k)
  set S : ℕ → Set ℂ := fun k => closedBall 0 (1 + δ k) \ ball 0 1
  have hS : ∀ k ≤ M.m, ∀ ζ ∈ S k, ζ ∈ unitAnnulus (M.ε k) ∧ 1 ≤ ‖ζ‖ := fun k hk ζ hζ => by
    have h1 := mem_closedBall_zero_iff.1 hζ.1
    have h2 : 1 ≤ ‖ζ‖ := not_lt.1 fun h => hζ.2 (mem_ball_zero_iff.2 h)
    exact ⟨show |‖ζ‖ - 1| < _ by rw [abs_of_nonneg (by linarith)]; linarith [(hδ k hk).2], h2⟩
  have hBP : closedBall 0 R \ B ⊆ closedBall 0 R \ M.P := fun z hz => ⟨hz.1, fun hP => by
    obtain ⟨k, hk, rfl⟩ := M.eq_axisPoint z hP (mem_closedBall_zero_iff.1 hz.1)
    exact hz.2 (mem_biUnion (mem_Iic.2 hk) (mem_ball_self (hδ k hk).1))⟩
  refine ⟨M.f '' (closedBall 0 R \ B) ∪ ⋃ k ∈ Iic M.m, M.A k '' S k,
    (((isCompact_closedBall 0 R).diff (isOpen_biUnion fun _ _ => isOpen_ball)).image_of_continuousOn
      (M.contMDiffOn.continuousOn.mono fun z hz => (hBP hz).2)).union
      ((finite_Iic M.m).isCompact_biUnion fun k hk => ((isCompact_closedBall 0 _).diff
        isOpen_ball).image_of_continuousOn ((M.isSmoothEnd k hk).contMDiffOn.continuousOn.mono
          fun ζ hζ => (hS k hk ζ hζ).1)), ?_, union_subset
    ((image_mono hBP).trans subset_union_left) (iUnion₂_subset fun k hk => ?_)⟩
  · rintro _ ⟨z, ⟨hz, hzP⟩, rfl⟩
    by_cases hzB : z ∈ B
    · obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hzB
      by_cases hv : z - axisPoint k = 0
      · rw [sub_eq_zero.1 hv] at hzP
        exact absurd (M.axisPoint_mem k (mem_Iic.1 hk)) hzP
      · rw [mem_ball, dist_eq_norm] at hzk
        refine Or.inr (mem_biUnion hk ⟨((1 + ‖z - axisPoint k‖) / ‖z - axisPoint k‖) •
          (z - axisPoint k), ?_, ?_⟩)
        · have h0 : 0 < ‖z - axisPoint k‖ := norm_pos_iff.2 hv
          have hn : ‖((1 + ‖z - axisPoint k‖) / ‖z - axisPoint k‖) • (z - axisPoint k)‖ =
              1 + ‖z - axisPoint k‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
          exact ⟨mem_closedBall_zero_iff.2 (by rw [hn]; linarith),
            fun h => by rw [mem_ball_zero_iff, hn] at h; linarith⟩
        · rw [← M.end_eq hk hv (hzk.trans (hδ k hk).2), add_sub_cancel]
    · exact Or.inl ⟨z, ⟨hz, hzB⟩, rfl⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨hann, h1⟩ := hS k hk ζ hζ
    rcases h1.eq_or_lt with h | h
    · exact Or.inr (mem_iUnion.2 ⟨M.idx k, M.image_end k hk ▸
        mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h.symm)⟩)
    · refine Or.inl ⟨_, ?_, ((M.isSmoothEnd k hk).eq ζ hann h).symm⟩
      have hlt : ‖ζ‖ - 1 < M.ε k := (abs_lt.1 (show |‖ζ‖ - 1| < _ from hann)).2
      have hn : ‖radialMap (fun r => (r - 1 + 0) / r) ζ‖ = ‖ζ‖ - 1 + 0 :=
        norm_radialMap_div (h := fun r => r - 1 + 0) (norm_pos_iff.1 (by linarith))
          (by linarith)
      have hle : ‖ζ‖ ≤ 1 + δ k := mem_closedBall_zero_iff.1 hζ.1
      have := M.notMem_P hk (norm_pos_iff.1 (by rw [hn]; linarith))
        (by rw [hn]; linarith [min_le_left (1 / 2) (M.ε k / 2)])
      exact ⟨mem_closedBall_zero_iff.2 this.2.le, this.1⟩

/-- The circle at the origin adheres to the punctured open disc. -/
theorem range_subset_closure :
    range (γ i) ⊆ closure (M.f '' (ball 0 (nestedRadius M.m) \ M.P)) := by
  have he := M.isSmoothEnd 0 (Nat.zero_le _)
  rw [show range (γ i) = M.A 0 '' sphere 0 1 by rw [M.image_end 0 (Nat.zero_le _), M.idx_zero]]
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hζ
  have hc : Tendsto (fun t : ℝ => (1 + t) • ζ) (𝓝[>] 0) (𝓝 ζ) := by
    have h : Continuous fun t : ℝ => (1 + t) • ζ := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hat : ContinuousAt (M.A 0) ζ := (he.contMDiffOn.contMDiffAt
    ((isOpen_unitAnnulus _).mem_nhds (show |‖ζ‖ - 1| < M.ε 0 by simp [hζ, he.pos]))).continuousAt
  refine mem_closure_of_tendsto (hat.tendsto.comp hc) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min he.pos one_pos)] with t ht
  have hn : ‖t • ζ‖ = t := by rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg ht.1.le]
  have hne : t • ζ ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact ht.1)
  obtain ⟨hP, hlt⟩ := M.notMem_P (Nat.zero_le _) hne
    (by rw [hn]; exact (ht.2.trans_le (min_le_right _ _)).le)
  refine ⟨axisPoint 0 + t • ζ, ⟨mem_ball_zero_iff.2 hlt, hP⟩, ?_⟩
  rw [M.end_eq (Nat.zero_le _) hne (by rw [hn]; exact ht.2.trans_le (min_le_left _ _)),
    Function.comp_apply, hn, smul_smul, div_mul_cancel₀ _ ht.1.ne']

end DiscModel

end Sutured.Slides
