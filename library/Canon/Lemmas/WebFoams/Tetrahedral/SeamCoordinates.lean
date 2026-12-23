/-
Charts of the cone on a tetrahedron over its seams.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.CornerConformal
import Canon.Lemmas.FurtherTheorems.DottedFoams.RegularPart
import Canon.Lemmas.WebFoams.Atlas.GermNhds
import Canon.Lemmas.WebFoams.Tetrahedral.ConeChart

/-!
# Charts of the cone on a tetrahedron over the seams

A chart of the cone on a tetrahedron carries the four axes onto the four seams.  It is homogeneous,
so at every point of a seam, not only at those of the sphere, it is the corner map across the seam
times the distance along it, in suitable coordinates.

## Main results

* `WebFoams.IsNormalFrame.exists_equiv`: linear coordinates along a seam and across it.
* `WebFoams.IsConeChart.exists_seam`: the chart over all points of one seam.
* `WebFoams.exists_axis`: points at which three coordinates vanish.
* `WebFoams.IsConeChart.exists_single`: each axis lies over a seam.
* `WebFoams.IsConeChart.exists_coordinates`: the chart at all points of one axis.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space} {q : Coord 4 → SpaceTime}

/-- The map `(s, x) ↦ (√(1 + s / ρ), x / √(ρ + s))` is a local diffeomorphism at the origin. -/
private theorem isLocalDiffeomorphAt_sqrt {ρ : ℝ} (hρ : 0 < ρ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E3) 𝓘(ℝ, ℝ × E3) ∞
      (fun p : ℝ × E3 => ((√ρ)⁻¹ * √(ρ + p.1), (√(ρ + p.1))⁻¹ • p.2)) 0 := by
  have hρ' := Real.sqrt_pos.2 hρ
  refine ⟨{ toFun := fun p : ℝ × E3 => ((√ρ)⁻¹ * √(ρ + p.1), (√(ρ + p.1))⁻¹ • p.2)
            invFun := fun p : ℝ × E3 => (ρ * p.1 ^ 2 - ρ, (√ρ * p.1) • p.2)
            source := {p | 0 < ρ + p.1}
            target := {p | 0 < p.1}
            map_source' := fun p hp => mul_pos (inv_pos.2 hρ') (Real.sqrt_pos.2 hp)
            map_target' := fun p hp => by
              have hp : 0 < p.1 := hp
              simpa using mul_pos hρ (pow_pos hp 2)
            left_inv' := fun p hp => ?_
            right_inv' := fun p hp => ?_
            open_source := isOpen_lt continuous_const (by fun_prop)
            open_target := isOpen_lt continuous_const continuous_fst
            contMDiffOn_toFun := ContDiffOn.contMDiffOn fun p hp => ?_
            contMDiffOn_invFun := ContDiffOn.contMDiffOn (ContDiff.contDiffOn (by fun_prop)) },
    by simpa using hρ, fun _ _ => rfl⟩
  · have hp : 0 < ρ + p.1 := hp
    have h := Real.sqrt_pos.2 hp
    refine Prod.ext ?_ ?_
    · simp only [mul_pow, inv_pow, Real.sq_sqrt hρ.le, Real.sq_sqrt hp.le]
      field_simp
      ring
    · simp only [smul_smul]
      rw [mul_inv_cancel_left₀ hρ'.ne', mul_inv_cancel₀ h.ne', one_smul]
  · have hp : 0 < p.1 := hp
    have h : √(ρ * p.1 ^ 2) = √ρ * p.1 := by rw [Real.sqrt_mul hρ.le, Real.sqrt_sq hp.le]
    refine Prod.ext ?_ ?_
    · simp only [add_sub_cancel, h]
      rw [inv_mul_cancel_left₀ hρ'.ne']
    · simp only [add_sub_cancel, h, smul_smul]
      rw [inv_mul_cancel₀ (mul_pos hρ' hp).ne', one_smul]
  · have hp : 0 < ρ + p.1 := hp
    have h : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => √(ρ + p.1)) p :=
      (contDiffAt_const.add contDiffAt_fst).sqrt hp.ne'
    exact ((contDiffAt_const.mul h).prodMk
      ((h.inv (Real.sqrt_pos.2 hp).ne').smul contDiffAt_snd)).contDiffWithinAt

/-- The square of the distance at a point given by coordinates along a seam and across it. -/
theorem IsNormalFrame.sq_add {u : Space} {A : E3 →ₗ[ℝ] SpaceTime} (hA : IsNormalFrame u A)
    (hu : ‖u‖ = 1) (s : ℝ) (y : E3) :
    (s • ((0 : ℝ), u) + A y).1 ^ 2 + ‖(s • ((0 : ℝ), u) + A y).2‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
  rw [← (hA y).2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, norm_add_sq_real,
    real_inner_smul_left, (hA y).1, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs, smul_zero]
  ring

/-- Coordinates of space-time along a seam and across it. -/
theorem IsNormalFrame.exists_equiv {u : Space} {A : E3 →ₗ[ℝ] SpaceTime} (hA : IsNormalFrame u A)
    (hu : ‖u‖ = 1) : ∃ Λ : SpaceTime ≃L[ℝ] SpaceTime, ∀ p, Λ p = p.1 • (0, u) + A p.2 := by
  let T : SpaceTime →ₗ[ℝ] SpaceTime :=
    (LinearMap.fst ℝ ℝ Space).smulRight (0, u) + A ∘ₗ LinearMap.snd ℝ ℝ Space
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun p hp => by
    have h1 := hA.sq_add hu p.1 p.2
    rw [show p.1 • ((0 : ℝ), u) + A p.2 = 0 from hp] at h1
    have h2 : p.1 ^ 2 + ‖p.2‖ ^ 2 = 0 := by simpa using h1.symm
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h2
    exact Prod.ext (by simpa using h2.1) (by simpa using h2.2)
  exact ⟨(LinearEquiv.ofInjectiveEndo T hT).toContinuousLinearEquiv, fun _ => rfl⟩

/-- **Cone charts over one seam.**  At each point of a seam the chart is the distance along the seam
times the corner map across it, in suitable coordinates; the linear coordinates of space-time do not
depend on the point. -/
theorem IsConeChart.exists_seam (h : IsConeChart v mid q) (j : Fin 4) :
    ∃ (A : E3 →ₗ[ℝ] SpaceTime) (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)), IsNormalFrame (v j) A ∧
      IsFuture L ∧ ∀ ρ > 0, ∃ φ : ℝ × E3 → Coord 4,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E3) 𝓘(ℝ, Coord 4) ∞ φ 0 ∧
          ∀ᶠ p in 𝓝 0, q (φ p) = (ρ + p.1) • (0, v j) + A (radial L (corner p.2)) := by
  obtain ⟨-, -, φ, A, L, -, hM, hA, hL, hq⟩ := h.seam j
  refine ⟨A, L, hA, hL, fun ρ hρ => ?_⟩
  have hρ' := Real.sqrt_pos.2 hρ
  refine ⟨fun p => √(ρ + p.1) • φ ((√(ρ + p.1))⁻¹ • p.2), ?_, ?_⟩
  · have e : (fun p : ℝ × E3 => √(ρ + p.1) • φ ((√(ρ + p.1))⁻¹ • p.2)) =
        (fun y => √ρ • y) ∘ (fun p : ℝ × E3 => p.1 • φ p.2) ∘
          fun p : ℝ × E3 => ((√ρ)⁻¹ * √(ρ + p.1), (√(ρ + p.1))⁻¹ • p.2) := by
      funext p
      simp [smul_smul, mul_inv_cancel_left₀ hρ'.ne']
    rw [e]
    refine ((isLocalDiffeomorphAt_sqrt hρ).comp _ _ ?_).comp _ _
      ((ContinuousLinearEquiv.smulLeft (Units.mk0 _ hρ'.ne') :
        Coord 4 ≃L[ℝ] Coord 4).toDiffeomorph.isLocalDiffeomorph _)
    simpa [inv_mul_cancel₀ hρ'.ne'] using hM
  · have h0 : ContinuousAt (fun p : ℝ × E3 => √(ρ + p.1)) 0 := by fun_prop
    have h1 : ContinuousAt (fun p : ℝ × E3 => (√(ρ + p.1))⁻¹ • p.2) 0 :=
      (h0.inv₀ (by simpa using hρ'.ne')).smul continuousAt_snd
    rw [ContinuousAt, Prod.snd_zero, smul_zero] at h1
    have h2 : ∀ᶠ p : ℝ × E3 in 𝓝 0, 0 < ρ + p.1 :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa using hρ)
    filter_upwards [h1.eventually hq, h2] with p hp hs
    have hs' := Real.sqrt_pos.2 hs
    rw [h.smul _ hs'.le, hp, smul_add, corner_smul (inv_nonneg.2 hs'.le),
      radial_smul _ (sq_nonneg _), map_smul, smul_smul, Real.sq_sqrt hs.le, inv_pow,
      Real.sq_sqrt hs.le, mul_inv_cancel₀ hs.ne', one_smul]

/-! ### Points over a seam -/

/-- A point other than the origin at which more than two coordinates vanish is on an axis. -/
theorem exists_axis {x : Coord 4} (hx : x ≠ 0) (hf : ¬ IsFree (Finset.univ : Finset (Fin 4)) x)
    (hJ : ({k | x k = 0} : Finset (Fin 4)).card ≠ 2) :
    ∃ k, x k ≠ 0 ∧ ∀ l, l ≠ k → x l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra! h
    exact hx (PiLp.ext h)
  refine ⟨k, hk, fun l hl => ?_⟩
  rw [FurtherTheorems.DottedFoams.isFree_iff_forall_pair] at hf
  push Not at hf
  obtain ⟨a, -, b, -, hab, ha, hb⟩ := hf
  have h2 : 2 ≤ ({k | x k = 0} : Finset (Fin 4)).card := by
    rw [← Finset.card_pair hab]
    exact Finset.card_le_card fun c hc => by
      rcases Finset.mem_insert.1 hc with rfl | hc
      · simpa using ha
      · simpa [Finset.mem_singleton.1 hc] using hb
  have h3 : ({k | x k = 0} : Finset (Fin 4)) = Finset.univ.erase k := by
    refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_
    · exact Finset.mem_erase.2 ⟨fun e => hk (e ▸ (Finset.mem_filter.1 hc).2), Finset.mem_univ c⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      omega
  have h4 : l ∈ ({k | x k = 0} : Finset (Fin 4)) := h3 ▸ Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩
  exact (Finset.mem_filter.1 h4).2

/-- A cone chart is even. -/
theorem IsConeChart.apply_neg (h : IsConeChart v mid q) (x : Coord 4) : q (-x) = q x :=
  ((h.eq_iff x (-x)).2 ⟨fun _ => -1, ⟨fun k hk => absurd (Finset.mem_univ k) hk, by decide⟩, by
    ext k
    simp [signAct]⟩).symm

/-- A cone chart is homogeneous for all factors. -/
theorem IsConeChart.apply_smul (h : IsConeChart v mid q) (r : ℝ) (x : Coord 4) :
    q (r • x) = r ^ 2 • q x := by
  rcases le_total 0 r with hr | hr
  · exact h.smul r hr x
  · rw [← h.apply_neg, ← neg_smul, h.smul _ (neg_nonneg.2 hr), neg_sq]

/-- Each axis lies over a seam. -/
theorem IsConeChart.exists_single (h : IsConeChart v mid q) (hv : IsTetrahedralData v mid)
    (k : Fin 4) : ∃ (j : Fin 4) (c : ℝ), c ≠ 0 ∧
      q (c • EuclideanSpace.single k 1) = (0, v j) := by
  have hne (j : Fin 4) : v j ≠ 0 := fun h0 => by simpa [h0] using hv.1 j
  have hs (j : Fin 4) : ∃ (k : Fin 4) (c : ℝ), c ≠ 0 ∧
      q (c • EuclideanSpace.single k 1) = (0, v j) := by
    obtain ⟨k, c, φ, A, L, h0, -, -, -, hq⟩ := h.seam j
    have h1 : q (c • EuclideanSpace.single k 1) = (0, v j) := by
      simpa [h0, corner_zero, radial] using hq.self_of_nhds
    refine ⟨k, c, ?_, h1⟩
    rintro rfl
    rw [h.apply_smul] at h1
    exact hne j (by simpa using (congrArg Prod.snd h1).symm)
  choose K c hc hK using hs
  have hK' (i : Fin 4) : c i ^ 2 • (q (EuclideanSpace.single (K i) 1)).2 = v i := by
    rw [← Prod.smul_snd, ← h.apply_smul, hK]
  have hn (i : Fin 4) : c i ^ 2 * ‖(q (EuclideanSpace.single (K i) 1)).2‖ = 1 := by
    have h1 := congrArg norm (hK' i)
    rwa [norm_smul, Real.norm_of_nonneg (sq_nonneg _), hv.1 i] at h1
  have hinj : Function.Injective K := fun i j e => hv.2.1 <| by
    have h1 := (hn i).trans (hn j).symm
    rw [e] at h1
    rw [← hK' i, ← hK' j, e, mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (hn j)) h1]
  obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) k
  exact ⟨j, c j, hc j, hK j⟩

/-- **Cone charts over the seams.**  At each point of an axis except the origin the chart is the
corner map across one of the seams in suitable coordinates. -/
theorem IsConeChart.exists_coordinates (h : IsConeChart v mid q) (hv : IsTetrahedralData v mid)
    {x : Coord 4} {k : Fin 4} (hk : ∀ l, l ≠ k → x l = 0) (hx : x k ≠ 0) :
    ∃ (j : Fin 4) (A : E3 →ₗ[ℝ] SpaceTime) (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)) (ρ : ℝ)
      (φ : ℝ × E3 → Coord 4), IsNormalFrame (v j) A ∧ IsFuture L ∧ 0 < ρ ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E3) 𝓘(ℝ, Coord 4) ∞ φ 0 ∧ φ 0 = x ∧
          ∀ᶠ p in 𝓝 0, q (φ p) = (ρ + p.1) • (0, v j) + A (radial L (corner p.2)) := by
  obtain ⟨j, c, hc, hcj⟩ := h.exists_single hv k
  obtain ⟨A, L, hA, hL, hφ⟩ := h.exists_seam j
  have hρ : 0 < (x k / c) ^ 2 := by positivity
  obtain ⟨φ, hφ, he⟩ := hφ _ hρ
  have hxk : x = (x k / c) • c • EuclideanSpace.single k (1 : ℝ) := by
    ext l
    rcases eq_or_ne l k with rfl | hl
    · simp [div_mul_cancel₀ _ hc]
    · simp [hk l hl, hl]
  have h0 : q (φ 0) = q x := by
    rw [he.self_of_nhds, hxk, h.apply_smul, hcj]
    simp [corner_zero, radial, div_mul_cancel₀ _ hc]
  obtain ⟨s, hs, hsx⟩ := (h.eq_iff _ _).1 h0
  refine ⟨j, A, L, _, signAct s ∘ φ, hA, hL, hρ, hφ.comp _ _ (isLocalDiffeomorphAt_signAct s _),
    hsx.symm, ?_⟩
  filter_upwards [he] with p hp
  rw [← hp]
  exact ((h.eq_iff _ _).2 ⟨s, hs, rfl⟩).symm

end WebFoams
