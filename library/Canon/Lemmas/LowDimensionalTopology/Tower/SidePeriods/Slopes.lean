/-
The slopes of the two sides of a torus in space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Flatten
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Split
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Turn
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.RingTheory.Int.Basic

/-!
# Slopes

Let a torus be the common part of a compact and a closed set that cover space, the first of them
larger than the torus.  Neither side retracts onto the torus: such a retraction gives a map of space
that is fixed off a bounded set and misses a point.  So not all periods extend over one side, and,
as the periods over the two sides span and meet in zero, each side has one slope and the two slopes
have determinant one.

## Main results

* `LowDimensionalTopology.Tower.IsLatticeCover.exists_linear_of_mem_sidePeriods`.
* `LowDimensionalTopology.Tower.IsLatticeCover.exists_slopes`.
-/

open Set Metric Complex EuclideanGeometry

noncomputable section

namespace LowDimensionalTopology.Tower

variable {T A B X : Set (EuclideanSpace ℝ (Fin 3))} {c : C(ℂ, T)}

/-- Periods over a closed set are those of maps that are linear on the plane above the torus. -/
theorem IsLatticeCover.exists_linear_of_mem_sidePeriods (hc : IsLatticeCover c)
    (hT : IsClosed T) {k : ℤ × ℤ} (hk : k ∈ sidePeriods c X) :
    ∃ p : EuclideanSpace ℝ (Fin 3) → Circle, ContinuousOn p X ∧
      ∀ z, p (c z) = Circle.exp (2 * Real.pi * (z.re * k.1 + z.im * k.2)) := by
  obtain ⟨f, g, hf, hgf, rfl⟩ := hk
  obtain ⟨G, hG, hG'⟩ := hc.exists_lift_periods g
  set k := periods c g
  obtain ⟨δ, hδ⟩ := hc.exists_descend ⟨fun z => G z - (z.re * k.1 + z.im * k.2), by fun_prop⟩
    fun z w e => by
      obtain ⟨a, b, hab⟩ := (hc.eq_iff z w).1 e
      obtain rfl : z = w + (a + b * I) := by rw [← hab]; ring
      simp [hG']
      ring
  obtain ⟨Δ, hΔ⟩ := ContinuousMap.exists_restrict_eq hT δ
  refine ⟨fun x => f x * Circle.exp (2 * Real.pi * -Δ x),
    hf.mul (g := fun x => Circle.exp (2 * Real.pi * -Δ x)) (by fun_prop), fun z => ?_⟩
  have h1 : Δ (c z : EuclideanSpace ℝ (Fin 3)) = δ (c z) := DFunLike.congr_fun hΔ (c z)
  simp only [h1, hδ, ContinuousMap.coe_mk, ← hgf, ← hG, ← Circle.exp_add]
  congr 1
  ring

/-- If all periods extend over `X`, the torus is a retract of `X` through pairs of circle maps. -/
theorem IsLatticeCover.exists_retraction (hc : IsLatticeCover c) (hT : IsCompact T)
    (h₁ : ((1, 0) : ℤ × ℤ) ∈ sidePeriods c X) (h₂ : ((0, 1) : ℤ × ℤ) ∈ sidePeriods c X) :
    ∃ (Ψ : C(Circle × Circle, T)) (p q : EuclideanSpace ℝ (Fin 3) → Circle),
      ContinuousOn p X ∧ ContinuousOn q X ∧ ∀ x : T, Ψ (p x, q x) = x := by
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  obtain ⟨p, hp, hpc⟩ := hc.exists_linear_of_mem_sidePeriods hT.isClosed h₁
  obtain ⟨q, hq, hqc⟩ := hc.exists_linear_of_mem_sidePeriods hT.isClosed h₂
  obtain ⟨e, he⟩ := hc.exists_descend
    ⟨fun z => (Circle.exp (2 * Real.pi * z.re), Circle.exp (2 * Real.pi * z.im)), by fun_prop⟩
    fun z w h => by
      obtain ⟨a, b, hab⟩ := (hc.eq_iff z w).1 h
      obtain rfl : z = w + (a + b * I) := by rw [← hab]; ring
      simp only [ContinuousMap.coe_mk, Prod.mk.injEq, exp_turn_eq]
      exact ⟨⟨a, by simp⟩, b, by simp⟩
  have hbij : Function.Bijective e := by
    refine ⟨fun x y h => ?_, fun s => ?_⟩
    · obtain ⟨z, rfl⟩ := hc.surjective x
      obtain ⟨w, rfl⟩ := hc.surjective y
      rw [he, he] at h
      simp only [ContinuousMap.coe_mk, Prod.mk.injEq, exp_turn_eq] at h
      obtain ⟨⟨a, ha⟩, b, hb⟩ := h
      exact (hc.eq_iff z w).2 ⟨a, b, Complex.ext (by simp [ha]) (by simp [hb])⟩
    · obtain ⟨a, ha⟩ := Circle.exp_surjective s.1
      obtain ⟨b, hb⟩ := Circle.exp_surjective s.2
      refine ⟨c ⟨a / (2 * Real.pi), b / (2 * Real.pi)⟩, ?_⟩
      rw [he]
      have h : ∀ r : ℝ, 2 * Real.pi * (r / (2 * Real.pi)) = r := fun r => by field_simp
      simp [h, ha, hb]
  let φ : T ≃ₜ Circle × Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hbij) e.continuous
  refine ⟨φ.symm, p, q, hp, hq, fun x => φ.injective ?_⟩
  obtain ⟨z, rfl⟩ := hc.surjective x
  show φ (φ.symm _) = e (c z)
  rw [φ.apply_symm_apply, he, hpc, hqc]
  simp

namespace IsLatticeCover

variable (hc : IsLatticeCover c) (hA : IsCompact A) (hB : IsClosed B) (hAB : A ∪ B = univ)
  (hT : A ∩ B = T) (hne : (A \ T).Nonempty)
include hc hA hB hAB hT hne

/-- **Not all periods extend over the inner side.** -/
theorem not_mem_sidePeriods_inner :
    ¬ (((1, 0) : ℤ × ℤ) ∈ sidePeriods c A ∧ ((0, 1) : ℤ × ℤ) ∈ sidePeriods c A) := by
  classical
  rintro ⟨h₁, h₂⟩
  obtain ⟨Ψ, p, q, hp, hq, hΨ⟩ := hc.exists_retraction (hT ▸ hA.inter_right hB) h₁ h₂
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    if x ∈ A then Ψ (p x, q x) else x
  have hG : Continuous G := by
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed
      (((continuous_subtype_val.comp Ψ.continuous).comp_continuousOn (hp.prodMk hq)).congr
        fun x hx => if_pos hx) (continuousOn_id.congr fun x hx => ?_) hA.isClosed hB
    by_cases h : x ∈ A
    · simp only [G, if_pos h, hΨ ⟨x, hT ▸ ⟨h, hx⟩⟩, id_eq]
    · simp only [G, if_neg h, id_eq]
  obtain ⟨a, haA, haT⟩ := hne
  obtain ⟨y, hy⟩ := surjective_of_eqOn_compl hG hA.isBounded (fun x hx => if_neg hx) a
  by_cases h : y ∈ A
  · exact haT (hy ▸ by simp [G, h])
  · exact h ((show y = a by simpa [G, h] using hy) ▸ haA)

/-- **Not all periods extend over the outer side.** -/
theorem not_mem_sidePeriods_outer :
    ¬ (((1, 0) : ℤ × ℤ) ∈ sidePeriods c B ∧ ((0, 1) : ℤ × ℤ) ∈ sidePeriods c B) := by
  classical
  rintro ⟨h₁, h₂⟩
  obtain ⟨Ψ, p, q, hp, hq, hΨ⟩ := hc.exists_retraction (hT ▸ hA.inter_right hB) h₁ h₂
  obtain ⟨R₀, hR₀⟩ := hA.isBounded.subset_ball 0
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hAR : A ⊆ ball 0 R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  have hout : (ball 0 R)ᶜ ⊆ B := fun x hx =>
    ((eq_univ_iff_forall.1 hAB) x).resolve_left fun h => hx (hAR h)
  obtain ⟨p', hp', hpp, hp1⟩ := exists_flat_far hR hB hout hp
  obtain ⟨q', hq', hqq, hq1⟩ := exists_flat_far hR hB hout hq
  have hTR : T ⊆ closedBall 0 R := fun x hx =>
    ball_subset_closedBall (hAR (hT.symm.subset hx).1)
  let G₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    if x ∈ B then Ψ (p' x, q' x) else x
  have hG₀ : Continuous G₀ := by
    rw [← continuousOn_univ, ← hAB, union_comm]
    refine ContinuousOn.union_of_isClosed
      (((continuous_subtype_val.comp Ψ.continuous).comp_continuousOn (hp'.prodMk hq')).congr
        fun x hx => if_pos hx) (continuousOn_id.congr fun x hx => ?_) hB hA.isClosed
    by_cases h : x ∈ B
    · have hxT : x ∈ T := hT ▸ ⟨hx, h⟩
      simp only [G₀, if_pos h, hpp (hTR hxT), hqq (hTR hxT), hΨ ⟨x, hxT⟩, id_eq]
    · simp only [G₀, if_neg h, id_eq]
  obtain ⟨a, haA, haT⟩ := hne
  have haB : a ∉ B := fun h => haT (hT ▸ ⟨haA, h⟩)
  have hne0 : ∀ x ≠ a, G₀ x ≠ a := fun x hx h => by
    by_cases hxB : x ∈ B
    · exact haT (h ▸ by simp [G₀, hxB])
    · exact hx (by simpa [G₀, hxB] using h)
  have hfar : ∀ x, 2 * R ≤ ‖x‖ → G₀ x = Ψ (1, 1) := fun x hx => by
    have hxB : x ∈ B := hout fun h => by linarith [mem_ball_zero_iff.1 h]
    simp [G₀, hxB, hp1 x hx, hq1 x hx]
  have hpa : (Ψ (1, 1) : EuclideanSpace ℝ (Fin 3)) ≠ a := fun h => haT (h ▸ (Ψ (1, 1)).2)
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    if y = a then inversion a 1 (Ψ (1, 1)) else inversion a 1 (G₀ (inversion a 1 y))
  have hG : Continuous G := continuous_iff_continuousAt.2 fun y => by
    rcases eq_or_ne y a with rfl | hy
    · refine ContinuousAt.congr (f := fun _ => inversion y 1 (Ψ (1, 1))) continuousAt_const ?_
      have hε : 0 < (2 * R + ‖y‖ + 1)⁻¹ := by positivity
      filter_upwards [ball_mem_nhds y hε] with x hx
      rcases eq_or_ne x y with rfl | hxy
      · simp [G]
      · simp only [G, if_neg hxy]
        rw [hfar _ ?_]
        have h1 : 2 * R + ‖y‖ + 1 < dist (inversion y 1 x) y := by
          rw [dist_inversion_center, one_pow, one_div]
          exact (lt_inv_comm₀ (by positivity) (dist_pos.2 hxy)).2 (mem_ball.1 hx)
        rw [dist_eq_norm] at h1
        linarith [norm_sub_le (inversion y 1 x) y]
    · refine ContinuousAt.congr (f := fun x => inversion a 1 (G₀ (inversion a 1 x))) ?_ ?_
      · exact (continuousAt_const.inversion continuousAt_const
          (hG₀.continuousAt.comp
            (continuousAt_const.inversion continuousAt_const continuousAt_id hy))
          (hne0 _ (fun h => hy ((inversion_eq_center one_ne_zero).1 h))))
      · filter_upwards [isOpen_ne.mem_nhds hy] with x hx
        simp [G, hx]
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 hB.isOpen_compl a haB
  obtain ⟨y, hy⟩ := surjective_of_eqOn_compl hG (isBounded_closedBall (x := a) (r := δ⁻¹))
    (fun x hx => by
      rw [mem_closedBall, not_le] at hx
      have hxa : x ≠ a := dist_pos.1 ((inv_pos.2 hδ).trans hx)
      have hxB : inversion a 1 x ∉ B := hδB (by
        rw [mem_ball, dist_inversion_center, one_pow, one_div]
        exact (inv_lt_comm₀ hδ (dist_pos.2 hxa)).1 hx)
      simp only [G, if_neg hxa, G₀, if_neg hxB, inversion_inversion a one_ne_zero]) a
  rcases eq_or_ne y a with h | h
  · simp only [G, if_pos h] at hy
    exact hpa ((inversion_eq_center one_ne_zero).1 hy)
  · simp only [G, if_neg h] at hy
    exact hne0 _ (fun h' => h ((inversion_eq_center one_ne_zero).1 h'))
      ((inversion_eq_center one_ne_zero).1 hy)

end IsLatticeCover

/-- Of two subgroups of the integer pairs that split them properly, each is cyclic. -/
theorem exists_generator_of_split {S R : AddSubgroup (ℤ × ℤ)}
    (hadd : ∀ k, ∃ i ∈ S, ∃ j ∈ R, i + j = k) (hinter : ∀ k ∈ S, k ∈ R → k = 0)
    (hS : S ≠ ⊤) (hR : R ≠ ⊤) :
    ∃ u : ℤ × ℤ, (S : Set (ℤ × ℤ)) = range fun k : ℤ => k • u := by
  obtain ⟨k, hkR, hk0⟩ : ∃ k ∈ R, k ≠ 0 := by
    by_contra! h
    refine hS (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨i, hi, j, hj, rfl⟩ := hadd x
    rwa [h j hj, add_zero]
  obtain ⟨v, hvS, hv0⟩ : ∃ v ∈ S, v ≠ 0 := by
    by_contra! h
    refine hR (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨i, hi, j, hj, rfl⟩ := hadd x
    rwa [h i hi, zero_add]
  have hdet : ∀ x ∈ S, ∀ y ∈ S, x.1 * y.2 - x.2 * y.1 = 0 := fun x hx y hy => by
    by_contra hd
    have h1 : (x.1 * y.2 - x.2 * y.1) • k =
        (k.1 * y.2 - k.2 * y.1) • x + (x.1 * k.2 - x.2 * k.1) • y := by
      ext <;> simp <;> ring
    exact hk0 ((smul_eq_zero.1 (hinter _ (h1 ▸ add_mem (S.zsmul_mem hx _) (S.zsmul_mem hy _))
      (R.zsmul_mem hkR _))).resolve_left hd)
  obtain ⟨u₁, hu₁⟩ := Int.gcd_dvd_left v.1 v.2
  obtain ⟨u₂, hu₂⟩ := Int.gcd_dvd_right v.1 v.2
  have hbez := Int.gcd_eq_gcd_ab v.1 v.2
  set g : ℤ := (Int.gcd v.1 v.2 : ℤ)
  set α := Int.gcdA v.1 v.2
  set β := Int.gcdB v.1 v.2
  have hg : g ≠ 0 := fun h => hv0 (Prod.ext (by simp [hu₁, h]) (by simp [hu₂, h]))
  have hone : u₁ * α + u₂ * β = 1 := mul_left_cancel₀ hg (by
    rw [mul_one]; conv_rhs => rw [hbez, hu₁, hu₂]
    ring)
  have hgu : g • (u₁, u₂) = v := Prod.ext (by simp [hu₁]) (by simp [hu₂])
  have huS : ((u₁, u₂) : ℤ × ℤ) ∈ S := by
    obtain ⟨i, hi, j, hj, hij⟩ := hadd (u₁, u₂)
    have h2 : g • j = 0 := hinter _ (by
      rw [show g • j = v - g • i by rw [← hgu, ← hij, smul_add, add_sub_cancel_left]]
      exact sub_mem hvS (S.zsmul_mem hi _)) (R.zsmul_mem hj _)
    rwa [← hij, (smul_eq_zero.1 h2).resolve_left hg, add_zero]
  refine ⟨(u₁, u₂), Subset.antisymm (fun z hz => ⟨z.1 * α + z.2 * β, ?_⟩)
    (range_subset_iff.2 fun n => S.zsmul_mem huS n)⟩
  have hd := hdet _ huS _ hz
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination z.1 * hone + β * hd
  · linear_combination z.2 * hone - α * hd

/-- **Slopes.**  The periods over each side are the multiples of one pair, and the two pairs have
determinant one. -/
theorem IsLatticeCover.exists_slopes (hc : IsLatticeCover c) (hA : IsCompact A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) (hT : A ∩ B = T) (hne : (A \ T).Nonempty) :
    ∃ u w : ℤ × ℤ, |u.1 * w.2 - u.2 * w.1| = 1 ∧
      sidePeriods c A = range (fun k : ℤ => k • u) ∧
      sidePeriods c B = range fun k : ℤ => k • w := by
  obtain ⟨S, hS⟩ := hc.exists_sidePeriods_subgroup (X := A)
  obtain ⟨R, hR⟩ := hc.exists_sidePeriods_subgroup (X := B)
  have hadd : ∀ k, ∃ i ∈ S, ∃ j ∈ R, i + j = k := fun k => by
    simpa [← hS, ← hR] using hc.sidePeriods_add hA hB hAB hT k
  have hinter : ∀ k ∈ S, k ∈ R → k = 0 := fun k h₁ h₂ =>
    hc.sidePeriods_inter hA hB hAB hT (hS ▸ h₁) (hR ▸ h₂)
  have hStop : S ≠ ⊤ := fun h =>
    hc.not_mem_sidePeriods_inner hA hB hAB hT hne (by simp [← hS, h])
  have hRtop : R ≠ ⊤ := fun h =>
    hc.not_mem_sidePeriods_outer hA hB hAB hT hne (by simp [← hR, h])
  obtain ⟨u, hu⟩ := exists_generator_of_split hadd hinter hStop hRtop
  obtain ⟨w, hw⟩ := exists_generator_of_split (S := R) (R := S)
    (fun k => by obtain ⟨i, hi, j, hj, h⟩ := hadd k; exact ⟨j, hj, i, hi, by rw [add_comm, h]⟩)
    (fun k h₁ h₂ => hinter k h₂ h₁) hRtop hStop
  refine ⟨u, w, ?_, hS ▸ hu, hR ▸ hw⟩
  have key : ∀ k, ∃ a b : ℤ, a • u + b • w = k := fun k => by
    obtain ⟨i, hi, j, hj, rfl⟩ := hadd k
    rw [← SetLike.mem_coe, hu] at hi
    rw [← SetLike.mem_coe, hw] at hj
    obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, rfl⟩ := hj
    exact ⟨a, b, rfl⟩
  obtain ⟨a, b, h1⟩ := key (1, 0)
  obtain ⟨a', b', h2⟩ := key (0, 1)
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h1 h2
  have hone : (a * b' - b * a') * (u.1 * w.2 - u.2 * w.1) = 1 := by
    linear_combination (a' * u.2 + b' * w.2) * h1.1 + h2.2 - (a' * u.1 + b' * w.1) * h1.2
  exact Int.isUnit_iff_abs_eq.1 (IsUnit.of_mul_eq_one_right _ hone)

end LowDimensionalTopology.Tower
