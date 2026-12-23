import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Reachable
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Values

/-!
# The continued partition values of the two sides of a 3-2 move

The partition values of a closed rigid triangulation continue analytically from the shapes to the
reachable angles.  At related reachable angles the continued values of the two sides of a 3-2 move
agree up to the phase of the level, as they do for shapes.

## Main definitions

* `OrderedTriangulation.IsValueFunction`

## Main results

* `OrderedTriangulation.IsValueFunction.eq_of_areRelated`
-/

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace QuantumTeichmuller.OrderedTriangulation

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace} {b : ℂ} {Q : ℝ}
  {F : (X.Tet → Fin 3 → ℝ) → ℂ} {G : (Y.Tet → Fin 3 → ℝ) → ℂ}

/-- The function `F` continues the partition values from the shapes to the reachable angles. -/
structure IsValueFunction (X : OrderedTriangulation) (b : ℂ) (F : (X.Tet → Fin 3 → ℝ) → ℂ) :
    Prop where
  /-- It gives the partition values. -/
  value : ∀ γ : X.Shape, γ.HasPartitionValue b (F γ.angle)
  /-- It is analytic along the segments between reachable angles. -/
  analytic : ∀ a a', X.IsReachable a → X.IsReachable a' →
    AnalyticOnNhd ℝ (fun s : ℝ => F (a + s • (a' - a))) (Icc 0 1)

/-- The angles of a shape are reachable. -/
theorem Shape.isReachable (γ : X.Shape) : X.IsReachable γ.angle :=
  ⟨γ.sum_angle, fun q => ⟨0, fun _ _ => rfl, fun t => by
    simpa [cyclicDiff, pairSum] using γ.angle_pos t (q t)⟩⟩

/-- Numbers close to the angles of a shape are positive. -/
theorem Shape.eventually_pos (α : X.Shape) (w : X.Tet → Fin 3 → ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ t j, 0 < α.angle t j + s * w t j :=
  eventually_all.2 fun t => eventually_all.2 fun j =>
    (Continuous.tendsto' (by fun_prop) 0 (α.angle t j) (by simp)).eventually_const_lt
      (α.angle_pos t j)

/-- Sums of the angles on a line. -/
theorem sum_add_smul_sub {a a' : X.Tet → Fin 3 → ℝ} {m : ℝ} (ha : ∀ t, ∑ j, a t j = m)
    (ha' : ∀ t, ∑ j, a' t j = m) (s : ℝ) (t : X.Tet) : ∑ j, (a + s • (a' - a)) t j = m := by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ha, ha', sub_self, mul_zero, add_zero]

/-- Reachable angles stay reachable under small changes. -/
theorem IsReachable.eventually {a a' : X.Tet → Fin 3 → ℝ} (ha : X.IsReachable a)
    (ha' : ∀ t, ∑ j, a' t j = π) : ∀ᶠ s : ℝ in 𝓝 0, X.IsReachable (a + s • (a' - a)) := by
  choose g hg hpos using ha.2
  have h : ∀ᶠ s : ℝ in 𝓝 0, ∀ q t, 0 < a t (q t) + s * (a' t (q t) - a t (q t)) +
      π * X.cyclicDiff t (X.pairSum (g q) t) (q t) :=
    eventually_all.2 fun q => eventually_all.2 fun t =>
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).eventually_const_lt (hpos q t)
  filter_upwards [h] with s hs
  exact ⟨sum_add_smul_sub ha.1 ha' s, fun q => ⟨g q, hg q, hs q⟩⟩

/-- The continued values are unique. -/
theorem IsValueFunction.eq {G : (X.Tet → Fin 3 → ℝ) → ℂ} (hF : X.IsValueFunction b F)
    (hG : X.IsValueFunction b G) {a : X.Tet → Fin 3 → ℝ} (ha : X.IsReachable a) : F a = G a := by
  let α : X.Shape := ⟨fun _ _ => π / 3, fun _ _ => by positivity, fun _ => by simp; ring⟩
  have key := (hF.analytic _ _ α.isReachable ha).eqOn_of_preconnected_of_eventuallyEq
    (hG.analytic _ _ α.isReachable ha) isPreconnected_Icc (left_mem_Icc.2 zero_le_one)
    ((α.eventually_pos (a - α.angle)).mono fun s hs => ?_) (right_mem_Icc.2 zero_le_one)
  · simpa using key
  · let γ : X.Shape := ⟨α.angle + s • (a - α.angle), hs, sum_add_smul_sub α.sum_angle ha.1 s⟩
    exact tendsto_nhds_unique (hF.value γ).2.2.2.1 (hG.value γ).2.2.2.1

/-- **The continued values of the two sides of a 3-2 move** differ by the phase of the level. -/
theorem IsValueFunction.eq_of_areRelated (hF : X.IsValueFunction b F) (hG : Y.IsValueFunction b G)
    (hX : X.IsRigid) (hc : X.IsClosed) (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {D : ThreeTwoData X Y B} (hD : D.IsAlternating) {a : X.Tet → Fin 3 → ℝ}
    {v : Y.Tet → Fin 3 → ℝ} (ha : X.IsReachable a) (hv : Y.IsReachable v)
    (h : D.AreRelated a v π) : F a = exp ((π * Q ^ 2 / 4 * D.levelDrop a : ℝ) * I) * G v := by
  obtain ⟨α, β, hαβ⟩ := D.exists_areRelated
  let p : ℝ → X.Tet → Fin 3 → ℝ := fun s => α.angle + s • (a - α.angle)
  let r : ℝ → Y.Tet → Fin 3 → ℝ := fun s => β.angle + s • (v - β.angle)
  have hpa : AnalyticOnNhd ℝ (fun s => exp ((π * Q ^ 2 / 4 * D.levelDrop (p s) : ℝ) * I) * G (r s))
      (Icc 0 1) := fun s hs => by
    have h1 : AnalyticAt ℝ (fun s => π * Q ^ 2 / 4 * D.levelDrop (p s)) s := by
      simp only [p, map_add, map_smul, smul_eq_mul]
      fun_prop
    exact ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
      (((ofRealCLM.analyticAt _).comp h1).mul analyticAt_const)).mul
        (hG.analytic _ _ β.isReachable hv s hs)
  have key := (hF.analytic _ _ α.isReachable ha).eqOn_of_preconnected_of_eventuallyEq hpa
    isPreconnected_Icc (left_mem_Icc.2 zero_le_one) ?_ (right_mem_Icc.2 zero_le_one)
  · simpa [p, r] using key
  filter_upwards [α.eventually_pos (a - α.angle), β.eventually_pos (v - β.angle)] with s h1 h2
  let α' : X.Shape := ⟨p s, h1, sum_add_smul_sub α.sum_angle ha.1 s⟩
  let β' : Y.Shape := ⟨r s, h2, sum_add_smul_sub β.sum_angle hv.1 s⟩
  exact tendsto_nhds_unique (hF.value α').2.2.2.1 (((hD.isThreeTwoMove (β := β')
    (hαβ.add_smul_sub h s)).hasPartitionValue_iff hX hc hQ hb).2 (hG.value β')).2.2.2.1

end QuantumTeichmuller.OrderedTriangulation

end
