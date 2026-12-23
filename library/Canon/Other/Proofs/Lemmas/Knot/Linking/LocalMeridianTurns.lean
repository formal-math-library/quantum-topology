import Canon.Other.Proofs.Lemmas.Knot.Linking.SolidAngleFamily
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# A small meridian links a topological arc once

A map of space that is injective near the origin and preserves orientation there carries a small
horizontal arc to an arc and a small vertical circle to a meridian of it. The solid angle of any
closed curve that runs along the arc and does not come back to the image of the origin turns once
along the meridian. The map need not be differentiable: the turns depend on the two curves only
through the differences of their points, whose class is the local degree.

## Main results

* `Canon.eventually_hasAngleTurns_meridian`
-/

noncomputable section

open Filter Set Topology Metric
open scoped Real unitInterval

namespace Canon

open GaussIntegral HopfPair

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- A space punctured at the origin is simply connected. -/
theorem simplyConnectedSpace_punctured : SimplyConnectedSpace {v : V3 // v ≠ 0} := by
  have : SimplyConnectedSpace (sphere (0 : V3) 1) := simplyConnectedSpace_sphere (by simp)
  let H : C(I × {v : V3 // v ≠ 0}, {v : V3 // v ≠ 0}) :=
    ⟨fun p => ⟨((1 - (p.1 : ℝ)) * ‖p.2.1‖⁻¹ + p.1) • p.2.1, smul_ne_zero (ne_of_gt (by
      rcases p.1.2.1.lt_or_eq with h | h
      · nlinarith [inv_pos.2 (norm_pos_iff.2 p.2.2), p.1.2.2]
      · rw [← h]; simpa using inv_pos.2 (norm_pos_iff.2 p.2.2))) p.2.2⟩,
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_subtype_val.comp continuous_snd).norm.inv₀
          fun p => norm_ne_zero_iff.2 p.2.2)).add (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _⟩
  let e : ContinuousMap.HomotopyEquiv {v : V3 // v ≠ 0} (sphere (0 : V3) 1) :=
    { toFun := unitSphereRetraction V3
      invFun := sphereToPunctured 3
      left_inv := ⟨{ toContinuousMap := H
                     map_zero_left := fun v => Subtype.ext (by simp [H, sphereToPunctured])
                     map_one_left := fun v => Subtype.ext (by simp [H]) }⟩
      right_inv := by
        rw [show (unitSphereRetraction V3).comp (sphereToPunctured 3) = ContinuousMap.id _ from
          ContinuousMap.ext fun u => Subtype.ext (by simp [sphereToPunctured])] }
  exact e.simplyConnectedSpace

/-- The horizontal circle returns to its base point only at the integers. -/
lemma HopfPair.horizontalCircle_eq_zero_iff {t : ℝ} :
    horizontalCircle t = horizontalCircle 0 ↔ ∃ n : ℤ, t = n := by
  constructor
  · intro h
    have h0 := congrArg (fun p : V3 => p 0) h
    simp [horizontalCircle] at h0
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h0
    refine ⟨n, ?_⟩
    field_simp at hn
    linarith
  · rintro ⟨n, rfl⟩
    have := periodic_horizontalCircle.int_mul n 0
    simpa using this

/-- Small circles about the unit point of the horizontal circle miss it. -/
lemma HopfPair.horizontalCircle_sub_ne_smul {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (t u : ℝ) :
    horizontalCircle t - horizontalCircle 0 ≠ s • (verticalCircle u - horizontalCircle 0) := by
  intro h
  have h0 := congrArg (fun p : V3 => p 0) h
  have h1 := congrArg (fun p : V3 => p 1) h
  have h2 := congrArg (fun p : V3 => p 2) h
  simp [horizontalCircle, verticalCircle] at h0 h1 h2
  have hu : Real.sin (2 * π * u) = 0 := by
    rcases h2 with h | h
    exacts [absurd h hs.ne', h]
  have hc := Real.sin_sq_add_cos_sq (2 * π * t)
  have hd := Real.sin_sq_add_cos_sq (2 * π * u)
  rw [h1] at hc
  rw [hu] at hd
  rcases sq_eq_one_iff.1 (by linarith : Real.cos (2 * π * t) ^ 2 = 1) with a | a <;>
    rcases sq_eq_one_iff.1 (by linarith : Real.cos (2 * π * u) ^ 2 = 1) with b | b <;>
      rw [a, b] at h0 <;> linarith

/-- The turns are the same at both ends of a homotopy. -/
lemma hasAngleTurns_iff_of_homotopy {H : ℝ → ℝ → ℝ → V3}
    (hc : Continuous fun q : ℝ × ℝ × ℝ => H q.1 q.2.1 q.2.2)
    (hu : ∀ s t, Function.Periodic (fun u => H s u t) 1)
    (ht : ∀ s u, Function.Periodic (H s u) 1)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u t, H s u t ≠ 0) {k : ℤ} :
    HasAngleTurns (H 0) k ↔ HasAngleTurns (H 1) k := by
  refine ⟨hasAngleTurns_of_homotopy hc hu ht h0, fun h => ?_⟩
  have := hasAngleTurns_of_homotopy (H := fun s => H (1 - s))
    (hc.comp (((continuous_const (y := (1 : ℝ))).sub continuous_fst).prodMk continuous_snd))
    (fun s t => hu _ t) (fun s u => ht _ u)
    (fun s hs u t => h0 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ u t) (k := k) (by simpa using h)
  simpa using this

/-- For a map that preserves orientation at the origin and is injective near it, the solid angle
of a closed curve that runs along the image of a small horizontal arc, and meets the image of the
origin only there, turns once along the image of every smaller vertical circle. -/
theorem eventually_hasAngleTurns_meridian {F : V3 → V3} (hF : Continuous F) {R : ℝ} (hR : 0 < R)
    (hi : InjOn F (closedBall 0 R)) (hd : IsOrientationPreservingAt F 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (c : ℝ → V3) (t₀ : ℝ), Continuous c → Function.Periodic c 1 →
      t₀ ∈ Ioo (0 : ℝ) (1 / 2) →
      (∀ t, |t| ≤ t₀ → c t = F (r • (horizontalCircle t - horizontalCircle 0))) →
      (∀ t ∈ Icc t₀ (1 - t₀), c t ≠ F 0) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasAngleTurns
        (fun u t => c t - F (ε • (verticalCircle u - horizontalCircle 0))) 1 := by
  obtain ⟨δ, hδ : 0 < δ, hball⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hd
  set r₀ := min δ R with hr₀
  have hr₀pos : 0 < r₀ := lt_min hδ hR
  obtain ⟨Fh, hFh, ⟨Φ⟩⟩ := hball ⟨hr₀pos, min_le_left _ _⟩
  have hi₀ : InjOn F (closedBall 0 r₀) := hi.mono (closedBall_subset_closedBall (min_le_right _ _))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r₀ / 8 by positivity)] with r hr c t₀ hc hcp ht₀
    hcore hoff
  set a : V3 := horizontalCircle 0 with ha
  let P : ℝ → V3 := fun t => r • (horizontalCircle t - a)
  let Q : ℝ → ℝ → V3 := fun e u => e • (verticalCircle u - a)
  let G : V3 → V3 := fun x => F x - F 0
  have hPc : Continuous P :=
    (contDiff_horizontalCircle.continuous.sub continuous_const).const_smul r
  have hPp : Function.Periodic P 1 := fun t => by simp only [P, periodic_horizontalCircle t]
  have hQp : ∀ e, Function.Periodic (Q e) 1 := fun e u => by
    simp only [Q, periodic_verticalCircle u]
  have hnorm : ∀ t u, ‖horizontalCircle t - a‖ ≤ 2 ∧ ‖verticalCircle u - a‖ ≤ 2 := fun t u => by
    have h1 : ∀ s, ‖horizontalCircle s‖ = 1 := fun s => by
      simp [horizontalCircle, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine ⟨(norm_sub_le _ _).trans (by rw [h1, h1]; norm_num), le_of_le_of_eq ?_ rfl⟩
    have : ‖verticalCircle u - a‖ = 1 := by
      simp [a, horizontalCircle, verticalCircle, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    linarith
  have hP2 : ∀ t, ‖P t‖ ≤ r₀ / 4 := fun t => by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    nlinarith [(hnorm t 0).1, hr.2, norm_nonneg (horizontalCircle t - a)]
  have hP0 : ∀ {t : ℝ}, t ∈ Icc t₀ (1 - t₀) → P t ≠ 0 := fun {t} ht h => by
    obtain ⟨n, rfl⟩ := horizontalCircle_eq_zero_iff.1
      (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left hr.1.ne'))
    have h1 : (0 : ℝ) < n := ht₀.1.trans_le ht.1
    have h2 : (n : ℝ) < 1 := by linarith [ht.2, ht₀.1]
    norm_cast at h1 h2
    omega
  have hmemP : ∀ t, P t ∈ closedBall (0 : V3) r₀ := fun t =>
    mem_closedBall_zero_iff.2 ((hP2 t).trans (by linarith))
  have hFne : ∀ {x : V3}, x ∈ closedBall (0 : V3) r₀ → x ≠ 0 → G x ≠ 0 := fun {x} hx h0 h =>
    h0 (hi₀ hx (mem_closedBall_self hr₀pos.le) (sub_eq_zero.1 h))
  -- the two paths outside the arc and a homotopy between them
  let α : I → ℝ := fun v => t₀ + (1 - 2 * t₀) * v
  have hαmem : ∀ v, α v ∈ Icc t₀ (1 - t₀) := fun v => ⟨by
    have := v.2.1; simp only [α]; nlinarith [ht₀.2], by
    have := v.2.2; simp only [α]; nlinarith [ht₀.2]⟩
  have hαc : Continuous α := by fun_prop
  have hend : ∀ t : ℝ, |t| ≤ t₀ → c t - F 0 = G (P t) := fun t ht => by rw [hcore t ht]
  have hend1 : c (1 - t₀) - F 0 = G (P (1 - t₀)) := by
    rw [show (1 : ℝ) - t₀ = -t₀ + 1 by ring, hcp, hPp]
    exact hend _ (by rw [abs_neg, abs_of_pos ht₀.1])
  have := simplyConnectedSpace_punctured
  let p₁ : Path (⟨c (α 0) - F 0, sub_ne_zero.2 (hoff _ (hαmem 0))⟩ : {v : V3 // v ≠ 0})
      ⟨c (α 1) - F 0, sub_ne_zero.2 (hoff _ (hαmem 1))⟩ :=
    { toFun := fun v => ⟨c (α v) - F 0, sub_ne_zero.2 (hoff _ (hαmem v))⟩
      continuous_toFun := ((hc.comp hαc).sub continuous_const).subtype_mk _
      source' := rfl
      target' := rfl }
  let p₂ : Path (⟨c (α 0) - F 0, sub_ne_zero.2 (hoff _ (hαmem 0))⟩ : {v : V3 // v ≠ 0})
      ⟨c (α 1) - F 0, sub_ne_zero.2 (hoff _ (hαmem 1))⟩ :=
    { toFun := fun v => ⟨G (P (α v)), hFne (hmemP _) (hP0 (hαmem v))⟩
      continuous_toFun := ((hF.comp (hPc.comp hαc)).sub continuous_const).subtype_mk _
      source' := Subtype.ext (by
        show G (P (α 0)) = c (α 0) - F 0
        rw [show α 0 = t₀ by simp [α]]
        exact (hend t₀ (le_of_eq (abs_of_pos ht₀.1))).symm)
      target' := Subtype.ext (by
        show G (P (α 1)) = c (α 1) - F 0
        rw [show α 1 = 1 - t₀ by simp only [α, Icc.coe_one]; ring]
        exact hend1.symm) }
  obtain ⟨Hh⟩ := SimplyConnectedSpace.paths_homotopic p₁ p₂
  let v : ℝ → I := fun τ => projIcc 0 1 zero_le_one ((τ - t₀) / (1 - 2 * t₀))
  have hvc : Continuous v := continuous_projIcc.comp (by fun_prop)
  have hv0 : ∀ τ ≤ t₀, v τ = 0 := fun τ hτ => projIcc_of_le_left _
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [ht₀.2]))
  have hv1 : ∀ τ, 1 - t₀ ≤ τ → v τ = 1 := fun τ hτ => projIcc_of_right_le _
    ((one_le_div (by linarith [ht₀.2])).2 (by linarith))
  let Kf : ℝ → ℝ → V3 := fun s τ =>
    (Hh (projIcc 0 1 zero_le_one s, v τ)).1 - G (P (α (v τ)))
  have hKz : ∀ s τ, (τ ≤ t₀ ∨ 1 - t₀ ≤ τ) → Kf s τ = 0 := fun s τ hτ => by
    rcases hτ with hτ | hτ
    · simp only [Kf, hv0 τ hτ, Path.Homotopy.source]
      exact sub_eq_zero.2 (congrArg Subtype.val p₂.source).symm
    · simp only [Kf, hv1 τ hτ, Path.Homotopy.target]
      exact sub_eq_zero.2 (congrArg Subtype.val p₂.target).symm
  let K : ℝ → ℝ → V3 := fun s t => Kf s (Int.fract t)
  have hKc : Continuous fun q : ℝ × ℝ => K q.1 q.2 := by
    refine ContinuousOn.comp_fract' (f := Kf) (Continuous.continuousOn ?_) fun s => by
      rw [hKz s 0 (.inl ht₀.1.le), hKz s 1 (.inr (by linarith [ht₀.1]))]
    exact ((continuous_subtype_val.comp (Hh.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk (hvc.comp continuous_snd)))).sub
      ((hF.comp (hPc.comp (hαc.comp (hvc.comp continuous_snd)))).sub continuous_const))
  have hKp : ∀ s, Function.Periodic (K s) 1 := fun s t => by simp [K]
  have hper : ∀ t, c (Int.fract t) = c t ∧ P (Int.fract t) = P t := fun t => by
    have e : Int.fract t = t - (⌊t⌋ : ℝ) * 1 := by rw [mul_one]; rfl
    rw [e]
    exact ⟨hcp.sub_int_mul_eq _, hPp.sub_int_mul_eq _⟩
  have hαv : ∀ τ ∈ Icc t₀ (1 - t₀), α (v τ) = τ := fun τ hτ => by
    have h : (1 : ℝ) - 2 * t₀ ≠ 0 := by linarith [ht₀.2]
    simp only [α, v, projIcc_of_mem zero_le_one (show (τ - t₀) / (1 - 2 * t₀) ∈ Icc (0 : ℝ) 1 from
      ⟨div_nonneg (by linarith [hτ.1]) (by linarith [ht₀.2]),
        (div_le_one (by linarith [ht₀.2])).2 (by linarith [hτ.2])⟩)]
    rw [mul_div_cancel₀ _ h]
    ring
  -- outside the arc everything stays away from the origin
  obtain ⟨ν, hν, hlow⟩ : ∃ ν > 0, ∀ (s : I) (w : I), ν ≤ ‖(Hh (s, w)).1‖ := by
    obtain ⟨q, -, hq⟩ := (isCompact_univ (X := I × I)).exists_isMinOn univ_nonempty
      (f := fun q => ‖(Hh q).1‖) (continuous_subtype_val.comp Hh.continuous).norm.continuousOn
    exact ⟨_, norm_pos_iff.2 (Hh q).2, fun s w => hq (a := (s, w)) trivial⟩
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : V3) r₀).uniformContinuousOn_of_continuous hF.continuousOn)
    (ν / 4) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min r (η / 4) from lt_min hr.1 (by positivity))]
    with e he
  obtain ⟨he0, her, heη⟩ : 0 < e ∧ e < r ∧ e < η / 4 :=
    ⟨he.1, he.2.trans_le (min_le_left _ _), he.2.trans_le (min_le_right _ _)⟩
  have hQ : ∀ u (w : ℝ), w ∈ Icc (0 : ℝ) 1 →
      ‖w • Q e u‖ ≤ 2 * e ∧ ‖w • Q e u‖ ≤ r₀ / 4 := fun u w hw => by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hw.1, Real.norm_of_nonneg he0.le]
    have h := (hnorm 0 u).2
    have h2 : w * (e * ‖verticalCircle u - a‖) ≤ 1 * (e * 2) :=
      mul_le_mul hw.2 (mul_le_mul_of_nonneg_left h he0.le) (by positivity) zero_le_one
    constructor <;> linarith [hr.2]
  have hball : ∀ t u w, w ∈ Icc (0 : ℝ) 1 →
      P t - w • Q e u ∈ closedBall (0 : V3) r₀ ∧ w • Q e u ∈ closedBall (0 : V3) r₀ ∧
        dist (P t - w • Q e u) (P t) < η ∧ dist (w • Q e u) 0 < η := fun t u w hw => by
    obtain ⟨h1, h2⟩ := hQ u w hw
    refine ⟨mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (by linarith [hP2 t])),
      mem_closedBall_zero_iff.2 (by linarith), ?_, ?_⟩ <;>
    · rw [dist_eq_norm]
      simp only [sub_sub_cancel_left, norm_neg, sub_zero]
      linarith
  have hPQ : ∀ t u, P t ≠ Q e u := fun t u h => by
    refine horizontalCircle_sub_ne_smul (s := e / r) (div_pos he0 hr.1)
      ((div_le_one hr.1).2 her.le) t u ?_
    rw [div_eq_inv_mul, ← smul_smul, show e • (verticalCircle u - horizontalCircle 0) = P t from
      h.symm, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
  have hnear : ∀ t u w, w ∈ Icc (0 : ℝ) 1 →
      ‖F (P t - w • Q e u) - F (P t)‖ < ν / 4 ∧ ‖F (w • Q e u) - F 0‖ < ν / 4 := fun t u w hw => by
    obtain ⟨h1, h2, h3, h4⟩ := hball t u w hw
    constructor <;> rw [← dist_eq_norm]
    exacts [huc _ h1 _ (hmemP t) h3, huc _ h2 _ (mem_closedBall_self hr₀pos.le) h4]
  have hne : ∀ {x : V3}, ν ≤ ‖x‖ → ∀ {y z : V3}, ‖y‖ < ν / 4 → ‖z‖ < ν / 4 → x + y - z ≠ 0 :=
    fun {x} hx {y z} hy hz h => by
      have : x = z - y := by rw [← sub_eq_zero, ← h]; abel
      rw [this] at hx
      linarith [norm_sub_le z y]
  have hQc : Continuous fun q : ℝ × ℝ × ℝ => Q e q.2.1 :=
    ((contDiff_verticalCircle.continuous.comp (continuous_fst.comp continuous_snd)).sub
      continuous_const).const_smul e
  have hPc' : Continuous fun q : ℝ × ℝ × ℝ => P q.2.2 :=
    hPc.comp (continuous_snd.comp continuous_snd)
  -- from the curve to the pinched sphere
  let D : ℝ → V3 := fun t => c t - F (P t)
  have hDmid : ∀ t, ¬ Int.fract t ∈ Icc t₀ (1 - t₀) → D t = 0 := fun t h => by
    have hf := Int.fract_nonneg t
    have hf' := Int.fract_lt_one t
    simp only [D, ← (hper t).1, ← (hper t).2]
    rcases not_and_or.1 h with h | h
    · rw [hcore _ (by rw [abs_of_nonneg hf]; linarith)]
      exact sub_self _
    · rw [← hcp.sub_eq, ← hPp.sub_eq,
        hcore _ (by rw [abs_of_nonpos (by linarith)]; linarith)]
      exact sub_self _
  have hKD : ∀ t, K 0 t = D t ∧ K 1 t = 0 := fun t => by
    by_cases h : Int.fract t ∈ Icc t₀ (1 - t₀)
    · simp only [K, Kf, D, ← (hper t).1, ← (hper t).2, projIcc_left, projIcc_right]
      constructor
      · rw [show (⟨0, _⟩ : I) = 0 from rfl, Hh.apply_zero, show
          (p₁.toContinuousMap (v (Int.fract t))).1 = c (α (v (Int.fract t))) - F 0 from rfl,
          hαv _ h]
        simp [G]
      · rw [show (⟨1, _⟩ : I) = 1 from rfl, Hh.apply_one, show
          (p₂.toContinuousMap (v (Int.fract t))).1 = G (P (α (v (Int.fract t)))) from rfl,
          sub_self]
    · have h' : Int.fract t ≤ t₀ ∨ 1 - t₀ ≤ Int.fract t := by
        rcases not_and_or.1 h with h | h <;> [left; right] <;> linarith
      exact ⟨(hKz _ _ h').trans (hDmid t h).symm, hKz _ _ h'⟩
  have step₁ := hasAngleTurns_iff_of_homotopy (k := 1)
    (H := fun s u t => F (P t - s • Q e u) - F ((1 - s) • Q e u) + D t)
    (((hF.comp (hPc'.sub (continuous_fst.smul hQc))).sub
      (hF.comp (((continuous_const (y := (1 : ℝ))).sub continuous_fst).smul hQc))).add
      ((hc.comp (continuous_snd.comp continuous_snd)).sub (hF.comp hPc')))
    (fun s t u => by simp only; rw [hQp e u])
    (fun s u t => by simp only [D]; rw [hcp t, hPp t]) fun s hs u t => by
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    by_cases h : Int.fract t ∈ Icc t₀ (1 - t₀)
    · have e1 : F (P t - s • Q e u) - F ((1 - s) • Q e u) + D t =
          (c t - F 0) + (F (P t - s • Q e u) - F (P t)) - (F ((1 - s) • Q e u) - F 0) := by
        simp only [D]; abel
      rw [e1]
      refine hne ?_ (hnear t u s hs).1 (hnear t u _ hs').2
      have := hlow 0 (v (Int.fract t))
      rw [Hh.apply_zero] at this
      rwa [show (p₁.toContinuousMap (v (Int.fract t))).1 = c (α (v (Int.fract t))) - F 0 from rfl,
        hαv _ h,
        (hper t).1] at this
    · rw [hDmid t h, add_zero]
      refine sub_ne_zero.2 fun he' => hPQ t u ?_
      have := hi₀ (hball t u s hs).1 (hball t u _ hs').2.1 he'
      rw [sub_eq_iff_eq_add, ← add_smul, sub_add_cancel, one_smul] at this
      exact this
  have step₂ := hasAngleTurns_iff_of_homotopy (k := 1)
    (H := fun s u t => G (P t - Q e u) + K s t)
    (((hF.comp (hPc'.sub hQc)).sub (continuous_const (y := F 0))).add
      (hKc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    (fun s t u => by simp only; rw [hQp e u])
    (fun s u t => by simp only; rw [hKp s t, hPp t]) fun s hs u t => by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    by_cases h : Int.fract t ∈ Icc t₀ (1 - t₀)
    · have e1 : G (P t - Q e u) + K s t = (Hh (projIcc 0 1 zero_le_one s, v (Int.fract t))).1 +
          (F (P t - (1 : ℝ) • Q e u) - F (P t)) - 0 := by
        simp only [K, Kf, G, hαv _ h, (hper t).2, one_smul]; abel
      rw [e1]
      exact hne (hlow _ _) (hnear t u 1 h1).1 (by rw [norm_zero]; positivity)
    · have h' : Int.fract t ≤ t₀ ∨ 1 - t₀ ≤ Int.fract t := by
        rcases not_and_or.1 h with h | h <;> [left; right] <;> linarith
      rw [show K s t = 0 from hKz _ _ h', add_zero]
      exact hFne (by simpa using (hball t u 1 h1).1) (sub_ne_zero.2 (hPQ t u))
  -- from the pinched sphere to the model
  let X : ℝ × ℝ → V3 := fun q => P q.2 - Q e q.1
  have hXc : Continuous X := (hPc.comp continuous_snd).sub
    (((contDiff_verticalCircle.continuous.comp continuous_fst).sub continuous_const).const_smul e)
  have hX0 : ∀ q, X q ≠ 0 := fun q => sub_ne_zero.2 (hPQ q.2 q.1)
  have hXr : ∀ q, ‖X q‖ ≤ r₀ := fun q =>
    mem_closedBall_zero_iff.1 (by simpa [X] using (hball q.2 q.1 1 (right_mem_Icc.2 zero_le_one)).1)
  have hXu : ∀ u t, X (u + 1, t) = X (u, t) := fun u t => by simp only [X]; rw [hQp e u]
  have hXt : ∀ u t, X (u, t + 1) = X (u, t) := fun u t => by simp only [X]; rw [hPp t]
  let Y : C(ℝ × ℝ, sphere (0 : V3) 1) :=
    (unitSphereRetraction V3).comp ⟨fun q => ⟨X q, hX0 q⟩, hXc.subtype_mk _⟩
  have hX' : Continuous fun q : ℝ × ℝ × ℝ => X q.2 := hXc.comp continuous_snd
  have hXi : Continuous fun q : ℝ × ℝ × ℝ => ‖X q.2‖⁻¹ :=
    hX'.norm.inv₀ fun q => norm_ne_zero_iff.2 (hX0 _)
  have step₃ := hasAngleTurns_iff_of_homotopy (k := 1)
    (H := fun s u t => G (((1 - s) + s * (r₀ * ‖X (u, t)‖⁻¹)) • X (u, t)))
    ((hF.comp (((continuous_const (y := (1 : ℝ))).sub continuous_fst).add (continuous_fst.mul
      ((continuous_const (y := r₀)).mul hXi)) |>.smul hX')).sub (continuous_const (y := F 0)))
    (fun s t u => by simp only [hXu]) (fun s u t => by simp only [hXt]) fun s hs u t => by
    have hpos : 0 < ‖X (u, t)‖ := norm_pos_iff.2 (hX0 _)
    have hA : 1 ≤ r₀ * ‖X (u, t)‖⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hpos]; exact hXr _
    have hk : 0 < (1 - s) + s * (r₀ * ‖X (u, t)‖⁻¹) := by nlinarith [hs.1, hs.2]
    refine hFne (mem_closedBall_zero_iff.2 ?_) (smul_ne_zero hk.ne' (hX0 _))
    rw [norm_smul, Real.norm_of_nonneg hk.le, add_mul,
      show s * (r₀ * ‖X (u, t)‖⁻¹) * ‖X (u, t)‖ = s * r₀ by field_simp]
    nlinarith [hXr (u, t), hs.2]
  let Ψ : ℝ → ℝ → ℝ → V3 := fun s u t => (Φ (projIcc 0 1 zero_le_one s, Y (u, t))).1
  have step₄ := hasAngleTurns_iff_of_homotopy (k := 1) (H := Ψ)
    (continuous_subtype_val.comp (Φ.continuous.comp
      (((continuous_projIcc (h := zero_le_one' ℝ)).comp
      continuous_fst).prodMk (Y.continuous.comp continuous_snd))))
    (fun s t u => by
      simp only [Ψ]
      rw [show Y (u + 1, t) = Y (u, t) from Subtype.ext (by simp [Y, hXu])])
    (fun s u t => by
      simp only [Ψ]
      rw [show Y (u, t + 1) = Y (u, t) from Subtype.ext (by simp [Y, hXt])])
    fun s _ u t => (Φ _).2
  have step₅ := hasAngleTurns_iff_of_homotopy (k := 1)
    (H := fun s u t => ((1 - s) * ‖X (u, t)‖⁻¹ + s * r⁻¹) • X (u, t))
    ((((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul hXi).add
      (continuous_fst.mul (continuous_const (y := r⁻¹))) |>.smul hX')
    (fun s t u => by simp only [hXu]) (fun s u t => by simp only [hXt]) fun s hs u t => by
    have hpos : 0 < ‖X (u, t)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hX0 _))
    refine smul_ne_zero (ne_of_gt ?_) (hX0 _)
    rcases hs.1.lt_or_eq with h' | h'
    · nlinarith [mul_pos h' (inv_pos.2 hr.1), mul_nonneg (sub_nonneg.2 hs.2) hpos.le]
    · rw [← h']; linarith
  have step₆ := hasAngleTurns_iff_of_homotopy (k := 1)
    (H := fun s u t => (horizontalCircle t - a) -
      ((1 - s) * (e / r) + s) • (verticalCircle u - a))
    (((contDiff_horizontalCircle.continuous.comp (continuous_snd.comp continuous_snd)).sub
      continuous_const).sub (((((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul
        (continuous_const (y := e / r))).add continuous_fst).smul
          ((contDiff_verticalCircle.continuous.comp
            (continuous_fst.comp continuous_snd)).sub continuous_const)))
    (fun s t u => by simp only [periodic_verticalCircle u])
    (fun s u t => by simp only [periodic_horizontalCircle t]) fun s hs u t => by
    have h1 : e / r ≤ 1 := (div_le_one hr.1).2 her.le
    have h2 : 0 < e / r := div_pos he0 hr.1
    exact sub_ne_zero.2 (horizontalCircle_sub_ne_smul
      (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2]) t u)
  have h₆ := step₆.2 (by convert hasAngleTurns_hopfPair using 3 with u t; simp [a])
  have h₅ := step₅.2 (by
    convert h₆ using 3 with u t
    simp only [X, P, Q, sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero, smul_sub,
      smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul, div_eq_inv_mul])
  have h₄ := step₄.2 (by
    convert h₅ using 3 with u t
    simp only [Ψ, projIcc_right, show (⟨1, by simp⟩ : I) = 1 from rfl, Φ.apply_one]
    simp [Y, sphereToPunctured])
  have h₃ := step₃.2 (by convert h₄ using 3 with u t; simp [Ψ, Y, G, hFh, smul_smul])
  have h₂ := step₂.2 (by convert h₃ using 3 with u t; simp [(hKD t).2, X])
  have h₁ := step₁.2 (by convert h₂ using 3 with u t; simp [(hKD t).1, G])
  convert h₁ using 3 with u t
  simp [D, Q, a]

end Canon

end
