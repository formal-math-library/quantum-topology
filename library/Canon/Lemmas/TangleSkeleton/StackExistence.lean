/-
Stacks of tangles with a skeleton that are vertical near their end points: existence.
-/
import Canon.Topology.Knot.Tangle.Category
import Canon.Lemmas.Tangle.ProductIsotopy
import Canon.Lemmas.Tangle.SkeletonLink
import Canon.Lemmas.TangleSkeleton.EndVelocity
import Canon.Lemmas.TangleSkeleton.Ends
import Canon.Lemmas.TangleSkeleton.Rescale

/-!
# Existence of composites of oriented tangles

Two tangles with a skeleton that are vertical near their end points, with the integral end
points of one word of signs on their common face, can be stacked: read as parametrised tangles
they are reparametrised to have straight ends, glued, and the end points of the result are listed
again.  Hence every two morphisms of oriented tangles that can be composed have a composite.

## Main results

* `Tangle.mem_orientedImage_iff`: the oriented image of a tangle with a skeleton is that of the
  parametrised tangle, cut down to the unit vectors.
* `Tangle.VerticalNearEnds.exists_straightEnds`: a reparametrisation with straight ends.
* `OrientedTangleHom.exists_isStack`: stacks of representatives.
* `OrientedTangleHom.exists_isComp`: every two composable morphisms have a composite.
-/

open Set Filter Topology
open scoped ContDiff

namespace Tangle

variable {X : TangleSkeleton}

/-- The oriented image of a tangle with a skeleton consists of the unit vectors of the oriented
image of the parametrised tangle. -/
theorem mem_orientedImage_iff (T : Tangle X)
    (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    q ∈ T.orientedImage ↔ ‖q.2‖ = 1 ∧
      (TangleB.tripleOfEuclid q.1, TangleB.tripleOfEuclid q.2) ∈ T.toTangleB.orientedCarrier := by
  have hπ := Real.two_pi_pos
  constructor
  · intro hq
    rcases hq with hq | hq
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      have hd := T.circ_deriv_ne_zero i t
      refine ⟨norm_smul_inv_norm hd, Or.inr ⟨i, t / (2 * Real.pi), ‖deriv (fun t => T.circ i
        (Circle.exp t)) t‖⁻¹ * (2 * Real.pi)⁻¹, by positivity, Prod.ext ?_ ?_⟩⟩
      · change _ = TangleB.tripleOfEuclid (T.circ i (Circle.exp (2 * Real.pi * (t / _))))
        rw [mul_div_cancel₀ t hπ.ne']
        rfl
      · change TangleB.tripleOfEuclid (_ • _) = _ • deriv (fun s : ℝ =>
          TangleB.tripleOfEuclid (T.circ i (Circle.exp (2 * Real.pi * s)))) _
        rw [T.deriv_circ_two_pi_mul, mul_div_cancel₀ t hπ.ne', map_smul, smul_smul,
          inv_mul_cancel_right₀ hπ.ne']
    · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hq
      have hd := T.arc_deriv_ne_zero j s hs
      refine ⟨norm_smul_inv_norm hd, Or.inl ⟨j, s, hs, ‖deriv (T.arc j) s‖⁻¹, by positivity,
        Prod.ext rfl ?_⟩⟩
      change TangleB.tripleOfEuclid (_ • _) =
        _ • deriv (fun s => TangleB.tripleOfEuclid (T.arc j s)) _
      rw [TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff j), map_smul]
  · obtain ⟨p, v⟩ := q
    rintro ⟨hn, ⟨j, s, hs, k, hk, e⟩ | ⟨i, t, k, hk, e⟩⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      refine Or.inr (mem_iUnion.2 ⟨j, s, hs, ?_⟩)
      change TangleB.tripleOfEuclid v = k • deriv (fun s => TangleB.tripleOfEuclid (T.arc j s)) s
        at e₂
      rw [TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff j), ← map_smul] at e₂
      obtain rfl := TangleB.tripleOfEuclid.injective e₂
      have hd := T.arc_deriv_ne_zero j s hs
      rw [norm_smul, Real.norm_of_nonneg hk.le] at hn
      refine Prod.ext (TangleB.tripleOfEuclid.injective e₁).symm ?_
      change ‖deriv (T.arc j) s‖⁻¹ • _ = k • _
      rw [inv_eq_of_mul_eq_one_left hn]
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      refine Or.inl (mem_iUnion.2 ⟨i, 2 * Real.pi * t, ?_⟩)
      change TangleB.tripleOfEuclid v = k • deriv (fun s : ℝ =>
          TangleB.tripleOfEuclid (T.circ i (Circle.exp (2 * Real.pi * s)))) t at e₂
      rw [T.deriv_circ_two_pi_mul, smul_smul, ← map_smul] at e₂
      obtain rfl := TangleB.tripleOfEuclid.injective e₂
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hn
      refine Prod.ext (TangleB.tripleOfEuclid.injective e₁).symm ?_
      change ‖_‖⁻¹ • _ = (k * (2 * Real.pi)) • _
      rw [inv_eq_of_mul_eq_one_left hn]

/-- The oriented image of a tangle that is vertical near its end points is that of a
parametrised tangle with straight ends in the same box. -/
theorem VerticalNearEnds.exists_straightEnds {T : Tangle X} (hT : T.VerticalNearEnds) :
    ∃ S : TangleB X.arcs X.circles, S.width = T.width ∧ S.height = T.height ∧
      S.HasStraightEnds ∧ S.orientedCarrier = T.toTangleB.orientedCarrier := by
  obtain ⟨ε, hε, hv⟩ := hT
  have hz : ∀ i, ContDiff ℝ ∞ fun t => T.arc i t 2 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (T.arc_contDiff i)
  have hzd : ∀ i t, deriv (fun t => T.arc i t 2) t = deriv (T.arc i) t 2 := fun i t =>
    (T.hasDerivAt_arc_apply i 2 t).deriv
  have hend : ∀ i (b : Bool), deriv (fun t => T.arc i t 2) (if b then 1 else 0) ≠ 0 := by
    intro i b h0
    rw [hzd] at h0
    have hb : (if b then (1 : ℝ) else 0) ∈ Icc 0 ε ∪ Icc (1 - ε) 1 := by
      cases b <;> simp [hε.le]
    refine T.arc_deriv_ne_zero i (if b then 1 else 0) (by cases b <;> simp) ?_
    ext m
    fin_cases m
    · exact (hv i _ hb).1
    · exact (hv i _ hb).2
    · exact h0
  have hev : ∀ b : Bool, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i,
      deriv (fun t => T.arc i t 2) ((if b then 1 else 0) + r) ≠ 0 := by
    intro b
    refine eventually_all.2 fun i => ?_
    have hc : Continuous fun r =>
        deriv (fun t => T.arc i t 2) ((if b then 1 else 0) + r) :=
      ((hz i).continuous_deriv (by simp)).comp (continuous_const.add continuous_id)
    exact hc.continuousAt.eventually_ne (by simpa using hend i b)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 ((hev false).and (hev true))
  obtain ⟨η, hη, hη4, hηε, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ 2 * η ≤ ε ∧ η < δ := by
    refine ⟨min (ε / 2) (min (δ / 2) (1 / 8)), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_right (ε / 2) (min (δ / 2) (1 / 8)), min_le_right (δ / 2) (1 / 8 : ℝ)]
    · linarith [min_le_left (ε / 2) (min (δ / 2) (1 / 8))]
    · linarith [min_le_right (ε / 2) (min (δ / 2) (1 / 8)), min_le_left (δ / 2) (1 / 8 : ℝ)]
  have hb : ContDiff ℝ ∞ (TangleB.Curve.endBump η) := TangleB.Curve.contDiff_endBump η
  have hb' : ContDiff ℝ ∞ fun s : ℝ => TangleB.Curve.endBump η (1 - s) :=
    hb.comp (contDiff_const.sub contDiff_id)
  set D : Fin X.arcs → ℝ → EuclideanSpace ℝ (Fin 3) := fun j s =>
    !₂[TangleB.Curve.endBump η s * (T.arc j 0 0 - T.arc j s 0) +
        TangleB.Curve.endBump η (1 - s) * (T.arc j 1 0 - T.arc j s 0),
      -(TangleB.Curve.endBump η s + TangleB.Curve.endBump η (1 - s)) * T.arc j s 1, 0] with hD
  have hDs : ∀ j, ContDiff ℝ ∞ (D j) := fun j =>
    have h := contDiff_euclidean.1 (T.arc_contDiff j)
    contDiff_vec3 ((hb.mul (contDiff_const.sub (h 0))).add (hb'.mul (contDiff_const.sub (h 0))))
      ((hb.add hb').neg.mul (h 1)) contDiff_const
  have hD0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, D j s = 0 := by
    intro j s hs
    rcases lt_or_ge s (2 * η) with h0 | h0
    · have hsε : s ∈ Icc 0 ε := ⟨hs.1, by linarith⟩
      have e₀ := T.arc_apply_of_deriv_eq_zero j 0 (fun r hr => (hv j r (Or.inl hr)).1) hsε
      have e₁ := (T.arc_apply_of_deriv_eq_zero j 1 (fun r hr => (hv j r (Or.inl hr)).2) hsε).trans
        (T.arc_end_apply_one j false)
      rw [hD]
      ext m
      fin_cases m <;>
        simp [e₀, e₁, TangleB.Curve.endBump_of_ge hη (show 2 * η ≤ 1 - s by linarith)]
    · rcases lt_or_ge (1 - s) (2 * η) with h1 | h1
      · have hsε : s ∈ Icc (1 - ε) 1 := ⟨by linarith, hs.2⟩
        have h1ε : (1 : ℝ) ∈ Icc (1 - ε) 1 := ⟨by linarith, le_rfl⟩
        have e₀ := (T.arc_apply_of_deriv_eq_zero j 0 (fun r hr => (hv j r (Or.inr hr)).1) hsε).trans
          (T.arc_apply_of_deriv_eq_zero j 0 (fun r hr => (hv j r (Or.inr hr)).1) h1ε).symm
        have e₁ := (T.arc_apply_of_deriv_eq_zero j 1 (fun r hr => (hv j r (Or.inr hr)).2) hsε).trans
          (T.arc_apply_of_deriv_eq_zero j 1 (fun r hr => (hv j r (Or.inr hr)).2) h1ε).symm
        replace e₁ := e₁.trans (T.arc_end_apply_one j true)
        rw [hD]
        ext m
        fin_cases m <;> simp [e₀, e₁, TangleB.Curve.endBump_of_ge hη h0]
      · rw [hD]
        ext m
        fin_cases m <;>
          simp [TangleB.Curve.endBump_of_ge hη h0, TangleB.Curve.endBump_of_ge hη h1]
  set V := (T.shiftArcs D hDs hD0).toTangleB with hV
  have hVarc : ∀ i t, V.arc i t = TangleB.tripleOfEuclid (T.arc i t + D i t) := fun _ _ => rfl
  obtain ⟨S, hVS, hS, -, -⟩ := TangleB.exists_isReparam_hasStraightEnds V hη hη4 hz
    (x₀ := fun i => T.arc i 0 0) (x₁ := fun i => T.arc i 1 0)
    (fun i e he t ht => by
      have hr := hnear (show dist (t - e) 0 < δ by
        rw [Real.dist_0_eq_abs]
        linarith)
      rcases he with rfl | rfl
      · simpa using hr.1 i
      · simpa using hr.2 i)
    (fun i t ht => by
      simp [hVarc, hD, TangleB.tripleOfEuclid_apply, TangleB.Curve.endBump_of_le hη ht,
        TangleB.Curve.endBump_of_ge hη (show 2 * η ≤ 1 - t by linarith)])
    (fun i t ht => by
      simp [hVarc, hD, TangleB.tripleOfEuclid_apply,
        TangleB.Curve.endBump_of_le hη (show 1 - t ≤ η by linarith),
        TangleB.Curve.endBump_of_ge hη (show 2 * η ≤ t by linarith)])
  refine ⟨S, hVS.width_eq.symm, hVS.height_eq.symm, hS, hVS.orientedCarrier_eq.trans ?_⟩
  have hq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, V.arc i t = T.toTangleB.arc i t ∧
      deriv (V.arc i) t = deriv (T.toTangleB.arc i) t := by
    intro i t ht
    refine ⟨by rw [hVarc, hD0 i t ht, add_zero]; rfl, ?_⟩
    change deriv (fun s => TangleB.tripleOfEuclid ((T.shiftArcs D hDs hD0).arc i s)) t =
      deriv (fun s => TangleB.tripleOfEuclid (T.arc i s)) t
    rw [TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff i),
      TangleB.deriv_tripleOfEuclid_comp ((T.shiftArcs D hDs hD0).arc_contDiff i)]
    exact congrArg _ (T.deriv_shiftArcs_arc D hDs hD0 i ht)
  ext q
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨i, t, ht, k, hk, rfl⟩
    exact ⟨i, t, ht, k, hk, by rw [(hq i t ht).1, (hq i t ht).2]⟩
  · rintro ⟨i, t, ht, k, hk, rfl⟩
    exact ⟨i, t, ht, k, hk, by rw [(hq i t ht).1, (hq i t ht).2]⟩

/-- The velocity of an arc at an end on a face, for a tangle that is vertical near its end
points: it is vertical, and it points as the sign of the end point says. -/
theorem VerticalNearEnds.exists_pos_deriv_end {T : Tangle X} (hT : T.VerticalNearEnds)
    (j : Fin X.arcs) (b : Bool) :
    ∃ a : ℝ, 0 < a ∧ deriv (T.arc j) (if b then 1 else 0) =
      !₂[0, 0, Sum.elim (fun k => ((X.topSign k : ℤ) : ℝ))
        (fun k => ((X.bottomSign k : ℤ) : ℝ)) (X.ends (j, b)) * a] := by
  obtain ⟨ε, hε, hv⟩ := hT
  have hb : (if b then (1 : ℝ) else 0) ∈ Icc 0 ε ∪ Icc (1 - ε) 1 := by
    cases b <;> simp [hε.le]
  set d := deriv (T.arc j) (if b then 1 else 0) with hd
  have hd2 : d 2 ≠ 0 := by
    intro h0
    refine T.arc_deriv_ne_zero j (if b then 1 else 0) (by cases b <;> simp) ?_
    ext m
    fin_cases m
    · exact (hv j _ hb).1
    · exact (hv j _ hb).2
    · exact h0
  have hvec : d = !₂[0, 0, d 2] := by
    ext m
    fin_cases m
    · exact (hv j _ hb).1
    · exact (hv j _ hb).2
    · rfl
  rcases hk : X.ends (j, b) with k | k
  · have h := T.deriv_arc_apply_two_top j b hk
    have hs : X.topSign k = if b then 1 else -1 := by
      rw [TangleSkeleton.topSign, ← hk, Equiv.symm_apply_apply]
    rw [← hd] at h
    refine ⟨|d 2|, abs_pos.2 hd2, ?_⟩
    nth_rw 1 [hvec]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, one_mul, neg_mul] at h <;>
      simp only [Sum.elim_inl, hs, Bool.false_eq_true, if_false, if_true,
        Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul] <;>
      first
      | rw [abs_of_nonneg h]
      | rw [abs_of_nonpos (by linarith : d 2 ≤ 0), neg_neg]
  · have h := T.deriv_arc_apply_two_bottom j b hk
    have hs : X.bottomSign k = if b then -1 else 1 := by
      rw [TangleSkeleton.bottomSign, ← hk, Equiv.symm_apply_apply]
    rw [← hd] at h
    refine ⟨|d 2|, abs_pos.2 hd2, ?_⟩
    nth_rw 1 [hvec]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, one_mul, neg_mul] at h <;>
      simp only [Sum.elim_inr, hs, Bool.false_eq_true, if_false, if_true,
        Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul] <;>
      first
      | rw [abs_of_nonneg h]
      | rw [abs_of_nonpos (by linarith : d 2 ≤ 0), neg_neg]

/-- The oriented image on the bottom face of a tangle that is vertical near its end points: the
vertical directions at the bottom end points, upward at the sign `1`. -/
theorem VerticalNearEnds.mem_carrier_bottom_iff {T : Tangle X} (hT : T.VerticalNearEnds) (x : ℝ)
    (v : ℝ × ℝ × ℝ) : ((x, 0, 0), v) ∈ T.toTangleB.orientedCarrier ↔
      ∃ k, x = T.bottomX k ∧ ∃ c : ℝ, 0 < c ∧ v = (0, 0, (X.bottomSign k : ℤ) * c) := by
  rw [T.toTangleB.mem_orientedCarrier_face_iff (Or.inl rfl)]
  have hd : ∀ i (b : Bool) k, X.ends (i, b) = .inr k → ∃ a : ℝ, 0 < a ∧
      deriv (T.toTangleB.arc i) (if b then 1 else 0) =
        (0, 0, (X.bottomSign k : ℤ) * a) := by
    intro i b k hk
    obtain ⟨a, ha, e⟩ := hT.exists_pos_deriv_end i b
    refine ⟨a, ha, (TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff i) _).trans ?_⟩
    rw [e, hk, Sum.elim_inr, TangleB.tripleOfEuclid_vec]
  constructor
  · rintro ⟨i, t, ht, e, c, hc, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Bool, t = if b then 1 else 0 := by
      rcases ht with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    change TangleB.tripleOfEuclid (T.arc i _) = _ at e
    rw [T.arc_end] at e
    rcases hk : X.ends (i, b) with k | k <;> rw [hk] at e
    · simp [TangleB.tripleOfEuclid_apply, T.height_pos.ne'] at e
    · obtain ⟨a, ha, e'⟩ := hd i b k hk
      refine ⟨k, ?_, c * a, mul_pos hc ha, ?_⟩
      · simpa [TangleB.tripleOfEuclid_apply] using e.symm
      · rw [e']
        simp
        ring
  · rintro ⟨k, rfl, c, hc, rfl⟩
    have hk : X.ends ((X.ends.symm (.inr k)).1, (X.ends.symm (.inr k)).2) = .inr k := by simp
    obtain ⟨a, ha, e'⟩ := hd _ _ k hk
    refine ⟨(X.ends.symm (.inr k)).1, if (X.ends.symm (.inr k)).2 then 1 else 0, ?_, ?_,
      c / a, div_pos hc ha, ?_⟩
    · cases (X.ends.symm (.inr k)).2 <;> simp
    · change TangleB.tripleOfEuclid (T.arc _ _) = _
      rw [T.arc_end, hk, Sum.elim_inr, TangleB.tripleOfEuclid_vec]
    · rw [e']
      simp
      field_simp

/-- The oriented image on the top face of a tangle that is vertical near its end points: the
vertical directions at the top end points, upward at the sign `1`. -/
theorem VerticalNearEnds.mem_carrier_top_iff {T : Tangle X} (hT : T.VerticalNearEnds) (x : ℝ)
    (v : ℝ × ℝ × ℝ) : ((x, 0, T.height), v) ∈ T.toTangleB.orientedCarrier ↔
      ∃ k, x = T.topX k ∧ ∃ c : ℝ, 0 < c ∧ v = (0, 0, (X.topSign k : ℤ) * c) := by
  rw [T.toTangleB.mem_orientedCarrier_face_iff (Or.inr rfl)]
  have hd : ∀ i (b : Bool) k, X.ends (i, b) = .inl k → ∃ a : ℝ, 0 < a ∧
      deriv (T.toTangleB.arc i) (if b then 1 else 0) =
        (0, 0, (X.topSign k : ℤ) * a) := by
    intro i b k hk
    obtain ⟨a, ha, e⟩ := hT.exists_pos_deriv_end i b
    refine ⟨a, ha, (TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff i) _).trans ?_⟩
    rw [e, hk, Sum.elim_inl, TangleB.tripleOfEuclid_vec]
  constructor
  · rintro ⟨i, t, ht, e, c, hc, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Bool, t = if b then 1 else 0 := by
      rcases ht with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    change TangleB.tripleOfEuclid (T.arc i _) = _ at e
    rw [T.arc_end] at e
    rcases hk : X.ends (i, b) with k | k <;> rw [hk] at e
    · obtain ⟨a, ha, e'⟩ := hd i b k hk
      refine ⟨k, ?_, c * a, mul_pos hc ha, ?_⟩
      · simpa [TangleB.tripleOfEuclid_apply] using e.symm
      · rw [e']
        simp
        ring
    · simp [TangleB.tripleOfEuclid_apply, T.height_pos.ne] at e
  · rintro ⟨k, rfl, c, hc, rfl⟩
    have hk : X.ends ((X.ends.symm (.inl k)).1, (X.ends.symm (.inl k)).2) = .inl k := by simp
    obtain ⟨a, ha, e'⟩ := hd _ _ k hk
    refine ⟨(X.ends.symm (.inl k)).1, if (X.ends.symm (.inl k)).2 then 1 else 0, ?_, ?_,
      c / a, div_pos hc ha, ?_⟩
    · cases (X.ends.symm (.inl k)).2 <;> simp
    · change TangleB.tripleOfEuclid (T.arc _ _) = _
      rw [T.arc_end, hk, Sum.elim_inl, TangleB.tripleOfEuclid_vec]
    · rw [e']
      simp
      field_simp

end Tangle

namespace OrientedTangleHom

/-- Directions at the end points `1, 2, …` of a word of signs, as a statement about the pairs of
an abscissa and a vector. -/
theorem exists_getElem_iff_of_ofFn_eq {n : ℕ} {f : Fin n → ℤˣ} {l : List ℤˣ}
    (hl : List.ofFn f = l) {X : Fin n → ℝ} (hX : X = fun k => (k.val : ℝ) + 1) (x : ℝ)
    (v : ℝ × ℝ × ℝ) :
    (∃ k, x = X k ∧ ∃ c : ℝ, 0 < c ∧ v = (0, 0, (f k : ℤ) * c)) ↔
      ∃ k : ℕ, ∃ h : k < l.length, x = (k : ℝ) + 1 ∧
        ∃ c : ℝ, 0 < c ∧ v = (0, 0, ((l[k]'h : ℤˣ) : ℤ) * c) := by
  subst hl hX
  simp [Fin.exists_iff]

/-- The end points and signs of a face are determined by the directions of the oriented image
there. -/
theorem ofFn_eq_and_eq_of_forall_iff {n : ℕ} {f : Fin n → ℤˣ} {X : Fin n → ℝ}
    (hX : StrictMono X) {l : List ℤˣ}
    (h : ∀ x : ℝ, ∀ v : ℝ × ℝ × ℝ,
      (∃ k, x = X k ∧ ∃ c : ℝ, 0 < c ∧ v = (0, 0, (f k : ℤ) * c)) ↔
        ∃ k : ℕ, ∃ h : k < l.length, x = (k : ℝ) + 1 ∧
          ∃ c : ℝ, 0 < c ∧ v = (0, 0, ((l[k]'h : ℤˣ) : ℤ) * c)) :
    List.ofFn f = l ∧ X = fun k => (k.val : ℝ) + 1 := by
  set Y : Fin l.length → ℝ := fun k => (k.val : ℝ) + 1 with hY
  have hYm : StrictMono Y := fun a b hab => by
    simpa [hY] using hab
  have hr : range X = range Y := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨k, rfl⟩
      obtain ⟨m, hm, e, -⟩ :=
        (h (X k) (0, 0, (f k : ℤ) * 1)).1 ⟨k, rfl, 1, one_pos, rfl⟩
      exact ⟨⟨m, hm⟩, e.symm⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨k, e, -⟩ := (h (Y m) (0, 0, ((l[m.val]'m.2 : ℤˣ) : ℤ) * 1)).2
        ⟨m, m.2, rfl, 1, one_pos, rfl⟩
      exact ⟨k, e.symm⟩
  have hn : n = l.length := by
    have := congrArg Set.ncard hr
    rwa [Set.ncard_range_of_injective hX.injective, Set.ncard_range_of_injective hYm.injective,
      Nat.card_fin, Nat.card_fin] at this
  subst hn
  obtain rfl : X = Y := (hX.range_inj hYm).1 hr
  refine ⟨List.ext_getElem (List.length_ofFn) fun m hm hm' => ?_, rfl⟩
  rw [List.getElem_ofFn]
  obtain ⟨k, hk, e, c, hc, ev⟩ := (h (Y ⟨m, hm'⟩) (0, 0, (f ⟨m, hm'⟩ : ℤ) * 1)).1
    ⟨⟨m, hm'⟩, rfl, 1, one_pos, rfl⟩
  obtain rfl : m = k := by
    simpa [hY] using e
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ev
  rcases Int.units_eq_one_or (f ⟨m, hm'⟩) with h1 | h1 <;>
    rcases Int.units_eq_one_or (l[m]'hm') with h2 | h2 <;>
    simp [h1, h2] at h3 ⊢ <;> linarith

/-- Two tangles of one width, vertical near their end points, the lower one with the top and the
upper one with the bottom end points `1, 2, …` of one word of signs, have a stack with the outer
end points and signs, vertical near them. -/
theorem exists_isStack {s t u : List ℤˣ} {XF XG : TangleSkeleton} {WF : Tangle XF}
    {WG : Tangle XG} (hFb : List.ofFn XF.bottomSign = s) (hFt : List.ofFn XF.topSign = t)
    (hFbX : WF.bottomX = fun k => (k.val : ℝ) + 1) (hFtX : WF.topX = fun k => (k.val : ℝ) + 1)
    (vF : WF.VerticalNearEnds) (hGb : List.ofFn XG.bottomSign = t)
    (hGt : List.ofFn XG.topSign = u) (hGbX : WG.bottomX = fun k => (k.val : ℝ) + 1)
    (hGtX : WG.topX = fun k => (k.val : ℝ) + 1) (vG : WG.VerticalNearEnds)
    (hW : WG.width = WF.width) :
    ∃ (X : TangleSkeleton) (H : Tangle X), List.ofFn X.bottomSign = s ∧
      List.ofFn X.topSign = u ∧ H.bottomX = (fun k => (k.val : ℝ) + 1) ∧
        H.topX = (fun k => (k.val : ℝ) + 1) ∧ H.VerticalNearEnds ∧ WG.IsStack WF H := by
  obtain ⟨SF, wF, hF, sF, cF⟩ := vF.exists_straightEnds
  obtain ⟨SG, wG, hG, sG, cG⟩ := vG.exists_straightEnds
  have hmid : ∀ x v, ((x, 0, 0), v) ∈ SG.orientedCarrier ↔
      ((x, 0, SF.height), v) ∈ SF.orientedCarrier := fun x v => by
    rw [cG, cF, hF, vG.mem_carrier_bottom_iff, vF.mem_carrier_top_iff]
    exact (exists_getElem_iff_of_ofFn_eq hGb hGbX x v).trans
      (exists_getElem_iff_of_ofFn_eq hFt hFtX x v).symm
  obtain ⟨m, n, T, hT, -, hTw, hTh, -, hTc⟩ :=
    TangleB.exists_isProduct_of_hasStraightEnds (wG.trans (hW.trans wF.symm)) hmid sG sF
  have hbot : ∀ x v, ((x, 0, 0), v) ∈ T.orientedCarrier ↔ ∃ k : ℕ, ∃ h : k < s.length,
      x = (k : ℝ) + 1 ∧ ∃ c : ℝ, 0 < c ∧ v = (0, 0, ((s[k]'h : ℤˣ) : ℤ) * c) := fun x v => by
    rw [← exists_getElem_iff_of_ofFn_eq hFb hFbX x v]
    refine Iff.trans ?_ (vF.mem_carrier_bottom_iff x v)
    rw [hTc, mem_union, TangleB.mem_image_add_iff, cF]
    refine or_iff_left_of_imp fun h => ?_
    have hp := SF.height_pos
    rcases h with ⟨i, r, hr, c, -, e⟩ | ⟨j, r, c, -, e⟩
    · have := (SG.arc_snd_snd_mem_Icc i hr).1
      have e2 := congrArg (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => p.1.2.2) e
      simp at e2
      linarith
    · have := (SG.circle_snd_snd_mem_Ioo j r).1
      have e2 := congrArg (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => p.1.2.2) e
      simp at e2
      linarith
  have htop : ∀ x v, ((x, 0, T.height), v) ∈ T.orientedCarrier ↔ ∃ k : ℕ, ∃ h : k < u.length,
      x = (k : ℝ) + 1 ∧ ∃ c : ℝ, 0 < c ∧ v = (0, 0, ((u[k]'h : ℤˣ) : ℤ) * c) := fun x v => by
    rw [← exists_getElem_iff_of_ofFn_eq hGt hGtX x v]
    refine Iff.trans ?_ (vG.mem_carrier_top_iff x v)
    rw [hTc, mem_union, TangleB.mem_image_add_iff, cG, hTh, hG]
    have e0 : ((x, 0, WG.height + SF.height) : ℝ × ℝ × ℝ) - (0, 0, SF.height) =
        (x, 0, WG.height) := by simp
    rw [e0]
    refine or_iff_right_of_imp fun h => ?_
    have hp := WG.height_pos
    rcases h with ⟨i, r, hr, c, -, e⟩ | ⟨j, r, c, -, e⟩
    · have := (SF.arc_snd_snd_mem_Icc i hr).2
      have e2 := congrArg (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => p.1.2.2) e
      simp at e2
      linarith
    · have := (SF.circle_snd_snd_mem_Ioo j r).2
      have e2 := congrArg (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => p.1.2.2) e
      simp at e2
      linarith
  have hvert : T.HasVerticalEnds := hT.hasVerticalEnds fun i => by
    have key : ∀ r : ℝ, r = 0 ∨ r = 1 →
        (deriv (T.arc i) r).1 = 0 ∧ (deriv (T.arc i) r).2.1 = 0 := by
      intro r hr
      have hm := T.mem_orientedCarrier_arc i (t := r)
        (by rcases hr with rfl | rfl <;> simp) one_pos
      rw [one_smul] at hm
      have hE : T.arc i r ∈ TangleB.endLines T.width T.height := by
        rcases hr with rfl | rfl
        · exact T.arc_zero_mem i
        · exact T.arc_one_mem i
      obtain ⟨-, -, hy, hz⟩ := hE
      rcases hz with hz | hz
      · rw [show T.arc i r = ((T.arc i r).1, 0, 0) from Prod.ext rfl (Prod.ext hy hz)] at hm
        obtain ⟨k, hk, -, c, -, e⟩ := (hbot _ _).1 hm
        rw [e]
        exact ⟨rfl, rfl⟩
      · rw [show T.arc i r = ((T.arc i r).1, 0, T.height) from Prod.ext rfl (Prod.ext hy hz)]
          at hm
        obtain ⟨k, hk, -, c, -, e⟩ := (htop _ _).1 hm
        rw [e]
        exact ⟨rfl, rfl⟩
    exact ⟨key 0 (Or.inl rfl), key 1 (Or.inr rfl)⟩
  set H := T.toSkeletonTangle with hH
  have hHc : H.toTangleB.orientedCarrier = T.orientedCarrier := by
    have ea : ∀ i, H.toTangleB.arc i = T.arc i := fun i =>
      funext (T.toTangleB_toSkeletonTangle_arc i)
    have ec : ∀ j, H.toTangleB.circle j = T.circle j := fun j =>
      funext (T.toTangleB_toSkeletonTangle_circle j)
    unfold TangleB.orientedCarrier
    simp only [ea, ec]
    rfl
  have vH : H.VerticalNearEnds := by
    choose ε hε hv using hvert
    obtain ⟨ε₀, hε₀, hle⟩ : ∃ ε₀ > 0, ∀ i, ε₀ ≤ ε i :=
      ⟨(insert (1 : ℝ) (Finset.univ.image ε)).min' (Finset.insert_nonempty _ _),
        by simp [Finset.lt_min'_iff, hε],
        fun i => Finset.min'_le _ _ (by simp)⟩
    refine ⟨ε₀, hε₀, fun i r hr => ?_⟩
    have hr' : r ∈ Icc 0 (ε i) ∪ Icc (1 - ε i) 1 := by
      rcases hr with hr | hr
      · exact Or.inl ⟨hr.1, hr.2.trans (hle i)⟩
      · exact Or.inr ⟨by linarith [hr.1, hle i], hr.2⟩
    have e : deriv (H.arc i) r = TangleB.tripleOfEuclid.symm (deriv (T.arc i) r) :=
      TangleB.deriv_tripleOfEuclid_symm_comp (T.arc_contDiff i) r
    rw [e, show deriv (T.arc i) r = (0, 0, (deriv (T.arc i) r).2.2) from
      Prod.ext (hv i r hr').1 (Prod.ext (hv i r hr').2 rfl)]
    constructor <;> simp [← TangleB.tripleOfEuclid_vec]
  obtain ⟨hHb, hHbX⟩ := ofFn_eq_and_eq_of_forall_iff H.bottomX_strictMono (f := _)
    (l := s) fun x v => by
      rw [← vH.mem_carrier_bottom_iff x v, hHc]
      exact hbot x v
  obtain ⟨hHt, hHtX⟩ := ofFn_eq_and_eq_of_forall_iff H.topX_strictMono (f := _)
    (l := u) fun x v => by
      rw [← vH.mem_carrier_top_iff x v, hHc]
      exact htop x v
  have hw : WF.width = H.width := (hTw.trans wF).symm
  refine ⟨_, H, hHb, hHt, hHbX, hHtX, vH, hW.trans hw, hw, ?_, ?_⟩
  · change T.height = _
    rw [hTh, hG, hF]
  ext q
  have htr : (fun q => (q.1 + !₂[0, 0, WF.height], q.2)) '' WG.orientedImage =
      {q | (q.1 - !₂[0, 0, WF.height], q.2) ∈ WG.orientedImage} := by
    ext q
    exact ⟨by rintro ⟨r, hr, rfl⟩; simpa using hr, fun h => ⟨_, h, by simp⟩⟩
  rw [mem_union, htr, mem_ofPred_eq, H.mem_orientedImage_iff, WF.mem_orientedImage_iff,
    WG.mem_orientedImage_iff, hHc, hTc, mem_union, TangleB.mem_image_add_iff, cF, cG, hF,
    map_sub, TangleB.tripleOfEuclid_vec]
  tauto

/-- Every two composable morphisms of oriented tangles have a composite. -/
theorem exists_isComp {s t u : OrientedTangleObj} (f : OrientedTangleHom s t)
    (g : OrientedTangleHom t u) : ∃ h, IsComp f g h := by
  induction f using Quot.ind with
  | mk F =>
  induction g using Quot.ind with
  | mk G =>
  obtain ⟨⟨XF, TF⟩, hFb, hFt, hFbX, hFtX, hFv⟩ := F
  obtain ⟨⟨XG, TG⟩, hGb, hGt, hGbX, hGtX, hGv⟩ := G
  have hself : ∀ {X : TangleSkeleton} {T : Tangle X}, T.VerticalNearEnds →
      T.VerticalEquivalent T := fun {X T} hT =>
    ⟨_root_.id, _root_.id, contDiff_id, fun x => by simp, contDiff_id, fun x => by simp, T,
      fun p => (Tangle.vec_apply_eq _).symm, fun _ => T, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, hT⟩, fun i => (T.circ_contDiff i).comp contDiff_snd,
      fun j => (T.arc_contDiff j).comp contDiff_snd⟩
  obtain ⟨X, H, hHb, hHt, hHbX, hHtX, vH, hH⟩ := exists_isStack
    (WF := TF.widen _ (le_max_left TF.width TG.width))
    (WG := TG.widen _ (le_max_right TF.width TG.width))
    hFb hFt hFbX hFtX hFv hGb hGt hGbX hGtX hGv rfl
  exact ⟨Quot.mk _ ⟨⟨X, H⟩, hHb, hHt, hHbX, hHtX, vH⟩,
    ⟨⟨XF, TF.widen _ (le_max_left TF.width TG.width)⟩, hFb, hFt, hFbX, hFtX, hFv⟩,
    ⟨⟨XG, TG.widen _ (le_max_right TF.width TG.width)⟩, hGb, hGt, hGbX, hGtX, hGv⟩, _,
    Quot.sound ⟨TF, rfl, hself hFv⟩, Quot.sound ⟨TG, rfl, hself hGv⟩, rfl, hH⟩

end OrientedTangleHom
