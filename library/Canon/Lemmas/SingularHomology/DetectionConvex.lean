import Canon.Lemmas.SingularHomology.DetectionTransport

/-!
# Local homology of convex sets in a normed space and in a half space

Geometry for the detection theorem for top-degree homology of manifolds with boundary (Hatcher,
Lemma 3.27, with coefficients): the homology of a real normed space `E` relative to the
complement of a compact convex set, and the complement of such a set in a closed half space
`{p | 0 ≤ ℓ p}` of `E`.

## Main results

* `StarConvex.contractibleSpace_halfSpace_diff`: the complement in a closed half space of a
  bounded set which is star-shaped about a point of the bounding hyperplane is contractible.
* `AlgebraicTopology.relativeHomology.isIso_map_sdiff_of_starLike`: if `S` and the complement of
  `C` in `S` are preserved by the radial pushes away from a point `a` of the bounded set `C`, then
  `H_i(S, S ∖ C; R) → H_i(S, S ∖ a; R)` is an isomorphism.
-/

open CategoryTheory Limits Set

/-- **A half space minus a bounded star-shaped set at a boundary point is contractible.**  Let `ℓ`
be a continuous linear functional of norm at most one on a real normed space, with `ℓ e = 1` for
some vector `e`, and let `K` be a bounded set which is star-shaped about a point `p ∈ K` of the
hyperplane `ℓ = 0`.  Then the complement of `K` in the closed half space `0 ≤ ℓ` is contractible:
the radial push away from `p` preserves the half space and the complement of `K`, and moves the
complement far from `p`; from there the straight segments to a far point `p + s • e` miss `K`. -/
theorem StarConvex.contractibleSpace_halfSpace_diff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) (hℓ : ∀ v, |ℓ v| ≤ ‖v‖) {e : E} (he : ℓ e = 1)
    {K : Set E} {p : E} (hK : StarConvex ℝ p K) (hpK : p ∈ K) (hp : ℓ p = 0) {r : ℝ}
    (hKr : K ⊆ Metric.ball p r) :
    ContractibleSpace ↥{y : E | 0 ≤ ℓ y ∧ y ∉ K} := by
  have hr : 0 < r := by
    have h := hKr hpK
    rwa [Metric.mem_ball, dist_self] at h
  have he1 : 1 ≤ ‖e‖ := by
    have h := hℓ e
    rwa [he, abs_one] at h
  set ρ : ℝ := 2 * r + 2 * r * ‖e‖ with hρ
  have hρ0 : 0 < ρ := by positivity
  set q : E := p + (2 * r) • e with hq
  -- the radial push away from `p` preserves the set
  have hrad : ∀ y : E, 0 ≤ ℓ y → y ∉ K → ∀ c : ℝ, 1 ≤ c →
      p + c • (y - p) ∈ {y : E | 0 ≤ ℓ y ∧ y ∉ K} := by
    intro y hy hyK c hc
    have hc0 : 0 < c := lt_of_lt_of_le one_pos hc
    refine ⟨?_, fun hmem => hyK ?_⟩
    · simp only [map_add, map_smul, map_sub, hp, smul_eq_mul, sub_zero, zero_add]
      positivity
    · have h := hK hmem (a := 1 - c⁻¹) (b := c⁻¹) (sub_nonneg.2 (inv_le_one_of_one_le₀ hc))
        (inv_nonneg.2 hc0.le) (by ring)
      have h2 : (1 - c⁻¹) • p + c⁻¹ • (p + c • (y - p)) = y := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul, sub_smul, one_smul]
        abel
      rwa [h2] at h
  -- the segments from far points to `q` stay in the set
  have hseg : ∀ z : E, 0 ≤ ℓ z → ρ ≤ ‖z - p‖ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) • z + t • q ∈ {y : E | 0 ≤ ℓ y ∧ y ∉ K} := by
    intro z hz hzρ t ht0 ht1
    have hℓw : ℓ ((1 - t) • z + t • q) = (1 - t) * ℓ z + t * (2 * r) := by
      simp only [hq, map_add, map_smul, hp, he, smul_eq_mul]
      ring
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
    refine ⟨?_, fun hmem => ?_⟩
    · rw [hℓw]
      positivity
    · have hd : ‖(1 - t) • z + t • q - p‖ < r := by
        have h := hKr hmem
        rwa [Metric.mem_ball, dist_eq_norm] at h
      have hℓ' : ℓ ((1 - t) • z + t • q - p) = (1 - t) * ℓ z + t * (2 * r) := by
        rw [map_sub, hℓw, hp, sub_zero]
      have h2 : t * (2 * r) < r := by
        have h3 := (le_abs_self _).trans (hℓ ((1 - t) • z + t • q - p))
        rw [hℓ'] at h3
        nlinarith [mul_nonneg h1t hz]
      have ht : t < 1 / 2 := by nlinarith
      have hdecomp : (1 - t) • (z - p) = ((1 - t) • z + t • q - p) - (t * (2 * r)) • e := by
        rw [hq]
        module
      have h4 : (1 - t) * ‖z - p‖ ≤ ‖(1 - t) • z + t • q - p‖ + t * (2 * r) * ‖e‖ := by
        have h5 := norm_sub_le ((1 - t) • z + t • q - p) ((t * (2 * r)) • e)
        rw [← hdecomp, norm_smul, norm_smul, Real.norm_of_nonneg h1t,
          Real.norm_of_nonneg (by positivity)] at h5
        exact h5
      have h6 : t * (2 * r) * ‖e‖ ≤ r * ‖e‖ :=
        mul_le_mul_of_nonneg_right h2.le (norm_nonneg e)
      have h7 : (1 / 2) * ρ < (1 - t) * ‖z - p‖ := by
        have h8 : (1 / 2) * ρ < (1 - t) * ρ := mul_lt_mul_of_pos_right (by linarith) hρ0
        exact h8.trans_le (mul_le_mul_of_nonneg_left hzρ h1t)
      have h9 : (1 / 2) * ρ = r + r * ‖e‖ := by rw [hρ]; ring
      linarith
  have hne : ∀ y : ↥{y : E | 0 ≤ ℓ y ∧ y ∉ K}, 0 < ‖(y : E) - p‖ := fun y =>
    norm_pos_iff.2 (sub_ne_zero.2 fun h => y.2.2 (h ▸ hpK))
  -- the stretching factor
  let μ : ↥{y : E | 0 ≤ ℓ y ∧ y ∉ K} → ℝ := fun y => max 1 (ρ / ‖(y : E) - p‖)
  have hμc : Continuous μ :=
    continuous_const.max (continuous_const.div
      ((continuous_subtype_val.sub continuous_const).norm) fun y => (hne y).ne')
  have hμ1 : ∀ y, 1 ≤ μ y := fun y => le_max_left _ _
  have hμρ : ∀ y, ρ ≤ ‖p + μ y • ((y : E) - p) - p‖ := by
    intro y
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hμ1 y))]
    have h := le_max_right 1 (ρ / ‖(y : E) - p‖)
    calc ρ = ρ / ‖(y : E) - p‖ * ‖(y : E) - p‖ := by
          rw [div_mul_cancel₀ _ (hne y).ne']
      _ ≤ μ y * ‖(y : E) - p‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
  let f₁ : C(↥{y : E | 0 ≤ ℓ y ∧ y ∉ K}, ↥{y : E | 0 ≤ ℓ y ∧ y ∉ K}) :=
    ⟨fun y => ⟨p + μ y • ((y : E) - p), hrad y y.2.1 y.2.2 _ (hμ1 y)⟩,
      (continuous_const.add (hμc.smul (continuous_subtype_val.sub continuous_const))).subtype_mk _⟩
  have hq' : q ∈ {y : E | 0 ≤ ℓ y ∧ y ∉ K} := by
    have h := hseg (p + ρ • e) (by simp only [map_add, map_smul, hp, he, smul_eq_mul]; linarith)
      (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith) 1 zero_le_one le_rfl
    simpa using h
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id ↥{y : E | 0 ≤ ℓ y ∧ y ∉ K}) f₁ :=
    { toFun := fun x => ⟨p + (1 + (x.1 : ℝ) * (μ x.2 - 1)) • ((x.2 : E) - p),
        hrad x.2 x.2.2.1 x.2.2.2 _ (by nlinarith [x.1.2.1, hμ1 x.2])⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_ ?_)) _
        · exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
            ((hμc.comp continuous_snd).sub continuous_const))
        · exact (continuous_subtype_val.comp continuous_snd).sub continuous_const
      map_zero_left := fun y => Subtype.ext (by simp)
      map_one_left := fun y => Subtype.ext (by simp [f₁]) }
  let H₂ : ContinuousMap.Homotopy f₁
      (ContinuousMap.const _ (⟨q, hq'⟩ : ↥{y : E | 0 ≤ ℓ y ∧ y ∉ K})) :=
    { toFun := fun x => ⟨(1 - (x.1 : ℝ)) • (f₁ x.2 : E) + (x.1 : ℝ) • q,
        hseg _ (f₁ x.2).2.1 (hμρ x.2) _ x.1.2.1 x.1.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk
          (Continuous.add (Continuous.smul ?_ ?_) (Continuous.smul ?_ ?_)) _
        · exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
        · exact continuous_subtype_val.comp (f₁.continuous.comp continuous_snd)
        · exact continuous_subtype_val.comp continuous_fst
        · exact continuous_const
      map_zero_left := fun y => Subtype.ext (by simp)
      map_one_left := fun y => Subtype.ext (by simp) }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨⟨q, hq'⟩, ⟨H₁.trans H₂⟩⟩

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Radial push to infinity.**  Let `C` be a bounded subset of a real normed space, `a` a point
of `C`, and `S` a set such that the radial pushes `p ↦ a + t • (p - a)`, `t ≥ 1`, preserve
`S ∖ {a}` and `S ∖ C`.  Then the inclusion of pairs `(S, S ∖ C) → (S, S ∖ {a})` induces
isomorphisms on relative homology: pushing the points of `S ∖ {a}` radially out of a ball which
contains `C` is a homotopy inverse of the inclusion `S ∖ C → S ∖ {a}`. -/
theorem relativeHomology.isIso_map_sdiff_of_starLike {S C : Set E} {a : E} (haC : a ∈ C)
    (hCb : Bornology.IsBounded C)
    (hS : ∀ p ∈ S, p ≠ a → ∀ t : ℝ, 1 ≤ t → a + t • (p - a) ∈ S)
    (hC : ∀ p ∈ S, p ∉ C → ∀ t : ℝ, 1 ≤ t → a + t • (p - a) ∉ C)
    (hB : MapsTo (ContinuousMap.id E) (S \ C) (S \ {a})) (i : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id E) (sdiff_subset : S \ C ⊆ S)
      (sdiff_subset : S \ {a} ⊆ S) (mapsTo_id S) hB i) := by
  obtain ⟨ρ, hρ⟩ := hCb.subset_ball a
  have hρ0 : 0 < ρ := by
    have h := hρ haC
    rwa [Metric.mem_ball, dist_self] at h
  have hne : ∀ p : ↥(S \ {a}), 0 < ‖(p : E) - a‖ := fun p =>
    norm_pos_iff.2 (sub_ne_zero.2 p.2.2)
  -- the stretching factor
  let μ : ↥(S \ {a}) → ℝ := fun p => max 1 (ρ / ‖(p : E) - a‖)
  have hμc : Continuous μ :=
    continuous_const.max (continuous_const.div
      ((continuous_subtype_val.sub continuous_const).norm) fun p => (hne p).ne')
  have hμ1 : ∀ p, 1 ≤ μ p := fun p => le_max_left _ _
  have hpush : ∀ p : ↥(S \ {a}), ∀ c : ℝ, 1 ≤ c → a + c • ((p : E) - a) ∈ S \ {a} := by
    intro p c hc
    refine ⟨hS p p.2.1 p.2.2 c hc, fun h => ?_⟩
    have h0 : c • ((p : E) - a) = 0 := by simpa using h
    rcases smul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact p.2.2 (sub_eq_zero.1 h1)
  have hpush' : ∀ p : ↥(S \ C), ∀ c : ℝ, 1 ≤ c → a + c • ((p : E) - a) ∈ S \ C := fun p c hc =>
    ⟨hS p p.2.1 (fun h => p.2.2 (h ▸ haC)) c hc, hC p p.2.1 p.2.2 c hc⟩
  have hfar : ∀ p : ↥(S \ {a}), a + μ p • ((p : E) - a) ∈ S \ C := by
    intro p
    refine ⟨(hpush p _ (hμ1 p)).1, fun h => ?_⟩
    have h1 := hρ h
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans (hμ1 p))] at h1
    have h2 : ρ ≤ μ p * ‖(p : E) - a‖ :=
      calc ρ = ρ / ‖(p : E) - a‖ * ‖(p : E) - a‖ := by rw [div_mul_cancel₀ _ (hne p).ne']
        _ ≤ μ p * ‖(p : E) - a‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    linarith
  let incl : C(↥(S \ C), ↥(S \ {a})) := restrictPair (ContinuousMap.id E) hB
  let f : C(↥(S \ {a}), ↥(S \ C)) :=
    ⟨fun p => ⟨a + μ p • ((p : E) - a), hfar p⟩,
      (continuous_const.add (hμc.smul (continuous_subtype_val.sub continuous_const))).subtype_mk _⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id ↥(S \ {a})) (incl.comp f) :=
    { toFun := fun x => ⟨a + (1 + (x.1 : ℝ) * (μ x.2 - 1)) • ((x.2 : E) - a),
        hpush x.2 _ (by nlinarith [x.1.2.1, hμ1 x.2])⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_ ?_)) _
        · exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
            ((hμc.comp continuous_snd).sub continuous_const))
        · exact (continuous_subtype_val.comp continuous_snd).sub continuous_const
      map_zero_left := fun p => Subtype.ext (by simp)
      map_one_left := fun p => Subtype.ext (by
        change a + (1 + ((1 : unitInterval) : ℝ) * (μ p - 1)) • ((p : E) - a) =
          a + μ p • ((p : E) - a)
        rw [Set.Icc.coe_one, one_mul, add_sub_cancel]) }
  let H₂ : ContinuousMap.Homotopy (ContinuousMap.id ↥(S \ C)) (f.comp incl) :=
    { toFun := fun x => ⟨a + (1 + (x.1 : ℝ) * (μ (incl x.2) - 1)) • ((x.2 : E) - a),
        hpush' x.2 _ (by nlinarith [x.1.2.1, hμ1 (incl x.2)])⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_ ?_)) _
        · exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
            ((hμc.comp (incl.continuous.comp continuous_snd)).sub continuous_const))
        · exact (continuous_subtype_val.comp continuous_snd).sub continuous_const
      map_zero_left := fun p => Subtype.ext (by simp)
      map_one_left := fun p => Subtype.ext (by
        change a + (1 + ((1 : unitInterval) : ℝ) * (μ (incl p) - 1)) • ((p : E) - a) =
          a + μ (incl p) • ((p : E) - a)
        rw [Set.Icc.coe_one, one_mul, add_sub_cancel]) }
  exact relativeHomology.isIso_map_of_quasiIso R (ContinuousMap.id E) _ _ (mapsTo_id S) hB
    (quasiIso_singularChainMap_restrictPair_id_self R _)
    (quasiIso_singularChainMap_of_homotopyEquiv R _
      { toFun := incl
        invFun := f
        left_inv := ⟨H₂.symm⟩
        right_inv := ⟨H₁.symm⟩ } (fun _ => rfl)) i

end AlgebraicTopology
