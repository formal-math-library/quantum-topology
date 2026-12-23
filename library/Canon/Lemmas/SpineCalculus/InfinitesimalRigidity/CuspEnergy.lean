/-
Equivariant maps of finite energy on a space with cusps.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspCocycle
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.WeightedAverage
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Equivariant maps of finite energy

For a cocycle whose lower left entry vanishes at one translation of each cusp, the models of the
cusps, weighted by cut-offs above lowered horoballs, average to an equivariant map that equals
the model high in each cusp.  Its density is bounded and its energy is finite, because what lies
high in the cusps has finite volume modulo the group.

## Main results

* `SpineCalculus.InfinitesimalRigidity.exists_isEquivariant_energy_ne_top`
-/

noncomputable section

open MeasureTheory Set Filter Metric Topology
open scoped MatrixGroups ENNReal

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The weight of a cusp: a cut-off over a disc above a height, read in the coordinate. -/
def cuspWeight (H : SL(2, ℂ)) (b : ℝ) (ψ : ContDiffBump (0 : ℂ)) (y : ℂ × ℝ) : ℝ :=
  ψ (coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y).1 * Real.smoothTransition
    ((coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y).2 / b - 1)

/-- The weight is smooth on the half-space. -/
theorem contDiffOn_cuspWeight (H : SL(2, ℂ)) (b : ℝ) (ψ : ContDiffBump (0 : ℂ)) :
    ContDiffOn ℝ 2 (cuspWeight H b ψ) {y | 0 < y.2} := fun y hy => by
  have h := contDiffAt_coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) hy
  exact ((ψ.contDiff.contDiffAt.comp y h.fst).mul (Real.smoothTransition.contDiff.contDiffAt.comp y
    ((h.snd.div_const b).sub contDiffAt_const))).contDiffWithinAt

/-- The weight is non-negative. -/
theorem cuspWeight_nonneg (H : SL(2, ℂ)) (b : ℝ) (ψ : ContDiffBump (0 : ℂ)) (y : ℂ × ℝ) :
    0 ≤ cuspWeight H b ψ y :=
  mul_nonneg ψ.nonneg (Real.smoothTransition.nonneg _)

/-- Where the weight does not vanish, the point lies over the disc above the height. -/
theorem of_cuspWeight_ne_zero {H : SL(2, ℂ)} {b : ℝ} (hb : 0 < b) {ψ : ContDiffBump (0 : ℂ)}
    {p : UpperHalfSpace} (h : cuspWeight H b ψ (coords p) ≠ 0) :
    ‖((moebius H)⁻¹ p).z‖ < ψ.rOut ∧ b < ((moebius H)⁻¹ p).t := by
  rw [cuspWeight, coordinateMap_coords, mul_ne_zero_iff] at h
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact h.1 (ψ.zero_of_le_dist (by simpa using not_lt.1 hle))
  · by_contra hle
    exact h.2 (Real.smoothTransition.zero_of_nonpos
      (by rw [sub_nonpos, div_le_one hb]; exact not_lt.1 hle))

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {F : Set UpperHalfSpace}
  {L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {c : Γ → Fin 3 → ℂ}
  {ι : Type*} {H : ι → SL(2, ℂ)} {ht : ι → ℝ}

/-- The heights of the translates of a point in a cusp are bounded. -/
theorem IsCuspSystem.exists_t_le (h : IsCuspSystem Γ H ht) (i : ι) (p : UpperHalfSpace) :
    ∃ B, ∀ γ : Γ, ((moebius (H i))⁻¹ (γ • p)).t ≤ B := by
  by_cases hex : ∃ γ : Γ, ht i < ((moebius (H i))⁻¹ (γ • p)).t
  · obtain ⟨γ₀, h₀⟩ := hex
    refine ⟨((moebius (H i))⁻¹ (γ₀ • p)).t, fun γ => ?_⟩
    rcases le_or_gt ((moebius (H i))⁻¹ (γ • p)).t (ht i) with hle | hlt
    · exact hle.trans h₀.le
    · set q := (moebius (H i))⁻¹ (γ₀ • p)
      have hq : ((γ * γ₀⁻¹ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (moebius (H i) q) = γ • p := by
        show (γ * γ₀⁻¹) • ((moebius (H i)) ((moebius (H i)).symm (γ₀ • p))) = _
        rw [IsometryEquiv.apply_symm_apply, mul_smul, inv_smul_smul]
      obtain ⟨-, l, hl⟩ := h.eq_of_mem i i _ (γ * γ₀⁻¹).2 q h₀ (by rw [hq]; exact hlt)
      rw [hl, cuspTranslation_apply] at hq
      rw [← hq]
      refine le_of_eq ?_
      show ((moebius (H i)).symm (moebius (H i) (translation l q))).t = _
      rw [IsometryEquiv.symm_apply_apply, translation_apply_t]
  · simp only [not_exists, not_lt] at hex
    exact ⟨ht i, hex⟩

/-- Near a point only finitely many translates of the part of a cusp over a disc above a positive
height occur. -/
theorem IsCuspSystem.exists_finite_smul (h : IsCuspSystem Γ H ht) (hF : IsUnfolding Γ F) (i : ι)
    (R : ℝ) {b : ℝ} (hb : 0 < b) (p : UpperHalfSpace) :
    ∃ S : Set Γ, S.Finite ∧ ∀ q ∈ ball p 1, ∀ γ : Γ, ‖((moebius (H i))⁻¹ (γ⁻¹ • q)).z‖ ≤ R →
      b ≤ ((moebius (H i))⁻¹ (γ⁻¹ • q)).t → γ ∈ S := by
  obtain ⟨B, hB⟩ := h.exists_t_le i p
  set C := moebius (H i) '' {q | q.z ∈ closedBall (0 : ℂ) R ∧ b ≤ q.t ∧ q.t ≤ B * Real.exp 1} ∪
    closedBall p 1
  have hC : IsCompact C := ((isCompact_slab (isCompact_closedBall _ _) hb).image
    (moebius (H i)).continuous).union (isCompact_closedBall _ _)
  refine ⟨_, hF.finite_of_isCompact hC, fun q hq γ hz hbt => ⟨γ⁻¹ • q, Or.inl ?_, Or.inr ?_⟩⟩
  · refine ⟨(moebius (H i))⁻¹ (γ⁻¹ • q), ⟨mem_closedBall_zero_iff.2 hz, hbt, ?_⟩,
      IsometryEquiv.apply_symm_apply _ _⟩
    refine (t_le_mul_exp_dist _ ((moebius (H i))⁻¹ (γ⁻¹ • p))).trans
      (mul_le_mul (hB _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        ((UpperHalfSpace.t_pos _).le.trans (hB 1)))
    rw [((moebius (H i))⁻¹).dist_eq]
    exact ((γ⁻¹ : Γ).1.dist_eq q p).trans_le (mem_ball.1 hq).le
  · rw [smul_inv_smul]
    exact ball_subset_closedBall hq

/-- Above a raised height only the translations move lowered horoballs there. -/
theorem IsCuspSystem.exists_raise (h : IsCuspSystem Γ H ht) {a : ℝ} (ha : 0 < a) :
    ∃ T : ι → ℝ, (∀ i, ht i ≤ T i) ∧ ∀ i j (γ : Γ) (p : UpperHalfSpace), a * ht j < p.t →
      T i < ((moebius (H i))⁻¹ (γ • moebius (H j) p)).t →
      i = j ∧ ∃ l, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) = cuspTranslation (H j) l := by
  set r := dist (UpperHalfSpace.mk 0 (1 / a) (by positivity)) (UpperHalfSpace.mk 0 1 one_pos)
  refine ⟨fun i => ht i * Real.exp r,
    fun i => le_mul_of_one_le_right (h.pos i).le (Real.one_le_exp dist_nonneg),
    fun i j γ p hp hi => ?_⟩
  let p' := UpperHalfSpace.mk p.z (p.t / a) (div_pos p.t_pos ha)
  have hd : dist p' p = r := by
    refine Real.cosh_injOn dist_nonneg dist_nonneg ?_
    rw [cosh_dist, cosh_dist]
    have := p.t_pos.ne'
    show 1 + (Complex.normSq (p.z - p.z) + (p.t / a - p.t) ^ 2) / (2 * (p.t / a) * p.t) =
      1 + (Complex.normSq (0 - 0) + (1 / a - 1) ^ 2) / (2 * (1 / a) * 1)
    simp only [sub_self, map_zero, zero_add]
    field_simp
  have hp' : ht j < p'.t := (lt_div_iff₀ ha).2 (by linarith [mul_comm a (ht j)])
  have := lt_t_of_dist_le (h.pos i) (p := (moebius (H i))⁻¹ (γ • moebius (H j) p'))
    (le_of_eq (((moebius (H i))⁻¹).dist_eq _ _ |>.trans (γ.1.dist_eq _ _) |>.trans
      ((moebius (H j)).dist_eq _ _) |>.trans hd)) hi
  obtain ⟨rfl, hl⟩ := h.eq_of_mem j i γ γ.2 p' hp' this
  exact ⟨rfl, hl⟩

/-- A region over a bounded set above a positive height has finite volume. -/
theorem volume_image_setOf_lt_t_ne_top (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (R : ℝ) {b : ℝ}
    (hb : 0 < b) :
    volume (g '' {p | p.z ∈ closedBall (0 : ℂ) R ∧ b < p.t}) ≠ ⊤ := by
  rw [show g '' {p | p.z ∈ closedBall (0 : ℂ) R ∧ b < p.t} =
      (g⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ⁻¹' {p | p.z ∈ closedBall (0 : ℂ) R ∧ b < p.t} from
        g.toEquiv.image_eq_preimage_symm _,
    (measurePreserving_isometryEquiv g⁻¹).measure_preimage
      (measurableSet_setOf_z_mem_and_lt_t measurableSet_closedBall b).nullMeasurableSet,
    volume_setOf_z_mem_and_lt_t measurableSet_closedBall hb]
  exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne ENNReal.ofReal_ne_top

/-- **The cusp input of rigidity**: a cocycle whose lower left entry in the coordinate of each
cusp vanishes at one non-trivial translation has an equivariant map of finite energy. -/
theorem exists_isEquivariant_energy_ne_top [Finite ι] [Nonempty ι] (hL : IsLift L)
    (hF : IsUnfolding Γ F) (hcusp : IsCuspSystem Γ H ht)
    (hc : ∀ g k, c (g * k) = c g + adjointAct (L g) (c k))
    (htrace : ∀ i, ∃ l, l ≠ 0 ∧ ∃ hl : cuspTranslation (H i) l ∈ Γ,
      adVec (H i)⁻¹ (c ⟨_, hl⟩) 2 = 0) :
    ∃ f, IsEquivariant L c f ∧ energy F f ≠ ⊤ := by
  cases nonempty_fintype ι
  choose D hD hmove using hcusp.cocompact
  choose β v hm using fun i =>
    exists_cuspMap_equivariant hL hF hc (H i) (hD i) (hmove i) (htrace i)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨K, hK, hKcov⟩ := hcusp.exists_isCompact
  obtain ⟨c₀, hc₀, hKc₀⟩ := hK.exists_forall_le' (f := fun p => ((moebius (H i₀))⁻¹ p).t)
    ((continuous_snd.comp continuous_coords).comp (moebius (H i₀))⁻¹.continuous).continuousOn
    (a := 0) fun p _ => UpperHalfSpace.t_pos _
  set a := min (1 / 2) (c₀ / (2 * ht i₀))
  have ha : 0 < a := lt_min one_half_pos (div_pos hc₀ (mul_pos two_pos (hcusp.pos i₀)))
  have hKa : ∀ p ∈ K, a * ht i₀ < ((moebius (H i₀))⁻¹ p).t := fun p hp => by
    have h1 : a * ht i₀ ≤ c₀ / (2 * ht i₀) * ht i₀ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (hcusp.pos i₀).le
    have h2 : c₀ / (2 * ht i₀) * ht i₀ = c₀ / 2 := by field_simp [(hcusp.pos i₀).ne']
    linarith [hKc₀ p hp]
  choose R hR hDR using fun i => (hD i).isBounded.subset_closedBall_lt 0 (0 : ℂ)
  let ψ : ι → ContDiffBump (0 : ℂ) := fun i => ⟨R i, R i + 1, hR i, lt_add_one _⟩
  have hb : ∀ i, 0 < a * ht i := fun i => mul_pos ha (hcusp.pos i)
  have hpos : ∀ p, ∃ k : ι × Γ,
      cuspWeight (H k.1) (a * ht k.1) (ψ k.1) (coords (k.2⁻¹ • p)) ≠ 0 := fun p => by
    obtain ⟨g, hg, hgp⟩ := hKcov p
    obtain ⟨i, hi⟩ : ∃ i, a * ht i < ((moebius (H i))⁻¹ (g p)).t := by
      rcases hgp with hgK | ⟨i, hi⟩
      · exact ⟨i₀, hKa _ hgK⟩
      · refine ⟨i, lt_of_le_of_lt ?_ hi⟩
        nlinarith [min_le_left (1 / 2 : ℝ) (c₀ / (2 * ht i₀)), hcusp.pos i]
    set q := (moebius (H i))⁻¹ (g p)
    obtain ⟨l, hl, hlD⟩ := hmove i q.z
    refine ⟨(i, (⟨_, Γ.mul_mem hl hg⟩ : Γ)⁻¹), ?_⟩
    have e : (moebius (H i))⁻¹ ((⟨_, Γ.mul_mem hl hg⟩ : Γ) • p) = translation l q := by
      show (moebius (H i)).symm (cuspTranslation (H i) l (g p)) = _
      rw [← show moebius (H i) q = g p from IsometryEquiv.apply_symm_apply _ _,
        cuspTranslation_apply, IsometryEquiv.symm_apply_apply]
    rw [inv_inv, cuspWeight, coordinateMap_coords, e]
    refine mul_ne_zero (ne_of_gt ((ψ i).pos_of_mem_ball ?_))
      (Real.smoothTransition.pos_of_pos ?_).ne'
    · rw [coords_fst, translation_apply_z, mem_ball_zero_iff]
      exact (mem_closedBall_zero_iff.1 (hDR i hlD)).trans_lt (lt_add_one _)
    · rw [coords_snd, translation_apply_t, sub_pos, one_lt_div (hb i)]
      exact hi
  have hfin : ∀ p, ∃ s : Finset (ι × Γ), ∀ᶠ q in 𝓝 p, ∀ k ∉ s,
      cuspWeight (H k.1) (a * ht k.1) (ψ k.1) (coords (k.2⁻¹ • q)) = 0 := fun p => by
    choose S hS hmem using fun i => hcusp.exists_finite_smul hF i (ψ i).rOut (hb i) p
    refine ⟨(finite_univ.prod (finite_iUnion hS)).toFinset, ?_⟩
    filter_upwards [ball_mem_nhds p one_pos] with q hq k hk
    by_contra hne
    obtain ⟨hz, ht'⟩ := of_cuspWeight_ne_zero (hb k.1) hne
    exact hk (by
      simpa using mem_iUnion.2 ⟨k.1, hmem k.1 q hq k.2 hz.le ht'.le⟩)
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  obtain ⟨f, hf, hval⟩ := exists_isEquivariant_of_weights hc
    (fun i => cuspWeight (H i) (a * ht i) (ψ i)) (fun i => cuspMap (H i) (β i) (v i))
    (fun i => contDiffOn_cuspWeight _ _ _)
    (fun i y hy => (contDiffAt_cuspMap _ _ _ hy).contDiffWithinAt)
    (fun i y => cuspWeight_nonneg _ _ _ y) hfin hpos
  obtain ⟨T, hT, hraise⟩ := hcusp.exists_raise ha
  have hdeep : ∀ i p, T i < ((moebius (H i))⁻¹ p).t →
      f (coords p) = cuspMap (H i) (β i) (v i) (coords p) := fun i p hp => by
    refine hval p _ fun j γ hne => ?_
    obtain ⟨-, ht'⟩ := of_cuspWeight_ne_zero (hb j) hne
    obtain ⟨rfl, l, hl⟩ := hraise i j γ ((moebius (H j))⁻¹ (γ⁻¹ • p)) ht' (by
      rwa [show moebius (H j) ((moebius (H j))⁻¹ (γ⁻¹ • p)) = γ⁻¹ • p from
        IsometryEquiv.apply_symm_apply _ _, smul_inv_smul])
    have hlΓ : cuspTranslation (H i) l ∈ Γ := hl ▸ γ.2
    obtain rfl : γ = ⟨_, hlΓ⟩ := Subtype.ext hl
    rw [← hm i l hlΓ]
    exact congrArg _ (congrArg coords (smul_inv_smul (⟨_, hlΓ⟩ : Γ) p))
  choose C hCm using fun i => exists_energyPair_cuspMap_le (H i) (β i) (v i)
  have hden : ∀ i p, T i < ((moebius (H i))⁻¹ p).t → energyPair f f (coords p) ≤ C i := by
    intro i p hp
    have hev : f =ᶠ[𝓝 (coords p)] cuspMap (H i) (β i) (v i) := by
      rw [EventuallyEq, ← isOpenEmbedding_coords.map_nhds_eq p, eventually_map]
      filter_upwards [(isOpen_lt continuous_const ((continuous_snd.comp continuous_coords).comp
        (moebius (H i))⁻¹.continuous)).mem_nhds (show T i < _ from hp)] with q hq
      exact hdeep i q hq
    refine le_of_eq_of_le ?_ (hCm i p)
    simp only [energyPair, frameField]
    rw [hev.fderiv_eq]
  obtain ⟨K', hK', hK'cov⟩ := hcusp.exists_isCompact_above T
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn
    (continuous_energyPair hf.contDiffOn hf.contDiffOn).continuousOn
  refine ⟨f, hf, energy_ne_top_of_bounded hL hF hf (E := K' ∪ ⋃ i,
      moebius (H i) '' {p | p.z ∈ closedBall (0 : ℂ) (R i) ∧ T i < p.t}) ?_ ?_ (fun p _ => ?_)
    (M := max M 0 + ∑ i, |C i|) fun p hp => ?_⟩
  · exact hK'.measurableSet.union (MeasurableSet.iUnion fun i =>
      (moebius (H i)).toHomeomorph.measurableEmbedding.measurableSet_image.2
        (measurableSet_setOf_z_mem_and_lt_t measurableSet_closedBall _))
  · refine ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hK'.measure_lt_top,
      (measure_iUnion_le _).trans_lt ?_⟩)).ne
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun i _ => lt_top_iff_ne_top.2
      (volume_image_setOf_lt_t_ne_top _ _ ((hcusp.pos i).trans_le (hT i)))
  · obtain ⟨g, hg, hgK | ⟨i, hi⟩⟩ := hK'cov p
    · exact ⟨⟨g, hg⟩, Or.inl hgK⟩
    · set q := (moebius (H i))⁻¹ (g p)
      obtain ⟨l, hl, hlD⟩ := hmove i q.z
      refine ⟨⟨_, Γ.mul_mem hl hg⟩, Or.inr (mem_iUnion.2 ⟨i, translation l q, ⟨?_, ?_⟩, ?_⟩)⟩
      · rw [translation_apply_z]
        exact hDR i hlD
      · rwa [translation_apply_t]
      · show _ = cuspTranslation (H i) l (g p)
        rw [← cuspTranslation_apply, show moebius (H i) q = g p from
          IsometryEquiv.apply_symm_apply _ _]
  · have hC0 : (0 : ℝ) ≤ ∑ i, |C i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rcases hp with hp | hp
    · linarith [(le_abs_self _).trans (hM p hp), le_max_left M 0]
    · obtain ⟨i, q, ⟨-, hq⟩, rfl⟩ := mem_iUnion.1 hp
      have := hden i (moebius (H i) q) (by
        show _ < ((moebius (H i)).symm (moebius (H i) q)).t
        rwa [IsometryEquiv.symm_apply_apply])
      have h1 : |C i| ≤ ∑ i, |C i| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
      linarith [le_abs_self (C i), le_max_right M 0]

end SpineCalculus.InfinitesimalRigidity

end
