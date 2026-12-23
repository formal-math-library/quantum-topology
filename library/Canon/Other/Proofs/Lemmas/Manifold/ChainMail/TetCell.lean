import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Regions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The cells of the tetrahedra are discs

The cell of a tetrahedron is the closed unit ball of an open embedding of space into the open
tetrahedron, at a height of at most `2/3`.

## Main results

* `Canon.ChainMail.exists_tetDisc`: the disc of the cell of a tetrahedron.
-/

open Set Metric
open scoped Topology

noncomputable section

namespace Canon.ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The four barycentric coordinates from the centre of a tetrahedron. -/
def tetOffset (v : E3) : Fin 4 → ℝ := ![v 0, v 1, v 2, -(v 0 + v 1 + v 2)]

theorem sum_tetOffset (v : E3) : ∑ i, tetOffset v i = 0 := by
  simp [tetOffset, Fin.sum_univ_four]

theorem continuous_tetOffset (i : Fin 4) : Continuous fun v => tetOffset v i := by
  fin_cases i <;> simp [tetOffset] <;> fun_prop

theorem tetOffset_smul (c : ℝ) (v : E3) (i : Fin 4) : tetOffset (c • v) i = c * tetOffset v i := by
  fin_cases i <;> simp [tetOffset]
  ring

/-- The tetExcess of the larger sums of two offsets over twice a third, as it bounds the height. -/
def tetExcess (v : E3) (σ : Equiv.Perm (Fin 4)) : ℝ :=
  tetOffset v (σ 0) + tetOffset v (σ 1) - 2 * max (tetOffset v (σ 2)) (tetOffset v (σ 3))

/-- The multiple of the centred cell on whose boundary a point lies. -/
def tetGauge (v : E3) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty fun i => -tetOffset v i / (5 / 32))
    (Finset.univ.sup' Finset.univ_nonempty fun σ => tetExcess v σ / (2 / 5))

theorem tetGauge_le_iff (v : E3) (r : ℝ) :
    tetGauge v ≤ r ↔ (∀ i, -(5 / 32 * r) ≤ tetOffset v i) ∧ ∀ σ, tetExcess v σ ≤ 2 / 5 * r := by
  simp only [tetGauge, max_le_iff, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun σ => ?_) <;>
    constructor <;> intro h <;> linarith

theorem continuous_tetGauge : Continuous tetGauge :=
  (Continuous.finset_sup'_apply _ fun i _ => (continuous_tetOffset i).neg.div_const _).max
    (Continuous.finset_sup'_apply _ fun _ _ => (((continuous_tetOffset _).add (continuous_tetOffset _)).sub
      (((continuous_tetOffset _).max (continuous_tetOffset _)).const_mul 2)).div_const _)

theorem tetGauge_smul {c : ℝ} (hc : 0 ≤ c) (v : E3) : tetGauge (c • v) = c * tetGauge v := by
  have h : ∀ σ, tetExcess (c • v) σ = c * tetExcess v σ := fun σ => by
    simp only [tetExcess, tetOffset_smul, ← mul_max_of_nonneg _ _ hc]
    ring
  rw [tetGauge, tetGauge, mul_max_of_nonneg _ _ hc, Finset.mul₀_sup' hc, Finset.mul₀_sup' hc]
  simp only [h, tetOffset_smul, mul_div_assoc, ← mul_neg]

theorem tetGauge_pos {v : E3} (hv : v ≠ 0) : 0 < tetGauge v := by
  by_contra h
  obtain ⟨hle, -⟩ := (tetGauge_le_iff v 0).1 (not_lt.1 h)
  simp only [mul_zero, neg_zero] at hle
  have hz := sum_tetOffset v
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hle i] at hz
  exact hv (PiLp.ext fun j => by
    have := hz j.castSucc (Finset.mem_univ _)
    fin_cases j <;> simpa [tetOffset] using this)

/-- A homeomorphism of space carrying each sphere round the origin to the boundary of the
multiple of the centred cell. -/
theorem exists_tetMap : ∃ Φ : E3 ≃ₜ E3, ∀ v, tetGauge (Φ v) = ‖v‖ := by
  have h0 : tetGauge 0 = 0 := by simpa using tetGauge_smul le_rfl (0 : E3)
  have hn : ∀ {v : E3}, v ≠ 0 → ‖v‖ ≠ 0 := fun hv => norm_ne_zero_iff.2 hv
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E3) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) continuous_tetGauge.continuousOn
  have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  have hlb : ∀ v : E3, tetGauge u * ‖v‖ ≤ tetGauge v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [h0]
    have h := hmin (show ‖v‖⁻¹ • v ∈ sphere (0 : E3) 1 by simp [norm_smul, hn hv])
    simp only [mem_ofPred_eq, tetGauge_smul (by positivity : (0 : ℝ) ≤ ‖v‖⁻¹) v] at h
    rw [inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.2 hv)] at h
    exact h
  let f : E3 → E3 := fun v => (‖v‖ / tetGauge v) • v
  let g : E3 → E3 := fun w => (tetGauge w / ‖w‖) • w
  have hf0 : f 0 = 0 := smul_zero _
  have hfg : ∀ v, tetGauge (f v) = ‖v‖ := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [hf0, h0]
    · have := (tetGauge_pos hv).le
      rw [tetGauge_smul (by positivity), div_mul_cancel₀ _ (tetGauge_pos hv).ne']
  have hgn : ∀ w, ‖g w‖ = tetGauge w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [g, h0]
    · have := (tetGauge_pos hw).le
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (hn hw)]
  refine ⟨⟨⟨f, g, fun v => ?_, fun w => ?_⟩, ?_, ?_⟩, hfg⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · simp [f, g]
    · have hG := (tetGauge_pos hv).ne'
      have := (tetGauge_pos hv).le
      show (tetGauge (f v) / ‖f v‖) • f v = v
      rw [hfg, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
      have : ‖v‖ ≠ 0 := hn hv
      rw [show ‖v‖ / (‖v‖ / tetGauge v * ‖v‖) * (‖v‖ / tetGauge v) = 1 by field_simp, one_smul]
  · rcases eq_or_ne w 0 with rfl | hw
    · simp [f, g]
    · have hG := (tetGauge_pos hw).ne'
      have := (tetGauge_pos hw).le
      show (‖g w‖ / tetGauge (g w)) • g w = w
      rw [hgn, tetGauge_smul (by positivity), smul_smul]
      have : ‖w‖ ≠ 0 := hn hw
      rw [show tetGauge w / (tetGauge w / ‖w‖ * tetGauge w) * (tetGauge w / ‖w‖) = 1 by
        field_simp, one_smul]
  · refine continuous_iff_continuousAt.2 fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · refine continuousAt_of_locally_lipschitz one_pos (tetGauge u)⁻¹ fun w _ => ?_
      show dist (f w) (f 0) ≤ _
      rw [hf0, dist_zero_right, dist_zero_right]
      rcases eq_or_ne w 0 with rfl | hw
      · simp [hf0]
      have hG := tetGauge_pos hw
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_mul_eq_mul_div,
        div_le_div_iff₀ hG (tetGauge_pos hu0)]
      nlinarith [hlb w, norm_nonneg w]
    · exact ((continuous_norm.continuousAt).div continuous_tetGauge.continuousAt
        (tetGauge_pos hv).ne').smul continuousAt_id
  · refine continuous_iff_continuousAt.2 fun w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · refine (squeeze_zero_norm (fun w => (hgn w).le) ?_).trans (by simp [g])
      exact h0 ▸ continuous_tetGauge.tendsto 0
    · exact (continuous_tetGauge.continuousAt.div continuous_norm.continuousAt (hn hw)).smul
        continuousAt_id

/-- A point of a tetrahedron has height at most `c` when this holds for the pairs of its
vertices. -/
theorem mem_lowSet_iff_of_simplex (t : T.Simplex 3) {x : Space T}
    (hx : ∀ u, u ∉ t.vertices → x.1 u = 0) {c : ℝ} :
    x ∈ lowSet T c ↔ ∀ σ : Equiv.Perm (Fin 4),
      x.1 (t (σ 0)) + x.1 (t (σ 1)) ≤ c + 2 * max (x.1 (t (σ 2))) (x.1 (t (σ 3))) := by
  have four : ∀ i : Fin 4, ∀ j : Fin 4, j = i ∨ ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
    decide
  constructor
  · intro h σ
    obtain ⟨u, h₀, h₁, hle⟩ := h (t (σ 0)) (t (σ 1)) fun hc =>
      zero_ne_one (σ.injective (t.injective hc))
    refine hle.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) c)
    by_cases hu : u ∈ t.vertices
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨m, rfl⟩ := σ.surjective k
      match m with
      | 0 => exact absurd rfl h₀
      | 1 => exact absurd rfl h₁
      | 2 => exact le_max_left _ _
      | 3 => exact le_max_right _ _
    · exact (hx u hu).symm ▸ (coord_nonneg x _).trans (le_max_left _ _)
  · intro h a b hab
    obtain ⟨i, hia⟩ : ∃ i, a ∉ t.vertices ∨ t i = a := by
      by_cases ha : a ∈ t.vertices
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ha; exact ⟨i, Or.inr hi⟩
      · exact ⟨0, Or.inl ha⟩
    obtain ⟨j, hjb⟩ : ∃ j, b ∉ t.vertices ∨ t j = b := by
      by_cases hb : b ∈ t.vertices
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hb; exact ⟨j, Or.inr hj⟩
      · exact ⟨0, Or.inl hb⟩
    have hmem : ∀ {y : V} (k : Fin 4), t k = y → y ∈ t.vertices := fun k hk =>
      hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    -- a pair of vertices of the tetrahedron whose coordinates are no less
    obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q : Fin 4, p ≠ q ∧
        (x.1 a + x.1 b ≤ x.1 (t p) + x.1 (t q)) ∧
        ∀ k, k ≠ p → k ≠ q → t k ≠ a ∧ t k ≠ b := by
      rcases hia with ha | ha <;> rcases hjb with hb | hb
      · exact ⟨0, 1, by decide, by
          rw [hx a ha, hx b hb]; linarith [coord_nonneg x (t 0), coord_nonneg x (t 1)],
          fun k _ _ => ⟨fun hc => ha (hmem k hc), fun hc => hb (hmem k hc)⟩⟩
      · exact ⟨j, j + 1, (by decide : ∀ l : Fin 4, l ≠ l + 1) j, by
          rw [hx a ha, hb]; linarith [coord_nonneg x (t (j + 1))],
          fun k hk _ => ⟨fun hc => ha (hmem k hc), fun hc => hk (t.injective (hc.trans hb.symm))⟩⟩
      · exact ⟨i, i + 1, (by decide : ∀ l : Fin 4, l ≠ l + 1) i, by
          rw [hx b hb, ha]; linarith [coord_nonneg x (t (i + 1))],
          fun k hk _ => ⟨fun hc => hk (t.injective (hc.trans ha.symm)), fun hc => hb (hmem k hc)⟩⟩
      · exact ⟨i, j, fun hc => hab (by rw [← ha, ← hb, hc]), by rw [ha, hb],
          fun k hk hk' => ⟨fun hc => hk (t.injective (hc.trans ha.symm)),
            fun hc => hk' (t.injective (hc.trans hb.symm))⟩⟩
    obtain ⟨σ, rfl, rfl⟩ := (four p q).resolve_left hpq.symm
    have hσ := h σ
    have hne : ∀ m : Fin 4, m ≠ 0 → m ≠ 1 → t (σ m) ≠ a ∧ t (σ m) ≠ b := fun m h₀ h₁ =>
      hq _ (fun hc => h₀ (σ.injective hc)) fun hc => h₁ (σ.injective hc)
    rcases max_choice (x.1 (t (σ 2))) (x.1 (t (σ 3))) with hm | hm <;> rw [hm] at hσ
    · exact ⟨_, (hne 2 (by decide) (by decide)).1, (hne 2 (by decide) (by decide)).2, by linarith⟩
    · exact ⟨_, (hne 3 (by decide) (by decide)).1, (hne 3 (by decide) (by decide)).2, by linarith⟩

/-- The cell of a tetrahedron is the unit ball of an embedding of space into a part of the open
tetrahedron at height at most `2/3`. -/
theorem exists_tetDisc (t : T.Simplex 3) :
    ∃ d : E3 → Space T, Topology.IsOpenEmbedding d ∧ d '' closedBall 0 1 = tetCell T t ∧
      ∀ v, d v ∈ lowSet T (2 / 3) ∧ ∀ i, 0 < (d v).1 (t i) := by
  obtain ⟨Φ, hΦ⟩ := exists_tetMap
  let r : ℝ := 13 / 12
  have hr : (r : ℝ) ≠ 0 := by norm_num [r]
  let k : ℝ := 12 / 5
  have hk : (k : ℝ) ≠ 0 := by norm_num [k]
  let B : E3 → E3 := fun v => r • OpenPartialHomeomorph.univUnitBall (k • v)
  let ψ : E3 → E3 := fun v => Φ (B v)
  have hψc : Continuous ψ := Φ.continuous.comp
    (((OpenPartialHomeomorph.univUnitBall (E := E3)).continuousOn.comp_continuous
      (continuous_const_smul k) fun _ => mem_univ _).const_smul r)
  have hψo : Topology.IsOpenEmbedding ψ := Φ.isOpenEmbedding.comp
    ((Homeomorph.smulOfNeZero r hr).isOpenEmbedding.comp
      (((OpenPartialHomeomorph.univUnitBall (E := E3)).isOpenEmbedding rfl).comp
        (Homeomorph.smulOfNeZero k hk).isOpenEmbedding))
  have hB : ∀ v, ‖B v‖ = r * (k * ‖v‖ / Real.sqrt (1 + (k * ‖v‖) ^ 2)) := fun v => by
    simp only [B]
    rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_smul, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_smul, inv_mul_eq_div,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ r by norm_num [r]),
      Real.norm_of_nonneg (show (0 : ℝ) ≤ k by norm_num [k])]
  have hsq : ∀ v : E3, (k * ‖v‖) < Real.sqrt (1 + (k * ‖v‖) ^ 2) := fun v => by
    refine Real.lt_sqrt_of_sq_lt ?_
    linarith
  have hlt : ∀ v, ‖B v‖ ≤ r := fun v => by
    rw [hB]
    refine mul_le_of_le_one_right (by norm_num [r]) ((div_le_one (by positivity)).2 (hsq v).le)
  have hone : ∀ v, ‖B v‖ ≤ 1 ↔ ‖v‖ ≤ 1 := fun v => by
    rw [hB, ← mul_div_assoc, div_le_one (by positivity),
      Real.le_sqrt (by positivity) (by positivity)]
    simp only [r, k]
    constructor <;> intro h <;> nlinarith [norm_nonneg v]
  have hball : ψ '' closedBall 0 1 = {w | tetGauge w ≤ 1} := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_ofPred_eq, hΦ, hone]
      exact mem_closedBall_zero_iff.1 hv
    · intro hw
      obtain ⟨w, rfl⟩ := Φ.surjective w
      rw [mem_ofPred_eq, hΦ] at hw
      have hmem : r⁻¹ • w ∈ ball (0 : E3) 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num [r])]
        simp only [r]
        linarith
      refine ⟨k⁻¹ • OpenPartialHomeomorph.univUnitBall.symm (r⁻¹ • w), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, ← hone]
        simp only [B]
        rwa [smul_inv_smul₀ hk, OpenPartialHomeomorph.univUnitBall.right_inv hmem,
          smul_inv_smul₀ hr]
      · simp only [ψ, B]
        rw [smul_inv_smul₀ hk, OpenPartialHomeomorph.univUnitBall.right_inv hmem,
          smul_inv_smul₀ hr]
  let p : E3 → Fin 4 → ℝ := fun v i => 1 / 4 + tetOffset (ψ v) i
  have hψr : ∀ v, tetGauge (ψ v) ≤ r := fun v => (hΦ _).trans_le (hlt v)
  have hp : ∀ v i, 0 < p v i := fun v i => by
    have := ((tetGauge_le_iff _ _).1 (hψr v)).1 i
    simp only [p, r] at this ⊢
    linarith
  have hp1 : ∀ v, ∑ i, p v i = 1 := fun v => by
    simp [p, Finset.sum_add_distrib, sum_tetOffset]
  let d : E3 → Space T := fun v =>
    OrderedSimplicialComplex.Simplex.toRealization t
      ⟨p v, fun i => (hp v i).le, hp1 v⟩
  have hdc : Continuous d := (OrderedSimplicialComplex.Simplex.toRealization t).continuous.comp
    ((continuous_pi fun i => continuous_const.add ((continuous_tetOffset i).comp hψc)).subtype_mk _)
  have hcoord : ∀ v i, (d v).1 (t i) = p v i := fun v i => by
    show stdSimplex.map t.1 _ (t i) = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single i (fun j hj hji =>
        absurd (t.injective (Finset.mem_filter.1 hj).2) hji) (by simp)]
    rfl
  have hzero : ∀ x : Space T, (∀ i, 0 < x.1 (t i)) → ∀ u, u ∉ t.vertices → x.1 u = 0 := by
    intro x hx u hu
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
    by_contra hne
    have hsub : insert u t.vertices ⊆ s := by
      intro y hy
      by_contra hys
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hne (hxs.2 y hys)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact (hx i).ne' (hxs.2 _ hys)
    have h5 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu,
      OrderedSimplicialComplex.Simplex.card_vertices] at h5
    have := T.isSingularManifold.card_le s hs
    omega
  let c : Space T → E3 := fun x => !₂[x.1 (t 0) - 1 / 4, x.1 (t 1) - 1 / 4, x.1 (t 2) - 1 / 4]
  have hcd : c ∘ d = ψ := by
    funext v; ext i
    fin_cases i <;> simp [c, hcoord, p, tetOffset]
  have hrange : range d = {x | ∀ i, 0 < x.1 (t i)} ∩ c ⁻¹' range ψ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨fun i => hcoord v i ▸ hp v i,
        v, (congrFun hcd v).symm⟩
    · rintro x ⟨hx, v, hv⟩
      refine ⟨v, Subtype.ext (funext fun u => ?_)⟩
      have hdpos : ∀ i, 0 < (d v).1 (t i) := fun i =>
        hcoord v i ▸ hp v i
      by_cases hu : u ∈ t.vertices
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
        have h3 : ∀ j : Fin 3, (d v).1 (t j.castSucc) = x.1 (t j.castSucc) := fun j => by
          have := congrArg (fun w : E3 => w j) hv
          fin_cases j <;> simp [c] at this <;> simp [hcoord, p, tetOffset, this]
        have hs4 : ∀ y : Space T, (∀ i, 0 < y.1 (t i)) → ∑ i, y.1 (t i) = 1 := fun y hy => by
          rw [← sum_coord y, ← Finset.sum_image (g := t.1)
            (f := y.1) fun i _ j _ e => t.injective e]
          exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => hzero y hy u hu
        refine Fin.lastCases ?_ h3 i
        have e1 := hs4 _ hdpos
        have e2 := hs4 x hx
        rw [Fin.sum_univ_castSucc] at e1 e2
        simp only [h3] at e1
        linarith
      · rw [hzero x hx u hu, hzero _ hdpos u hu]
  have hcc : Continuous c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> exact (continuous_coord _).sub continuous_const)
  have hopen : IsOpen {x : Space T | ∀ i, 0 < x.1 (t i)} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_coord _)
  have hd : Topology.IsOpenEmbedding d :=
    ⟨.of_comp hdc hcc (hcd ▸ hψo.isEmbedding),
      hrange ▸ hopen.inter (hψo.isOpen_range.preimage hcc)⟩
  have hpos : ∀ v i, 0 < (d v).1 (t i) := fun v i => hcoord v i ▸ hp v i
  have hshift : ∀ (z : E3) (y : Space T) (σ : Equiv.Perm (Fin 4)),
      (∀ i, y.1 (t i) = 1 / 4 + tetOffset z i) →
      y.1 (t (σ 0)) + y.1 (t (σ 1)) - 2 * max (y.1 (t (σ 2))) (y.1 (t (σ 3))) = tetExcess z σ := by
    intro z y σ hy
    simp only [tetExcess, hy, max_add_add_left]
    ring
  have hlow : ∀ v c, (d v ∈ lowSet T c ↔ ∀ σ, tetExcess (ψ v) σ ≤ c) := fun v c => by
    rw [mem_lowSet_iff_of_simplex t fun u hu => hzero _ (hpos v) u hu]
    refine forall_congr' fun σ => ?_
    have := hshift (ψ v) (d v) σ (hcoord v)
    constructor <;> intro h <;> linarith
  refine ⟨d, hd, ?_, fun v => ⟨(hlow v _).2 fun σ => ?_, hpos v⟩⟩
  · ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h₁, h₂⟩ := (tetGauge_le_iff _ _).1 (hball.subset ⟨v, hv, rfl⟩ : tetGauge (ψ v) ≤ 1)
      refine ⟨(hlow v _).2 fun σ => by linarith [h₂ σ], fun i => ?_⟩
      rw [hcoord]
      show 3 / 32 ≤ 1 / 4 + tetOffset (ψ v) i
      linarith [h₁ i]
    · rintro ⟨hl, hx⟩
      have hx0 : ∀ i, 0 < x.1 (t i) := fun i =>
        (by norm_num : (0 : ℝ) < 3 / 32).trans_le (hx i)
      have hxo : ∀ i, x.1 (t i) = 1 / 4 + tetOffset (c x) i := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hsum : ∑ i, x.1 (t i) = 1 := by
            rw [← sum_coord x,
              ← Finset.sum_image (g := t.1) (f := x.1) fun i _ j _ e => t.injective e]
            exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => hzero x hx0 u hu
          rw [Fin.sum_univ_four] at hsum
          simp [tetOffset, c]
          linarith
        · fin_cases j <;> simp [tetOffset, c]
      have hm : tetGauge (c x) ≤ 1 := by
        refine (tetGauge_le_iff _ _).2 ⟨fun i => ?_, fun σ => ?_⟩
        · linarith [hx i, hxo i]
        · have := (mem_lowSet_iff_of_simplex t fun u hu => hzero x hx0 u hu).1 hl σ
          linarith [hshift (c x) x σ hxo]
      obtain ⟨v, hv, hvx⟩ := hball.symm.subset hm
      refine ⟨v, hv, ?_⟩
      obtain ⟨w, hw⟩ := hrange.symm.subset
        (⟨hx0, v, hvx⟩ : x ∈ {x | ∀ i, 0 < x.1 (t i)} ∩ c ⁻¹' range ψ)
      rw [← hw, hψo.injective ((hvx.trans (congrArg c hw).symm).trans (congrFun hcd w))]
  · have := ((tetGauge_le_iff _ _).1 (hψr v)).2 σ
    simp only [r] at this
    linarith

end Canon.ChainMail

end
