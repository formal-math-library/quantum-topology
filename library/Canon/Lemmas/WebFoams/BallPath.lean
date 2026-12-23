/-
Paths of balls at infinity that avoid a foam.
-/
import Canon.Lemmas.Analysis.FlowOrbit
import Canon.Lemmas.FurtherTheorems.DottedFoams.DotBall
import Canon.Lemmas.WebFoams.Comap
import Canon.Lemmas.WebFoams.MoveExtension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Paths of balls

Balls at infinity that avoid the ends of a foam are joined by balls that avoid the foam: they shrink
while the foam is still a product.  Two such paths of balls differ by a diffeomorphism of the line
times the 3-sphere, the flow of a radial field, that keeps the foam.

## Main results

* `WebFoams.exists_isBallPath`: paths of balls exist.
* `WebFoams.exists_diffeomorphism_of_isBallPath`: two of them differ by a diffeomorphism.
* `WebFoams.exists_atlas_of_isBallPath`: bifolds of the foam for two of them.
-/

open scoped Manifold ContDiff
open Set Metric InstantonWeb SphereModel FurtherTheorems.DottedFoams GaugeAnalysis.EmptyWebFlat
open GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ : ℝ}

/-- **Paths of balls exist**, constant near the ends: the balls shrink while the foam is still a
product. -/
theorem exists_isBallPath (F : Foam K₀ K₁) (h₀ : IsBallRadius K₀ r₀) (h₁ : IsBallRadius K₁ r₁) :
    ∃ ρ, IsBallPath F r₀ r₁ ρ ∧ ∃ δ > 0, (∀ t < δ, ρ t = r₀) ∧ ∀ t > 1 - δ, ρ t = r₁ := by
  rw [GaugeAnalysis.WebSharp.isBallRadius_iff] at h₀ h₁
  obtain ⟨ε, hε, hF⟩ := F.exists_collar
  obtain ⟨R, hR, hFR⟩ := F.isCompact_carrier.isBounded.exists_pos_norm_le
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ c < min (min r₀ r₁) (1 / R) :=
    exists_between (lt_min (lt_min h₀.1 h₁.1) (one_div_pos.2 hR))
  obtain ⟨⟨hcr₀, hcr₁⟩, hcR⟩ : (c < r₀ ∧ c < r₁) ∧ c < 1 / R := by simpa only [lt_min_iff] using hc
  obtain ⟨d, hd0, hd⟩ : ∃ d, 0 < d ∧ d < min (ε / 2) (1 / 4) :=
    exists_between (lt_min (half_pos hε) (by norm_num))
  obtain ⟨hdε, hd4⟩ := lt_min_iff.1 hd
  let u : ℝ → ℝ := fun t => Real.smoothTransition (2 - t / d)
  have hu0 : ∀ t, 2 * d ≤ t → u t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    rwa [sub_nonpos, le_div_iff₀ hd0])
  have hu1 : ∀ t, t ≤ d → u t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    linarith [(div_le_one hd0).2 ht])
  have hu : ∀ t, 0 ≤ u t ∧ u t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hus : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp (by fun_prop)
  let ρ : ℝ → ℝ := fun t => c + (r₀ - c) * u t + (r₁ - c) * u (1 - t)
  have hρ₀ : ∀ t, t ≤ 1 / 2 → ρ t = c + (r₀ - c) * u t := fun t ht => by
    change _ + (r₁ - c) * u (1 - t) = _
    rw [hu0 (1 - t) (by linarith), mul_zero, add_zero]
  have hρ₁ : ∀ t, 1 / 2 ≤ t → ρ t = c + (r₁ - c) * u (1 - t) := fun t ht => by
    change c + (r₀ - c) * u t + _ = _
    rw [hu0 t (by linarith), mul_zero, add_zero]
  have hρ0 : ∀ t, 0 < ρ t := fun t => add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hc0
    (mul_nonneg (sub_pos.2 hcr₀).le (hu t).1)) (mul_nonneg (sub_pos.2 hcr₁).le (hu _).1)
  have hl : ∀ t ≤ d, ρ t = r₀ := fun t ht => by
    rw [hρ₀ t (by linarith), hu1 t ht]
    ring
  have hr : ∀ t, 1 - d ≤ t → ρ t = r₁ := fun t ht => by
    rw [hρ₁ t (by linarith), hu1 (1 - t) (by linarith)]
    ring
  refine ⟨ρ, ⟨?_, hρ0, fun t ht => hl t (by linarith), fun t ht => hr t (by linarith),
    fun t x hx => ?_⟩, d, hd0, fun t ht => hl t ht.le, fun t ht => hr t ht.le⟩
  · exact (contDiff_const.add (contDiff_const.mul hus)).add
      (contDiff_const.mul (hus.comp (contDiff_const.sub contDiff_id)))
  · rw [toSphere_mem_closedBall_iff (hρ0 t), not_le]
    have ht := (F.subset_slab hx).1
    rcases lt_or_ge t (2 * d) with h | h
    · refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)).trans_lt
        (h₀.2 x (((hF t x).1 ht.1 (by linarith)).1 hx))
      rw [hρ₀ t (by linarith)]
      nlinarith [hu t]
    rcases lt_or_ge (1 - 2 * d) t with h' | h'
    · refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)).trans_lt
        (h₁.2 x (((hF t x).2 (by linarith) ht.2).1 hx))
      rw [hρ₁ t (by linarith)]
      nlinarith [hu (1 - t)]
    · have hρc : ρ t = c := by
        change c + (r₀ - c) * u t + (r₁ - c) * u (1 - t) = c
        rw [hu0 t h, hu0 (1 - t) (by linarith)]
        ring
      rw [hρc]
      exact (mul_le_mul_of_nonneg_left ((norm_snd_le (t, x)).trans (hFR _ hx)) hc0.le).trans_lt
        ((lt_div_iff₀ hR).1 hcR)

/-- **Families of balls may be stretched**: two such families with the same balls outside `(0, 1)`
differ by a diffeomorphism that keeps time, has compact support over `[0, 1]` and fixes a closed set
that the balls avoid. -/
theorem exists_contDiff_stretch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ρ ρ' : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ' : ContDiff ℝ ∞ ρ')
    (h0 : ∀ t, 0 < ρ t) (h0' : ∀ t, 0 < ρ' t) (he : ∀ t ∉ Ioo (0 : ℝ) 1, ρ' t = ρ t)
    {D : Set (ℝ × V)} (hD : IsClosed D) (hDρ : ∀ q ∈ D, max (ρ q.1) (ρ' q.1) < ‖q.2‖) :
    ∃ h k : ℝ × V → ℝ × V, ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧ (∀ q, k (h q) = q) ∧
      (∀ q, h (k q) = q) ∧ (∀ q, (h q).1 = q.1) ∧ (∀ q, q.1 ∉ Ioo (0 : ℝ) 1 → h q = q) ∧
      (∃ R, ∀ q, R ≤ ‖q.2‖ → h q = q) ∧ (∀ q ∈ D, h q = q) ∧
      ∀ t y, ‖y‖ ≤ ρ t → h (t, y) = (t, (ρ' t / ρ t) • y) := by
  let m : ℝ → ℝ := fun t => max (ρ t) (ρ' t)
  have hm : Continuous m := hρ.continuous.max hρ'.continuous
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hm.continuousOn
  let c : ℝ → ℝ := fun t => Real.log (ρ' t / ρ t)
  have hc : ContDiff ℝ ∞ c :=
    (hρ'.div hρ fun t => (h0 t).ne').log fun t => (div_pos (h0' t) (h0 t)).ne'
  have hc0 : ∀ t ∉ Ioo (0 : ℝ) 1, c t = 0 := fun t ht => by
    change Real.log (ρ' t / ρ t) = 0
    rw [he t ht, div_self (h0 t).ne', Real.log_one]
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ × V)
    (s := D ∪ {q | R + 1 ≤ ‖q.2‖}) (t := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2‖ ≤ m q.1})
    (hD.union (isClosed_le continuous_const continuous_snd.norm))
    ((isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le continuous_snd.norm (hm.comp continuous_fst)))
    (disjoint_left.2 fun q hq hq' => hq.elim (fun h => (hDρ q h).not_ge hq'.2) fun h => by
      have h1 : m q.1 ≤ R := (le_abs_self _).trans (hR q.1 hq'.1)
      have h2 : R + 1 ≤ ‖q.2‖ := h
      linarith [hq'.2])
  let v : ℝ × V → ℝ × V := fun q => (0, (c q.1 * χ q) • q.2)
  have hv : ContDiff ℝ ∞ v := contDiff_const.prodMk
    (((hc.comp contDiff_fst).mul χ.contMDiff.contDiff).smul contDiff_snd)
  have hv0 : ∀ q, q.1 ∉ Ioo (0 : ℝ) 1 ∨ R + 1 ≤ ‖q.2‖ ∨ q ∈ D → v q = 0 := by
    rintro q (h | h | h)
    · change ((0 : ℝ), (c q.1 * χ q) • q.2) = 0
      rw [hc0 _ h, zero_mul, zero_smul, Prod.mk_zero_zero]
    · change ((0 : ℝ), (c q.1 * χ q) • q.2) = 0
      rw [hχ0 (Or.inr h), Pi.zero_apply, mul_zero, zero_smul, Prod.mk_zero_zero]
    · change ((0 : ℝ), (c q.1 * χ q) • q.2) = 0
      rw [hχ0 (Or.inl h), Pi.zero_apply, mul_zero, zero_smul, Prod.mk_zero_zero]
  have hP : ProperSpace V := FiniteDimensional.proper ℝ V
  have hvs : HasCompactSupport v :=
    HasCompactSupport.intro (isCompact_Icc.prod (isCompact_closedBall (0 : V) (R + 1)))
      fun q hq => hv0 q (by
        by_contra hn
        push Not at hn
        exact hq ⟨Ioo_subset_Icc_self hn.1, mem_closedBall_zero_iff.2 hn.2.1.le⟩)
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘa, hΘf⟩ := SmoothFlow.exists_contDiff_flow hv hvs
  have hfst : ∀ s q, (Θ s q).1 = q.1 := fun s q => by
    have h : ∀ s, HasDerivAt (fun s => (Θ s q).1) 0 s := fun s => (hΘd s q).fst
    exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) s
      0).trans (congrArg Prod.fst (hΘ0 q))
  refine ⟨Θ 1, Θ (-1), hΘ.comp (contDiff_prodMk_right 1), hΘ.comp (contDiff_prodMk_right (-1)),
    fun q => ?_, fun q => ?_, hfst 1, fun q hq => hΘf 1 q (hv0 q (Or.inl hq)),
    ⟨R + 1, fun q hq => hΘf 1 q (hv0 q (Or.inr (Or.inl hq)))⟩,
    fun q hq => hΘf 1 q (hv0 q (Or.inr (Or.inr hq))), fun t y hy => ?_⟩
  · rw [← hΘa, neg_add_cancel, hΘ0]
  · rw [← hΘa, add_neg_cancel, hΘ0]
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · have hexp : Real.exp (c t) = ρ' t / ρ t := Real.exp_log (div_pos (h0' t) (h0 t))
    let γ : ℝ → ℝ × V := fun s => (t, Real.exp (s * c t) • y)
    have hγ : ∀ s ∈ Icc (0 : ℝ) 1, χ (γ s) = 1 := fun s hs => hχ1 ⟨Ioo_subset_Icc_self ht, by
      change ‖Real.exp (s * c t) • y‖ ≤ max (ρ t) (ρ' t)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le).trans ?_
      rcases le_total (c t) 0 with h | h
      · exact (mul_le_of_le_one_left (h0 t).le
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hs.1 h))).trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        rw [← le_div_iff₀ (h0 t), ← hexp]
        exact Real.exp_le_exp.2 (mul_le_of_le_one_left h hs.2)⟩
    have h := FlowOrbit.eqOn_of_hasDerivWithinAt (hv.of_le (by simp)) (f := fun s => Θ s (t, y))
      (g := γ) (left_mem_Icc.2 zero_le_one) (fun s _ => (hΘd s _).hasDerivWithinAt) (fun s hs => ?_)
      (by simp [γ, hΘ0]) (right_mem_Icc.2 (zero_le_one (α := ℝ)))
    · refine h.trans (Prod.ext rfl ?_)
      change Real.exp (1 * c t) • y = _
      rw [one_mul, hexp]
    · have h1 : HasDerivAt (fun s => Real.exp (s * c t) • y) ((c t * χ (γ s)) • (γ s).2) s := by
        rw [hγ s hs, mul_one, smul_smul, mul_comm]
        exact ((hasDerivAt_mul_const (c t)).exp).smul_const y
      exact ((hasDerivAt_const s t).prodMk h1).hasDerivWithinAt
  · rw [hΘf 1 _ (hv0 _ (Or.inl ht)), he t ht, div_self (h0 t).ne', one_smul]

/-- Families of sets in the balls which grow with the balls correspond under a bijection that
stretches the balls. -/
private theorem mem_iff_of_stretch {φ : CylinderSpace → CylinderSpace} (hφ : φ.Injective)
    (h1 : ∀ p, (φ p).1 = p.1) {ρ ρ' : ℝ → ℝ} (h0 : ∀ t, 0 < ρ t) (h0' : ∀ t, 0 < ρ' t)
    (h : ∀ t y, ‖y‖ ≤ ρ t → φ (t, fromInfinity y) = (t, fromInfinity ((ρ' t / ρ t) • y)))
    {A : ℝ → Set Space} (hA : ∀ r > 0, ∀ y ∈ A r, ‖y‖ ≤ r)
    (hc : ∀ c > 0, ∀ r y, c • y ∈ A (c * r) ↔ y ∈ A r) (p : CylinderSpace) :
    (φ p).2 ∈ fromInfinity '' A (ρ' (φ p).1) ↔ p.2 ∈ fromInfinity '' A (ρ p.1) := by
  have hAρ : ∀ t y, (ρ' t / ρ t) • y ∈ A (ρ' t) ↔ y ∈ A (ρ t) := fun t y => by
    have := hc (ρ' t / ρ t) (div_pos (h0' t) (h0 t)) (ρ t) y
    rwa [div_mul_cancel₀ _ (h0 t).ne'] at this
  obtain ⟨t, s⟩ := p
  rw [h1]
  constructor
  · rintro ⟨z, hz, e⟩
    have hr := div_pos (h0' t) (h0 t)
    have hy := (hAρ t ((ρ' t / ρ t)⁻¹ • z)).1 (by rwa [smul_inv_smul₀ hr.ne'])
    have e' := h t _ (hA _ (h0 t) _ hy)
    rw [smul_inv_smul₀ hr.ne', e] at e'
    exact ⟨_, hy, congrArg Prod.snd (hφ (e'.trans (Prod.ext (h1 (t, s)).symm rfl)))⟩
  · rintro ⟨y, hy, rfl⟩
    rw [h t y (hA _ (h0 t) y hy)]
    exact mem_image_of_mem _ ((hAρ t y).2 hy)

/-- **Two paths of balls differ by a diffeomorphism that keeps the foam**, the times and the ends,
and carries the balls to each other with their links and arcs. -/
theorem exists_diffeomorphism_of_isBallPath {ρ ρ' : ℝ → ℝ} (h : IsBallPath F r₀ r₁ ρ)
    (h' : IsBallPath F r₀ r₁ ρ') :
    ∃ φ : CylinderSpace ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ CylinderSpace,
      (∀ p, (φ p).1 = p.1) ∧ (∀ p, p.1 ∉ Ioo 0 1 → φ p = p) ∧
        (∀ q ∈ F.carrier, φ (q.1, toSphere q.2) = (q.1, toSphere q.2)) ∧
        (∀ p, φ p ∈ foamSharpSet F ρ' ↔ p ∈ foamSharpSet F ρ) ∧
        (∀ p, φ p ∈ markedTube ρ' ↔ p ∈ markedTube ρ) ∧
        ∀ p, φ p ∈ hopfBand ρ' ↔ p ∈ hopfBand ρ := by
  have hts : Continuous toSphere := signedPoint_true ▸ continuous_signedPoint _
  let G : Set CylinderSpace := (fun q : SpaceTime => (q.1, toSphere q.2)) '' F.carrier
  have hG : IsClosed G :=
    (F.isCompact_carrier.image (continuous_fst.prodMk (hts.comp continuous_snd))).isClosed
  have he : ∀ t ∉ Ioo (0 : ℝ) 1, ρ' t = ρ t := fun t ht => by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [h.2.2.1 t ht0, h'.2.2.1 t ht0]
    · have ht1 : 1 ≤ t := le_of_not_gt fun ht1 => ht ⟨ht0, ht1⟩
      rw [h.2.2.2.1 t ht1, h'.2.2.2.1 t ht1]
  obtain ⟨f, k, hf, hk, hkf, hfk, hf1, hf0, ⟨R, hR⟩, hfG, hfρ⟩ := exists_contDiff_stretch h.1 h'.1
    h.2.1 h'.2.1 he (hG.preimage (continuous_fst.prodMk (continuous_fromInfinity.comp
      continuous_snd))) fun q ⟨x, hx, e⟩ => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← e1, max_lt_iff]
      constructor
      · exact lt_of_not_ge fun hq => h.2.2.2.2 _ _ hx ⟨_, mem_closedBall_zero_iff.2 hq, e2.symm⟩
      · exact lt_of_not_ge fun hq => h'.2.2.2.2 _ _ hx ⟨_, mem_closedBall_zero_iff.2 hq, e2.symm⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_extension (standardSigns false) hf hk hkf hfk hR
  rw [signedPoint_false] at hφ hφ'
  have hp : ∀ p : CylinderSpace, φ p = p ∨ ∃ q : SpaceTime, p = (q.1, fromInfinity q.2) := by
    rintro ⟨t, s⟩
    by_cases hs : s ∈ range fromInfinity
    · obtain ⟨y, rfl⟩ := hs
      exact Or.inr ⟨(t, y), rfl⟩
    · exact Or.inl (hφ' _ hs)
  have h1 : ∀ p, (φ p).1 = p.1 := fun p => by
    obtain e | ⟨q, rfl⟩ := hp p
    · rw [e]
    · rw [hφ, hf1]
  have h01 : ∀ p, p.1 ∉ Ioo 0 1 → φ p = p := fun p hp0 => by
    obtain e | ⟨q, rfl⟩ := hp p
    · exact e
    · rw [hφ, hf0 q hp0]
  have hφG : ∀ p ∈ G, φ p = p := fun p hpG => by
    obtain e | ⟨q, rfl⟩ := hp p
    · exact e
    · rw [hφ, hfG q hpG]
  have hφρ : ∀ t y, ‖y‖ ≤ ρ t → φ (t, fromInfinity y) = (t, fromInfinity ((ρ' t / ρ t) • y)) :=
    fun t y hy => by rw [hφ (t, y), hfρ t y hy]
  have hA := @mem_iff_of_stretch φ φ.injective h1 ρ ρ' h.2.1 h'.2.1 hφρ
  refine ⟨φ, h1, h01, fun q hq => hφG _ ⟨q, hq, rfl⟩, fun p => or_congr
    (mem_iff_of_fixed (s := {p | p.2 ∈ toSphere '' {x | (p.1, x) ∈ F.carrier ∨
      p.1 < 0 ∧ x ∈ K₀.carrier ∨ 1 < p.1 ∧ x ∈ K₁.carrier}}) φ.injective ?_ p)
    (hA (fun r hr y hy => (norm_le_of_mem_hopfWeb hr hy).trans (by linarith))
      (fun c hc r y => smul_mem_hopfLink hc) p), hA (fun r _ y hy => (mem_ball_zero_iff.1 hy).le)
    (fun c hc r y => ?_), hA (fun r hr y => norm_le_of_mem_hopfSegment hr)
      fun c hc r y => smul_mem_hopfSegment hc⟩
  · rintro ⟨t, _⟩ ⟨x, hx | ⟨ht, -⟩ | ⟨ht, -⟩, rfl⟩
    exacts [hφG _ ⟨_, hx, rfl⟩, h01 _ fun h => h.1.not_gt ht, h01 _ fun h => h.2.not_gt ht]
  · rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.le,
      mul_lt_mul_iff_right₀ hc]

/-- **A bifold of a foam for one path of balls gives one for each other path**, with its metric and
its ends. -/
theorem exists_atlas_of_isBallPath {S₀ S₁ : Set ThreeSphere}
    {A₀ : BifoldAtlas 3 (𝓡 3) ThreeSphere S₀} {g₀ : BifoldMetric A₀}
    {A₁ : BifoldAtlas 3 (𝓡 3) ThreeSphere S₁} {g₁ : BifoldMetric A₁} {ρ ρ' : ℝ → ℝ}
    (h : IsBallPath F r₀ r₁ ρ) (h' : IsBallPath F r₀ r₁ ρ')
    {A' : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ')}
    {g' : BifoldMetric A'} (ho : A'.IsOriented) (hc : ∀ i, Convex ℝ (A'.domain i))
    (hn : ∀ p ∈ foamSharpSet F ρ', A'.IsConicalAt p) (e₀ : ProductEnd g' g₀ (Iio 0))
    (e₁ : ProductEnd g' g₁ (Ioi 1)) :
    ∃ (A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ))
      (g : BifoldMetric A), A.IsOriented ∧ (∀ i, Convex ℝ (A.domain i)) ∧
        (∀ p ∈ foamSharpSet F ρ, A.IsConicalAt p) ∧ Nonempty (ProductEnd g g₀ (Iio 0)) ∧
        Nonempty (ProductEnd g g₁ (Ioi 1)) := by
  obtain ⟨φ, -, h01, -, hφ, -⟩ := exists_diffeomorphism_of_isBallPath h h'
  exact ⟨A'.comap φ hφ, g'.comap φ hφ, BifoldAtlas.isOriented_comap φ hφ ho, hc,
    fun p hp => BifoldAtlas.isConicalAt_comap φ hφ (hn _ ((hφ p).2 hp)),
    ⟨e₀.comap φ hφ fun p hp => h01 p fun hp' => hp'.1.not_gt hp⟩,
    ⟨e₁.comap φ hφ fun p hp => h01 p fun hp' => hp'.2.not_gt hp⟩⟩

end WebFoams

end
