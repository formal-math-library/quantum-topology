/-
The reference of the limit of monopoles in the unitary gauge.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.UnitaryBands
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.Cylinder.EndTransfer
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData

/-!
# The reference of the limit

Conjugated monopoles in the unitary gauge are monopoles of one field, which has the direction of
the necks near the middle tori, so that the ends are cylindrical for it from a bound on.  One of
them, cut off to the constant solution there, is close in square mean to all later ones.

## Main results

* `SeibergWitten.Cylinder.IsCollar.exists_field_of_conjugation`: the field.
* `SeibergWitten.Cylinder.IsCollar.isCylindricalEnd_endExhaustion_sub`: its ends.
* `SeibergWitten.Cylinder.IsCollar.exists_reference_near`: the configuration.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory TopologicalSpace

noncomputable section

namespace SeibergWitten.Cylinder.IsCollar

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₃ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₃ ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

/-- In stretched frames with the same factors, or horizontal in one of them, a vector has the
same direction. -/
private theorem direction_stretchFrame_eq (hU : IsCollar he u U τ) {ρ ρ' : ℝ → ℝ}
    (hρ : IsNeckProfile ρ) (hρ' : IsNeckProfile ρ') {v : (x : M) → TangentSpace I x} {x : M}
    (hx : neckScale U τ ρ' x = neckScale U τ ρ x ∨
      direction (hU.isLocalFrameOn_stretchFrame hρ) v x 2 = 0) :
    direction (hU.isLocalFrameOn_stretchFrame hρ') v x =
      direction (hU.isLocalFrameOn_stretchFrame hρ) v x := by
  have hk : ∀ k, (hU.isLocalFrameOn_stretchFrame hρ').coeff k x (v x) =
      (hU.isLocalFrameOn_stretchFrame hρ).coeff k x (v x) := fun k => by
    rw [hU.coeff_stretchFrame hρ, hU.coeff_stretchFrame hρ']
    rcases hx with hx | hx
    · simp only [stretchFactor, hx]
    · by_cases h2 : k = 2
      · subst h2
        simp only [direction, Pi.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero,
          Real.sqrt_eq_zero (Finset.sum_nonneg fun j _ => sq_nonneg
            ((hU.isLocalFrameOn_stretchFrame hρ).coeff j x (v x)))] at hx
        have h0 : he.coeff 2 x (v x) = 0 := by
          have h1 : (hU.isLocalFrameOn_stretchFrame hρ).coeff 2 x (v x) = 0 :=
            hx.elim (fun h0 => pow_eq_zero_iff two_ne_zero |>.1
              ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0 2
                (Finset.mem_univ _))) id
          rw [hU.coeff_stretchFrame hρ] at h1
          exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (stretchFactor_ne_zero hρ 2 x))
        rw [h0, mul_zero, mul_zero]
      · simp [stretchFactor, h2]
  simp only [direction, hk]

/-- **One field for the conjugates**: conjugation by a map which fixes the direction near the
middle tori gives a field with one direction in all long stretched frames. -/
theorem exists_field_of_conjugation (hU : IsCollar he u U τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q : M → ℍ[ℝ]} (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ x, normSq (q x) = 1) {t : ℝ}
    (ht : 0 < t)
    (hqt : ∀ x ∈ U, |τ x| < t →
      star (q x) * imQ (direction he u x) * q x = imQ (direction he u x)) :
    ∃ (n₀ : ℝ) (v : (x : M) → TangentSpace I x),
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧ ∀ x, v x ≠ 0) ∧
      ∀ n, n₀ ≤ n → ∀ x,
        imQ (direction (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) v x) =
            star (q x) * imQ (direction he u x) * q x ∧
          (x ∈ U → |τ x| < t →
            direction (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) v x =
              direction he u x) := by
  set n₀ := max 4 (2 / t)
  have hn₀ : (0 : ℝ) < n₀ := lt_max_of_lt_left four_pos
  set d := fun x => conjVec (q x) (direction he u x)
  have hd1 : ∀ x, d x ⬝ᵥ d x = 1 := fun x => by
    rw [conjVec_dotProduct_conjVec, hq1, dotProduct_direction_self he u (hu.2 x)]
    norm_num
  have hds : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d :=
    imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hq)
        (imQCLM.contMDiff.comp (contMDiff_direction he u hu.1 hu.2))) hq)
  obtain ⟨v, hv, hv0, hvd⟩ := exists_field_direction hds hd1
    (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n₀))
  have hdt : ∀ x ∈ U, |τ x| < t → d x = direction he u x := fun x hxU hxt => by
    show imVec (star (q x) * imQ (direction he u x) * q x) = _
    rw [hqt x hxU hxt, imVec_imQ]
  refine ⟨n₀, v, ⟨hv, hv0⟩, fun n hn x => ?_⟩
  have hdir : direction (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) v x =
      d x := by
    rw [← congrFun hvd x]
    refine hU.direction_stretchFrame_eq (isNeckProfile_cappedProfile n₀)
      (isNeckProfile_cappedProfile n) ?_
    by_cases hx : x ∈ U ∧ |τ x| < t
    · refine Or.inr ?_
      rw [congrFun hvd x, hdt x hx.1 hx.2, hU.direction_two x hx.1]
    · refine Or.inl (neckScale_cappedProfile_eq hn₀ hn (notMem_strip_iff.2 fun hxU => ?_))
      have h1 : 1 / n₀ < t := by
        rw [div_lt_iff₀ hn₀]
        nlinarith [le_max_right (4 : ℝ) (2 / t), div_mul_cancel₀ (2 : ℝ) ht.ne']
      exact h1.trans_le (not_lt.1 fun h => hx ⟨hxU, h⟩)
  exact ⟨by rw [hdir, imQ_conjVec], fun hxU hxt => by rw [hdir, hdt x hxU hxt]⟩

/-- **The end of a field with the direction of the collar near its middle**: beyond a bound the
exhaustion is an exhaustion of a cylindrical end for it. -/
theorem isCylindricalEnd_endExhaustion_sub [CompactSpace M] (hU : IsCollar he u U τ)
    {v : (x : endPiece hU) → TangentSpace I x} {t : ℝ} (ht : 0 < t)
    (hvt : ∀ x : endPiece hU, (x : M) ∈ U → |τ x| < t →
      direction hU.isLocalFrameOn_endFrame v x = direction he u (x : M)) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x : endPiece hU, L < endExhaustion U τ (x : M) →
        (x : M) ∈ U ∧ |τ x| < t) ∧
      IsCylindricalEnd hU.isLocalFrameOn_endFrame v
        (fun x : endPiece hU => endExhaustion U τ (x : M) - L) := by
  set L := max 0 (endCoord t - endCoord (1 / 4) - 1)
  have hL : ∀ x : endPiece hU, L < endExhaustion U τ (x : M) → (x : M) ∈ U ∧ |τ x| < t :=
    fun x hx => by
    obtain ⟨hxU, -, hlt⟩ := endExhaustion_pos ((le_max_left _ _).trans_lt hx)
    refine ⟨hxU, not_le.1 fun h => ?_⟩
    rw [endExhaustion_eq hxU hlt.le] at hx
    have h1 : endCoord (τ x) ≤ endCoord t :=
      endCoord_le_endCoord (abs_pos.2 ht.ne') (by rwa [abs_of_pos ht])
    linarith [le_max_right 0 (endCoord t - endCoord (1 / 4) - 1)]
  have h := hU.isCylindricalEnd_endExhaustion
  have hsub : {x : endPiece hU | 0 < endExhaustion U τ (x : M) - L} ⊆
      {x : endPiece hU | 0 < endExhaustion U τ (x : M)} := fun x hx =>
    show 0 < endExhaustion U τ (x : M) from
      (le_max_left 0 (endCoord t - endCoord (1 / 4) - 1)).trans_lt (sub_pos.1 hx)
  have hs : ContMDiff I 𝓘(ℝ) ∞ fun x : endPiece hU => endExhaustion U τ (x : M) - L :=
    h.contMDiff.sub contMDiff_const
  refine ⟨L, le_max_left _ _, hL, hs, fun R => ?_,
    h.isRotatedFlatRegion.congr_direction (isOpen_lt continuous_const hs.continuous) hsub
      fun x hx => ?_, ?_, fun x hx i => ?_⟩
  · refine (h.isCompact_le (R + L)).of_isClosed_subset (isClosed_le hs.continuous continuous_const)
      fun x (hx : _ - L ≤ R) => ?_
    show _ ≤ R + L
    linarith
  · obtain ⟨hxU, hxt⟩ := hL x (sub_pos.1 hx)
    rw [hvt x hxU hxt, hU.direction_endFrame]
  · obtain ⟨B, hB⟩ := h.exists_bound_structureFunction
    exact ⟨B, fun x hx => hB x (hsub hx)⟩
  · rw [← h.abs_frameDeriv_eq x (hsub hx) i]
    have h1 := frameDeriv_fun_add (endFrame hU) i (hs.mdifferentiableAt (by simp) (x := x))
      (mdifferentiableAt_const (c := L))
    simp only [frameDeriv_fun_const, add_zero, sub_add_cancel] at h1
    rw [h1]

/-- **A configuration near the sequence**: a late member cut off to the constant near the middle
tori is near all later ones in square mean on their stretched manifolds. -/
theorem exists_reference_near [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    [T2Space M] [CompactSpace M] (hU : IsCollar he u U τ) {φ : ℕ → ℝ}
    (hφ : Tendsto φ atTop atTop) {f : ℕ → M → C₇} (hf : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (f k))
    {R₀ : C₇}
    (hpieces : ∀ m, 4 ≤ m → ∀ ε > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K,
      ∫ x in (U ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ,
        ‖((f i x - f j x, fun l => frameDeriv (stretchFrame U τ (cappedProfile m) e) l
          (fun z => f i z - f j z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
          ∂frameVolume (stretchFrame U τ (cappedProfile m) e) ≤ ε)
    (htail : ∀ ε > 0, ∃ t > 0, ∀ᶠ k in atTop, ∫ x in {x ∈ U | |τ x| < t},
      ‖((f k x - R₀, fun l => frameDeriv (stretchFrame U τ (cappedProfile (φ k)) e) l
        (fun z => f k z - R₀) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
        ∂frameVolume (stretchFrame U τ (cappedProfile (φ k)) e) ≤ ε)
    {T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀) :
    ∃ (c : M → C₇) (a : ℝ), ContMDiff I 𝓘(ℝ, C₇) ∞ c ∧ 0 < a ∧ a ≤ T ∧
      (∀ x ∈ U, |τ x| < a → c x = R₀) ∧
      ∀ᶠ k in atTop,
        ∫ x, ‖f k x - c x‖ ^ 2 ∂frameVolume (stretchFrame U τ (cappedProfile (φ k)) e) ≤
          ε₀ ^ 2 := by
  obtain ⟨t₁, ht₁, htl⟩ := htail (ε₀ ^ 2 / 4) (by positivity)
  set b := min (min t₁ T) (1 / 4)
  have hb : 0 < b := lt_min (lt_min ht₁ hT) (by norm_num)
  obtain ⟨ξ, hξ, hξI, hξ1, hξ0⟩ :=
    hU.exists_stripCutoff (half_pos hb) (half_lt_self hb) (min_le_right _ _)
  set m := max 4 (2 / b)
  have hm : (4 : ℝ) ≤ m := le_max_left _ _
  have hmb : 1 / m ≤ b / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [le_max_right (4 : ℝ) (2 / b), div_mul_cancel₀ (2 : ℝ) hb.ne']
  obtain ⟨K, hK⟩ := hpieces m hm (ε₀ ^ 2 / 4) (by positivity)
  obtain ⟨K', hK'⟩ := eventually_atTop.1 (htl.and (hφ.eventually (eventually_ge_atTop m)))
  set k₀ := max K K'
  refine ⟨fun x => f k₀ x + ξ x • (R₀ - f k₀ x), b / 2,
    (hf k₀).add (hξ.smul (contMDiff_const.sub (hf k₀))), half_pos hb,
    (half_le_self hb.le).trans ((min_le_left _ _).trans (min_le_right _ _)),
    fun x hx hxt => by simp [hξ1 x hx hxt.le], ?_⟩
  filter_upwards [eventually_ge_atTop k₀] with k hk
  obtain ⟨htlk, hkm⟩ := hK' k ((le_max_right _ _).trans hk)
  set μ := frameVolume (stretchFrame U τ (cappedProfile (φ k)) e)
  set S := {x ∈ U | |τ x| < t₁}
  set Z := (U ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ
  set A : M → ℝ := fun x => ‖((f k x - f k₀ x, fun l =>
    frameDeriv (stretchFrame U τ (cappedProfile m) e) l (fun z => f k z - f k₀ z) x) :
      C₇ × (Fin 3 → C₇))‖ ^ 2
  set B : M → ℝ := fun x => ‖((f k x - R₀, fun l =>
    frameDeriv (stretchFrame U τ (cappedProfile (φ k)) e) l (fun z => f k z - R₀) x) :
      C₇ × (Fin 3 → C₇))‖ ^ 2
  have hhe := fun a : ℝ => hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)
  have : IsFiniteMeasure μ := isFiniteMeasure_frameVolume (hhe (φ k))
  have hS : MeasurableSet S :=
    (hU.contMDiffOn.continuousOn.abs.isOpen_inter_preimage hU.isOpen isOpen_Iio).measurableSet
  have hZ : MeasurableSet Z :=
    (hU.isClosed_inter_preimage (one_div_le_one_div_of_le two_pos
      (by linarith))).isOpen_compl.measurableSet
  have hrestr := hU.frameVolume_restrict_eq (m := m) (n := φ k) (by linarith) hkm
  have hA : Integrable (Z.indicator A) μ := by
    rw [integrable_indicator_iff hZ]
    show Integrable A (μ.restrict Z)
    rw [hrestr]
    exact (integrable_norm_jet_sq (hhe m) ((hf k).sub (hf k₀))).integrableOn
  have hB : Integrable (S.indicator B) μ :=
    (integrable_norm_jet_sq (hhe (φ k)) ((hf k).sub contMDiff_const)).indicator hS
  have hpt : ∀ x, ‖f k x - (f k₀ x + ξ x • (R₀ - f k₀ x))‖ ^ 2 ≤
      2 * Z.indicator A x + 2 * S.indicator B x := fun x => by
    obtain ⟨h0, h1⟩ := hξI x
    have hn : ‖f k x - (f k₀ x + ξ x • (R₀ - f k₀ x))‖ ≤
        (1 - ξ x) * ‖f k x - f k₀ x‖ + ξ x * ‖f k x - R₀‖ := by
      rw [show f k x - (f k₀ x + ξ x • (R₀ - f k₀ x)) =
        (1 - ξ x) • (f k x - f k₀ x) + ξ x • (f k x - R₀) by module]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
    have ha : ((1 - ξ x) * ‖f k x - f k₀ x‖) ^ 2 ≤ Z.indicator A x := by
      by_cases hx : x ∈ Z
      · rw [indicator_of_mem hx]
        exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 h1) (norm_nonneg _))
          ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (norm_fst_le
            ((f k x - f k₀ x, fun l => frameDeriv (stretchFrame U τ (cappedProfile m) e) l
              (fun z => f k z - f k₀ z) x) : C₇ × (Fin 3 → C₇)))) 2
      · obtain ⟨hxU, hxm⟩ := not_not.1 hx
        rw [indicator_of_notMem hx, hξ1 x hxU ((abs_le.2 hxm).trans hmb)]
        simp
    have hb' : (ξ x * ‖f k x - R₀‖) ^ 2 ≤ S.indicator B x := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact pow_le_pow_left₀ (mul_nonneg h0 (norm_nonneg _))
          ((mul_le_of_le_one_left (norm_nonneg _) h1).trans (norm_fst_le
            ((f k x - R₀, fun l => frameDeriv (stretchFrame U τ (cappedProfile (φ k)) e) l
              (fun z => f k z - R₀) x) : C₇ × (Fin 3 → C₇)))) 2
      · rw [indicator_of_notMem hx, hξ0 x fun hxU => ((min_le_left _ _).trans
          (min_le_left _ _)).trans (not_lt.1 fun h => hx ⟨hxU, h⟩)]
        simp
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2,
      sq_nonneg ((1 - ξ x) * ‖f k x - f k₀ x‖ - ξ x * ‖f k x - R₀‖)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    ((hA.const_mul 2).add (hB.const_mul 2)) (ae_of_all _ hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hA.const_mul 2) (hB.const_mul 2), integral_const_mul, integral_const_mul,
    integral_indicator hZ, integral_indicator hS, show μ.restrict Z = _ from hrestr]
  linarith [hK k ((le_max_left _ _).trans hk) k₀ (le_max_left _ _)]

end SeibergWitten.Cylinder.IsCollar

end
