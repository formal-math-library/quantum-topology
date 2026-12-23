/-
Small motions of a ray with the half-planes along it, and of a plane.
-/
import Canon.Lemmas.WebFoams.Tetrahedral.NearIdentity

/-!
# Small motions of rays and of planes

A ray in space with three half-planes along it is carried to one near it by a homogeneous map near
the identity, which is the radial extension of a Lorentz map across the ray.  A plane with a line in
it is carried to one near it by a linear map near the identity.

## Main results

* `WebFoams.eventually_exists_rayMotion`
* `WebFoams.eventually_exists_planeMotion`
-/

open scoped ContDiff Topology RealInnerProductSpace NNReal
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

/-- Unit vectors near a given one are carried to it by isometries near the identity. -/
theorem exists_turn {a : Space} (ha : ‖a‖ = 1) : ∃ S : Space → (Space ≃ₗᵢ[ℝ] Space),
    ContinuousAt (fun b => ((S b).toContinuousLinearEquiv : Space →L[ℝ] Space)) a ∧
      S a = LinearIsometryEquiv.refl ℝ Space ∧ ∀ᶠ b in 𝓝 a, ‖b‖ = 1 → S b b = a := by
  have h2 : ‖a + a‖ ^ 2 ≠ 0 := by
    rw [← two_smul ℝ a, norm_smul, ha]
    norm_num
  refine ⟨fun b => (ℝ ∙ (a + b)).reflection.trans (ℝ ∙ a).reflection, ?_, ?_, ?_⟩
  · refine continuousAt_clm_apply.2 fun x => ?_
    have h : ContinuousAt (fun b => 2 • (⟪a + b, x⟫ / ‖a + b‖ ^ 2) • (a + b) - x) a := by
      fun_prop (disch := exact h2)
    refine ((ℝ ∙ a).reflection.continuous.continuousAt.comp h).congr (.of_forall fun b => ?_)
    simp [Submodule.reflection_singleton_apply]
  · have e : (ℝ ∙ (a + a)) = ℝ ∙ a := by
      rw [← two_smul ℝ a]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ two_ne_zero) a
    simp only [e, Submodule.reflection_trans_reflection]
  · have h : ∀ᶠ b in 𝓝 a, ‖a + b‖ ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) h2
    filter_upwards [h] with b hb hb1
    have e : (ℝ ∙ (a + b)).reflection b = a := by
      have h3 : ⟪a + b, b⟫ / ‖a + b‖ ^ 2 = 1 / 2 := by
        rw [div_eq_iff hb, norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, ha, hb1]
        ring
      rw [Submodule.reflection_singleton_apply]
      simp only [RCLike.ofReal_real_eq_id, id_eq, h3]
      module
    rw [LinearIsometryEquiv.trans_apply, e]
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self a)

/-- **Small motions of a ray.** -/
theorem eventually_exists_rayMotion {a : Space} (ha : ‖a‖ = 1) {m : Fin 3 → Space}
    (hm : ∀ l (s : ℝ), m l ≠ s • a)
    (hne : ∀ k l, k ≠ l → ∀ s t : ℝ, 0 ≤ t → m l ≠ s • a + t • m k) {η : ℝ≥0} (hη : 0 < η) :
    ∀ᶠ p : Space × (Fin 3 → Space) in 𝓝 (a, m), ‖p.1‖ = 1 → ∃ K : SpaceTime → SpaceTime,
      LipschitzWith η (fun x => K x - x) ∧ (∀ r : ℝ, 0 ≤ r → ∀ x, K (r • x) = r • K x) ∧
      (∀ x : SpaceTime, (∀ s : ℝ, x ≠ (0, s • a)) → ContDiffAt ℝ ∞ K x) ∧
      (∀ l (s t : ℝ), 0 ≤ t → ∃ s' t' : ℝ, K (0, s • a + t • m l) = (0, s' • p.1 + t' • p.2 l)) ∧
      ∃ (A A' : E3 →ₗ[ℝ] SpaceTime) (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)), IsNormalFrame a A ∧
        IsNormalFrame p.1 A' ∧ IsFuture L ∧ ∀ y, K ((0, a) + A y) = (0, p.1) + A' (radial L y) := by
  obtain ⟨A, hA⟩ := exists_isNormalFrame ha
  obtain ⟨Λ, hΛ⟩ := hA.exists_equiv ha
  obtain ⟨S, hS, hS0, hSa⟩ := exists_turn ha
  have hΛs (x : SpaceTime) : x = (Λ.symm x).1 • ((0 : ℝ), a) + A (Λ.symm x).2 := by
    rw [← hΛ, Λ.apply_symm_apply]
  -- the directions of the half-planes across the ray
  let d (p : Space × (Fin 3 → Space)) (l : Fin 3) : E3 := (Λ.symm ((0 : ℝ), S p.1 (p.2 l))).2
  let n (p : Space × (Fin 3 → Space)) (l : Fin 3) : E3 := ‖d p l‖⁻¹ • d p l
  have hd (l : Fin 3) : ContinuousAt (fun p => d p l) (a, m) := by
    have h1 : ContinuousAt (fun p : Space × (Fin 3 → Space) => S p.1 (p.2 l)) (a, m) :=
      (hS.comp (f := Prod.fst) (x := (a, m)) continuousAt_fst).clm_apply
        ((continuous_apply l).continuousAt.comp continuousAt_snd)
    exact (Λ.symm.continuous.continuousAt.comp (continuousAt_const.prodMk h1)).snd
  have hdm (l : Fin 3) : d (a, m) l = (Λ.symm (0, m l)).2 := by
    simp only [d, hS0, LinearIsometryEquiv.coe_refl, id_eq]
  have hd0 (l : Fin 3) : d (a, m) l ≠ 0 := fun h0 => hm l (Λ.symm (0, m l)).1 <| by
    have h1 := hΛs (0, m l)
    rw [← hdm, h0, map_zero, add_zero] at h1
    exact congrArg Prod.snd h1
  have hn : ContinuousAt n (a, m) := continuousAt_pi.2 fun l =>
    ((hd l).norm.inv₀ (norm_ne_zero_iff.2 (hd0 l))).smul (hd l)
  have hn1 {p : Space × (Fin 3 → Space)} {l : Fin 3} (h : d p l ≠ 0) : ‖n p l‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have hnne (k l : Fin 3) (hkl : k ≠ l) : n (a, m) k ≠ n (a, m) l := fun e => by
    set t := ‖d (a, m) l‖ * ‖d (a, m) k‖⁻¹ with ht
    refine hne k l hkl ((Λ.symm (0, m l)).1 - t * (Λ.symm (0, m k)).1) t (by positivity) ?_
    have h1 : d (a, m) l = t • d (a, m) k := by
      rw [ht, mul_smul]
      change _ = ‖d (a, m) l‖ • n (a, m) k
      rw [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hd0 l)), one_smul]
    have h2 := congrArg Prod.snd (hΛs (0, m l))
    have h3 := congrArg Prod.snd (hΛs (0, m k))
    rw [← hdm, h1, map_smul] at h2
    rw [← hdm] at h3
    simp only [Prod.snd_add, Prod.smul_snd] at h2 h3
    refine h2.trans ?_
    rw [eq_sub_of_add_eq' h3.symm]
    module
  obtain ⟨δ, hδ, hδ', hc⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 / 2 ∧
      δ * (1 + ‖(Λ : SpaceTime →L[ℝ] SpaceTime)‖₊ * (19 * δ) *
        ‖(Λ.symm : SpaceTime →L[ℝ] SpaceTime)‖₊) + ‖(Λ : SpaceTime →L[ℝ] SpaceTime)‖₊ * (19 * δ) *
        ‖(Λ.symm : SpaceTime →L[ℝ] SpaceTime)‖₊ ≤ η := by
    have h1 : ∀ᶠ δ : ℝ≥0 in 𝓝 0, δ * (1 + ‖(Λ : SpaceTime →L[ℝ] SpaceTime)‖₊ * (19 * δ) *
        ‖(Λ.symm : SpaceTime →L[ℝ] SpaceTime)‖₊) + ‖(Λ : SpaceTime →L[ℝ] SpaceTime)‖₊ * (19 * δ) *
        ‖(Λ.symm : SpaceTime →L[ℝ] SpaceTime)‖₊ < η :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hη)
    have h2 : ∀ᶠ δ : ℝ≥0 in 𝓝 0, δ < 1 / 2 := Iio_mem_nhds (by norm_num)
    obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
    exact ⟨δ, h3, h2.le, h1.le⟩
  have h1 := hn.eventually
    (eventually_exists_isFuture (fun l => hn1 (hd0 l)) hnne (NNReal.coe_pos.2 hδ))
  have h2 : ∀ᶠ p : Space × (Fin 3 → Space) in 𝓝 (a, m),
      ‖((S p.1).toContinuousLinearEquiv : Space →L[ℝ] Space) -
        ContinuousLinearMap.id ℝ Space‖ < δ := by
    have e : ((S a).toContinuousLinearEquiv : Space →L[ℝ] Space) =
        ContinuousLinearMap.id ℝ Space := by
      rw [hS0]
      rfl
    have h3 := (hS.comp (f := Prod.fst) (x := (a, m)) continuousAt_fst).eventually
      (Metric.ball_mem_nhds _ (NNReal.coe_pos.2 hδ))
    filter_upwards [h3] with p hp
    rwa [Function.comp_apply, Function.comp_apply, e, dist_eq_norm] at hp
  filter_upwards [h1, h2, continuousAt_fst.eventually hSa,
    eventually_all.2 fun l => (hd l).eventually_ne (hd0 l)] with p h1 h2 h3 h4 hp
  obtain ⟨L, hL, hLδ, hLn⟩ := h1 fun l => hn1 (h4 l)
  specialize h3 hp
  let K₀ : SpaceTime → SpaceTime := fun x => Λ ((Λ.symm x).1, radial L (Λ.symm x).2)
  let T : SpaceTime →L[ℝ] SpaceTime := (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((S p.1).symm.toContinuousLinearEquiv : Space →L[ℝ] Space)
  have hT (x : SpaceTime) : T x = (x.1, (S p.1).symm x.2) := rfl
  have hTa : T (0, a) = (0, p.1) := by rw [hT, ← h3, LinearIsometryEquiv.symm_apply_apply]
  have l1 : LipschitzWith (‖(Λ : SpaceTime →L[ℝ] SpaceTime)‖₊ * (19 * δ) *
      ‖(Λ.symm : SpaceTime →L[ℝ] SpaceTime)‖₊) fun x => K₀ x - x := by
    have e : (fun x => K₀ x - x) = Λ ∘ (fun y : E3 => ((0 : ℝ), y)) ∘
        (fun y => radial L y - y) ∘ Prod.snd ∘ Λ.symm := by
      funext x
      conv_lhs => rw [← Λ.apply_symm_apply x]
      simp only [K₀, Function.comp_apply, Λ.symm_apply_apply]
      rw [← map_sub]
      exact congrArg Λ (Prod.ext (sub_self _) rfl)
    rw [e]
    refine ((Λ : SpaceTime →L[ℝ] SpaceTime).lipschitz.comp ((LipschitzWith.prodMk_left 0).comp
      ((lipschitzWith_radial_sub hδ' hLδ.le).comp (LipschitzWith.prod_snd.comp
        (Λ.symm : SpaceTime →L[ℝ] SpaceTime).lipschitz)))).weaken (le_of_eq ?_)
    ring
  have l2 : LipschitzWith δ fun x => T x - x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have e : T x - x - (T y - y) = (0, (S p.1).symm (x - y).2 - (x - y).2) := by
      rw [show T x - x - (T y - y) = T (x - y) - (x - y) by rw [map_sub]; abel, hT]
      exact Prod.ext (sub_self _) rfl
    have h5 : ‖(S p.1).symm (x - y).2 - (x - y).2‖ = ‖S p.1 (x - y).2 - (x - y).2‖ := by
      rw [← (S p.1).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
    rw [dist_eq_norm, dist_eq_norm, e]
    refine (max_le (by simp) ?_ : ‖((0 : ℝ), (S p.1).symm (x - y).2 - (x - y).2)‖ ≤
      ‖S p.1 (x - y).2 - (x - y).2‖).trans ?_
    · exact h5.le
    · exact (ContinuousLinearMap.le_of_opNorm_le _ h2.le (x - y).2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le _) δ.coe_nonneg)
  refine ⟨fun x => T (K₀ x), ?_, fun r hr x => ?_, fun x hx => ?_, fun l s t ht => ?_,
    A, T.toLinearMap ∘ₗ A, L, hA, fun y => ?_, hL, fun y => ?_⟩
  · have e : (fun x => T (K₀ x) - x) = fun x => (T (x + (K₀ x - x)) - (x + (K₀ x - x))) +
        (K₀ x - x) := by
      funext x
      rw [add_sub_cancel]
      abel
    rw [e]
    exact ((l2.comp (LipschitzWith.id.add l1)).add l1).weaken hc
  · simp only [K₀, map_smul, Prod.smul_fst, Prod.smul_snd, radial_smul _ hr]
    rw [← Prod.smul_mk, map_smul, map_smul]
  · have h5 : (Λ.symm x).2 ≠ 0 := fun h0 => hx (Λ.symm x).1 <| by
      conv_lhs => rw [hΛs x, h0, map_zero, add_zero]
      exact Prod.ext (by simp) rfl
    have h6 : ContDiffAt ℝ ∞ (radial L) (Λ.symm x).2 :=
      (smoothNear_radial (IsFutureLorentz.null (L := L) hL) h5).self_of_nhds
    have h7 : ContDiffAt ℝ ∞ Λ.symm x := Λ.symm.contDiff.contDiffAt
    have h8 : ContDiffAt ℝ ∞ (fun x => radial L (Λ.symm x).2) x :=
      ContDiffAt.comp (g := radial L) x h6 h7.snd
    exact T.contDiff.contDiffAt.comp x (Λ.contDiff.contDiffAt.comp x (h7.fst.prodMk h8))
  · obtain ⟨c, hc0, hcl⟩ := hLn l
    have h5 : radial L (d (a, m) l) = ‖d (a, m) l‖ • n p l := by
      have h6 : d (a, m) l = ‖d (a, m) l‖ • n (a, m) l := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hd0 l)), one_smul]
      conv_lhs => rw [h6, radial_smul _ (norm_nonneg _)]
      congr 1
      rw [radial, hn1 (hd0 l)]
      change (1 / (L (1, n (a, m) l)).1) • (L (1, n (a, m) l)).2 = _
      rw [hcl]
      simp [smul_smul, hc0.ne']
    set μ := t * ‖d (a, m) l‖ * ‖d p l‖⁻¹ with hμ
    refine ⟨s + t * (Λ.symm (0, m l)).1 - μ * (Λ.symm (0, S p.1 (p.2 l))).1, μ, ?_⟩
    have h7 : Λ.symm (0, s • a + t • m l) = (s + t * (Λ.symm (0, m l)).1, t • d (a, m) l) := by
      have h8 : Λ.symm (0, a) = (1, 0) := by
        rw [ContinuousLinearEquiv.symm_apply_eq, hΛ, one_smul, map_zero, add_zero]
      have h9 : ((0 : ℝ), s • a + t • m l) = s • (0, a) + t • (0, m l) := by simp
      rw [h9, map_add, map_smul, map_smul, h8, hdm]
      refine Prod.ext ?_ ?_ <;> simp
    have h8 : A (d p l) =
        ((0 : ℝ), S p.1 (p.2 l)) - (Λ.symm (0, S p.1 (p.2 l))).1 • ((0 : ℝ), a) :=
      eq_sub_of_add_eq' (hΛs (0, S p.1 (p.2 l))).symm
    have h9 : T (0, S p.1 (p.2 l)) = (0, p.2 l) := by
      rw [hT, LinearIsometryEquiv.symm_apply_apply]
    have h10 : t • ‖d (a, m) l‖ • n p l = μ • d p l := by
      simp only [n, smul_smul, hμ, mul_assoc]
    simp only [K₀, h7, radial_smul _ ht, h5, hΛ, h10, map_add, map_smul, h8, map_sub, hTa, h9]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
    module
  · change ⟪p.1, (S p.1).symm (A y).2⟫ = 0 ∧ (A y).1 ^ 2 + ‖(S p.1).symm (A y).2‖ ^ 2 = ‖y‖ ^ 2
    rw [← (S p.1).inner_map_map, h3, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.norm_map]
    exact hA y
  · have h5 : Λ.symm ((0, a) + A y) = (1, y) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, hΛ, one_smul]
    simp only [K₀, h5, hΛ, one_smul, map_add, hTa]
    rfl

/-- **Small motions of a plane.**  A plane with a line in it is carried to one near it by a linear
map near the identity. -/
theorem eventually_exists_planeMotion {a m : Space} (hm : ‖m‖ = 1) (ha : ∀ t : ℝ, a ≠ t • m)
    {η : ℝ≥0} (hη : 0 < η) : ∀ᶠ p : Space × Space in 𝓝 (a, m), ∃ T : SpaceTime →L[ℝ] SpaceTime,
      LipschitzWith η (fun x => T x - x) ∧ T (0, m) = (0, p.2) ∧
        ∀ s t : ℝ, ∃ s' t' : ℝ, T (0, s • a + t • m) = (0, s' • p.1 + t' • p.2) := by
  -- the part of the first vector at right angles to the second
  let w (p : Space × Space) : Space := p.1 - ⟪p.1, p.2⟫ • p.2
  have hw0 : w (a, m) ≠ 0 := fun h => ha _ (sub_eq_zero.1 h)
  have hmm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  have hwm : ⟪w (a, m), m⟫ = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, hmm, mul_one, sub_self]
  have hww : ⟪w (a, m), w (a, m)⟫ ≠ 0 := (inner_self_ne_zero (𝕜 := ℝ)).2 hw0
  let D (p : Space × Space) : SpaceTime →L[ℝ] SpaceTime :=
    ((innerSL ℝ m).comp (ContinuousLinearMap.snd ℝ ℝ Space)).smulRight (0, p.2 - m) +
      ((innerSL ℝ (w (a, m))).comp (ContinuousLinearMap.snd ℝ ℝ Space)).smulRight
        (⟪w (a, m), w (a, m)⟫⁻¹ • (0, w p - w (a, m)))
  have hD : ContinuousAt D (a, m) := by
    refine continuousAt_clm_apply.2 fun x => ?_
    simp only [D, w, add_apply, ContinuousLinearMap.smulRight_apply]
    fun_prop
  have hDx (p : Space × Space) (x : Space) : D p (0, x) = (0, ⟪m, x⟫ • (p.2 - m) +
      (⟪w (a, m), x⟫ * ⟪w (a, m), w (a, m)⟫⁻¹) • (w p - w (a, m))) := by
    refine Prod.ext ?_ ?_ <;> simp [D, smul_smul]
  have h1 : ∀ᶠ p in 𝓝 (a, m), ‖D p‖₊ < η := by
    have hD0 : D (a, m) = 0 := ContinuousLinearMap.ext fun x => by
      refine Prod.ext ?_ ?_ <;> simp [D]
    exact hD.nnnorm.eventually_lt continuousAt_const (by simpa [hD0] using hη)
  filter_upwards [h1] with p hp
  refine ⟨ContinuousLinearMap.id ℝ SpaceTime + D p, ?_, ?_, fun s t => ?_⟩
  · simpa using (D p).lipschitz.weaken hp.le
  · rw [add_apply, ContinuousLinearMap.id_apply, hDx, hmm, hwm]
    exact Prod.ext (by simp) (by simp)
  · refine ⟨s, t + s * (⟪a, m⟫ - ⟪p.1, p.2⟫), ?_⟩
    have h2 : ⟪m, s • a + t • m⟫ = s * ⟪a, m⟫ + t := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hmm, real_inner_comm,
        mul_one]
    have h3 : ⟪w (a, m), s • a + t • m⟫ = s * ⟪w (a, m), w (a, m)⟫ := by
      have h4 : ⟪w (a, m), w (a, m)⟫ = ⟪w (a, m), a⟫ := by
        change ⟪w (a, m), a - ⟪a, m⟫ • m⟫ = _
        rw [inner_sub_right, real_inner_smul_right, hwm, mul_zero, sub_zero]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hwm, mul_zero, add_zero,
        h4]
    rw [add_apply, ContinuousLinearMap.id_apply, hDx, h2, h3, mul_inv_cancel_right₀ hww]
    refine Prod.ext (by simp) ?_
    simp only [w, Prod.snd_add]
    module

end WebFoams
