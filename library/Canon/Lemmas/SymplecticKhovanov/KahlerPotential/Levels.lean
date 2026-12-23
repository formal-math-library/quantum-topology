import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Moser
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Transport

/-!
# Levels for rescaled transport

In a family of complex submanifolds of a vector space with a proper Kähler potential, whose critical
points on the members over a path are bounded, high levels of the potential are above all critical
values, and the field of rescaled transport points inwards there, if the rescaling is large.  The
path and the potential may depend on parameters in a compact set.  The lines of the transport then
stay below the level, and along Liouville lines the potential grows at most exponentially.

## Main results

* `KahlerPotential.exists_isInwardAtLevel`
* `KahlerPotential.IsInwardAtLevel.apply_le`
* `KahlerPotential.apply_le_of_liouville`
-/

open EmbeddedKahler Function Set Filter Topology SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

noncomputable section

namespace KahlerPotential

section Curves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ}

/-- The metric `ω(v, i w)` is symmetric. -/
theorem kahlerForm_smul_I_comm (hΦ : ContDiff ℝ 2 Φ) (y v w : E) :
    kahlerForm Φ y v (Complex.I • w) = kahlerForm Φ y w (Complex.I • v) := by
  have h := hΦ.contDiffAt.isSymmSndFDerivAt (x := y) (by simp)
  simp only [kahlerForm_eq hΦ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  rw [h.eq v w, h.eq (Complex.I • w)]

theorem liouvilleForm_smul_I (y v : E) : liouvilleForm Φ y (Complex.I • v) = fderiv ℝ Φ y v := by
  simp [liouvilleForm, smul_smul]

/-- **Curves stay below the level** if they follow the rescaled field at the level. -/
theorem IsInwardAtLevel.apply_le {F : ℝ → Set E} {c σ : ℝ} (h : IsInwardAtLevel Φ F c σ)
    (hΦ : Differentiable ℝ Φ) {u V : ℝ → E} (hu : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ F s)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (V s) (Icc 0 1) s)
    (ho : ∀ s ∈ Icc (0 : ℝ) 1, Φ (u s) = c → ∀ w ∈ tangent (F s) (u s),
      kahlerForm Φ (u s) (V s) w + σ * liouvilleForm Φ (u s) w = 0) (h0 : Φ (u 0) ≤ c) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Φ (u s) ≤ c := by
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => Φ (u s)) (fderiv ℝ Φ (u s) (V s)) (Icc 0 1) s := fun s hs =>
    (hΦ (u s)).hasFDerivAt.comp_hasDerivWithinAt s (hV s hs)
  exact image_le_of_deriv_right_lt_deriv_boundary (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    h0 (fun s => hasDerivAt_const s c) (fun s hs h1 => h u hu s (Ico_subset_Icc_self hs) h1 (V s)
      (hV s (Ico_subset_Icc_self hs)) (ho s (Ico_subset_Icc_self hs) h1)) hs

/-- **The potential grows at most exponentially along Liouville lines** if the square of the norm of
its differential is at most the potential plus a constant. -/
theorem apply_le_of_liouville (hΦ : IsKahlerPotential Φ) {C : ℝ}
    (hC : ∀ y v, 0 ≤ Φ y + C ∧ fderiv ℝ Φ y v ^ 2 ≤ (Φ y + C) * levi Φ y v) {Y : Set E}
    (hY : ∀ y ∈ Y, ∀ v ∈ tangent Y y, Complex.I • v ∈ tangent Y y) {u V : ℝ → E} {r s a c : ℝ}
    (hu : ∀ t ∈ Icc r s, u t ∈ Y) (hV : ∀ t ∈ Icc r s, HasDerivWithinAt u (V t) (Icc r s) t)
    (ho : ∀ t ∈ Icc r s, Φ (u t) ≤ a → V t ∈ tangent Y (u t) ∧ ∀ w ∈ tangent Y (u t),
      kahlerForm Φ (u t) (V t) w = liouvilleForm Φ (u t) w) (hc : Φ (u r) ≤ c)
    (ha : (c + C + 1) * Real.exp (2 * (s - r)) ≤ a + C) {t : ℝ} (ht : t ∈ Icc r s) :
    Φ (u t) ≤ a := by
  have hd : ∀ t ∈ Icc r s,
      HasDerivWithinAt (fun t => Φ (u t)) (fderiv ℝ Φ (u t) (V t)) (Icc r s) t := fun t ht =>
    (hΦ.contDiff.differentiable (by simp) (u t)).hasFDerivAt.comp_hasDerivWithinAt t (hV t ht)
  have hc0 : 0 < c + C + 1 := by linarith [(hC (u r) 0).1]
  have hB : ∀ t ∈ Icc r s, (c + C + 1) * Real.exp (2 * (t - r)) - C ≤ a := fun t ht => by
    have h1 : Real.exp (2 * (t - r)) ≤ Real.exp (2 * (s - r)) :=
      Real.exp_le_exp.2 (by linarith [ht.2])
    linarith [mul_le_mul_of_nonneg_left h1 hc0.le]
  refine (image_le_of_deriv_right_lt_deriv_boundary (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (B := fun t => (c + C + 1) * Real.exp (2 * (t - r)) - C)
    (B' := fun t => (c + C + 1) * (Real.exp (2 * (t - r)) * 2)) (by simp; linarith) (fun t => ?_)
    (fun t ht h1 => ?_) ht).trans (hB t ht)
  · have h1 := ((((hasDerivAt_id t).sub_const r).const_mul 2).exp.const_mul (c + C + 1)).sub_const C
    simpa using h1
  · have ht' := Ico_subset_Icc_self ht
    have h1' : Φ (u t) = (c + C + 1) * Real.exp (2 * (t - r)) - C := h1
    obtain ⟨h2, h3⟩ := ho t ht' (h1'.trans_le (hB t ht'))
    have h4 := h3 _ (hY _ (hu t ht') _ h2)
    rw [liouvilleForm_smul_I, kahlerForm_self_smul_I (contDiff_infty.1 hΦ.contDiff 2)] at h4
    have h5 := (hC (u t) (V t)).2
    rw [h4] at h5
    have h6 : 0 < (c + C + 1) * Real.exp (2 * (t - r)) := by positivity
    have h7 : Φ (u t) + C = (c + C + 1) * Real.exp (2 * (t - r)) := by linarith
    rw [h7] at h5
    nlinarith

end Curves

variable {B W : Type*} {E Q : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {G : B × E → W} {O : Set B} {b : Q × ℝ → B}
  {Φ : Q → E → ℝ} {S : Set Q}

/-- The forms of a family of potentials are smooth in all parameters. -/
theorem exists_contDiff_kahlerForm [FiniteDimensional ℂ E] (hΦ : ContDiff ℝ ∞ (uncurry Φ)) :
    ∃ (η : Q × E → E →L[ℝ] ℝ) (Ω : Q × E → E →L[ℝ] E →L[ℝ] ℝ), ContDiff ℝ ∞ η ∧ ContDiff ℝ ∞ Ω ∧
      (∀ q y v, η (q, y) v = liouvilleForm (Φ q) y v) ∧
      (∀ p v w, Ω p v w = fderiv ℝ η p (0, v) w - fderiv ℝ η p (0, w) v) ∧
      ∀ q y v w, Ω (q, y) v w = kahlerForm (Φ q) y v w := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨η, hη, hηΦ, -⟩ := exists_potentialForm hΦ
  let D : Q × E → E →L[ℝ] E →L[ℝ] ℝ := fun p => (fderiv ℝ η p).comp (.inr ℝ Q E)
  have hD : ContDiff ℝ ∞ D := (hη.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  have h1 : ∀ v w, ContDiff ℝ ∞ fun p => D p v w := fun v w =>
    (hD.clm_apply contDiff_const).clm_apply contDiff_const
  refine ⟨η, fun p => D p - (D p).flip, hη, contDiff_clm_apply_iff.2 fun v =>
    contDiff_clm_apply_iff.2 fun w => (h1 v w).sub (h1 w v), hηΦ, fun _ _ _ => rfl,
    fun q y v w => ?_⟩
  have h2 : ∀ v w, fderiv ℝ (fun z => liouvilleForm (Φ q) z w) y v = D (q, y) v w := fun v w => by
    have h3 : HasFDerivAt (fun z => η (q, z) w) _ y :=
      ((hη.differentiable (by simp) (q, y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) q y)).clm_apply (hasFDerivAt_const w y)
    have h4 : (fun z => liouvilleForm (Φ q) z w) = fun z => η (q, z) w :=
      funext fun z => (hηΦ q z w).symm
    rw [h4, h3.fderiv]
    simp [D]
  rw [kahlerForm, h2, h2]
  rfl

omit [NormedSpace ℝ B] [InnerProductSpace ℂ E] [NormedSpace ℂ W] [NormedSpace ℝ Q] in
/-- The points of a family over a compact set where the potential is bounded form a compact set. -/
theorem isCompact_sublevel (hG : Continuous G) (hb : Continuous b) {J : Set ℝ} (hJ : IsCompact J)
    {a : ℝ} (hc : IsCompact {p : Q × E | p.1 ∈ S ∧ Φ p.1 p.2 ≤ a}) :
    IsCompact {p : (Q × ℝ) × E | (p.1.1 ∈ S ∧ Φ p.1.1 p.2 ≤ a) ∧ p.1.2 ∈ J ∧
      p.2 ∈ level G (b p.1)} := by
  convert ((hc.prod hJ).image (f := fun p : (Q × E) × ℝ => ((p.1.1, p.2), p.1.2))
    (by fun_prop)).inter_right (isClosed_singleton.preimage (f := fun p => G (b p.1, p.2))
      (by fun_prop) (t := {0})) using 1
  ext ⟨⟨q, s⟩, y⟩
  refine ⟨fun hp => ⟨⟨((q, y), s), ⟨hp.1, hp.2.1⟩, rfl⟩, hp.2.2⟩, ?_⟩
  rintro ⟨⟨p, hp, h1⟩, h2⟩
  simp only [Prod.mk.injEq] at h1
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
  exact ⟨hp.1, hp.2, h2⟩

variable [FiniteDimensional ℝ B] [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]

/-- **Levels.**  If the critical points of the potential on the members over the path are bounded,
there are arbitrarily high levels above all critical values at which the rescaled field points
inwards, if the rescaling is large. -/
theorem exists_isInwardAtLevel (h : IsTameFamily G O) (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hpos : ∀ q ∈ S, IsKahlerPotential (Φ q)) (hS : IsCompact S)
    (hc : ∀ a, IsCompact {p : Q × E | p.1 ∈ S ∧ Φ p.1 p.2 ≤ a}) (hb : ContDiff ℝ ∞ b)
    (hbO : ∀ q ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, b (q, s) ∈ O)
    (hR : ∃ R : ℝ, ∀ q ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (b (q, s)),
      (∀ v, slope G (b (q, s), y) v = 0 → fderiv ℝ (Φ q) y v = 0) → ‖y‖ ≤ R) (a : ℝ) :
    ∃ c σ₀ : ℝ, 0 < c ∧ a ≤ c ∧ 0 < σ₀ ∧ ∀ q ∈ S,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (b (q, s)),
        (∀ w ∈ tangent (level G (b (q, s))) y, fderiv ℝ (Φ q) y w = 0) → Φ q y < c) ∧
      ∀ σ ≥ σ₀, IsInwardAtLevel (Φ q) (fun s => level G (b (q, s))) c σ := by
  have := FiniteDimensional.proper ℂ E
  have hK : IsCompact (b '' S ×ˢ Icc 0 1) := (hS.prod isCompact_Icc).image hb.continuous
  have hKO : b '' S ×ˢ Icc 0 1 ⊆ O := image_subset_iff.2 fun p hp => hbO _ hp.1 _ hp.2
  obtain ⟨R, hR⟩ := hR
  obtain ⟨Λ, _, N, _, hL, -, -, -, hN⟩ := h.exists_isLift hK hKO
  have hdb : ContDiff ℝ ∞ fun p : Q × ℝ => fderiv ℝ b p (0, 1) :=
    (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hbp : ContDiff ℝ ∞ fun p : (Q × ℝ) × E => (b p.1, p.2) :=
    (hb.comp contDiff_fst).prodMk contDiff_snd
  have hqp : ContDiff ℝ ∞ fun p : (Q × ℝ) × E => (p.1.1, p.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hΦp : ContDiff ℝ ∞ fun p : (Q × ℝ) × E => Φ p.1.1 p.2 := hΦ.comp hqp
  obtain ⟨m, hm⟩ := (hS.prod (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  obtain ⟨c, hc0⟩ : ∃ c, c = |a| + |m| + 1 := ⟨_, rfl⟩
  have hcrit : ∀ q ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (b (q, s)),
      (∀ v, slope G (b (q, s), y) v = 0 → fderiv ℝ (Φ q) y v = 0) → Φ q y < c :=
    fun q hq s hs y hy h1 => by
      have h2 := (le_abs_self _).trans (hm (q, y) ⟨hq, mem_closedBall_zero_iff.2
        (hR q hq s hs y hy h1)⟩)
      simp only [uncurry] at h2
      rw [hc0]
      linarith [le_abs_self m, abs_nonneg a]
  -- the points of the level
  obtain ⟨T, hT, hTm⟩ : ∃ T : Set ((Q × ℝ) × E), IsCompact T ∧ ∀ p, p ∈ T ↔
      ((p.1.1 ∈ S ∧ Φ p.1.1 p.2 ≤ c) ∧ p.1.2 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ level G (b p.1)) ∧
        Φ p.1.1 p.2 = c :=
    ⟨_, (isCompact_sublevel h.contDiff.continuous hb.continuous isCompact_Icc (hc c)).inter_right
      (isClosed_eq hΦp.continuous continuous_const), fun _ => Iff.rfl⟩
  -- the Liouville field near the level
  obtain ⟨η, Ω, hη, hΩ, hηΦ, -, hΩΦ⟩ := exists_contDiff_kahlerForm hΦ
  have hη' : ∀ q y v, η (q, y) (Complex.I • v) = fderiv ℝ (Φ q) y v := fun q y v =>
    (hηΦ _ _ _).trans (liouvilleForm_smul_I y v)
  obtain ⟨U, Z, hU, hTU, hZ, hZv⟩ := exists_fibreField (K := T)
    (A := fun p : (Q × ℝ) × E => slope G (b p.1, p.2)) (Ω := fun p => Ω (p.1.1, p.2))
    (ℓ := fun p => η (p.1.1, p.2)) ((contDiff_slope h.contDiff h.differentiable).comp hbp)
    (hΩ.comp hqp) (hη.comp hqp)
    (fun p hp => h.surjective _ (hbO _ ((hTm p).1 hp).1.1.1 _ ((hTm p).1 hp).1.2.1) _
      ((hTm p).1 hp).1.2.2) fun p hp v _ hv => by
      rw [hΩΦ]
      exact (hpos _ ((hTm p).1 hp).1.1.1).pos _ _ hv
  have hZT : ContinuousOn Z T := hZ.continuousOn.mono hTU
  have hdΦ : Continuous fun p : (Q × ℝ) × E => fderiv ℝ (Φ p.1.1) p.2 :=
    (ContDiff.fderiv (f := fun (p : (Q × ℝ) × E) y => Φ p.1.1 y) (m := ∞) (n := ∞) (hΦ.comp
      (contDiff_fst.fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)).continuous
  obtain ⟨δ, hδ, hδT⟩ := hT.exists_forall_le' (a := 0)
    (f := fun p => fderiv ℝ (Φ p.1.1) p.2 (Z p)) (hdΦ.continuousOn.clm_apply hZT) fun p hp => by
      obtain ⟨h1, h2⟩ := hZv p (hTU hp)
      obtain ⟨⟨⟨hq, -⟩, hs, hy⟩, hyc⟩ := (hTm p).1 hp
      have h3 : slope G (b p.1, p.2) (Complex.I • Z p) = 0 := by rw [map_smul, h1, smul_zero]
      rw [← hη', ← h2 _ h3, hΩΦ]
      refine (hpos _ hq).pos _ _ fun h0 => (hcrit _ hq _ hs _ hy fun v hv => ?_).ne hyc
      rw [← hη', ← h2 _ (by rw [map_smul, hv, smul_zero]), h0, map_zero, zero_apply]
  let V₀ : (Q × ℝ) × E → E := fun p => Λ (b p.1, p.2) (fderiv ℝ b p.1 (0, 1))
  have hV₀ : Continuous V₀ := (hL.contDiff_lift.continuous.comp hbp.continuous).clm_apply
    (hdb.continuous.comp continuous_fst)
  obtain ⟨M, hM⟩ := hT.exists_bound_of_continuousOn
    (f := fun p => fderiv ℝ (Φ p.1.1) p.2 (V₀ p) - Ω (p.1.1, p.2) (V₀ p) (Complex.I • Z p))
    ((hdΦ.clm_apply hV₀).continuousOn.sub (((hΩ.continuous.comp hqp.continuous).clm_apply
      hV₀).continuousOn.clm_apply (hZT.const_smul Complex.I)))
  refine ⟨c, (|M| + 1) / δ, by rw [hc0]; positivity, ?_, by positivity, fun q hq =>
    ⟨fun s hs y hy h1 => hcrit q hq s hs y hy fun v hv =>
      h1 v ((h.mem_tangent_iff (hbO q hq s hs) hy v).2 hv), ?_⟩⟩
  · rw [hc0]
    linarith [le_abs_self a, abs_nonneg m]
  intro σ hσ u hu s hs hus V hV ho
  have hp : ((q, s), u s) ∈ T := (hTm _).2 ⟨⟨⟨hq, hus.le⟩, hs, hu s hs⟩, hus⟩
  obtain ⟨h1, h2⟩ := hZv _ (hTU hp)
  have hβ : HasDerivAt (fun t => b (q, t)) (fderiv ℝ b (q, s) (0, 1)) s :=
    HasFDerivAt.comp_hasDerivAt_of_eq s (hb.differentiable (by simp) (q, s)).hasFDerivAt
      ((hasDerivAt_const s q).prodMk (hasDerivAt_id s)) rfl
  -- the velocity differs from the flat lift by a vector of the fibre
  have h3 : slope G (b (q, s), u s) (V - V₀ ((q, s), u s)) = 0 := by
    have h4 := fderiv_velocity h.contDiff (uniqueDiffOn_Icc zero_lt_one s hs) hs hu
      hβ.hasDerivWithinAt hV
    have h5 := hL.fderiv_lift _ (hN _ (mem_image_of_mem b (mk_mem_prod hq hs)) _ (hu s hs))
      (fderiv ℝ b (q, s) (0, 1))
    rw [← fderiv_inr h.contDiff h.differentiable, show ((0, V - V₀ ((q, s), u s)) : B × E) =
      (fderiv ℝ b (q, s) (0, 1), V) - (fderiv ℝ b (q, s) (0, 1), V₀ ((q, s), u s)) from by simp,
      map_sub, h4, h5, sub_zero]
  have h4 := h2 (Complex.I • (V - V₀ ((q, s), u s))) (by rw [map_smul, h3, smul_zero])
  have h5 : slope G (b (q, s), u s) (Complex.I • Z ((q, s), u s)) = 0 := by
    rw [map_smul, h1, smul_zero]
  have h6 := ho _ ((h.mem_tangent_iff (hbO q hq s hs) (hu s hs) _).2 h5)
  have h7 := hδT _ hp
  have h8 := hM _ hp
  rw [hη', hΩΦ, kahlerForm_smul_I_comm (contDiff_infty.1 (hpos q hq).contDiff 2), ← hΩΦ, map_sub,
    sub_apply, map_sub] at h4
  rw [← hΩΦ, liouvilleForm_smul_I] at h6
  have h9 := (le_abs_self _).trans (h8.trans (le_abs_self M))
  have h10 : |M| + 1 ≤ σ * δ := (div_le_iff₀ hδ).1 hσ
  have h11 := mul_le_mul_of_nonneg_left h7 ((by positivity : 0 ≤ (|M| + 1) / δ).trans hσ)
  simp only at h4 h9 h11
  linarith

end KahlerPotential
