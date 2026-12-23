/-
The puncture relation for the classical values of bands.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcReverse
import Canon.Lemmas.Skein.RogerYang.Classical.PunctureLift

/-!
# The puncture relation for classical values

At a puncture `v` of horocycle length `h` the classical values of arcs and knots satisfy two
identities.  For two arcs along the strands of a puncture ball with end vectors `a`, `b` at their
far ends and the vector `u` of the model at `v`, the two joined arcs have as determinants those of
`a`, `b` and of `a` turned once around `v`, whose sum is `h` times the product of those with `u`.
For one arc whose lift carries `u` to `M u`, the two closed bands have the traces of `M` and of
`M` turned once, whose sum is `h` times the determinant of `u` and `M u`.  The signs of the frames
agree, so a product of band values satisfies the puncture-skein relation with the factor `h`.

## Main statements

* `Skein.RogerYang.Classical.arcBandValue_join`: two arcs joined at a puncture.
* `Skein.RogerYang.Classical.arcBandValue_close`: one arc closed at a puncture.
* `Skein.RogerYang.Classical.linkValue_puncture`: the puncture relation.
-/

open scoped Manifold ContDiff MatrixGroups Topology
open UpperHalfPlane Set Topology Filter Teichmuller Skein.FrameSign
open Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Classical

/-- Signs come out of determinants. -/
theorem vecDet_units_smul (a b : ℤˣ) (x y : ℝ × ℝ) :
    vecDet ((a : ℤ) • x) ((b : ℤ) • y) = ((a : ℤ) : ℝ) * ((b : ℤ) : ℝ) * vecDet x y := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [vecDet] <;> ring

/-- A matrix commutes with signs. -/
theorem mobVec_units_smul (A : SL(2, ℝ)) (a : ℤˣ) (x : ℝ × ℝ) :
    mobVec A ((a : ℤ) • x) = (a : ℤ) • mobVec A x := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp [mobVec_neg]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)} {v : Puncture ι}

omit [TopologicalSpace S] in
/-- Lifted curves that agree near the start have the same end vectors. -/
theorem EndModel.HasEndVec.congr {h : ℝ} {E : EndModel ι j N p Γ v h} {α α' : ℝ → ℍ} {ψ a : ℝ}
    {u : ℝ × ℝ} (hu : E.HasEndVec α ψ a u) {b : ℝ} (hb : 0 < b)
    (e : ∀ t ∈ Ioc 0 b, α' t = α t) : E.HasEndVec α' ψ a u := by
  have h := hu.smul (α' := α') Γ.one_mem hb fun t ht => (e t ht).trans (one_smul _ _).symm
  rwa [mobVec_one] at h

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

omit [T2Space Sbar] [TopologicalSpace S] in
/-- An arc that starts along a strand starts horizontally, with the velocity of the strand. -/
theorem strandEnd_start {h : ℝ} {E : EndModel ι j N p Γ v h}
    (hB : IsPunctureBall o (range ι)ᶜ v.1 φ) {A : ℝ × ℝ → Sbar × ℝ}
    (hA : IsLinkParam (range ι)ᶜ Fin.elim0 fun _ : Fin 1 => A) {lam e : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) (1 / 4)) (hu : IsStrandEnd φ e lam A) {ψ s : ℝ} (hs : 0 < s)
    (hd : HasDerivWithinAt
      (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v.1 (φ !₂[-e * t, 0, 0]).1)
      (s • planeDir E.coord ψ) (Icc 0 1) 0) :
    v.1 = (A (0, 0)).1 ∧ endSlope A 0 = 0 ∧
      rectFrame (thickenedParallelization (𝓡 2) j N) A (0, 0) =
        punctureFrame j N v.1 E.coord ψ 0 := by
  obtain ⟨-, -, hsA, -⟩ := id hA
  have hl1 : lam ≤ 1 := by linarith [hlam.2]
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := core_mem_bandRect (left_mem_Icc.2 zero_le_one)
  have hA0 : (A (0, 0)).1 = v.1 := by
    rw [hu _ h00 hlam.1.le]
    exact hB.fst_axis (by simp) (by simp)
  -- the velocity
  set c := 5 / 2 / lam
  have hc : 0 < c := div_pos (by norm_num) hlam.1
  have hcore : (coreVelocity A 0).1 = (c * s) • planeDir E.coord ψ := by
    set δ := lam * (2 / 5)
    have hδ : 0 < δ := by simp only [δ]; linarith [hlam.1]
    have hcδ : c * δ = 1 := by simp only [c, δ]; field_simp [hlam.1.ne']
    have hδl : δ ≤ lam := by simp only [δ]; linarith [hlam.1]
    have h1 := (hasDerivWithinAt_chart_core (hsA 0) (c := id) (hasDerivWithinAt_id _ _)
      (mapsTo_id _)).mono (Icc_subset_Icc_right (hδl.trans hl1))
    simp only [id_eq, one_smul, hA0] at h1
    have h2 := (show HasDerivWithinAt _ _ (Icc (0 : ℝ) 1) (c * 0) by rwa [mul_zero]).scomp (0 : ℝ)
      ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 δ)).const_mul c) fun t ht =>
        ⟨mul_nonneg hc.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans hcδ.le⟩
    have h3 := h1.congr_of_mem (f₁ := (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v.1
        (φ !₂[-e * t, 0, 0]).1) ∘ fun t => c * id t) (fun t ht => by
      simp only [Function.comp_apply, id_eq]
      rw [hu (t, 0) (core_mem_bandRect ⟨ht.1, (ht.2.trans hδl).trans hl1⟩) (ht.2.trans hδl),
        hB.fst_eq (strandPoint e (5 / 2 / lam * t, 0))]
      simp [c]) (left_mem_Icc.2 hδ.le)
    rw [(uniqueDiffOn_Icc hδ 0 (left_mem_Icc.2 hδ.le)).eq_deriv _ h3 h2, mul_one, smul_smul]
  have hsnd : (coreVelocity A 0).2 = 0 := by
    obtain ⟨P, r, -, hD⟩ := hB.exists_mfderiv
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_strandPoint e (c * 0, 0)
    have hP := hL.comp (f := fun q : ℝ × ℝ => (c * q.1, q.2)) ((0, 0) : ℝ × ℝ)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul c).prodMk
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    refine (congrArg Prod.snd ((mfderivWithin_of_eqOn_comp hB.1.1 (hsA 0) le_rfl hlam.1 hl1
      (left_mem_Icc.2 hlam.1.le) (P := fun q => strandPoint e (c * q.1, q.2)) hP.differentiableAt
      (fun q hq => hu q ⟨⟨hq.1.1, hq.1.2.trans hl1⟩, hq.2⟩ hq.1.2) (1, 0)).trans
        (hD _ _))).trans ?_
    have e2 : (fderiv ℝ (fun q => strandPoint e (c * q.1, q.2)) ((0, 0) : ℝ × ℝ) (1, 0)).ofLp 2 =
        0 := by
      rw [show fderiv ℝ (fun q => strandPoint e (c * q.1, q.2)) ((0, 0) : ℝ × ℝ) = _ from
        hP.fderiv]
      simp [(hLv (c, 0)).2]
    simp [e2]
  have hslope : endSlope A 0 = 0 := by rw [endSlope, hsnd, zero_div]
  exact ⟨hA0.symm, hslope, by rw [rectFrame_end hA (Or.inl rfl) (mul_pos hc hs) hcore, hA0, hslope]⟩

omit [T2Space Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- Two lifts of one curve on a preconnected set differ by an element of the group. -/
theorem IsSpinGroup.exists_smul_eqOn (hΓ : IsSpinGroup ι j N p Γ) (hι : Function.Injective ι)
    {T : Set ℝ} (hT : IsPreconnected T) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {α β : ℝ → ℍ}
    (hα : ContinuousOn α T) (hβ : ContinuousOn β T) (h : ∀ t ∈ T, ι (p (α t)) = ι (p (β t))) :
    ∃ K ∈ Γ, ∀ t ∈ T, β t = K • α t := by
  have hU := hΓ.isUniformization
  obtain ⟨K, hK, hK0⟩ := (hU.2.2.2 _ _).1 (hι (h t₀ ht₀))
  exact ⟨K, hK, (isCoveringMap_of_orbits Γ p hU.2.1 hU.2.2.1 hU.2.2.2).eqOn_of_comp_eqOn hT hβ
    ((continuous_const_smul K).comp_continuousOn hα) (fun t ht => by
      simp only [Function.comp_apply]
      rw [hU.apply_smul hK, hι (h t ht)]) ht₀ hK0.symm⟩

omit [T2Space Sbar] [TopologicalSpace S] in
/-- The point over the lift at a point of a ray of angle `0` or `π`. -/
theorem lift_ray {σ : ℝ} {Φ : ℂ → ℍ} (hB : IsPunctureBall o (range ι)ᶜ v.1 φ)
    (hΦ : ∀ w : ℂ, w.re ≤ Real.log 3 → ι (p (Φ w)) = (φ (ballPoint σ (Complex.exp w))).1)
    {e x : ℝ} (hex : e = 1 ∧ x = Real.pi ∨ e = -1 ∧ x = 0) {y : ℝ} (hy : y ∈ Ioc 0 (5 / 2)) :
    ι (p (Φ ((Real.log y : ℂ) + (x : ℂ) * Complex.I))) = (φ (strandPoint e (y, 0))).1 := by
  rw [hΦ _ (by simpa using Real.log_le_log hy.1 (by linarith [hy.2] : y ≤ 3)),
    hB.fst_eq (strandPoint e (y, 0)), Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hy.1]
  rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Complex.exp_pi_mul_I]
    simp [ballPoint]
  · simp [ballPoint]

/-- **The lift of an arc that starts along a strand**, following the lift of the disc there. -/
theorem exists_lift_strandEnd {h : Puncture ι → ℝ} (E : ∀ v, EndModel ι j N p Γ v (h v))
    (hι : IsEmbedding ι) (hfin : (range ι)ᶜ.Finite) (hΓ : IsSpinGroup ι j N p Γ)
    (hB : IsPunctureBall o (range ι)ᶜ v.1 φ) {σ : ℝ} (Φ : C(ℂ, ℍ))
    (hΦ : ∀ w : ℂ, w.re ≤ Real.log 3 → ι (p (Φ w)) = (φ (ballPoint σ (Complex.exp w))).1)
    {A : ℝ × ℝ → Sbar × ℝ} (hA : IsLinkParam (range ι)ᶜ Fin.elim0 fun _ : Fin 1 => A)
    {lam e x : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (1 / 4)) (hu : IsStrandEnd φ e lam A)
    (hex : e = 1 ∧ x = Real.pi ∨ e = -1 ∧ x = 0) :
    ∃ (α : ℝ → ℍ) (v₁ : Puncture ι) (θ₁ : ℝ) (m : ℝ × ℝ), ContinuousOn α (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = (A (t, 0)).1) ∧
      (∀ t ∈ Ioc 0 lam,
        α t = Φ ((Real.log (5 / 2 / lam * t) : ℂ) + (x : ℂ) * Complex.I)) ∧
      v₁.1 = (A (1, 0)).1 ∧
      (∀ ψ a, (E v₁).HasEndVec (fun t => α (1 - t)) ψ a
        (((punctureSign j N v₁.1 (E v₁).coord (θ₁ + ψ) a : ℤˣ) : ℤ) • m)) ∧
      rectFrame (thickenedParallelization (𝓡 2) j N) A (1, 0) =
        punctureFrame j N v₁.1 (E v₁).coord (θ₁ + Real.pi) (endSlope A 1) := by
  obtain ⟨-, -, hsA, -⟩ := id hA
  obtain ⟨_, v₁, _, θ₁, _, M₁, -, -, -, -, H⟩ := exists_isArcData_family (E := E) hι hfin hΓ
    (B := fun _ => A) ((hsA 0).comp (f := fun q : ℝ × ℝ × ℝ => q.2)
      contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) fun _ _ => hA
  obtain ⟨-, e₁, ⟨α, hα, hp, -, g₁⟩, -, hF₁⟩ := H 0 (left_mem_Icc.2 zero_le_one)
  have hl1 : lam < 1 := by linarith [hlam.2]
  set c := 5 / 2 / lam
  have hc : 0 < c := div_pos (by norm_num) hlam.1
  have hT : Ioc 0 lam ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hl1⟩
  have hct : ∀ t ∈ Ioc 0 lam, c * t ∈ Ioc (0 : ℝ) (5 / 2) := fun t ht =>
    ⟨mul_pos hc ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq
      (div_mul_cancel₀ _ hlam.1.ne')⟩
  obtain ⟨K, hK, hKe⟩ := hΓ.exists_smul_eqOn hι.injective isPreconnected_Ioc
    (right_mem_Ioc.2 hlam.1) (hα.mono hT)
    (β := fun t => Φ ((Real.log (c * t) : ℂ) + (x : ℂ) * Complex.I))
    (Φ.continuous.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
      ((Continuous.continuousOn (by fun_prop)).log fun t ht => (hct t ht).1.ne')).add
        continuousOn_const))
    fun t ht => by
      rw [hp t (hT ht), lift_ray hB hΦ hex (hct t ht),
        hu (t, 0) (core_mem_bandRect (Ioo_subset_Icc_self (hT ht))) ht.2]
  refine ⟨fun t => K • α t, v₁, θ₁ 0, mobVec (K * M₁) (E v₁).vec,
    (continuous_const_smul K).comp_continuousOn hα, fun t ht => ?_, fun t ht => (hKe t ht).symm,
    e₁, fun ψ a => ?_, hF₁⟩
  · rw [hΓ.isUniformization.apply_smul hK, hp t ht]
  · have := (g₁ ψ a).smul hK (α' := fun t => K • α (1 - t)) one_pos fun t _ => rfl
    rwa [mobVec_units_smul, ← mobVec_mul] at this

variable {h : Puncture ι → ℝ} {E : ∀ v, EndModel ι j N p Γ v (h v)}

omit [T2Space Sbar] [TopologicalSpace S] in
/-- The point over the logarithm along a turning ribbon. -/
theorem lift_turnLog {σ η : ℝ} {Φ : ℂ → ℍ} (hη : η = 1 ∨ η = -1)
    (hB : IsPunctureBall o (range ι)ᶜ v.1 φ)
    (hΦ : ∀ w : ℂ, w.re ≤ Real.log 3 → ι (p (Φ w)) = (φ (ballPoint σ (Complex.exp w))).1)
    {y : ℝ} (hy : |y| ≤ 5 / 2) :
    ι (p (Φ (turnLog η y))) = (φ (resolutionPoint (σ * η) (y, 0))).1 := by
  rw [hΦ _ (re_turnLog_le hη hy), exp_turnLog hη, hB.fst_eq (resolutionPoint (σ * η) (y, 0))]
  simp [ballPoint, mul_assoc]

/-- **Two arcs joined at a puncture.** -/
theorem arcBandValue_join (hι : IsEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hΓ : IsSpinGroup ι j N p Γ)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hh : 0 < h v) {lam : ℝ} {A₁ A₂ : ℝ × ℝ → Sbar × ℝ}
    (hB : IsPunctureBall o (range ι)ᶜ v.1 φ) (hlam : lam ∈ Ioc (0 : ℝ) (1 / 4))
    (h₁ : IsLinkParam (range ι)ᶜ Fin.elim0 fun _ : Fin 1 => A₁)
    (h₂ : IsLinkParam (range ι)ᶜ Fin.elim0 fun _ : Fin 1 => A₂)
    (hu : IsStrandEnd φ 1 lam A₁) (hl : IsStrandEnd φ (-1) lam A₂)
    (hres : ∀ e : ℝ, |e| = 1 → IsLinkParam (range ι)ᶜ Fin.elim0
      fun _ : Fin 1 => resolutionArc φ lam e A₁ A₂) :
    (h v : ℂ) * (arcBandValue E A₁ * arcBandValue E A₂) =
      arcBandValue E (resolutionArc φ lam 1 A₁ A₂) +
        arcBandValue E (resolutionArc φ lam (-1) A₁ A₂) := by
  obtain ⟨σ, θ, Φ, hσ, hΦ, hturn, hray⟩ := (E v).exists_punctureLift hι hΓ hB
  obtain ⟨⟨s₁, hs₁, hd₁⟩, he₁⟩ := hray (-1) Real.pi (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨⟨s₂, hs₂, hd₂⟩, he₂⟩ := hray 1 0 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨o₁, hsl₁, hF₁⟩ := strandEnd_start hB h₁ hlam hu hs₁ hd₁
  obtain ⟨o₂, hsl₂, -⟩ := strandEnd_start hB h₂ hlam hl hs₂ (by simpa using hd₂)
  obtain ⟨α₁, v₁, θ₁, m₁, hα₁, hp₁, hα₁0, hv₁, hm₁, hF₁'⟩ :=
    exists_lift_strandEnd E hι hfin hΓ hB Φ hΦ h₁ hlam hu (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨α₂, v₂, θ₂, m₂, hα₂, hp₂, hα₂0, hv₂, hm₂, -⟩ :=
    exists_lift_strandEnd E hι hfin hΓ hB Φ hΦ h₂ hlam hl (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨-, -, hsA₁, -⟩ := id h₁
  obtain ⟨-, -, hsA₂, -⟩ := id h₂
  set τ := thickenedParallelization (𝓡 2) j N
  set κ := (E v).coord
  set c := 5 / 2 / lam
  have hc : 0 < c := div_pos (by norm_num) hlam.1
  have hcl : c * lam = 5 / 2 := div_mul_cancel₀ _ hlam.1.ne'
  have hcl1 : c * (lam * (2 / 5)) = 1 := by rw [← mul_assoc, hcl]; norm_num
  set ε₁ := punctureSign j N v.1 κ (θ + Real.pi) 0
  set ε₂ := punctureSign j N v.1 κ θ 0
  set y₁ := punctureSign j N v₁.1 (E v₁).coord (θ₁ + Real.pi) (endSlope A₁ 1)
  set y₂ := punctureSign j N v₂.1 (E v₂).coord (θ₂ + Real.pi) (endSlope A₂ 1)
  set S₁ := seg (fun t => rectFrame τ A₁ (t, 0)) 0 1
  set S₂ := seg (fun t => rectFrame τ A₂ (t, 0)) 0 1
  -- the two arcs
  have hd : IsArcData E A₁ (((ε₁ : ℤ) • (E v).vec), ((y₁ : ℤ) • m₁)) := by
    refine ⟨α₁, v, v₁, o₁, hv₁, hα₁, hp₁, ?_, hm₁ _ _⟩
    rw [hsl₁]
    simpa using (he₁ c hc 0 0).congr hlam.1 hα₁0
  have hd' : IsArcData E A₂ (((ε₂ : ℤ) • (E v).vec), ((y₂ : ℤ) • m₂)) := by
    refine ⟨α₂, v, v₂, o₂, hv₂, hα₂, hp₂, ?_, hm₂ _ _⟩
    rw [hsl₂]
    simpa using (he₂ c hc 0 0).congr hlam.1 hα₂0
  -- the half turns
  have hH₀ : halfTurnSign (rectFrame τ A₁ (0, 0)) = ε₁ * ε₂ := by
    have e := punctureSign_add_pi (hj v.1) (hN v.1) (E v).coord_pos θ 0
    rw [hF₁, punctureFrame_add_pi (hj _) (hN _), halfTurnSign_rot]
    simp only [ε₁, ε₂, e, κ, neg_zero, neg_mul, mul_assoc, Int.units_mul_self, mul_one]
  have hH₁ : punctureSign j N v₁.1 (E v₁).coord θ₁ (-endSlope A₁ 1) =
      halfTurnSign (rectFrame τ A₁ (1, 0)) * y₁ := by
    have e := punctureSign_add_pi (hj v₁.1) (hN v₁.1) (E v₁).coord_pos θ₁ (endSlope A₁ 1)
    rw [hF₁', punctureFrame_add_pi (hj _) (hN _), halfTurnSign_rot]
    simp only [y₁, e, neg_mul_neg, ← mul_assoc, Int.units_mul_self, one_mul]
  -- one resolution
  have key : ∀ η : ℝ, η = 1 ∨ η = -1 → ∀ g ∈ Γ,
      (∀ w : ℝ, Φ ((w : ℂ) + ((η * Real.pi : ℝ) : ℂ) * Complex.I) =
        g • Φ ((w : ℂ) + (Real.pi : ℂ) * Complex.I)) →
      arcBandValue E (resolutionArc φ lam (σ * η) A₁ A₂) =
        (((halfTurnSign (rectFrame τ A₁ (0, 0)) * S₁ * S₂ * y₁ * y₂ : ℤˣ) : ℤ) : ℂ) *
          ((vecDet (mobVec g m₁) m₂ : ℝ) : ℂ) := by
    intro η hη g hg hgΦ
    have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
    have he : |σ * η| = 1 := by rcases hσ with rfl | rfl <;> rcases hη with rfl | rfl <;> simp
    have hR := hres _ he
    obtain ⟨-, -, hsR, -⟩ := id hR
    set R := resolutionArc φ lam (σ * η) A₁ A₂
    set p₁ := (1 - lam) / 2
    set p₂ := (1 + lam) / 2
    set αR : ℝ → ℍ := fun t => if t ≤ p₁ then g • α₁ (1 - 2 * t)
      else if t < p₂ then Φ (turnLog η (c * (2 * t - 1))) else α₂ (2 * t - 1)
    have hL : ∀ t ∈ Ioo (0 : ℝ) 1, 2 * t - 1 < -(lam * (2 / 5)) →
        αR t = g • α₁ (1 - 2 * t) := fun t _ ht' => by
      simp only [αR]
      split_ifs with h h'
      · rfl
      · have hm : 1 - 2 * t ∈ Ioc 0 lam := ⟨by linarith [hlam.1], by
          simp only [p₁] at h; linarith⟩
        have hy : c * (2 * t - 1) ≤ -1 := by
          have := mul_le_mul_of_nonneg_left ht'.le hc.le
          rwa [mul_neg, hcl1] at this
        rw [turnLog_of_le hη hy, hgΦ, hα₁0 _ hm]
        congr 5
        ring_nf
      · exact absurd (by simp only [p₂]; linarith [hlam.1] : t < p₂) h'
    have hM : ∀ t, |2 * t - 1| < lam → αR t = Φ (turnLog η (c * (2 * t - 1))) := fun t ht' => by
      obtain ⟨ha, hb⟩ := abs_lt.1 ht'
      simp only [αR, p₁, p₂]
      rw [if_neg (by linarith), if_pos (by linarith)]
    have hRt : ∀ t ∈ Ioo (0 : ℝ) 1, lam * (2 / 5) < 2 * t - 1 → αR t = α₂ (2 * t - 1) :=
      fun t _ ht' => by
      simp only [αR]
      split_ifs with h h'
      · exact absurd h (by simp only [p₁]; linarith [hlam.1])
      · have hm : 2 * t - 1 ∈ Ioc 0 lam := ⟨by linarith [hlam.1], by
          simp only [p₂] at h'; linarith⟩
        have hy : 1 ≤ c * (2 * t - 1) := hcl1.symm.le.trans
          (mul_le_mul_of_nonneg_left ht'.le hc.le)
        rw [turnLog_of_one_le hη hy, hα₂0 _ hm]
        simp [c]
      · rfl
    have hcover : ∀ t : ℝ, 2 * t - 1 < -(lam * (2 / 5)) ∨ |2 * t - 1| < lam ∨
        lam * (2 / 5) < 2 * t - 1 := fun t => by
      rcases lt_or_ge (|2 * t - 1|) lam with h | h
      · exact Or.inr (Or.inl h)
      · rcases le_abs.1 h with h | h
        · exact Or.inr (Or.inr (by linarith [hlam.1]))
        · exact Or.inl (by linarith [hlam.1])
    have hcont : ContinuousOn αR (Ioo 0 1) := fun t ht => by
      refine ContinuousAt.continuousWithinAt ?_
      rcases hcover t with h | h | h
      · refine (((continuous_const_smul g).continuousAt.comp ((hα₁.continuousAt (Ioo_mem_nhds
          (by linarith [hlam.1]) (by linarith [ht.1]))).comp
            (f := fun t : ℝ => 1 - 2 * t) (by fun_prop)))).congr ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2,
          (isOpen_Iio.preimage (by fun_prop : Continuous fun y : ℝ => 2 * y - 1)).mem_nhds
            (mem_Iio.2 h)] with y hy hy'
        exact (hL y hy hy').symm
      · refine (Φ.continuous.comp ((continuous_turnLog hη0).comp
          (by fun_prop : Continuous fun t : ℝ => c * (2 * t - 1)))).continuousAt.congr ?_
        filter_upwards [(isOpen_Iio.preimage
          (by fun_prop : Continuous fun y : ℝ => |2 * y - 1|)).mem_nhds (mem_Iio.2 h)] with y hy
        exact (hM y hy).symm
      · refine ((hα₂.continuousAt (Ioo_mem_nhds (by linarith [hlam.1])
          (by linarith [ht.2]))).comp (f := fun t : ℝ => 2 * t - 1) (by fun_prop)).congr ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2,
          (isOpen_Ioi.preimage (by fun_prop : Continuous fun y : ℝ => 2 * y - 1)).mem_nhds
            (mem_Ioi.2 h)] with y hy hy'
        exact (hRt y hy hy').symm
    have hlift : ∀ t ∈ Ioo (0 : ℝ) 1, ι (p (αR t)) = (R (t, 0)).1 := fun t ht => by
      have hm := core_mem_bandRect (Ioo_subset_Icc_self ht)
      rcases hcover t with h | h | h
      · rw [hL t ht h, hΓ.isUniformization.apply_smul hg,
          hp₁ _ ⟨by linarith [hlam.1], by linarith [ht.1]⟩]
        simp only [R, hu.resolutionArc_left hlam hm h.le]
      · rw [hM t h, lift_turnLog hη hB hΦ ?_]
        · simp only [R, resolutionArc_middle (p := ((t, 0) : ℝ × ℝ)) h.le, c]
        · rw [abs_mul, abs_of_pos hc]
          exact (mul_le_mul_of_nonneg_left h.le hc.le).trans_eq hcl
      · rw [hRt t ht h, hp₂ _ ⟨by linarith [hlam.1], by linarith [ht.2]⟩]
        simp only [R, hl.resolutionArc_right hlam hm h.le]
    have hp₁0 : 0 < p₁ := by simp only [p₁]; linarith [hlam.2]
    have hp₂1 : p₂ < 1 := by simp only [p₂]; linarith [hlam.2]
    have hmL : ∀ y ∈ Icc 0 p₁, 1 + -2 * y ∈ Icc (0 : ℝ) 1 := fun y hy => by
      simp only [p₁] at hy
      constructor <;> linarith [hy.1, hy.2, hlam.1]
    have hmR : ∀ y ∈ Icc p₂ 1, -1 + 2 * y ∈ Icc (0 : ℝ) 1 := fun y hy => by
      simp only [p₂] at hy
      constructor <;> linarith [hy.1, hy.2, hlam.1]
    have heL : ∀ q ∈ Icc 0 p₁ ×ˢ Icc (-1 : ℝ) 1, R q = A₁ (1 + -2 * q.1, q.2) := fun q hq => by
      simp only [p₁] at hq
      refine (hu.resolutionArc_left hlam
        ⟨⟨hq.1.1, by linarith [hq.1.2, hlam.1]⟩, hq.2⟩ ?_).trans ?_
      · linarith [hq.1.2, hlam.1]
      · ring_nf
    have heR : ∀ q ∈ Icc p₂ 1 ×ˢ Icc (-1 : ℝ) 1, R q = A₂ (-1 + 2 * q.1, q.2) := fun q hq => by
      simp only [p₂] at hq
      refine (hl.resolutionArc_right hlam
        ⟨⟨by linarith [hq.1.1, hlam.1], hq.1.2⟩, hq.2⟩ ?_).trans ?_
      · linarith [hq.1.1, hlam.1]
      · ring_nf
    have hslope₀ : endSlope R 0 = -endSlope A₁ 1 := by
      rw [endSlope_of_eqOn_affine (hsA₁ 0) (hsR 0) le_rfl hp₁0
        (by simp only [p₁]; linarith [hlam.1])
        (left_mem_Icc.2 hp₁0.le) hmL heL]
      norm_num
    have hslope₁ : endSlope R 1 = endSlope A₂ 1 := by
      rw [endSlope_of_eqOn_affine (hsA₂ 0) (hsR 0) (by simp only [p₂]; linarith [hlam.1])
        hp₂1 le_rfl
        (right_mem_Icc.2 hp₂1.le) hmR heR]
      norm_num
    have hv0 : v₁.1 = (R (0, 0)).1 := by
      rw [heL (0, 0) ⟨left_mem_Icc.2 hp₁0.le, by norm_num⟩, hv₁]
      norm_num
    have hv1 : v₂.1 = (R (1, 0)).1 := by
      rw [heR (1, 0) ⟨right_mem_Icc.2 hp₂1.le, by norm_num⟩, hv₂]
      norm_num
    have hdata : IsArcData E R
        ((((halfTurnSign (rectFrame τ A₁ (1, 0)) * y₁ : ℤˣ) : ℤ) • mobVec g m₁),
          ((y₂ : ℤ) • m₂)) := by
      refine ⟨αR, v₁, v₂, hv0, hv1, hcont, hlift, ?_, ?_⟩
      · rw [hslope₀, ← mobVec_units_smul, ← hH₁]
        have h1 := (hm₁ 0 (-endSlope A₁ 1)).comp_mul (two_pos (α := ℝ))
        rw [add_zero] at h1
        refine h1.smul hg (b := 1 / 4) (by norm_num) fun t ht => ?_
        exact hL t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2, hlam.2])
      · rw [hslope₁]
        refine ((hm₂ Real.pi (endSlope A₂ 1)).comp_mul (two_pos (α := ℝ))).congr (b := 1 / 4)
          (by norm_num) fun t ht => ?_
        rw [hRt (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith [ht.2, hlam.2])]
        congr 1
        ring
    rw [arcBandValue_eq hΓ hι.injective hj hN hdata,
      seg_rectFrame_resolutionArc hτ hB hlam h₁ h₂ hR hu hl, vecDet_units_smul]
    simp only [S₁, S₂, τ, Complex.ofReal_mul, Complex.ofReal_intCast]
    set H₀ := halfTurnSign (rectFrame (thickenedParallelization (𝓡 2) j N) A₁ (0, 0))
    set H₁ := halfTurnSign (rectFrame (thickenedParallelization (𝓡 2) j N) A₁ (1, 0))
    rcases Int.units_eq_one_or H₁ with e | e <;> simp [e] <;> ring
  have key₁ := key 1 (Or.inl rfl) 1 Γ.one_mem fun w => by simp
  have key₂ := key (-1) (Or.inr rfl) (E v).turn⁻¹ (Γ.inv_mem (E v).turn_mem) fun w => by
    rw [eq_inv_smul_iff, ← hturn]
    congr 1
    push_cast
    ring
  have hsum : arcBandValue E (resolutionArc φ lam 1 A₁ A₂) +
      arcBandValue E (resolutionArc φ lam (-1) A₁ A₂) =
        arcBandValue E (resolutionArc φ lam (σ * 1) A₁ A₂) +
          arcBandValue E (resolutionArc φ lam (σ * -1) A₁ A₂) := by
    rcases hσ with rfl | rfl
    · simp
    · simp [add_comm]
  rw [hsum, key₁, key₂, mobVec_one, ← mul_add, ← Complex.ofReal_add,
    (E v).vecDet_add_vecDet_turn_inv hh, arcBandValue_eq hΓ hι.injective hj hN hd,
    arcBandValue_eq hΓ hι.injective hj hN hd', hH₀]
  simp only [vecDet_units_smul, Complex.ofReal_mul, Complex.ofReal_intCast, Units.val_mul,
    Int.cast_mul, S₁, S₂, τ]
  ring

/-- **One arc closed at a puncture.** -/
theorem arcBandValue_close (hι : IsEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hΓ : IsSpinGroup ι j N p Γ)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hh : 0 < h v) {lam : ℝ} {A β β' : ℝ × ℝ → Sbar × ℝ}
    (hB : IsPunctureBall o (range ι)ᶜ v.1 φ) (hlam : lam ∈ Ioc (0 : ℝ) (1 / 4))
    (hA : IsLinkParam (range ι)ᶜ Fin.elim0 fun _ : Fin 1 => A)
    (hu : IsStrandEnd φ 1 lam A) (hl : IsStrandEnd φ (-1) lam (A ∘ endFlip true))
    (hβ : IsLinkParam (range ι)ᶜ (fun _ : Fin 1 => β) Fin.elim0)
    (hβ' : IsLinkParam (range ι)ᶜ (fun _ : Fin 1 => β') Fin.elim0)
    (hEq : EqOn β (resolutionStrip φ lam 1 A) (univ ×ˢ Icc (-1) 1))
    (hEq' : EqOn β' (resolutionStrip φ lam (-1) A) (univ ×ˢ Icc (-1) 1)) :
    (h v : ℂ) * arcBandValue E A = knotValue ι j N p Γ β + knotValue ι j N p Γ β' := by
  obtain ⟨σ, θ, Φ, hσ, hΦ, hturn, hray⟩ := (E v).exists_punctureLift hι hΓ hB
  obtain ⟨⟨s₁, hs₁, hd₁⟩, he₁⟩ := hray (-1) Real.pi (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨⟨s₂, hs₂, hd₂⟩, he₂⟩ := hray 1 0 (Or.inl ⟨rfl, rfl⟩)
  have hA' : IsLinkParam (range ι)ᶜ Fin.elim0 fun _ : Fin 1 => A ∘ endFlip true :=
    hA.comp_endFlip fun _ => true
  obtain ⟨o₁, hsl₁, -⟩ := strandEnd_start hB hA hlam hu hs₁ hd₁
  obtain ⟨o₂, hsl₂, -⟩ := strandEnd_start hB hA' hlam hl hs₂ (by simpa using hd₂)
  obtain ⟨α, -, -, -, hα, hp, hα0, -, -, -⟩ :=
    exists_lift_strandEnd E hι hfin hΓ hB Φ hΦ hA hlam hu (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨-, -, hsA, -⟩ := id hA
  set τ := thickenedParallelization (𝓡 2) j N
  set c := 5 / 2 / lam
  have hc : 0 < c := div_pos (by norm_num) hlam.1
  have hcl : c * lam = 5 / 2 := div_mul_cancel₀ _ hlam.1.ne'
  have hcl1 : c * (lam * (2 / 5)) = 1 := by rw [← mul_assoc, hcl]; norm_num
  have hl1 : lam ≤ 1 := by linarith [hlam.2]
  have hct : ∀ t ∈ Ioc 0 lam, c * t ∈ Ioc (0 : ℝ) (5 / 2) := fun t ht =>
    ⟨mul_pos hc ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq hcl⟩
  have hrev : MapsTo (fun t : ℝ => 1 - t) (Ioc 0 lam) (Ioo 0 1) := fun t ht =>
    ⟨by linarith [ht.2, hlam.2], by linarith [ht.1]⟩
  obtain ⟨M, hM, hαM⟩ := hΓ.exists_smul_eqOn hι.injective isPreconnected_Ioc
    (right_mem_Ioc.2 hlam.1) (α := fun t => Φ ((Real.log (c * t) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))
    (β := fun t => α (1 - t))
    (Φ.continuous.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
      ((Continuous.continuousOn (by fun_prop)).log fun t ht => (hct t ht).1.ne')).add
        continuousOn_const))
    (hα.comp (Continuous.continuousOn (by fun_prop)) hrev) fun t ht => by
      rw [lift_ray hB hΦ (Or.inr ⟨rfl, rfl⟩) (hct t ht), hp _ (hrev ht),
        ← hl (t, 0) (core_mem_bandRect ⟨ht.1.le, ht.2.trans hl1⟩) ht.2]
      simp [endFlip]
  set ε := punctureSign j N v.1 (E v).coord (θ + Real.pi) 0
  set S₀ := seg (fun t => rectFrame τ A (t, 0)) 0 1
  have hA1 : v.1 = (A (1, 0)).1 := o₂.trans (by simp [endFlip])
  have hslope1 : endSlope A 1 = 0 := by
    have e := endSlope_comp_endFlip (hsA 0) (left_mem_Icc.2 zero_le_one)
    rw [hsl₂, sub_zero] at e
    linarith
  have hd : IsArcData E A (((ε : ℤ) • (E v).vec), ((ε : ℤ) • mobVec M (E v).vec)) := by
    refine ⟨α, v, v, o₁, hA1, hα, hp, ?_, ?_⟩
    · rw [hsl₁]
      simpa using (he₁ c hc 0 0).congr hlam.1 hα0
    · rw [hslope1, ← mobVec_units_smul]
      simpa using (he₂ c hc Real.pi 0).smul hM hlam.1 hαM
  have hU := hΓ.isUniformization
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hU.2.1 hU.2.2.1 hU.2.2.2
  -- one resolution
  have key : ∀ η : ℝ, η = 1 ∨ η = -1 → ∀ g ∈ Γ,
      (∀ w : ℝ, Φ ((w : ℂ) + ((η * Real.pi : ℝ) : ℂ) * Complex.I) =
        g • Φ ((w : ℂ) + (Real.pi : ℂ) * Complex.I)) →
      ∀ B : ℝ × ℝ → Sbar × ℝ, IsLinkParam (range ι)ᶜ (fun _ : Fin 1 => B) Fin.elim0 →
        EqOn B (resolutionStrip φ lam (σ * η) A) (univ ×ˢ Icc (-1) 1) →
        knotValue ι j N p Γ B =
          ((S₀ : ℤ) : ℂ) * (((g * M) 0 0 + (g * M) 1 1 : ℝ) : ℂ) := by
    intro η hη g hg hgΦ B hBl hBe
    have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have hmem : ∀ t : ℝ, (B (t, 0)).1 ∈ range ι := fun t =>
      notMem_compl_iff.1 (hBl.2.1 _ ⟨0, t, 0, by norm_num, rfl⟩)
    choose F hF using hmem
    have hFc : Continuous F := hι.continuous_iff.2 <| by
      rw [show ι ∘ F = fun t : ℝ => (B (t, 0)).1 from funext hF]
      exact continuous_fst.comp ((hBl.1.1 0).continuous.comp (by fun_prop))
    set lP : ℝ → ℍ := fun s => if s ≤ lam then Φ (turnLog η (-(c * s)))
      else if s < 1 - lam then g • α s else (g * M) • Φ (turnLog η (c * (1 - s)))
    have hfirst : ∀ s, s < lam → lP s = Φ (turnLog η (-(c * s))) := fun s hs => if_pos hs.le
    have hlast : ∀ s, 1 - lam < s → lP s = (g * M) • Φ (turnLog η (c * (1 - s))) := fun s hs => by
      simp only [lP]
      rw [if_neg (by linarith [hlam.2]), if_neg hs.le.not_gt]
    have hside : ∀ s, lam * (2 / 5) < s → s < 1 - lam * (2 / 5) → lP s = g • α s :=
        fun s h1 h2 => by
      simp only [lP]
      split_ifs with h h'
      · have hy : -(c * s) ≤ -1 := neg_le_neg (hcl1.symm.le.trans
          (mul_le_mul_of_nonneg_left h1.le hc.le))
        rw [turnLog_of_le hη hy, neg_neg, hgΦ, hα0 s ⟨by linarith [hlam.1], h⟩]
      · rfl
      · have hy : 1 ≤ c * (1 - s) := hcl1.symm.le.trans
          (mul_le_mul_of_nonneg_left (by linarith) hc.le)
        have hm : 1 - s ∈ Ioc 0 lam := ⟨by linarith [hlam.1], by linarith⟩
        have e := hαM _ hm
        simp only [sub_sub_cancel] at e
        rw [turnLog_of_one_le hη hy, e, mul_smul]
        simp
    have hcover : ∀ s : ℝ, s < lam ∨ (lam * (2 / 5) < s ∧ s < 1 - lam * (2 / 5)) ∨
        1 - lam < s := fun s => by
      rcases lt_or_ge s lam with h | h
      · exact Or.inl h
      rcases lt_or_ge (1 - lam) s with h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl ⟨by linarith [hlam.1], by linarith [hlam.1]⟩)
    have hlP : ContinuousOn lP (Icc 0 1) := fun s hs => by
      refine ContinuousAt.continuousWithinAt ?_
      rcases hcover s with h | h | h
      · refine (Φ.continuous.comp ((continuous_turnLog hη0).comp
          (by fun_prop : Continuous fun t : ℝ => -(c * t)))).continuousAt.congr ?_
        filter_upwards [Iio_mem_nhds h] with y hy
        exact (hfirst y hy).symm
      · refine ((continuous_const_smul g).continuousAt.comp (hα.continuousAt (Ioo_mem_nhds
          (by linarith [h.1, hlam.1]) (by linarith [h.2, hlam.1])))).congr ?_
        filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy
        exact (hside y hy.1 hy.2).symm
      · refine ((continuous_const_smul (g * M)).comp (Φ.continuous.comp
          ((continuous_turnLog hη0).comp
          (by fun_prop : Continuous fun t : ℝ => c * (1 - t))))).continuousAt.congr ?_
        filter_upwards [Ioi_mem_nhds h] with y hy
        exact (hlast y hy).symm
    have hlPp : ∀ s ∈ Icc (0 : ℝ) 1, ι (p (lP s)) = (B (s, 0)).1 := fun s hs => by
      rw [hBe ⟨mem_univ _, h0⟩]
      rcases hcover s with h | h | h
      · rw [hfirst s h, resolutionStrip_middle hlam.2 (k := 0) (by
          rw [Int.cast_zero, sub_zero, abs_of_nonneg hs.1]; exact h.le),
          lift_turnLog hη hB hΦ (by
            rw [abs_neg, abs_mul, abs_of_pos hc, abs_of_nonneg hs.1]
            exact (mul_le_mul_of_nonneg_left h.le hc.le).trans_eq hcl)]
        simp [c]
      · rw [hside s h.1 h.2, hU.apply_smul hg,
          hp s ⟨by linarith [h.1, hlam.1], by linarith [h.2, hlam.1]⟩,
          hu.resolutionStrip_side hl hlam (k := 0) (by
            rw [Int.cast_zero, sub_zero]; exact ⟨h.1.le, h.2.le⟩) h0]
        simp
      · rw [hlast s h, hU.apply_smul (Γ.mul_mem hg hM),
          resolutionStrip_middle hlam.2 (k := 1) (by
            rw [Int.cast_one, abs_le]; constructor <;> linarith [hs.2, hlam.1]),
          lift_turnLog hη hB hΦ (by
            rw [abs_mul, abs_of_pos hc, abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)]
            exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans_eq hcl)]
        congr 3
        push_cast
        simp only [c, Prod.mk.injEq, and_true]
        ring
    have hl0 : 0 < lam := hlam.1
    have e0 : p (lP 0) = F 0 :=
      hι.injective ((hlPp 0 (left_mem_Icc.2 zero_le_one)).trans (hF 0).symm)
    obtain ⟨l, ⟨hl00, hlp⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨F, hFc⟩ 0 (lP 0) e0
    have hll : ∀ t, ι (p (l t)) = (B (t, 0)).1 := fun t => by
      rw [← hF t]
      exact congrArg ι (congrFun hlp t)
    have heq : EqOn (⇑l) lP (Icc 0 1) := cov.eqOn_of_comp_eqOn isPreconnected_Icc
      l.continuous.continuousOn hlP (fun t ht => hι.injective ((hll t).trans (hlPp t ht).symm))
      (left_mem_Icc.2 zero_le_one) hl00
    have hMl : (g * M) • l 0 = l 1 := by
      rw [hl00, heq (right_mem_Icc.2 zero_le_one), hfirst 0 hl0,
        hlast 1 (by linarith)]
      simp
    rw [knotValue_eq hΓ hι.injective hll (Γ.mul_mem hg hM) hMl,
      bandLoop_resolutionStrip hτ hB hlam hA hBl hu hl hBe]
  have k₁ := key 1 (Or.inl rfl) 1 Γ.one_mem fun w => by simp
  have k₂ := key (-1) (Or.inr rfl) (E v).turn⁻¹ (Γ.inv_mem (E v).turn_mem) fun w => by
    rw [eq_inv_smul_iff, ← hturn]
    congr 1
    push_cast
    ring
  have hsum : knotValue ι j N p Γ β + knotValue ι j N p Γ β' =
      ((S₀ : ℤ) : ℂ) * (((1 * M) 0 0 + (1 * M) 1 1 : ℝ) : ℂ) +
        ((S₀ : ℤ) : ℂ) * ((((E v).turn⁻¹ * M) 0 0 + ((E v).turn⁻¹ * M) 1 1 : ℝ) : ℂ) := by
    rcases hσ with rfl | rfl
    · rw [k₁ β hβ (by simpa using hEq), k₂ β' hβ' (by simpa using hEq')]
    · rw [k₁ β' hβ' (by simpa using hEq'), k₂ β hβ (by simpa using hEq), add_comm]
  rw [hsum, ← mul_add, ← Complex.ofReal_add, one_mul,
    (E v).trace_add_trace_turn_inv hh, arcBandValue_eq hΓ hι.injective hj hN hd]
  simp only [vecDet_units_smul, Complex.ofReal_mul, S₀, τ]
  rcases Int.units_eq_one_or ε with e | e <;> simp [e] <;> ring

/-- **The puncture relation.**  A product over the bands of the classical values of knots and
arcs satisfies the puncture-skein relation with the length of the horocycle as the factor. -/
theorem linkValue_puncture (hι : IsEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hΓ : IsSpinGroup ι j N p Γ)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hh : ∀ v, 0 < h v) {W : Link (range ι)ᶜ → ℂ}
    (hW : ∀ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam (range ι)ᶜ c a → L.1 = bandSystemSet c a →
        W L = (∏ i, knotValue ι j N p Γ (c i)) * ∏ k, arcBandValue E (a k))
    (v : ↥(range ι)ᶜ) {Lp Ll Lr : Link (range ι)ᶜ} (htri : IsPunctureTriple o v.1 Lp Ll Lr) :
    (h ⟨v.1, v.2⟩ : ℂ) * W Lp = W Ll + W Lr :=
  linkValue_punctureTriple hW
    (fun _ hA => arcBandValue_comp_endFlip hι hfin hΓ hj hN hτ hA) _
    (fun _ _ _ _ hB hlam h₁ h₂ hu hl hres =>
      arcBandValue_join (v := ⟨v.1, v.2⟩) hι hfin hΓ hj hN hτ (hh _) hB hlam h₁ h₂ hu hl hres)
    (fun _ _ _ _ _ hB hlam hA hu hl hβ hβ' hEq hEq' =>
      arcBandValue_close (v := ⟨v.1, v.2⟩) hι hfin hΓ hj hN hτ (hh _) hB hlam hA hu hl hβ hβ'
        hEq hEq') htri

end Skein.RogerYang.Classical

end
