/-
The orders of sections that follow surfaces at common points with another surface.
-/
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.EmbeddedContact.Index.EndTurns
import Canon.Lemmas.SeibergWitten.SpinorFlow.CrossingMap
import Canon.Lemmas.SeibergWitten.SpinorFlow.LinePairing

/-!
# Sections on small discs of a surface

Let `a` be sections that follow surfaces with multiplicities. On the boundary of a small disc of
another surface about a common point they turn as often as the multiplicity and the sign of the
intersection say.

## Main results

* `SeibergWitten.SpinorFlow.Follows.eventually_hasWinding_chartPoint`: these turns.
* `SeibergWitten.SpinorFlow.Follows.eventually_hasOrder`: the order there.
* `SeibergWitten.SpinorFlow.hasOrder_crossingSign`: the order of a section at a regular zero.
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open SeibergWitten.LargeField (alphaPart betaPart)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.SpinorFlow

section Plane

variable {v n v' n' : Fin 3 → ℝ} {φ a : ℍ[ℝ]}

/-- The product with a spinor depends continuously on the vector. -/
theorem norm_spinorInner_sub_le (n n' : Fin 3 → ℝ) (a φ : ℍ[ℝ]) :
    ‖spinorInner n a φ - spinorInner n' a φ‖ ≤ ‖imQ n - imQ n'‖ * ‖φ‖ * ‖a‖ := by
  have h1 : spinorInner n a φ - spinorInner n' a φ =
      ((⟪φ * (imQ n' - imQ n), a⟫ : ℝ) : ℂ) * I := by
    rw [spinorInner_eq_spinorQuotient, spinorInner_eq_spinorQuotient, LargeField.spinorQuotient,
      LargeField.spinorQuotient, mul_sub, inner_sub_left]
    apply Complex.ext <;> simp
    ring
  rw [h1, norm_mul, norm_I, mul_one, norm_real, norm_sub_rev, mul_comm ‖imQ n' - imQ n‖, ← norm_mul]
  exact abs_real_inner_le_norm _ _

/-- A spinor of the line `v' a = a n'` is nearly a multiple of a unit spinor of a nearby line. -/
theorem norm_le_spinorInner (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hv' : v' ⬝ᵥ v' = 1)
    (hn' : n' ⬝ᵥ n' = 1) (hφ : imQ v * φ = φ * imQ n) (h1 : ‖φ‖ = 1)
    (ha : imQ v' * a = a * imQ n') (hδ : ‖imQ v - imQ v'‖ + ‖imQ n - imQ n'‖ < 1 / 4) :
    7 / 8 * ‖a‖ ≤ ‖spinorInner n a φ‖ := by
  have h2 : ‖alphaPart v n a‖ = ‖spinorInner n a φ‖ := by
    rw [← spinorSMul_spinorInner_eq_alphaPart hv hn hφ h1, Cylinder.norm_spinorSMul_eq
      (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn), h1, mul_one]
  have h3 := norm_betaPart_le hv' hn' hn ha (v' := v)
  have h4 : ‖a‖ ≤ ‖alphaPart v n a‖ + ‖betaPart v n a‖ := by
    conv_lhs => rw [← LargeField.alphaPart_add_betaPart v n a]
    exact norm_add_le _ _
  rw [norm_sub_rev, norm_sub_rev (imQ n')] at h3
  rw [h2] at h4
  nlinarith [norm_nonneg a]

/-- A function that does not depend on the radius has the order that its winding number says. -/
theorem hasOrder_of_hasWinding {Γ F : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r) {m : ℤ}
    (h : Ends.HasWinding (fun t => Γ (r * exp (2 * Real.pi * t * I))) 1 m)
    (hc : ∀ w, ‖w‖ = r → ContinuousAt Γ w)
    (hF : ∀ᶠ w in 𝓝[≠] (0 : ℂ), F (a + w) = Γ ((r / ‖w‖ : ℝ) • w)) : HasOrder F a m := by
  have h1 : ∀ᶠ z in 𝓝[≠] a, F z = Γ ((r / ‖z - a‖ : ℝ) • (z - a)) := by
    have h2 : Tendsto (fun z => z - a) (𝓝[≠] a) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' (f := fun z => z - a) (by fun_prop) _ _ (sub_self a)).mono_left
        nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => sub_ne_zero.2 hz⟩
    exact (h2.eventually hF).mono fun z hz => by rwa [add_sub_cancel] at hz
  obtain ⟨k, hk⟩ := BorderedFloer.Strips.Adjunction.exists_hasOrder (G := F) (a := a) (by
    filter_upwards [eventually_eventually_nhdsWithin.2 h1, self_mem_nhdsWithin] with z hz hza
    rw [isOpen_compl_singleton.nhdsWithin_eq hza] at hz
    have h2 : z - a ≠ 0 := sub_ne_zero.2 hza
    have h3 : ‖(r / ‖z - a‖ : ℝ) • (z - a)‖ = r := by
      rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h2),
        Real.norm_of_nonneg hr.le]
    refine ⟨(ContinuousAt.comp (f := fun z => (r / ‖z - a‖ : ℝ) • (z - a)) (hc _ h3) ?_).congr
      (EventuallyEq.symm hz), ?_⟩
    · have h4 : ContinuousAt (fun z => z - a) z := by fun_prop
      exact (continuousAt_const.div h4.norm (norm_ne_zero_iff.2 h2)).smul h4
    · rw [hz.self_of_nhds]
      convert h.1 (arg (z - a) / (2 * Real.pi)) using 2
      have h4 : 2 * Real.pi * (arg (z - a) / (2 * Real.pi) : ℝ) * I = arg (z - a) * I := by
        have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        push_cast
        field_simp
      rw [h4, real_smul]
      nth_rw 2 [← norm_mul_exp_arg_mul_I (z - a)]
      rw [← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h2)])
  have h2 := order_eq_neg_mul hk (-1) (d := m) (by
    obtain ⟨ε, hε, hF⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hF)
    filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ
    refine (congrArg (fun f => Ends.HasWinding f 1 m) (funext fun t => ?_)).mp h
    have h3 : -(((-1 : ℤˣ) : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * I = (2 * Real.pi * t : ℝ) * I := by
      simp
    have h4 : ‖ρ * exp ((2 * Real.pi * t : ℝ) * I)‖ = ρ := by
      rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hρ.1.le, mul_one]
    rw [h3, hF (by rw [dist_zero_right, h4]; exact hρ.2) (norm_pos_iff.1 (h4.symm ▸ hρ.1)), h4,
      real_smul, ← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ hρ.1.ne']
    push_cast
    rfl)
  simpa [h2] using hk

end Plane

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v n : Y → Fin 3 → ℝ} {K : Type*}
  {u : K → Parametrisation Y} {N : Type*} {l : Filter N} {a : N → ℝ × Y → ℍ[ℝ]}
  {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ω D] {g : D → ℝ × Y} {c : D}

/-- The sign of an intersection with a small disc. -/
theorem intersectionSign_chartPoint (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g c)
    {f : ℂ → ℝ × Y} {r : ℝ} (hr : 0 < r) (hf : f =ᶠ[𝓝 0] fun w => g (chartPoint c (r • w)))
    {D' : Type*} [TopologicalSpace D'] [ChartedSpace ℂ D'] {g' : D' → ℝ × Y} {z : D'}
    (h : g' z = g c) : intersectionSign α f g' 0 z = intersectionSign α g' g z c := by
  let A : ℂ → ℂ := fun w => chartAt ℂ c c + r • w
  let G : ℂ → ℝ × Y := g ∘ (chartAt ℂ c).symm
  have hg1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g c := hg.of_le (by simp)
  have hA0 : A 0 = chartAt ℂ c c := by simp [A]
  have hG : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (A 0) := by
    rw [hA0]
    exact (contMDiffAt_comp_chartAt_symm (n := 1) hg1).mdifferentiableAt one_ne_zero
  have hA : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A 0 (r • ContinuousLinearMap.id ℝ ℂ) :=
    (((hasFDerivAt_id (0 : ℂ)).const_smul r).const_add _).hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f 0 _ :=
    (hG.hasMFDerivAt.comp 0 hA).congr_of_eventuallyEq hf
  have h2 (w : ℂ) : pairDeriv f 0 w = r • pairDeriv g c w := by
    rw [pairDeriv_eq_mfderiv h1.mdifferentiableAt, h1.mfderiv, ← pairDeriv_comp_chartAt_symm hg1,
      ← hA0, pairDeriv_eq_mfderiv hG]
    exact map_smul (show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (A 0)) r w
  have h3 : f 0 = g c := by
    rw [hf.self_of_nhds]
    exact congrArg g ((congrArg _ (smul_zero r)).trans (chartPoint_zero c))
  rw [← intersectionSign_comm h.symm, EmbeddedContact.intersectionSign,
    EmbeddedContact.intersectionSign, h3, ← volumeForm_apply, ← volumeForm_apply]
  have h4 : ![pairDeriv f 0 1, pairDeriv f 0 I, pairDeriv g' z 1, pairDeriv g' z I] =
      fun i => ![r, r, 1, 1] i • ![pairDeriv g c 1, pairDeriv g c I, pairDeriv g' z 1,
        pairDeriv g' z I] i := by
    funext i
    fin_cases i <;> simp [h2]
  have h5 : ∏ i : Fin 4, ![r, r, 1, 1] i = r * r := by simp [Fin.prod_univ_four]
  rw [h4, ContinuousAlternatingMap.map_smul_univ, h5, smul_eq_mul, sign_mul,
    sign_pos (mul_pos hr hr), one_mul]

/-- The sections `a` on the boundary of a small disc of another surface. -/
theorem Follows.eventually_hasWinding_chartPoint {d : K → ℕ} (ha : Follows α v n d u l a) {r : ℝ}
    (hr : 0 < r) (hg : ∀ w, ‖w‖ ≤ 2 * r → chartAt ℂ c c + w ∈ (chartAt ℂ c).target ∧
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g (chartPoint c w)) {φ : ℍ[ℝ]}
    (hφ : ∀ w, ‖w‖ ≤ r →
      alphaPart (v (g (chartPoint c w)).2) (n (g (chartPoint c w)).2) φ ≠ 0)
    {k : K} {z : (u k).Domain} (hz : z ∈ (u k).interior) (hzc : (u k).map z = g c)
    (hf : ∀ w, ‖w‖ ≤ r → ∀ x ∈ fibre u (g (chartPoint c w)), w = 0 ∧ x = ⟨k, z⟩)
    (hs : intersectionSign α (u k).map g z c ≠ 0) :
    ∀ᶠ j in l, Ends.HasWinding (fun t =>
      spinorInner (n (g (chartPoint c (r * exp (2 * Real.pi * t * I)))).2)
        (a j (g (chartPoint c (r * exp (2 * Real.pi * t * I))))) φ) 1
          (d k * intersectionSign α (u k).map g z c) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : ℂ → ℝ × Y := fun w => g (chartPoint c (r • χ w • w))
  have hχ (w : ℂ) : ‖r • χ w • w‖ ≤ 2 * r := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge ‖w‖ 2 with h2 | h2
    · have h3 := mul_le_mul (χ.le_one (x := w)) h2.le (norm_nonneg w) zero_le_one
      nlinarith
    · rw [χ.zero_of_le_dist (by simpa using h2)]
      nlinarith
  have hχ1 {w : ℂ} (hw : ‖w‖ ≤ 1) : f w = g (chartPoint c (r • w)) := by
    simp only [f]
    rw [χ.one_of_mem_closedBall (by simpa using hw), one_smul]
  have hrw {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖r • w‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hf0 : f =ᶠ[𝓝 0] fun w => g (chartPoint c (r • w)) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
    exact hχ1 (by simpa using hw)
  have h0 : f 0 = g c := by rw [hχ1 (by simp), smul_zero, chartPoint_zero]
  have hσ : intersectionSign α f (u k).map 0 z = intersectionSign α (u k).map g z c :=
    intersectionSign_chartPoint (by simpa [chartPoint_zero] using (hg 0 (by simpa using hr.le)).2)
      hr hf0 hzc
  have h1 := ha.eventually_hasWinding f φ ⟨k, z⟩ ?_ ?_ ?_ ?_ ?_
  · refine h1.mono fun j hj => ?_
    rw [hσ] at hj
    refine (congrArg (fun F => Ends.HasWinding F 1 _) (funext fun t => ?_)).mp hj
    have h2 : ‖exp (2 * Real.pi * t * I)‖ ≤ 1 := by
      simpa using (norm_exp_ofReal_mul_I (2 * Real.pi * t)).le
    rw [hχ1 h2, real_smul]
  · intro w
    have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
    refine ContMDiffAt.comp (g := g) w (hg _ (hχ w)).2 ?_
    refine ContMDiffAt.comp (g := (chartAt ℂ c).symm) w (contMDiffOn_chart_symm.contMDiffAt
      ((chartAt ℂ c).open_target.mem_nhds (hg _ (hχ w)).1)) (ContDiffAt.contMDiffAt ?_)
    exact contDiffAt_const.add ((χ.contDiffAt.smul contDiffAt_id).const_smul r)
  · intro w hw
    rw [hχ1 hw]
    exact hφ _ (hrw hw)
  · exact ⟨hz, hzc.trans h0.symm⟩
  · intro w hw x hx
    rw [hχ1 hw] at hx
    obtain ⟨h2, h3⟩ := hf _ (hrw hw) x hx
    exact ⟨(smul_eq_zero.1 h2).resolve_left hr.ne', h3⟩
  · exact hσ.trans_ne hs

/-- **The order at a common point** of the sections `a` on a surface, if their values on a small
disc are those on its boundary. -/
theorem Follows.eventually_hasOrder {d : K → ℕ} (ha : Follows α v n d u l a) (hn : Continuous n)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hn1 : ∀ y, n y ⬝ᵥ n y = 1) {r : ℝ} (hr : 0 < r)
    (hg : ∀ w, ‖w‖ ≤ 2 * r → chartAt ℂ c c + w ∈ (chartAt ℂ c).target ∧
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g (chartPoint c w)) {y : Y} {φ : ℍ[ℝ]}
    (hφ : imQ (v y) * φ = φ * imQ (n y)) (h1 : ‖φ‖ = 1)
    (hy : ∀ w, ‖w‖ ≤ r → lineDist v n y (g (chartPoint c w)).2 < 1 / 4)
    {k : K} {z : (u k).Domain} (hz : z ∈ (u k).interior) (hzc : (u k).map z = g c)
    (hf : ∀ w, ‖w‖ ≤ r → ∀ x ∈ fibre u (g (chartPoint c w)), w = 0 ∧ x = ⟨k, z⟩)
    (hs : intersectionSign α (u k).map g z c ≠ 0) {G : D → ℝ × Y}
    (hG : ∀ w, w ≠ 0 → ‖w‖ ≤ r → G (chartPoint c w) = g (chartPoint c ((r / ‖w‖ : ℝ) • w))) :
    ∀ᶠ j in l, HasOrder (fun ζ => spinorInner (n y) (a j (G ((chartAt ℂ c).symm ζ))) φ)
      (chartAt ℂ c c) (d k * intersectionSign α (u k).map g z c) := by
  have hA : ∀ w, ‖w‖ ≤ r →
      alphaPart (v (g (chartPoint c w)).2) (n (g (chartPoint c w)).2) φ ≠ 0 := fun w hw h => by
    have h2 := norm_betaPart_le (v' := v (g (chartPoint c w)).2) (hv1 y) (hn1 y)
      (hn1 (g (chartPoint c w)).2) hφ
    have h3 := LargeField.alphaPart_add_betaPart (v (g (chartPoint c w)).2)
      (n (g (chartPoint c w)).2) φ
    rw [h, zero_add] at h3
    rw [h3, h1] at h2
    have h4 := hy w hw
    rw [lineDist] at h4
    linarith
  have hgc (w : ℂ) (hw : ‖w‖ ≤ r) : ContinuousAt (fun w => g (chartPoint c w)) w := by
    have h2 := hg w (hw.trans (by linarith))
    exact h2.2.continuousAt.comp (f := chartPoint c) (ContinuousAt.comp (g := (chartAt ℂ c).symm)
      ((chartAt ℂ c).continuousAt_symm h2.1) (by fun_prop))
  filter_upwards [ha.eventually_hasWinding_chartPoint hr hg hA hz hzc hf hs] with j hj
  let Γ (w : ℂ) : ℂ := spinorInner (n y) (a j (g (chartPoint c w))) φ
  have hΓ (w : ℂ) (hw : ‖w‖ ≤ r) : ContinuousAt Γ w := by
    simp only [Γ, ← spinorForm_apply]
    exact (spinorForm φ (n y)).continuous.continuousAt.comp
      ((ha.continuous j).continuousAt.comp (hgc w hw))
  let e (t : ℝ) : ℂ := r * exp (2 * Real.pi * t * I)
  have he (t : ℝ) : ‖e t‖ = r := by
    have h2 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
      simpa using norm_exp_ofReal_mul_I (2 * Real.pi * t)
    rw [norm_mul, h2, norm_real, Real.norm_of_nonneg hr.le, mul_one]
  have hec : Continuous e := by fun_prop
  have he1 : e 1 = e 0 := by simp [e]
  refine hasOrder_of_hasWinding (Γ := Γ) hr (hj.of_norm_sub_lt (r := 1) ?_ ?_ ?_ ?_ fun t => ?_)
    (fun w hw => hΓ w hw.le) ?_
  · refine continuous_iff_continuousAt.2 fun t => ?_
    simp only [← spinorForm_apply]
    have h2 := (hgc (e t) (he t).le).comp (f := e) hec.continuousAt
    exact ((((continuous_spinorForm φ).comp hn).continuousAt.comp
      (continuousAt_snd.comp h2)).clm_apply ((ha.continuous j).continuousAt.comp h2))
  · exact congrArg
      (fun w => spinorInner (n (g (chartPoint c w)).2) (a j (g (chartPoint c w))) φ) he1
  · exact continuous_iff_continuousAt.2 fun t => (hΓ (e t) (he t).le).comp (f := e) hec.continuousAt
  · exact congrArg Γ he1
  · have h2 := hy (e t) (he t).le
    rw [lineDist] at h2
    have h3 := norm_le_spinorInner (hv1 _) (hn1 _) (hv1 _) (hn1 _) hφ h1
      (ha.imQ_mul j (g (chartPoint c (e t)))) h2
    have h4 := norm_spinorInner_sub_le (n y) (n (g (chartPoint c (e t))).2)
      (a j (g (chartPoint c (e t)))) φ
    have h5 := norm_sub_norm_le (spinorInner (n y) (a j (g (chartPoint c (e t)))) φ)
      (spinorInner (n (g (chartPoint c (e t))).2) (a j (g (chartPoint c (e t)))) φ)
    have h6 : 0 < ‖a j (g (chartPoint c (e t)))‖ := norm_pos_iff.2 fun h => hj.1 t (by
      dsimp only
      rw [h, ← spinorForm_apply, map_zero])
    rw [h1, mul_one] at h4
    rw [ofReal_one, one_mul, one_mul]
    refine h4.trans_lt ?_
    nlinarith [norm_nonneg (imQ (v y) - imQ (v (g (chartPoint c (e t))).2))]
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) hr)]
      with w hw hwr
    exact congrArg (fun q => spinorInner (n y) (a j q) φ) (hG w hw (by simpa using hwr))

variable {b : ℝ × Y → ℍ[ℝ]} {w : Parametrisation Y} {z : w.Domain}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The order of a section at a point of a surface. -/
theorem hasOrder_crossingSign (hv : Continuous v) (hn : Continuous n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hw : ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map z')
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2))) {ψ : ℍ[ℝ]}
    (hψ : imQ (v (w.map z).2) * ψ = -(ψ * imQ (n (w.map z).2))) (h1 : ‖ψ‖ = 1)
    (hbz : b (w.map z) = 0 → crossingSign n b w z ≠ 0) :
    HasOrder (fun ζ => spinorInner (n (w.map z).2) (b (w.map ((chartAt ℂ z).symm ζ))) ψ)
      (chartAt ℂ z z) (open Classical in if b (w.map z) = 0 then crossingSign n b w z else 0) := by
  set κ := chartAt ℂ z
  have hz : κ.symm (κ z) = z := κ.left_inv (mem_chart_source ℂ z)
  have hc : ∀ᶠ ζ in 𝓝 (κ z), ContinuousAt (fun ζ => w.map (κ.symm ζ)) ζ := by
    filter_upwards [(κ.tendsto_symm (mem_chart_source ℂ z)).eventually hw,
      κ.open_target.mem_nhds (mem_chart_target ℂ z)] with ζ h2 h3
    exact h2.continuousAt.comp (κ.continuousAt_symm h3)
  have hF : ∀ᶠ ζ in 𝓝 (κ z), ContinuousAt
      (fun ζ => spinorInner (n (w.map z).2) (b (w.map (κ.symm ζ))) ψ) ζ := hc.mono fun ζ h => by
    simp only [← spinorForm_apply]
    exact (spinorForm ψ (n (w.map z).2)).continuous.continuousAt.comp
      (hb.continuous.continuousAt.comp h)
  split_ifs with h0
  · let D : ℂ →L[ℝ] ℍ[ℝ] := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (w.map y)) z
    have hD : HasFDerivAt (fun ζ => b (w.map (κ.symm ζ))) D (κ z) := by
      have h2 := hasFDerivAt_comp_chartAt_symm (((hb _).mdifferentiableAt (by simp)).comp z
        (hw.self_of_nhds.mdifferentiableAt (by simp)))
      have h3 := (hasFDerivAt_comp_add_left (f := fun ζ => b (w.map (κ.symm ζ))) (κ z)
        (x := 0)).1 h2
      rwa [add_zero] at h3
    have hDv (h : ℂ) : imQ (v (w.map z).2) * D h = -(D h * imQ (n (w.map z).2)) := by
      have h3 : ContinuousAt (fun ζ => lineMap (v (w.map (κ.symm ζ)).2, n (w.map (κ.symm ζ)).2))
          (κ z) := (continuous_lineMap.comp ((hv.comp continuous_snd).prodMk
            (hn.comp continuous_snd))).continuousAt.comp hc.self_of_nhds
      have h4 := hasFDerivAt_clm_apply_of_eq_zero h3 hD (by rw [hz, h0])
      have h5 : (fun ζ => lineMap (v (w.map (κ.symm ζ)).2, n (w.map (κ.symm ζ)).2)
          (b (w.map (κ.symm ζ)))) = fun _ => 0 := by
        funext ζ
        rw [lineMap_apply, hbv, neg_add_cancel]
      rw [h5, hz] at h4
      exact eq_neg_of_add_eq_zero_left
        (DFunLike.congr_fun (h4.unique (hasFDerivAt_const _ _)) h)
    have h2 := det_spinorForm_comp (hn1 _) hψ h1 hDv
    have h3 : crossingSign n b w z =
        (SignType.sign ((spinorForm ψ (n (w.map z).2)).comp D).det : ℤ) := by
      rw [h2]
      rfl
    rw [h3]
    simp only [← spinorForm_apply]
    refine hasOrder_sign_det ((spinorForm ψ (n (w.map z).2)).hasFDerivAt.comp (κ z) hD)
      ?_ (fun h4 => hbz h0 ?_) ?_
    · rw [hz, h0, map_zero]
    · rw [h3, h4]
      simp
    · exact (hF.filter_mono nhdsWithin_le_nhds).mono fun ζ h => by
        simpa only [← spinorForm_apply] using h
  · refine BorderedFloer.Strips.Adjunction.hasOrder_zero_of_ne hF fun h2 => h0 ?_
    rw [hz] at h2
    rw [← spinorSMul_spinorInner_self (hn1 _) hψ h1 (hbv _), h2]
    simp [spinorSMul]

end SeibergWitten.SpinorFlow
