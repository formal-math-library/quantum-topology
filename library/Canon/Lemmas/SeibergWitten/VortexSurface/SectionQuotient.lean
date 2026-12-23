/-
Quotients of sections of the spinor line bundle with the same zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LocalSection
import Canon.Lemmas.SeibergWitten.VortexSurface.ComplexQuotient
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeSection

/-!
# Quotients of sections with the same zeros

Two sections `σ` and `τ` of the line bundle `v σ = σ n` with the zeros of a current have a
continuous quotient without zeros. In a local unit section they are complex functions whose
derivatives are complex linear at the zeros on the surface, and along the closed orbits they are
`f z ^ k`.

## Main results

* `SeibergWitten.VortexSurface.IsMovingSectionAt.isComparableAt`: the quotient.
* `SeibergWitten.VortexSurface.IsMovingSectionAt.eventually`: a section at a point is one near it.
* `SeibergWitten.VortexSurface.IsMovingSectionAt.of_isComparableAt`: smooth sections with such a
  quotient.
* `SeibergWitten.VortexSurface.IsMovingSectionAt.spinorSMul`: multiples by functions without zeros.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

open LargeField VortexLine

/-- The quotient by the spinor `s` as a linear map. -/
def quotientCLM (n : Fin 3 → ℝ) (s : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℂ :=
  ofRealCLM ∘L innerSL ℝ s - I • ofRealCLM ∘L innerSL ℝ (s * imQ n)

/-- The values of this map. -/
theorem quotientCLM_apply (n : Fin 3 → ℝ) (s a : ℍ[ℝ]) :
    quotientCLM n s a = spinorQuotient n s a := by
  refine Complex.ext ?_ ?_ <;> simp [quotientCLM, spinorQuotient]

/-- The quotient is smooth in the direction and the spinor. -/
theorem contDiff_quotientCLM :
    ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℍ[ℝ] => quotientCLM p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun a : ℍ[ℝ] => ofRealCLM ∘L innerSL ℝ a :=
    contDiff_const.clm_comp (innerSL ℝ).contDiff
  exact (h1.comp contDiff_snd).sub ((h1.comp (contDiff_snd.mul
    (imQCLM.contDiff.comp contDiff_fst))).const_smul I)

/-- Multiples of spinors are additive in the factors. -/
theorem sum_spinorSMul {α : Type*} (s : Finset α) (z : α → ℂ) (n : Fin 3 → ℝ) (a : ℍ[ℝ]) :
    ∑ i ∈ s, spinorSMul n (z i) a = spinorSMul n (∑ i ∈ s, z i) a :=
  (map_sum (AddMonoidHom.ofMapSub (fun z => spinorSMul n z a) fun z w =>
    Cylinder.spinorSMul_sub_left n z w a) z s).symm

/-- The spinors `s` with `v s = s n` have a smooth unit section for `v` and `n` near given
vectors. -/
theorem exists_unit_spinor (v n : Fin 3 → ℝ) :
    ∃ s : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℍ[ℝ], ∀ᶠ p in 𝓝 (v, n), ContDiffAt ℝ ∞ s p ∧ ‖s p‖ = 1 ∧
      (p.1 ⬝ᵥ p.1 = 1 → p.2 ⬝ᵥ p.2 = 1 → imQ p.1 * s p = s p * imQ p.2) := by
  obtain ⟨c, hc⟩ := exists_alphaPart_ne_zero v n
  have h1 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => alphaPart p.1 p.2 c :=
    (contDiff_const (c := (1 / 2 : ℝ))).smul (contDiff_const.sub (((imQCLM.contDiff.comp
      contDiff_fst).mul contDiff_const).mul (imQCLM.contDiff.comp contDiff_snd)))
  refine ⟨fun p => ‖alphaPart p.1 p.2 c‖⁻¹ • alphaPart p.1 p.2 c, ?_⟩
  filter_upwards [h1.continuous.continuousAt.eventually_ne hc] with p hp
  refine ⟨((h1.contDiffAt.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul h1.contDiffAt,
    norm_smul_inv_norm hp, fun hv hn => ?_⟩
  rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart hv hn]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ τ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
  {ι : Type*} {T : ι → LinearTube e} {k : ι → ℕ} {C : Set (ℝ × Y)}

/-- The zeros of a section have no interior. -/
theorem IsMovingSectionAt.frequently_ne_zero (h : IsMovingSectionAt he u T k C v σ p) :
    ∃ᶠ q in 𝓝 p, σ q.1 q.2 ≠ 0 := by
  intro h1
  simp only [not_not] at h1
  by_cases hC : p ∈ C
  · obtain ⟨a, ha⟩ := h.exists_ne_zero hC
    refine ha ?_
    rw [pathDeriv_eq_mfderiv (e := e) ((hasMFDerivAt_const (0 : ℍ[ℝ]) p).congr_of_eventuallyEq
      (f₁ := fun q : ℝ × Y => σ q.1 q.2) h1)]
    rfl
  · obtain ⟨i, t, hk, ht⟩ :=
      (h.eventually_eq_zero_iff.self_of_nhds.1 h1.self_of_nhds).resolve_left hC
    obtain ⟨f, h0, hf⟩ := h.exists_eq i t hk ht
    have h2 : ‖((t, 0) : ℝ × ℂ).2‖ < (T i).radius := by simpa using (T i).radius_pos
    have h3 : Tendsto (fun s : ℝ => (p.1, t, (s : ℂ))) (𝓝 0) (𝓝 (p.1, t, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h4 : Tendsto (fun s : ℝ => (p.1, T i (t, (s : ℂ)))) (𝓝 0) (𝓝 p) := by
      have h5 : Tendsto (fun s : ℝ => (t, (s : ℂ))) (𝓝 0) (𝓝 (t, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have h6 := (LinearTube.contMDiffAt h2).continuousAt.tendsto.comp h5
      rw [← ht] at h6
      exact tendsto_const_nhds.prodMk_nhds h6
    obtain ⟨s, ⟨⟨⟨_, h5⟩, h6⟩, h7⟩, h8⟩ := (((h3.eventually (hf.and
      (hf.self_of_nhds.1.continuousAt.eventually_ne h0))).and (h4.eventually h1)).filter_mono
        nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    rw [h7, eq_comm, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero] at h5
    exact mul_ne_zero h6 (pow_ne_zero _ (ofReal_ne_zero.2 h8)) h5

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × Y => v q.1 q.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hT : ∀ i t, ∀ q : ℝ × ℂ, ‖q.2‖ < (T i).radius →
    v t (T i q) = ![1, 0, 0] ∧ direction he u (T i q) = ![-1, 0, 0])

include hn1 in
/-- The direction is a unit vector. -/
theorem sum_sq_direction (y : Y) :
    direction he u y 0 ^ 2 + direction he u y 1 ^ 2 + direction he u y 2 ^ 2 = 1 := by
  simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 y

include hn1 in
/-- Comparable sections: products of quotients. -/
theorem IsComparableAt.trans {ρ : ℝ → Y → ℍ[ℝ]} (h : IsComparableAt he u σ τ p)
    (h' : IsComparableAt he u τ ρ p) : IsComparableAt he u σ ρ p := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  refine ⟨fun q => g' q * g q, ?_⟩
  filter_upwards [hg, hg'] with q h1 h2
  exact ⟨h2.1.mul h1.1, mul_ne_zero h2.2.1 h1.2.1, by
    rw [h1.2.2, h2.2.2, spinorSMul_spinorSMul (sum_sq_direction hn1 q.2)]⟩

include hn1 in
/-- Comparable sections: inverse quotients. -/
theorem IsComparableAt.symm (h : IsComparableAt he u σ τ p) : IsComparableAt he u τ σ p := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun q => (g q)⁻¹, ?_⟩
  filter_upwards [hg] with q h1
  refine ⟨h1.1.inv₀ h1.2.1, inv_ne_zero h1.2.1, ?_⟩
  rw [h1.2.2, spinorSMul_spinorSMul (sum_sq_direction hn1 q.2), mul_inv_cancel₀ h1.2.1]
  simp [spinorSMul]

include hn1 in
/-- The quotient is unique where the zeros have no interior. -/
theorem eq_of_spinorSMul_eq {g g' : ℝ × Y → ℂ} (hg : ContinuousAt g p) (hg' : ContinuousAt g' p)
    (h : ∀ᶠ q in 𝓝 p, spinorSMul (direction he u q.2) (g q) (τ q.1 q.2) =
      spinorSMul (direction he u q.2) (g' q) (τ q.1 q.2)) (h0 : ∃ᶠ q in 𝓝 p, τ q.1 q.2 ≠ 0) :
    g p = g' p := by
  have h1 : ∃ᶠ q in 𝓝 p, g q = g' q := (h0.and_eventually h).mono fun q ⟨h2, h3⟩ => by
    rw [← sub_eq_zero, ← Cylinder.spinorSMul_sub_left, ← norm_eq_zero,
      Cylinder.norm_spinorSMul_eq (sum_sq_direction hn1 q.2), mul_eq_zero, norm_eq_zero,
      norm_eq_zero, sub_eq_zero] at h3
    exact h3.resolve_right h2
  by_contra h2
  exact h1 (((hg.sub hg').eventually_ne (sub_ne_zero.2 h2)).mono fun q hq => sub_ne_zero.1 hq)

include hn hn1 hv in
/-- In a local unit section the derivative is complex linear at a zero. -/
theorem hasComplexDeriv_spinorQuotient
    (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => σ q.1 q.2) p)
    (hσv : ∀ᶠ q in 𝓝 p, imQ (v q.1 q.2) * σ q.1 q.2 = σ q.1 q.2 * imQ (direction he u q.2))
    (h0 : σ p.1 p.2 = 0) (hd : ∀ h, defect e (v p.1) σ p.1 p.2 h = 0)
    (h : ∃ h, pathDeriv e σ p.1 p.2 h ≠ 0) {s : ℝ × Y → ℍ[ℝ]} (hs : ContinuousAt s p)
    (hs1 : ‖s p‖ = 1) (hsv : imQ (v p.1 p.2) * s p = s p * imQ (direction he u p.2)) :
    HasComplexDeriv (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q : ℝ × Y => spinorQuotient (direction he u q.2)
      (s q) (σ q.1 q.2)) p (leftMul he (v p.1) p.2) := by
  have hΛ : ContinuousAt (fun q : ℝ × Y => quotientCLM (direction he u q.2) (s q)) p :=
    ContinuousAt.comp (f := fun q : ℝ × Y => (direction he u q.2, s q))
      contDiff_quotientCLM.continuous.continuousAt
      ((hn.continuous.comp continuous_snd).continuousAt.prodMk hs)
  obtain ⟨L, hL⟩ : ∃ L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ],
      HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => σ q.1 q.2) p L :=
    ⟨_, hσ.hasMFDerivAt⟩
  have h1 := hasMFDerivAt_clm_apply_of_eq_zero hL h0 hΛ
  simp only [← quotientCLM_apply]
  have h3 (a : ℍ[ℝ]) := imQ_mul_pathDeriv (e := e) hn hv hσ hσv h0 a
  refine ⟨_, h1, fun w => ?_, fun h4 => ?_⟩
  · obtain ⟨a, rfl⟩ := surjective_tangentVector (he := he) (p := p) w
    refine (congrArg (fun w => quotientCLM (direction he u p.2) (s p) (L w))
      (leftMul_tangentVector a)).trans ?_
    refine Eq.trans ?_ (congrArg (fun w => I * quotientCLM (direction he u p.2) (s p) w)
      (pathDeriv_eq_mfderiv (e := e) hL a))
    rw [← pathDeriv_eq_mfderiv (e := e) hL, eq_neg_of_add_eq_zero_left (hd a), h3, map_neg,
      quotientCLM_apply, quotientCLM_apply, spinorQuotient_mul_imQ (hn1 _), neg_neg]
  · obtain ⟨a, ha⟩ := h
    have h5 := congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => L (tangentVector e p a)) h4
    have h6 : spinorQuotient (direction he u p.2) (s p) (pathDeriv e σ p.1 p.2 a) = 0 := by
      rw [← quotientCLM_apply, pathDeriv_eq_mfderiv (e := e) hL]
      exact h5
    rw [← norm_eq_zero, norm_spinorQuotient (hn1 _) hsv (h3 a) hs1, norm_eq_zero] at h6
    exact ha h6

include hn hn1 hT in
/-- A smooth section that is comparable with a local section is one, if it has the normal form along
the cores. -/
theorem IsMovingSectionAt.of_isComparableAt
    (hτ : IsMovingSectionAt he u T k C v τ p) (h : IsComparableAt he u σ τ p) (hσ : ∀ᶠ q in 𝓝 p,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => σ q.1 q.2) q)
    (hf : ∀ i t, k i ≠ 0 → p.2 = T i (t, 0) → ∃ f : ℝ × ℝ × ℂ → ℂ,
      ∀ᶠ q in 𝓝 (p.1, t, (0 : ℂ)), ContDiffAt ℝ ∞ f q ∧
        σ q.1 (T i q.2) = orbitSpinor (f q * q.2.2 ^ k i)) :
    IsMovingSectionAt he u T k C v σ p := by
  obtain ⟨g, hg⟩ := h
  have h1 (y : Y) := sum_sq_direction hn1 y
  have h0 : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 0 ↔ τ q.1 q.2 = 0 := hg.mono fun q hq => by
    rw [hq.2.2, ← norm_eq_zero, Cylinder.norm_spinorSMul_eq (h1 q.2), mul_eq_zero, norm_eq_zero,
      norm_eq_zero, or_iff_right hq.2.1]
  have hd : ∀ᶠ q in 𝓝 p, q ∈ C → ∀ a, pathDeriv e σ q.1 q.2 a =
      spinorSMul (direction he u q.2) (g q) (pathDeriv e τ q.1 q.2 a) := by
    filter_upwards [eventually_eventually_nhds.2 hg, hτ.eventually_contMDiffAt,
      hτ.eventually_eq_zero_iff] with q h2 h3 h4 h5 a
    exact pathDeriv_eq_spinorSMul hn.continuous (h3.mdifferentiableAt (by simp))
      (h4.2 (.inl h5)) h2.self_of_nhds.1 (h2.mono fun q hq => hq.2.2) a
  refine ⟨hσ, ?_, ?_, ?_, fun hC => ?_, fun i t hk ht => ?_⟩
  · filter_upwards [hg, hτ.eventually_imQ_mul] with q h2 h3
    rw [h2.2.2, imQ_mul_spinorSMul h3]
  · filter_upwards [h0, hτ.eventually_eq_zero_iff] with q h2 h3 using h2.trans h3
  · filter_upwards [hd, hτ.eventually_defect] with q h2 h3 hC a
    have h4 := h3 hC a
    rw [defect] at h4 ⊢
    rw [h2 hC, h2 hC, spinorSMul, spinorSMul, ← mul_assoc, ← add_mul, h4, zero_mul]
  · obtain ⟨a, ha⟩ := hτ.exists_ne_zero hC
    refine ⟨a, ?_⟩
    rw [hd.self_of_nhds hC, ← norm_ne_zero_iff, Cylinder.norm_spinorSMul_eq (h1 p.2)]
    exact mul_ne_zero (norm_ne_zero_iff.2 hg.self_of_nhds.2.1) (norm_ne_zero_iff.2 ha)
  · obtain ⟨f, hf⟩ := hf i t hk ht
    obtain ⟨f', h0', hf'⟩ := hτ.exists_eq i t hk ht
    refine ⟨f, fun h2 => ?_, hf⟩
    obtain ⟨g', h3, h4⟩ :=
      exists_quotient_of_tube (u := u) (T i) (fun q hq => (hT i 0 q hq).2) h0' hf hf'
    rw [← ht] at h3 h4
    refine hg.self_of_nhds.2.1 ((eq_of_spinorSMul_eq (τ := τ) (g' := g') hn1 hg.self_of_nhds.1
      h4.self_of_nhds.1 ((hg.and h4).mono fun q hq => hq.1.2.2.symm.trans hq.2.2)
        hτ.frequently_ne_zero).trans ?_)
    rw [h3, h2, zero_div]

include hn hn1 hT in
/-- A smooth combination of local sections is one, if it is comparable with a local section. -/
theorem IsMovingSectionAt.of_sum {α : Type*} {s : Finset α} {c : α → ℝ × Y → ℂ}
    {ρ : α → ℝ → Y → ℍ[ℝ]} (hτ : IsMovingSectionAt he u T k C v τ p)
    (h : IsComparableAt he u σ τ p) (hρ : ∀ i ∈ s, IsMovingSectionAt he u T k C v (ρ i) p)
    (hc : ∀ i ∈ s, ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (c i) q)
    (hσ : ∀ᶠ q in 𝓝 p, σ q.1 q.2 =
      ∑ i ∈ s, spinorSMul (direction he u q.2) (c i q) (ρ i q.1 q.2)) :
    IsMovingSectionAt he u T k C v σ p := by
  refine hτ.of_isComparableAt hn hn1 hT h ?_ fun i t hk ht => ?_
  · filter_upwards [eventually_eventually_nhds.2 hσ, (Finset.eventually_all s).2 hc,
      (Finset.eventually_all s).2 fun i hi => (hρ i hi).eventually_contMDiffAt] with q h1 h2 h3
    refine (contMDiffAt_finsetSum fun i hi => ?_).congr_of_eventuallyEq h1
    exact contDiff_spinorSMul.contDiffAt.comp_contMDiffAt
      (f := fun q : ℝ × Y => (direction he u q.2, c i q, ρ i q.1 q.2))
      ((hn.comp contMDiff_snd).contMDiffAt.prodMk_space ((h2 i hi).prodMk_space (h3 i hi)))
  · choose f _ hf using fun j : s => (hρ j j.2).exists_eq i t hk ht
    refine ⟨fun q => ∑ j : s, c j (q.1, T i q.2) * f j q, ?_⟩
    have h1 : ‖((t, 0) : ℝ × ℂ).2‖ < (T i).radius := by simpa using (T i).radius_pos
    have h2 : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (p.1, t, 0), ‖q.2.2‖ < (T i).radius :=
      (continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt continuousAt_const h1
    have h3 : Tendsto (fun q : ℝ × ℝ × ℂ => (q.1, T i q.2)) (𝓝 (p.1, t, 0)) (𝓝 p) := by
      have h4 := (contMDiffAt_tube (T i) (q := (p.1, t, 0)) h1).continuousAt
      rwa [ContinuousAt, ← ht] at h4
    filter_upwards [eventually_all.2 hf, h2,
      h3.eventually (hσ.and ((Finset.eventually_all s).2 hc))] with q h4 h5 h6
    refine ⟨.sum fun j _ => .mul ?_ (h4 j).1, ?_⟩
    · exact (ContMDiffAt.comp (g := c j) q (h6.2 j j.2) (contMDiffAt_tube (T i) h5)).contDiffAt
    · have h7 (w : ℂ) : orbitSpinor w = spinorSMul ![-1, 0, 0] w (orbitSpinor 1) := by
        rw [spinorSMul_orbitSpinor, mul_one]
      rw [h6.1, ← Finset.sum_coe_sort, Finset.sum_mul, h7, ← sum_spinorSMul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(h4 j).2, (hT i 0 _ h5).2, spinorSMul_orbitSpinor, ← h7, mul_assoc]

include hn hn1 hT in
/-- Multiples of a local section by a smooth function without zeros. -/
theorem IsMovingSectionAt.spinorSMul (hσ : IsMovingSectionAt he u T k C v σ p) {a : ℝ → Y → ℂ}
    (ha : ∀ᶠ q in 𝓝 p,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × Y => a q.1 q.2) q)
    (h0 : a p.1 p.2 ≠ 0) :
    IsMovingSectionAt he u T k C v
      (fun t y => spinorSMul (direction he u y) (a t y) (σ t y)) p := by
  refine hσ.of_sum hn hn1 hT (s := {()}) (c := fun _ q => a q.1 q.2) (ρ := fun _ => σ)
    ⟨fun q => a q.1 q.2, ?_⟩ (fun _ _ => hσ) (fun _ _ => ha) (by simp)
  filter_upwards [ha, ha.self_of_nhds.continuousAt.eventually_ne h0] with q h1 h2
    using ⟨h1.continuousAt, h2, rfl⟩

include hn hn1 hv hv1 in
/-- Sections with the same simple zeros are comparable. -/
theorem isComparableAt_of_eventually
    (hs : ∀ ρ ∈ ({σ, τ} : Set (ℝ → Y → ℍ[ℝ])), ∀ᶠ q in 𝓝 p,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => ρ q.1 q.2) q ∧
      imQ (v q.1 q.2) * ρ q.1 q.2 = ρ q.1 q.2 * imQ (direction he u q.2) ∧
      (ρ q.1 q.2 = 0 → (∀ h, defect e (v q.1) ρ q.1 q.2 h = 0) ∧ ∃ h, pathDeriv e ρ q.1 q.2 h ≠ 0))
    (h : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 0 ↔ τ q.1 q.2 = 0) : IsComparableAt he u σ τ p := by
  obtain ⟨s₀, hs₀⟩ := exists_unit_spinor (v p.1 p.2) (direction he u p.2)
  set w : ℝ × Y → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun q => (v q.1 q.2, direction he u q.2)
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞ w :=
    hv.prodMk_space (hn.comp contMDiff_snd)
  set s : ℝ × Y → ℍ[ℝ] := s₀ ∘ w
  have hs3 : ∀ᶠ q : ℝ × Y in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ s q ∧
      ‖s q‖ = 1 ∧ imQ (v q.1 q.2) * s q = s q * imQ (direction he u q.2) :=
    (hw.continuous.continuousAt.eventually hs₀).mono fun q hq =>
      ⟨hq.1.comp_contMDiffAt (hw q), hq.2.1, hq.2.2 (hv1 _ _) (hn1 _)⟩
  have h1 {ρ : ℝ → Y → ℍ[ℝ]} {q : ℝ × Y}
      (hs : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ s q)
      (hρ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => ρ q.1 q.2) q) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × Y =>
        spinorQuotient (direction he u q.2) (s q) (ρ q.1 q.2)) q := by
    simp only [← quotientCLM_apply]
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℂ) ∞
        (fun q : ℝ × Y => quotientCLM (direction he u q.2) (s q)) q :=
      contDiff_quotientCLM.contDiffAt.comp_contMDiffAt (f := fun q : ℝ × Y =>
        (direction he u q.2, s q)) ((hn.comp contMDiff_snd).contMDiffAt.prodMk_space hs)
    exact h2.clm_apply hρ
  have h2 {ρ : ℝ → Y → ℍ[ℝ]} {q : ℝ × Y} (hs : ‖s q‖ = 1 ∧
      imQ (v q.1 q.2) * s q = s q * imQ (direction he u q.2))
      (hρ : imQ (v q.1 q.2) * ρ q.1 q.2 = ρ q.1 q.2 * imQ (direction he u q.2)) :
      spinorQuotient (direction he u q.2) (s q) (ρ q.1 q.2) = 0 ↔ ρ q.1 q.2 = 0 := by
    rw [← norm_eq_zero, norm_spinorQuotient (hn1 _) hs.2 hρ hs.1, norm_eq_zero]
  have hσ := hs σ (by simp)
  have hτ := hs τ (by simp)
  obtain ⟨g, hg⟩ := exists_eventually_eq_mul (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    ((hs3.and hσ).mono fun q hq => h1 hq.1.1 hq.2.1)
    ((hs3.and hτ).mono fun q hq => h1 hq.1.1 hq.2.1)
    (by filter_upwards [hs3, hσ, hτ, h] with q h3 h4 h5 h6 using
      (h2 h3.2 h4.2.1).trans (h6.trans (h2 h3.2 h5.2.1).symm)) <| by
    filter_upwards [hs3, eventually_eventually_nhds.2 hσ, eventually_eventually_nhds.2 hτ, h]
      with q h3 h4 h5 h6 h7
    have h8 := (h2 h3.2 h5.self_of_nhds.2.1).1 h7
    have h9 {ρ : ℝ → Y → ℍ[ℝ]} (h4 : ∀ᶠ q in 𝓝 q,
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => ρ q.1 q.2) q ∧
        imQ (v q.1 q.2) * ρ q.1 q.2 = ρ q.1 q.2 * imQ (direction he u q.2) ∧
        (ρ q.1 q.2 = 0 →
          (∀ h, defect e (v q.1) ρ q.1 q.2 h = 0) ∧ ∃ h, pathDeriv e ρ q.1 q.2 h ≠ 0))
        (h0 : ρ q.1 q.2 = 0) :=
      hasComplexDeriv_spinorQuotient hn hn1 hv (h4.self_of_nhds.1.mdifferentiableAt (by simp))
        (h4.mono fun q hq => hq.2.1) h0 (h4.self_of_nhds.2.2 h0).1 (h4.self_of_nhds.2.2 h0).2
        h3.1.continuousAt h3.2.1 h3.2.2
    exact ⟨_, h9 h4 (h6.2 h8), h9 h5 h8⟩
  refine ⟨g, ?_⟩
  filter_upwards [hg, hs3, hσ, hτ] with q h3 h4 h5 h6
  refine ⟨h3.1, h3.2.1, ?_⟩
  conv_rhs => rw [← spinorSMul_spinorQuotient (hn1 q.2) h4.2.2 h6.2.1 h4.2.1]
  rw [spinorSMul_spinorSMul (sum_sq_direction hn1 q.2), mul_comm, ← h3.2.2,
    spinorSMul_spinorQuotient (hn1 q.2) h4.2.2 h5.2.1 h4.2.1]

variable [T2Space Y] [CompactSpace Y] [Finite ι]

/-- Near a point that is on no core the zeros of a section are simple. -/
theorem IsMovingSectionAt.eventually_simple (h : IsMovingSectionAt he u T k C v σ p)
    (hp : ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) : ∀ᶠ q in 𝓝 p,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => σ q.1 q.2) q ∧
      imQ (v q.1 q.2) * σ q.1 q.2 = σ q.1 q.2 * imQ (direction he u q.2) ∧
      (σ q.1 q.2 = 0 →
        (∀ h, defect e (v q.1) σ q.1 q.2 h = 0) ∧ ∃ h, pathDeriv e σ q.1 q.2 h ≠ 0) := by
  have h1 : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 0 → ∃ h, pathDeriv e σ q.1 q.2 h ≠ 0 := by
    by_cases hC : p ∈ C
    · obtain ⟨a, ha⟩ := h.exists_ne_zero hC
      filter_upwards [(continuousAt_pathDeriv (he := he)
        h.eventually_contMDiffAt a).eventually_ne ha] with q hq _ using ⟨a, hq⟩
    · have h2 : σ p.1 p.2 ≠ 0 := fun h3 => (h.eventually_eq_zero_iff.self_of_nhds.1 h3).elim hC
        fun ⟨i, t, hk, ht⟩ => hp i t hk ht
      filter_upwards [h.eventually_contMDiffAt.self_of_nhds.continuousAt.eventually_ne h2]
        with q hq hq' using absurd hq' hq
  filter_upwards [h1, h.eventually_contMDiffAt, h.eventually_imQ_mul, h.eventually_eq_zero_iff,
    h.eventually_defect, eventually_notMem_core hp] with q h1 h2 h3 h4 h5 h6
  exact ⟨h2, h3, fun h7 => ⟨h5 ((h4.1 h7).resolve_right fun ⟨i, t, hk, ht⟩ => h6 i t hk ht),
    h1 h7⟩⟩

include hn hn1 hv hv1 hT in
/-- **Quotients of sections with the same zeros** are continuous without zeros. -/
theorem IsMovingSectionAt.isComparableAt (hσ : IsMovingSectionAt he u T k C v σ p)
    (hτ : IsMovingSectionAt he u T k C v τ p) : IsComparableAt he u σ τ p := by
  by_cases hp : ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)
  · refine isComparableAt_of_eventually hn hn1 hv hv1 ?_ ?_
    · rintro ρ (rfl | rfl)
      exacts [hσ.eventually_simple hp, hτ.eventually_simple hp]
    · filter_upwards [hσ.eventually_eq_zero_iff, hτ.eventually_eq_zero_iff] with q h1 h2
        using h1.trans h2.symm
  · push Not at hp
    obtain ⟨i, t, hk, ht⟩ := hp
    obtain ⟨f, h0, hf⟩ := hσ.exists_eq i t hk ht
    obtain ⟨f', h0', hf'⟩ := hτ.exists_eq i t hk ht
    have h1 := isComparableAt_of_tube (u := u) (T i) (fun q hq => (hT i 0 q hq).2) h0' hf hf' h0
    rwa [← ht] at h1

include hn hn1 hT in
/-- The conditions on sections are open. -/
theorem IsMovingSectionAt.eventually (hC : ∀ᶠ q in 𝓝 p, ∃ τ, IsMovingSectionAt he u T k C v τ q)
    (h : IsMovingSectionAt he u T k C v σ p) : ∀ᶠ q in 𝓝 p, IsMovingSectionAt he u T k C v σ q := by
  have h1 : ∀ᶠ q in 𝓝 p, q ∈ C → ∃ a, pathDeriv e σ q.1 q.2 a ≠ 0 := by
    by_cases hp : ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)
    · filter_upwards [h.eventually_simple hp, h.eventually_eq_zero_iff] with q h1 h2 h3
        using (h1.2.2 (h2.2 (.inl h3))).2
    push Not at hp
    obtain ⟨i, t, hk, ht⟩ := hp
    obtain ⟨f, h0, hf⟩ := h.exists_eq i t hk ht
    have h2 := eventually_exists_tube (he := he) (T i) (q := (t, 0))
      (by simpa using (T i).radius_pos) (hf.and (hf.self_of_nhds.1.continuousAt.eventually_ne h0))
    rw [← ht] at h2
    filter_upwards [h2, h.eventually_exists_eq, h.eventually_eq_zero_iff, hC]
      with q ⟨q', ⟨h3, h3'⟩, h4, h5⟩ h6 h7 ⟨τ, hτ⟩ h9
    have h10 : σ q.1 q.2 = 0 := h7.2 (.inl h9)
    have h11 : q'.2 = 0 := by
      have h12 := h3.2
      rw [h5, h10, eq_comm, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero] at h12
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h12).resolve_left h3')
    have h12 : q.2 = T i (q'.1, 0) := by rw [← h5, ← h11]
    obtain ⟨f₁, h01, hf₁⟩ := h6 i q'.1 hk h12
    obtain ⟨f₂, h02, hf₂⟩ := hτ.exists_eq i q'.1 hk h12
    have h13 := isComparableAt_of_tube (u := u) (T i) (fun q hq => (hT i 0 q hq).2) h02 hf₁ hf₂ h01
    rw [← h12] at h13
    obtain ⟨g, hg⟩ := h13
    obtain ⟨a, ha⟩ := hτ.exists_ne_zero h9
    refine ⟨a, ?_⟩
    rw [pathDeriv_eq_spinorSMul hn.continuous
      (hτ.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp))
      (hτ.eventually_eq_zero_iff.self_of_nhds.2 (.inl h9)) hg.self_of_nhds.1
      (hg.mono fun q hq => hq.2.2), ← norm_ne_zero_iff,
      Cylinder.norm_spinorSMul_eq (sum_sq_direction hn1 q.2)]
    exact mul_ne_zero (norm_ne_zero_iff.2 hg.self_of_nhds.2.1) (norm_ne_zero_iff.2 ha)
  filter_upwards [h1, eventually_eventually_nhds.2 h.eventually_contMDiffAt,
    eventually_eventually_nhds.2 h.eventually_imQ_mul, eventually_eventually_nhds.2
      h.eventually_eq_zero_iff, eventually_eventually_nhds.2 h.eventually_defect,
    h.eventually_exists_eq] with q h1 h2 h3 h4 h5 h6 using ⟨h2, h3, h4, h5, h1, h6⟩

end SeibergWitten.VortexSurface
