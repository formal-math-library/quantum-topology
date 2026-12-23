/-
One-forms that vanish on the surface of a disc near the curves exist.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BoundedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingOneForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField
import Canon.Lemmas.SeibergWitten.MovingPath.SmallFunction

/-!
# Joined one-forms exist

A barrier gives a one-form behind the pages, and near the curves of the diagram there are one-forms
that vanish on the surface of a disc. Both agree at the border of the strips about the curves, so
they fit together.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isJoinedForm`
-/

open Complex Filter Manifold Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The one-form is periodic. -/
private theorem Guide.relativeForm_add_period (E : Guide) (hE : E.period ≠ 0) (r p q : ℝ → ℝ)
    (s t : ℝ) (z : ℂ) (k : ℤ) :
    E.relativeForm r p q (s, z + k * E.period, t) = E.relativeForm r p q (s, z, t) := by
  have h1 : 2 * π * (z + k * E.period - E.curve (s, t)).re / E.period =
      2 * π * (z - E.curve (s, t)).re / E.period + k * (2 * π) := by
    simp
    field_simp
    ring
  have h2 : (z + k * (E.period : ℂ)).im = z.im := by simp
  have h3 : (z + k * (E.period : ℂ) - E.curve (s, t)).im = (z - E.curve (s, t)).im := by simp
  simp only [relativeForm, h1, h2, h3, Real.cos_add_int_mul_two_pi]

/-- The part of a function between two times, compared with one that does not depend on the time, is
bounded. -/
private theorem exists_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (ℂ × ℝ)} (hD : IsOpen D) {R : ℝ × ℂ × ℝ → E} {S : ℂ × ℝ → E} {χ : ℝ → ℝ}
    (hR : ContDiffOn ℝ ∞ R (univ ×ˢ D)) (hS : ContDiff ℝ ∞ S) (hχ : ContDiff ℝ ∞ χ) {a b : ℝ}
    (ha : ∀ t ≤ a, χ t = 0) (hb : ∀ s, ∀ p ∈ D, b ≤ p.2 → R (s, p) = S p)
    (hRb : ∃ K, ∀ s, ∀ p ∈ D, p.2 ∈ Icc a b → ‖R (s, p)‖ + ‖fderiv ℝ R (s, p)‖ ≤ K)
    (hSb : ∃ K, ∀ p ∈ D, p.2 ∈ Icc a b → ‖S p‖ + ‖fderiv ℝ S p‖ ≤ K) :
    ∃ K, ∀ s, ∀ p ∈ D, ‖χ p.2 • (R (s, p) - S p)‖ +
      ‖fderiv ℝ (fun q : ℝ × ℂ × ℝ => χ q.2.2 • (R q - S q.2)) (s, p)‖ ≤ K := by
  obtain ⟨K₁, hK₁⟩ := hRb
  obtain ⟨K₂, hK₂⟩ := hSb
  obtain ⟨K₃, hK₃⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hχ.continuous.continuousOn
  obtain ⟨K₄, hK₄⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hχ.continuous_fderiv (by simp)).continuousOn
  refine ⟨|(2 * K₃ + K₄) * (K₁ + K₂)|, fun s p hp => ?_⟩
  have hsp : univ ×ˢ D ∈ 𝓝 (s, p) := (isOpen_univ.prod hD).mem_nhds ⟨trivial, hp⟩
  by_cases hab : p.2 ∈ Icc a b
  · have h1 : HasFDerivAt (fun q : ℝ × ℂ × ℝ => χ q.2.2)
        ((fderiv ℝ χ p.2).comp ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ)))) (s, p) :=
      (hχ.differentiable (by simp) p.2).hasFDerivAt.comp (s, p)
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ))).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℂ × ℝ => R q - S q.2)
        (fderiv ℝ R (s, p) - (fderiv ℝ S p).comp (.snd ℝ ℝ (ℂ × ℝ))) (s, p) :=
      ((hR.contDiffAt hsp).differentiableAt (by simp)).hasFDerivAt.sub
        ((hS.differentiable (by simp) p).hasFDerivAt.comp (s, p)
          (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)).hasFDerivAt)
    have h3 := hK₁ s p hp hab
    have h4 := hK₂ p hp hab
    have h5 : ‖R (s, p) - S p‖ ≤ K₁ + K₂ := (norm_sub_le _ _).trans
      (by linarith [norm_nonneg (fderiv ℝ R (s, p)), norm_nonneg (fderiv ℝ S p)])
    have h6 : ‖fderiv ℝ R (s, p) - (fderiv ℝ S p).comp (.snd ℝ ℝ (ℂ × ℝ))‖ ≤ K₁ + K₂ := by
      have h6 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ S p) (.snd ℝ ℝ (ℂ × ℝ))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ (ℂ × ℝ)))
      exact (norm_sub_le _ _).trans (by linarith [norm_nonneg (R (s, p)), norm_nonneg (S p)])
    have h7 : ‖(fderiv ℝ χ p.2).comp ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ)))‖ ≤
        K₄ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right
        (norm_nonneg _) ?_).trans (hK₄ _ hab))
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_one₀
        (ContinuousLinearMap.norm_snd_le ℝ ℂ ℝ) (norm_nonneg _)
          (ContinuousLinearMap.norm_snd_le ℝ ℝ (ℂ × ℝ)))
    rw [(h1.fun_smul h2).fderiv]
    refine le_trans ?_ (le_abs_self _)
    have h8 := hK₃ _ hab
    have h9 := mul_le_mul h8 h5 (norm_nonneg _) ((norm_nonneg _).trans h8)
    have h10 := mul_le_mul h8 h6 (norm_nonneg _) ((norm_nonneg _).trans h8)
    have h11 := mul_le_mul h7 h5 (norm_nonneg _) ((norm_nonneg _).trans h7)
    refine (add_le_add ((norm_smul_le _ _).trans h9) ((norm_add_le _ _).trans (add_le_add
      ((norm_smul_le _ _).trans h10) ((ContinuousLinearMap.norm_smulRight_apply _ _).trans_le
        h11)))).trans_eq ?_
    ring
  · have h1 : (fun q : ℝ × ℂ × ℝ => χ q.2.2 • (R q - S q.2)) =ᶠ[𝓝 (s, p)] fun _ => 0 := by
      have h2 : ContinuousAt (fun q : ℝ × ℂ × ℝ => q.2.2) (s, p) := by fun_prop
      rcases not_and_or.1 hab with h | h
      · filter_upwards [h2.eventually_lt_const (not_le.1 h)] with q hq
        rw [ha q.2.2 hq.le, zero_smul]
      · filter_upwards [h2.eventually_const_lt (not_le.1 h), hsp] with q hq hqD
        rw [hb q.1 q.2 hqD.2 hq.le, sub_self, smul_zero]
    rw [h1.fderiv_eq, show χ p.2 • (R (s, p) - S p) = 0 from h1.self_of_nhds, fderiv_fun_const]
    simpa using (abs_nonneg ((2 * K₃ + K₄) * (K₁ + K₂)))

/-- Away from the curves the one-forms are smooth, and bounded with their derivatives. -/
private theorem exists_norm_static_le {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (σ K δ a b : ℝ) :
    let S (p : ℂ × ℝ) : (ℝ × ℝ) × ℝ := (0, σ * (m p.2 / (2 * K)) * p.1.im ^ 2)
    ContDiff ℝ ∞ S ∧ ∃ K', ∀ p : ℂ × ℝ, |p.1.im| ≤ δ → p.2 ∈ Icc a b →
      ‖S p‖ + ‖fderiv ℝ S p‖ ≤ K' := by
  intro S
  let L : ℂ × ℝ →L[ℝ] ℝ × ℝ := (imCLM.comp (.fst ℝ ℂ ℝ)).prod (.snd ℝ ℂ ℝ)
  let S' (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ := (0, σ * (m q.2 / (2 * K)) * q.1 ^ 2)
  have h1 : ContDiff ℝ ∞ S' := contDiff_const.prodMk ((contDiff_const.mul
    ((hm.comp contDiff_snd).div_const _)).mul (contDiff_fst.pow 2))
  have h2 : S = S' ∘ L := rfl
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-δ) δ ×ˢ Icc a b) h1.continuous.continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-δ) δ ×ˢ Icc a b) (h1.continuous_fderiv (by simp)).continuousOn
  refine ⟨h2 ▸ h1.comp L.contDiff, K₁ + K₂ * ‖L‖, fun p hp hab => ?_⟩
  have h3 : L p ∈ Icc (-δ) δ ×ˢ Icc a b := ⟨abs_le.1 hp, hab⟩
  rw [h2, fderiv_comp p (h1.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  exact add_le_add (hK₁ _ h3) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hK₂ _ h3) (norm_nonneg _)))

section Field

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o}

/-- The derivative of a one-form that does not depend on the time. -/
private theorem ofOneForm_const {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : ∀ x, extDeriv (𝓡 3) β x = extDeriv (𝓡 3) N.form x) (c s : ℝ) (x : M) :
    let θ := PathForm.ofOneForm N.frame (fun _ x => -h x / c) fun _ => β
    θ.1 s x = c⁻¹ • N.gradient h x ∧ θ.2 s x = N.field x := by
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · have h1 : frameDeriv N.frame k (fun x => -h x / c) x = -c⁻¹ * frameDeriv N.frame k h x := by
      have h1 := frameDeriv_clm_apply N.frame k (-c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
        ((hh x).mdifferentiableAt (by simp))
      refine Eq.trans ?_ (h1.trans (by simp))
      congr 1
      funext x
      simp [div_eq_inv_mul]
    change deriv (fun _ => formField N.frame β x k) s - frameDeriv N.frame k (fun x => -h x / c) x =
      c⁻¹ * frameDeriv N.frame k h x
    rw [deriv_const, h1]
    ring
  · rw [N.field_apply]
    exact congrArg (fun α => α ![N.frame (k + 1) x, N.frame (k + 2) x]) (hβ x)

/-- On strips of lines the field is not zero. -/
private theorem ExactField.IsLineStrip.field_ne_zero {τ w : ℝ} {D : Set (ℂ × ℝ)} {n : ℂ × ℝ → M}
    (hn : N.IsLineStrip τ w D n) {p : ℂ × ℝ} (hp : p ∈ D) : N.field (n p) ≠ 0 := fun h0 => by
  have h1 := hn.extDeriv_apply p hp
  rw [N.extDeriv_form_apply, h0, zero_dotProduct] at h1
  exact zero_ne_one h1

/-- Bounded functions that vanish near the zeros of the field are bounded by the field. -/
private theorem exists_le_dotProduct {X : Set M} (hX : IsCompact X) (hX0 : ∀ x ∈ X, N.field x ≠ 0)
    {g : ℝ → M → ℝ} (hg : ∃ K, ∀ s x, g s x ≤ K) (hg0 : ∀ s, ∀ x ∉ X, g s x = 0) :
    ∃ C, ∀ s x, g s x ≤ C * (N.field x ⬝ᵥ N.field x) ∧ g s x ≤ C * √(N.field x ⬝ᵥ N.field x) := by
  obtain ⟨K, hK⟩ := hg
  have h0 (x : M) : 0 ≤ N.field x ⬝ᵥ N.field x := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h1 : Continuous fun x => N.field x ⬝ᵥ N.field x :=
    N.contMDiff.continuous.dotProduct N.contMDiff.continuous
  obtain ⟨c, hc, h2⟩ := hX.exists_forall_le' h1.continuousOn fun x hx =>
    (h0 x).lt_of_ne' (mt dotProduct_self_eq_zero.1 (hX0 x hx))
  refine ⟨|K| / c + |K| / √c, fun s x => ?_⟩
  by_cases hx : x ∈ X
  · have h3 : g s x ≤ |K| := (hK s x).trans (le_abs_self K)
    have h4 : 0 < √c := Real.sqrt_pos.2 hc
    have h5 : |K| / c * c ≤ |K| / c * (N.field x ⬝ᵥ N.field x) :=
      mul_le_mul_of_nonneg_left (h2 x hx) (by positivity)
    have h6 : |K| / √c * √c ≤ |K| / √c * √(N.field x ⬝ᵥ N.field x) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h2 x hx)) (by positivity)
    rw [div_mul_cancel₀ _ hc.ne'] at h5
    rw [div_mul_cancel₀ _ h4.ne'] at h6
    have h7 : 0 ≤ |K| / √c * (N.field x ⬝ᵥ N.field x) := mul_nonneg (by positivity) (h0 x)
    have h8 : 0 ≤ |K| / c * √(N.field x ⬝ᵥ N.field x) := by positivity
    constructor <;> linarith
  · rw [hg0 s x hx]
    exact ⟨mul_nonneg (by positivity) (h0 x), by positivity⟩

/-- Functions and one-forms that are at most the square of the field. -/
private theorem exists_norm_gradient_le [T2Space M] [CompactSpace M] {h : M → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : ∃ C' : ℝ, ∀ x, |h x| ≤ C' * (N.field x ⬝ᵥ N.field x) ∧
      ∀ k, |β x fun _ => N.frame k x| ≤ C' * (N.field x ⬝ᵥ N.field x)) (c : ℝ) :
    ∃ C, ∀ x, |-h x / c| + ‖formField N.frame β x‖ ≤ C * (N.field x ⬝ᵥ N.field x) ∧
      ‖c⁻¹ • N.gradient h x‖ + ‖N.field x‖ ≤ C * √(N.field x ⬝ᵥ N.field x) := by
  obtain ⟨C, hC⟩ := hβ
  obtain ⟨C', hC'⟩ := exists_abs_frameDeriv_le N.isFrame hh N.contMDiff fun x => (hC x).1
  have h0 (x : M) : 0 ≤ N.field x ⬝ᵥ N.field x := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h1 {v : Fin 3 → ℝ} {K : ℝ} (hv : ∀ k, |v k| ≤ K) : ‖v‖ ≤ K :=
    (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hv 0))).2 hv
  refine ⟨max (|c⁻¹| * C + C) (|c⁻¹| * C' + 1), fun x => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 x))
    rw [div_eq_inv_mul, abs_mul, abs_neg, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hC x).1 (abs_nonneg _)) (h1 (hC x).2)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    rw [norm_smul, add_mul, one_mul, mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left (h1 (hC' x)) (norm_nonneg _)) (h1 fun k => ?_)
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun k => N.field x k * N.field x k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ k)

end Field

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

variable {N : AlignedField F A H P ν ε δ μ B} {K B₀ η ℓ : ℝ}

/-- A smaller part of the strip about the curve number `j`. -/
private def innerCollar (N : AlignedField F A H P ν ε δ μ B) (η ℓ : ℝ) (j : Fin g ⊕ Fin g) :
    Set (ℂ × ℝ) :=
  {p | p.2 ∈ Icc (-2 * ℓ) (N.delay j - μ) ∧
    |p.1.im| ≤ 3 / 4 * (η * collarHeight μ (N.height j) p.2)}

/-- The strips about the curves are coordinates along the lines, and the images of their smaller
parts are compact. -/
private theorem isLineStrip_collar (hw : 0 < w) (hμ : 0 < μ) (hη : 0 < η) (hℓ : 0 < ℓ)
    {j : Fin g ⊕ Fin g} (hD : N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-δ) (N.delay j)) :
    N.IsLineStrip (-zeroSign j) w (N.collar η (4 * ℓ) j) (N.line j) ∧
      N.innerCollar η ℓ j ⊆ N.collar η (4 * ℓ) j ∧ IsCompact (N.line j '' N.innerCollar η ℓ j) := by
  have h1 (t) : 0 < N.height j t := neckHeight_pos H.stretch_pos hμ.ne' t
  have h2 (t) : 0 < collarHeight μ (N.height j) t :=
    (convex_Ioi (0 : ℝ)).add_smul_sub_mem (h1 0) (h1 t)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h3 : Continuous (collarHeight μ (N.height j)) := continuous_collarHeight
    (contDiff_neckHeight (μ := μ) (D := N.delay j) H.contDiff_stretch).continuous
  have h4 : IsOpen (N.collar η (4 * ℓ) j) :=
    (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|)
      (g := fun p => η * collarHeight μ (N.height j) p.2) (by fun_prop)
        ((h3.comp continuous_snd).const_mul η))
  have h5 : N.IsLineStrip (-zeroSign j) w (N.collar η (4 * ℓ) j) (N.line j) :=
    (N.isLineStrip j).mono h4 hD
  have h6 : N.innerCollar η ℓ j ⊆ N.collar η (4 * ℓ) j := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      hp.2.trans_lt (by linarith [mul_pos hη (h2 p.2)])⟩
  exact ⟨h5, h6, h5.isCompact_image hw.ne' ((h3.const_mul η).const_mul (3 / 4)) h6⟩

/-- The one-form near the curve number `j`, compared with that of a barrier with the factor `m`, cut
off in the pages. -/
private def cutDifference (N : AlignedField F A H P ν ε δ μ B) (B₀ η ℓ K : ℝ) (m : ℝ → ℝ)
    (j : Fin g ⊕ Fin g) (f : ℝ × ℝ → ℂ) (q : ℝ × ℂ × ℝ) : (ℝ × ℝ) × ℝ :=
  Real.smoothTransition (q.2.2 / ℓ + 2) • (N.relativeForm B₀ η K m j f q -
    (0, zeroSign j * (m q.2.2 / (2 * K)) * q.2.1.im ^ 2))

/-- The one-form depends on the point only. -/
private theorem cutDifference_add_period (hw : w ≠ 0) (m : ℝ → ℝ) (j : Fin g ⊕ Fin g)
    (f : ℝ × ℝ → ℂ) (s : ℝ) (p : ℂ × ℝ) (k : ℤ) :
    N.cutDifference B₀ η ℓ K m j f (s, p.1 + k * w, p.2) =
      N.cutDifference B₀ η ℓ K m j f (s, p) := by
  have h1 : N.relativeForm B₀ η K m j f (s, p.1 + k * w, p.2) =
      N.relativeForm B₀ η K m j f (s, p.1, p.2) := by
    unfold AlignedField.relativeForm Guide.edgeRelativeForm
    exact (N.guide j f).relativeForm_add_period hw _ _ _ s p.2 p.1 k
  have h2 : (p.1 + k * (w : ℂ)).im = p.1.im := by simp
  simp only [cutDifference, h1, h2]

/-- The cut one-form is smooth, it is bounded with its derivatives, and it vanishes off the smaller
part of the strip. -/
private theorem cutDifference_bounds (hμ : 0 < μ) (hℓ : 0 < ℓ) {j : Fin g ⊕ Fin g} {m : ℝ → ℝ}
    {f : ℝ × ℝ → ℂ} (hm : ContDiff ℝ ∞ m) (ho : IsOpen (N.collar η (4 * ℓ) j))
    (hD : N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-δ) (N.delay j))
    (hR : ContDiffOn ℝ ∞ (N.relativeForm B₀ η K m j f) (univ ×ˢ N.collar η (4 * ℓ) j))
    (hR0 : ∀ s, ∀ p ∈ N.collar η (4 * ℓ) j,
      3 / 4 * (η * collarHeight μ (N.height j) p.2) ≤ |p.1.im| ∨ N.delay j - μ ≤ p.2 →
        N.relativeForm B₀ η K m j f (s, p) = (0, zeroSign j * (m p.2 / (2 * K)) * p.1.im ^ 2))
    (hRb : ∃ K', ∀ s, ∀ p ∈ N.collar η (4 * ℓ) j, p.2 ∈ Icc (-2 * ℓ) (N.delay j - μ) →
      ‖N.relativeForm B₀ η K m j f (s, p)‖ + ‖fderiv ℝ (N.relativeForm B₀ η K m j f) (s, p)‖ ≤ K') :
    let G := N.cutDifference B₀ η ℓ K m j f
    ContDiffOn ℝ ∞ G (univ ×ˢ N.collar η (4 * ℓ) j) ∧
      (∃ K', ∀ s, ∀ p ∈ N.collar η (4 * ℓ) j, ‖G (s, p)‖ + ‖fderiv ℝ G (s, p)‖ ≤ K') ∧
      ∀ s, ∀ p ∈ N.collar η (4 * ℓ) j \ N.innerCollar η ℓ j, G (s, p) = 0 := by
  intro G
  obtain ⟨h1, h2⟩ := exists_norm_static_le hm (zeroSign j) K δ (-2 * ℓ) (N.delay j - μ)
  have hχ : ContDiff ℝ ∞ fun t => Real.smoothTransition (t / ℓ + 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const ℓ).add contDiff_const)
  have hχ0 (t : ℝ) (ht : t ≤ -2 * ℓ) : Real.smoothTransition (t / ℓ + 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith [(div_le_iff₀ hℓ).2 ht])
  have h3 (p : ℂ × ℝ) (hp : p ∈ N.collar η (4 * ℓ) j) : |p.1.im| ≤ δ := by
    have h3 := (hD hp).2
    exact h3.le.trans (mul_exp_max_le (pos_of_mul_pos_left ((abs_nonneg _).trans_lt h3)
      (Real.exp_pos _).le).le hμ _)
  refine ⟨(hχ.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.smul
    (hR.sub (h1.comp contDiff_snd).contDiffOn), exists_norm_smul_sub_le ho hR h1 hχ hχ0
      (fun s p hp h => hR0 s p hp (.inr h)) hRb (h2.imp fun K' h p hp h' => h p (h3 p hp) h'),
    fun s p hp => ?_⟩
  by_cases h4 : 3 / 4 * (η * collarHeight μ (N.height j) p.2) ≤ |p.1.im| ∨ N.delay j - μ ≤ p.2
  · exact smul_eq_zero_of_right _ (sub_eq_zero.2 (hR0 s p hp.1 h4))
  · rw [not_or, not_le, not_le] at h4
    exact smul_eq_zero_of_left (hχ0 _ (le_of_not_ge fun h5 => hp.2 ⟨⟨h5, h4.2.le⟩, h4.1.le⟩)) _

variable {m : Fin g ⊕ Fin g → ℝ → ℝ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}

/-- One-forms that lead from that of a barrier to those near the curves. -/
private theorem exists_difference [T2Space M] [CompactSpace M] (hw : 0 < w) (hμ : 0 < μ)
    (hη : 0 < η) (hℓ : 0 < ℓ) (hm : ∀ j, ContDiff ℝ ∞ (m j))
    (hD : ∀ j, N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-δ) (N.delay j))
    (hR : ∀ j, ContDiffOn ℝ ∞ (N.relativeForm B₀ η K (m j) j (f j))
      (univ ×ˢ N.collar η (4 * ℓ) j))
    (hR0 : ∀ j s, ∀ p ∈ N.collar η (4 * ℓ) j,
      3 / 4 * (η * collarHeight μ (N.height j) p.2) ≤ |p.1.im| ∨ N.delay j - μ ≤ p.2 →
        N.relativeForm B₀ η K (m j) j (f j) (s, p) =
          (0, zeroSign j * (m j p.2 / (2 * K)) * p.1.im ^ 2))
    (hRb : ∀ j, ∃ K', ∀ s, ∀ p ∈ N.collar η (4 * ℓ) j, p.2 ∈ Icc (-2 * ℓ) (N.delay j - μ) →
      ‖N.relativeForm B₀ η K (m j) j (f j) (s, p)‖ +
        ‖fderiv ℝ (N.relativeForm B₀ η K (m j) j (f j)) (s, p)‖ ≤ K') :
    ∃ (ψ : ℝ → M → ℝ) (γ : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      IsSmoothFunctionFamily ψ ∧ (IsSmoothFunctionFamily fun s => formField N.frame (γ s)) ∧
      (∀ j s, ∀ p ∈ N.collar η (4 * ℓ) j, let G := N.cutDifference B₀ η ℓ K (m j) j (f j) (s, p)
        ψ s (N.line j p) = G.2 ∧ ∀ u : ℂ × ℝ,
          γ s (N.line j p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p u) =
            G.1.1 * u.1.re + G.1.2 * u.2) ∧
      (∃ C, ∀ s x, let θ := PathForm.ofOneForm N.frame ψ γ
        let A := |ψ s x| + ‖formField N.frame (γ s) x‖ + ‖θ.1 s x‖ + ‖θ.2 s x‖
        A ≤ C * (N.field x ⬝ᵥ N.field x) ∧ A ≤ C * √(N.field x ⬝ᵥ N.field x)) ∧
      ∀ s x, (∀ j, ∀ p ∈ N.collar η (4 * ℓ) j, p.2 ∈ Ico (-2 * ℓ) (N.delay j - μ) →
          N.line j p ≠ x) → let θ := PathForm.ofOneForm N.frame ψ γ
        |ψ s x| + ‖formField N.frame (γ s) x‖ + ‖θ.1 s x‖ + ‖θ.2 s x‖ = 0 := by
  have hσ (j : Fin g ⊕ Fin g) : -zeroSign j = 1 ∨ -zeroSign j = -1 := by
    cases j
    exacts [.inr rfl, .inl (neg_neg 1)]
  have h1 (j) := isLineStrip_collar hw hμ hη hℓ (hD j)
  have h2 (j) := cutDifference_bounds hμ hℓ (hm j) (h1 j).1.isOpen (hD j) (hR j) (hR0 j) (hRb j)
  have hdisj : Pairwise fun i j => Disjoint (N.line i '' N.collar η (4 * ℓ) i)
      (N.line j '' N.collar η (4 * ℓ) j) := fun i j hij =>
    (N.disjoint hij).mono ((image_mono (hD i)).trans subset_union_right)
      ((image_mono (hD j)).trans subset_union_right)
  obtain ⟨ψ, γ, hψ, hγ, h3, h4⟩ := exists_movingForm hσ (fun j => (h1 j).1) hdisj
    (fun j => (h1 j).2.1) (fun j => (h1 j).2.2) (fun j => (h2 j).1) (fun j => (h2 j).2.2)
    fun j s p hp q hq h => by
      obtain ⟨k, rfl⟩ := ((h1 j).1.eq_iff p q hp hq).1 h
      exact (cutDifference_add_period hw.ne' _ _ _ _ _ _).symm
  have h5 := exists_norm_movingForm_le hσ (fun j => (h1 j).1) (fun j => (h1 j).2.1)
    (fun j => (h1 j).2.2) (fun j => (h2 j).1) (fun j => (h2 j).2.1) hψ hγ h3 h4
  set X : Set M := ⋃ j, N.line j '' N.innerCollar η ℓ j
  have hX : IsCompact X := isCompact_iUnion fun j => (h1 j).2.2
  have h6 (s : ℝ) (x : M) (hx : x ∉ X) :
      let θ := PathForm.ofOneForm N.frame ψ γ
      |ψ s x| + ‖formField N.frame (γ s) x‖ + ‖θ.1 s x‖ + ‖θ.2 s x‖ = 0 := by
    intro θ
    have h7 : ∀ᶠ q in 𝓝 (s, x), q.2 ∉ X := continuousAt_snd.eventually
      (hX.isClosed.isOpen_compl.eventually_mem (show (s, x).2 ∈ _ᶜ from hx))
    obtain ⟨h8, h9⟩ := PathForm.ofOneForm_eq_zero N.isFrame (h7.mono fun q hq => h3 q.1 q.2 hq)
    have h10 : formField N.frame (γ s) x = 0 := by
      change (fun k => γ s x fun _ => N.frame k x) = 0
      rw [(h3 s x hx).2]
      rfl
    simp only [θ, h8, h9, h10, (h3 s x hx).1, abs_zero, norm_zero, add_zero]
  refine ⟨ψ, γ, hψ, hγ, h4, exists_le_dotProduct hX (fun x hx => ?_) h5 h6, fun s x hx => ?_⟩
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact (h1 j).1.field_ne_zero ((h1 j).2.1 hp)
  by_cases h7 : x ∈ X
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h7
    have hpD := (h1 j).2.1 hp
    have h8 : p.2 = N.delay j - μ := hp.1.2.eq_of_not_lt fun h => hx j p hpD ⟨hp.1.1, h⟩ rfl
    intro θ
    obtain ⟨h9, h10⟩ := isSmoothFunctionFamily_ofOneForm N.isFrame hψ hγ
    have h11 : Continuous fun x =>
        |ψ s x| + ‖formField N.frame (γ s) x‖ + ‖θ.1 s x‖ + ‖θ.2 s x‖ :=
      (((hψ.contMDiff s).continuous.abs.add (hγ.contMDiff s).continuous.norm).add
        (h9.contMDiff s).continuous.norm).add (h10.contMDiff s).continuous.norm
    have h12 : ContinuousAt (fun t : ℝ => (p.1, t)) p.2 := by fun_prop
    have h13 : Tendsto (fun t => N.line j (p.1, t)) (𝓝[>] p.2) (𝓝 (N.line j p)) :=
      (((h1 j).1.contMDiffAt p hpD).continuousAt.tendsto.comp h12).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((h11.tendsto _).comp h13) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (h12.eventually ((h1 j).1.isOpen.eventually_mem hpD))] with t ht htD
    refine (h6 s _ fun h => ?_).symm
    obtain ⟨i, q, hq, hqt⟩ := mem_iUnion.1 h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdisj hij) ⟨q, (h1 i).2.1 hq, hqt⟩ ⟨_, htD, rfl⟩
    obtain ⟨k, hk⟩ := ((h1 i).1.eq_iff q _ ((h1 i).2.1 hq) htD).1 hqt
    have h14 : t = q.2 := congrArg Prod.snd hk
    exact (h8.symm.trans_lt (mem_Ioi.1 ht)).not_ge (h14.trans_le hq.1.2)
  · exact h6 s x h7

variable [T2Space M] [CompactSpace M] {r δ₁ ℓ₁ κ C : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ} {h : M → ℝ}
  {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Joined one-forms** exist. -/
theorem exists_isJoinedForm (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hw : 0 < w) (hμ : 0 < μ)
    (hη : 0 < η) {ℓ' : ℝ} (hℓ' : 0 < ℓ') (hℓ : ℓ' < ℓ) (hεℓ : ε + 2 * ℓ < 1 / 2)
    (hD : ∀ j, N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hR : ∀ j, ContDiffOn ℝ ∞ (N.relativeForm B₀ η K (m j) j (f j))
      (univ ×ˢ N.collar η (4 * ℓ) j))
    (hR0 : ∀ j s, ∀ p ∈ N.collar η (4 * ℓ) j,
      3 / 4 * (η * collarHeight μ (N.height j) p.2) ≤ |p.1.im| ∨ N.delay j - μ ≤ p.2 →
        N.relativeForm B₀ η K (m j) j (f j) (s, p) =
          (0, zeroSign j * (m j p.2 / (2 * K)) * p.1.im ^ 2))
    (hRb : ∀ j, ∃ K', ∀ s, ∀ p ∈ N.collar η (4 * ℓ) j, p.2 ∈ Icc (-2 * ℓ) (N.delay j - μ) →
      ‖N.relativeForm B₀ η K (m j) j (f j) (s, p)‖ +
        ‖fderiv ℝ (N.relativeForm B₀ η K (m j) j (f j)) (s, p)‖ ≤ K') :
    ∃ (φ' : ℝ → M → ℝ) (α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      N.IsJoinedForm (N.back r ℓ' φ) B₀ η ℓ K m h β f φ' α := by
  have hℓ0 : 0 < ℓ := hℓ'.trans hℓ
  have hDδ (j) : N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-δ) (N.delay j) := fun p hp =>
    ⟨⟨by linarith [(hD j hp).1.1, min_le_left δ ℓ₁], hp.1.2⟩, (hD j hp).2⟩
  obtain ⟨ψ, γ, hψ, hγ, h1, ⟨C₁, hC₁⟩, h2⟩ :=
    exists_difference hw hμ hη hℓ0 hb.contDiff_factor hDδ hR hR0 hRb
  let φ₀ : ℝ → M → ℝ := fun _ x => -h x / (2 * K)
  let α₀ : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun _ => β
  have hφ₀ : IsSmoothFunctionFamily φ₀ := (hb.contMDiff.neg.div_const _).comp contMDiff_snd
  have hα₀ : IsSmoothFunctionFamily fun s => formField N.frame (α₀ s) :=
    (contMDiff_formField N.isFrame hb.isSmoothForm).comp contMDiff_snd
  have h3 := PathForm.ofOneForm_add N.isFrame hφ₀ hψ hα₀ hγ
  have h4 (s x) : (PathForm.ofOneForm N.frame φ₀ α₀).1 s x = (2 * K)⁻¹ • N.gradient h x ∧
      (PathForm.ofOneForm N.frame φ₀ α₀).2 s x = N.field x :=
    ofOneForm_const hb.contMDiff hb.extDeriv_eq (2 * K) s x
  obtain ⟨C₂, hC₂⟩ := exists_norm_gradient_le hb.contMDiff hb.exists_abs_le (2 * K)
  refine ⟨φ₀ + ψ, α₀ + γ, ⟨hφ₀.add hψ, hα₀.add hγ, ?_, ?_, fun j s p hp ht => ?_,
    fun s x hx hx' => ?_⟩⟩
  · refine ⟨C₂ + C₁, fun s x => ?_⟩
    have h5 := (hC₂ x).1
    have h6 := (hC₁ s x).1
    refine (add_le_add (abs_add_le (φ₀ s x) (ψ s x)) (norm_add_le (formField N.frame (α₀ s) x)
      (formField N.frame (γ s) x))).trans ?_
    have h7 := norm_nonneg ((PathForm.ofOneForm N.frame ψ γ).1 s x)
    have h8 := norm_nonneg ((PathForm.ofOneForm N.frame ψ γ).2 s x)
    linarith
  · refine ⟨C₂ + C₁, fun s x => ?_⟩
    have h5 : ‖(PathForm.ofOneForm N.frame φ₀ α₀).1 s x‖ +
        ‖(PathForm.ofOneForm N.frame φ₀ α₀).2 s x‖ ≤ C₂ * √(N.field x ⬝ᵥ N.field x) := by
      rw [(h4 s x).1, (h4 s x).2]
      exact (hC₂ x).2
    have h6 := (hC₁ s x).2
    rw [h3]
    beta_reduce
    refine (add_le_add (norm_add_le ((PathForm.ofOneForm N.frame φ₀ α₀).1 s x) _)
      (norm_add_le ((PathForm.ofOneForm N.frame φ₀ α₀).2 s x) _)).trans ?_
    have h7 := abs_nonneg (ψ s x)
    have h8 := norm_nonneg (formField N.frame (γ s) x)
    linarith
  · have hpD : p ∈ N.collar η (4 * ℓ) j := ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
    have hpL : p ∈ lineDomain δ μ (-ℓ₁) (N.delay j - μ) :=
      ⟨⟨by linarith [(hD j hpD).1.1, min_le_right δ ℓ₁], ht⟩, (hD j hpD).2⟩
    have h5 : N.cutDifference B₀ η ℓ K (m j) j (f j) (s, p) =
        N.relativeForm B₀ η K (m j) j (f j) (s, p) -
          (0, zeroSign j * (m j p.2 / (2 * K)) * p.1.im ^ 2) := by
      have h5 : 1 ≤ p.2 / ℓ + 2 := by
        linarith [(le_div_iff₀ hℓ0).2 ((neg_one_mul ℓ).trans_le hp.1.1.le)]
      rw [cutDifference, Real.smoothTransition.one_of_one_le h5, one_smul]
    obtain ⟨h6, h7⟩ := h1 j s p hpD
    rw [h5] at h6 h7
    refine ⟨?_, fun u => ?_⟩
    · change -h (N.line j p) / (2 * K) + ψ s (N.line j p) = _
      rw [h6, hb.function_line j p hpL]
      simp
      ring
    · change β (N.line j p) _ + γ s (N.line j p) _ = _
      rw [h7, hb.form_line j p hpL]
      simp
      ring
  · have h5 := h2 s x fun j p hp hpt hpx => ?_
    · have h6 := abs_nonneg (ψ s x)
      have h7 := norm_nonneg (formField N.frame (γ s) x)
      have h8 := norm_nonneg ((PathForm.ofOneForm N.frame ψ γ).1 s x)
      have h9 := norm_nonneg ((PathForm.ofOneForm N.frame ψ γ).2 s x)
      have h10 : ψ s x = 0 := abs_eq_zero.1 (by linarith)
      have h11 : formField N.frame (γ s) x = 0 := norm_eq_zero.1 (by linarith)
      have h12 : (PathForm.ofOneForm N.frame ψ γ).1 s x = 0 := norm_eq_zero.1 (by linarith)
      have h13 : (PathForm.ofOneForm N.frame ψ γ).2 s x = 0 := norm_eq_zero.1 (by linarith)
      have h14 : γ s x = 0 := FrameHodge.form_ext_frame N.isFrame fun i =>
        (congrArg (γ s x) (funext fun k => by rw [Subsingleton.elim k 0])).trans
          (congrFun h11 (i 0))
      rw [h3]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (congrArg (φ₀ s x + ·) h10).trans (add_zero _)
      · exact (congrArg (α₀ s x + ·) h14).trans (add_zero _)
      · exact (congrArg ((PathForm.ofOneForm N.frame φ₀ α₀).1 s x + ·) h12).trans
          ((add_zero _).trans (h4 s x).1)
      · exact (congrArg ((PathForm.ofOneForm N.frame φ₀ α₀).2 s x + ·) h13).trans
          ((add_zero _).trans (h4 s x).2)
    · rcases lt_or_ge (-ℓ) p.2 with h6 | h6
      · exact hx' j p ⟨⟨h6, hp.1.2⟩, hp.2⟩ hpt.2 hpx
      have h7 : |p.1.im| < δ := by
        have h7 := (hDδ j hp).2
        rwa [max_eq_right (by linarith), mul_zero, zero_div, Real.exp_zero, mul_one] at h7
      have h8 : p.2 ∈ Ioo (-δ) (μ / 16) := ⟨(hDδ j hp).1.1, by linarith⟩
      refine hx.2 _ (N.page_mem j p.1 p.2 h7 h8) ?_
        ((N.line_eq_page j p.1 p.2 h7 h8).symm.trans hpx)
      have h9 := hpt.1
      cases j
      · simp only [zeroSign, Sum.elim_inl]
        constructor <;> linarith
      · simp only [zeroSign, Sum.elim_inr]
        constructor <;> linarith

end AlignedField

end SeibergWitten.HeegaardPlug
