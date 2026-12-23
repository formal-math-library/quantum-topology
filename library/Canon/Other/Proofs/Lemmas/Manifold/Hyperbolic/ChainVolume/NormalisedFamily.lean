import Canon.Other.Proofs.Lemmas.CharacterVariety.TracePair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.ExistsFamily
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HolonomyConjugacy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Linearization
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.FormPairing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Orientation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.Field

/-!
# A normalised analytic family of holonomies

A lift to `SL(2, ℂ)` of the holonomy of a complete structure with one cusp extends, by continuity
of signs, to an analytic family over the complex length `u` of the meridian, and a conjugation
turns the meridian into `!![exp (u / 2), 1; 0, exp (-(u / 2))]`. Representations with traces near
those of the lift are conjugate to members of the family.

## Main results

* `Canon.IsCuspData.exists_normalisedFamily`
-/

noncomputable section

open Complex Filter Matrix Metric Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 DeformedEnd IdealTetrahedron

variable {G : Type*} [Group G] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {Φ : G ≃* Γ} {σ : G →* SL(2, ℂ)}

/-- A continuous family of representations by isometries through the holonomy of `σ`, given by
matrices, lifts to a family of representations by matrices through `σ`. -/
private theorem exists_liftedFamily (hσ : ∀ x, (Φ x).1 = toIsometryEquiv (σ x))
    {k : ℂ → Γ → SL(2, ℂ)} {π : ℂ → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {U₀ : Set ℂ}
    (hU₀ : IsPreconnected U₀) (h0 : 0 ∈ U₀) (hk0 : ∀ γ, k 0 γ = 1)
    (hk : ∀ γ i j, ContinuousOn (fun u => (k u γ).1 i j) U₀)
    (hπ : ∀ u ∈ U₀, ∀ (γ : Γ) q, π u γ q = k u γ • γ • q) :
    ∃ A : ℂ → G →* SL(2, ℂ), A 0 = σ ∧ ∀ u ∈ U₀, ∀ x, A u x = k u (Φ x) * σ x := by
  set B : ℂ → G → SL(2, ℂ) := fun u x => k u (Φ x) * σ x with hBdef
  have hiso : ∀ u ∈ U₀, ∀ x, toIsometryEquiv (B u x) = π u (Φ x) := fun u hu x =>
    IsometryEquiv.ext fun q => by
      rw [hπ u hu, toIsometryEquiv_apply, hBdef, mul_smul]
      refine congrArg (k u (Φ x) • ·) ?_
      show _ = (Φ x).1 q
      rw [hσ, toIsometryEquiv_apply]
  have hB : ∀ x i j, ContinuousOn (fun u => (B u x).1 i j) U₀ := fun x i j => by
    simp only [hBdef, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hk _ i 0).mul continuousOn_const).add ((hk _ i 1).mul continuousOn_const)
  have hmul : ∀ x y, ∀ u ∈ U₀, B u (x * y) = B u x * B u y := by
    intro x y
    have hpm : ∀ u ∈ U₀, B u (x * y) = B u x * B u y ∨ B u (x * y) = -(B u x * B u y) :=
      fun u hu => eq_or_eq_neg_of_toIsometryEquiv_eq (by
        simp only [map_mul, hiso u hu])
    set f : ℂ → ℂ := fun u => ((B u (x * y))⁻¹ * (B u x * B u y)).1.trace with hfdef
    have hf : ContinuousOn f U₀ := by
      simp only [hfdef, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      fun_prop (disch := assumption)
    have hval : ∀ u ∈ U₀, (B u (x * y) = B u x * B u y → f u = 2) ∧
        (B u (x * y) = -(B u x * B u y) → f u = -2) := fun u _ => by
      constructor <;> intro e <;> simp only [hfdef, e]
      · rw [inv_mul_cancel]
        simp
      · rw [show ((-(B u x * B u y))⁻¹ * (B u x * B u y) : SL(2, ℂ)) = -1 by
          rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one, neg_neg]]
        simp
    have h2 : EqOn f (fun _ => (2 : ℂ)) U₀ := by
      refine hU₀.eq_of_sq_eq hf continuousOn_const (fun u hu => ?_)
        (fun _ => two_ne_zero) h0 ((hval 0 h0).1 ?_)
      · rcases hpm u hu with e | e
        · simp [(hval u hu).1 e]
        · simp [(hval u hu).2 e]
      · simp [hBdef, hk0]
    intro u hu
    refine (hpm u hu).resolve_right fun e => ?_
    have := ((hval u hu).2 e).symm.trans (h2 hu)
    norm_num at this
  classical
  refine ⟨fun u => if hu : u ∈ U₀ then MonoidHom.mk' (B u) (fun x y => hmul x y u hu) else σ,
    MonoidHom.ext fun x => ?_, fun u hu x => ?_⟩
  · simp [h0, hBdef, hk0]
  · simp [hu, hBdef]

/-- An analytic family of matrices through a translation with the traces of `exp (u / 2)` is
analytically conjugate to the upper triangular normal form. -/
private theorem exists_eigenframe {U₀ : Set ℂ} (hU₀ : IsOpen U₀) (h0 : 0 ∈ U₀)
    {M : ℂ → SL(2, ℂ)} (hM : ∀ i j, AnalyticOnNhd ℂ (fun u => (M u).1 i j) U₀)
    (hM0 : M 0 = translationMatrix 1)
    (htr : ∀ u ∈ U₀, (M u).1.trace = exp (u / 2) + exp (-(u / 2))) :
    ∃ (U : Set ℂ) (C : ℂ → SL(2, ℂ)), IsOpen U ∧ 0 ∈ U ∧ U ⊆ U₀ ∧
      (∀ i j, AnalyticOnNhd ℂ (fun u => (C u).1 i j) U) ∧ C 0 = 1 ∧
      ∀ u ∈ U, ((C u)⁻¹ * M u * C u).1 = !![exp (u / 2), 1; 0, exp (-(u / 2))] := by
  set r : ℂ → ℂ := fun u => exp (log ((M u).1 0 1) / 2) with hrdef
  let C : ℂ → SL(2, ℂ) := fun u =>
    ⟨!![r u, 0; (exp (u / 2) - (M u).1 0 0) / r u, (r u)⁻¹], by
      rw [Matrix.det_fin_two]
      simp [hrdef]⟩
  refine ⟨U₀ ∩ (fun u => (M u).1 0 1) ⁻¹' slitPlane, C,
    (hM 0 1).continuousOn.isOpen_inter_preimage hU₀ isOpen_slitPlane,
    ⟨h0, by simp [hM0, translationMatrix_coe]⟩, inter_subset_left, ?_, ?_, ?_⟩
  · have hr : ∀ u ∈ U₀ ∩ (fun u => (M u).1 0 1) ⁻¹' slitPlane, AnalyticAt ℂ r u :=
      fun u hu => (((hM 0 1 u hu.1).clog hu.2).fun_div analyticAt_const two_ne_zero).cexp'
    intro i j u hu
    have hne : r u ≠ 0 := exp_ne_zero _
    have he : AnalyticAt ℂ (fun u : ℂ => exp (u / 2)) u :=
      (analyticAt_id.fun_div analyticAt_const two_ne_zero).cexp'
    fin_cases i <;> fin_cases j <;> simp [C]
    exacts [hr u hu, analyticAt_const, (he.fun_sub (hM 0 0 u hu.1)).fun_div (hr u hu) hne,
      (hr u hu).fun_inv hne]
  · refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [C, hrdef, hM0, translationMatrix_coe]
  · rintro u ⟨hu, hb⟩
    have hb0 : (M u).1 0 1 ≠ 0 := slitPlane_ne_zero hb
    have hr2 : r u * r u = (M u).1 0 1 := by
      rw [hrdef, ← exp_add, add_halves, exp_log hb0]
    have hne : r u ≠ 0 := exp_ne_zero _
    have hdet := (M u).2
    rw [Matrix.det_fin_two] at hdet
    have ht := htr u hu
    rw [Matrix.trace_fin_two] at ht
    have hl : exp (u / 2) * exp (-(u / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    let N : SL(2, ℂ) := ⟨!![exp (u / 2), 1; 0, exp (-(u / 2))], by
      rw [Matrix.det_fin_two]; simp [hl]⟩
    suffices h : M u * C u = C u * N by
      rw [mul_assoc, h, inv_mul_cancel_left]
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [C, N, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · linear_combination -(exp (u / 2) - (M u).1 0 0) * hr2
    · linear_combination -hr2
    · linear_combination (M u).1 1 0 * hr2 - hdet + hl + exp (u / 2) * ht
    · linear_combination ht

/-- The trace of the normal form has positive real part. -/
private theorem re_exp_add_exp_neg_pos {u : ℂ} (hu : ‖u‖ < 1) :
    0 < (exp (u / 2) + exp (-(u / 2))).re := by
  have hpi := Real.two_le_pi
  have him := (abs_im_le_norm u).trans_lt hu
  have hcos : 0 < Real.cos (u / 2).im := Real.cos_pos_of_mem_Ioo (by
    have := abs_lt.1 him
    simp only [div_ofNat_im, mem_Ioo]
    constructor <;> linarith)
  rw [add_re, exp_re, exp_re, neg_im, Real.cos_neg]
  exact add_pos (mul_pos (Real.exp_pos _) hcos) (mul_pos (Real.exp_pos _) hcos)

/-- A matrix in normal form and a matrix moving both of its eigenvectors have no common
eigenvector. -/
private theorem not_common_eigenvector {M : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (h10 : M 1 0 ≠ 0) (hw : vecDet ![1, b - a] (M *ᵥ ![1, b - a]) ≠ 0) {v : Fin 2 → ℂ}
    (hv : v ≠ 0) {c₁ c₂ : ℂ} (h₁ : !![a, 1; 0, b] *ᵥ v = c₁ • v) (h₂ : M *ᵥ v = c₂ • v) :
    False := by
  have e0 := congrFun h₁ 0
  have e1 := congrFun h₁ 1
  have f0 := congrFun h₂ 0
  have f1 := congrFun h₂ 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at e0 e1 f0 f1
  have hv0 : v 0 ≠ 0 := fun h0 => hv (funext (Fin.forall_fin_two.2
    ⟨h0, by simpa [h0] using e0⟩))
  by_cases hv1 : v 1 = 0
  · simp [hv1, hv0, h10] at f1
  · have hb : v 1 = (b - a) * v 0 := by
      linear_combination e0 - v 0 * e1.resolve_right hv1
    refine hw ((mul_eq_zero.1 (?_ : v 0 ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 hv0))
    simp only [vecDet, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hb] at f0 f1
    linear_combination v 0 * f1 - (b - a) * v 0 * f0

/-- Matrices near the values of `σ` move finitely many points nearly as `σ` does. -/
private theorem exists_entry_radius (S : Finset (G × UpperHalfSpace3)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ y ∈ S, ∀ M : SL(2, ℂ), (∀ i j, ‖M.1 i j - (σ y.1).1 i j‖ < η) →
      dist (M • y.2) (σ y.1 • y.2) < δ := by
  have key : ∀ y ∈ S, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ M : SL(2, ℂ),
      (∀ i j, ‖M.1 i j - (σ y.1).1 i j‖ < η) → dist (M • y.2) (σ y.1 • y.2) < δ := by
    intro y _
    let X := {m : Fin 2 → Fin 2 → ℂ // (Matrix.of m).det = 1}
    let γ : X → SL(2, ℂ) := fun m => ⟨Matrix.of m.1, m.2⟩
    have hcont : Continuous fun m : X => γ m • y.2 :=
      continuous_smul_of_continuous_entries (γ := γ) (fun i j =>
        (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
        continuous_const
    obtain ⟨η, hη, hball⟩ := Metric.continuous_iff.1 hcont ⟨(σ y.1).1, (σ y.1).2⟩ δ hδ
    filter_upwards [Ioo_mem_nhdsGT hη] with η' hη' M hM
    refine hball ⟨M.1, M.2⟩ ?_
    rw [Subtype.dist_eq, dist_pi_lt_iff hη]
    intro i
    rw [dist_pi_lt_iff hη]
    intro j
    rw [dist_eq_norm]
    exact (hM i j).trans hη'.2
  obtain ⟨η, hη, hη0⟩ := ((S.eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨η, hη0, hη⟩

/-- The holonomy of a complete structure with one cusp lies in an analytic family, normalised on
the meridian, to which every representation with nearby traces is conjugate. -/
theorem IsCuspData.exists_normalisedFamily {μ l g₀ : G} {h : ℝ} {s : ℂ}
    (hD : IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h) (fun _ => Φ μ) (fun _ => Φ l)
      (fun _ => s))
    (hσ : ∀ x, (Φ x).1 = toIsometryEquiv (σ x)) (hμ : σ μ = translationMatrix 1)
    (hml : Commute μ l) (hg₀ : (σ g₀).1 1 0 ≠ 0) (hnorm : Subgroup.normalClosure {μ} = ⊤) :
    ∃ (U : Set ℂ) (ρ : ℂ → G →* SL(2, ℂ)) (L : ℂ → ℂ), IsOpen U ∧ 0 ∈ U ∧
      (∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ u g).1 i j) U) ∧ AnalyticOnNhd ℂ L U ∧
      (∀ u ∈ U, (ρ u μ).1 = !![exp (u / 2), 1; 0, exp (-(u / 2))] ∧
        (ρ u l).1 *ᵥ ![1, 0] = L u • ![1, 0] ∧
        ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ c : ℂ, (ρ u g).1 *ᵥ v = c • v) ∧
      (∀ u ∈ U, -u ∈ U ∧ ∀ g, (ρ (-u) g).1.trace = (ρ u g).1.trace) ∧ ρ 0 = σ ∧
      ∃ T : Finset G, ∀ N ∈ 𝓝 (0 : ℂ), ∃ ε > (0 : ℝ), ∀ ρ' : G →* SL(2, ℂ),
        (∀ g ∈ T, ‖(ρ' g).1.trace - (ρ 0 g).1.trace‖ < ε) →
        ∃ u ∈ N, u ∈ U ∧ ∃ C : SL(2, ℂ), ∀ g, ρ' g = C * ρ u g * C⁻¹ := by
  classical
  have hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨hD.properlyDiscontinuous, hD.eq_one_of_smul_eq, ⟨Homeomorph.refl _⟩⟩
  obtain ⟨K, π, U₁, ε, F, k, T, -, -, hε, hK0, -, hπ, htr, -, hhol, -, hKa, -, -, S, hS⟩ :=
    hD.exists_deformedStructures hΓ (𝕜 := ℂ) (CoreCover.actsLinearly_complex fun γ =>
      ⟨σ (Φ.symm γ), by rw [← hσ, MulEquiv.apply_symm_apply]⟩)
  -- the family over the length of the meridian
  set U₀ : Set ℂ := ball 0 ε
  have hball : ∀ u ∈ U₀, (fun _ : Unit => u) ∈ ball (0 : Unit → ℂ) ε := fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    exact (pi_norm_lt_iff hε).2 fun _ => hu
  let kz : ℂ → Γ → SL(2, ℂ) := fun u γ => K (traceParameter fun _ => u) γ
  have hkan : ∀ γ i j, AnalyticOnNhd ℂ (fun u => (kz u γ).1 i j) U₀ := fun γ i j u hu =>
    AnalyticAt.comp (g := fun w : Unit → ℂ => (K (traceParameter w) γ).1 i j)
      (f := fun (u : ℂ) (_ : Unit) => u) (hKa γ i j _ (hball u hu))
      (AnalyticAt.pi fun _ => analyticAt_id)
  obtain ⟨A, hA0, hA⟩ := exists_liftedFamily (Φ := Φ) hσ (k := kz)
    (π := fun u => π (traceParameter fun _ => u)) (convex_ball (0 : ℂ) ε).isPreconnected
    (mem_ball_self hε)
    (fun γ => by
      show K (traceParameter (0 : Unit → ℂ)) γ = 1
      rw [traceParameter_zero, hK0])
    (fun γ i j => (hkan γ i j).continuousOn)
    (fun u hu => hπ _ (hhol _ (hball u hu)).1)
  have hAan : ∀ x i j, AnalyticOnNhd ℂ (fun u => (A u x).1 i j) U₀ := fun x i j =>
    AnalyticOnNhd.congr isOpen_ball
      (f := fun u => (kz u (Φ x) * σ x).1 i j) (by
        intro u hu
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hkan _ i 0 u hu).fun_mul analyticAt_const).fun_add
          ((hkan _ i 1 u hu).fun_mul analyticAt_const))
      fun u hu => by simp only [hA u hu x]
  have hAtr : ∀ u ∈ U₀, (A u μ).1.trace = exp (u / 2) + exp (-(u / 2)) := fun u hu => by
    have := htr _ (hhol _ (hball u hu)).1 ()
    rw [inv_one, one_mul, mul_one] at this
    rw [hA u hu, hμ, this]
    simp [traceParameter]
  -- the normal form
  obtain ⟨U₂, C, hU₂, h0U₂, hU₂₀, hC, hC0, hCN⟩ :=
    exists_eigenframe isOpen_ball (mem_ball_self hε) (hAan μ) (by rw [hA0, hμ]) hAtr
  let ρ : ℂ → G →* SL(2, ℂ) := fun u => (MulAut.conj (C u)⁻¹).toMonoidHom.comp (A u)
  have hρ : ∀ u x, ρ u x = (C u)⁻¹ * A u x * C u := fun u x => by simp [ρ]
  have hρ0 : ρ 0 = σ := MonoidHom.ext fun x => by rw [hρ, hC0, hA0]; simp
  have hρan : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ u g).1 i j) U₂ := fun g i j u hu => by
    have hA' := fun i j => hAan g i j u (hU₂₀ hu)
    have hC' := fun i j => hC i j u hu
    simp only [hρ, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    fin_cases i <;> simp <;>
      fun_prop
  -- the neighbourhood on which the members are irreducible
  set w : ℂ → Fin 2 → ℂ := fun u => ![1, exp (-(u / 2)) - exp (u / 2)] with hwdef
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ U₂ ∧ ‖u‖ < 1 ∧ (ρ u g₀).1 1 0 ≠ 0 ∧
      vecDet (w u) ((ρ u g₀).1 *ᵥ w u) ≠ 0 := by
    have hc : ∀ i j, ContinuousAt (fun u => (ρ u g₀).1 i j) 0 := fun i j =>
      (hρan g₀ i j 0 h0U₂).continuousAt
    refine (hU₂.eventually_mem h0U₂).and (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with u hu
      simpa using hu
    · exact (hc 1 0).eventually_ne (by rwa [hρ0])
    · refine ContinuousAt.eventually_ne ?_ (by
        simpa [hwdef, hρ0, vecDet, mulVec, dotProduct, Fin.sum_univ_two] using hg₀)
      simp only [hwdef, vecDet, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      fun_prop
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ball 0 r, ρ, fun u => (ρ u l).1 0 0, isOpen_ball, mem_ball_self hr,
    fun g i j u hu => hρan g i j u (hrV u hu).1, fun u hu => hρan l 0 0 u (hrV u hu).1,
    fun u hu => ?_, fun u hu => ?_, hρ0, ?_⟩
  · -- the normal form and the common eigenvectors
    obtain ⟨hu₂, -, h10, hw⟩ := hrV u hu
    have hN : (ρ u μ).1 = !![exp (u / 2), 1; 0, exp (-(u / 2))] := by rw [hρ]; exact hCN u hu₂
    refine ⟨hN, ?_, fun ⟨v, hv, hvg⟩ => ?_⟩
    · have hc := congrArg (fun B : SL(2, ℂ) => B.1 0 0) (hml.map (ρ u)).eq
      simp only [Matrix.SpecialLinearGroup.coe_mul, hN] at hc
      simp [Matrix.mul_apply, Fin.sum_univ_two] at hc
      have hl10 : (ρ u l).1 1 0 = 0 := by linear_combination hc
      funext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hl10]
    · obtain ⟨c₁, h₁⟩ := hvg μ
      obtain ⟨c₂, h₂⟩ := hvg g₀
      exact not_common_eigenvector h10 hw hv (hN ▸ h₁) h₂
  · -- the traces are even
    have hu' : -u ∈ ball (0 : ℂ) r := by simpa using hu
    refine ⟨hu', fun g => ?_⟩
    have htp : traceParameter (fun _ : Unit => -u) = traceParameter fun _ : Unit => u :=
      traceParameter_congr fun _ => Or.inr rfl
    have htA : A (-u) g = A u g := by
      rw [hA _ (hU₂₀ (hrV _ hu').1), hA _ (hU₂₀ (hrV _ hu).1)]
      simp only [kz, htp]
    have hconj : ∀ D M : SL(2, ℂ), (D⁻¹ * M * D).1.trace = M.1.trace := fun D M => by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    rw [hρ, hρ, hconj, hconj, htA]
  -- rigidity in the traces
  obtain ⟨T', hT'⟩ := CharacterVariety.exists_conj_near_of_trace_near (ρ₀ := σ) (a := μ) (b := g₀)
    (by rw [hμ, translationMatrix_coe]) hg₀ (S.image fun y => Φ.symm y.1)
  refine ⟨insert μ T', fun N hN => ?_⟩
  have hW : {z : Unit → ℂ | z () ∈ N ∩ ball 0 r} ∈ 𝓝 0 :=
    (continuous_apply ()).continuousAt.preimage_mem_nhds
      (inter_mem hN (ball_mem_nhds (0 : ℂ) hr))
  obtain ⟨δ, hδ, hδS⟩ := hS _ (image_traceParameter_mem_nhds hW)
  obtain ⟨η, hη, hclose⟩ :=
    exists_entry_radius (σ := σ) (S.image fun y => (Φ.symm y.1, y.2)) hδ
  obtain ⟨δ', hδ', hnear⟩ := hT' η hη
  refine ⟨min δ' 1, lt_min hδ' one_pos, fun ρ' hρ' => ?_⟩
  rw [hρ0] at hρ'
  obtain ⟨D, hD'⟩ := hnear ρ' fun g hg =>
    (hρ' g (Finset.mem_insert_of_mem hg)).trans_le (min_le_left _ _)
  obtain ⟨-, ⟨z, hz, rfl⟩, hzU, E, hE⟩ := hδS
    ((toIsometryEquiv.comp ((MulAut.conj D).toMonoidHom.comp ρ')).comp Φ.symm.toMonoidHom)
    fun y hy => by
      have hσy : σ (Φ.symm y.1) • y.2 = y.1.1 y.2 := by
        rw [← toIsometryEquiv_apply, ← hσ, MulEquiv.apply_symm_apply]
      rw [← hσy]
      show dist (toIsometryEquiv (D * ρ' (Φ.symm y.1) * D⁻¹) y.2) _ < δ
      rw [toIsometryEquiv_apply]
      exact hclose _ (Finset.mem_image_of_mem _ hy) (D * ρ' (Φ.symm y.1) * D⁻¹)
        (hD' _ (Finset.mem_image_of_mem _ hy))
  obtain ⟨u, rfl⟩ : ∃ u, z = fun _ => u := ⟨z (), funext fun _ => rfl⟩
  have hu : u ∈ ball (0 : ℂ) r := hz.2
  have hu₀ : u ∈ U₀ := hU₂₀ (hrV u hu).1
  refine ⟨u, hz.1, hu, D⁻¹ * (E * C u), ?_⟩
  set Q := E * C u with hQ
  -- the members of the conjugated representation agree up to sign
  have hsign : ∀ x, D * ρ' x * D⁻¹ = Q * ρ u x * Q⁻¹ ∨
      D * ρ' x * D⁻¹ = -(Q * ρ u x * Q⁻¹) := fun x => by
    have hQx : Q * ρ u x * Q⁻¹ = E * A u x * E⁻¹ := by rw [hQ, hρ]; group
    refine eq_or_eq_neg_of_toIsometryEquiv_eq (IsometryEquiv.ext fun p => ?_)
    have h1 := hE (Φ x) (E⁻¹ • p)
    rw [smul_inv_smul, hπ _ hzU] at h1
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, MulAut.conj_apply] at h1
    rw [h1, hQx, toIsometryEquiv_apply, mul_smul, mul_smul, hA u hu₀, mul_smul]
    refine congrArg (E • ·) (congrArg (kz u (Φ x) • ·) ?_)
    show (Φ x).1 _ = _
    rw [hσ, toIsometryEquiv_apply]
  -- the sign is trivial on the meridian, hence everywhere
  let H : Subgroup G := MonoidHom.eqLocus ((MulAut.conj D).toMonoidHom.comp ρ')
    ((MulAut.conj Q).toMonoidHom.comp (ρ u))
  have hH : ∀ x, x ∈ H ↔ D * ρ' x * D⁻¹ = Q * ρ u x * Q⁻¹ := fun x => Iff.rfl
  have : H.Normal := ⟨fun n hn x => by
    rw [hH] at hn ⊢
    have e : ∀ (B : SL(2, ℂ)) (χ : G →* SL(2, ℂ)), B * χ (x * n * x⁻¹) * B⁻¹ =
        (B * χ x * B⁻¹) * (B * χ n * B⁻¹) * (B * χ x * B⁻¹)⁻¹ := fun B χ => by
      simp only [map_mul, map_inv]; group
    rw [e, e, hn]
    rcases hsign x with h | h <;> rw [h]
    simp⟩
  have hμH : μ ∈ H := by
    refine (hH μ).2 ((hsign μ).resolve_right fun h => ?_)
    have hconj : ∀ B M : SL(2, ℂ), (B * M * B⁻¹).1.trace = M.1.trace := fun B M => by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
    have ht := congrArg (fun M : SL(2, ℂ) => M.1.trace) h
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, hconj] at ht
    have hd := (hρ' μ (Finset.mem_insert_self _ _)).trans_le (min_le_right _ _)
    have hN' : (ρ u μ).1.trace = exp (u / 2) + exp (-(u / 2)) := by
      rw [hρ, hCN u (hrV u hu).1, Matrix.trace_fin_two]; simp
    have hσμ : (σ μ).1.trace = 2 := by
      rw [hμ, Matrix.trace_fin_two]; simp [translationMatrix_coe]; norm_num
    rw [ht, hN', hσμ] at hd
    have h3 := abs_lt.1 ((abs_re_le_norm _).trans_lt hd)
    have h4 := re_exp_add_exp_neg_pos (hrV u hu).2.1
    simp only [sub_re, neg_re, re_ofNat] at h3
    linarith [h3.1]
  have hall : ∀ x, x ∈ H := fun x =>
    (hnorm ▸ Subgroup.normalClosure_le_normal (by simpa using hμH) : ⊤ ≤ H) trivial
  intro g
  have := (hH g).1 (hall g)
  calc ρ' g = D⁻¹ * (D * ρ' g * D⁻¹) * D := by group
    _ = _ := by rw [this]; group

end Canon

end
