/-
The linearised Seiberg-Witten equations of paths of fields in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Parity
import Canon.Lemmas.SeibergWitten.VortexEnd.Field
import Canon.Lemmas.SeibergWitten.VortexEnd.Hessian
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeMean
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeOperator
import Canon.Lemmas.SeibergWitten.VortexLine.TubeMode
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint

/-!
# The linearised equations of fields in a linear tube

A path of fields with support in a linear tube is a pair of fields on the quotient of `ℂ × ℂ`, and
so is what the linearised Seiberg-Witten equations at the field of `P exp g` make of it. The same
holds for their adjoint. So norms in mean square on the product with the three-manifold are
integrals over the quotient, at both ends.

## Main results

* `SeibergWitten.VortexEnd.exists_isEndField`: paths of fields in flat coordinates.
* `SeibergWitten.VortexEnd.exists_sq_mul_pathMean_sq`: the norms in mean square.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open StableMappingClass.Moduli Set Topology
open scoped ComplexConjugate ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

section Reflection

variable {κ ρ σ : ℝ} {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The operators along the line and along the planes at the other end of the line. -/
private theorem comp_mul (hσ : σ = 1 ∨ σ = -1) (q α : ℂ → ℂ) (b z : ℂ) :
    (baseDel (fun b => g (σ * b)) (fun b => x (σ * b)) b z = (σ : ℂ) • baseDel g x (σ * b) z ∧
      baseDel (fun b => g (σ * b)) (fun b z => (σ : ℂ) • x (σ * b) z) b z = baseDel g x (σ * b) z) ∧
    (baseBar (fun b => g (σ * b)) (fun b => x (σ * b)) b z = (σ : ℂ) • baseBar g x (σ * b) z ∧
      baseBar (fun b => g (σ * b)) (fun b z => (σ : ℂ) • x (σ * b) z) b z =
        baseBar g x (σ * b) z) ∧
    adjointLinearised κ q α (fun z => (σ : ℂ) • x b z) z =
      (σ : ℂ) • adjointLinearised κ q α (x b) z := by
  rcases hσ with rfl | rfl
  · simp
  · have h1 (f : ℂ → ℂ) (z : ℂ) : wirtinger (fun w => -f w) z = -wirtinger f z ∧
        wirtingerBar (fun w => -f w) z = -wirtingerBar f z := by
      simp only [wirtinger, wirtingerBar, fderiv_fun_neg, neg_apply]
      constructor <;> ring
    have h2 (z : ℂ) :
        realConnection (fun c => g (-c) z) b = -realConnection (fun c => g c z) (-b) := by
      simp only [realConnection, (wirtinger_comp_neg (fun c => (g c z : ℂ)) b).2]
      ring
    have h3 (i : Fin 2) := wirtinger_comp_neg (fun c => x c z i) b
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [baseDel, baseBar, adjointLinearised, del, dbar, h1, h2, h3]
    all_goals ring

/-- **The linearised equation and its adjoint** at the other end of the line. -/
theorem adjoint_comp_mul (hσ : σ = 1 ∨ σ = -1) (b z : ℂ) :
    (adjointFirst κ ρ (fun b => P (σ * b)) (fun b => g (σ * b)) (fun b => x (σ * b))
          (fun b z => (σ : ℂ) • y (σ * b) z) b z =
        (σ : ℂ) • adjointFirst κ ρ P g x y (σ * b) z ∧
      adjointSecond κ ρ (fun b => P (σ * b)) (fun b => g (σ * b)) (fun b => x (σ * b))
          (fun b z => (σ : ℂ) • y (σ * b) z) b z = adjointSecond κ ρ P g x y (σ * b) z) ∧
    hessianFirst κ ρ (fun b => P (σ * b)) (fun b => g (σ * b)) (fun b => x (σ * b))
          (fun b z => (σ : ℂ) • y (σ * b) z) b z =
        (σ : ℂ) • hessianFirst κ ρ P g x y (σ * b) z ∧
      hessianSecond κ ρ (fun b => P (σ * b)) (fun b => g (σ * b)) (fun b => x (σ * b))
          (fun b z => (σ : ℂ) • y (σ * b) z) b z = hessianSecond κ ρ P g x y (σ * b) z := by
  obtain ⟨h1, h2, -⟩ := comp_mul (κ := κ) (g := g) (x := x) hσ 0 0 b z
  obtain ⟨h3, h4, -⟩ := comp_mul (κ := κ) (g := g) (x := y) hσ 0 0 b z
  have h5 := (comp_mul (κ := κ) (g := g) (x := y) hσ (realConnection (g (σ * b)))
    (endSection P g (σ * b)) (σ * b) z).2.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [adjointFirst, adjointFirst, h1.1, smul_sub, smul_comm, ← h5]
    rfl
  · rw [adjointSecond, adjointSecond, h4.2]
    rfl
  · rw [hessianFirst, hessianFirst, h2.1, smul_add, smul_comm, ← h5]
    rfl
  · rw [hessianSecond, hessianSecond, h3.2]
    rfl

end Reflection

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {κ ν k ρ σ s S d : ℝ} {m : ℕ} {p : ℝ × ℂ} {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
  {V : ℝ → Y → SpinorPair}

/-- The support of a path of fields in a tube. -/
theorem exists_support (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : d ≤ T.radius) (hc : HasCompactSupport fun q : ℝ × Y => V q.1 q.2)
    (hs : tsupport (fun q : ℝ × Y => V q.1 q.2) ⊆ {q | S < σ * q.1 ∧ q.2 ∈ T.image d}) :
    ∃ S' R d' : ℝ, S < S' ∧ d' < d ∧
      ∀ s y, σ * s ≤ S' ∨ R ≤ σ * s ∨ y ∉ T.image d' → V s y = 0 := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  set U : ℕ → Set (ℝ × Y) := fun n => {q | S + 1 / ((n : ℝ) + 1) < σ * q.1 ∧ σ * q.1 < n ∧
    q.2 ∈ T.image (d - 1 / ((n : ℝ) + 1))} with hU
  have h2 (n : ℕ) : IsOpen (U n) := by
    have h3 : d - 1 / ((n : ℝ) + 1) ≤ T.radius := by
      have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have h4 : Continuous fun q : ℝ × Y => σ * q.1 := by fun_prop
    exact (isOpen_lt continuous_const h4).inter ((isOpen_lt h4 continuous_const).inter
      ((T.isOpen_image he h3).preimage continuous_snd))
  have h3 : tsupport (fun q : ℝ × Y => V q.1 q.2) ⊆ ⋃ n, U n := fun q hq => by
    obtain ⟨h4, p, hp : ‖p.2‖ < d, h5⟩ := hs hq
    obtain ⟨n, h6, h7, h8⟩ := ((h1.eventually_lt_const (sub_pos.2 h4)).and
      ((h1.eventually_lt_const (sub_pos.2 hp)).and
        (tendsto_natCast_atTop_atTop.eventually_gt_atTop (σ * q.1)))).exists
    exact mem_iUnion.2 ⟨n, by linarith, h8, p, by
      change ‖p.2‖ < _
      linarith, h5⟩
  have h4 : Monotone U := fun n m hnm q ⟨h5, h6, p, hp, h7⟩ => by
    have h8 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
    have h9 : (n : ℝ) ≤ m := by exact_mod_cast hnm
    change ‖p.2‖ < _ at hp
    exact ⟨by linarith, by linarith, p, by
      change ‖p.2‖ < _
      linarith, h7⟩
  obtain ⟨n, hn⟩ := hc.isCompact.elim_directed_cover U h2 h3 h4.directed_le
  have h5 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨S + 1 / ((n : ℝ) + 1), n, d - 1 / ((n : ℝ) + 1), by linarith, by linarith,
    fun s y h => ?_⟩
  by_contra h6
  obtain ⟨h7, h8, h9⟩ := hn (subset_tsupport _ (Function.mem_support.2 h6 : (s, y) ∈ _))
  exact h.elim (not_le.2 h7) (Or.rec (not_le.2 h8) (not_not.2 h9))

/-- **A path of fields in a tube in flat coordinates.** -/
theorem exists_isEndField (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) (hd : d ≤ T.radius)
    (hk : exp (k * T.period * I) = exp (m * ν * T.period * I))
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun q : ℝ × Y => V q.1 q.2)
    (hc : HasCompactSupport fun q : ℝ × Y => V q.1 q.2)
    (hs : tsupport (fun q : ℝ × Y => V q.1 q.2) ⊆ {q | S < σ * q.1 ∧ q.2 ∈ T.image d}) :
    ∃ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (d' : ℝ), d' < T.radius ∧
      (∀ s, ∀ y ∉ T.image d', V s y = 0) ∧ IsEndField T.period (σ * ν * T.period) S 1 m x ∧
      IsEndField T.period (σ * ν * T.period) S 0 (m + 1) y ∧
      (∀ b z, ρ * d' ≤ ‖z‖ → x b z = 0 ∧ y b z = 0) ∧ ∀ s p, ‖p.2‖ < T.radius →
        V s (T p) =
          tubeField ν k ρ (fun b => x (σ * b)) (fun b z => (σ : ℂ) • y (σ * b) z) s p := by
  obtain ⟨S', R, d', hS, hd', h0⟩ := exists_support he hd hc hs
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ3 : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ2
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hF := contDiff_pull_path hV (hd'.trans_le hd) fun s y hy => h0 s y (.inr (.inr hy))
  set F : ℂ × ℂ → SpinorPair := fun c =>
    T.pull (V (σ * c.1.re)) (σ * c.1.im, exp (ν * (σ * c.1.im : ℝ) * I) * c.2 / ρ) with hF'
  have hre : ContDiff ℝ ∞ fun c : ℂ × ℂ => σ * c.1.re :=
    contDiff_const.mul (reCLM.contDiff.comp contDiff_fst)
  have him : ContDiff ℝ ∞ fun c : ℂ × ℂ => σ * c.1.im :=
    contDiff_const.mul (imCLM.contDiff.comp contDiff_fst)
  have hexp (l : ℂ) : ContDiff ℝ ∞ fun c : ℂ × ℂ => exp (l * (σ * c.1.im : ℝ) * I) :=
    ((contDiff_const.mul (ofRealCLM.contDiff.comp him)).mul contDiff_const).cexp
  have hF2 : ContDiff ℝ ∞ F :=
    hF.comp (hre.prodMk (him.prodMk (((hexp ν).mul contDiff_snd).div_const _)))
  have hF3 (b z : ℂ) :
      F (b + T.period * I, exp (-((σ * ν * T.period : ℝ) * I)) * z) = F (b, z) := by
    have h1 : exp (ν * (σ * (b + T.period * I).im : ℝ) * I) *
        (exp (-((σ * ν * T.period : ℝ) * I)) * z) / ρ = exp (ν * (σ * b.im : ℝ) * I) * z / ρ := by
      rw [← mul_assoc, ← exp_add]
      congr 3
      simp
      ring
    rw [hF']
    beta_reduce
    rw [h1]
    rcases hσ with rfl | rfl
    · simp [T.pull_add_period]
    · rw [← T.pull_add_period]
      simp
  have hF4 (c : ℂ × ℂ) (h : c.1.re ≤ S' ∨ R ≤ c.1.re ∨ ρ * d' ≤ ‖c.2‖) : F c = 0 := by
    rw [← or_assoc] at h
    rcases h with h | h
    · have h1 : V (σ * c.1.re) = 0 := funext fun y => h0 _ _ (by
        rw [← mul_assoc, hσ2, one_mul, ← or_assoc]
        exact .inl h)
      simp [hF', h1, LinearTube.pull]
    · refine T.pull_eq_zero (hd'.le.trans hd) (fun y hy => h0 _ y (.inr (.inr hy))) ?_
      rw [norm_div, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul, norm_real,
        Real.norm_of_nonneg hρ.le, le_div_iff₀ hρ, mul_comm]
      exact h
  have hF5 (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) :
      F (σ * (flatPoint ν ρ s p).1, (flatPoint ν ρ s p).2) = V s (T p) := by
    have h1 (t : ℝ) : σ * (σ * t) = t := by rw [← mul_assoc, hσ2, one_mul]
    have h2 : exp (ν * p.1 * I) * (ρ * exp (-(ν * p.1 * I)) * p.2) / ρ = p.2 := by
      rw [exp_neg]
      field_simp
    refine Eq.trans ?_ (T.pull_apply (f := V s) hp)
    simp only [hF', flatPoint, re_ofReal_mul, im_ofReal_mul, h1, h2]
  have hf1 (i : Fin 2) : ContDiff ℝ ∞ fun c => firstPart (F c) i :=
    contDiff_component (contDiff_firstPart.comp hF2) i
  have hf2 (i : Fin 2) : ContDiff ℝ ∞ fun c => secondPart (F c) i :=
    contDiff_component (contDiff_secondPart.comp hF2) i
  have hpair {f g : ℂ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ fun c => (!₂[f c, g c] : EuclideanSpace ℂ (Fin 2)) :=
    contDiffOn_univ.1 (contDiffOn_pair hf.contDiffOn hg.contDiffOn)
  have hexp' (l : ℂ) : ContDiff ℝ ∞ fun c : ℂ × ℂ => exp (-(l * (σ * c.1.im : ℝ) * I)) :=
    ((contDiff_const.mul (ofRealCLM.contDiff.comp him)).mul contDiff_const).neg.cexp
  have hper (l : ℂ) (b : ℂ) : exp (-(l * (σ * (b + T.period * I).im : ℝ) * I)) =
      exp (-(l * (σ * T.period) * I)) * exp (-(l * (σ * b.im : ℝ) * I)) := by
    rw [← exp_add]
    congr 1
    simp
    ring
  have hk' : exp (-(k * (σ * T.period) * I)) = exp (-(m * (σ * ν * T.period : ℝ) * I)) := by
    rcases hσ with rfl | rfl
    · rw [exp_neg, exp_neg]
      simpa [mul_assoc] using hk
    · simpa [mul_assoc] using hk
  have hν : exp (-(ν * (σ * T.period) * I)) = exp (-((σ * ν * T.period : ℝ) * I)) := by
    push_cast
    ring_nf
  have h0' {b z : ℂ} (h : b.re ≤ S' ∨ max R (ρ * d') ≤ b.re ∨ max R (ρ * d') ≤ ‖z‖) :
      F (b, z) = 0 :=
    hF4 _ (h.imp id (Or.imp (le_max_left _ _).trans (le_max_right _ _).trans))
  refine ⟨fun b z => !₂[exp (-(ν * (σ * b.im : ℝ) * I)) * firstPart (F (b, z)) 0,
      exp (-(k * (σ * b.im : ℝ) * I)) * firstPart (F (b, z)) 1],
    fun b z => (σ : ℂ) • !₂[secondPart (F (b, z)) 0,
      exp (-((k + ν) * (σ * b.im : ℝ) * I)) * secondPart (F (b, z)) 1], d', hd'.trans_le hd,
    fun s y hy => h0 s y (.inr (.inr hy)),
    ⟨?_, fun b z => ?_, S', max R (ρ * d'), hS, fun b z h => ?_⟩,
    ⟨?_, fun b z => ?_, S', max R (ρ * d'), hS, fun b z h => ?_⟩, fun b z h => ?_, fun s p hp => ?_⟩
  · exact hpair ((hexp' ν).mul (hf1 0)) ((hexp' k).mul (hf1 1))
  · simp only [hF3, hper, hk', hν]
    ext i
    fin_cases i <;> simp <;> ring
  · simp [h0' h, firstPart_zero]
  · exact (hpair (hf2 0) ((hexp' (k + ν)).mul (hf2 1))).const_smul (σ : ℂ)
  · have h1 : exp (-((k + ν) * (σ * T.period) * I)) =
        exp (-(((m + 1 : ℤ) : ℂ) * (σ * ν * T.period : ℝ) * I)) := by
      rw [add_mul, add_mul, neg_add, exp_add, hk', hν, ← exp_add]
      push_cast
      ring_nf
    simp only [hF3, hper, h1]
    ext i
    fin_cases i
    · simp
    · simp
      ring
  · simp [h0' h, secondPart_zero]
  · simp [hF4 (b, z) (.inr (.inr h)), firstPart_zero, secondPart_zero]
  · have h1 : σ * (σ * (flatPoint ν ρ s p).1).im = p.1 := by
      rw [im_ofReal_mul, ← mul_assoc, hσ2, one_mul]
      rfl
    have h2 (l a : ℂ) : exp (l * p.1 * I) * (exp (-(l * p.1 * I)) * a) = a := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    refine (hF5 s p hp).symm.trans ((pairValue_parts _).symm.trans ?_)
    simp only [tubeField, h1, smul_smul, hσ3, one_smul]
    congr 1 <;> ext i <;> fin_cases i <;> simp [h2]

/-- The norm of a variation of the field in the tube. -/
theorem norm_tubeField_sq (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) :
    ‖tubeField ν k ρ x y s p‖ ^ 2 = ‖x (flatPoint ν ρ s p).1 (flatPoint ν ρ s p).2‖ ^ 2 +
      ‖y (flatPoint ν ρ s p).1 (flatPoint ν ρ s p).2‖ ^ 2 := by
  have h1 (l t : ℝ) : ‖exp (l * t * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  rw [tubeField, norm_pairValue_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [h1, ← ofReal_add]

/-- The adjoint of the linearised equations in a tube, for fields with support there. -/
theorem pathHessian_eq_tubeField (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hμ : ∀ t, T.shear t = 0) {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : ContDiff ℝ ∞ fun c : ℂ × ℂ => x c.1 c.2) (hy : ContDiff ℝ ∞ fun c : ℂ × ℂ => y c.1 c.2)
    (hV : ∀ s p, ‖p.2‖ < T.radius → V s (T p) = tubeField ν k ρ x y s p)
    (hAφ : ∀ s p, ‖p.2‖ < T.radius → V s (T p) ≠ 0 →
      A s (T p) = tubeForm ν k ρ g s p ∧ φ s (T p) = tubeSpinor κ ν k ρ P g s p)
    (hp : ‖p.2‖ < T.radius) : pathHessian he u (-1) A φ V s (T p) =
      tubeField ν k ρ (adjointFirst κ ρ P g x y) (adjointSecond κ ρ P g x y) s p := by
  have h1 : pathHessian he u (-1) A φ V s (T p) = pathHessian he u (-1)
      (fun _ _ => tubeForm ν k ρ g s p) (fun _ _ => tubeSpinor κ ν k ρ P g s p) V s (T p) := by
    rw [pathHessian, pathHessian]
    congr 1
    by_cases h : V s (T p) = 0
    · simp [h, fieldTerm]
    · rw [(hAφ s p hp h).1, (hAφ s p hp h).2]
  rw [h1]
  refine pathHessian_tubeField hT hn hν hμ hp rfl rfl ?_ (hx.differentiable (by simp) _)
    (hy.differentiable (by simp) _)
  have h2 : Continuous fun q : ℝ × ℝ × ℂ => ‖q.2.2‖ := by fun_prop
  filter_upwards [h2.continuousAt.eventually_lt_const (show ‖(s, p).2.2‖ < T.radius from hp)]
    with q hq using hV q.1 q.2 hq

/-- The linearised equations and their adjoint differ in the derivative along the line. -/
private theorem pathHessian_one_eq (s : ℝ) (y : Y) : pathHessian he u 1 A φ V s y =
    pathHessian he u (-1) A φ V s y + ((2 : ℝ) • deriv (fun s => V s y) s -
      WithLp.toLp 2 (0, (A s y).re • ((V s y).snd * imQ (direction he u y)))) := by
  have h1 : fieldTerm 1 (direction he u y) (A s y) (φ s y) (V s y) =
      fieldTerm (-1) (direction he u y) (A s y) (φ s y) (V s y) -
        WithLp.toLp 2 (0, (A s y).re • ((V s y).snd * imQ (direction he u y))) := by
    have h2 (r : ℝ) (a b : ℍ[ℝ]) : (1 / 2 : ℝ) • ((a - r) * b) =
        (1 / 2 : ℝ) • ((a - (-r : ℝ)) * b) - r • b := by
      ext <;> simp <;> ring
    rw [fieldTerm, fieldTerm, one_mul, neg_one_mul, mul_assoc, h2, mul_assoc, add_sub_assoc]
    refine congrArg (massTerm _ _ + ·) (pair_ext ?_ ?_) <;> simp
  rw [pathHessian_eq, pathHessian_eq, h1]
  module

/-- The linearised equations in a tube, for fields with support there. -/
theorem pathHessian_one_eq_tubeField (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hμ : ∀ t, T.shear t = 0) {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : ContDiff ℝ ∞ fun c : ℂ × ℂ => x c.1 c.2) (hy : ContDiff ℝ ∞ fun c : ℂ × ℂ => y c.1 c.2)
    (hV : ∀ s p, ‖p.2‖ < T.radius → V s (T p) = tubeField ν k ρ x y s p)
    (hAφ : ∀ s p, ‖p.2‖ < T.radius → V s (T p) ≠ 0 →
      A s (T p) = tubeForm ν k ρ g s p ∧ φ s (T p) = tubeSpinor κ ν k ρ P g s p)
    (hp : ‖p.2‖ < T.radius) : pathHessian he u 1 A φ V s (T p) =
      tubeField ν k ρ (hessianFirst κ ρ P g x y) (hessianSecond κ ρ P g x y) s p := by
  have h1 := pathHessian_eq_tubeField hT hn hν hμ hx hy hV hAφ hp (s := s)
  obtain ⟨hd, hd'⟩ := fderiv_tubeField (ν := ν) (k := k) (ρ := ρ) (s := s) (p := p)
    (hx.differentiable (by simp) _) (hy.differentiable (by simp) _)
  have h2 := (congrArg (fun f => deriv f s) (funext fun s => hV s p hp)).trans
    (hd.hasFDerivAt.comp_hasDerivAt s (f := fun s => (s, p))
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))).deriv
  rw [hd'] at h2
  have h3 : (A s (T p)).re • ((V s (T p)).snd * imQ (direction he u (T p))) =
      (tubeForm ν k ρ g s p).re • ((V s (T p)).snd * imQ ![-1, 0, 0]) := by
    rw [hT.direction_eq p hp]
    rcases eq_or_ne (V s (T p)) 0 with h | h
    · simp [h]
    · rw [(hAφ s p hp h).1]
  have h4 (r : ℝ) (x y : EuclideanSpace ℂ (Fin 2)) :
      WithLp.toLp 2 (0, r • ((pairValue x y).snd * imQ ![-1, 0, 0])) =
        pairValue !₂[0, -I * r * x 1] !₂[0, -I * r * y 1] := by
    refine pair_ext ?_ ?_
    · ext <;> simp [pairValue_components]
    · ext <;> simp [pairValue_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hx' (i : Fin 2) : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) (flatPoint ν ρ s p) :=
    (contDiff_component hx i).differentiable (by simp) _
  have hy' (i : Fin 2) : DifferentiableAt ℝ (fun c : ℂ × ℂ => y c.1 c.2 i) (flatPoint ν ρ s p) :=
    (contDiff_component hy i).differentiable (by simp) _
  rw [pathHessian_one_eq, h1, h2, h3, hV s p hp, tubeField, tubeField, tubeField, h4]
  simp only [fderiv_prod_apply (hx' _), fderiv_prod_apply (hy' _), tubeForm]
  rw [← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _),
    ← pairEquiv_apply (_, _), ← map_smul, ← map_sub, ← map_add]
  have f1 : (⟨1, 0⟩ : ℂ) = 1 := rfl
  simp only [hessianFirst, hessianSecond, adjointFirst, adjointSecond, baseDel, baseBar, del, dbar]
  generalize flatPoint ν ρ s p = c
  generalize realConnection (fun b => g b c.2) c.1 = q'
  have g1 : q' + conj q' = 2 * q'.re := by
    rw [add_conj]
    push_cast
    ring
  congr 1
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [f1]
  · ring
  · linear_combination exp (k * p.1 * I) * I * x c.1 c.2 1 * g1
  · linear_combination exp ((k + ν) * p.1 * I) * I * y c.1 c.2 1 * g1

/-- The linearised equations are local. -/
theorem pathHessian_eq_zero [T2Space Y] (hd : d < T.radius) (h0 : ∀ s, ∀ y ∉ T.image d, V s y = 0)
    {y : Y} (hy : y ∉ T.image T.radius) (r : ℝ) : pathHessian he u r A φ V s y = 0 := by
  have h1 (s : ℝ) : V s y = 0 := h0 s y fun ⟨p, hp, h⟩ => hy ⟨p, lt_trans hp hd, h⟩
  have h2 (k : Fin 3) : frameDeriv e k (V s) y = 0 :=
    frameDeriv_eq_zero_of_notMem_tsupport e k (notMem_tsupport_iff_eventuallyEq.2
      (T.eventuallyEq_zero hd (h0 s) fun ⟨p, hp, h⟩ => hy ⟨p, lt_of_le_of_lt hp hd, h⟩))
  simp [pathHessian_eq, FarTopology.InstantonClosed.systemApply, h1, h2, fieldTerm]

/-- The norm in mean square of a path of fields in flat coordinates. -/
theorem sq_mul_pathMean_sq [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hσ : σ = 1 ∨ σ = -1)
    (hρ : 0 < ρ) (hd : d < T.radius) {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} {k₁ k₂ k₃ k₄ : ℤ}
    (hx : IsEndField T.period (σ * ν * T.period) S k₁ k₂ x)
    (hy : IsEndField T.period (σ * ν * T.period) S k₃ k₄ y)
    (h0 : ∀ b z, ρ * d ≤ ‖z‖ → x b z = 0 ∧ y b z = 0)
    (hV : ∀ s p, ‖p.2‖ < T.radius → ‖V s (T p)‖ ^ 2 =
      ‖x (σ * (flatPoint ν ρ s p).1) (flatPoint ν ρ s p).2‖ ^ 2 +
        ‖y (σ * (flatPoint ν ρ s p).1) (flatPoint ν ρ s p).2‖ ^ 2)
    (hV0 : ∀ s, ∀ y ∉ T.image T.radius, V s y = 0) :
    ρ ^ 2 * pathMean e V ^ 2 = endIntegral T.period fun b z => ‖x b z‖ ^ 2 + ‖y b z‖ ^ 2 := by
  have h1 (k : ℤ) (φ : ℝ) : ‖exp (-(k * φ * I))‖ = 1 := by
    rw [← ofReal_intCast, ← ofReal_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
  have h2 {k l : ℤ} {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
      (hx : IsEndField T.period (σ * ν * T.period) S k l x) (b z : ℂ) :
      ‖x (b + T.period * I) (exp (-((σ * ν * T.period : ℝ) * I)) * z)‖ ^ 2 = ‖x b z‖ ^ 2 := by
    rw [hx.apply_add, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [h1, -ofReal_mul]
  rw [pathMean, Real.sq_sqrt (integral_nonneg fun q => sq_nonneg _)]
  exact (sq_mul_integral_path he hσ hρ (F := fun s y => ‖V s y‖ ^ 2)
    ((hx.contDiff.continuous.norm.pow 2).add (hy.contDiff.continuous.norm.pow 2))
    (hx.hasEndSupport.map₂ hy.hasEndSupport (F := fun x y => ‖x‖ ^ 2 + ‖y‖ ^ 2) (by simp))
    (fun b z => by rw [h2 hx, h2 hy]) hd (fun b z hz => by simp [h0 b z hz]) hV
    fun s y hy => by simp [hV0 s y hy]).2

/-- **Norms in mean square in flat coordinates.** -/
theorem exists_sq_mul_pathMean_sq [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (hT : T.IsAdapted he u v b₀) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hν : ∀ t, T.rotation t = ν) (hμ : ∀ t, T.shear t = 0) (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ)
    (hd : d ≤ T.radius) (hk : exp (k * T.period * I) = exp (m * ν * T.period * I))
    (hg : IsEndPair T.period (σ * ν * T.period) S m g (endSection P g))
    (hAφ : ∀ s p, S < σ * s → ‖p.2‖ < d → A s (T p) = tubeForm ν k ρ (fun b => g (σ * b)) s p ∧
      φ s (T p) = tubeSpinor κ ν k ρ (fun b => P (σ * b)) (fun b => g (σ * b)) s p)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun q : ℝ × Y => V q.1 q.2)
    (hc : HasCompactSupport fun q : ℝ × Y => V q.1 q.2)
    (hs : tsupport (fun q : ℝ × Y => V q.1 q.2) ⊆ {q | S < σ * q.1 ∧ q.2 ∈ T.image d}) :
    ∃ x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2), IsEndField T.period (σ * ν * T.period) S 1 m x ∧
      IsEndField T.period (σ * ν * T.period) S 0 (m + 1) y ∧
      ρ ^ 2 * pathMean e V ^ 2 = endIntegral T.period (fun b z => ‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) ∧
      ρ ^ 2 * pathMean e (pathHessian he u (-1) A φ V) ^ 2 = endIntegral T.period (fun b z =>
        ‖adjointFirst κ ρ P g x y b z‖ ^ 2 + ‖adjointSecond κ ρ P g x y b z‖ ^ 2) ∧
      ρ ^ 2 * pathMean e (pathHessian he u 1 A φ V) ^ 2 = endIntegral T.period fun b z =>
        ‖hessianFirst κ ρ P g x y b z‖ ^ 2 + ‖hessianSecond κ ρ P g x y b z‖ ^ 2 := by
  obtain ⟨x, y, d', hd', h0, hx, hy, hxy, hF⟩ := exists_isEndField he hσ hρ hd hk hV hc hs
  have hσ1 : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨d₁, h1, h2⟩ := exists_between hd'
  have h3 {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun c : ℂ × ℂ => x c.1 c.2) :
      ContDiff ℝ ∞ fun c : ℂ × ℂ => x (σ * c.1) c.2 :=
    hx.comp (f := fun c : ℂ × ℂ => (σ * c.1, c.2))
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have h4 {b z : ℂ} (hz : ρ * d₁ ≤ ‖z‖) :
      ∀ᶠ c : ℂ × ℂ in 𝓝 (b, z), x c.1 c.2 = 0 ∧ y c.1 c.2 = 0 := by
    filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually_const_lt
      ((mul_lt_mul_of_pos_left h1 hρ).trans_le hz)] with c hc using hxy _ _ (le_of_lt hc)
  have h5 (b : ℂ) {z : ℂ} (hz : ρ * d₁ ≤ ‖z‖) :=
    component_eq_zero ((h4 (b := b) hz).mono fun c hc => hc.1)
  have h6 (b : ℂ) {z : ℂ} (hz : ρ * d₁ ≤ ‖z‖) :=
    component_eq_zero ((h4 (b := b) hz).mono fun c hc => hc.2)
  have h7 (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) (h : V s (T p) ≠ 0) :
      A s (T p) = tubeForm ν k ρ (fun b => g (σ * b)) s p ∧
        φ s (T p) = tubeSpinor κ ν k ρ (fun b => P (σ * b)) (fun b => g (σ * b)) s p := by
    have h8 := hs (subset_tsupport _ (Function.mem_support.2 h : (s, T p) ∈ _))
    exact hAφ s p h8.1 ((T.apply_mem_image hp hd).1 h8.2)
  have h8 {k l : ℤ} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
      (hx : IsEndField T.period (σ * ν * T.period) S k l x)
      (hy : IsEndField T.period (σ * ν * T.period) S k l y) :
      IsEndField T.period (σ * ν * T.period) S k l fun b z => (ρ : ℂ) • x b z + y b z := by
    simpa using hx.smul_sub (hy.smul_sub hy 0) ρ
  refine ⟨x, y, hx, hy, sq_mul_pathMean_sq he hσ hρ hd' hx hy hxy (fun s p hp => ?_) fun s y hy =>
    h0 s y fun ⟨p, hp, h⟩ => hy ⟨p, lt_trans hp hd', h⟩, ?_, ?_⟩
  · rw [hF s p hp, norm_tubeField_sq, norm_smul, hσ1, one_mul]
  · refine sq_mul_pathMean_sq he hσ hρ h2
      ((hg.isEndField_adjointLinearised hy).smul_sub (hg.isEndField_base hx).1 ρ)
      ((hg.isEndField_linearised hx).smul_sub (hg.isEndField_base hy).2 ρ) (fun b z hz => ?_)
      (fun s p hp => ?_) fun s y hy => pathHessian_eq_zero hd' h0 hy _
    · constructor
      · ext i
        fin_cases i <;> simp [adjointFirst, adjointLinearised, baseDel, del, h5 b hz, h6 b hz]
      · ext i
        fin_cases i <;> simp [adjointSecond, linearised, baseBar, dbar, h5 b hz, h6 b hz]
    · rw [pathHessian_eq_tubeField hT hn hν hμ (h3 hx.contDiff)
        ((h3 hy.contDiff).const_smul (σ : ℂ)) hF h7 hp, norm_tubeField_sq,
        (adjoint_comp_mul hσ _ _).1.1, (adjoint_comp_mul hσ _ _).1.2, norm_smul, hσ1, one_mul]
  · refine sq_mul_pathMean_sq he hσ hρ h2
      (h8 (hg.isEndField_adjointLinearised hy) (hg.isEndField_base hx).2)
      (h8 (hg.isEndField_linearised hx) (hg.isEndField_base hy).1) (fun b z hz => ?_)
      (fun s p hp => ?_) fun s y hy => pathHessian_eq_zero hd' h0 hy _
    · constructor
      · ext i
        fin_cases i <;> simp [hessianFirst, adjointLinearised, baseBar, dbar, del, h5 b hz, h6 b hz]
      · ext i
        fin_cases i <;> simp [hessianSecond, linearised, baseDel, dbar, del, h5 b hz, h6 b hz]
    · rw [pathHessian_one_eq_tubeField hT hn hν hμ (h3 hx.contDiff)
        ((h3 hy.contDiff).const_smul (σ : ℂ)) hF h7 hp, norm_tubeField_sq,
        (adjoint_comp_mul hσ _ _).2.1, (adjoint_comp_mul hσ _ _).2.2, norm_smul, hσ1, one_mul]

end SeibergWitten.VortexEnd
