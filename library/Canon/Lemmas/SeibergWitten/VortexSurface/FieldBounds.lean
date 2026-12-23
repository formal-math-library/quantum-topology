/-
Bounds for the explicit field along a holomorphic curve and its first derivatives.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FarField
import Canon.Lemmas.SeibergWitten.VortexSurface.ProfileBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDerivative

/-!
# Bounds for the vortex along a curve

The vortex of width `ρ⁻¹` along the zeros of a section `σ` has a connection of size `ρ`. The
covariant derivatives of its spinor are of size `ρ ^ 2` at the zeros, and of size `ρ` elsewhere.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_pathCurvature_le`: the size of a curvature.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_fieldBounds`: the constant in the bounds.
* `SeibergWitten.VortexSurface.abs_inner_vortexForm_le`: the size of the connection.
* `SeibergWitten.VortexSurface.norm_spinorDeriv_vortexSpinor_le`: the covariant derivatives.
-/

open Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {t : ℝ} {y : Y}

/-- Constants have no derivatives. -/
theorem pathDeriv_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (w : W) (h : ℍ[ℝ]) :
    pathDeriv e (fun _ _ => w) t y h = 0 := by
  have h1 (i : Fin 3) : frameDeriv e i (fun _ : Y => w) y = 0 :=
    FrameHodge.frameDeriv_constant w i y
  simp [pathDeriv, h1]

/-- Bounds for the derivative from bounds along the frame. -/
theorem norm_pathDeriv_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
    {C : ℝ} (hf : ∀ k, ‖pathDeriv e f t y (unit k)‖ ≤ C) (h : ℍ[ℝ]) :
    ‖pathDeriv e f t y h‖ ≤ 4 * C * ‖h‖ := by
  rw [pathDeriv_eq_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => C * ‖h‖) fun k _ => ?_).trans_eq (by simp; ring)
  rw [norm_smul, mul_comm]
  refine mul_le_mul (hf k) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hf k))
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_unit, one_mul])

/-- Smooth functions with bounded derivatives. -/
theorem exists_norm_pathDeriv_le_of_forall {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} (hf : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e f l t y‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t y h, ‖pathDeriv e f t y h‖ ≤ C * ‖h‖ := by
  choose C hC using fun k : Fin 4 => hf [k]
  refine ⟨4 * ∑ k, |C k|, by positivity, fun t y => norm_pathDeriv_le fun k => ?_⟩
  exact (hC k t y).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ k)))

/-- The components of a quaternion are not larger than its norm. -/
theorem abs_imPart_le (q : ℍ[ℝ]) (k : Fin 3) : |imPart q k| ≤ ‖q‖ ∧ |q.re| ≤ ‖q‖ := by
  have h1 (w : ℍ[ℝ]) (hw : ‖w‖ = 1) : |⟪w, q⟫| ≤ ‖q‖ := by
    simpa [hw] using abs_real_inner_le_norm w q
  have h0 : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
  constructor
  · have h2 := h1 (unit k.succ) (norm_unit _)
    fin_cases k <;> simpa [Quaternion.inner_def, h0, imPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      using h2
  · simpa [Quaternion.inner_def] using h1 1 (by simp)

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Bounds for the section `σ`, the one-form `P` and the spinor `B` by one constant. -/
structure HasFieldBounds (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (K : ℝ) :
    Prop where
  one_le : 1 ≤ K
  norm_le (t : ℝ) (y : Y) : ‖σ t y‖ ≤ K
  norm_form_le (t : ℝ) (y : Y) : ‖P t y‖ ≤ K
  norm_spinor_le (t : ℝ) (y : Y) : ‖B t y‖ ≤ K
  norm_deriv_le (t : ℝ) (y : Y) (h : ℍ[ℝ]) : ‖pathDeriv e σ t y h‖ ≤ K * ‖h‖
  norm_deriv_spinor_le (t : ℝ) (y : Y) (h : ℍ[ℝ]) : ‖pathDeriv e B t y h‖ ≤ K * ‖h‖
  norm_betaPart_le (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    ‖betaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖ ≤ K * ‖σ t y‖ * ‖h‖
  norm_dirac_le (y : Y) (q : ℍ[ℝ]) : ‖dirac he u y 0 q 0‖ ≤ K * ‖q‖
  norm_pathCurvature_le (t : ℝ) (y : Y) : ‖pathCurvature he u P t y‖ ≤ K

variable {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}

/-- The derivative of a section stays in the line bundle up to terms of order zero. -/
theorem betaPart_pathDeriv (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    betaPart (v t y) (direction he u y) (pathDeriv e σ t y h) =
      (1 / 2 : ℝ) • ((σ t y * imQ (pathDeriv e (fun _ => direction he u) t y h) -
        imQ (pathDeriv e v t y h) * σ t y) * imQ (direction he u y)) := by
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hv1 := hv.mdifferentiableAt (x := (t, y)) (by simp)
  have hn2 := (LargeField.isSmoothFunctionFamily_const (P := ℝ) hn).mdifferentiableAt (x := (t, y))
    (by simp)
  have h1 := pathDeriv_bilin (e := e) ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).comp imQCLM) hv1 hσ1 h
  have h2 := pathDeriv_bilin (e := e) ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.comp imQCLM).flip hσ1
    (g := fun _ => direction he u) hn2 h
  have h3 : imQ (pathDeriv e v t y h) * σ t y + imQ (v t y) * pathDeriv e σ t y h =
      pathDeriv e σ t y h * imQ (direction he u y) +
        σ t y * imQ (pathDeriv e (fun _ => direction he u) t y h) :=
    h1.symm.trans (Eq.trans (congrArg (fun f => pathDeriv e f t y h)
      (funext fun s => funext fun z => hσv s z)) h2)
  have h4 : imQ (v t y) * pathDeriv e σ t y h * imQ (direction he u y) = -pathDeriv e σ t y h +
      (σ t y * imQ (pathDeriv e (fun _ => direction he u) t y h) -
        imQ (pathDeriv e v t y h) * σ t y) * imQ (direction he u y) := by
    rw [eq_sub_of_add_eq' h3, add_sub_assoc, add_mul, mul_assoc,
      imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg_one]
  rw [betaPart, h4]
  module

/-- The terms of order zero in the connection of the vacuum are small near the zeros. -/
theorem HasFieldBounds.norm_sectionTerm_le {K : ℝ} (hK : HasFieldBounds he u v σ P B K)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (t : ℝ) (y : Y) :
    ‖sectionTerm he u v σ t y‖ ≤ 5 * K * ‖σ t y‖ ^ 2 := by
  have h1 (q : ℍ[ℝ]) (hq : ‖q‖ ≤ K * ‖σ t y‖) :
      ‖σ t y * imQ (direction he u y) * star q‖ ≤ K * ‖σ t y‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_imQ (hn1 y), mul_one, norm_star]
    nlinarith [norm_nonneg (σ t y)]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sum_le_of_le _ (n := fun _ => K * ‖σ t y‖ ^ 2)
    fun k _ => ?_) (h1 _ (hK.norm_dirac_le y (σ t y)))).trans_eq (by simp; ring))
  rw [norm_mul, norm_unit, mul_one]
  exact h1 _ ((hK.norm_betaPart_le t y (unit k)).trans_eq (by rw [norm_unit, mul_one]))

section Compact

variable [CompactSpace Y]

/-- The terms of order zero of the Dirac operator are bounded. -/
theorem exists_norm_dirac_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ C : ℝ, ∀ y q, ‖dirac he u y 0 q 0‖ ≤ C * ‖q‖ := by
  obtain ⟨C, -, hC⟩ := exists_norm_pathDirac_le hn
  refine ⟨C, fun y q => ?_⟩
  have h1 : (fun i => frameDeriv e i (fun _ : Y => q) y) = 0 :=
    funext fun i => FrameHodge.frameDeriv_constant q i y
  simpa [pathDirac, h1, pathDeriv_const] using hC (fun _ _ => q) 0 y

/-- The curvature is bounded by the one-form and its first derivatives. -/
theorem exists_norm_pathCurvature_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (K : ℝ),
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => P p.1 p.2) (t, y) →
      ‖P t y‖ ≤ K → (∀ k, ‖pathDeriv e P t y (unit k)‖ ≤ K) →
        ‖pathCurvature he u P t y‖ ≤ C * (1 + K) := by
  have h1 (i j l : Fin 3) : ∃ C, ∀ y ∈ Set.univ, ‖structureFunction he i j l y‖ ≤ C :=
    isCompact_univ.exists_bound_of_continuousOn
      (contMDiff_structureFunction he i j l).continuous.continuousOn
  have h2 (i j : Fin 3) : ∃ C, ∀ y ∈ Set.univ, ‖areaComponent e (direction he u) i j y‖ ≤ C :=
    isCompact_univ.exists_bound_of_continuousOn
      (contMDiff_areaComponent he hn i j).continuous.continuousOn
  choose S hS using h1
  choose R hR using h2
  have hS0 (i j l : Fin 3) (y : Y) : |structureFunction he i j l y| ≤ |S i j l| :=
    (hS i j l y trivial).trans (le_abs_self _)
  have hR0 (i j : Fin 3) (y : Y) : |areaComponent e (direction he u) i j y| ≤ |R i j| :=
    (hR i j y trivial).trans (le_abs_self _)
  refine ⟨‖imQCLM‖ * ∑ k : Fin 3, (4 + ∑ l, |S (k + 1) (k + 2) l| + |R (k + 1) (k + 2)|),
    by positivity, fun P t y K hP hK hK' => ?_⟩
  have hK0 := (norm_nonneg _).trans hK
  have hd (k : Fin 3) : ‖frameDeriv e k (P t) y‖ ≤ K := by
    have h3 := hK' k.succ
    fin_cases k <;> simpa [pathDeriv, unit] using h3
  have hd0 : ‖deriv (fun s => P s y) t‖ ≤ K := by
    have h3 := hK' 0
    simpa [pathDeriv, unit] using h3
  rw [pathCurvature_eq hP]
  refine (imQCLM.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have h3 : 0 ≤ (4 + ∑ l, |S (k + 1) (k + 2) l| + |R (k + 1) (k + 2)|) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun k : Fin 3 => 4 + ∑ l, |S (k + 1) (k + 2) l| + |R (k + 1) (k + 2)|)
    (fun i _ => by positivity) (Finset.mem_univ k)) (by positivity))
  have h4 : |∑ l, structureFunction he (k + 1) (k + 2) l y * imPart (P t y) l| ≤
      (∑ l, |S (k + 1) (k + 2) l|) * K := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hS0 _ _ _ _) ((abs_imPart_le _ _).1.trans hK) (abs_nonneg _) (abs_nonneg _)
  have h5 := hR0 (k + 1) (k + 2) y
  have h6 := (abs_imPart_le (deriv (fun s => P s y) t) k).1.trans hd0
  have h7 := (abs_imPart_le (frameDeriv e k (P t) y) k).2.trans (hd k)
  have h8 := (abs_imPart_le (frameDeriv e (k + 1) (P t) y) (k + 2)).1.trans (hd (k + 1))
  have h9 := (abs_imPart_le (frameDeriv e (k + 2) (P t) y) (k + 1)).1.trans (hd (k + 2))
  rw [Real.norm_eq_abs]
  have h10 : 0 ≤ ∑ l, |S (k + 1) (k + 2) l| := by positivity
  have h11 := abs_nonneg (R (k + 1) (k + 2))
  rw [abs_le] at *
  constructor <;> nlinarith

/-- **The fields of a normal section are bounded.** -/
theorem IsNormalSection.exists_fieldBounds {Ω : Set (ℝ × Y)}
    (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C) :
    ∃ K, HasFieldBounds he u v σ P B K := by
  obtain ⟨C, hC⟩ := hσ.exists_norm_le []
  obtain ⟨C₁, -, h1⟩ := exists_norm_pathDeriv_le_of_forall (f := σ) fun l =>
    (hσ.exists_norm_le l).imp fun C h t y => (h t y).1
  obtain ⟨C₂, -, h2⟩ := exists_norm_pathDeriv_le_of_forall (f := B) fun l =>
    (hσ.exists_norm_le l).imp fun C h t y => (h t y).2.2
  obtain ⟨C₃, -, h3⟩ := exists_norm_pathDeriv_le_of_forall (f := P) fun l =>
    (hσ.exists_norm_le l).imp fun C h t y => (h t y).2.1
  obtain ⟨C₄, -, h4⟩ := exists_norm_pathDeriv_le_of_forall hvl
  obtain ⟨C₅, -, h5⟩ := exists_norm_pathDeriv_le he hn
  obtain ⟨C₆, h6⟩ := exists_norm_dirac_le hn
  obtain ⟨C₇, -, h7⟩ := exists_norm_pathCurvature_le hn
  have hQ (w : Fin 3 → ℝ) : ‖imQ w‖ ≤ ‖imQCLM‖ * ‖w‖ := imQCLM.le_opNorm w
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ ({1, C, C₁, C₂, ‖imQCLM‖ * (4 * C₅ + C₄), C₆,
    C₇ * (1 + max C C₃)} : Finset ℝ), x ≤ K := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK
  obtain ⟨hK1, hK2, hK3, hK4, hK5, hK6, hK7⟩ := hK
  refine ⟨K, hK1, fun t y => (hC t y).1.trans hK2, fun t y => (hC t y).2.1.trans hK2,
    fun t y => (hC t y).2.2.trans hK2,
    fun t y h => (h1 t y h).trans (mul_le_mul_of_nonneg_right hK3 (norm_nonneg h)),
    fun t y h => (h2 t y h).trans (mul_le_mul_of_nonneg_right hK4 (norm_nonneg h)),
    fun t y h => ?_, fun y q => (h6 y q).trans (mul_le_mul_of_nonneg_right hK6 (norm_nonneg q)),
    fun t y => (h7 P t y _ (hσ.contMDiff_form.mdifferentiableAt (by simp))
      ((hC t y).2.1.trans (le_max_left _ _)) fun k => ?_).trans hK7⟩
  · rw [betaPart_pathDeriv hn hn1 hv hσ.contMDiff hσ.imQ_mul, norm_smul, norm_mul,
      norm_imQ (hn1 y), mul_one, Real.norm_of_nonneg (by norm_num)]
    have h8 := norm_sub_le (σ t y * imQ (pathDeriv e (fun _ => direction he u) t y h))
      (imQ (pathDeriv e v t y h) * σ t y)
    rw [norm_mul, norm_mul] at h8
    have h9 := mul_le_mul_of_nonneg_left ((hQ _).trans (mul_le_mul_of_nonneg_left
      (norm_pathDeriv_le (fun k => h5 k t y) h) (norm_nonneg imQCLM))) (norm_nonneg (σ t y))
    have h10 := mul_le_mul_of_nonneg_right ((hQ _).trans (mul_le_mul_of_nonneg_left (h4 t y h)
      (norm_nonneg imQCLM))) (norm_nonneg (σ t y))
    have h11 := mul_le_mul_of_nonneg_right hK5 (mul_nonneg (norm_nonneg (σ t y)) (norm_nonneg h))
    linarith [norm_nonneg (σ t y * imQ (pathDeriv e (fun _ => direction he u) t y h) -
      imQ (pathDeriv e v t y h) * σ t y)]
  · exact (h3 t y _).trans (by rw [norm_unit, mul_one]; exact le_max_right _ _)

end Compact

section Vortex

variable {κ ρ C K δ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) (hρ : 0 < ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)

include hg hρ hn hn1 hv hv1 hσ hσv hB

omit hB in
/-- The connection of the vortex is that of the vacuum along the section, up to a bounded term. -/
theorem abs_inner_vortexForm_add_le (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    |⟪vortexForm he u v g ρ P σ t y, h⟫ + 2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖) *
      ⟪pathDeriv e σ t y h, σ t y * imQ (direction he u y)⟫| ≤ 11 * C * K * ‖h‖ := by
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hC0 := hC.nonneg
  have hH := hC.sq_mul_slope_le hr
  have hH1 := hC.abs_one_add_le_const hr
  rw [inner_vortexForm hg hρ hn hn1 hv hv1 hσ hσv]
  have h1 := (abs_real_inner_le_norm (P t y) h).trans
    (mul_le_mul_of_nonneg_right (hK.norm_form_le t y) (norm_nonneg h))
  have h2 := (abs_real_inner_le_norm (sectionTerm he u v σ t y) h).trans
    (mul_le_mul_of_nonneg_right (hK.norm_sectionTerm_le hn1 t y) (norm_nonneg h))
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  calc _ = |(1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) * ⟪P t y, h⟫ -
        2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪sectionTerm he u v σ t y, h⟫| := by
        congr 1
        ring
    _ ≤ |1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)| * |⟪P t y, h⟫| +
        2 * ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * |⟪sectionTerm he u v σ t y, h⟫| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (a := 2 * ρ ^ 2) (by positivity)]
    _ ≤ C * (K * ‖h‖) +
        2 * ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * (5 * K * ‖σ t y‖ ^ 2 * ‖h‖) := by gcongr
    _ = C * (K * ‖h‖) + 10 * K * ‖h‖ * ((ρ * ‖σ t y‖) ^ 2 * |slope g (ρ * ‖σ t y‖)|) := by ring
    _ ≤ C * (K * ‖h‖) + 10 * K * ‖h‖ * C := by gcongr
    _ = _ := by ring

omit hB in
/-- The connection of the vortex is not larger than `ρ`. -/
theorem abs_inner_vortexForm_le (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K) (h1 : 1 ≤ ρ) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    |⟪vortexForm he u v g ρ P σ t y, h⟫| ≤ 13 * C * K * ρ * ‖h‖ := by
  have hC0 := hC.nonneg
  have hL := hC.radius_mul_slope_le (r := ρ * ‖σ t y‖) (by positivity)
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have h2 := abs_inner_vortexForm_add_le hg hρ hn hn1 hv hv1 hσ hσv hC hK t y h
  have h3 : |⟪pathDeriv e σ t y h, σ t y * imQ (direction he u y)⟫| ≤ K * ‖h‖ * ‖σ t y‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_imQ (hn1 y), mul_one]
    exact mul_le_mul_of_nonneg_right (hK.norm_deriv_le t y h) (norm_nonneg _)
  have h4 : |2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖) *
      ⟪pathDeriv e σ t y h, σ t y * imQ (direction he u y)⟫| ≤ 2 * C * K * ρ * ‖h‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (a := 2 * ρ ^ 2) (by positivity)]
    calc _ ≤ 2 * ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * (K * ‖h‖ * ‖σ t y‖) := by gcongr
      _ = 2 * K * ρ * ‖h‖ * (ρ * ‖σ t y‖ * |slope g (ρ * ‖σ t y‖)|) := by ring
      _ ≤ 2 * K * ρ * ‖h‖ * C := by gcongr
      _ = _ := by ring
  have h5 := abs_sub_abs_le_abs_add ⟪vortexForm he u v g ρ P σ t y, h⟫
    (2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪pathDeriv e σ t y h, σ t y * imQ (direction he u y)⟫)
  have h6 : 11 * C * K * ‖h‖ ≤ 11 * C * K * ρ * ‖h‖ := by
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1) (norm_nonneg h)
  linarith

/-- **The covariant derivative of the spinor of the vortex** is large only near the centre. -/
theorem norm_spinorDeriv_vortexSpinor_le (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K) (h1 : 1 ≤ ρ) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    ‖spinorDeriv he u (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) t y h‖ ≤
      (√(2 * κ) + √(κ / 2)) * (20 * C ^ 3 * K ^ 2) *
        (ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) + ρ) * ‖h‖ := by
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hC0 := hC.nonneg
  have hE := hC.exp_le hr
  have hxE := hC.radius_mul_exp_le hr
  have hH := hC.sq_mul_slope_le hr
  have hH1 := hC.abs_one_add_le hr
  have hH1' := hC.abs_one_add_le_const hr
  have hxL := hC.radius_mul_exp_neg_mul_slope_le hr
  have hb0 := hC.one_sub_mul_exp_neg_nonneg hr
  have hb' := hC.one_sub_mul_exp_neg_le_const hr
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have hn2 (q : ℍ[ℝ]) : ‖q * imQ (direction he u y)‖ = ‖q‖ := by
    rw [norm_mul, norm_imQ (hn1 y), mul_one]
  have hS := hK.norm_deriv_le t y h
  have hSσ : |⟪pathDeriv e σ t y h, σ t y⟫| ≤ K * ‖h‖ * ‖σ t y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have hc : |ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪sectionTerm he u v σ t y, h⟫ -
      1 / 2 * (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) * ⟪P t y, h⟫| ≤
        6 * C * K * ‖h‖ := by
    have h2 := (abs_real_inner_le_norm (P t y) h).trans
      (mul_le_mul_of_nonneg_right (hK.norm_form_le t y) (norm_nonneg h))
    have h3 := (abs_real_inner_le_norm (sectionTerm he u v σ t y) h).trans
      (mul_le_mul_of_nonneg_right (hK.norm_sectionTerm_le hn1 t y) (norm_nonneg h))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (a := ρ ^ 2) (by positivity),
      abs_of_nonneg (a := (1 / 2 : ℝ)) (by positivity)]
    calc _ ≤ ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * (5 * K * ‖σ t y‖ ^ 2 * ‖h‖) +
          1 / 2 * C * (K * ‖h‖) := by gcongr
      _ = 5 * K * ‖h‖ * ((ρ * ‖σ t y‖) ^ 2 * |slope g (ρ * ‖σ t y‖)|) + 1 / 2 * C * (K * ‖h‖) := by
        ring
      _ ≤ 5 * K * ‖h‖ * C + 1 / 2 * C * (K * ‖h‖) := by gcongr
      _ ≤ _ := by linarith [mul_nonneg (mul_nonneg hC0 hK0) (norm_nonneg h)]
  rw [spinorDeriv_vortexSpinor hg hρ hn hn1 hv hv1 hσ hσv hB]
  refine (norm_sub_le_of_le (norm_add_le_of_le
    (r₁ := √(2 * κ) * (7 * C ^ 2 * K * (ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) + ρ) * ‖h‖))
    (r₂ := √(κ / 2) * (8 * C ^ 3 * K ^ 2 * ρ * ‖h‖)) ?_ ?_)
    (r₂ := √(κ / 2) * (4 * C ^ 2 * K ^ 2 * ρ * ‖h‖)) ?_).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 := norm_add_le_of_le (norm_sub_le_of_le
      (a₁ := (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) • pathDeriv e σ t y h)
      (r₁ := C * Real.exp (-(δ * (ρ * ‖σ t y‖))) * (K * ‖h‖))
      (a₂ := ((ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) •
        betaPart (v t y) (direction he u y) (pathDeriv e σ t y h))
      (r₂ := C * (K * ‖σ t y‖ * ‖h‖)) ?_ ?_)
      (a₂ := (ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪sectionTerm he u v σ t y, h⟫ -
        1 / 2 * (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) * ⟪P t y, h⟫) •
          (σ t y * imQ (direction he u y))) (r₂ := 6 * C * K * ‖h‖ * ‖σ t y‖) ?_
    · refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      have h3 : ρ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * Real.exp (-(δ * (ρ * ‖σ t y‖))) ≤
          ρ ^ 2 * C * Real.exp (-(δ * (ρ * ‖σ t y‖))) := by gcongr
      have h4 := mul_le_mul_of_nonneg_left hxE hρ.le
      have h5 : 0 ≤ √(2 * κ) * C * K * ‖h‖ := by positivity
      have h6 := mul_le_mul_of_nonneg_left h3 h5
      have h7 := mul_le_mul_of_nonneg_left h4 h5
      have h8 : 0 ≤ √(2 * κ) * C * K * ‖h‖ *
        (ρ ^ 2 * C * Real.exp (-(δ * (ρ * ‖σ t y‖)))) := by positivity
      linarith
    · rw [norm_smul]
      exact mul_le_mul hH1 hS (norm_nonneg _) (by positivity)
    · rw [norm_smul, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hH (hK.norm_betaPart_le t y h) (norm_nonneg _) hC0
    · rw [norm_smul, hn2]
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  · have h2 := norm_sub_le_of_le (hK.norm_deriv_spinor_le t y h)
      (a₂ := (1 / 2 * ⟪vortexForm he u v g ρ P σ t y, h⟫) • (B t y * imQ (direction he u y)))
      (r₂ := 1 / 2 * (13 * C * K * ρ * ‖h‖) * K) ?_
    · rw [norm_smul, mul_assoc √(κ / 2), norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg hb0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul hb' h2 (norm_nonneg _) (sq_nonneg C)).trans ?_)
        (Real.sqrt_nonneg _)
      have h3 : K * ‖h‖ ≤ C * K ^ 2 * ρ * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have h4 : 1 ≤ C * K * ρ :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC.one_le hK.one_le) h1
        linarith [mul_le_mul_of_nonneg_left h4 hK0]
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg C)
      have h5 : 0 ≤ C ^ 3 * K ^ 2 * ρ * ‖h‖ := by positivity
      linarith
    · rw [norm_smul, hn2, norm_mul, Real.norm_of_nonneg (by positivity)]
      have h3 := abs_inner_vortexForm_le hg hρ hn hn1 hv hv1 hσ hσv hC hK h1 t y h
      exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (hK.norm_spinor_le t y)
        (norm_nonneg _) (by positivity)
  · have h2 : ρ * ‖σ t y‖ * |Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖) +
        Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖))| ≤
          4 * C ^ 2 := by
      have h3 := abs_add_le (Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖))
        (Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)))
      rw [abs_mul, abs_mul, Real.abs_exp, Real.abs_exp] at h3
      have h4 : |2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)| ≤ 3 * C := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg _)]
        linarith [hC.one_le]
      have h5 := mul_le_mul hxE h4 (abs_nonneg _) hC0
      have h6 := mul_le_mul_of_nonneg_left h3 (a := ρ * ‖σ t y‖) (by positivity)
      linarith
    rw [norm_smul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (sq_nonneg ρ), Real.norm_eq_abs ⟪_, _⟫, Real.norm_eq_abs (_ + _)]
    have hX := abs_nonneg (Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖) +
        Real.exp (g (ρ * ‖σ t y‖ : ℝ)) * (2 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)))
    generalize |Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) * slope g (ρ * ‖σ t y‖) + _| = X at h2 hX ⊢
    calc _ ≤ √(κ / 2) * ρ ^ 2 * (K * ‖h‖ * ‖σ t y‖) * X * K :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSσ (by positivity))
            hX) (hK.norm_spinor_le t y) (norm_nonneg _) (by positivity)
      _ = √(κ / 2) * (ρ * K ^ 2 * ‖h‖) * (ρ * ‖σ t y‖ * X) := by ring
      _ ≤ √(κ / 2) * (ρ * K ^ 2 * ‖h‖) * (4 * C ^ 2) := by gcongr
      _ = _ := by ring
  · have h2 : C ^ 2 * K ≤ C ^ 3 * K ^ 2 := by
      have h3 := one_le_mul_of_one_le_of_one_le hC.one_le hK.one_le
      linarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg C) hK0)]
    have h3 : C ^ 2 * K ^ 2 ≤ C ^ 3 * K ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hC.one_le (mul_nonneg (sq_nonneg C) (sq_nonneg K))]
    have h4 : ρ ≤ ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) + ρ :=
      le_add_of_nonneg_left (by positivity)
    calc _ ≤ √(2 * κ) * (7 * (C ^ 3 * K ^ 2) *
            (ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) + ρ) * ‖h‖) +
          √(κ / 2) * (8 * (C ^ 3 * K ^ 2) *
            (ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) + ρ) * ‖h‖) +
          √(κ / 2) * (4 * (C ^ 3 * K ^ 2) *
            (ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) + ρ) * ‖h‖) := by
          have h5 : 0 ≤ ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) + ρ := by positivity
          refine add_le_add_three ?_ ?_ ?_ <;>
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
              (Real.sqrt_nonneg _)
          · linarith [mul_le_mul_of_nonneg_right h2 h5]
          · linarith [mul_le_mul_of_nonneg_left h4 (a := C ^ 3 * K ^ 2) (by positivity)]
          · linarith [mul_le_mul_of_nonneg_left h4 (a := C ^ 3 * K ^ 2) (by positivity),
              mul_le_mul_of_nonneg_right h3 hρ.le]
      _ ≤ _ := by
          have h5 : 0 ≤ C ^ 3 * K ^ 2 * (ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) + ρ) * ‖h‖ := by
            positivity
          linarith [mul_nonneg (Real.sqrt_nonneg (2 * κ)) h5,
            mul_nonneg (Real.sqrt_nonneg (κ / 2)) h5]

end Vortex

end SeibergWitten.VortexSurface
