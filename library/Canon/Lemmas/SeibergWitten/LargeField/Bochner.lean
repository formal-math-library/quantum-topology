/-
The formula of Bochner for the derivatives of a path of spinors.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Curvature
import Canon.Lemmas.SeibergWitten.LargeField.MaximumPrinciple
import Canon.Lemmas.SeibergWitten.LargeField.Parts

/-!
# The formula of Bochner for paths of spinors

The Laplacian of the square of the length of the derivative of a path of spinors is bounded below by
the second derivatives and by the derivative of the Laplacian, up to terms with the curvature of the
path of connections.  The constants are the same for all structures of a smooth family with
parameters in a compact set.

## Main definition

* `SeibergWitten.LargeField.hessianNorm he u a f`: the length of the second covariant derivative.

## Main results

* `SeibergWitten.LargeField.exists_covariantLaplacian_comm`: the commutators of the Laplacian.
* `SeibergWitten.LargeField.exists_le_pathLaplacian_gradientNorm_sq`: the formula of Bochner.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The length of the second covariant derivative of a path of spinors. -/
def hessianNorm (a : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℝ :=
  √(∑ j, gradientNorm he u a (covariantPath he u a j f) t y ^ 2)

variable {he u} {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}

theorem hessianNorm_nonneg (t : ℝ) (y : Y) : 0 ≤ hessianNorm he u a f t y := Real.sqrt_nonneg _

theorem hessianNorm_sq (t : ℝ) (y : Y) : hessianNorm he u a f t y ^ 2 =
    ∑ j, gradientNorm he u a (covariantPath he u a j f) t y ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem gradientNorm_covariantPath_le (j : Option (Fin 3)) (t : ℝ) (y : Y) :
    gradientNorm he u a (covariantPath he u a j f) t y ≤ hessianNorm he u a f t y :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => gradientNorm he u a (covariantPath he u a j f) t y ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- The sum of the lengths of the derivatives up to the second order. -/
theorem jetSize_two_le (t : ℝ) (y : Y) : jetSize he u a 2 f t y ≤
    ‖f t y‖ + 4 * gradientNorm he u a f t y + 16 * hessianNorm he u a f t y := by
  have h (i : Option (Fin 3)) : jetSize he u a 1 (covariantPath he u a i f) t y ≤
      gradientNorm he u a f t y + 4 * hessianNorm he u a f t y :=
    (jetSize_one_le t y).trans (add_le_add (norm_covariantPath_le i t y)
      (mul_le_mul_of_nonneg_left (gradientNorm_covariantPath_le i t y) (by norm_num)))
  refine (add_le_add le_rfl (Finset.sum_le_sum fun i _ => h i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  [CompactSpace Y]

include hE hdir hn hM in
/-- **The commutators of the Laplacian and the covariant derivatives.** -/
theorem exists_covariantLaplacian_comm (j : Option (Fin 3)) :
    ∃ T, IsLowerOrderOn M he u 2 T ∧ ∀ w a f, IsSmoothFunctionFamily a → IsSmoothFunctionFamily f →
      ∀ t y, covariantLaplacian (he w) (u w) a (covariantPath (he w) (u w) a j f) t y =
        covariantPath (he w) (u w) a j (covariantLaplacian (he w) (u w) a f) t y + T w a f t y -
          ((∑ i, pathCurvature (he w) (u w) a i j t y • covariantPath (he w) (u w) a i f t y) +
            ((∑ i, pathDeriv (e w) i (pathCurvature (he w) (u w) a i j) t y) / 2) • f t y) *
              imQ (direction (he w) (u w) y) := by
  choose R hR h using fun i => exists_covariantPath_comm hE hdir hn hM i j
  refine ⟨fun w a f t y => ∑ i, (R i w a (covariantPath (he w) (u w) a i f) t y +
    covariantPath (he w) (u w) a i (R i w a f) t y), IsLowerOrderOn.sum hdir hE hM _ fun i _ =>
      ((hR i).comp_covariantPath hdir i).add hdir ((hR i).covariantPath hdir i),
    fun w a f ha hf t y => ?_⟩
  have hd (i : Option (Fin 3)) {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) :=
    isSmoothFunctionFamily_covariantPath (hdir w) ha i hf
  have hc (i : Option (Fin 3)) := isSmoothFunctionFamily_pathCurvature (hdir w) ha i j
  have h1 (i : Option (Fin 3)) : covariantPath (he w) (u w) a i
      (covariantPath (he w) (u w) a i (covariantPath (he w) (u w) a j f)) t y =
        covariantPath (he w) (u w) a j
          (covariantPath (he w) (u w) a i (covariantPath (he w) (u w) a i f)) t y +
          (R i w a (covariantPath (he w) (u w) a i f) t y +
            covariantPath (he w) (u w) a i (R i w a f) t y) -
          (pathCurvature (he w) (u w) a i j t y • covariantPath (he w) (u w) a i f t y +
            (pathDeriv (e w) i (pathCurvature (he w) (u w) a i j) t y / 2) • f t y) *
              imQ (direction (he w) (u w) y) := by
    have hN : IsSmoothFunctionFamily fun t y => f t y * imQ (direction (he w) (u w) y) :=
      isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf
        (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp (hdir w)))
    have hc' : IsSmoothFunctionFamily fun t y => -(1 / 2) * pathCurvature (he w) (u w) a i j t y :=
      (hc i).const_smul (-(1 / 2))
    have h2 : covariantPath (he w) (u w) a i (covariantPath (he w) (u w) a j f) = fun t y =>
        covariantPath (he w) (u w) a j (covariantPath (he w) (u w) a i f) t y + R i w a f t y +
          (-(1 / 2) * pathCurvature (he w) (u w) a i j t y) •
            (f t y * imQ (direction (he w) (u w) y)) := by
      funext t y
      rw [h i w a f ha hf]
      module
    have h3 := congrFun (congrFun (pathDeriv_comp (e := e w) (φ := fun x => -(1 / 2) * x)
      (by fun_prop) (hc i) i) t) y
    have h4 : deriv (fun x : ℝ => -(1 / 2) * x) (pathCurvature (he w) (u w) a i j t y) =
        -(1 / 2) := by simp
    rw [h2, covariantPath_add i ((hd j (hd i hf)).add ((hR i).smooth w ha hf)) (hc'.smul hN),
      covariantPath_add i (hd j (hd i hf)) ((hR i).smooth w ha hf), covariantPath_smul i hc' hN]
    simp only
    rw [h i w a _ ha (hd i hf), h3, h4, covariantPath_mul_direction (hdir w) (hn w) i hf, add_mul,
      smul_mul_assoc, smul_mul_assoc]
    module
  have h2 : covariantPath (he w) (u w) a j (covariantLaplacian (he w) (u w) a f) t y =
      ∑ i, covariantPath (he w) (u w) a j
        (covariantPath (he w) (u w) a i (covariantPath (he w) (u w) a i f)) t y := by
    have h3 := covariantPath_sum (he := he w) (u := u w) (a := a) Finset.univ j
      (f := fun i => covariantPath (he w) (u w) a i (covariantPath (he w) (u w) a i f))
      fun i => hd i (hd i hf)
    exact congrFun (congrFun h3 t) y
  rw [h2]
  simp only [covariantLaplacian, h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_div,
    Finset.sum_smul, ← Finset.sum_mul]

include hE hdir hn hM in
/-- **The formula of Bochner.**  Here `L` bounds the curvature and `D` its divergence. -/
theorem exists_le_pathLaplacian_gradientNorm_sq : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ a f,
    IsSmoothFunctionFamily a → IsSmoothFunctionFamily f → ∀ t y L D,
      (∀ i j, |pathCurvature (he w) (u w) a i j t y| ≤ L) →
      (∀ j, |∑ i, pathDeriv (e w) i (pathCurvature (he w) (u w) a i j) t y| ≤ D) →
      2 * hessianNorm (he w) (u w) a f t y ^ 2 + 2 * (∑ j, ⟪covariantPath (he w) (u w) a j f t y,
        covariantPath (he w) (u w) a j (covariantLaplacian (he w) (u w) a f) t y⟫) -
      K * gradientNorm (he w) (u w) a f t y * (‖f t y‖ + gradientNorm (he w) (u w) a f t y +
        hessianNorm (he w) (u w) a f t y + L * gradientNorm (he w) (u w) a f t y + D * ‖f t y‖) ≤
      pathLaplacian (e w) (fun t y => gradientNorm (he w) (u w) a f t y ^ 2) t y := by
  choose T hT h using exists_covariantLaplacian_comm hE hdir hn hM
  choose K hK hT' using fun j => (hT j).bound 0
  refine ⟨∑ j, (32 * K j + 8), Finset.sum_nonneg fun j _ => by linarith [hK j],
    fun w hw a f ha hf t y L D hL hD => ?_⟩
  set G := gradientNorm (he w) (u w) a f t y
  set H := hessianNorm (he w) (u w) a f t y
  have hG : 0 ≤ G := gradientNorm_nonneg t y
  have hH : 0 ≤ H := hessianNorm_nonneg t y
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL none none)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD none)
  have hf0 := norm_nonneg (f t y)
  have hd (j : Option (Fin 3)) := isSmoothFunctionFamily_covariantPath (hdir w) ha j hf
  simp only [gradientNorm_sq]
  rw [pathLaplacian_sum (he w) _ fun j => isSmoothFunctionFamily_norm_sq (hd j), hessianNorm_sq,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : ‖T j w a f t y‖ ≤ K j * (16 * (‖f t y‖ + G + H)) := by
    refine (hT' j w hw a f ha hf t y).trans (mul_le_mul_of_nonneg_left ?_ (hK j))
    exact (jetSize_two_le t y).trans (by linarith)
  have h2 : ‖∑ i, pathCurvature (he w) (u w) a i j t y • covariantPath (he w) (u w) a i f t y‖ ≤
      4 * (L * G) := by
    refine (norm_sum_le_of_le _ fun i _ => ?_).trans_eq ((Finset.sum_const (L * G)).trans (by simp))
    rw [norm_smul]
    exact mul_le_mul (hL i j) (norm_covariantPath_le i t y) (norm_nonneg _) hL0
  have h3 : ‖((∑ i, pathDeriv (e w) i (pathCurvature (he w) (u w) a i j) t y) / 2) • f t y‖ ≤
      D * ‖f t y‖ := by
    rw [norm_smul, norm_div, Real.norm_eq_abs, Real.norm_two]
    exact mul_le_mul_of_nonneg_right (by linarith [hD j, abs_nonneg (∑ i, pathDeriv (e w) i
      (pathCurvature (he w) (u w) a i j) t y)]) hf0
  rw [pathLaplacian_norm_sq (hdir w) (hn w) ha (hd j), h j w a f ha hf, gradientNorm_sq]
  set P := (∑ i, pathCurvature (he w) (u w) a i j t y • covariantPath (he w) (u w) a i f t y) +
    ((∑ i, pathDeriv (e w) i (pathCurvature (he w) (u w) a i j) t y) / 2) • f t y
  have h4 : ‖T j w a f t y - P * imQ (direction (he w) (u w) y)‖ ≤
      K j * (16 * (‖f t y‖ + G + H)) + (4 * (L * G) + D * ‖f t y‖) := by
    refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul, norm_imQ (hn w y), mul_one]
    exact (norm_add_le _ _).trans (add_le_add h2 h3)
  have h5 := (abs_le.1 ((abs_real_inner_le_norm (covariantPath (he w) (u w) a j f t y)
    (T j w a f t y - P * imQ (direction (he w) (u w) y))).trans
      (mul_le_mul (norm_covariantPath_le j t y) h4 (norm_nonneg _) hG))).1
  rw [add_sub_assoc (covariantPath (he w) (u w) a j _ t y), inner_add_right]
  have hKj := hK j
  have h6 : 2 * (G * (K j * (16 * (‖f t y‖ + G + H)) + (4 * (L * G) + D * ‖f t y‖))) ≤
      (32 * K j + 8) * G * (‖f t y‖ + G + H + L * G + D * ‖f t y‖) := by
    have h7 : 0 ≤ K j * (G * (L * G + D * ‖f t y‖)) := by positivity
    have h8 : 0 ≤ G * (‖f t y‖ + G + H + D * ‖f t y‖) := by positivity
    nlinarith
  linarith

end Family

end SeibergWitten.LargeField
