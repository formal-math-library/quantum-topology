/-
All derivatives along the boundary of a solution of finite weighted norm at a simple pole.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.DifferenceQuotient
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.Prolongation

/-!
# All tangential derivatives at a pole

Applied to the prolongations of a solution, the bound for first derivatives along the boundary puts
all of them in the weight of the solution.

## Main definitions

* `NahmPole.IsPoleSolution`: a smooth solution of finite weighted norm on compact sets.

## Main results

* `NahmPole.RegularPole.isPoleSolution_prolongField`: the prolongation of a solution is one.
* `NahmPole.RegularPole.integrableOn_weight_tangentialDeriv`: all tangential derivatives are in the
  weight of the solution, and their normal derivatives in the weight of one power less.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {ι : Type} [Fintype ι] [DecidableEq ι] {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F}
  {a : ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ} {m c ε lam : ℝ} {W : Set E}
  {R : E → F →L[ℝ] F} {u : E → F}

/-- A solution of `P u + R u = 0` on `W`, smooth for `t > 0`, of finite weighted norm on the
compact subsets of `W`. -/
structure IsPoleSolution (μ : Measure E) (t : E →L[ℝ] ℝ) (e : E) (v : ι → E) (A : F →L[ℝ] F)
    (a : ι → E → F →L[ℝ] F) (lam : ℝ) (W : Set E) (R : E → F →L[ℝ] F) (u : E → F) : Prop where
  smooth : ∀ x ∈ W, 0 < t x → ContDiffAt ℝ ∞ u x
  eq_zero : ∀ x ∈ W, 0 < t x → poleSystem t e v A a u x + R x (u x) = 0
  integrable : ∀ K, IsCompact K → K ⊆ W →
    IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2) (K ∩ {x | 0 < t x}) μ

namespace RegularPole

omit [DecidableEq ι] in
/-- The derivatives along the boundary of a solution are in its weight. -/
theorem integrableOn_weight_fderiv (h : RegularPole t e v A a G m c ε W R) (hlam : |lam| < m)
    (hu : IsPoleSolution μ t e v A a lam W R u) (j : ι) {K : Set E} (hK : IsCompact K)
    (hKW : K ⊆ W) :
    IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖fderiv ℝ u x (v j)‖ ^ 2)
      (K ∩ {x | 0 < t x}) μ := by
  obtain ⟨C, hC⟩ := h.remainder.exists_norm_le
  obtain ⟨C', hC'⟩ := (h.remainder.fderiv j).exists_norm_le
  exact h.data.integrableOn_weight_tangential h.isOpen h.pos_form h.form hlam h.pos_exponent
    (C₀ := max C C') (fun x hx hx' => (hC x hx hx').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hx' _).le)) j
    (fun x hx hx' => (h.remainder.1 x hx hx').differentiableAt (by simp))
    (fun x hx hx' => (hC' x hx hx').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hx' _).le))
    (fun x hx hx' => (hu.smooth x hx hx').of_le
      (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))))
    hu.eq_zero hu.integrable hK hKW

/-- **The prolongation of a solution is a solution.** -/
theorem isPoleSolution_prolongField (h : RegularPole t e v A a G m c ε W R) (hlam : |lam| < m)
    (hu : IsPoleSolution μ t e v A a lam W R u) :
    IsPoleSolution μ t e v (componentwise A : PiLp 2 (fun _ : Option ι => F) →L[ℝ] _)
      (fun i x => componentwise (a i x)) lam W (prolongRemainder v a R) (prolongField v u) where
  smooth x hx hx' := contDiffAt_prolongField (hu.smooth x hx hx')
  eq_zero x hx hx' := h.prolong_eq_zero hu.smooth hu.eq_zero hx hx'
  integrable K hK hKW := by
    have hi : IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2 +
        ∑ j, t x ^ (-2 * lam - 1) * ‖fderiv ℝ u x (v j)‖ ^ 2) (K ∩ {x | 0 < t x}) μ :=
      (hu.integrable K hK hKW).add (integrable_finsetSum _ fun j _ =>
        h.integrableOn_weight_fderiv hlam hu j hK hKW)
    refine hi.congr_fun (fun x _ => ?_)
      (hK.measurableSet.inter (isOpen_lt continuous_const t.continuous).measurableSet)
    simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, prolongField_apply, mul_add, Finset.mul_sum]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [CompleteSpace F] in
/-- The iterated derivatives of the components of a prolongation. -/
theorem tangentialDeriv_prolongField (h : RegularPole t e v A a G m c ε W R)
    (hu : IsPoleSolution μ t e v A a lam W R u) (l : List ι) (j : ι) {x : E} (hx : x ∈ W)
    (hx' : 0 < t x) :
    tangentialDeriv v (l ++ [j]) u x = tangentialDeriv v l (prolongField v u) x (some j) := by
  set O := W ∩ {y | 0 < t y}
  have hO : IsOpen O := h.isOpen.inter (isOpen_lt continuous_const t.continuous)
  rw [tangentialDeriv_append]
  refine (tangentialDeriv_congr hO (g := fun y =>
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option ι => F) (some j) (prolongField v u y))
    (fun y _ => by simp [prolongField_apply]) l ⟨hx, hx'⟩).trans ?_
  exact tangentialDeriv_comp hO (fun y hy => contDiffAt_prolongField (hu.smooth y hy.1 hy.2))
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option ι => F) (some j)) l ⟨hx, hx'⟩

theorem integrableOn_weight_tangentialDeriv_aux (l : List ι) :
    ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
      {A : F →L[ℝ] F} {a : ι → E → F →L[ℝ] F} {R : E → F →L[ℝ] F} {u : E → F},
      RegularPole t e v A a G m c ε W R → |lam| < m → IsPoleSolution μ t e v A a lam W R u →
      ∀ {K : Set E}, IsCompact K → K ⊆ W →
        IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖tangentialDeriv v l u x‖ ^ 2)
            (K ∩ {x | 0 < t x}) μ ∧
          IntegrableOn (fun x => t x ^ (-2 * lam + 1) *
            ‖fderiv ℝ (tangentialDeriv v l u) x e‖ ^ 2) (K ∩ {x | 0 < t x}) μ := by
  have hS : IsOpen {x : E | 0 < t x} := isOpen_lt continuous_const t.continuous
  induction l using List.reverseRecOn with
  | nil =>
    intro F _ _ _ A a R u h hlam hu K hK hKW
    refine ⟨hu.integrable K hK hKW, ?_⟩
    obtain ⟨C, hC⟩ := h.remainder.exists_norm_le
    have hu2 : ∀ x ∈ W, 0 < t x → ContDiffAt ℝ 2 u x := fun x hx hx' =>
      (hu.smooth x hx hx').of_le (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
    refine Integrable.mono' (h.data.integrableOn_weight_fderiv h.isOpen h.pos_form h.form hlam
      h.pos_exponent hC hu2 hu.eq_zero hu.integrable hK hKW)
      ((continuousOn_of_forall_continuousAt fun x hx =>
        (hasFDerivAt_weight t _ hx.2).continuousAt.mul
          ((((hu2 x (hKW hx.1) hx.2).fderiv_right (m := 1) le_rfl).continuousAt.clm_apply
            continuousAt_const).norm.pow 2)).aestronglyMeasurable
              (hK.measurableSet.inter hS.measurableSet))
      ((ae_restrict_mem (hK.measurableSet.inter hS.measurableSet)).mono fun x hx => ?_)
    have hwt := (Real.rpow_pos_of_pos (show 0 < t x from hx.2) (-2 * lam + 1)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwt (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hwt
  | append_singleton l j ih =>
    intro F _ _ _ A a R u h hlam hu K hK hKW
    have hU := h.isPoleSolution_prolongField hlam hu
    obtain ⟨hi, hi'⟩ := ih h.prolong hlam hU hK hKW
    have hm : MeasurableSet (K ∩ {x | 0 < t x}) := hK.measurableSet.inter hS.measurableSet
    have hs : ∀ x ∈ K ∩ {x | 0 < t x}, ContDiffAt ℝ ∞ (tangentialDeriv v (l ++ [j]) u) x :=
      fun x hx => contDiffAt_tangentialDeriv (hu.smooth x (hKW hx.1) hx.2) _
    constructor
    · refine Integrable.mono' hi ((continuousOn_of_forall_continuousAt fun x hx =>
        (hasFDerivAt_weight t _ hx.2).continuousAt.mul
          ((hs x hx).continuousAt.norm.pow 2)).aestronglyMeasurable hm)
        ((ae_restrict_mem hm).mono fun x hx => ?_)
      have hwt := (Real.rpow_pos_of_pos (show 0 < t x from hx.2) (-2 * lam - 1)).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwt (sq_nonneg _)),
        h.tangentialDeriv_prolongField hu l j (hKW hx.1) hx.2]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2) hwt
    · refine Integrable.mono' hi' ((continuousOn_of_forall_continuousAt fun x hx =>
        (hasFDerivAt_weight t _ hx.2).continuousAt.mul
          ((((hs x hx).fderiv_right (m := ∞) le_rfl).continuousAt.clm_apply
            continuousAt_const).norm.pow 2)).aestronglyMeasurable hm)
        ((ae_restrict_mem hm).mono fun x hx => ?_)
      have hwt := (Real.rpow_pos_of_pos (show 0 < t x from hx.2) (-2 * lam + 1)).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwt (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hwt
      have hev : tangentialDeriv v (l ++ [j]) u =ᶠ[𝓝 x] fun y =>
          tangentialDeriv v l (prolongField v u) y (some j) := by
        filter_upwards [h.isOpen.mem_nhds (hKW hx.1), hS.mem_nhds hx.2] with y hy hy'
        exact h.tangentialDeriv_prolongField hu l j hy hy'
      have hd : HasFDerivAt (fun y => tangentialDeriv v l (prolongField v u) y (some j))
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option ι => F) (some j)).comp
            (fderiv ℝ (tangentialDeriv v l (prolongField v u)) x)) x :=
        HasFDerivAt.comp (g := fun U : PiLp 2 (fun _ : Option ι => F) => U (some j)) x
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option ι => F) (some j)).hasFDerivAt
          ((contDiffAt_tangentialDeriv (hU.smooth x (hKW hx.1) hx.2) l).differentiableAt
            (by simp)).hasFDerivAt
      rw [hev.fderiv_eq, hd.fderiv]
      exact PiLp.norm_apply_le _ _

/-- **All tangential derivatives.**  The iterated derivatives along the boundary of a solution are
square integrable in its weight on compact sets. -/
theorem integrableOn_weight_tangentialDeriv (h : RegularPole t e v A a G m c ε W R)
    (hlam : |lam| < m) (hu : IsPoleSolution μ t e v A a lam W R u) (l : List ι) {K : Set E}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖tangentialDeriv v l u x‖ ^ 2)
      (K ∩ {x | 0 < t x}) μ :=
  (integrableOn_weight_tangentialDeriv_aux l h hlam hu hK hKW).1

/-- The normal derivatives of the tangential ones are square integrable in the weight of one power
less. -/
theorem integrableOn_weight_normal_tangentialDeriv (h : RegularPole t e v A a G m c ε W R)
    (hlam : |lam| < m) (hu : IsPoleSolution μ t e v A a lam W R u) (l : List ι) {K : Set E}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    IntegrableOn (fun x => t x ^ (-2 * lam + 1) * ‖fderiv ℝ (tangentialDeriv v l u) x e‖ ^ 2)
      (K ∩ {x | 0 < t x}) μ :=
  (integrableOn_weight_tangentialDeriv_aux l h hlam hu hK hKW).2

end RegularPole

end NahmPole
