/-
The uniform bound of forms on configurations with a regularising width.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.LinearScales
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.GapIntegral
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Forms at scales with a width

Configurations `z` have heights `H j z`, of either sign, and separations `D a z`; the width `h` is
one further scale with its own direction.  A velocity of configuration and width respects the
scales if below a threshold it scales heights, separations and width alike, by at most the inverse
square root of the threshold, and above moves them by a bounded multiple of themselves; so each of
them moves at most like its square root.  A form in configuration and width of the degree of the
configurations, bounded on these velocities, restricts at fixed width to a coefficient bounded by
a weight whose integral over bounded sets is bounded independently of the width.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamTame H D C z h v`: these velocities.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_seamScaleBound`: the bound.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Function Set BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {J K : Type*}
  (H : J → X →L[ℝ] ℝ) (D : K → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))

/-- The velocity `v` of configuration and width respects the scales at `(z, h)`, with constant
`C`. -/
def IsSeamTame (C : ℝ) (z : X) (h : ℝ) (v : X × ℝ) : Prop :=
  ‖v.1‖ ≤ C ∧ |v.2| ≤ C ∧ ∃ σ lam : ℝ, 0 ≤ lam ∧ lam * σ ≤ C ∧ lam ^ 2 * σ ≤ C ∧
    (h ≤ σ → v.2 = lam * h) ∧ (σ < h → |v.2| ≤ C * h ∧ lam * σ ≤ C * h) ∧
    (∀ j, (|H j z| ≤ σ → H j v.1 = lam * H j z) ∧
      (σ < |H j z| → |H j v.1| ≤ C * |H j z| ∧ lam * σ ≤ C * |H j z|)) ∧
    ∀ a, (coordinateNorm (D a z) ≤ σ → D a v.1 = lam • D a z) ∧
      (σ < coordinateNorm (D a z) → coordinateNorm (D a v.1) ≤ C * coordinateNorm (D a z) ∧
        lam * σ ≤ C * coordinateNorm (D a z))

variable {H D}

/-- **A tame velocity moves width and heights at most like their square roots**, where they are
bounded. -/
theorem IsSeamTame.exists_sqrt_bound {C B : ℝ} :
    ∃ A, 0 ≤ A ∧ ∀ (z : X) (h : ℝ) (v : X × ℝ), IsSeamTame H D C z h v → 0 ≤ h → h ≤ B →
      |v.2| ≤ A * √h ∧ ∀ j, |H j z| ≤ B → |H j v.1| ≤ A * √|H j z| := by
  refine ⟨√|C| + |C| * √B, by positivity, fun z h v hv hh hhB => ?_⟩
  obtain ⟨-, -, σ, lam, hlam, -, hsq, hlow, hhigh, hH, -⟩ := hv
  have hlo : ∀ x, 0 ≤ x → x ≤ σ → lam * x ≤ √|C| * √x := fun x hx hxσ => by
    have h1 : lam * √x ≤ √|C| := Real.le_sqrt_of_sq_le (by
      rw [mul_pow, Real.sq_sqrt hx]
      exact (mul_le_mul_of_nonneg_left hxσ (sq_nonneg lam)).trans (hsq.trans (le_abs_self C)))
    calc lam * x = lam * √x * √x := by rw [mul_assoc, Real.mul_self_sqrt hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hhi : ∀ x, 0 ≤ x → x ≤ B → C * x ≤ |C| * √B * √x := fun x hx hxB => by
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) hx).trans ?_
    calc |C| * x = |C| * √x * √x := by rw [mul_assoc, Real.mul_self_sqrt hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxB)
        (abs_nonneg C)) (Real.sqrt_nonneg _)
  refine ⟨?_, fun j hj => ?_⟩
  · rw [add_mul]
    rcases le_or_gt h σ with h1 | h1
    · rw [hlow h1, abs_of_nonneg (mul_nonneg hlam hh)]
      exact (hlo h hh h1).trans (le_add_of_nonneg_right (by positivity))
    · exact (hhigh h1).1.trans ((hhi h hh hhB).trans (le_add_of_nonneg_left (by positivity)))
  · rw [add_mul]
    rcases le_or_gt |H j z| σ with h1 | h1
    · rw [(hH j).1 h1, abs_mul, abs_of_nonneg hlam]
      exact (hlo _ (abs_nonneg _) h1).trans (le_add_of_nonneg_right (by positivity))
    · exact ((hH j).2 h1).1.trans
        ((hhi _ (abs_nonneg _) hj).trans (le_add_of_nonneg_left (by positivity)))

variable (H D) {N : ℕ}

/-- The functionals of configuration and width which carry the scales. -/
def seamFunctional (e : Basis (Fin N) ℝ X) :
    Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1)) → X × ℝ →ₗ[ℝ] ℝ
  | Sum.inl i => e.coord i ∘ₗ LinearMap.fst ℝ X ℝ
  | Sum.inr (Sum.inl _) => LinearMap.snd ℝ X ℝ
  | Sum.inr (Sum.inr (Sum.inl j)) => (H j).toLinearMap ∘ₗ LinearMap.fst ℝ X ℝ
  | Sum.inr (Sum.inr (Sum.inr (a, i))) =>
      ((EuclideanSpace.proj i).comp (D a)).toLinearMap ∘ₗ LinearMap.fst ℝ X ℝ

/-- Their weights at a configuration and a width. -/
def seamWeight (h : ℝ) (z : X) : Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1)) → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => h
  | Sum.inr (Sum.inr (Sum.inl j)) => min 1 |H j z|
  | Sum.inr (Sum.inr (Sum.inr (a, _))) => min 1 (coordinateNorm (D a z))

/-- The weights are not negative. -/
theorem seamWeight_nonneg {h : ℝ} (hh : 0 ≤ h) (z : X) (a : Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1))) :
    0 ≤ seamWeight H D h z a := by
  rcases a with i | u | j | ⟨a, l⟩
  · exact zero_le_one
  · exact hh
  · exact le_min zero_le_one (abs_nonneg _)
  · exact le_min zero_le_one (norm_nonneg _)

/-- The gap weights of the weights depend measurably on the configuration. -/
theorem measurable_gapWeight_seamWeight [MeasurableSpace X] [BorelSpace X] (δ h : ℝ)
    (a : Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1))) :
    Measurable fun z => gapWeight δ h (seamWeight H D h z a) := by
  have hw : Measurable (gapWeight δ h) := by unfold gapWeight; fun_prop
  refine hw.comp ?_
  rcases a with i | u | j | ⟨a, l⟩
  · exact measurable_const
  · exact measurable_const
  · exact (continuous_const.min (H j).continuous.abs).measurable
  · exact (continuous_const.min (continuous_coordinateNorm.comp (D a).continuous)).measurable

/-- A functional is at most a multiple of its weight on a bounded set. -/
theorem inv_mul_abs_le_seamWeight {e : Basis (Fin N) ℝ X} {L : ℝ} (hL : 1 ≤ L) {h : ℝ}
    (hh : 0 ≤ h) {z : X} (hball : ∀ a, |seamFunctional H D e a (z, 0)| ≤ L)
    (a : Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1))) :
    L⁻¹ * |seamFunctional H D e a (z, 0)| ≤ seamWeight H D h z a := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hone : L⁻¹ * |seamFunctional H D e a (z, 0)| ≤ 1 := by
    rw [inv_mul_le_iff₀ hL0, mul_one]; exact hball a
  have hshrink : L⁻¹ * |seamFunctional H D e a (z, 0)| ≤ |seamFunctional H D e a (z, 0)| :=
    mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hL)
  rcases a with i | u | j | ⟨a, l⟩
  · exact hone
  · simpa [seamFunctional, seamWeight] using hh
  · exact le_min hone (hshrink.trans (le_of_eq (by simp [seamFunctional])))
  · exact le_min hone (hshrink.trans (by
      simpa [seamFunctional] using abs_apply_le_coordinateNorm (D a z) l))

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- **The products of gap weights at independent functionals are uniformly integrable.** -/
theorem exists_setIntegral_seamWeight_le (μ : Measure X) [μ.IsAddHaarMeasure]
    (e : Basis (Fin N) ℝ X) [Fintype J] [Fintype K]
    {B : Fin N → Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1))}
    (hinj : Injective (LinearMap.pi fun i =>
      seamFunctional H D e (B i) ∘ₗ LinearMap.inl ℝ X ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {S : Set X} (hS : Bornology.IsBounded S) :
    ∃ C', ∀ h ∈ Ioc (0 : ℝ) 1,
      IntegrableOn (fun z => ∏ i, gapWeight δ h (seamWeight H D h z (B i))) S μ ∧
        ∫ z in S, ∏ i, gapWeight δ h (seamWeight H D h z (B i)) ∂μ ≤ C' := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  let ℓX : Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1)) → X →ₗ[ℝ] ℝ := fun a =>
    seamFunctional H D e a ∘ₗ LinearMap.inl ℝ X ℝ
  let L : ℝ := 1 + ∑ a, ‖LinearMap.toContinuousLinearMap (ℓX a)‖ * |R|
  have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let f : Fin N → X →ₗ[ℝ] ℝ := fun i => L⁻¹ • ℓX (B i)
  have hfinj : Injective (LinearMap.pi f) := by
    intro x y hxy
    refine hinj (funext fun i => ?_)
    simpa [f, ℓX, hL0.ne'] using congrFun hxy i
  have hbij : Bijective (LinearMap.pi f) :=
    ⟨hfinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_eq_card_basis e, finrank_pi])).1 hfinj⟩
  obtain ⟨C', hC'⟩ := exists_setIntegral_prod_gapWeight_le μ f hbij hδ hS
  refine ⟨C', fun h hh => ?_⟩
  obtain ⟨hint, hle⟩ := hC' h hh.1
  have hnn : ∀ z i, 0 ≤ gapWeight δ h (seamWeight H D h z (B i)) := fun z i =>
    gapWeight_nonneg hh.1.le (seamWeight_nonneg H D hh.1.le z _)
  have hbound : ∀ᵐ z ∂μ.restrict S, ∏ i, gapWeight δ h (seamWeight H D h z (B i)) ≤
      ∏ i, gapWeight δ h |f i z| := by
    have hne : ∀ᵐ z ∂μ.restrict S, ∀ i, f i z ≠ 0 := by
      rw [ae_all_iff]
      intro i
      refine ae_restrict_of_ae ?_
      have hker : LinearMap.ker (f i) ≠ ⊤ := fun h0 => by
        obtain ⟨v, hv⟩ := hbij.2 (Pi.single i 1)
        have := congrFun hv i
        rw [LinearMap.pi_apply, LinearMap.ker_eq_top.1 h0] at this
        simp at this
      rw [ae_iff]
      exact le_antisymm ((measure_mono fun z hz => by simpa using hz).trans_eq
        (Measure.addHaar_submodule μ _ hker)) bot_le
    filter_upwards [hne, ae_restrict_of_ae_restrict_of_subset hR
      (ae_restrict_mem measurableSet_closedBall)] with z hz hzR
    refine Finset.prod_le_prod (fun i _ => hnn z i) fun i _ => ?_
    refine gapWeight_anti hδ.le hδ1 hh.1 (abs_pos.2 (hz i)) ?_
    have hball : ∀ a, |seamFunctional H D e a (z, 0)| ≤ L := fun a => by
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      refine le_trans ?_ (Finset.single_le_sum (fun b _ => by positivity) (Finset.mem_univ a))
      refine le_trans (le_of_eq ?_) (((LinearMap.toContinuousLinearMap (ℓX a)).le_opNorm z).trans
        (mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.1 hzR).trans (le_abs_self R))
          (norm_nonneg _)))
      simp [ℓX]
    refine le_trans (le_of_eq ?_) (inv_mul_abs_le_seamWeight H D hL hh.1.le hball (B i))
    simp [f, ℓX, abs_mul, abs_of_pos (inv_pos.2 hL0)]
  have hm : AEStronglyMeasurable (fun z => ∏ i, gapWeight δ h (seamWeight H D h z (B i)))
      (μ.restrict S) :=
    (Finset.measurable_prod _ fun i _ =>
      measurable_gapWeight_seamWeight H D δ h (B i)).aestronglyMeasurable
  have hi : IntegrableOn (fun z => ∏ i, gapWeight δ h (seamWeight H D h z (B i))) S μ :=
    Integrable.mono' hint hm (hbound.mono fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => hnn z i)]; exact hz)
  exact ⟨hi, (integral_mono_ae hi hint hbound).trans hle⟩

variable [Fintype J] [Fintype K]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [Fintype J] [Fintype K] in
/-- A velocity tame for the weights respects the scales. -/
theorem exists_isSeamTame_of_isGapTame (e : Basis (Fin N) ℝ X) (C₀ : ℝ) :
    ∃ C, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ z, (∀ j, H j z ≠ 0) → (∀ a, D a z ≠ 0) → ∀ v,
      IsGapTame (seamFunctional H D e) (seamWeight H D h z) (z, h) C₀ v →
        IsSeamTame H D C z h v := by
  let K₀ : ℝ := ∑ i, ‖e i‖
  refine ⟨max |C₀| (|C₀| * K₀), fun h hh z hH hD => ?_⟩
  have hpos : ∀ a, 0 < seamWeight (N := N) H D h z a := by
    rintro (i | u | j | ⟨a, i⟩)
    · exact one_pos
    · exact hh.1
    · exact lt_min one_pos (abs_pos.2 (hH j))
    · exact lt_min one_pos (coordinateNorm_pos (hD a))
  rintro v ⟨σ, lam, hσ1, hlam, hlamσ, hsq, hlow, hhigh⟩
  have hCC : C₀ ≤ max |C₀| (|C₀| * K₀) := (le_abs_self _).trans (le_max_left _ _)
  have hC0 : 0 ≤ max |C₀| (|C₀| * K₀) := le_max_of_le_left (abs_nonneg _)
  have hle : ∀ (a : Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1))) (s : ℝ), seamWeight H D h z a ≤ s →
      C₀ * seamWeight H D h z a ≤ max |C₀| (|C₀| * K₀) * s := fun a s hs =>
    mul_le_mul hCC hs (hpos a).le hC0
  refine ⟨?_, ?_, σ, lam, hlam, hlamσ.trans hCC, hsq.trans hCC, fun h1 => ?_, fun h1 => ?_,
    fun j =>
    ⟨fun h1 => ?_, fun h1 => ?_⟩, fun a => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · refine le_trans ?_ (le_max_right _ _)
    rw [← e.sum_repr v.1, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (by simpa [seamFunctional, seamWeight, Basis.coord_apply] using
        (hhigh (Sum.inl i) hσ1).1 :
      |e.repr v.1 i| ≤ C₀).trans (le_abs_self _)
  · rcases le_or_gt h σ with hle' | hgt
    · have h2 : v.2 = lam * h := hlow (Sum.inr (Sum.inl ())) hle'
      rw [h2, abs_of_nonneg (mul_nonneg hlam hh.1.le)]
      exact ((mul_le_mul_of_nonneg_left hle' hlam).trans hlamσ).trans hCC
    · exact ((hhigh (Sum.inr (Sum.inl ())) hgt).1.trans (hle _ 1 hh.2)).trans_eq (mul_one _)
  · exact hlow (Sum.inr (Sum.inl ())) h1
  · have h2 := hhigh (Sum.inr (Sum.inl ())) h1
    exact ⟨h2.1.trans (hle _ h le_rfl), h2.2.trans (hle _ h le_rfl)⟩
  · exact hlow (Sum.inr (Sum.inr (Sum.inl j))) ((min_le_right _ _).trans h1)
  · have h2 := hhigh (Sum.inr (Sum.inr (Sum.inl j))) (lt_min hσ1 h1)
    exact ⟨h2.1.trans (hle _ _ (min_le_right _ _)), h2.2.trans (hle _ _ (min_le_right _ _))⟩
  · ext i
    simpa [seamFunctional] using
      hlow (Sum.inr (Sum.inr (Sum.inr (a, i)))) ((min_le_right _ _).trans h1)
  · refine ⟨coordinateNorm_le fun i => ?_, ?_⟩
    · exact (hhigh (Sum.inr (Sum.inr (Sum.inr (a, i)))) (lt_min hσ1 h1)).1.trans
        (hle _ _ (min_le_right _ _))
    · exact (hhigh (Sum.inr (Sum.inr (Sum.inr (a, 0)))) (lt_min hσ1 h1)).2.trans
        (hle _ _ (min_le_right _ _))

/-- **The bound uniform in the width.** -/
theorem exists_seamScaleBound (μ : Measure X) [μ.IsAddHaarMeasure] (e : Basis (Fin N) ℝ X) :
    ∃ (C : ℝ) (g : ℝ → X → ℝ), (∀ h, Measurable (g h)) ∧
      (∀ S : Set X, Bornology.IsBounded S →
        ∃ C', ∀ h ∈ Ioc (0 : ℝ) 1, IntegrableOn (g h) S μ ∧ ∫ z in S, g h z ∂μ ≤ C') ∧
      ∀ h ∈ Ioc (0 : ℝ) 1, ∀ z, (∀ j, H j z ≠ 0) → (∀ a, D a z ≠ 0) →
        0 ≤ g h z ∧ ∀ (ω : (X × ℝ) [⋀^Fin N]→ₗ[ℝ] ℝ) (M : ℝ), 0 ≤ M →
          (∀ w : Fin N → X × ℝ, (∀ i, IsSeamTame H D C z h (w i)) → |ω w| ≤ M) →
          |ω fun i => (e i, 0)| ≤ M * g h z := by
  classical
  let ℓ := seamFunctional H D e
  let e' : Basis (Fin (N + 1)) ℝ (X × ℝ) :=
    ((e.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv)
  have he'l : ∀ i : Fin N, e' (Fin.castAdd 1 i) = (e i, 0) := fun i => by
    simp [e', Basis.prod_apply]
  have he'r : e' (Fin.natAdd N (0 : Fin 1)) = (0, 1) := by
    simp [e', Basis.prod_apply]
  have hsep : ∀ v, (∀ a, ℓ a v = 0) → v = 0 := fun v hv =>
    Prod.ext (e.forall_coord_eq_zero_iff.1 fun i => hv (Sum.inl i)) (hv (Sum.inr (Sum.inl ())))
  obtain ⟨δ, C₀, C₁, hδ, hδ1, hC₁, hgap⟩ :=
    exists_gapScaleBound ℓ e' hsep (Sum.inr (Sum.inl ()))
  let Good := Finset.univ.filter fun B : Fin N → (Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1))) =>
    Injective (LinearMap.pi fun i => ℓ (B i) ∘ₗ LinearMap.inl ℝ X ℝ)
  obtain ⟨C, hconv⟩ := exists_isSeamTame_of_isGapTame H D e C₀
  refine ⟨C, fun h z => 2 * C₁ * ∑ B ∈ Good, ∏ i, gapWeight δ h (seamWeight H D h z (B i)),
    fun h => ?_, fun S hS => ?_, ?_⟩
  · exact measurable_const.mul (Finset.measurable_sum _ fun B _ =>
      Finset.measurable_prod _ fun i _ => measurable_gapWeight_seamWeight H D δ h (B i))
  · have hB : ∀ B ∈ Good, ∃ C', ∀ h ∈ Ioc (0 : ℝ) 1,
        IntegrableOn (fun z => ∏ i, gapWeight δ h (seamWeight H D h z (B i))) S μ ∧
          ∫ z in S, ∏ i, gapWeight δ h (seamWeight H D h z (B i)) ∂μ ≤ C' := fun B hB =>
      exists_setIntegral_seamWeight_le H D μ e (Finset.mem_filter.1 hB).2 hδ hδ1 hS
    choose! C' hC' using hB
    refine ⟨2 * C₁ * ∑ B ∈ Good, C' B, fun h hh => ⟨Integrable.const_mul
      (integrable_finsetSum _ fun B hB => (hC' B hB h hh).1) _, ?_⟩⟩
    rw [integral_const_mul, integral_finsetSum _ fun B hB => (hC' B hB h hh).1]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B hB => (hC' B hB h hh).2)
      (by positivity)
  intro h hh z hH hD
  have hpos : ∀ a, 0 < seamWeight (N := N) H D h z a := by
    rintro (i | u | j | ⟨a, i⟩)
    · exact one_pos
    · exact hh.1
    · exact lt_min one_pos (abs_pos.2 (hH j))
    · exact lt_min one_pos (coordinateNorm_pos (hD a))
  have hnn : ∀ B : Fin N → (Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1))),
      0 ≤ ∏ i, gapWeight δ h (seamWeight H D h z (B i)) := fun B =>
    Finset.prod_nonneg fun i _ => gapWeight_nonneg hh.1.le (hpos _).le
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun B _ => hnn B), fun ω M hM hω => ?_⟩
  -- the width completes the form to one of top degree
  let Ω : (X × ℝ) [⋀^Fin (N + 1)]→ₗ[ℝ] ℝ :=
    AlternatingMap.alternatizeUncurryFin ((h⁻¹ • LinearMap.snd ℝ X ℝ).smulRight ω)
  have hΩ : ∀ v, Ω v = ∑ i : Fin (N + 1), (-1) ^ (i : ℕ) *
      (h⁻¹ * (v i).2 * ω (Fin.removeNth i v)) := fun v => by
    simp [Ω, AlternatingMap.alternatizeUncurryFin_apply, zsmul_eq_mul, mul_assoc]
  have hΩe : |Ω e'| = h⁻¹ * |ω fun i => (e i, 0)| := by
    rw [hΩ, Finset.sum_eq_single (Fin.natAdd N (0 : Fin 1)) ?_ (by simp)]
    · have hrem : Fin.removeNth (Fin.natAdd N (0 : Fin 1)) ⇑e' = fun i => (e i, 0) := by
        funext i
        rw [Fin.removeNth_apply, show Fin.natAdd N (0 : Fin 1) = Fin.last N from Fin.ext (by simp),
          Fin.succAbove_last]
        exact he'l i
      rw [hrem, he'r, mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        abs_of_pos (inv_pos.2 hh.1)]
    · intro i _ hi
      obtain ⟨j, rfl⟩ : ∃ j : Fin N, Fin.castAdd 1 j = i := by
        refine ⟨⟨i, ?_⟩, Fin.ext rfl⟩
        have := i.isLt
        have : (i : ℕ) ≠ N := fun hN => hi (Fin.ext (by simpa using hN))
        omega
      simp [he'l]
  obtain ⟨B, hB, hbound⟩ := hgap (seamWeight H D h z) (z, h) hpos
    (fun a => by
      rcases a with i | u | j | ⟨a, i⟩
      · exact le_rfl
      · exact hh.2
      · exact min_le_left _ _
      · exact min_le_left _ _)
    (fun a ha => by
      rcases a with i | u | j | ⟨a, i⟩
      · exact absurd ha (lt_irrefl _)
      · exact (abs_of_pos hh.1).le
      · rw [show seamWeight H D h z (Sum.inr (Sum.inr (Sum.inl j))) = |H j z| from
          min_eq_right (le_of_not_gt fun h1 => by simp [seamWeight, min_eq_left h1.le] at ha)]
        exact le_rfl
      · rw [show seamWeight H D h z (Sum.inr (Sum.inr (Sum.inr (a, i)))) =
          coordinateNorm (D a z) from
          min_eq_right (le_of_not_gt fun h1 => by simp [seamWeight, min_eq_left h1.le] at ha)]
        exact abs_apply_le_coordinateNorm (D a z) i)
    (fun a ha => by
      rcases a with i | u | j | ⟨a, i⟩
      · exact absurd ha (lt_irrefl _)
      · exact ⟨Sum.inr (Sum.inl ()), rfl, le_abs_self _⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl j)), rfl, min_le_right _ _⟩
      · obtain ⟨l, hl⟩ := exists_abs_apply_eq_coordinateNorm (D a z)
        exact ⟨Sum.inr (Sum.inr (Sum.inr (a, l))), rfl, (min_le_right _ _).trans hl.le⟩)
    Ω M hM (fun w hw => by
      rw [hΩ]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum (g := fun i =>
        M * (|ℓ (Sum.inr (Sum.inl ())) (w i)| / h)) fun i _ => ?_) ?_)
      · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_mul,
          abs_of_pos (inv_pos.2 hh.1), mul_comm M, inv_mul_eq_div]
        exact mul_le_mul_of_nonneg_left (hω _ fun j => hconv h hh z hH hD _ (hw _))
          (div_nonneg (abs_nonneg _) hh.1.le)
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM)
  -- the width is among the selected functionals
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, B i₀ = Sum.inr (Sum.inl ()) := by
    by_contra! hne
    have h0 : ((0 : X), (1 : ℝ)) = 0 := hB (funext fun i => by
      rcases hBi : B i with j | u | j | ⟨a, l⟩
      · simp [hBi, ℓ, seamFunctional]
      · exact absurd hBi (by cases u; exact hne i)
      · simp [hBi, ℓ, seamFunctional]
      · simp [hBi, ℓ, seamFunctional])
    simp at h0
  let B' : Fin N → (Fin N ⊕ Unit ⊕ J ⊕ (K × Fin (n + 1))) := B ∘ i₀.succAbove
  have hB' : B' ∈ Good := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x y hxy => ?_⟩
    have : ((x, (0 : ℝ)) : X × ℝ) = (y, 0) := hB (funext fun i => by
      rcases Fin.eq_self_or_eq_succAbove i₀ i with rfl | ⟨j, rfl⟩
      · simp [hi₀, ℓ, seamFunctional]
      · simpa [B'] using congrFun hxy j)
    simpa using this
  rw [Fin.prod_univ_succAbove _ i₀, hi₀, hΩe] at hbound
  have hwidth : gapWeight δ h h ≤ 2 / h := by
    rw [gapWeight, div_self hh.1.ne', min_self, Real.one_rpow]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.rpow_le_one hh.1.le hh.2 hδ.le]) hh.1.le
  have hP := hnn B'
  calc |ω fun i => (e i, 0)| = h * (h⁻¹ * |ω fun i => (e i, 0)|) := by
        rw [← mul_assoc, mul_inv_cancel₀ hh.1.ne', one_mul]
    _ ≤ h * (C₁ * M * (2 / h * ∏ i, gapWeight δ h (seamWeight H D h z (B' i)))) := by
        refine mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg hC₁ hM))) hh.1.le
        exact mul_le_mul_of_nonneg_right hwidth hP
    _ = h * (2 / h) * (C₁ * M * ∏ i, gapWeight δ h (seamWeight H D h z (B' i))) := by ring
    _ = M * (2 * C₁ * ∏ i, gapWeight δ h (seamWeight H D h z (B' i))) := by
        rw [mul_div_cancel₀ _ hh.1.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun B _ => hnn B) hB') (by positivity)) hM

end QuantisationTheory.BVBFV.ClusterLimit

end
