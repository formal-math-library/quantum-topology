/-
The hyperplane bundle of a space with homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.PositiveLine
import Canon.Lemmas.FurtherNotions.MongeAmpere.FubiniStudy
import Canon.Lemmas.StatementNotions.HomogeneousCharts.Projective

/-!
# The hyperplane bundle of a space with homogeneous coordinates

A space with four homogeneous coordinates is a complex manifold, with the ratios of the coordinates
as charts.  The homogeneous coordinates, divided by their common norm, are frames of a positive line
bundle, whose metric has the Fubini–Study form as curvature.

## Main definitions and results

* `QuantumRep.SUn.IsHyperplaneBundle`: the charts and frames that homogeneous coordinates give.
* `QuantumRep.SUn.exists_isHyperplaneBundle`: the hyperplane bundle.
-/

open FurtherTheory.Faithful FurtherNotions.MongeAmpere Set StatementNotions Topology
open scoped ComplexOrder ContDiff Manifold

noncomputable section

namespace QuantumRep.SUn

/-- The Fubini–Study form is positive definite. -/
theorem posDef_levi_fubiniStudy (z : Fin 3 → ℂ) : (levi fubiniStudy z).PosDef := by
  refine (posSemidef_levi_fubiniStudy z).posDef_iff_isUnit.2 ?_
  rw [Matrix.isUnit_iff_isUnit_det, det_levi_fubiniStudy, isUnit_iff_ne_zero]
  exact Complex.ofReal_ne_zero.2 (inv_ne_zero (pow_ne_zero 4 (normSqOne_pos z).ne'))

/-- The norm of the homogeneous coordinates is positive. -/
theorem sqrt_sum_norm_sq_pos {z : Fin 4 → ℂ} (hz : z ≠ 0) : 0 < √(∑ j, ‖z j‖ ^ 2) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  exact Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
    pow_pos (norm_pos_iff.2 hi) 2⟩)

/-- The square norm of the ratios of the coordinates. -/
theorem normSqOne_ratios {i : Fin 4} {z : Fin 4 → ℂ} (hz : z i ≠ 0) :
    normSqOne (ratios i z) = (∑ j, ‖z j‖ ^ 2) / ‖z i‖ ^ 2 := by
  have h0 : ‖z i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  rw [Fin.sum_univ_succAbove _ i, add_div, div_self h0, normSqOne, Finset.sum_div]
  simp only [ratios, norm_div, div_pow]

/-- The ratios of the coordinates are holomorphic. -/
theorem differentiableAt_ratios {m : ℕ} {i : Fin (m + 1)} {z : Fin (m + 1) → ℂ} (hz : z i ≠ 0) :
    DifferentiableAt ℂ (ratios i) z :=
  differentiableAt_pi.2 fun j => by
    have h1 : ∀ l, DifferentiableAt ℂ (fun z : Fin (m + 1) → ℂ => z l) z := fun l => by fun_prop
    simpa only [ratios, div_eq_mul_inv] using (h1 (i.succAbove j)).fun_mul ((h1 i).fun_inv hz)

/-- The homogeneous coordinates are holomorphic functions of the ratios. -/
theorem differentiable_insertNth {m : ℕ} (i : Fin (m + 1)) :
    Differentiable ℂ fun w : Fin m → ℂ => i.insertNth (α := fun _ => ℂ) 1 w := by
  refine differentiable_pi.2 ((Fin.forall_iff_succAbove i).2 ⟨?_, fun j => ?_⟩)
  · simp
  · simpa using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin m => ℂ) j

variable {T M : Type*} [TopologicalSpace T] [CompactSpace T] [TopologicalSpace M] {π : T → M}
  {Z : T → Fin 4 → ℂ}

/-- The positive line bundle `L` is the hyperplane bundle for the homogeneous coordinates `Z`.  Near
the point `x` the ratios to the coordinate `i x` are the chart, and this coordinate, divided by the
norm of all, is the frame. -/
structure IsHyperplaneBundle {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (L : PositiveLine n 3 M T) (Z : T → Fin 4 → ℂ) (i : M → Fin 4) : Prop where
  target_chart : ∀ x, (L.chart x).target = univ
  mem_source_iff : ∀ x p, L.proj p ∈ (L.chart x).source ↔ Z p (i x) ≠ 0
  chart_proj : ∀ x p, L.chart x (L.proj p) = ratios (i x) (Z p)
  frame_eq : ∀ x p, L.frame x p = Z p (i x) / √(∑ j, ‖Z p j‖ ^ 2)

/-- **The hyperplane bundle**: homogeneous coordinates give a complex manifold with a positive line
bundle. -/
theorem exists_isHyperplaneBundle {n : ℕ}
    (Λ : (Fin 3 → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (hπ : IsOpenQuotientMap π) (hZ : Continuous Z)
    (h0 : ∀ p, Z p ≠ 0) (hsurj : ∀ z, ∃ (a : ℂ) (p : T), z = a • Z p)
    (hinj : ∀ (p q : T) (a : ℂ), Z q = a • Z p → π q = π p)
    (hfib : ∀ p q : T, π q = π p → ∃ a : ℂ, Z q = a • Z p) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
      (L : PositiveLine n 3 M T) (i : M → Fin 4), L.proj = π ∧ IsHyperplaneBundle L Z i := by
  choose e hes hee using exists_ratioChart hπ hZ h0 hsurj hinj hfib
  obtain ⟨hM, hsm, hr⟩ := exists_chartedSpace_of_coordinates Λ hπ hZ h0 hsurj hinj hfib
  have hsmooth : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin 3 → ℂ) ∞ (e i) (e i).source ∧
      ContMDiffOn 𝓘(ℝ, Fin 3 → ℂ) (𝓡 n) ∞ (e i).symm (e i).target := by
    intro i
    obtain ⟨r, hrp, hrl⟩ := hr i
    have h1 : ∀ x, r x = Λ (e i x) := fun x => by
      obtain ⟨p, rfl⟩ := hπ.surjective x
      rw [hrp, hee]
    have h2 : ∀ x ∈ (e i).source, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ r x := fun x hx => by
      obtain ⟨p, rfl⟩ := hπ.surjective x
      exact hrl p ((hes i p).1 hx)
    refine ⟨fun x hx => ?_, fun w hw => ?_⟩
    · have h3 : ⇑(e i) = Λ.symm ∘ r := funext fun x => by simp [h1]
      rw [h3]
      exact (Λ.symm.contDiff.contMDiff.contMDiffAt.comp x (h2 x hx).contMDiffAt).contMDiffWithinAt
    · have hx := h2 _ ((e i).map_target hw)
      have h3 : r ((e i).symm w) = Λ w := by rw [h1, (e i).right_inv hw]
      have h4 : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) (𝓡 n) ∞ (hx.localInverse ∘ Λ) w := by
        refine ContMDiffAt.comp w ?_ Λ.contDiff.contMDiff.contMDiffAt
        rw [← h3]
        exact hx.localInverse_contMDiffAt
      refine (h4.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(e i).open_target.mem_nhds hw, ((e i).continuousAt_symm hw).eventually
        hx.localInverse_eventuallyEq_left] with w' hw' h5
      rw [Function.comp_apply, h1, (e i).right_inv hw'] at h5
      exact h5.symm
  have hcover : ∀ x, ∃ i, x ∈ (e i).source := fun x => by
    obtain ⟨p, rfl⟩ := hπ.surjective x
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 p)
    exact ⟨i, (hes i p).2 hi⟩
  choose i hi using hcover
  have hlift : ∀ i j, ∀ w ∈ ((e i).symm.trans (e j)).source, ∃ p, Z p i ≠ 0 ∧ Z p j ≠ 0 ∧
      (e i).symm w = π p ∧ w = ratios i (Z p) := fun i j w hw => by
    obtain ⟨p, hp⟩ := hπ.surjective ((e i).symm w)
    refine ⟨p, (hes i p).1 ?_, (hes j p).1 ?_, hp.symm, ?_⟩
    · rw [hp]
      exact (e i).map_target hw.1
    · rw [hp]
      exact hw.2
    · rw [← hee, hp, (e i).right_inv hw.1]
  let L : PositiveLine n 3 M T :=
    { proj := π
      surjective_proj := hπ.surjective
      chart := fun x => e (i x)
      mem_source := hi
      contMDiffOn_chart := fun x => (hsmooth _).1
      contMDiffOn_symm := fun x => (hsmooth _).2
      differentiableOn_change := fun x y w hw => by
        obtain ⟨p, hpx, hpy, -, rfl⟩ := hlift _ _ w hw
        have h1 : ((i x).insertNth (α := fun _ => ℂ) 1 (ratios (i x) (Z p)) : Fin 4 → ℂ) (i y) ≠
            0 := by
          rw [insertNth_ratios hpx]
          exact mul_ne_zero (inv_ne_zero hpx) hpy
        have h2 : ∀ w ∈ ((e (i x)).symm.trans (e (i y))).source, (e (i y) ∘ (e (i x)).symm) w =
            ratios (i y) ((i x).insertNth (α := fun _ => ℂ) 1 w) := fun w hw => by
          obtain ⟨p, hpx, -, hp, rfl⟩ := hlift _ _ w hw
          rw [Function.comp_apply, hp, hee, insertNth_ratios hpx, ratios_smul _ (inv_ne_zero hpx)]
        exact (((differentiableAt_ratios h1).comp _ (differentiable_insertNth
          (i x) _)).differentiableWithinAt).congr h2 (h2 _ hw)
      frame := fun x p => Z p (i x) / √(∑ j, ‖Z p j‖ ^ 2)
      frame_ne_zero := fun x p hp => div_ne_zero ((hes _ p).1 hp)
        (Complex.ofReal_ne_zero.2 (sqrt_sum_norm_sq_pos (h0 p)).ne')
      exists_frame_change := fun x y => ⟨fun w => (i x).insertNth (α := fun _ => ℂ) 1 w (i y),
        (differentiable_pi.1 (differentiable_insertNth (i x)) (i y)).differentiableOn,
        fun p hp _ => by
          have h1 := (hes _ p).1 hp
          beta_reduce
          rw [hee, insertNth_ratios h1, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc,
            inv_mul_eq_div, div_mul_cancel₀ _ h1]⟩
      weight := fun _ => fubiniStudy
      contDiffOn_weight := fun _ => contDiff_fubiniStudy.contDiffOn
      norm_frame := fun x p hp => by
        rw [hee, fubiniStudy, Real.exp_neg, Real.exp_log (normSqOne_pos _),
          normSqOne_ratios ((hes _ p).1 hp), inv_div, norm_div, div_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      posDef_levi := fun _ z _ => posDef_levi_fubiniStudy z }
  refine ⟨hM, hsm, L, i, rfl, fun x => eq_univ_of_forall fun w => ?_, fun x => hes _,
    fun x => hee _, fun x p => rfl⟩
  obtain ⟨a, p, h⟩ := hsurj ((i x).insertNth (α := fun _ => ℂ) 1 w)
  have h1 := congrFun h (i x)
  rw [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : a ≠ 0 ∧ Z p (i x) ≠ 0 := mul_ne_zero_iff.1 (h1 ▸ one_ne_zero)
  rw [← ratios_insertNth (i x) w, h, ratios_smul _ h2.1, ← hee]
  exact (e (i x)).map_source ((hes _ p).2 h2.2)

end QuantumRep.SUn
