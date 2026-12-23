/-
Forms of top degree bounded on near dilations of clusters of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ProductIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ScaleBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Forms bounded on near dilations

Points of `ℝ^n` are divided into classes.  A velocity is a near dilation at a configuration if
below some threshold it dilates the differences of points of a class and above it moves them by
at most a multiple of themselves.  A form of top degree bounded on these velocities is bounded by
a function whose product with small negative powers of coordinate differences is integrable.

## Main definitions

* `QuantisationTheory.BVBFV.IsNearDilation`: these velocities.

## Main results

* `QuantisationTheory.BVBFV.exists_nearDilationBound`: the bound.
-/

open MeasureTheory Module Set Function
open BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m : ℕ}

/-- The largest coordinate of a vector, in absolute value. -/
def supNorm (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(WithLp.ofLp d : Fin n → ℝ)‖

theorem abs_apply_le_supNorm (d : EuclideanSpace ℝ (Fin n)) (a : Fin n) : |d a| ≤ supNorm d :=
  norm_le_pi_norm (WithLp.ofLp d : Fin n → ℝ) a

theorem supNorm_pos {d : EuclideanSpace ℝ (Fin n)} (h : d ≠ 0) : 0 < supNorm d :=
  norm_pos_iff.2 fun h0 => h (PiLp.ext fun a => congrFun h0 a)

theorem exists_abs_apply_eq_supNorm {d : EuclideanSpace ℝ (Fin n)} (h : d ≠ 0) :
    ∃ a, supNorm d = |d a| := by
  have hn : Nonempty (Fin n) := by
    by_contra hc
    exact h (PiLp.ext fun a => absurd ⟨a⟩ hc)
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => |d a|) Finset.univ_nonempty
  exact ⟨a, le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun b =>
    ha b (Finset.mem_univ b)) (abs_apply_le_supNorm d a)⟩

theorem norm_le_card_mul {d : EuclideanSpace ℝ (Fin n)} {R : ℝ} (h : ∀ a, |d a| ≤ R) :
    ‖d‖ ≤ n * R := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun a _ => norm_nonneg (d a),
    Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => norm_nonneg (d a)⟩).trans ?_
  exact (Finset.sum_le_sum fun a _ => (h a : ‖d a‖ ≤ R)).trans_eq (by simp)

/-- The velocity `v` at `z` is a **near dilation** of the classes of `cl`, with constant `C`. -/
def IsNearDilation {γ : Type*} (cl : Fin m → γ) (C : ℝ)
    (z v : Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖v‖ ≤ C ∧ ∃ σ lam : ℝ, 0 ≤ lam ∧ lam * σ ≤ C ∧ ∀ p q, cl p = cl q → p ≠ q →
    (supNorm (z p - z q) ≤ σ → v p - v q = lam • (z p - z q)) ∧
      (σ < supNorm (z p - z q) →
        ‖v p - v q‖ ≤ C * supNorm (z p - z q) ∧ lam * σ ≤ C * supNorm (z p - z q))

/-- The inverse square root of a difference of coordinates is integrable on bounded sets. -/
theorem integrableOn_rpow_sub {p q : Fin m} (hpq : p ≠ q) (a : Fin n) {r : ℝ} (hr : -1 < r)
    (hr0 : r ≤ 0) {S : Set (Fin m → EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S) :
    IntegrableOn (fun z => |z p a - z q a| ^ r) S := by
  classical
  let V := Fin m → EuclideanSpace ℝ (Fin n)
  let c : Fin m × Fin n → V →ₗ[ℝ] ℝ := fun s =>
    ((EuclideanSpace.proj s.2 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap).comp
      (LinearMap.proj s.1)
  let f : Fin m × Fin n → V →ₗ[ℝ] ℝ := fun s => if s = (p, a) then c (p, a) - c (q, a) else c s
  have hc : ∀ (z : V) r b, c (r, b) z = z r b := fun z r b => rfl
  have hqa : (q, a) ≠ (p, a) := fun h => hpq (congrArg Prod.fst h).symm
  have hinj : Injective (LinearMap.pi f) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h1 : ∀ s, s ≠ (p, a) → z s.1 s.2 = 0 := fun s hs => by
      simpa [f, hs, hc] using congrFun hz s
    have h2 : z p a = 0 := by
      have := congrFun hz (p, a)
      simp [f, hc] at this
      linarith [h1 (q, a) hqa]
    exact funext fun r => PiLp.ext fun b =>
      if h : (r, b) = (p, a) then by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact h2 else h1 _ h
  have hfr : finrank ℝ V = finrank ℝ (Fin m × Fin n → ℝ) := by
    simp [V, finrank_pi_fintype]
  have hbij : Bijective (LinearMap.pi f) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj⟩
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : V)
  let L : ℝ := max 1 (2 * |R|)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hint := (integrableOn_prod_abs_rpow (volume : Measure V) f hbij hr hS).mul_const
    (∏ _s ∈ Finset.univ.erase (p, a), L ^ (-r))
  refine Integrable.mono' hint ((Measurable.pow_const (continuous_abs.comp
    (((c (p, a)).continuous_of_finiteDimensional).sub
      (c (q, a)).continuous_of_finiteDimensional)).measurable _).aestronglyMeasurable) ?_
  have hnz : ∀ᵐ z ∂(volume.restrict S), ∀ s, f s z ≠ 0 := by
    rw [ae_all_iff]
    intro s
    refine ae_restrict_of_ae ?_
    have hne : LinearMap.ker (f s) ≠ ⊤ := fun h => by
      obtain ⟨v, hv⟩ := hbij.2 (Pi.single s 1)
      have := congrFun hv s
      rw [LinearMap.pi_apply, LinearMap.ker_eq_top.1 h] at this
      simp at this
    rw [ae_iff]
    exact le_antisymm ((measure_mono fun z hz => by simpa using hz).trans_eq
      (Measure.addHaar_submodule volume _ hne)) bot_le
  filter_upwards [hnz, ae_restrict_of_ae_restrict_of_subset hR
    (ae_restrict_mem measurableSet_closedBall)] with z hz hzR
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Finset.mul_prod_erase Finset.univ (fun s => |f s z| ^ r) (Finset.mem_univ (p, a)), mul_assoc,
    ← Finset.prod_mul_distrib]
  have hfp : f (p, a) z = z p a - z q a := by simp [f, hc]
  rw [hfp]
  refine le_mul_of_one_le_right (Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.one_le_prod fun s hs => ?_)
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hL r)]
  refine Real.rpow_le_rpow_of_nonpos (abs_pos.2 (hz s)) ?_ hr0
  have hb : ∀ r b, |z r b| ≤ |R| := fun r b =>
    (((PiLp.norm_apply_le (z r) b).trans (norm_le_pi_norm z r)).trans
      ((mem_closedBall_zero_iff.1 hzR).trans (le_abs_self R)) :)
  obtain ⟨r', b⟩ := s
  have : f (r', b) z = z r' b := by simp [f, hc, Finset.ne_of_mem_erase hs]
  rw [this]
  exact (hb r' b).trans ((le_mul_of_one_le_left (abs_nonneg R) one_le_two).trans (le_max_right _ _))

/-- **The bound.**  A form of top degree bounded on near dilations is bounded on a basis by a
function `g` whose product with small negative powers of coordinate differences is integrable on
bounded sets. -/
theorem exists_nearDilationBound {γ : Type*} (cl : Fin m → γ) {N : ℕ}
    (e : Basis (Fin N) ℝ (Fin m → EuclideanSpace ℝ (Fin n))) :
    ∃ (C δ : ℝ) (g : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ), 0 ≤ C ∧ 0 < δ ∧ Measurable g ∧
      (∀ S, Bornology.IsBounded S → IntegrableOn g S ∧ ∀ p q : Fin m, p ≠ q → ∀ a : Fin n,
        IntegrableOn (fun z => g z * |z p a - z q a| ^ (-δ)) S) ∧
      ∀ z, (∀ p q, cl p = cl q → p ≠ q → z p ≠ z q) →
        0 ≤ g z ∧ ∀ (Ω : (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin N]→ₗ[ℝ] ℝ) (M : ℝ),
          (∀ x, (∀ i, IsNearDilation cl C z (x i)) → |Ω x| ≤ M) → |Ω e| ≤ M * g z := by
  classical
  let V := Fin m → EuclideanSpace ℝ (Fin n)
  let K := {s : (Fin m × Fin m) × Fin n // cl s.1.1 = cl s.1.2 ∧ s.1.1 ≠ s.1.2}
  let ℓ : Fin N ⊕ K → V →ₗ[ℝ] ℝ
    | Sum.inl i => e.coord i
    | Sum.inr s => ((EuclideanSpace.proj s.1.2 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap).comp
        ((LinearMap.proj s.1.1.1 : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) - LinearMap.proj s.1.1.2)
  let ρ : V → Fin N ⊕ K → ℝ := fun z => fun
    | Sum.inl _ => 1
    | Sum.inr s => min 1 (supNorm (z s.1.1.1 - z s.1.1.2))
  have hsep : ∀ v, (∀ a, ℓ a v = 0) → v = 0 := fun v hv =>
    e.forall_coord_eq_zero_iff.1 fun i => hv (Sum.inl i)
  obtain ⟨ε, C₀, hε, hε1, hC₀, hscale⟩ := exists_scaleBound ℓ e hsep
  have hC₀' : (0 : ℝ) ≤ C₀ := zero_le_one.trans hC₀
  let Good := Finset.univ.filter fun B : Fin N → Fin N ⊕ K =>
    Injective (LinearMap.pi fun i => ℓ (B i))
  let g : V → ℝ := fun z => C₀ * ∑ B ∈ Good, ∏ i, |ρ z (B i)| ^ (ε - 1)
  have hρc : ∀ a, Continuous fun z => ρ z a := fun a => by
    rcases a with i | s
    · exact continuous_const
    · exact continuous_const.min
        ((show Continuous (supNorm (n := n)) from (PiLp.continuous_ofLp 2 fun _ : Fin n => ℝ).norm).comp
          ((continuous_apply _).sub (continuous_apply _)))
  have hg : Measurable g := measurable_const.mul
    (Finset.measurable_sum _ fun B _ => Finset.measurable_prod _ fun i _ =>
      (hρc (B i)).abs.measurable.pow_const _)
  let θ : ℝ := (1 - ε) / (1 - ε / 2)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  let K₀ : ℝ := ∑ i, ‖e i‖
  refine ⟨max C₀ (max (C₀ * K₀) (n * C₀)), (1 - θ) / 2, g, le_max_of_le_left hC₀', by linarith,
    hg, fun S hS => ?_, fun z hz => ?_⟩
  · obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : V)
    let L : ℝ := 1 + ∑ a, ‖LinearMap.toContinuousLinearMap (ℓ a)‖ * |R|
    have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
    have hbound : ∀ B ∈ Good, ∀ᵐ z ∂(volume.restrict S), ∀ (t : ℝ), t ≤ 0 →
        (∀ i, 0 < |ℓ (B i) z|) ∧
        ∏ i, |ρ z (B i)| ^ t ≤ (L ^ (-t)) ^ N * ∏ i, |ℓ (B i) z| ^ t := by
      intro B hB
      have hinj : Injective (LinearMap.pi fun i => ℓ (B i)) := (Finset.mem_filter.1 hB).2
      have hnz : ∀ᵐ z ∂(volume.restrict S), ∀ i, ℓ (B i) z ≠ 0 := by
        rw [ae_all_iff]
        intro i
        refine ae_restrict_of_ae ?_
        have hne : LinearMap.ker (ℓ (B i)) ≠ ⊤ := fun h => by
          obtain ⟨v, hv⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (by rw [finrank_eq_card_basis e, finrank_pi])).1 hinj) (Pi.single i 1)
          have := congrFun hv i
          rw [LinearMap.pi_apply, LinearMap.ker_eq_top.1 h] at this
          simp at this
        rw [ae_iff]
        exact le_antisymm ((measure_mono fun z hz => by simpa using hz).trans_eq
          (Measure.addHaar_submodule volume _ hne)) bot_le
      filter_upwards [hnz, ae_restrict_of_ae_restrict_of_subset hR
        (ae_restrict_mem measurableSet_closedBall)] with z hz hzR t ht
      refine ⟨fun i => abs_pos.2 (hz i), ?_⟩
      have hball : ∀ a, |ℓ a z| ≤ L := fun a => by
        refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
        refine le_trans ?_ (Finset.single_le_sum (fun b _ => by positivity) (Finset.mem_univ a))
        rw [← Real.norm_eq_abs]
        exact ((LinearMap.toContinuousLinearMap (ℓ a)).le_opNorm z).trans (mul_le_mul_of_nonneg_left
          ((mem_closedBall_zero_iff.1 hzR).trans (le_abs_self R)) (norm_nonneg _))
      rw [show (L ^ (-t)) ^ N = ∏ _i : Fin N, L ^ (-t) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) fun i _ => ?_
      have hp : 0 < |ℓ (B i) z| := abs_pos.2 (hz i)
      have hle : |ℓ (B i) z| / L ≤ |ρ z (B i)| := by
        rw [div_le_iff₀ (zero_lt_one.trans_le hL)]
        have hcap : ∀ s : ℝ, |ℓ (B i) z| ≤ |s| → |ℓ (B i) z| ≤ |min 1 s| * L := fun s hs => by
          rcases le_total 1 s with h | h
          · rw [min_eq_left h, abs_one, one_mul]
            exact hball _
          · rw [min_eq_right h]
            exact hs.trans (le_mul_of_one_le_right (abs_nonneg _) hL)
        rcases hBi : B i with j | s
        · simp only [ρ, abs_one, one_mul]
          exact hball (Sum.inl j)
        · have := hcap (supNorm (z s.1.1.1 - z s.1.1.2)) (by
            rw [hBi]
            show |(z s.1.1.1 - z s.1.1.2) s.1.2| ≤ _
            exact (abs_apply_le_supNorm _ s.1.2).trans (le_abs_self _))
          rwa [hBi] at this
      refine (Real.rpow_le_rpow_of_nonpos (div_pos hp (zero_lt_one.trans_le hL)) hle ht).trans
        (le_of_eq ?_)
      rw [Real.div_rpow hp.le (zero_le_one.trans hL), div_eq_mul_inv,
        ← Real.rpow_neg (zero_le_one.trans hL), mul_comm]
    have hbij : ∀ B ∈ Good, Bijective (LinearMap.pi fun i => ℓ (B i)) := fun B hB =>
      have hinj : Injective (LinearMap.pi fun i => ℓ (B i)) := (Finset.mem_filter.1 hB).2
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_eq_card_basis e, finrank_pi])).1 hinj⟩
    have hmeas : ∀ B : Fin N → Fin N ⊕ K, Measurable fun z => ∏ i, |ρ z (B i)| ^ (ε - 1) :=
      fun B => Finset.measurable_prod _ fun i _ => (hρc (B i)).abs.measurable.pow_const _
    refine ⟨Integrable.const_mul (integrable_finsetSum _ fun B hB => ?_) C₀, fun p q hpq a => ?_⟩
    · refine Integrable.mono' ((integrableOn_prod_abs_rpow volume _ (hbij B hB)
        (by linarith : -1 < ε - 1) hS).const_mul ((L ^ (-(ε - 1))) ^ N))
          (hmeas B).aestronglyMeasurable ?_
      filter_upwards [hbound B hB] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg (abs_nonneg _) _)]
      exact (hz _ (by linarith)).2
    · simp only [g, mul_assoc, Finset.sum_mul]
      refine Integrable.const_mul (integrable_finsetSum _ fun B hB => ?_) C₀
      let t : ℝ := ε / 2 - 1
      have hd : Measurable fun z : V => |z p a - z q a| := by fun_prop
      refine Integrable.mono' ((((integrableOn_prod_abs_rpow volume _ (hbij B hB)
        (by simp only [t]; linarith : -1 < t) hS).const_mul ((L ^ (-t)) ^ N)).const_mul θ).add
          ((integrableOn_rpow_sub hpq a (by norm_num : (-1 : ℝ) < -(1 / 2)) (by norm_num)
            hS).const_mul (1 - θ))) ((hmeas B).mul (hd.pow_const _)).aestronglyMeasurable ?_
      filter_upwards [hbound B hB] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))]
      set P := ∏ i, |ρ z (B i)| ^ t with hP
      have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
      have hx := Real.geom_mean_le_arith_mean2_weighted hθ0 (by linarith : 0 ≤ 1 - θ) hP0
        (Real.rpow_nonneg (abs_nonneg (z p a - z q a)) (-(1 / 2))) (by ring)
      have e1 : P ^ θ = ∏ i, |ρ z (B i)| ^ (ε - 1) := by
        rw [hP, ← Real.finsetProd_rpow _ _ fun i _ => Real.rpow_nonneg (abs_nonneg _) _]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_mul (abs_nonneg _)]
        congr 1
        simp only [t, θ]
        rw [mul_div_assoc', div_eq_iff (show 1 - ε / 2 ≠ 0 by linarith)]
        ring
      have e2 : (|z p a - z q a| ^ (-(1 / 2) : ℝ)) ^ (1 - θ) =
          |z p a - z q a| ^ (-((1 - θ) / 2)) := by
        rw [← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring
      rw [e1, e2] at hx
      exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left (hz t (by simp only [t]; linarith)).2
        hθ0) le_rfl)
  have hpos : ∀ a, 0 < ρ z a := by
    rintro (i | s)
    · exact one_pos
    · exact lt_min one_pos (supNorm_pos (sub_ne_zero.2 (hz _ _ s.2.1 s.2.2)))
  refine ⟨mul_nonneg hC₀' (Finset.sum_nonneg fun B _ =>
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _), fun Ω M hΩ => ?_⟩
  set C := max C₀ (max (C₀ * K₀) (n * C₀)) with hCdef
  have hconv : ∀ x, IsScaleTame ℓ (ρ z) z C₀ x → IsNearDilation cl C z x := by
    rintro x ⟨σ, lam, hσ1, hlam, hlamσ, hlow, hhigh⟩
    refine ⟨?_, σ, lam, hlam, hlamσ.trans (le_max_left _ _),
      fun p q hcl hne => ⟨fun h => ?_, fun h => ?_⟩⟩
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right C₀ _))
      rw [← e.sum_repr x, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [ℓ, ρ, Basis.coord_apply] using (hhigh (Sum.inl i) hσ1).1
    · refine PiLp.ext fun a => ?_
      have : (x p - x q) a = lam * (z p - z q) a :=
        hlow (Sum.inr ⟨((p, q), a), hcl, hne⟩) ((min_le_right _ _).trans h)
      simpa using this
    · have hd : 0 < supNorm (z p - z q) := supNorm_pos (sub_ne_zero.2 (hz p q hcl hne))
      obtain ⟨a₀, -⟩ := exists_abs_apply_eq_supNorm (sub_ne_zero.2 (hz p q hcl hne))
      refine ⟨(norm_le_card_mul (R := C₀ * supNorm (z p - z q)) fun a => ?_).trans ?_, ?_⟩
      · exact ((hhigh (Sum.inr ⟨((p, q), a), hcl, hne⟩) (lt_min hσ1 h)).1).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀')
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right C₀ _)) hd.le
      · exact ((hhigh (Sum.inr ⟨((p, q), a₀), hcl, hne⟩) (lt_min hσ1 h)).2).trans
          (mul_le_mul (le_max_left _ _) (min_le_right _ _)
            (hpos (Sum.inr ⟨((p, q), a₀), hcl, hne⟩)).le (le_max_of_le_left hC₀'))
  obtain ⟨B, hB, hbd⟩ := hscale (ρ z) z hpos
    (fun a => by rcases a with i | s <;> simp [ρ])
    (fun a ha => by
      rcases a with i | s
      · exact absurd ha (lt_irrefl _)
      · rw [show ρ z (Sum.inr s) = supNorm (z s.1.1.1 - z s.1.1.2) from
          min_eq_right (le_of_not_gt fun h => by simp [ρ, min_eq_left h.le] at ha)]
        show |(z s.1.1.1 - z s.1.1.2) s.1.2| ≤ _
        exact abs_apply_le_supNorm _ s.1.2)
    (fun a ha => by
      rcases a with i | s
      · exact absurd ha (lt_irrefl _)
      · obtain ⟨b, hb⟩ := exists_abs_apply_eq_supNorm (sub_ne_zero.2 (hz _ _ s.2.1 s.2.2))
        exact ⟨Sum.inr ⟨(s.1.1, b), s.2⟩, rfl, (min_le_right _ _).trans hb.le⟩)
    Ω M (fun x hx => hΩ x fun i => hconv _ (hx i))
  have hC : 0 ≤ C := le_max_of_le_left hC₀'
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΩ (fun _ => 0) fun i => hconv 0
    ⟨0, 0, one_pos, le_rfl, by simp [hC₀'], fun a ha => absurd ha (not_le.2 (hpos a)),
      fun a _ => ⟨by simpa using mul_nonneg hC₀' (hpos a).le,
        by simpa using mul_nonneg hC₀' (hpos a).le⟩⟩)
  refine hbd.trans ?_
  rw [mul_comm C₀ M, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC₀') hM
  refine le_of_eq_of_le (Finset.prod_congr rfl fun i _ => by rw [abs_of_pos (hpos _)])
    (Finset.single_le_sum (f := fun B : Fin N → Fin N ⊕ K => ∏ i, |ρ z (B i)| ^ (ε - 1))
      (fun B _ => Finset.prod_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩))

end QuantisationTheory.BVBFV

end
