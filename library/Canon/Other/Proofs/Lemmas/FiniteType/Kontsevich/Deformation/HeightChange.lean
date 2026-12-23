import Canon.Other.Proofs.FiniteType.Kontsevich.Integral
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Curves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Increasing changes of the height

An increasing change of the height carries chords to chords and divides the rate of each by the
derivative of the change, which the change of variables in the levels restores. So the integral is
unchanged. On the way we show that the domain of integration is measurable.
-/

noncomputable section

open scoped ContDiff
open Set Function MeasureTheory

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ}

/-- A periodic function has a periodic derivative. -/
lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {c : ℝ}
    (hg : Periodic g c) : Periodic (deriv g) c := fun x => by
  rw [← deriv_comp_add_const, show (fun y => g (y + c)) = g from funext hg]

/-- The domain of integration of smooth closed curves is measurable. -/
lemma measurableSet_levels (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1) :
    MeasurableSet (levels γ) := by
  have hh : ∀ i, ContDiff ℝ ∞ (height ∘ γ i) := fun i => contDiff_euclidean.1 (hγ i) 2
  have hd : ∀ i, Continuous (deriv (height ∘ γ i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (hh i)).2.continuous
  have hper : ∀ i, Periodic (height ∘ γ i) 1 := fun i => (hp i).comp height
  have hS : levels γ = (⋃ i, (height ∘ γ i) '' Icc 0 1) \
      ⋃ i, (height ∘ γ i) '' (Icc 0 1 ∩ {s | deriv (height ∘ γ i) s = 0}) := by
    ext t
    simp only [levels, heightAt, heightSpeed, mem_ofPred_eq, mem_sdiff, mem_iUnion, mem_image,
      mem_inter_iff, Function.comp_apply, not_exists, not_and, Prod.exists, Prod.forall]
    have key : ∀ i s, ∃ s' ∈ Icc (0 : ℝ) 1, height (γ i s') = height (γ i s) ∧
        deriv (height ∘ γ i) s' = deriv (height ∘ γ i) s := fun i s => by
      refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_, ?_⟩
      · have := (hper i).sub_int_mul_eq (x := s) ⌊s⌋
        rw [mul_one] at this
        exact this
      · have := (periodic_deriv (hper i)).sub_int_mul_eq (x := s) ⌊s⌋
        rw [mul_one] at this
        exact this
    constructor
    · rintro ⟨⟨i, s, hs⟩, h⟩
      obtain ⟨s', hs', e, -⟩ := key i s
      exact ⟨⟨i, s', hs', e.trans hs⟩, fun i s hs hst => h i s hst hs.2⟩
    · rintro ⟨⟨i, s, -, hs⟩, h⟩
      refine ⟨⟨i, s, hs⟩, fun i s hst h0 => ?_⟩
      obtain ⟨s', hs', e, e'⟩ := key i s
      exact h i s' ⟨hs', e'.trans h0⟩ (e.trans hst)
  rw [hS]
  refine MeasurableSet.diff ?_ ?_ <;> refine MeasurableSet.iUnion fun i => ?_
  · exact (isCompact_Icc.image (hh i).continuous).measurableSet
  · exact ((isCompact_Icc.inter_right (isClosed_eq (hd i) continuous_const)).image
      (hh i).continuous).measurableSet

/-- The domain of integration in every degree is measurable. -/
lemma measurableSet_simplex (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1) (m : ℕ) :
    MeasurableSet (simplex γ m) := by
  have h : simplex γ m = (⋂ (i) (j) (_ : i < j), {t : Fin m → ℝ | t j < t i}) ∩
      ⋂ i, (fun t : Fin m → ℝ => t i) ⁻¹' levels γ := by
    ext t; simp [simplex, StrictAnti]
  rw [h]
  exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).inter
      (.iInter fun i => measurable_pi_apply i (measurableSet_levels hγ hp))

/-- The curves with the height changed by `f`. -/
def mapHeight (f : ℝ → ℝ) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun i => withHeight (γ i) (f ∘ height ∘ γ i)

/-- The identity changes nothing. -/
@[simp] lemma mapHeight_id (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : mapHeight id γ = γ :=
  funext fun i => withHeight_height (γ i)

/-- The new height. -/
lemma heightAt_mapHeight (a : Fin n × ℝ) : heightAt (mapHeight f γ) a = f (heightAt γ a) :=
  congrFun (height_withHeight (γ a.1) (f ∘ height ∘ γ a.1)) a.2

/-- The horizontal positions are unchanged. -/
lemma positionAt_mapHeight (a : Fin n × ℝ) : positionAt (mapHeight f γ) a = positionAt γ a :=
  congrFun (horizontal_withHeight (γ a.1) (f ∘ height ∘ γ a.1)) a.2

/-- The speed of the new height. -/
lemma heightSpeed_mapHeight (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hf : ContDiff ℝ ∞ f)
    (a : Fin n × ℝ) :
    heightSpeed (mapHeight f γ) a = deriv f (heightAt γ a) * heightSpeed γ a := by
  rw [heightSpeed, show height ∘ mapHeight f γ a.1 = f ∘ (height ∘ γ a.1) from
    height_withHeight (γ a.1) (f ∘ height ∘ γ a.1)]
  exact deriv_comp a.2 (hf.differentiable (by simp) _)
    ((contDiff_euclidean.1 (hγ a.1) 2).differentiable (by simp) a.2)

/-- The rate along a branch is divided by the derivative of the change. -/
lemma branchDeriv_mapHeight (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hf : ContDiff ℝ ∞ f)
    (a : Fin n × ℝ) :
    branchDeriv (mapHeight f γ) a = branchDeriv γ a / ((deriv f (heightAt γ a) : ℝ) : ℂ) := by
  rw [branchDeriv, branchDeriv, heightSpeed_mapHeight hγ hf,
    show horizontal ∘ mapHeight f γ a.1 = horizontal ∘ γ a.1 from
      horizontal_withHeight (γ a.1) (f ∘ height ∘ γ a.1)]
  push_cast
  rw [div_div, mul_comm]

/-- The chords at the new levels are the old chords. -/
lemma chordsAt_mapHeight (hfi : Injective f) (t : ℝ) :
    chordsAt (mapHeight f γ) (f t) = chordsAt γ t := by
  ext c; simp [chordsAt, heightAt_mapHeight, hfi.eq_iff]

/-- The new levels are the images of the old ones. -/
lemma levels_mapHeight (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) : levels (mapHeight f γ) = f '' levels γ := by
  have hfi := (strictMono_of_deriv_pos hf').injective
  ext t
  simp only [levels, mem_ofPred_eq, mem_image, heightAt_mapHeight, heightSpeed_mapHeight hγ hf,
    mul_ne_zero_iff, (hf' _).ne', ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    exact ⟨heightAt γ a, ⟨⟨a, rfl⟩, fun b hb => h b (congrArg f hb)⟩, rfl⟩
  · rintro ⟨t, ⟨⟨a, rfl⟩, h⟩, rfl⟩
    exact ⟨⟨a, rfl⟩, fun b hb => h b (hfi hb)⟩

/-- The new domain of integration is the image of the old one. -/
lemma simplex_mapHeight (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) (m : ℕ) :
    simplex (mapHeight f γ) m = (fun t j => f (t j)) '' simplex γ m := by
  have hmono := strictMono_of_deriv_pos hf'
  ext t
  simp only [simplex, levels_mapHeight hγ hf hf', mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨ht, h⟩
    choose u hu hut using h
    refine ⟨u, ⟨fun i j hij => hmono.lt_iff_lt.1 ?_, hu⟩, funext hut⟩
    rw [hut, hut]; exact ht hij
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    exact ⟨hmono.comp_strictAnti hu, fun j => ⟨u j, h j, rfl⟩⟩

/-- The weight of a pairing is divided by the derivatives of the change at its levels. -/
lemma pairingWeight_mapHeight (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) {t : Fin m → ℝ} {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (hP : P ∈ pairings γ t) : pairingWeight (mapHeight f γ) P =
      (∏ j, ((deriv f (t j) : ℝ) : ℂ))⁻¹ * pairingWeight γ P := by
  have hsign : ∀ a, downSign (mapHeight f γ) a = downSign γ a := fun a => by
    simp only [downSign, heightSpeed_mapHeight hγ hf, mul_neg_iff, hf' (heightAt γ a),
      (hf' (heightAt γ a)).not_gt, true_and, false_and, or_false]
  rw [pairingWeight, pairingWeight, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hsign, hsign, chordRate, chordRate, branchDeriv_mapHeight hγ hf, branchDeriv_mapHeight hγ hf,
    positionAt_mapHeight, positionAt_mapHeight, (hP j).2.2.1, (hP j).2.2.2.1, ← sub_div]
  ring

/-- The integrand at the new levels is the old one divided by the derivatives of the change. -/
lemma integrand_mapHeight (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) (t : Fin m → ℝ) :
    integrand (mapHeight f γ) m (fun j => f (t j)) =
      (∏ j, ((deriv f (t j) : ℝ) : ℂ))⁻¹ • integrand γ m t := by
  have hP : pairings (mapHeight f γ) (fun j => f (t j)) = pairings γ t := by
    ext P; simp [pairings, chordsAt_mapHeight (strictMono_of_deriv_pos hf').injective]
  rw [integrand, integrand, hP, smul_finsum]
  refine finsum_congr fun P => ?_
  rw [smul_finsum]
  exact finsum_congr fun h => by rw [pairingWeight_mapHeight hγ hf hf' h, mul_smul]

/-- An increasing change of the height preserves the integral. -/
theorem HasIntegral.mapHeight {Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}
    (hZ : HasIntegral γ Z) (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < deriv f x) :
    HasIntegral (mapHeight f γ) Z := by
  intro m φ
  obtain ⟨hint, hval⟩ := hZ m φ
  set F : (Fin m → ℝ) → Fin m → ℝ := fun t j => f (t j) with hF
  let F' : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] Fin m → ℝ := fun t =>
    ContinuousLinearMap.pi fun j => deriv f (t j) • ContinuousLinearMap.proj j
  have hdet : ∀ t, (F' t).det = ∏ j, deriv f (t j) := fun t => by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
      show LinearMap.toMatrix' ((F' t : (Fin m → ℝ) →L[ℝ] Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ)
          =
        Matrix.diagonal fun j => deriv f (t j) from ?_, Matrix.det_diagonal]
    ext i j
    simp [F', LinearMap.toMatrix'_apply, Matrix.diagonal_apply, Pi.single_apply]
  have hder : ∀ t ∈ simplex γ m, HasFDerivWithinAt F (F' t) (simplex γ m) t := fun t _ => by
    refine (hasFDerivAt_pi.2 fun j => ?_).hasFDerivWithinAt
    exact ((hf.differentiable (by simp) (t j)).hasDerivAt).comp_hasFDerivAt t
      (hasFDerivAt_apply j t)
  have hinj : InjOn F (simplex γ m) := fun u _ v _ h =>
    funext fun j => (strictMono_of_deriv_pos hf').injective (congrFun h j)
  have hS := measurableSet_simplex hγ hp m
  have heq : EqOn (fun t => |(F' t).det| • φ (integrand (Kontsevich.mapHeight f γ) m (F t)))
      (fun t => φ (integrand γ m t)) (simplex γ m) := fun t _ => by
    have hpos : (0 : ℝ) < ∏ j, deriv f (t j) := Finset.prod_pos fun j _ => hf' _
    simp only [hF, integrand_mapHeight hγ hf hf', map_smul, hdet, abs_of_pos hpos, smul_eq_mul,
      Complex.real_smul]
    rw [← mul_assoc, Complex.ofReal_prod, mul_inv_cancel₀, one_mul]
    exact_mod_cast hpos.ne'
  rw [simplex_mapHeight hγ hf hf']
  refine ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hder hinj _).2
    (hint.congr_fun heq.symm hS), ?_⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hder hinj,
    setIntegral_congr_fun hS heq]
  exact hval

end Canon.Kontsevich
