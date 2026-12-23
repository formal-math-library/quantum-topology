/-
The integrand of the cross propagator in polar coordinates of the pair.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.NearLimit

/-!
# The integrand of the cross propagator

For a pair `x = b + ρ v`, `y = b + ρ w` in two half-spaces and a seam point `b + ρ α` the product of
the two polar boundary kernels, contracted with the frame of the seam, is a form in the motions of
`(ρ, (b, (v, w)))`.  Where both distances are bounded below it is bounded by an integrable kernel
over the seam point, on all motions: each kernel gains one order from its face, and the radial
motion, of the size of the seam point, occurs at most once.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.crossDomain`: pairs of unit size with bounded motions.
* `QuantisationTheory.BVBFV.CrossPropagator.crossDensity`: the integrand.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_crossProduct_le`: the bound at large distance.
* `QuantisationTheory.BVBFV.CrossPropagator.exists_kernelValue_lipschitz`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Metric Set Function Manifold Manifold.WedgeAlgebra

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ}

/-- Radius, base point and the two points of a pair. -/
abbrev PairVector (n : ℕ) : Type :=
  ℝ × (EuclideanSpace ℝ (Fin n) ×
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))))

/-- The first point with the seam point. -/
def firstPoint : PairVector n × EuclideanSpace ℝ (Fin n) →L[ℝ]
    PolarVector n × EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ((q.1.1, (q.1.2.1, q.1.2.2.1)), q.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The second point with the seam point. -/
def secondPoint : PairVector n × EuclideanSpace ℝ (Fin n) →L[ℝ]
    PolarVector n × EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ((q.1.1, (q.1.2.1, q.1.2.2.2)), q.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The components of the first point. -/
@[simp] theorem firstPoint_apply (q : PairVector n × EuclideanSpace ℝ (Fin n)) :
    firstPoint q = ((q.1.1, (q.1.2.1, q.1.2.2.1)), q.2) :=
  rfl

/-- The components of the second point. -/
@[simp] theorem secondPoint_apply (q : PairVector n × EuclideanSpace ℝ (Fin n)) :
    secondPoint q = ((q.1.1, (q.1.2.1, q.1.2.2.2)), q.2) :=
  rfl

/-- The motion of the polar coordinates, as a linear map. -/
def kernelVelocityMap (ρ : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (α : EuclideanSpace ℝ (Fin n)) :
    PolarVector n × EuclideanSpace ℝ (Fin n) →L[ℝ] PolarVector n :=
  LinearMap.toContinuousLinearMap
    { toFun := kernelVelocity ρ v α
      map_add' := fun x y => by
        simp only [kernelVelocity, map_add, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, smul_add]
        refine Prod.ext (add_mul _ _ _) (Prod.ext ?_ rfl)
        module
      map_smul' := fun c x => by
        simp only [kernelVelocity, map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
          Prod.smul_mk, smul_eq_mul]
        refine Prod.ext (mul_assoc _ _ _) (Prod.ext ?_ (smul_comm _ _ _))
        module }

/-- A kernel over the seam point, as a form in the motions of the pair and of the seam point. -/
def kernelForm (Φ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ) (ρ : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (α : EuclideanSpace ℝ (Fin n))
    (π : PairVector n × EuclideanSpace ℝ (Fin n) →L[ℝ] PolarVector n × EuclideanSpace ℝ (Fin n)) :
    (PairVector n × EuclideanSpace ℝ (Fin n)) [⋀^Fin n]→L[ℝ] ℝ :=
  (Φ (kernelPoint ρ b v α)).compContinuousLinearMap ((kernelVelocityMap ρ v α).comp π)

/-- The two kernels over a seam point, contracted with the frame of the seam. -/
def crossProduct (Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ) (p : PairVector n)
    (α : EuclideanSpace ℝ (Fin n)) : PairVector n [⋀^Fin n]→L[ℝ] ℝ :=
  secondSlot (wedgeAt (kernelForm Φ p.1 p.2.1 p.2.2.1 α firstPoint)
    (kernelForm Ψ p.1 p.2.1 p.2.2.2 α secondPoint)) seamFrame

/-- **The integrand of the cross propagator**, with a cut-off of the seam. -/
def crossDensity (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ) (p : PairVector n)
    (u : Fin n → PairVector n) (α : EuclideanSpace ℝ (Fin n)) : ℝ :=
  χ (p.2.1 + p.1 • α) * crossProduct Φ Ψ p α u

/-- The motions of the kernels in the term of a permutation. -/
def termMotion
    (π : PairVector n × EuclideanSpace ℝ (Fin n) →L[ℝ] PolarVector n × EuclideanSpace ℝ (Fin n))
    (u : Fin n → PairVector n) (e : Fin n → Fin (n + n)) :
    Fin n → PolarVector n × EuclideanSpace ℝ (Fin n) :=
  fun i => π (pairFrame u seamFrame (e i))

/-- The product as a sum over the permutations. -/
theorem crossProduct_apply (Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ)
    (p : PairVector n) (α : EuclideanSpace ℝ (Fin n)) (u : Fin n → PairVector n) :
    crossProduct Φ Ψ p α u = ((n.factorial : ℝ) * n.factorial)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (n + n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (kernelValue Φ p.1 p.2.1 p.2.2.1 α (termMotion firstPoint u (σ ∘ Fin.castAdd n)) *
          kernelValue Ψ p.1 p.2.1 p.2.2.2 α (termMotion secondPoint u (σ ∘ Fin.natAdd n))) := by
  rw [crossProduct, secondSlot_apply, wedgeAt_apply, smul_eq_mul]
  rfl

/-- **The pairs of unit size with bounded motions.** -/
def crossDomain (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (B : ℝ) :
    Set (PairVector n × (Fin n → PairVector n)) :=
  {x | x.1.1 ∈ Icc 0 (ε / 8) ∧ x.1.2.1 ∈ closedBall z₀ (ε / 4) ∧
    (x.1.2.2.1 0 ∈ Icc (0 : ℝ) 2 ∧ x.1.2.2.2 0 ∈ Icc (0 : ℝ) 2) ∧
    (‖horizontal x.1.2.2.1‖ ≤ 2 ∧ ‖horizontal x.1.2.2.2‖ ≤ 2) ∧
    1 ≤ ‖x.1.2.2.1 - mirror x.1.2.2.2‖ ∧ ∀ i, ‖x.2 i‖ ≤ B}

/-- A point of bounded height and horizontal part is bounded. -/
theorem norm_le_three {v : EuclideanSpace ℝ (Fin (n + 1))} (h0 : v 0 ∈ Icc (0 : ℝ) 2)
    (h1 : ‖horizontal v‖ ≤ 2) : ‖v‖ ≤ 3 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_height_horizontal]
  nlinarith [h0.1, h0.2, norm_nonneg (horizontal v)]

/-- A seam point within the cut-off gives coordinates of the kernel. -/
theorem kernelPoint_mem {ε : ℝ} (hε : 0 ≤ ε) {z₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (ε / 8)) {b : EuclideanSpace ℝ (Fin n)} (hb : b ∈ closedBall z₀ (ε / 4))
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv0 : 0 ≤ v 0) (hv : ‖v‖ ≤ 3)
    {α : EuclideanSpace ℝ (Fin n)} (hα : b + ρ • α ∈ closedBall z₀ (ε / 4))
    (hne : seamDifference v α ≠ 0) : kernelPoint ρ b v α ∈ polarDomain ε z₀ := by
  have h1 : ρ * ‖α‖ ≤ ε / 2 := by
    rw [mem_closedBall, dist_eq_norm] at hb hα
    have := norm_sub_le (b + ρ • α - z₀) (b - z₀)
    rw [show b + ρ • α - z₀ - (b - z₀) = ρ • α by abel, norm_smul,
      Real.norm_of_nonneg hρ.1] at this
    linarith
  refine ⟨⟨mul_nonneg hρ.1 (norm_nonneg _), ?_⟩, closedBall_subset_closedBall (by linarith) hα,
    by simp [kernelPoint, norm_smul, hne], ?_⟩
  · have h2 := norm_sub_le v (seamInclusion α)
    rw [norm_seamInclusion] at h2
    calc ρ * ‖seamDifference v α‖ ≤ ρ * (3 + ‖α‖) :=
          mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hρ.1
      _ ≤ ε := by nlinarith [hρ.1, hρ.2]
  · simpa [kernelPoint, seamDifference] using mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hv0

variable {Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ} {ε : ℝ}
  {z₀ : EuclideanSpace ℝ (Fin n)} {L L' : ℝ}

/-- The sizes of the vectors of a term: radial motion, other motions and frame. -/
def termSize (K W : ℝ) (radial : Fin n → Prop) [DecidablePred radial] : Fin (n + n) → ℝ :=
  Fin.append (fun i => if radial i then K * W else K) fun _ => K / W

/-- A kernel far from its singular point, on vectors with one radial motion at most. -/
theorem IsPolarKernel.abs_kernelValue_le (hΦ : IsPolarKernel Φ ε z₀ L) {ρ : ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin (n + 1))}
    {α : EuclideanSpace ℝ (Fin n)} (hρ : 0 ≤ ρ) (hdom : kernelPoint ρ b v α ∈ polarDomain ε z₀)
    (hv0 : v 0 ∈ Icc (0 : ℝ) 2) (hv : ‖v‖ ≤ 3) {B k K : ℝ} (hB : 0 ≤ B) (hk : 1 ≤ k)
    (hK : (ε + 1) * k + B * (1 + k) + 4 ≤ K) (hne : seamDifference v α ≠ 0)
    (hW : 1 + ‖α‖ ≤ k * ‖seamDifference v α‖) (radial : Fin n → Prop) [DecidablePred radial]
    (u : Fin n → PairVector n) (hu : ∀ i, ¬radial i → (u i).1 = 0 ∧ ‖u i‖ ≤ B)
    (hrad : ∀ i, radial i → u i = (1, 0))
    (π : PairVector n × EuclideanSpace ℝ (Fin n) →L[ℝ] PolarVector n × EuclideanSpace ℝ (Fin n))
    (hπ : π = firstPoint ∨ π = secondPoint) (e : Fin n → Fin (n + n)) :
    |kernelValue Φ ρ b v α (termMotion π u e)| ≤
      (4 + n) * L * (3 * k / (1 + ‖α‖)) * ∏ i, termSize K (1 + ‖α‖) radial (e i) := by
  set N := ‖seamDifference v α‖
  set W := 1 + ‖α‖
  have hW0 : 0 < W := by positivity
  have hk0 : 0 < k := by linarith
  have hN0 : 0 < N := norm_pos_iff.2 hne
  have hNW : N ≤ 3 * W := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_seamInclusion]
    simp only [W]; linarith [norm_nonneg α]
  have hinv : N⁻¹ ≤ k / W := by
    rw [inv_le_iff_one_le_mul₀ hN0, div_mul_eq_mul_div, le_div_iff₀ hW0, one_mul]
    exact hW
  have hρN : ρ * N ≤ ε := hdom.1.2
  have hε : 0 ≤ ε := (mul_nonneg hρ hN0.le).trans hρN
  have hK4 : 4 ≤ K := by nlinarith
  have hρW : ρ ≤ ε * k / W := by
    rw [le_div_iff₀ hW0]
    nlinarith [mul_le_mul_of_nonneg_left hW hρ, mul_le_mul_of_nonneg_left hρN hk0.le]
  have hfst : ∀ i, (π (pairFrame u seamFrame i)).1.1 = (pairFrame u seamFrame i).1.1 ∧
      (π (pairFrame u seamFrame i)).1.2.1 = (pairFrame u seamFrame i).1.2.1 ∧
      ‖(π (pairFrame u seamFrame i)).1.2.2‖ ≤ ‖(pairFrame u seamFrame i).1‖ ∧
      (π (pairFrame u seamFrame i)).2 = (pairFrame u seamFrame i).2 ∧
      ((pairFrame u seamFrame i).1.2.2 = 0 → (π (pairFrame u seamFrame i)).1.2.2 = 0) := fun i => by
    rcases hπ with rfl | rfl
    · exact ⟨rfl, rfl, ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _), rfl,
        fun h => (congrArg Prod.fst h : _)⟩
    · exact ⟨rfl, rfl, ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _), rfl,
        fun h => (congrArg Prod.snd h : _)⟩
  have hrel : ∀ q : PolarVector n × EuclideanSpace ℝ (Fin n),
      relativeVelocity q = q.1.2.2 - seamInclusion q.2 := fun q => rfl
  -- size and vertical part of each motion
  have key : ∀ i, ‖kernelVelocity ρ v α (π (pairFrame u seamFrame i))‖ ≤ termSize K W radial i ∧
      |(kernelVelocity ρ v α (π (pairFrame u seamFrame i))).2.2 0| ≤
        3 * k / W * termSize K W radial i := fun i => by
    obtain ⟨f1, f2, f3, f4, f5⟩ := hfst i
    induction i using Fin.addCases with
    | left j =>
      have hp : pairFrame u seamFrame (Fin.castAdd n j) = (u j, 0) := by simp [pairFrame]
      have hs : termSize K W radial (Fin.castAdd n j) = if radial j then K * W else K := by
        simp [termSize]
      rw [hp] at f1 f2 f3 f4 f5 ⊢
      rw [hs]
      by_cases hj : radial j
      · have e : kernelVelocity ρ v α (π (u j, 0)) = (N, (α, 0)) := by
          have h5 : (π (u j, 0)).1.2.2 = 0 := f5 (by simp [hrad j hj])
          simp only [kernelVelocity, hrel, f1, f2, f4, h5]
          simp [hrad j hj, N]
        rw [e, if_pos hj]
        refine ⟨max_le ?_ (max_le ?_ ?_), ?_⟩
        · rw [Real.norm_of_nonneg hN0.le]; nlinarith
        · simp only [W]; nlinarith [norm_nonneg α]
        · simpa using by positivity
        · simpa using by positivity
      · obtain ⟨h0, h1⟩ := hu j hj
        have e : kernelVelocity ρ v α (π (u j, 0)) =
            (0, ((u j).2.1, N⁻¹ • (π (u j, 0)).1.2.2)) := by
          simp only [kernelVelocity, hrel, f1, f2, f4]
          simp [h0, N]
        have hb : ‖(u j).2.1‖ ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans h1
        have hV : ‖N⁻¹ • (π (u j, 0)).1.2.2‖ ≤ k / W * B := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN0.le)]
          exact mul_le_mul hinv (f3.trans h1) (norm_nonneg _) (by positivity)
        have hkW : k / W ≤ k := div_le_self hk0.le (by simp [W])
        have hBK : B ≤ K := by nlinarith
        have hkBK : k / W * B ≤ K := by nlinarith [mul_le_mul_of_nonneg_right hkW hB]
        rw [e, if_neg hj]
        refine ⟨max_le ?_ (max_le (hb.trans hBK) (hV.trans hkBK)), ?_⟩
        · simpa using (by linarith : (0 : ℝ) ≤ K)
        refine ((abs_apply_zero_le _).trans hV).trans ?_
        rw [show 3 * k / W * K = k / W * (3 * K) by ring]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    | right j =>
      have hp : pairFrame u seamFrame (Fin.natAdd n j) = (0, seamFrame j) := Fin.append_right _ _ j
      have hs : termSize K W radial (Fin.natAdd n j) = K / W := Fin.append_right _ _ j
      rw [hp] at f1 f2 f3 f4 f5 ⊢
      rw [hs]
      have e : kernelVelocity ρ v α (π (0, seamFrame j)) =
          (0, (ρ • seamFrame j, N⁻¹ • -seamInclusion (seamFrame j))) := by
        have h5 : (π (0, seamFrame j)).1.2.2 = 0 := f5 rfl
        simp only [kernelVelocity, hrel, f1, f2, f4, h5]
        simp [N]
      have he : ‖seamFrame (n := n) j‖ = 1 := by simp [seamFrame]
      rw [e]
      refine ⟨max_le (by simpa using by positivity) (max_le ?_ ?_), by simpa using by positivity⟩
      · rw [norm_smul, he, mul_one, Real.norm_of_nonneg hρ]
        exact hρW.trans (div_le_div_of_nonneg_right (by nlinarith) hW0.le)
      · rw [norm_smul, norm_neg, norm_seamInclusion, he, mul_one,
          Real.norm_of_nonneg (inv_nonneg.2 hN0.le)]
        exact hinv.trans (div_le_div_of_nonneg_right (by nlinarith) hW0.le)
  refine hΦ.abs_le_height hdom (by positivity) ?_ (fun i => (key (e i)).1) fun i => (key (e i)).2
  show (N⁻¹ • seamDifference v α) 0 ≤ 3 * k / W
  rw [PiLp.smul_apply, smul_eq_mul, show seamDifference v α 0 = v 0 by simp [seamDifference],
    show 3 * k / W = k / W * 3 by ring]
  exact mul_le_mul hinv (hv0.2.trans (by norm_num)) hv0.1 (by positivity)

/-- **The product far from both singular points is below an integrable kernel.** -/
theorem exists_crossProduct_le (hΦ : IsPolarKernel Φ ε z₀ L) (hΨ : IsPolarKernel Ψ ε z₀ L')
    (hε : 0 ≤ ε) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ crossDomain ε z₀ B, ∀ α : EuclideanSpace ℝ (Fin n),
      x.1.2.1 + x.1.1 • α ∈ closedBall z₀ (ε / 4) → c ≤ ‖seamDifference x.1.2.2.1 α‖ →
      c ≤ ‖seamDifference x.1.2.2.2 α‖ →
        |crossProduct Φ Ψ x.1 α x.2| ≤ C * seamKernel 1 α := by
  classical
  set k := 1 + 4 / c
  have hk : 1 ≤ k := le_add_of_nonneg_right (by positivity)
  set K := (ε + 1) * k + B * (1 + k) + 4
  have hK : 0 < K := by positivity
  set S := ((n.factorial : ℝ) * n.factorial)⁻¹ * ((n + n).factorial *
    (((4 + n) * L * (3 * k)) * ((4 + n) * L' * (3 * k)) * K ^ (n + n)))
  have hS : 0 ≤ S := by
    have := hΦ.nonneg
    have := hΨ.nonneg
    positivity
  refine ⟨(1 + n * B) * S, by positivity, fun ⟨p, u⟩ ⟨hρ, hb, ⟨hv0, hw0⟩, ⟨hv1, hw1⟩, _, hu⟩ α hα
    hcv hcw => ?_⟩
  set W := 1 + ‖α‖
  have hW0 : 0 < W := by positivity
  have hWk : ∀ {v : EuclideanSpace ℝ (Fin (n + 1))}, ‖v‖ ≤ 3 → c ≤ ‖seamDifference v α‖ →
      W ≤ k * ‖seamDifference v α‖ := fun {v} hv hcv => by
    have h1 : ‖α‖ ≤ ‖seamDifference v α‖ + ‖v‖ := by
      have := norm_sub_le v (seamDifference v α)
      rw [show v - seamDifference v α = seamInclusion α by simp [seamDifference],
        norm_seamInclusion] at this
      linarith
    have h2 : 4 ≤ 4 / c * ‖seamDifference v α‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith
    simp only [W, k]; nlinarith
  -- motions with one radial vector at most
  have hred : ∀ (radial : Fin n → Prop) (w : Fin n → PairVector n),
      (∀ i j, radial i → radial j → i = j) → (∀ i, ¬radial i → (w i).1 = 0 ∧ ‖w i‖ ≤ B) →
      (∀ i, radial i → w i = (1, 0)) → |crossProduct Φ Ψ p α w| ≤ S * seamKernel 1 α := by
    intro radial w hone hw hr
    rw [crossProduct_apply, abs_mul, abs_of_nonneg (by positivity)]
    simp only [S, mul_assoc (((n.factorial : ℝ) * n.factorial)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ (((4 + n) * L * (3 * k)) * ((4 + n) * L' * (3 * k)) *
      K ^ (n + n) * seamKernel 1 α) fun σ _ => ?_).trans_eq ?_
    swap
    · simp [Fintype.card_perm]; ring
    rw [abs_mul, show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul, abs_mul]
    have hdomA := kernelPoint_mem hε hρ hb hv0.1 (norm_le_three hv0 hv1) hα
      (fun h0 => hc.not_ge (hcv.trans_eq (by simp [h0])))
    have hdomB := kernelPoint_mem hε hρ hb hw0.1 (norm_le_three hw0 hw1) hα
      (fun h0 => hc.not_ge (hcw.trans_eq (by simp [h0])))
    have h1 := hΦ.abs_kernelValue_le hρ.1 hdomA hv0 (norm_le_three hv0 hv1) hB hk le_rfl
      (fun h0 => hc.not_ge (hcv.trans_eq (by simp [h0]))) (hWk (norm_le_three hv0 hv1) hcv)
      radial w hw hr firstPoint (Or.inl rfl) (σ ∘ Fin.castAdd n)
    have h2 := hΨ.abs_kernelValue_le hρ.1 hdomB hw0 (norm_le_three hw0 hw1) hB hk le_rfl
      (fun h0 => hc.not_ge (hcw.trans_eq (by simp [h0]))) (hWk (norm_le_three hw0 hw1) hcw)
      radial w hw hr secondPoint (Or.inr rfl) (σ ∘ Fin.natAdd n)
    refine (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans ?_
    have hsize : (∏ i, termSize K W radial ((σ ∘ Fin.castAdd n) i)) *
        ∏ i, termSize K W radial ((σ ∘ Fin.natAdd n) i) ≤ K ^ (n + n) * (W * (W ^ n)⁻¹) := by
      refine (Fin.prod_univ_add (fun i => termSize K W radial (σ i))).symm.trans_le ?_
      rw [Equiv.prod_comp σ (termSize K W radial), Fin.prod_univ_add]
      simp only [termSize, Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hrad : ∏ i, (if radial i then K * W else K) ≤ K ^ n * W := by
        rw [show (fun i => if radial i then K * W else K) =
          fun i => K * (if radial i then W else 1) from funext fun i => by split_ifs <;> simp,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hex : ∃ i, radial i
        · obtain ⟨i, hi⟩ := hex
          rw [Finset.prod_eq_single i (fun j _ hj => if_neg fun h => hj (hone j i h hi)) (by simp),
            if_pos hi]
        · push Not at hex
          simp [hex, W]
      calc (∏ i, if radial i then K * W else K) * (K / W) ^ n
          ≤ K ^ n * W * (K / W) ^ n := mul_le_mul_of_nonneg_right hrad (by positivity)
        _ = _ := by rw [div_pow, pow_add]; ring
    have hker : (W ^ (n + 1))⁻¹ ≤ seamKernel 1 α := by
      rw [← inv_norm_pow_eq_seamKernel]
      refine inv_anti₀ (pow_pos (norm_pos_iff.2 (seamDifference_ne_zero one_ne_zero α)) _)
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _)
      simp [W]
    have hcoef : 0 ≤ (4 + n) * L * (3 * k) * ((4 + n) * L' * (3 * k)) := by
      have := hΦ.nonneg
      have := hΨ.nonneg
      positivity
    calc (4 + (n : ℝ)) * L * (3 * k / W) * (∏ i, termSize K W radial ((σ ∘ Fin.castAdd n) i)) *
          ((4 + n) * L' * (3 * k / W) * ∏ i, termSize K W radial ((σ ∘ Fin.natAdd n) i))
        = (4 + n) * L * (3 * k) * ((4 + n) * L' * (3 * k)) * (W⁻¹ * W⁻¹) *
          ((∏ i, termSize K W radial ((σ ∘ Fin.castAdd n) i)) *
            ∏ i, termSize K W radial ((σ ∘ Fin.natAdd n) i)) := by ring
      _ ≤ (4 + n) * L * (3 * k) * ((4 + n) * L' * (3 * k)) * (W⁻¹ * W⁻¹) *
          (K ^ (n + n) * (W * (W ^ n)⁻¹)) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = (4 + n) * L * (3 * k) * ((4 + n) * L' * (3 * k)) * K ^ (n + n) * (W ^ (n + 1))⁻¹ := by
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hker (by positivity)
  have hsplit : crossProduct Φ Ψ p α u = crossProduct Φ Ψ p α (fun i => (0, (u i).2)) +
      ∑ i, (u i).1 * crossProduct Φ Ψ p α (update (fun i => (0, (u i).2)) i (1, 0)) := by
    conv_lhs => rw [show u = fun i => ((0, (u i).2) : PairVector n) + (u i).1 • (1, 0) from
      funext fun i => by simp]
    exact map_add_smul_const _ _ _ _
  have hu' : ∀ i, ‖((0, (u i).2) : PairVector n)‖ ≤ B := fun i =>
    (max_le (by simp) (le_max_right _ _)).trans (hu i)
  rw [hsplit, add_mul (1 : ℝ), add_mul, one_mul]
  refine (abs_add_le _ _).trans (add_le_add (hred (fun _ => False) _ (fun _ _ h => h.elim)
    (fun i _ => ⟨rfl, hu' i⟩) fun _ h => h.elim) ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  refine (Finset.sum_le_card_nsmul _ _ (B * (S * seamKernel 1 α)) fun i _ => ?_).trans_eq
    (by simp; ring)
  rw [abs_mul]
  refine mul_le_mul (((Real.norm_eq_abs _).symm.le.trans (le_max_left _ _)).trans (hu i))
    (hred (· = i) _ (fun a b ha hb => ha.trans hb.symm) (fun j hj => ?_) fun j hj => ?_)
    (abs_nonneg _) hB
  · rw [update_of_ne hj]; exact ⟨rfl, hu' j⟩
  · subst hj; rw [update_self]

/-- **A kernel is Lipschitz in the seam point off its singular point.** -/
theorem exists_kernelValue_lipschitz (hΦ : IsPolarKernel Φ ε z₀ L) (hε : 0 ≤ ε) {B c : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ K, 0 ≤ K ∧ ∀ (ρ : ℝ) (b : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin (n + 1)))
      (q : Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)), ρ ∈ Icc 0 ε → ‖v‖ ≤ 3 →
      (∀ i, ‖q i‖ ≤ B) → ∀ α α' : EuclideanSpace ℝ (Fin n), ‖α‖ ≤ 6 → ‖α'‖ ≤ 6 →
        c ≤ ‖seamDifference v α‖ → c ≤ ‖seamDifference v α'‖ →
        kernelPoint ρ b v α ∈ polarDomain ε z₀ → kernelPoint ρ b v α' ∈ polarDomain ε z₀ →
          |kernelValue Φ ρ b v α q| ≤ K ∧
            |kernelValue Φ ρ b v α q - kernelValue Φ ρ b v α' q| ≤ K * ‖α - α'‖ := by
  set U := 9 * B + (7 + ε) * B + 2 * B / c
  set D := ε + 2 / c
  set D' := B + 2 * B / c ^ 2
  refine ⟨L * U ^ n + L * (U ^ n * D + n * U ^ (n - 1) * D'), by
    have := hΦ.nonneg; positivity, ?_⟩
  intro ρ b v q hρ hv hq α α' hα hα' hcα hcα' hd hd'
  have hrel : ∀ i, ‖relativeVelocity (q i)‖ ≤ 2 * B := fun i => by
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_left _ _)).trans (hq i)) ((norm_seamInclusion _).le.trans
        ((le_max_right _ _).trans (hq i)))
  have h11 : ∀ i, ‖(q i).1.1‖ ≤ B := fun i =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hq i)
  have hsize : ∀ a, ‖a‖ ≤ 6 → c ≤ ‖seamDifference v a‖ →
      ∀ i, ‖kernelVelocity ρ v a (q i)‖ ≤ U := fun a ha hca i => by
    have hN : ‖seamDifference v a‖ ≤ 9 := (norm_sub_le _ _).trans (by
      rw [norm_seamInclusion]; linarith)
    have h2 : 0 ≤ 2 * B / c := by positivity
    refine max_le ?_ (max_le ?_ ?_)
    · simp only [kernelVelocity, norm_mul, norm_norm]
      calc ‖(q i).1.1‖ * ‖seamDifference v a‖ ≤ B * 9 := mul_le_mul (h11 i) hN (norm_nonneg _) hB
        _ ≤ U := by simp only [U]; nlinarith
    · refine norm_add₃_le.trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ.1]
      calc ‖(q i).1.2.1‖ + ‖(q i).1.1‖ * ‖a‖ + ρ * ‖(q i).2‖ ≤ B + B * 6 + ε * B :=
            add_le_add (add_le_add ((((le_max_left _ _).trans (le_max_right _ _)).trans
              (le_max_left _ _)).trans (hq i)) (mul_le_mul (h11 i) ha (norm_nonneg _) hB))
              (mul_le_mul hρ.2 ((le_max_right _ _).trans (hq i)) (norm_nonneg _) hε)
        _ ≤ U := by simp only [U]; linarith
    · simp only [kernelVelocity, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
      calc ‖seamDifference v a‖⁻¹ * ‖relativeVelocity (q i)‖ ≤ c⁻¹ * (2 * B) :=
            mul_le_mul (inv_anti₀ hc hca) (hrel i) (norm_nonneg _) (by positivity)
        _ = 2 * B / c := by ring
        _ ≤ U := by simp only [U]; nlinarith
  have hU : 0 ≤ U := by positivity
  have hfirst : |kernelValue Φ ρ b v α q| ≤ L * U ^ n :=
    ((Φ _).le_opNorm _).trans (mul_le_mul (hΦ.bound _ hd) ((Finset.prod_le_prod (g := fun _ => U)
      (fun i _ => norm_nonneg _) fun i _ => hsize α hα hcα i).trans_eq (by simp))
      (Finset.prod_nonneg fun i _ => norm_nonneg _) hΦ.nonneg)
  have hsub : ‖seamDifference v α - seamDifference v α'‖ = ‖α - α'‖ := by
    rw [seamDifference, seamDifference, sub_sub_sub_cancel_left, ← map_sub, norm_seamInclusion,
      norm_sub_rev]
  have hlen : ‖‖seamDifference v α‖ - ‖seamDifference v α'‖‖ ≤ ‖α - α'‖ :=
    hsub ▸ abs_norm_sub_norm_le _ _
  have hinv : ‖‖seamDifference v α‖⁻¹ - ‖seamDifference v α'‖⁻¹‖ ≤ ‖α - α'‖ / c ^ 2 := by
    have hp := hc.trans_le hcα
    have hp' := hc.trans_le hcα'
    rw [inv_sub_inv hp.ne' hp'.ne', norm_div, norm_mul, norm_norm, norm_norm, norm_sub_rev, sq]
    exact div_le_div₀ (norm_nonneg _) hlen (by positivity) (mul_le_mul hcα hcα' hc.le hp.le)
  have hpoint : ‖kernelPoint ρ b v α - kernelPoint ρ b v α'‖ ≤ D * ‖α - α'‖ := by
    have hD : 0 ≤ 2 / c := by positivity
    refine max_le ?_ (max_le ?_ ?_)
    · simp only [kernelPoint, Prod.fst_sub, ← mul_sub, norm_mul, Real.norm_of_nonneg hρ.1]
      exact mul_le_mul (hρ.2.trans (le_add_of_nonneg_right hD)) hlen (norm_nonneg _) (by positivity)
    · simp only [kernelPoint, Prod.snd_sub, Prod.fst_sub, add_sub_add_left_eq_sub, ← smul_sub,
        norm_smul, Real.norm_of_nonneg hρ.1]
      exact mul_le_mul_of_nonneg_right (hρ.2.trans (le_add_of_nonneg_right hD)) (norm_nonneg _)
    · simp only [kernelPoint, Prod.snd_sub]
      set x := seamDifference v α
      set y := seamDifference v α'
      have hp := hc.trans_le hcα
      have hp' := hc.trans_le hcα'
      rw [show ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), hsub,
        inv_sub_inv hp.ne' hp'.ne', norm_div, norm_mul, norm_norm, norm_norm,
        div_mul_eq_mul_div, mul_div_mul_right _ _ hp'.ne']
      calc ‖x‖⁻¹ * ‖α - α'‖ + ‖‖y‖ - ‖x‖‖ / ‖x‖ ≤ c⁻¹ * ‖α - α'‖ + ‖α - α'‖ / c :=
            add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ hc hcα) (norm_nonneg _))
              (div_le_div₀ (norm_nonneg _) (by rwa [norm_sub_rev]) hc hcα)
        _ ≤ D * ‖α - α'‖ := by
            simp only [D]
            ring_nf
            nlinarith [norm_nonneg (α - α'), mul_nonneg hε (norm_nonneg (α - α'))]
  have hvel : ‖(fun i => kernelVelocity ρ v α (q i)) - fun i => kernelVelocity ρ v α' (q i)‖ ≤
      D' * ‖α - α'‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hB' : B ≤ D' := le_add_of_nonneg_right (by positivity)
    refine max_le ?_ (max_le ?_ ?_)
    · simp only [Pi.sub_apply, kernelVelocity, Prod.fst_sub, ← mul_sub, norm_mul]
      exact mul_le_mul ((h11 i).trans hB') hlen (norm_nonneg _) (by positivity)
    · simp only [Pi.sub_apply, kernelVelocity, Prod.snd_sub, Prod.fst_sub, add_sub_add_right_eq_sub,
        add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
      exact mul_le_mul_of_nonneg_right ((h11 i).trans hB') (norm_nonneg _)
    · simp only [Pi.sub_apply, kernelVelocity, Prod.snd_sub, ← sub_smul, norm_smul]
      calc _ ≤ ‖α - α'‖ / c ^ 2 * (2 * B) :=
            mul_le_mul hinv (hrel i) (norm_nonneg _) (by positivity)
        _ = 2 * B / c ^ 2 * ‖α - α'‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (norm_nonneg _)
  have hL := hΦ.nonneg
  refine ⟨hfirst.trans (le_add_of_nonneg_right (by positivity)),
    (hΦ.abs_apply_sub_le hd hd' ((pi_norm_le_iff_of_nonneg hU).2 (hsize α hα hcα))
      ((pi_norm_le_iff_of_nonneg hU).2 (hsize α' hα' hcα'))).trans ?_⟩
  calc L * (U ^ n * ‖kernelPoint ρ b v α - kernelPoint ρ b v α'‖ + n * U ^ (n - 1) * _)
      ≤ L * (U ^ n * (D * ‖α - α'‖) + n * U ^ (n - 1) * (D' * ‖α - α'‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hpoint (by positivity))
          (mul_le_mul_of_nonneg_left hvel (by positivity))) hL
    _ = L * (U ^ n * D + n * U ^ (n - 1) * D') * ‖α - α'‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)

end QuantisationTheory.BVBFV.CrossPropagator

end
