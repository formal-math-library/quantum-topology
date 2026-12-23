import Canon.Lemmas.RefinedNotions.VertexOrders.CutTriangulation
import Canon.Lemmas.ThreeDIndex.NormalVector

/-!
# State integrals with coherent states

For a closed triangulation the weights of the tetrahedra are paired with coherent states, one for
each face, and integrated over these with a Gaussian weight.  The value is the state integral with
the kernels of `RefinedNotions.VertexOrders.stateKernel` at the faces.

## Main results

* `RefinedNotions.VertexOrders.stateSum_eq_integral`
-/

noncomputable section

open Complex MeasureTheory QuantumTeichmuller OrderedTriangulation QuantisationTheory.FiveTwo
open TuraevViro.GluedTetrahedra (pairIndex)
open scoped Real ComplexConjugate

namespace RefinedNotions.VertexOrders

variable {b : ℂ}

/-- The coherent state at a side of sign `ε`. -/
def signedState (ε : ℤˣ) (g : Fin 3 → ℝ) (x : ℝ) : ℂ :=
  if ε = 1 then coherentState g x else conj (coherentState g x)

/-- The weight of a tetrahedron of either sign times coherent states at its sides. -/
def signedIntegrand (b : ℂ) (ε : ℤˣ) (a c : ℝ) (g : Fin 4 → Fin 3 → ℝ) (y : Fin 3 → ℝ) : ℂ :=
  tetrahedralFactor b ε a c (sideValues y) *
    ∏ i : Fin 4, signedState ((-1) ^ (i : ℕ) * ε) (g i) (sideValues y i)

theorem signedIntegrand_eq (hb : IsParameter b) (ε : ℤˣ) (a c : ℝ) (g : Fin 4 → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) : signedIntegrand b ε a c g y =
      if ε = 1 then positiveWeight b a c (y 2 - y 1) (y 0) * sideStates g (sideValues y)
      else conj (positiveWeight b a c (y 2 - y 1) (y 0) * sideStates g (sideValues y)) := by
  have h1 : ((-1 : ℤˣ) = 1) = False := by simp
  rw [signedIntegrand, tetrahedralFactor_eq hb, Fin.prod_univ_four]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [signedState, sideStates, h1, sideValues, mul_assoc, pow_succ]

theorem orientedAmplitude_eq_integral (hb : IsParameter b) (ε : ℤˣ) (A G : Fin 4 → Fin 4 → ℝ) :
    orientedAmplitude b ε A G =
      ∫ y, signedIntegrand b ε (A 0 1) (A 1 2) (fun i => G i ∘ i.succAbove) y := by
  simp only [signedIntegrand_eq hb, orientedAmplitude, amplitude]
  split_ifs
  · rfl
  · exact integral_conj.symm

/-- The integrand of the pairing has an integral that is bounded uniformly in the states. -/
theorem exists_integral_norm_signedIntegrand_le (hb : IsParameter b) (ε : ℤˣ) {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hac : a + c < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ g : Fin 4 → Fin 3 → ℝ,
      Integrable (signedIntegrand b ε a c g) ∧ ∫ y, ‖signedIntegrand b ε a c g y‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_amplitude_le hb ha hc hac
  refine ⟨K * ∏ _i : Fin 3, ∫ t : ℝ, Real.exp (-(π * √3 / 2) * t ^ 2), by positivity, fun g => ?_⟩
  have h1 := integrable_amplitude hb ha hc hac g
  have h2 : ∀ y, ‖signedIntegrand b ε a c g y‖ =
      ‖positiveWeight b a c (y 2 - y 1) (y 0) * sideStates g (sideValues y)‖ := fun y => by
    rw [signedIntegrand_eq hb]
    split_ifs
    exacts [rfl, RCLike.norm_conj _]
  refine ⟨?_, ?_⟩
  · rw [funext (signedIntegrand_eq hb ε a c g)]
    split_ifs
    exacts [h1, conjCLE.toContinuousLinearMap.integrable_comp h1]
  · simp only [h2]
    refine (integral_mono h1.norm ((integrable_prod_exp _).const_mul K) (hK g)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
      (fun (i : Fin 3) (t : ℝ) => Real.exp (-(π * √3 / 2) *
        (t - (g (![0, 2, 3] i) 0 - g (![0, 2, 3] i) 1)) ^ 2))]
    congr 1
    exact Finset.prod_congr rfl fun i _ =>
      integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(π * √3 / 2) * t ^ 2)) _

theorem continuous_signedIntegrand (hb : IsParameter b) (ε : ℤˣ) {a c : ℝ} (ha : 0 < a)
    (ha1 : a < 1) : Continuous fun p : (Fin 4 → Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      signedIntegrand b ε a c p.1 p.2 := by
  have h1 : Continuous fun p : (Fin 4 → Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      positiveWeight b a c (p.2 2 - p.2 1) (p.2 0) :=
    (continuous_positiveWeight hb ha ha1).comp₂ (by fun_prop) (by fun_prop)
  have h2 : ∀ i, Continuous fun p : (Fin 4 → Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      coherentState (p.1 i) (sideValues p.2 i) := fun i =>
    continuous_coherentState.comp₂ ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp (continuous_sideValues.comp continuous_snd))
  have h3 := h1.mul (((h2 0).mul (continuous_conj.comp (h2 1))).mul
    ((h2 2).mul (continuous_conj.comp (h2 3))))
  simp only [signedIntegrand_eq hb]
  split_ifs
  exacts [h3, continuous_conj.comp h3]

variable {X Y : OrderedTriangulation} {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}

/-- The dihedral angles of a tetrahedron in units of `π`, as a function of the two ends of an
edge. -/
def edgeAngle (a : Fin 3 → ℝ) (i j : Fin 4) : ℝ :=
  a (pairIndex i j) / π

/-- The state integral of a closed triangulation with coherent states at its faces. -/
def stateSum (β : Y.Shape) (b : ℂ) (κ : ℝ) : ℂ :=
  ∫ g : Y.Face → Fin 3 → ℝ, Real.exp (-κ * ∑ f, ∑ j, g f j ^ 2) *
    ∏ t, orientedAmplitude b (Y.sign t) (edgeAngle (β.angle t))
      fun i => i.insertNth 0 (g (Y.face t i))

/-- The state integral with coherent states as one over the variables of separate tetrahedra. -/
theorem stateSum_eq_integral (hb : IsParameter b) (h : α.IsGluing β e)
    (hX : ∀ s, X.partner s = s) (hY : Y.IsClosed) {κ : ℝ} (hκ : 0 < κ) :
    let F := fun x : X.Face → ℝ => α.integrand b x * ∏ d : h.Seam,
      stateKernel κ (x (X.face d.1.1 d.1.2)) (x (X.face (h.mate d.1).1 (h.mate d.1).2))
    Integrable F X.constraintMeasure ∧ stateSum β b κ = ∫ x, F x ∂X.constraintMeasure := by
  intro F
  obtain ⟨-, P, hP, hμ, hPx⟩ := exists_constraintMeasure_eq_map hX
  have hα : ∀ t, 0 < α.angle t 0 / π ∧ 0 < α.angle t 2 / π ∧
      α.angle t 0 / π + α.angle t 2 / π < 1 := fun t => by
    have h1 := α.sum_angle t
    rw [Fin.sum_univ_three] at h1
    refine ⟨div_pos (α.angle_pos t 0) Real.pi_pos, div_pos (α.angle_pos t 2) Real.pi_pos, ?_⟩
    rw [← add_div, div_lt_one Real.pi_pos]
    linarith [α.angle_pos t 1]
  let D : (Y.Face → Fin 3 → ℝ) → (X.Tet → Fin 3 → ℝ) → ℂ := fun g y =>
    Real.exp (-κ * ∑ f, ∑ j, g f j ^ 2) * ∏ t, signedIntegrand b (X.sign t) (α.angle t 0 / π)
      (α.angle t 2 / π) (fun i => g (Y.face (e t) i)) (y t)
  have h1 : ∀ g, Real.exp (-κ * ∑ f, ∑ j, g f j ^ 2) * ∏ t, orientedAmplitude b (Y.sign t)
      (edgeAngle (β.angle t)) (fun i => i.insertNth 0 (g (Y.face t i))) = ∫ y, D g y := fun g => by
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod fun t => signedIntegrand b
      (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π) (fun i => g (Y.face (e t) i)), ← e.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [orientedAmplitude_eq_integral hb, (h.1 t).1, (h.1 t).2, edgeAngle, edgeAngle,
      show pairIndex 0 1 = 0 by decide, show pairIndex 1 2 = 2 by decide]
    simp only [Fin.insertNth_comp_succAbove]
  have h2 : Integrable (Function.uncurry D) (volume.prod volume) := by
    choose K hK0 hK using fun t => exists_integral_norm_signedIntegrand_le hb (X.sign t)
      (hα t).1 (hα t).2.1 (hα t).2.2
    have hc : Continuous (Function.uncurry D) := by
      refine (by fun_prop : Continuous fun p : (Y.Face → Fin 3 → ℝ) × (X.Tet → Fin 3 → ℝ) =>
        ((Real.exp (-κ * ∑ f, ∑ j, p.1 f j ^ 2) : ℝ) : ℂ)).mul
        (continuous_finsetProd _ fun t _ => ?_)
      exact (continuous_signedIntegrand hb (X.sign t) (c := α.angle t 2 / π) (hα t).1
        (by linarith [(hα t).2.1, (hα t).2.2])).comp₂
        (continuous_pi fun i => (continuous_apply _).comp continuous_fst)
        ((continuous_apply t).comp continuous_snd)
    refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨.of_forall fun g =>
      (Integrable.fintype_prod (f := fun t => signedIntegrand b (X.sign t) (α.angle t 0 / π)
        (α.angle t 2 / π) fun i => g (Y.face (e t) i)) fun t => (hK t _).1).const_mul
          ((Real.exp (-κ * ∑ f, ∑ j, g f j ^ 2) : ℝ) : ℂ), ?_⟩
    have hG : Integrable fun g : Y.Face → Fin 3 → ℝ => Real.exp (-κ * ∑ f, ∑ j, g f j ^ 2) := by
      simp only [Finset.mul_sum, Real.exp_sum]
      exact Integrable.fintype_prod (f := fun (_ : Y.Face) (v : Fin 3 → ℝ) =>
        ∏ j, Real.exp (-κ * v j ^ 2)) fun _ => Integrable.fintype_prod
          (f := fun (_ : Fin 3) (t : ℝ) => Real.exp (-κ * t ^ 2)) fun _ =>
            integrable_exp_neg_mul_sq hκ
    refine (hG.mul_const (∏ t, K t)).mono' hc.aestronglyMeasurable.norm.integral_prod_right'
      (.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry, D, norm_mul, norm_prod, norm_real, Real.norm_eq_abs, Real.abs_exp]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod fun t y => ‖signedIntegrand b
      (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π) (fun i => g (Y.face (e t) i)) y‖]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun t _ => integral_nonneg fun _ =>
      norm_nonneg _) fun t _ => (hK t _).2) (Real.exp_pos _).le
  have h3 : ∀ y, ∫ g, D g y = F (P y) := fun y => by
    let H : h.Seam → (Fin 3 → ℝ) → ℂ := fun d v => Real.exp (-κ * ∑ j, v j ^ 2) *
      (coherentState v (P y (X.face d.1.1 d.1.2)) *
        conj (coherentState v (P y (X.face (h.mate d.1).1 (h.mate d.1).2))))
    have h4 : ∀ g, D g y = α.integrand b (P y) *
        ∏ f, H ((seamFace h hX hY).symm f) (g f) := fun g => by
      have e1 : ∏ t, signedIntegrand b (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
          (fun i => g (Y.face (e t) i)) (y t) = α.integrand b (P y) * ∏ s : X.Tet × Fin 4,
            signedState (X.sideSign s) (g (Y.face (e s.1) s.2)) (P y (X.face s.1 s.2)) := by
        simp only [signedIntegrand, Finset.prod_mul_distrib, Shape.integrand, hPx,
          Fintype.prod_prod_type]
        rfl
      have e2 : ∀ d : h.Seam, Y.face (e (h.mate d.1).1) (h.mate d.1).2 =
          Y.face (e d.1.1) d.1.2 := fun d => by
        have := face_partner (X := Y) (e d.1.1, d.1.2)
        rwa [← h.e_mate] at this
      change ((Real.exp _ : ℝ) : ℂ) * _ = _
      rw [e1, mul_left_comm, Finset.mul_sum, Real.exp_sum, ofReal_prod,
        ← (seamFace h hX hY).prod_comp, ← (seamFace h hX hY).prod_comp,
        ← (seamSides h hX hY).prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [Equiv.symm_apply_apply]
      change _ * (signedState (X.sideSign d.1) _ _ * signedState (X.sideSign (h.mate d.1))
        (g (Y.face (e (h.mate d.1).1) (h.mate d.1).2)) _) = _
      rw [e2, h.sideSign_mate d.2.2.2, d.2.2.1, signedState, if_pos rfl, signedState,
        if_neg (by decide)]
      rfl
    simp only [h4]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
      fun f => H ((seamFace h hX hY).symm f), (seamFace h hX hY).symm.prod_comp fun d => ∫ v, H d v]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hμ, hP.integrable_map_iff]
    exact h2.integral_prod_right.congr (.of_forall h3)
  · rw [stateSum, hμ, hP.integral_map]
    simp only [h1, ← h3]
    exact integral_integral_swap h2

end RefinedNotions.VertexOrders

end
