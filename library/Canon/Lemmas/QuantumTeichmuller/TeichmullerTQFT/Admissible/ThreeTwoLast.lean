/-
The damped integrals of a 3-2 move along the edge from the fourth to the fifth point.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.DampedPhase
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.SliceGaussian
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.Edges
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo

/-!
# The 3-2 move along the edge `34`

On the side of three tetrahedra the free variable of the inner faces enters by a phase only, whose
frequency is the form that the side of two tetrahedra has more.  So the integral over it, damped by
a Gaussian, tends to the delta function of this form.

## Main results

* `QuantumTeichmuller.ThreeTwoData.tendsto_integral_integrand_last`
-/

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped Real SchwartzMap

namespace QuantumTeichmuller

open OrderedTriangulation

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace}

/-- The weight depends on `x₀` by a phase. -/
theorem extWeight_eq_mul_exp (b : ℂ) (Q : ℝ) (ε : ℤˣ) (a₁ a₃ u x₀ x₁ : ℝ) :
    extWeight b Q ε a₁ a₃ u x₁ = extWeight b Q ε a₁ a₃ u x₀ *
      exp (2 * π * I * (((ε : ℤ) : ℝ) * u * (x₁ - x₀) : ℝ)) := by
  have h : ∀ x₀ x₁ : ℝ, posWeight b Q a₁ a₃ u x₁ = posWeight b Q a₁ a₃ u x₀ *
      exp (2 * π * I * (u * (x₁ - x₀) : ℝ)) := fun x₀ x₁ => by
    rw [posWeight, posWeight, div_mul_eq_mul_div, ← exp_add]
    congr 2
    push_cast
    ring
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [extWeight, extWeight, if_pos rfl, if_pos rfl, h x₀ x₁]
    simp
  · rw [extWeight, extWeight, if_neg (by decide), if_neg (by decide), conj_ofReal, conj_ofReal,
      conj_ofReal, h x₀ x₁, map_mul, ← exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, map_ofNat, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]
    congr 2
    push_cast
    ring

namespace ThreeTwoData

variable (D : ThreeTwoData X Y B)

/-- The local five-term identity with constant `c` and the variable of the inner face of the two
tetrahedra free. -/
def IsDualFiveTerm (α : X.Shape) (β : Y.Shape) (b c : ℂ) : Prop :=
  ∀ (Z : Fin 5 → Fin 5 → ℝ) (Z' : ℝ → Fin 5 → Fin 5 → ℝ),
    (∀ i j, Z i j = Z j i) → (∀ t i j, Z' t i j = Z' t j i) →
    (∀ t, ∀ r ∈ [D.a, D.a', D.a''], ∀ s ∈ [D.p, D.q], Z' t r s = Z r s) →
    (∀ t, Z' t D.p D.q = t) → (∀ r ∈ [D.a, D.a', D.a''], fiveForm r Z = 0) →
    (∀ t, ∀ r ∈ [D.p, D.q], fiveForm r (Z' t) = 0) →
    D.weightThree α b ⟨D.a, D.mem_a⟩ Z * D.weightThree α b ⟨D.a', D.mem_a'⟩ Z *
        D.weightThree α b ⟨D.a'', D.mem_a''⟩ Z =
      c * ∫ t, D.weightTwo β b ⟨D.p, Or.inl rfl⟩ (Z' t) * D.weightTwo β b ⟨D.q, Or.inr rfl⟩ (Z' t)

/-- The values of the faces of `Y` with given outer and inner ones. -/
def liftTwo : ((D.Outer → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] Y.Face → ℝ :=
  (blockEquiv D.faceSplit₂).toLinearMap ∘ₗ
    (LinearMap.inl ℝ (D.Outer → ℝ) (Fin 0 → ℝ)).prodMap LinearMap.id

theorem liftTwo_outer (o : D.Outer → ℝ) (z : Fin 1 → ℝ) (k : D.Outer) :
    D.liftTwo (o, z) (D.outerTwo k) = o k :=
  blockEquiv_apply D.faceSplit₂ o 0 z (.inl (.inl k))

theorem liftTwo_inner (o : D.Outer → ℝ) (z : Fin 1 → ℝ) :
    D.valueTwo (D.liftTwo (o, z)) D.q D.p = z 0 := by
  rw [D.valueTwo_of_mem _ (Or.inr rfl)]
  exact blockEquiv_apply D.faceSplit₂ o 0 z (.inr 0)

theorem liftTwo_surjective : Function.Surjective D.liftTwo := fun y => by
  obtain ⟨⟨⟨o, t⟩, z⟩, rfl⟩ := (blockEquiv D.faceSplit₂).surjective y
  exact ⟨(o, z), by rw [Subsingleton.elim t 0]; rfl⟩

theorem agree_liftTwo (o : D.Outer → ℝ) (z : Fin 1 → ℝ) {x : X.Face → ℝ}
    (hx : ∀ k : D.Outer, x k.1 = o k) : D.Agree x (D.liftTwo (o, z)) :=
  D.agree_block o z hx

/-- At the edge `34` the forms of the two tetrahedra do not contain their inner face. -/
theorem faceForms_liftTwo (h34 : D.p = 3 ∧ D.q = 4) (o : D.Outer → ℝ) (z : Fin 1 → ℝ) :
    Y.faceForms (D.liftTwo (o, z)) = Y.faceForms (D.liftTwo (o, 0)) := by
  have h1 := D.agree_liftTwo o z (D.outerLift_apply o)
  have h2 := D.agree_liftTwo o 0 (D.outerLift_apply o)
  funext t
  obtain ⟨t, rfl⟩ := D.v.surjective t
  rcases t with ⟨r, hr⟩ | k
  · have hs : ∀ r : Fin 5, r = 3 ∨ r = 4 → ∀ k : Fin 4, k ≠ 3 →
        r.succAbove k ≠ 3 ∧ r.succAbove k ≠ 4 := by decide
    have hs := hs r (by rwa [h34.1, h34.2] at hr)
    rw [← h34.1, ← h34.2] at hs
    have key : ∀ k : Fin 4, k ≠ 3 → D.valueTwo (D.liftTwo (o, z)) r (r.succAbove k) =
        D.valueTwo (D.liftTwo (o, 0)) r (r.succAbove k) := fun k hk => by
      rw [D.valueTwo_symm, ← h1.value D (hs k hk) hr, h2.value D (hs k hk) hr, D.valueTwo_symm]
    rw [D.faceForms_two _ hr, D.faceForms_two _ hr, fiveForm, fiveForm, key 0 (by decide),
      key 1 (by decide), key 2 (by decide)]
  · rw [D.faceForms_rest h1, D.faceForms_rest h2]

/-- The forms of `Y` as forms of the outer faces. -/
def lastForms : (D.Outer → ℝ) →ₗ[ℝ] Y.Tet → ℝ :=
  Y.faceForms ∘ₗ D.liftTwo ∘ₗ LinearMap.inl ℝ _ _

theorem lastForms_surjective (h34 : D.p = 3 ∧ D.q = 4) (hY : Function.Surjective Y.faceForms) :
    Function.Surjective D.lastForms := fun w => by
  obtain ⟨y, rfl⟩ := hY w
  obtain ⟨⟨o, z⟩, rfl⟩ := D.liftTwo_surjective y
  exact ⟨o, (D.faceForms_liftTwo h34 o z).symm⟩

theorem measurePreserving_liftTwo :
    MeasurePreserving D.liftTwo (volume.prod volume) volume := by
  have hd : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
    rw [volume_pi, Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) 0]
  have h1 : MeasurePreserving (fun o : D.Outer → ℝ => (o, (0 : Fin 0 → ℝ))) volume
      (volume.prod volume) :=
    ⟨measurable_id'.prodMk measurable_const, by rw [hd, Measure.prod_dirac]⟩
  exact (measurePreserving_blockEquiv D.faceSplit₂).comp (h1.prod (MeasurePreserving.id volume))

/-- The constraint measure of the side of two tetrahedra. -/
theorem constraintMeasure_eq_map_liftTwo (h34 : D.p = 3 ∧ D.q = 4)
    (hY : Function.Surjective Y.faceForms) {μ : Measure (D.Outer → ℝ)}
    (hμ : IsSliceMeasure D.lastForms μ) :
    Y.constraintMeasure = (μ.prod volume).map D.liftTwo := by
  have := hμ.sfinite
  refine IsSliceMeasure.eq_constraintMeasure hY ?_
  obtain ⟨s, hs⟩ := D.lastForms.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (D.lastForms_surjective h34 hY))
  have hl : Measurable D.liftTwo := D.liftTwo.continuous_of_finiteDimensional.measurable
  refine IsSliceMeasure.of_section ((ae_map_iff hl.aemeasurable (measurableSet_eq_fun
    Y.faceForms.continuous_of_finiteDimensional.measurable measurable_const)).2 ?_)
    (s := D.liftTwo ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ s) hs ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.ae_eq_zero] with p hp
    exact (D.faceForms_liftTwo h34 p.1 p.2).trans hp
  · have h1 : MeasurePreserving (Prod.map D.liftTwo id)
        ((μ.prod volume).prod (volume : Measure (Y.Tet → ℝ)))
        (((μ.prod volume).map D.liftTwo).prod volume) :=
      MeasurePreserving.prod ⟨hl, rfl⟩ (MeasurePreserving.id volume)
    have h2 : MeasurePreserving
        (fun q : ((D.Outer → ℝ) × (Fin 1 → ℝ)) × (Y.Tet → ℝ) => ((q.1.1, q.2), q.1.2))
        ((μ.prod volume).prod volume) ((μ.prod volume).prod volume) :=
      (((measurePreserving_prodAssoc μ (volume : Measure (Y.Tet → ℝ))
        (volume : Measure (Fin 1 → ℝ))).symm MeasurableEquiv.prodAssoc).comp
          ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap)).comp
        (measurePreserving_prodAssoc μ (volume : Measure (Fin 1 → ℝ))
          (volume : Measure (Y.Tet → ℝ)))
    have h3 := D.measurePreserving_liftTwo.comp
      (((hμ.measurePreserving s hs).prod (MeasurePreserving.id volume)).comp h2)
    have hm : Measurable fun p : (Y.Face → ℝ) × (Y.Tet → ℝ) =>
        p.1 + (D.liftTwo ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ s) p.2 :=
      measurable_fst.add ((LinearMap.continuous_of_finiteDimensional _).measurable.comp
        measurable_snd)
    refine ⟨hm, ?_⟩
    rw [← h1.map_eq, Measure.map_map hm h1.measurable, ← h3.map_eq]
    congr 1
    funext p
    obtain ⟨⟨o, z⟩, w⟩ := p
    change D.liftTwo (o, z) + D.liftTwo (s w, 0) = D.liftTwo (o + s w, z)
    rw [← map_add, Prod.mk_add_mk, add_zero]

/-- At the edge `34` the common forms are those of `Y` but one. -/
theorem sharedForms_eq_lastForms (h34 : D.p = 3 ∧ D.q = 4) (o : D.Outer → ℝ) (k : D.Rest ⊕ Unit) :
    D.sharedForms o k = D.lastForms o (D.rowSplit₂ (.inl k)) := by
  have h := D.agree_liftTwo o 0 (D.outerLift_apply o)
  rcases k with k | ⟨⟩
  · exact (D.sharedForms_inl o k).trans (D.faceForms_rest h k).symm
  · rw [D.sharedForms_inr, h.outerForm_eq, ← D.faceForms_two _ (Or.inl rfl),
      ← D.faceForms_two _ (Or.inr rfl)]
    change _ = Y.faceForms (D.liftTwo (o, 0)) (D.v (.inl ⟨D.p, Or.inl rfl⟩))
    have h3 : fiveSign D.p = -1 := by rw [h34.1]; decide
    have h4 : fiveSign D.q = 0 := by rw [h34.2]; decide
    rw [h3, h4]
    push_cast
    ring

/-- The three tetrahedra around the edge `34`. -/
theorem three_eq (h34 : D.p = 3 ∧ D.q = 4) : D.a = 0 ∧ D.a' = 1 ∧ D.a'' = 2 := by
  have key : ∀ a a' a'' : Fin 5, a < a' → a' < a'' →
      (∀ r : Fin 5, (r ≠ 3 ∧ r ≠ 4) ↔ (r = a ∨ r = a' ∨ r = a'')) → a = 0 ∧ a' = 1 ∧ a'' = 2 := by
    decide +kernel
  exact key _ _ _ D.a_lt D.a'_lt fun r => by rw [← D.mem_iff r, h34.1, h34.2]

/-- At the edge `34` the integrand depends on the inner face by a phase. -/
theorem integrand_eq_mul_exp (h34 : D.p = 3 ∧ D.q = 4) {b : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape) {σ : ℤˣ}
    (hσ : ∀ r, X.sign (D.u (.inl r)) = -σ * (-1) ^ (r.1 : ℕ)) {o : D.Outer → ℝ}
    (ho : D.sharedForms o = 0) {x x₀ : X.Face → ℝ} (hx : ∀ k : D.Outer, x k.1 = o k)
    (hx₀ : ∀ k : D.Outer, x₀ k.1 = o k) (hf : X.faceForms x = 0) (hf₀ : X.faceForms x₀ = 0) :
    α.integrand b x = α.integrand b x₀ * exp (2 * π * I * (-((σ : ℤ) : ℝ) *
      (D.valueThree x D.a' D.a'' - D.valueThree x₀ D.a' D.a'') *
        D.lastForms o (D.v (.inl ⟨D.q, Or.inr rfl⟩)) : ℝ)) := by
  obtain ⟨ea, ea', ea''⟩ := D.three_eq h34
  have hag := D.agree_liftTwo o 0 hx
  have hag₀ := D.agree_liftTwo o 0 hx₀
  have hm : ∀ r : Fin 5, r ≠ 3 → r ≠ 4 → r ≠ D.p ∧ r ≠ D.q := fun r h h' => by
    rw [h34.1, h34.2]
    exact ⟨h, h'⟩
  have hp : (3 : Fin 5) = D.p ∨ (3 : Fin 5) = D.q := Or.inl h34.1.symm
  have hq : (4 : Fin 5) = D.p ∨ (4 : Fin 5) = D.q := Or.inr h34.2.symm
  set V := D.valueThree x with hV
  set V₀ := D.valueThree x₀ with hV₀
  have e3 : ∀ r, r ≠ 3 → r ≠ 4 → V r 3 = V₀ r 3 := fun r h h' => by
    rw [hV, hV₀, hag.value D (hm r h h') hp, hag₀.value D (hm r h h') hp]
  have e4 : ∀ r, r ≠ 3 → r ≠ 4 → V r 4 = V₀ r 4 := fun r h h' => by
    rw [hV, hV₀, hag.value D (hm r h h') hq, hag₀.value D (hm r h h') hq]
  have f : ∀ r, r ≠ 3 → r ≠ 4 → fiveForm r V = 0 := fun r h h' => by
    rw [← D.faceForms_three x (hm r h h'), hf]
    rfl
  have f₀ : ∀ r, r ≠ 3 → r ≠ 4 → fiveForm r V₀ = 0 := fun r h h' => by
    rw [← D.faceForms_three x₀ (hm r h h'), hf₀]
    rfl
  have w : ∀ (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}), D.weightThree α b r V =
      D.weightThree α b r V₀ * exp (2 * π * I * (((X.sign (D.u (.inl r)) : ℤ) : ℝ) *
        (V₀ r.1 4 - V₀ r.1 3) * (V r.1 (r.1.succAbove 0) - V₀ r.1 (r.1.succAbove 0)) : ℝ)) := by
    intro r
    have h3 : r.1 ≠ 3 := fun h => r.2.1 (h.trans h34.1.symm)
    have h4 : r.1 ≠ 4 := fun h => r.2.2 (h.trans h34.2.symm)
    have h23 : ∀ r : Fin 5, r ≠ 3 → r ≠ 4 → r.succAbove 2 = 3 ∧ r.succAbove 3 = 4 := by decide
    rw [weightThree, weightThree, tetrahedralFactor_eq_extWeight hQ hb,
      tetrahedralFactor_eq_extWeight hQ hb, (h23 r.1 h3 h4).1, (h23 r.1 h3 h4).2, e3 _ h3 h4,
      e4 _ h3 h4]
    exact extWeight_eq_mul_exp b Q _ _ _ _ _ _
  -- the forms of the two tetrahedra in terms of the outer values
  have g : ∀ (r : {r : Fin 5 // r = D.p ∨ r = D.q}), D.lastForms o (D.v (.inl r)) =
      V₀ 0 r - V₀ 1 r + V₀ 2 r := fun r => by
    have hs : ∀ r : Fin 5, r = 3 ∨ r = 4 →
        r.succAbove 0 = 0 ∧ r.succAbove 1 = 1 ∧ r.succAbove 2 = 2 := by decide
    obtain ⟨s0, s1, s2⟩ := hs r.1 (r.2.imp (·.trans h34.1) (·.trans h34.2))
    refine (D.faceForms_two (D.liftTwo (o, 0)) r.2).trans ?_
    rw [fiveForm, s0, s1, s2, hV₀, hag₀.value D (hm 0 (by decide) (by decide)) r.2,
      hag₀.value D (hm 1 (by decide) (by decide)) r.2,
      hag₀.value D (hm 2 (by decide) (by decide)) r.2, D.valueTwo_symm _ r.1 0,
      D.valueTwo_symm _ r.1 1, D.valueTwo_symm _ r.1 2]
  have g3 : V₀ 0 3 - V₀ 1 3 + V₀ 2 3 = 0 := by
    have h1 := D.sharedForms_eq_lastForms h34 o (.inr ())
    rw [ho] at h1
    have h2 := g ⟨D.p, Or.inl rfl⟩
    rw [← h34.1, ← h2]
    exact h1.symm
  have sym : ∀ r s, V r s = V s r := D.valueThree_symm x
  have sym₀ : ∀ r s, V₀ r s = V₀ s r := D.valueThree_symm x₀
  have f0 := f 0 (by decide) (by decide)
  have f1 := f 1 (by decide) (by decide)
  have f2 := f 2 (by decide) (by decide)
  have k0 := f₀ 0 (by decide) (by decide)
  have k1 := f₀ 1 (by decide) (by decide)
  have k2 := f₀ 2 (by decide) (by decide)
  simp only [fiveForm, succAbove_five] at f0 f1 f2 k0 k1 k2
  rw [e3 _ (by decide) (by decide)] at f0 f1 f2
  have hE : ((X.sign (D.u (.inl ⟨D.a, D.mem_a⟩)) : ℤ) : ℝ) * (V₀ D.a 4 - V₀ D.a 3) *
        (V D.a (D.a.succAbove 0) - V₀ D.a (D.a.succAbove 0)) +
      ((X.sign (D.u (.inl ⟨D.a', D.mem_a'⟩)) : ℤ) : ℝ) * (V₀ D.a' 4 - V₀ D.a' 3) *
        (V D.a' (D.a'.succAbove 0) - V₀ D.a' (D.a'.succAbove 0)) +
      ((X.sign (D.u (.inl ⟨D.a'', D.mem_a''⟩)) : ℤ) : ℝ) * (V₀ D.a'' 4 - V₀ D.a'' 3) *
        (V D.a'' (D.a''.succAbove 0) - V₀ D.a'' (D.a''.succAbove 0)) =
      -((σ : ℤ) : ℝ) * (V D.a' D.a'' - V₀ D.a' D.a'') *
        D.lastForms o (D.v (.inl ⟨D.q, Or.inr rfl⟩)) := by
    rw [hσ, hσ, hσ, g]
    simp only [ea, ea', ea'', h34.2, succAbove_five]
    have d0 : V 0 1 - V₀ 0 1 = V 1 2 - V₀ 1 2 := by linarith [sym 0 1, sym₀ 0 1]
    have d1 : V 1 0 - V₀ 1 0 = V 1 2 - V₀ 1 2 := by linarith
    have d2 : V 2 0 - V₀ 2 0 = V 1 2 - V₀ 1 2 := by linarith [sym 2 0, sym₀ 2 0]
    rw [d0, d1, d2]
    have c0 : ((0 : Fin 5) : ℕ) = 0 := rfl
    have c1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have c2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    rw [c0, c1, c2]
    push_cast
    linear_combination (((σ : ℤ) : ℝ) * (V 1 2 - V₀ 1 2)) * g3
  have hE' := congrArg (fun r : ℝ => exp (2 * π * I * (r : ℂ))) hE
  simp only [ofReal_add, mul_add, exp_add] at hE'
  rw [D.integrand_three, D.integrand_three, D.weightRest_congr α b hag hag₀, ← hV, ← hV₀, w, w, w,
    ← hE']
  ring

/-- The two tetrahedra integrated over their common face, where the forms of `Y` vanish. -/
theorem integral_two_last (h34 : D.p = 3 ∧ D.q = 4) {α : X.Shape} {β : Y.Shape} {b c : ℂ}
    (hang : ∀ o, β.angle (D.v (.inr o)) = α.angle (D.u (.inr o)))
    (hdual : D.IsDualFiveTerm α β b c) {o : D.Outer → ℝ} (ho : D.lastForms o = 0)
    {x : X.Face → ℝ} (hx : ∀ k : D.Outer, x k.1 = o k) (hf : X.faceForms x = 0) :
    α.integrand b x = c * ∫ z : Fin 1 → ℝ, β.integrand b (D.liftTwo (o, z)) := by
  have hag : ∀ z, D.Agree x (D.liftTwo (o, z)) := fun z => D.agree_liftTwo o z hx
  set e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have key := hdual (D.value x (D.liftTwo (o, 0))) (fun t => D.value x (D.liftTwo (o, e t)))
    ((hag 0).value_symm D) (fun t => (hag (e t)).value_symm D) ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ (congrArg (c * ·)
      ((volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp' fun z =>
        β.integrand b (D.liftTwo (o, z))))
    have e3 : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, D.weightThree α b r (D.valueThree x) =
        D.weightThree α b r (D.value x (D.liftTwo (o, 0))) := fun r => by
      simp only [weightThree, ThreeTwoData.value, if_pos r.2]
    have e2 : ∀ t (r : {r : Fin 5 // r = D.p ∨ r = D.q}),
        D.weightTwo β b r (D.valueTwo (D.liftTwo (o, e t))) =
          D.weightTwo β b r (D.value x (D.liftTwo (o, e t))) := fun t r => by
      simp only [weightTwo, ThreeTwoData.value,
        if_neg (show ¬(r.1 ≠ D.p ∧ r.1 ≠ D.q) by have := r.2; tauto)]
    simp only [D.integrand_three, D.integrand_two hang b (hag _), e3, key]
    rw [integral_mul_const, mul_assoc]
    congr 2
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [← e2]; rfl)
  · intro t r hr s hs
    have hr' : r ≠ D.p ∧ r ≠ D.q := (D.mem_iff r).2 (by simpa using hr)
    simp only [ThreeTwoData.value, if_pos hr']
  · intro t
    simp only [ThreeTwoData.value, if_neg (show ¬(D.p ≠ D.p ∧ D.p ≠ D.q) by tauto)]
    rw [D.valueTwo_symm, D.liftTwo_inner]
    rfl
  · intro r hr
    have hr' : r ≠ D.p ∧ r ≠ D.q := (D.mem_iff r).2 (by simpa using hr)
    rw [D.fiveForm_value_three _ _ hr', ← D.faceForms_three _ hr', hf]
    rfl
  · intro t r hr
    have hr' : r = D.p ∨ r = D.q := by simpa using hr
    rw [D.fiveForm_value_two _ _ hr', ← D.faceForms_two _ hr', D.faceForms_liftTwo h34]
    exact congrFun ho _

/-- **The 3-2 move along the edge `34`**, for weights times a function of the outer faces that is
bounded by a Gaussian. -/
theorem tendsto_integral_integrand_last (h34 : D.p = 3 ∧ D.q = 4) {b c : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) {α : X.Shape} {β : Y.Shape} {σ : ℤˣ}
    (hσ : ∀ r, X.sign (D.u (.inl r)) = -σ * (-1) ^ (r.1 : ℕ))
    (hang : ∀ o, β.angle (D.v (.inr o)) = α.angle (D.u (.inr o)))
    (hdual : D.IsDualFiveTerm α β b c) (hX : Function.Surjective X.faceForms)
    (hY : Function.Surjective Y.faceForms) {G : (D.Outer → ℝ) → ℂ} (hG : Continuous G) {C δ : ℝ}
    (hδ : 0 < δ) (hGδ : ∀ o, ‖G o‖ ≤ C * Real.exp (-δ * ∑ k, o k ^ 2))
    (hβ : Integrable (fun y => β.integrand b y * G fun o => y (D.outerTwo o))
      Y.constraintMeasure) :
    Tendsto (fun η : ℝ => ∫ x, α.integrand b x * G (fun o => x o.1) *
        Real.exp (-η * D.valueThree x D.a' D.a'' ^ 2) ∂X.constraintMeasure) (𝓝[>] 0)
      (𝓝 (c * ∫ y, β.integrand b y * G (fun o => y (D.outerTwo o)) ∂Y.constraintMeasure)) := by
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure (D.lastForms_surjective h34 hY)
  obtain ⟨v, hv, hv1, hμ'⟩ := hμ.exists_forget (D.lastForms_surjective h34 hY) D.rowSplit₂
    (D.sharedForms_eq_lastForms h34)
  have := hμ.sfinite
  have := hμ'.sfinite
  obtain ⟨j, j1, j2, j3, jμ⟩ := D.exists_sliceThree hX hμ'
  have hj : Continuous j := j.continuous_of_finiteDimensional
  obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hb
  set K : (D.Outer → ℝ) → ℂ := fun o => α.integrand b (j (o, 0)) * G o with hK
  have hKc : Continuous K := ((α.continuous_integrand hQ hb).comp
    (hj.comp (continuous_id.prodMk continuous_const))).mul hG
  have hKb : ∀ o, ‖K o‖ ≤ M * C * Real.exp (-δ * ∑ k, o k ^ 2) := fun o => by
    rw [hK, norm_mul, mul_assoc]
    exact mul_le_mul (hM _) (hGδ o) (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
  have hq : Measurable fun p : (D.Outer → ℝ) × ℝ => p.1 + p.2 • v := by fun_prop
  have hKμ' := ((hμ'.integrable_exp_neg (D.sharedForms_surjective hX) hδ).const_mul (M * C)).mono'
    hKc.aestronglyMeasurable (Eventually.of_forall hKb)
  have hKp : Integrable (fun p : (D.Outer → ℝ) × ℝ => K (p.1 + p.2 • v)) (μ.prod volume) :=
    (integrable_map_measure hKc.aestronglyMeasurable hq.aemeasurable).1 hKμ'
  set H : ℝ → ℂ := fun s => ∫ o, K (o + s • v) ∂μ with hH
  have hHi : Integrable H volume := hKp.integral_prod_right
  have hMC : 0 ≤ M * C := mul_nonneg ((norm_nonneg _).trans (hM 0))
    ((norm_nonneg _).trans ((hGδ 0).trans_eq (by simp)))
  have hHc : ContinuousAt H 0 := by
    refine continuousAt_of_dominated (bound := fun o => M * C * (Real.exp (δ * ∑ k, v k ^ 2) *
        Real.exp (-(δ / 2) * ∑ k, o k ^ 2)))
      (Eventually.of_forall fun s => (hKc.comp (by fun_prop)).aestronglyMeasurable) ?_
      (((hμ.integrable_exp_neg (D.lastForms_surjective h34 hY) (half_pos hδ)).const_mul _).const_mul
        _) (Eventually.of_forall fun o => (hKc.comp (by fun_prop)).continuousAt)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with s hs
    refine Eventually.of_forall fun o => (hKb _).trans (mul_le_mul_of_nonneg_left ?_ hMC)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hs1 : s ^ 2 ≤ 1 := by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hs
      exact (sq_le_one_iff_abs_le_one s).2 hs
    have h1 : ∑ k, o k ^ 2 ≤ 2 * ∑ k, (o + s • v) k ^ 2 + 2 * ∑ k, v k ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (o k + 2 * (s * v k)), mul_le_mul_of_nonneg_right hs1 (sq_nonneg (v k))]
    nlinarith
  have hY' : c * ∫ y, β.integrand b y * G (fun o => y (D.outerTwo o)) ∂Y.constraintMeasure =
      H 0 := by
    have hl : AEMeasurable D.liftTwo (μ.prod volume) :=
      D.liftTwo.continuous_of_finiteDimensional.measurable.aemeasurable
    rw [D.constraintMeasure_eq_map_liftTwo h34 hY hμ] at hβ ⊢
    have hβ' : Integrable (fun p => β.integrand b (D.liftTwo p) *
        G fun o => D.liftTwo p (D.outerTwo o)) (μ.prod volume) :=
      (integrable_map_measure hβ.aestronglyMeasurable hl).1 hβ
    rw [integral_map hl hβ.aestronglyMeasurable, integral_prod _ hβ', ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hμ.ae_eq_zero] with o ho
    have ho' : D.sharedForms o = 0 := funext fun k => by
      rw [D.sharedForms_eq_lastForms h34, ho]
      rfl
    simp only [D.liftTwo_outer, hK, zero_smul, add_zero]
    rw [integral_mul_const, ← mul_assoc, ← D.integral_two_last h34 hang hdual ho
      (fun k => j1 o 0 k) (j3 o 0 ho')]
  rw [hY']
  refine (tendsto_integral_gaussian_mul hHi hHc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη : 0 < η := hη
  set F : (D.Outer → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj (D.v (.inl ⟨D.q, Or.inr rfl⟩)) :
    (Y.Tet → ℝ) →ₗ[ℝ] ℝ) ∘ₗ D.lastForms with hF
  have hFc : Continuous F := F.continuous_of_finiteDimensional
  set g : ℝ → ℂ := fun s => ((√(π / η) * Real.exp (-π * (√(π / η) * s) ^ 2) : ℝ) : ℂ) with hg
  have hgc : Continuous g := by fun_prop
  have hgσ : ∀ s, g (-((σ : ℤ) : ℝ) * s) = g s := fun s => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hg]
  have hVc : Continuous fun x : X.Face → ℝ => D.valueThree x D.a' D.a'' := by
    simp only [D.valueThree_of_mem _ D.mem_a']
    fun_prop
  -- Fubini on the side of three tetrahedra
  have h1 : ∫ x, α.integrand b x * G (fun o => x o.1) *
        Real.exp (-η * D.valueThree x D.a' D.a'' ^ 2) ∂X.constraintMeasure =
      ∫ o, g (F o) * K o ∂((μ.prod volume).map fun p : (D.Outer → ℝ) × ℝ => p.1 + p.2 • v) := by
    set μ' := (μ.prod volume).map fun p : (D.Outer → ℝ) × ℝ => p.1 + p.2 • v
    have hm : Continuous fun x => α.integrand b x * G (fun o => x o.1) *
        (Real.exp (-η * D.valueThree x D.a' D.a'' ^ 2) : ℂ) :=
      ((α.continuous_integrand hQ hb).mul (hG.comp (by fun_prop))).mul (by fun_prop)
    set P : (D.Outer → ℝ) × (Fin 1 → ℝ) → ℂ := fun p => K p.1 *
      (exp (2 * π * I * (p.2 0 * (-((σ : ℤ) : ℝ) * F p.1) : ℝ)) * (Real.exp (-η * p.2 0 ^ 2) : ℂ))
      with hP
    have hPi : Integrable P (μ'.prod volume) := by
      have h1 := hKμ'.norm.mul_prod ((volume_preserving_funUnique (Fin 1) ℝ
        ).integrable_comp_of_integrable (integrable_exp_neg_mul_sq hη))
      refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun p => ?_)
      refine (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp
    rw [jμ, integral_map hj.measurable.aemeasurable hm.aestronglyMeasurable,
      integral_congr_ae (g := P) ?_, integral_prod _ hPi]
    · refine integral_congr_ae (Eventually.of_forall fun o => ?_)
      refine ((volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp'
        (fun z => P (o, z))).symm.trans ?_
      refine (integral_const_mul (K o) fun t : ℝ =>
        exp (2 * π * I * (t * (-((σ : ℤ) : ℝ) * F o) : ℝ)) * (Real.exp (-η * t ^ 2) : ℂ)).trans ?_
      rw [integral_phase_mul_gaussian hη, mul_comm]
      exact congrArg (· * K o) (hgσ _)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ'.ae_eq_zero] with p hp
      obtain ⟨o, z⟩ := p
      have h0 : (0 : Fin 1 → ℝ) 0 = 0 := rfl
      simp only [D.integrand_eq_mul_exp h34 hQ hb α hσ hp (j1 o z) (j1 o 0) (j3 o z hp)
        (j3 o 0 hp), j1, j2, h0, sub_zero, hP, hK, hF, LinearMap.comp_apply, LinearMap.proj_apply]
      push_cast
      ring_nf
  rw [h1, integral_map hq.aemeasurable (show AEStronglyMeasurable (fun o => g (F o) * K o) _ from
    ((hgc.comp hFc).mul hKc).aestronglyMeasurable)]
  have hi : Integrable (fun p : (D.Outer → ℝ) × ℝ => g p.2 * K (p.1 + p.2 • v)) (μ.prod volume) :=
    hKp.bdd_mul (c := √(π / η)) (hgc.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [hg, norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 Real.pi_pos.le) (sq_nonneg _))))
  rw [integral_congr_ae (g := fun p : (D.Outer → ℝ) × ℝ => g p.2 * K (p.1 + p.2 • v)) ?_,
    integral_prod_symm _ hi]
  · exact integral_congr_ae (Eventually.of_forall fun s => (integral_const_mul _ _).symm)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.ae_eq_zero] with p hp
    have hFv : F v = 1 := hv1
    have hFp : F p.1 = 0 := congrFun hp _
    simp only [map_add, map_smul, hFv, hFp, smul_eq_mul, mul_one, zero_add]

end ThreeTwoData

end QuantumTeichmuller

end
