/-
Twisted parallels of a tube are told apart by their linking numbers with the core.
-/
import Canon.Lemmas.Knot.LoopLinking
import Canon.Lemmas.Knot.MeridianLinking

/-!
# Twisted parallels and linking numbers

On the torus of radius `ρ` about a component of a link in Euclidean 3-space the curve that runs
once along the component and `k` times round it is the `k`-th twisted parallel.  Its linking
number with the component is that of the untwisted parallel plus `k` times that of the meridian,
which is not zero, so it determines `k`.

## Main results

* `LowDimensionalTopology.Tower.eq_of_loopLinking_twist_eq`: two twisted parallels of one radius with equal
  linking numbers have the same number of twists.

This file contains auxiliary lemmas only.
-/

open Set Function
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The circle of radius `r` round the component at the parameter `0`, as a loop in the
complement of the component. -/
private def tubeCircle (T : Knot.Tube L) (i : Fin n) {r : ℝ} (hr : 0 < r) :
    C(Circle, ↥(range (L i))ᶜ) where
  toFun z := ⟨T i (0, r • (z : ℂ)),
    T.apply_mem_compl_range i 0 (smul_ne_zero hr.ne' z.coe_ne_zero)⟩
  continuous_toFun := ((T.continuous i).comp
    (continuous_const.prodMk (continuous_subtype_val.const_smul r))).subtype_mk _

/-- Circles of all radii round one point of a component are freely homotopic in the complement
of the component. -/
private theorem tubeCircle_homotopic (T : Knot.Tube L) (i : Fin n) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) : (tubeCircle T i hr).Homotopic (tubeCircle T i hs) := by
  have hpos : ∀ t : I, 0 < (1 - (t : ℝ)) * r + t * s := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]; simpa using hr
    · have := mul_pos h hs
      have := mul_nonneg (sub_nonneg.2 t.2.2) hr.le
      linarith
  refine ⟨{ toFun := fun q => ⟨T i (0, ((1 - (q.1 : ℝ)) * r + q.1 * s) • (q.2 : ℂ)),
              T.apply_mem_compl_range i 0 (smul_ne_zero (hpos q.1).ne' q.2.coe_ne_zero)⟩
            continuous_toFun := ?_
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  · refine ((T.continuous i).comp (continuous_const.prodMk ?_)).subtype_mk _
    fun_prop
  · exact Subtype.ext (by simp [tubeCircle])
  · exact Subtype.ext (by simp [tubeCircle])

/-- A circle round a component links it. -/
private theorem loopLinking_tubeCircle_ne_zero (T : Knot.Tube L) (i : Fin n)
    (hK : ContDiff ℝ 1 (L i)) (hp : Periodic (L i) (2 * π)) {r : ℝ} (hr : 0 < r) :
    Knot.loopLinking hK hp (tubeCircle T i hr) ≠ 0 := by
  rw [Knot.loopLinking_eq_of_homotopic hK hp (tubeCircle_homotopic T i hr one_pos)]
  intro h0
  have hμ : ContDiff ℝ 1 (T.meridian i 0) := ((T.meridian i).contDiff 0).of_le ENat.LEInfty.out
  have h := Knot.loopLinking_mul_eq_linkingIntegral hK hp hμ
    (fun u t h => T.apply_mem_compl_range i 0 (Complex.exp_ne_zero _) ⟨u, h⟩)
    (tubeCircle T i one_pos) fun s => by
      show T i (0, (1 : ℝ) • (Circle.exp (2 * π * s) : ℂ)) =
        T i (0, Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I))
      rw [one_smul, Circle.coe_exp]
  rw [h0, T.linkingIntegral_meridian i, Int.cast_zero, zero_mul] at h
  rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero i) with hs | hs <;>
    rw [hs] at h <;> nlinarith [Real.pi_pos]

/-- **Twisted parallels are told apart by their linking numbers.**  If two loops run once along
a component on the torus of radius `ρ` of a tube, one with `k` and the other with `k'` turns
round the component, and have the same linking number with it, then `k = k'`. -/
theorem eq_of_loopLinking_twist_eq (T : Knot.Tube L) (i : Fin n) (hK : ContDiff ℝ 1 (L i))
    (hp : Periodic (L i) (2 * π)) {ρ : ℝ} (hρ : 0 < ρ) {k k' : ℤ}
    {ℓ ℓ' : C(Circle, ↥(range (L i))ᶜ)}
    (hℓ : ∀ θ, (ℓ (Circle.exp θ) : EuclideanSpace ℝ (Fin 3)) =
      T i (θ, ρ • (Circle.exp (k * θ) : ℂ)))
    (hℓ' : ∀ θ, (ℓ' (Circle.exp θ) : EuclideanSpace ℝ (Fin 3)) =
      T i (θ, ρ • (Circle.exp (k' * θ) : ℂ)))
    (h : Knot.loopLinking hK hp ℓ = Knot.loopLinking hK hp ℓ') : k = k' := by
  -- the solid angle on the torus, in two angles, and its lift
  let P : C(ℝ × ℝ, ↥(range (L i))ᶜ) := ⟨fun q => ⟨T i (q.1, ρ • (Circle.exp q.2 : ℂ)),
    T.apply_mem_compl_range i q.1 (smul_ne_zero hρ.ne' (Circle.exp q.2).coe_ne_zero)⟩,
    ((T.continuous i).comp (continuous_fst.prodMk ((continuous_subtype_val.comp
      (Circle.exp.continuous.comp continuous_snd)).const_smul ρ))).subtype_mk _⟩
  let f : C(ℝ × ℝ, Circle) := (Knot.solidAngleCircle hK hp).comp P
  obtain ⟨e, he⟩ := Circle.exp_surjective (f 0)
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0 : ℝ × ℝ) e he
  have hG' : ∀ q, Circle.exp (G q) = f q := fun q => congrFun hG q
  have hper : ∀ v : ℝ × ℝ, (∀ q, P (q + v) = P q) →
      ∃ m : ℤ, ∀ q, G (q + v) - G q = m * (2 * π) := fun v hv => by
    have hf : ∀ q, Circle.exp (G (q + v)) = Circle.exp (G q) := fun q =>
      ((hG' (q + v)).trans (congrArg (Knot.solidAngleCircle hK hp) (hv q))).trans (hG' q).symm
    choose m hm using fun q => Circle.exp_eq_exp.1 (hf q)
    have hmc : Continuous fun q => (m q : ℝ) := by
      have h : (fun q => (m q : ℝ)) = fun q => (G (q + v) - G q) / (2 * π) := funext fun q => by
        rw [hm q, add_sub_cancel_left, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
      rw [h]
      fun_prop
    have hmc' : Continuous m := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hmc
    exact ⟨m 0, fun q => by
      rw [hm q, PreconnectedSpace.constant inferInstance hmc' (x := q) (y := 0)]; ring⟩
  obtain ⟨a, ha⟩ := hper (2 * π, 0) fun q => Subtype.ext (by
    show T i (q.1 + 2 * π, ρ • (Circle.exp (q.2 + 0) : ℂ)) = _
    rw [add_zero, T.periodic]; rfl)
  obtain ⟨b, hb⟩ := hper (0, 2 * π) fun q => Subtype.ext (by
    show T i (q.1 + 0, ρ • (Circle.exp (q.2 + 2 * π) : ℂ)) = _
    rw [add_zero, Circle.exp_add_two_pi]; rfl)
  -- the linking number of a twisted parallel
  have key : ∀ {j : ℤ} {l : C(Circle, ↥(range (L i))ᶜ)}, (∀ θ,
      (l (Circle.exp θ) : EuclideanSpace ℝ (Fin 3)) = T i (θ, ρ • (Circle.exp (j * θ) : ℂ))) →
      Knot.loopLinking hK hp l = a + j * b := by
    intro j l hl
    have hper2 : Periodic (fun t => G (2 * π, t) - b * t) (2 * π) := fun t => by
      have := hb (2 * π, t)
      simp only [Prod.mk_add_mk, add_zero] at this
      show G (2 * π, t + 2 * π) - b * (t + 2 * π) = G (2 * π, t) - b * t
      linarith
    have h1 : G (2 * π, (j : ℝ) * (2 * π)) - b * ((j : ℝ) * (2 * π)) = G (2 * π, 0) := by
      simpa using hper2.int_mul j 0
    have h2 : G (2 * π, 0) - G (0, 0) = a * (2 * π) := by
      simpa using ha (0, 0)
    refine Circle.degree_eq_of_lift (F := fun θ => G (θ, j * θ)) (by fun_prop) (fun θ => ?_)
      (t := 0) ?_
    · exact (hG' _).trans (congrArg (Knot.solidAngleCircle hK hp) (Subtype.ext (hl θ).symm))
    · simp only [zero_add, mul_zero]
      push_cast
      linarith
  have hμ : Knot.loopLinking hK hp (tubeCircle T i hρ) = b := by
    refine Circle.degree_eq_of_lift (F := fun α => G (0, α)) (by fun_prop) (fun α => ?_)
      (t := 0) ?_
    · exact hG' _
    · have := hb (0, 0)
      simp only [Prod.mk_add_mk, add_zero, zero_add] at this ⊢
      linarith
  have hb0 : b ≠ 0 := hμ ▸ loopLinking_tubeCircle_ne_zero T i hK hp hρ
  rw [key hℓ, key hℓ', add_right_inj] at h
  exact mul_right_cancel₀ hb0 h

end LowDimensionalTopology.Tower
