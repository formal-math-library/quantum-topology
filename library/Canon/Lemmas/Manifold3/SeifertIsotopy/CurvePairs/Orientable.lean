/-
Two annuli with no homotopic powers in an orientable surface of positive genus.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CurvePairs.Basic
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.TorusType
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Unmatched annuli in an orientable surface

On the torus these are the two factors. On the standard surface of larger genus they are rings
round two holes in the upper sheet: the angle round a hole winds once along the circles of its
own ring and not along those of the other.

## Main results

* `Manifold3.SeifertIsotopy.exists_annuli_torus`
* `Manifold3.SeifertIsotopy.exists_annuli_standard`
* `Manifold3.SeifertIsotopy.exists_annuli_of_isOfType`
-/

open Set Function Topology Surface
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The exponential is an open embedding of an open interval of length less than a turn. -/
theorem isOpenEmbedding_exp_arctan :
    IsOpenEmbedding fun v : ℝ => Circle.exp (Real.arctan v) := by
  refine (Circle.isCoveringMap_exp.isLocalHomeomorph.comp ?_).isOpenEmbedding_of_injective
    fun a b h => ?_
  · exact ((isOpen_Ioo.isOpenEmbedding_subtypeVal).comp
      Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding).isLocalHomeomorph
  · refine Real.arctan_injective ?_
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    have h1 := Real.neg_pi_div_two_lt_arctan a
    have h2 := Real.arctan_lt_pi_div_two a
    have h3 := Real.neg_pi_div_two_lt_arctan b
    have h4 := Real.arctan_lt_pi_div_two b
    have hk1 : k < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
    have hk2 : -1 < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
    obtain rfl : k = 0 := by omega
    simpa using hk

/-- The torus has two annuli without homotopic powers. -/
theorem exists_annuli_torus :
    ∃ e₁ e₂ : C(Circle × ℝ, Circle × Circle), IsOpenEmbedding e₁ ∧ IsOpenEmbedding e₂ ∧
      ∀ (v w : ℝ) (n m : ℤ), (annulusLoop e₁ v n).Homotopic (annulusLoop e₂ w m) →
        n = 0 ∧ m = 0 := by
  let e₁ : C(Circle × ℝ, Circle × Circle) :=
    ⟨fun p => (p.1, Circle.exp (Real.arctan p.2)), by fun_prop⟩
  let e₂ : C(Circle × ℝ, Circle × Circle) :=
    ⟨fun p => (Circle.exp (Real.arctan p.2), p.1), by fun_prop⟩
  have h₁ : IsOpenEmbedding e₁ := IsOpenEmbedding.id.prodMap isOpenEmbedding_exp_arctan
  refine ⟨e₁, e₂, h₁, (Homeomorph.prodComm Circle Circle).isOpenEmbedding.comp h₁,
    fun v w n m h => ?_⟩
  have hid : ∀ c : C(Circle, Circle), (∀ z, c z = z) → Circle.degree c = 1 := fun c hc => by
    rw [show c = ContinuousMap.id Circle from ContinuousMap.ext hc, Circle.degree_id]
  have hconst : ∀ (c : C(Circle, Circle)) (a : Circle), (∀ z, c z = a) → Circle.degree c = 0 :=
    fun c a hc => by
      rw [show c = ContinuousMap.const Circle a from ContinuousMap.ext hc, Circle.degree_const]
  have h1 := degree_mul_eq_of_homotopic ContinuousMap.fst h
  have h2 := degree_mul_eq_of_homotopic ContinuousMap.snd h
  rw [hid _ (fun z => by simp [e₁]), hconst _ (Circle.exp (Real.arctan w)) (fun z => by simp [e₂]),
    one_mul, zero_mul] at h1
  rw [hconst _ (Circle.exp (Real.arctan v)) (fun z => by simp [e₁]), hid _ (fun z => by simp [e₂]),
    one_mul, zero_mul] at h2
  exact ⟨h1, h2.symm⟩

variable {g : ℕ}

/-- The radius of the circle at the height `v` of a ring round a hole. -/
def ringRadius (g : ℕ) (v : ℝ) : ℝ := holeRadius g * (3 / 2 + Real.arctan v / π)

theorem ringRadius_mem (i : Fin g) (v : ℝ) :
    ringRadius g v ∈ Ioo (holeRadius g) (2 * holeRadius g) := by
  have hr := holeRadius_pos i
  have h1 := Real.neg_pi_div_two_lt_arctan v
  have h2 := Real.arctan_lt_pi_div_two v
  have hq : Real.arctan v / π ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ Real.pi_pos]; linarith
    · rw [div_lt_iff₀ Real.pi_pos]; linarith
  refine ⟨?_, ?_⟩ <;> unfold ringRadius <;> nlinarith [hq.1, hq.2]

/-- The profile of the standard surface is positive on the rings. -/
theorem profile_pos_of_ring (i : Fin g) {x y : ℝ} {ρ : ℝ}
    (hρ : ρ ∈ Ioo (holeRadius g) (2 * holeRadius g))
    (h : (x - holeCentre g i) ^ 2 + y ^ 2 = ρ ^ 2) :
    0 < (1 - x ^ 2 - y ^ 2) *
      ∏ j : Fin g, ((x - holeCentre g j) ^ 2 + y ^ 2 - holeRadius g ^ 2) := by
  have hr := holeRadius_pos i
  have hρ0 : 0 < ρ := hr.trans hρ.1
  have hg : (0 : ℝ) < g := by exact_mod_cast i.pos
  have hx : |x - holeCentre g i| ≤ ρ := abs_le_of_sq_le_sq' (by nlinarith) hρ0.le |> abs_le.2
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  refine mul_pos ?_ (Finset.prod_pos fun j _ => ?_)
  · have hc : |holeCentre g i| ≤ 1 - 3 * holeRadius g := by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
      have e1 : holeCentre g i = (2 * ((i : ℕ) : ℝ) + 1 - g) / g := by
        unfold holeCentre; field_simp; ring
      have e2 : 1 - 3 * holeRadius g = ((g : ℝ) - 1) / g := by
        unfold holeRadius; field_simp
      rw [e1, e2, abs_div, abs_of_pos hg, div_le_div_iff_of_pos_right hg, abs_le]
      constructor <;> linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ (i : ℕ))]
    obtain ⟨hc1, hc2⟩ := abs_le.1 hc
    nlinarith [hρ.2, sq_nonneg y]
  · by_cases hj : j = i
    · subst hj
      nlinarith [hρ.1]
    · have h6 : 6 * holeRadius g ≤ |holeCentre g i - holeCentre g j| := by
        have e : holeCentre g i - holeCentre g j =
            6 * holeRadius g * (((i : ℕ) : ℝ) - (j : ℕ)) := by
          unfold holeCentre holeRadius; field_simp; ring
        rw [e, abs_mul, abs_of_pos (by positivity : 0 < 6 * holeRadius g)]
        refine le_mul_of_one_le_right (by positivity) ?_
        have h1 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
          Int.one_le_abs (by intro h0; exact hj (Fin.ext (by omega)))
        exact_mod_cast h1
      rcases le_abs.1 h6 with h7 | h7 <;> nlinarith [hρ.2, sq_nonneg y]

/-- The point of the upper sheet of a ring. -/
def ringPoint (i : Fin g) (p : Circle × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let x := holeCentre g i + ringRadius g p.2 * (p.1 : ℂ).re
  let y := ringRadius g p.2 * (p.1 : ℂ).im
  !₂[x, y, √((1 - x ^ 2 - y ^ 2) *
    ∏ j : Fin g, ((x - holeCentre g j) ^ 2 + y ^ 2 - holeRadius g ^ 2))]

theorem ring_equation (i : Fin g) (p : Circle × ℝ) :
    (holeCentre g i + ringRadius g p.2 * (p.1 : ℂ).re - holeCentre g i) ^ 2 +
      (ringRadius g p.2 * (p.1 : ℂ).im) ^ 2 = ringRadius g p.2 ^ 2 := by
  linear_combination ringRadius g p.2 ^ 2 * circle_re_sq_add_im_sq p.1

theorem ringPoint_mem (i : Fin g) (p : Circle × ℝ) : ringPoint i p ∈ standard g := by
  rw [mem_standard_iff]
  simp only [ringPoint]
  simpa [holeCentre, holeRadius] using
    Real.sq_sqrt (profile_pos_of_ring i (ringRadius_mem i p.2) (ring_equation i p)).le

/-- The ring round a hole in the upper sheet. -/
def ring (i : Fin g) : C(Circle × ℝ, standard g) :=
  ⟨fun p => ⟨ringPoint i p, ringPoint_mem i p⟩, by
    refine Continuous.subtype_mk ?_ _
    unfold ringPoint ringRadius
    fun_prop⟩

/-- The vector of a point of a ring from the centre of a hole. -/
theorem holeVector_ring (i j : Fin g) (p : Circle × ℝ) :
    holeVector g j (ring i p) =
      ((holeCentre g i - holeCentre g j : ℝ) : ℂ) + (ringRadius g p.2 : ℂ) * (p.1 : ℂ) := by
  apply Complex.ext <;> simp [holeVector, ring, ringPoint]; ring

theorem norm_holeVector_ring (i : Fin g) (p : Circle × ℝ) :
    ‖holeVector g i (ring i p)‖ = ringRadius g p.2 := by
  rw [holeVector_ring, sub_self, Complex.ofReal_zero, zero_add, norm_mul, Circle.norm_coe,
    mul_one, Complex.norm_real, Real.norm_of_nonneg ((holeRadius_pos i).trans
      (ringRadius_mem i p.2).1).le]

theorem holeAngle_ring (i : Fin g) (p : Circle × ℝ) : holeAngle g i (ring i p) = p.1 := by
  refine Circle.ext ?_
  show holeVector g i (ring i p) / (‖holeVector g i (ring i p)‖ : ℂ) = (p.1 : ℂ)
  rw [norm_holeVector_ring, holeVector_ring, sub_self, Complex.ofReal_zero, zero_add,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2
      ((holeRadius_pos i).trans (ringRadius_mem i p.2).1).ne')]

/-- The rings are open embeddings. -/
theorem isOpenEmbedding_ring (i : Fin g) : IsOpenEmbedding (ring i) := by
  have hr := holeRadius_pos i
  let U : Set (standard g) := {q | 0 < (q : EuclideanSpace ℝ (Fin 3)) 2 ∧
    ‖holeVector g i q‖ ∈ Ioo (holeRadius g) (2 * holeRadius g)}
  have hU : IsOpen U := (isOpen_lt (f := fun _ : standard g => (0 : ℝ))
      (g := fun q : standard g => (q : EuclideanSpace ℝ (Fin 3)) 2) continuous_const
      (by fun_prop)).inter (isOpen_Ioo.preimage (continuous_holeVector g i).norm)
  have hmem : ∀ p, ring i p ∈ U := fun p =>
    ⟨Real.sqrt_pos.2 (profile_pos_of_ring i (ringRadius_mem i p.2) (ring_equation i p)), by
      rw [norm_holeVector_ring]; exact ringRadius_mem i p.2⟩
  let t : standard g → ℝ := fun q => (‖holeVector g i q‖ / holeRadius g - 3 / 2) * π
  have ht : ∀ q ∈ U, t q ∈ Ioo (-(π / 2)) (π / 2) := fun q hq => by
    have h1 : 1 < ‖holeVector g i q‖ / holeRadius g := (one_lt_div hr).2 hq.2.1
    have h2 : ‖holeVector g i q‖ / holeRadius g < 2 := (div_lt_iff₀ hr).2 hq.2.2
    constructor <;> simp only [t] <;> nlinarith [Real.pi_pos]
  let inv : U → Circle × ℝ := fun q => (holeAngle g i q.1, Real.tan (t q.1))
  have hinv : Continuous inv := ((holeAngle g i).continuous.comp continuous_subtype_val).prodMk
    (Real.continuousOn_tan_Ioo.comp_continuous
      ((((continuous_holeVector g i).comp continuous_subtype_val).norm.div_const _).sub
        continuous_const |>.mul continuous_const) fun q => ht q.1 q.2)
  let H : Circle × ℝ ≃ₜ U :=
    { toFun := fun p => ⟨ring i p, hmem p⟩
      invFun := inv
      left_inv := fun p => Prod.ext (holeAngle_ring i p) (by
        show Real.tan (t (ring i p)) = p.2
        simp only [t, norm_holeVector_ring, ringRadius, mul_div_cancel_left₀ _ hr.ne',
          add_sub_cancel_left, div_mul_cancel₀ _ Real.pi_ne_zero, Real.tan_arctan])
      right_inv := fun q => by
        have hρ : ringRadius g (inv q).2 = ‖holeVector g i q.1‖ := by
          simp only [ringRadius, inv, Real.arctan_tan (ht q.1 q.2).1 (ht q.1 q.2).2, t]
          field_simp
          ring
        have hv : holeVector g i (ring i (inv q)) = holeVector g i q.1 := by
          rw [holeVector_ring, sub_self, Complex.ofReal_zero, zero_add, hρ]
          show (‖holeVector g i q.1‖ : ℂ) *
            (holeVector g i q.1 / (‖holeVector g i q.1‖ : ℂ)) = _
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2
            (norm_ne_zero_iff.2 (holeVector_ne_zero g i q.1)))]
        have h0 := congrArg Complex.re hv
        have h1 := congrArg Complex.im hv
        simp only [holeVector, sub_left_inj] at h0 h1
        refine Subtype.ext (Subtype.ext (PiLp.ext fun k => ?_))
        fin_cases k
        · exact h0
        · exact h1
        · have e1 := (mem_standard_iff _).1 (ring i (inv q)).2
          have e2 := (mem_standard_iff _).1 q.1.2
          rw [h0, h1, ← e2] at e1
          exact (sq_eq_sq₀ (Real.sqrt_nonneg _) q.2.1.le).1 e1
      continuous_toFun := (ring i).continuous.subtype_mk _
      continuous_invFun := hinv }
  exact hU.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding

/-- The angle round another hole does not wind along a ring. -/
theorem degree_holeAngle_ring_of_ne {i j : Fin g} (hij : j ≠ i) (v : ℝ) :
    Circle.degree ((holeAngle g j).comp (annulusLoop (ring i) v 1)) = 0 := by
  set d : ℂ := ((holeCentre g i - holeCentre g j : ℝ) : ℂ)
  set ρ : ℝ := ringRadius g v
  have hρ := ringRadius_mem i v
  have hne : ∀ (s : unitInterval) (z : Circle),
      d + ((1 - (s : ℝ)) * ρ : ℝ) * (z : ℂ) ≠ 0 := fun s z h0 => by
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (by linarith [s.2.2]) ((holeRadius_pos i).trans hρ.1).le)] at h1
    have h6 : 6 * holeRadius g ≤ |holeCentre g i - holeCentre g j| := by
      have e : holeCentre g i - holeCentre g j =
          6 * holeRadius g * (((i : ℕ) : ℝ) - (j : ℕ)) := by
        have : (0 : ℝ) < g := by exact_mod_cast i.pos
        unfold holeCentre holeRadius; field_simp; ring
      rw [e, abs_mul, abs_of_pos (by linarith [holeRadius_pos i] : 0 < 6 * holeRadius g)]
      refine le_mul_of_one_le_right (by linarith [holeRadius_pos i]) ?_
      have h1 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
        Int.one_le_abs (by intro h0; exact hij (Fin.ext (by omega)))
      exact_mod_cast h1
    nlinarith [hρ.1, hρ.2, s.2.1, s.2.2, holeRadius_pos i]
  let K : C(unitInterval × Circle, Circle) :=
    ⟨fun p => ⟨(d + ((1 - (p.1 : ℝ)) * ρ : ℝ) * (p.2 : ℂ)) /
      (‖d + ((1 - (p.1 : ℝ)) * ρ : ℝ) * (p.2 : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne _ _))])⟩,
      by
        refine Continuous.subtype_mk ?_ _
        exact Continuous.div (by fun_prop) (by fun_prop) fun p =>
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne _ _))⟩
  have h : ((holeAngle g j).comp (annulusLoop (ring i) v 1)).Homotopic
      (ContinuousMap.const Circle (K (1, 1))) :=
    ⟨{ toContinuousMap := K
       map_zero_left := fun z => Circle.ext (by
        show _ = holeVector g j (ring i (z ^ (1 : ℤ), v)) /
          (‖holeVector g j (ring i (z ^ (1 : ℤ), v))‖ : ℂ)
        rw [holeVector_ring]
        simp [K, d, ρ])
       map_one_left := fun z => Circle.ext (by
        show (d + ((1 - (1 : ℝ)) * ρ : ℝ) * (z : ℂ)) /
            (‖d + ((1 - (1 : ℝ)) * ρ : ℝ) * (z : ℂ)‖ : ℂ) =
          (d + ((1 - (1 : ℝ)) * ρ : ℝ) * ((1 : Circle) : ℂ)) /
            (‖d + ((1 - (1 : ℝ)) * ρ : ℝ) * ((1 : Circle) : ℂ)‖ : ℂ)
        simp) }⟩
  rw [Circle.degree_eq_of_homotopic h, Circle.degree_const]

/-- The standard surface of genus two or more has two annuli without homotopic powers. -/
theorem exists_annuli_standard (hg : 2 ≤ g) :
    ∃ e₁ e₂ : C(Circle × ℝ, standard g), IsOpenEmbedding e₁ ∧ IsOpenEmbedding e₂ ∧
      ∀ (v w : ℝ) (n m : ℤ), (annulusLoop e₁ v n).Homotopic (annulusLoop e₂ w m) →
        n = 0 ∧ m = 0 := by
  let i : Fin g := ⟨0, by omega⟩
  let j : Fin g := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => by simpa [i, j] using congrArg Fin.val h
  have hone : ∀ (k : Fin g) (v : ℝ),
      Circle.degree ((holeAngle g k).comp (annulusLoop (ring k) v 1)) = 1 := fun k v => by
    rw [show (holeAngle g k).comp (annulusLoop (ring k) v 1) = ContinuousMap.id Circle from
      ContinuousMap.ext fun z => by simp [holeAngle_ring], Circle.degree_id]
  refine ⟨ring i, ring j, isOpenEmbedding_ring i, isOpenEmbedding_ring j, fun v w n m h => ?_⟩
  have h1 := degree_mul_eq_of_homotopic (holeAngle g i) h
  have h2 := degree_mul_eq_of_homotopic (holeAngle g j) h
  rw [hone, degree_holeAngle_ring_of_ne hij, one_mul, zero_mul] at h1
  rw [degree_holeAngle_ring_of_ne hij.symm, hone, one_mul, zero_mul] at h2
  exact ⟨h1, h2.symm⟩

/-- **Orientable surfaces of positive genus.** -/
theorem exists_annuli_of_isOfType {B : Type*} [TopologicalSpace B] (hB : IsOfType B g 0 0)
    (hg : g ≠ 0) :
    ∃ e₁ e₂ : C(Circle × ℝ, B), IsOpenEmbedding e₁ ∧ IsOpenEmbedding e₂ ∧
      ∀ (v w : ℝ) (n m : ℤ), (annulusLoop e₁ v n).Homotopic (annulusLoop e₂ w m) →
        n = 0 ∧ m = 0 := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hB
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = univ := by simp
  let Φ : B ≃ₜ standard g := e.trans ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ _))
  rcases Nat.lt_or_ge g 2 with h | h
  · obtain rfl : g = 1 := by omega
    exact exists_annuli_of_homeomorph (torusHomeomorphStandard.trans Φ.symm) exists_annuli_torus
  · exact exists_annuli_of_homeomorph Φ.symm (exists_annuli_standard h)

end Manifold3.SeifertIsotopy

end
