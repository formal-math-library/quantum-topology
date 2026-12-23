import Canon.Other.Proofs.Lemmas.Knot.Linking.GaussPhase
import Canon.Other.Proofs.Lemmas.Topology.LoopDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Comparing linking numbers through the phase

The linking number of a loop with a second one is the winding of the phase along the second. So
two signed families of loops have the same total linking number with a loop if they run through
the same points, in corresponding directions, over some open set of values of its phase. The phase
of a short loop is close to one away from it.
-/

noncomputable section

open Set Filter
open scoped RealInnerProductSpace Topology

namespace Canon

open GaussIntegral

variable {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The phase of a closed curve as a map to the circle. -/
def gaussCircle (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : Circle :=
  ⟨gaussPhase γ x, mem_sphere_zero_iff_norm.2 <| by
    unfold gaussPhase
    split
    · exact Complex.norm_exp_ofReal_mul_I _
    · exact norm_one⟩

@[simp] lemma coe_gaussCircle (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    (gaussCircle γ x : ℂ) = gaussPhase γ x :=
  rfl

/-- The phase is differentiable along a differentiable loop that misses the curve. -/
lemma differentiable_gaussPhase_comp (h : AreDisjointLoops γ δ) :
    Differentiable ℝ fun t => gaussPhase γ (δ t) := by
  obtain ⟨hγ, hδ, hγp, hδp, hne⟩ := h
  intro t
  obtain ⟨a, ha⟩ := exists_isPoleAt hγ fun s => hne s t
  have he : (fun u => gaussPhase γ (δ u)) =ᶠ[𝓝 t]
      fun u => Complex.exp ((primitive γ δ a u / 2 : ℝ) * Complex.I) := by
    filter_upwards [eventually_isPole (t := t) hγ hδ hγp ha.2] with u hu
    exact gaussPhase_eq hγ hγp (fun s => hne s u) ⟨ha.1, hu⟩
  exact (((hasDerivAt_primitive hγ hδ hγp hne ha.1 ha.2).div_const 2).ofReal_comp.mul_const
    Complex.I).cexp.differentiableAt.congr_of_eventuallyEq he

/-- Two signed families of loops have the same total linking number with `δ` if, over an open set
of values of the phase of `δ`, their points correspond under keys, with corresponding
directions. -/
theorem sum_linkingNumber_eq_of_match {ι κ X : Type*} [Fintype ι] [Fintype κ]
    {α : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {β : κ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα : ∀ i, AreDisjointLoops δ (α i)) (hβ : ∀ j, AreDisjointLoops δ (β j))
    {σ : ι → ℤˣ} {σ' : κ → ℤˣ} {key : ι → ℝ → X} {key' : κ → ℝ → X}
    (hkp : ∀ i, Function.Periodic (key i) 1) (hkp' : ∀ j, Function.Periodic (key' j) 1)
    {S : Set Circle} (hS : IsOpen S) (hne : S.Nonempty)
    (hinj : ∀ i i' s t, gaussCircle δ (α i s) ∈ S → key i s = key i' t →
      i = i' ∧ ∃ n : ℤ, t = s + n)
    (hinj' : ∀ j j' s t, gaussCircle δ (β j s) ∈ S → key' j s = key' j' t →
      j = j' ∧ ∃ n : ℤ, t = s + n)
    (hmatch : ∀ i t, gaussCircle δ (α i t) ∈ S → ∃ (j : κ) (u : ℝ → ℝ), key' j (u t) = key i t ∧
      DifferentiableAt ℝ u t ∧ (∀ᶠ x in 𝓝 t, α i x = β j (u x)) ∧
      0 < ((σ i : ℤ) : ℝ) * ((σ' j : ℤ) : ℝ) * deriv u t)
    (hsurj : ∀ j s, gaussCircle δ (β j s) ∈ S → ∃ i t, key i t = key' j s ∧ α i t = β j s) :
    ∑ i, (σ i : ℤ) * linkingNumber (hα i) = ∑ j, (σ' j : ℤ) * linkingNumber (hβ j) := by
  refine sum_winding_eq_of_match (g := fun i t => gaussCircle δ (α i t))
    (g' := fun j t => gaussCircle δ (β j t)) (key := key) (key' := key') (S := S)
    hS hne (fun i => differentiable_gaussPhase_comp (hα i))
    (fun j => differentiable_gaussPhase_comp (hβ j))
    (fun i t => by simp only [(hα i).periodic_right t])
    (fun j t => by simp only [(hβ j).periodic_right t]) hkp hkp'
    (fun i => hasLogShift_gaussPhase (hα i)) (fun j => hasLogShift_gaussPhase (hβ j))
    hinj hinj' (fun i t ht => ?_) fun j s hs => ?_
  · obtain ⟨j, u, hk, hu, hev, hsgn⟩ := hmatch i t ht
    exact ⟨j, u, hk, hu, hev.mono fun x hx => by simp only [hx], hsgn⟩
  · obtain ⟨i, t, hk, he⟩ := hsurj j s hs
    exact ⟨i, t, hk, by simp only [he]⟩

lemma abs_triple_le (a b c : EuclideanSpace ℝ (Fin 3)) :
    |triple a b c| ≤ 6 * (‖a‖ * ‖b‖ * ‖c‖) := by
  have hc : ∀ (v : EuclideanSpace ℝ (Fin 3)) i, |v i| ≤ ‖v‖ := fun v i =>
    PiLp.norm_apply_le v i
  have hm : ∀ i j k, |a i * (b j * c k)| ≤ ‖a‖ * ‖b‖ * ‖c‖ := fun i j k => by
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (hc a i) (hc b j) (abs_nonneg _) (norm_nonneg _)) (hc c k)
      (abs_nonneg _) (by positivity)
  rw [triple_def, abs_le]
  obtain ⟨l1, u1⟩ := abs_le.1 (hm 0 1 2)
  obtain ⟨l2, u2⟩ := abs_le.1 (hm 0 2 1)
  obtain ⟨l3, u3⟩ := abs_le.1 (hm 1 0 2)
  obtain ⟨l4, u4⟩ := abs_le.1 (hm 1 2 0)
  obtain ⟨l5, u5⟩ := abs_le.1 (hm 2 0 1)
  obtain ⟨l6, u6⟩ := abs_le.1 (hm 2 1 0)
  constructor <;> nlinarith

/-- The phase of a loop that stays within `ρ` of a point, with speed at most `m`, is within
`3 m / ρ` of one at distance `2 ρ` or more from that point. -/
lemma norm_gaussPhase_sub_one_le (hγ : ContDiff ℝ 1 γ) (hγp : Function.Periodic γ 1)
    {p x : EuclideanSpace ℝ (Fin 3)} {ρ m : ℝ} (hρ : 0 < ρ) (hp : ∀ s, ‖γ s - p‖ ≤ ρ)
    (hm : ∀ s, ‖deriv γ s‖ ≤ m) (hx : 2 * ρ ≤ ‖x - p‖) :
    ‖gaussPhase γ x - 1‖ ≤ 3 * m / ρ := by
  set a := ‖x - p‖⁻¹ • (x - p)
  have hd : 0 < ‖x - p‖ := by linarith
  have ha : ‖a‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hd)
  have hip : ∀ s, ρ ≤ ⟪a, x - γ s⟫ := fun s => by
    have e : ⟪a, x - γ s⟫ = ‖x - p‖ + ⟪a, p - γ s⟫ := by
      rw [show x - γ s = (x - p) + (p - γ s) by abel, inner_add_right]
      congr 1
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    have h1 := abs_le.1 (abs_real_inner_le_norm a (p - γ s))
    rw [ha, one_mul, norm_sub_rev] at h1
    linarith [h1.1, hp s]
  have hne : ∀ s, γ s ≠ x := fun s h => by
    have := hip s
    rw [h, sub_self, inner_zero_right] at this
    linarith
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  have hpole : IsPoleAt γ x a := ⟨ha, fun s => by
    linarith [hip s, norm_nonneg (x - γ s)] |> ne_of_gt⟩
  rw [gaussPhase_eq hγ hγp hne hpole, mul_comm]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  have hb : ‖primitive γ (fun _ => x) a 0‖ ≤ 6 * m / ρ * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
    have hr : 0 < ‖x - γ s‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne s).symm)
    have hden : ρ ≤ ‖x - γ s‖ + ⟪a, x - γ s⟫ := by linarith [hip s]
    rw [Real.norm_eq_abs, polePotential, abs_div, abs_of_pos (mul_pos hr (by linarith)),
      div_le_iff₀ (mul_pos hr (by linarith))]
    calc |triple a (x - γ s) (deriv γ s)|
        ≤ 6 * (‖a‖ * ‖x - γ s‖ * ‖deriv γ s‖) := abs_triple_le _ _ _
      _ ≤ 6 * m * ‖x - γ s‖ := by rw [ha]; nlinarith [hm s]
      _ ≤ 6 * m / ρ * (‖x - γ s‖ * (‖x - γ s‖ + ⟪a, x - γ s⟫)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ, mul_assoc (6 * m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden hr.le) (by positivity)
  rw [Real.norm_eq_abs] at hb ⊢
  rw [sub_zero, abs_one, mul_one] at hb
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  calc |primitive γ (fun _ => x) a 0| ≤ 6 * m / ρ := hb
    _ = 3 * m / ρ * 2 := by ring

end Canon
