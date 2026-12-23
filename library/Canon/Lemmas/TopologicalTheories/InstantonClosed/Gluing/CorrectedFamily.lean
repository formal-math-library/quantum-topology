/-
Families of approximate solutions of one equation on the cylinder, corrected to solutions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedFamily.Remainder

/-!
# Corrected families of approximate solutions

Along a family of approximate solutions of one equation on the cylinder let the linearised
equation, bordered by functions `Q`, be solvable with one bound.  Then each approximate solution
has one small correction, in the kernel of its function, to a solution, and the corrections move
no faster than the errors and, times their size, the paths and the functions.  So the corrected
family is continuous, and it is injective where the paths move faster.  The corrections may be
measured with a weight which is `1` on the errors.

* `FarTopology.InstantonClosed.exists_rightInverse_of_lowerBound`: the solution operator.
* `FarTopology.InstantonClosed.exists_correctedFamily`: the small zeros of a family.
* `FarTopology.InstantonClosed.exists_correctedSolutions`: the corrected solutions, weighted.
* `FarTopology.InstantonClosed.injOn_add_correction_of_min`: injectivity from a bounded speed.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

/-- Points which are apart by the distance of their parameters, up to a fixed one, stay distinct
when they are moved slower and by less. -/
theorem injOn_add_correction_of_min {G : Type*} [NormedAddCommGroup G] {K : Set ℝ}
    {P w : ℝ → G} {k l b : ℝ} (hkl : l < k) (hbk : 2 * b < k)
    (hP : ∀ s ∈ K, ∀ t ∈ K, k * min 1 |s - t| ≤ ‖P s - P t‖)
    (hw : ∀ s ∈ K, ∀ t ∈ K, ‖w s - w t‖ ≤ l * |s - t|) (hb : ∀ s ∈ K, ‖w s‖ ≤ b) :
    InjOn (fun s => P s + w s) K := by
  intro s hs t ht h
  have h' : P s - P t = w t - w s := sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm _ (P t)]; exact h)
  have h1 := (hP s hs t ht).trans_eq (congrArg norm h')
  rw [norm_sub_rev] at h1
  by_contra hne
  have hpos := abs_pos.2 (sub_ne_zero.2 hne)
  rcases le_total |s - t| 1 with hle | hle
  · rw [min_eq_right hle] at h1
    nlinarith [hw s hs t ht]
  · rw [min_eq_left hle] at h1
    linarith [norm_sub_le (w s) (w t), hb s hs, hb t ht]

variable {S H Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- **The solution operator.**  A bordered equation which is bounded below and solvable has a
solution operator with the same bound. -/
theorem exists_rightInverse_of_lowerBound {B : ℝ → H →L[ℝ] H} {Q : (ℝ →ᵇ H) →L[ℝ] Y} {c : ℝ}
    (hlow : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v → ‖v‖ ≤ c * (‖f‖ + ‖Q v‖))
    (hex : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v ∧ Q v = 0) :
    ∃ R : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), ∀ f : ℝ →ᵇ H, (IsWeakPath i A B f (R f) ∧ Q (R f) = 0) ∧
      ‖R f‖ ≤ c * ‖f‖ ∧ ∀ v : ℝ →ᵇ H, IsWeakPath i A B f v → Q v = 0 → v = R f := by
  choose R hR hR0 using hex
  have hb : ∀ f, ‖R f‖ ≤ c * ‖f‖ := fun f => by simpa [hR0 f] using hlow f (R f) (hR f)
  have huniq : ∀ {f v : ℝ →ᵇ H}, IsWeakPath i A B f v → Q v = 0 → v = R f := fun {f v} hv h0 => by
    have h := hlow 0 (v - R f) (by simpa using hv.sub (hR f))
    simpa [h0, hR0 f, sub_eq_zero] using h
  let L : (ℝ →ᵇ H) →ₗ[ℝ] (ℝ →ᵇ H) :=
    { toFun := R
      map_add' := fun f g =>
        (huniq (by simpa using (hR f).add (hR g)) (by simp [hR0])).symm
      map_smul' := fun r f => (huniq (by
        convert (hR f).smul r using 1 <;> funext t <;> simp) (by simp [hR0])).symm }
  exact ⟨L.mkContinuous c hb, fun (f : ℝ →ᵇ H) =>
    ⟨⟨hR f, hR0 f⟩, hb f, fun v hv h0 => huniq hv h0⟩⟩

/-- **The small zeros of a family** of bordered equations: they differ by the differences of the
data, those of the operators times their own size. -/
theorem exists_correctedFamily [CompleteSpace H] {ι : Type*} {s : Set ι}
    (B : ι → ℝ →ᵇ (H →L[ℝ] H)) (Q : ι → (ℝ →ᵇ H) →L[ℝ] Y) (a : ι → ℝ →ᵇ H)
    (N : ι → (ℝ →ᵇ H) → ℝ →ᵇ H) {c L ρ : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ T ∈ s, ∀ f v : ℝ →ᵇ H, IsWeakPath i A (B T) f v → ‖v‖ ≤ c * (‖f‖ + ‖Q T v‖))
    (hex : ∀ T ∈ s, ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A (B T) f v ∧ Q T v = 0)
    (hN0 : ∀ T ∈ s, N T 0 = 0)
    (hN : ∀ T ∈ s, ∀ y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N T y - N T z‖ ≤ L * ‖y - z‖)
    (hsmall : 2 * (c * L) ≤ 1) (ha : ∀ T ∈ s, 2 * c * ‖a T‖ ≤ ρ) :
    ∃ v : ι → ℝ →ᵇ H, ∀ T ∈ s, IsWeakPath i A (B T) ⇑(-(a T + N T (v T))) (v T) ∧
      Q T (v T) = 0 ∧ ‖v T‖ ≤ 2 * c * ‖a T‖ ∧
      (∀ u : ℝ →ᵇ H, ‖u‖ ≤ ρ → IsWeakPath i A (B T) ⇑(-(a T + N T u)) u → Q T u = 0 →
        u = v T) ∧
      ∀ T' ∈ s, ‖v T - v T'‖ ≤ 2 * c * (‖a T - a T'‖ + ‖N T (v T') - N T' (v T')‖ +
        (‖B T - B T'‖ + ‖Q T - Q T'‖) * ‖v T'‖) := by
  classical
  have hall : ∀ T, ∃ v : ℝ →ᵇ H, T ∈ s → IsWeakPath i A (B T) ⇑(-(a T + N T v)) v ∧
      Q T v = 0 ∧ ‖v‖ ≤ 2 * c * ‖a T‖ ∧
      ∀ u : ℝ →ᵇ H, ‖u‖ ≤ ρ → IsWeakPath i A (B T) ⇑(-(a T + N T u)) u → Q T u = 0 → u = v := by
    intro T
    by_cases hT : T ∈ s
    swap
    · exact ⟨0, fun h => absurd h hT⟩
    obtain ⟨R, hR⟩ := exists_rightInverse_of_lowerBound (hlow T hT) (hex T hT)
    have hRa : 2 * 1 * ‖R (a T)‖ ≤ ρ := by linarith [(hR (a T)).2.1, ha T hT]
    obtain ⟨v, hv, hv0, huniq⟩ := existsUnique_zero_of_inverse (R (a T))
      (ContinuousLinearMap.id ℝ (ℝ →ᵇ H)) (ContinuousLinearMap.id ℝ (ℝ →ᵇ H))
      (fun y => R (N T y)) (c := 1) (L := c * L) zero_le_one (fun _ => rfl) (fun _ => rfl)
      (fun w => by simp) (by simp [hN0 T hT]) (fun y z hy hz => by
        rw [← map_sub, mul_assoc]
        exact (hR _).2.1.trans (mul_le_mul_of_nonneg_left (hN T hT y z hy hz) hc))
      (by linarith) hRa
    have hiff : ∀ u, R (a T) + u + R (N T u) = 0 ↔ u = R (-(a T + N T u)) := fun u => by
      rw [map_neg, map_add, eq_neg_iff_add_eq_zero]
      constructor <;> intro h <;> rw [← h] <;> abel
    have hfix : v = R (-(a T + N T v)) := (hiff v).1 hv0
    refine ⟨v, fun _ => ⟨?_, ?_, by linarith [(hR (a T)).2.1], fun u hu hu' hQ => ?_⟩⟩
    · have h := (hR (-(a T + N T v))).1.1
      rwa [← hfix] at h
    · rw [hfix]
      exact (hR _).1.2
    · exact huniq u hu ((hiff u).2 ((hR _).2.2 u hu' hQ))
  choose v hv using hall
  refine ⟨v, fun T hT => ?_⟩
  obtain ⟨hw, hQ, hb, hu⟩ := hv T hT
  refine ⟨hw, hQ, hb, hu, fun T' hT' => ?_⟩
  obtain ⟨hw', hQ', hb', -⟩ := hv T' hT'
  let D := mulOp (B T - B T') (v T')
  have hweak : IsWeakPath i A (B T)
      ⇑(-(a T + N T (v T)) - (-(a T' + N T' (v T')) + D)) ⇑(v T - v T') := by
    have h := hw.sub (hw'.change (B T))
    convert h using 1 <;> funext t <;> simp [D]
  have h1 := hlow T hT _ _ hweak
  have hQd : Q T (v T - v T') = -((Q T - Q T') (v T')) := by
    simp [hQ, hQ']
  have hD : ‖D‖ ≤ ‖B T - B T'‖ * ‖v T'‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    simp only [D, mulOp_apply]
    exact ((B T - B T') t).le_of_opNorm_le_of_le ((B T - B T').norm_coe_le_norm t)
      ((v T').norm_coe_le_norm t)
  have hNv := hN T hT (v T) (v T') (hb.trans (ha T hT)) (hb'.trans (ha T' hT'))
  have hf : ‖-(a T + N T (v T)) - (-(a T' + N T' (v T')) + D)‖ ≤
      ‖a T - a T'‖ + L * ‖v T - v T'‖ + ‖N T (v T') - N T' (v T')‖ + ‖B T - B T'‖ * ‖v T'‖ := by
    have e : -(a T + N T (v T)) - (-(a T' + N T' (v T')) + D) =
        -((a T - a T') + (N T (v T) - N T (v T')) + (N T (v T') - N T' (v T')) + D) := by abel
    rw [e, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (norm_add₃_le.trans
      (add_le_add (add_le_add le_rfl hNv) le_rfl)) hD)
  rw [hQd, norm_neg] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add hf ((Q T - Q T').le_opNorm (v T'))) hc)
  nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (v T - v T'))]

/-- Scaled, a remainder of second order stays one. -/
theorem norm_scaled_sub_le {g : H → H} {K R θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {y z : H}
    (hg : ∀ u w : H, ‖u‖ ≤ R → ‖w‖ ≤ R → ‖g u - g w‖ ≤ K * max ‖u‖ ‖w‖ * ‖u - w‖)
    (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) (hK : 0 ≤ K) :
    ‖θ⁻¹ • g (θ • y) - θ⁻¹ • g (θ • z)‖ ≤ K * max ‖y‖ ‖z‖ * ‖y - z‖ := by
  have hn : ∀ u : H, ‖θ • u‖ = θ * ‖u‖ := fun u => by
    rw [norm_smul, Real.norm_of_nonneg hθ.le]
  have hR : ∀ {u : H}, ‖u‖ ≤ R → ‖θ • u‖ ≤ R := fun {u} hu => by
    rw [hn]
    exact (mul_le_of_le_one_left (norm_nonneg u) hθ1).trans hu
  have h := hg _ _ (hR hy) (hR hz)
  rw [← smul_sub, hn, hn, hn, ← mul_max_of_nonneg _ _ hθ.le] at h
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hθ.le, inv_mul_le_iff₀ hθ]
  refine h.trans ?_
  have h' : 0 ≤ K * max ‖y‖ ‖z‖ * ‖y - z‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hθ1 (mul_nonneg hθ.le h')]

/-- A scaled remainder of second order moves with the scale. -/
theorem norm_scaled_sub_scaled_le {g : H → H} {K R θ θ' : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hθ' : 0 < θ') (hθ'1 : θ' ≤ 1) {y : H}
    (hg : ∀ u w : H, ‖u‖ ≤ R → ‖w‖ ≤ R → ‖g u - g w‖ ≤ K * max ‖u‖ ‖w‖ * ‖u - w‖)
    (hg0 : g 0 = 0) (hy : ‖y‖ ≤ R) (hK : 0 ≤ K) :
    ‖θ⁻¹ • g (θ • y) - θ'⁻¹ • g (θ' • y)‖ ≤ 2 * K * ‖y‖ ^ 2 * |θ - θ'| := by
  wlog hle : θ' ≤ θ generalizing θ θ'
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hθ' hθ'1 hθ hθ1 (le_of_not_ge hle)
  have hn : ∀ {r : ℝ}, 0 < r → ‖r • y‖ = r * ‖y‖ := fun {r} hr => by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hR : ∀ {r : ℝ}, 0 < r → r ≤ 1 → ‖r • y‖ ≤ R := fun {r} hr hr1 => by
    rw [hn hr]
    exact (mul_le_of_le_one_left (norm_nonneg y) hr1).trans hy
  have h1 := hg _ _ (hR hθ hθ1) (hR hθ' hθ'1)
  rw [← sub_smul, hn hθ, hn hθ', norm_smul, Real.norm_eq_abs,
    ← max_mul_of_nonneg _ _ (norm_nonneg y), max_eq_left hle] at h1
  have h2 := hg _ 0 (hR hθ' hθ'1) (by simpa using (norm_nonneg y).trans hy)
  rw [hg0, sub_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg _), hn hθ'] at h2
  have e : θ⁻¹ • g (θ • y) - θ'⁻¹ • g (θ' • y) =
      θ⁻¹ • (g (θ • y) - g (θ' • y)) + (θ⁻¹ - θ'⁻¹) • g (θ' • y) := by
    rw [smul_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hθ.le, Real.norm_eq_abs]
  have i1 : θ⁻¹ * ‖g (θ • y) - g (θ' • y)‖ ≤ K * ‖y‖ ^ 2 * |θ - θ'| := by
    rw [inv_mul_le_iff₀ hθ]
    linarith
  have i2 : |θ⁻¹ - θ'⁻¹| * ‖g (θ' • y)‖ ≤ K * ‖y‖ ^ 2 * |θ - θ'| := by
    rw [inv_sub_inv hθ.ne' hθ'.ne', abs_div, abs_of_pos (mul_pos hθ hθ'), abs_sub_comm,
      div_mul_eq_mul_div, div_le_iff₀ (mul_pos hθ hθ')]
    refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans ?_
    have h3 : θ' * θ' ≤ θ * θ' := mul_le_mul_of_nonneg_right hle hθ'.le
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ K * ‖y‖ ^ 2 * |θ - θ'|)
    linarith
  linarith

/-- **The corrected solutions** of the equation with the field `G` along approximate solutions `P`
with the errors `a`, linearised with further terms `E` at `P` and weighted by `exp (φ T)`, which is
`1` on the errors: the corrections `exp (-φ T) • w T` are small with this weight. -/
theorem exists_correctedSolutions [CompleteSpace H] {ι : Type*} {s : Set ι} {G : ℝ → H → H}
    (E : ℝ → H → H →L[ℝ] H) (g : ι → ℝ → H) (P a : ι → ℝ →ᵇ H) (φ d : ι → ℝ → ℝ)
    (B : ι → ℝ →ᵇ (H →L[ℝ] H)) (Q : ι → (ℝ →ᵇ H) →L[ℝ] Y) {c K r ρ : ℝ}
    (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hρ1 : ρ ≤ 1) (hsmall : 2 * (c * (K * ρ)) ≤ 1)
    (hP : ∀ T ∈ s, IsWeakPath i A 0 (fun t => g T t + a T t - G t (P T t)) (P T))
    (hφ : ∀ T ∈ s, ∀ t, HasDerivAt (φ T) (d T t) t) (hφ0 : ∀ T ∈ s, ∀ t, 0 ≤ φ T t)
    (hsupp : ∀ T ∈ s, ∀ t, Real.exp (φ T t) • a T t = a T t)
    (hB : ∀ T ∈ s, ∀ t, B T t = fderiv ℝ (G t) (P T t) + E t (P T t) -
      d T t • ContinuousLinearMap.id ℝ H)
    (hGd : ∀ t, Differentiable ℝ (G t)) (hGc : Continuous (Function.uncurry G))
    (hDc : Continuous (Function.uncurry fun t => fderiv ℝ (G t)))
    (hGK : ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K * ‖x - y‖)
    (hr : ∀ T ∈ s, ‖P T‖ + 1 ≤ r)
    (hlow : ∀ T ∈ s, ∀ f v : ℝ →ᵇ H, IsWeakPath i A (B T) f v → ‖v‖ ≤ c * (‖f‖ + ‖Q T v‖))
    (hex : ∀ T ∈ s, ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A (B T) f v ∧ Q T v = 0)
    (ha : ∀ T ∈ s, 2 * c * ‖a T‖ ≤ ρ) :
    ∃ w : ι → ℝ →ᵇ H, ∀ T ∈ s,
      IsWeakPath i A 0 (fun t => g T t - G t (P T t + Real.exp (-φ T t) • w T t) -
        E t (P T t) (Real.exp (-φ T t) • w T t))
        (fun t => P T t + Real.exp (-φ T t) • w T t) ∧
      Q T (w T) = 0 ∧ ‖w T‖ ≤ 2 * c * ‖a T‖ ∧
      (∀ u : ℝ →ᵇ H, ‖u‖ ≤ ρ →
        IsWeakPath i A 0 (fun t => g T t - G t (P T t + Real.exp (-φ T t) • u t) -
          E t (P T t) (Real.exp (-φ T t) • u t))
          (fun t => P T t + Real.exp (-φ T t) • u t) → Q T u = 0 → u = w T) ∧
      ∀ T' ∈ s, ∀ η, (∀ t, |Real.exp (-φ T t) - Real.exp (-φ T' t)| ≤ η) →
        ‖w T - w T'‖ ≤ 2 * c * (‖a T - a T'‖ + (2 * K * ‖P T - P T'‖ + 2 * K * ‖w T'‖ * η +
          ‖B T - B T'‖ + ‖Q T - Q T'‖) * ‖w T'‖) := by
  let f : ι → ℝ → H → H := fun T t y =>
    G t (P T t + y) - G t (P T t) - fderiv ℝ (G t) (P T t) y
  let θ : ι → ℝ → ℝ := fun T t => Real.exp (-φ T t)
  let n : ι → (ℝ →ᵇ H) → ℝ → H := fun T y t => (θ T t)⁻¹ • f T t (θ T t • y t)
  have hθ0 : ∀ T t, 0 < θ T t := fun T t => Real.exp_pos _
  have hθ1 : ∀ {T}, T ∈ s → ∀ t, θ T t ≤ 1 := fun {T} hT t =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (hφ0 T hT t))
  have hin : ∀ {T}, T ∈ s → ∀ t {x : H}, ‖x‖ ≤ 1 → ‖P T t + x‖ ≤ r := fun {T} hT t {x} hx =>
    ((norm_add_le _ _).trans (add_le_add ((P T).norm_coe_le_norm t) hx)).trans (hr T hT)
  have hf : ∀ {T}, T ∈ s → ∀ t (y z : H), ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
      ‖f T t y - f T t z‖ ≤ K * max ‖y‖ ‖z‖ * ‖y - z‖ := fun {T} hT t y z hy hz => by
    refine norm_taylorTerm_sub_le (hGd t) hK0 (fun x hx => hGK t x _ ?_ ?_) hy hz
    · simpa using hin hT t (hx.trans hρ1)
    · simpa using hin hT t (x := 0) (by simp)
  have hf0 : ∀ T t, f T t 0 = 0 := fun T t => by simp [f]
  have hquad : ∀ {T}, T ∈ s → ∀ {y z : ℝ →ᵇ H}, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ∀ t,
      ‖n T y t - n T z t‖ ≤ K * ρ * ‖y - z‖ := fun {T} hT {y z} hy hz t =>
    (norm_scaled_sub_le (hθ0 T t) (hθ1 hT t) (hf hT t) ((y.norm_coe_le_norm t).trans hy)
      ((z.norm_coe_le_norm t).trans hz) hK0).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (max_le ((y.norm_coe_le_norm t).trans hy)
        ((z.norm_coe_le_norm t).trans hz)) hK0) ((y - z).norm_coe_le_norm t) (norm_nonneg _)
        (mul_nonneg hK0 ((norm_nonneg y).trans hy)))
  have hN : ∀ T (y : ℝ →ᵇ H), ∃ u : ℝ →ᵇ H, T ∈ s → ‖y‖ ≤ ρ → ∀ t, u t = n T y t := fun T y => by
    by_cases h : T ∈ s ∧ ‖y‖ ≤ ρ
    · have hθc : Continuous (θ T) := Real.continuous_exp.comp
        (continuous_iff_continuousAt.2 fun t => (hφ T h.1 t).continuousAt).neg
      have hy' : Continuous fun t => θ T t • y t := hθc.smul y.continuous
      have hcont : Continuous (n T y) := (hθc.inv₀ fun t => (hθ0 T t).ne').smul
        (((hGc.comp (continuous_id.prodMk ((P T).continuous.add hy'))).sub
          (hGc.comp (continuous_id.prodMk (P T).continuous))).sub
          ((hDc.comp (continuous_id.prodMk (P T).continuous)).clm_apply hy'))
      refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (K * ρ * ‖y‖) fun t => ?_,
        fun _ _ t => rfl⟩
      have h' := hquad h.1 (z := 0) h.2 (by simpa using (norm_nonneg y).trans h.2) t
      simpa [n, hf0] using h'
    · exact ⟨0, fun hT hy => absurd ⟨hT, hy⟩ h⟩
  choose N hN using hN
  have hN0 : ∀ T ∈ s, N T 0 = 0 := fun T hT => BoundedContinuousFunction.ext fun t => by
    rw [hN T 0 hT (by simpa using (mul_nonneg (by linarith) (norm_nonneg (a T))).trans (ha T hT)) t]
    simp [n, hf0]
  obtain ⟨w, hw⟩ := exists_correctedFamily B Q a N hc hlow hex hN0 (L := K * ρ) (ρ := ρ)
    (fun T hT y z hy hz => (BoundedContinuousFunction.norm_le
      (by have := (norm_nonneg y).trans hy; positivity)).2 fun t => by
        simpa [hN T y hT hy t, hN T z hT hz t] using hquad hT hy hz t) hsmall ha
  have hinv : ∀ T t, Real.exp (φ T t) * θ T t = 1 := fun T t => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hiff : ∀ T ∈ s, ∀ u : ℝ →ᵇ H, ‖u‖ ≤ ρ →
      (IsWeakPath i A (B T) ⇑(-(a T + N T u)) u ↔
        IsWeakPath i A 0 (fun t => g T t - G t (P T t + θ T t • u t) -
          E t (P T t) (θ T t • u t)) fun t => P T t + θ T t • u t) := by
    intro T hT u hu
    have hNu : ∀ t, θ T t • N T u t = f T t (θ T t • u t) := fun t => by
      rw [hN T u hT hu t, smul_inv_smul₀ (hθ0 T t).ne']
    have hsupp' : ∀ t, θ T t • a T t = a T t := fun t => by
      conv_lhs => rw [← hsupp T hT t, smul_smul, mul_comm, hinv, one_smul]
    constructor <;> intro h
    · have hd : ∀ t, HasDerivAt (θ T) (θ T t * -d T t) t := fun t => (hφ T hT t).neg.exp
      convert (hP T hT).add ((h.timeSmul hd).change 0) using 1
      · funext t
        simp [hB T hT t, smul_add, smul_sub, hNu, hsupp', f, smul_smul]
        module
      · rfl
    · have hd : ∀ t, HasDerivAt (fun t => Real.exp (φ T t)) (Real.exp (φ T t) * d T t) t :=
        fun t => (hφ T hT t).exp
      convert ((h.sub (hP T hT)).timeSmul hd).change (⇑(B T)) using 1
      · funext t
        have hcancel : Real.exp (φ T t) * d T t * θ T t = d T t := by
          rw [mul_right_comm, hinv, one_mul]
        have e : N T u t = Real.exp (φ T t) • f T t (θ T t • u t) := by
          rw [← hNu t, smul_smul, hinv, one_smul]
        simp [hB T hT t, e, f, smul_sub, smul_smul, hinv, hcancel]
        simp only [hsupp T hT t]
        module
      · funext t
        simp [smul_smul, hinv]
  refine ⟨w, fun T hT => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw T hT
  refine ⟨(hiff T hT _ (h3.trans (ha T hT))).1 h1, h2, h3,
    fun u hu hu' hQ => h4 u hu ((hiff T hT u hu).2 hu') hQ, fun T' hT' η hη => ?_⟩
  have hb' : ‖w T'‖ ≤ ρ := (hw T' hT').2.2.1.trans (ha T' hT')
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  have hNd : ‖N T (w T') - N T' (w T')‖ ≤
      2 * (K * ‖P T - P T'‖) * ‖w T'‖ + 2 * K * ‖w T'‖ ^ 2 * η := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hN T _ hT hb' t, hN T' _ hT' hb' t]
    have hy := ((w T').norm_coe_le_norm t).trans hb'
    have hwt := (w T').norm_coe_le_norm t
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((θ T t)⁻¹ • f T' t (θ T t • w T' t)) _).trans
      (add_le_add ?_ ((norm_scaled_sub_scaled_le (hθ0 T t) (hθ1 hT t) (hθ0 T' t) (hθ1 hT' t)
        (hf hT' t) (hf0 T' t) hy hK0).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwt 2) (by positivity))
          (hη t) (abs_nonneg _) (by positivity))))
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg (hθ0 T t).le,
      inv_mul_le_iff₀ (hθ0 T t)]
    refine (norm_taylorTerm_sub_taylorTerm_le (hGd t) (hGd t) (κ := K * ‖P T - P T'‖) (ρ := ρ)
      (fun x hx => (hGK t _ _ (hin hT t (hx.trans hρ1)) (hin hT' t (hx.trans hρ1))).trans
        (mul_le_mul_of_nonneg_left (by simpa using (P T - P T').norm_coe_le_norm t) hK0))
      ?_).trans ?_
    · rw [norm_smul, Real.norm_of_nonneg (hθ0 T t).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 hT t)).trans hy
    · rw [norm_smul, Real.norm_of_nonneg (hθ0 T t).le, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwt (by positivity)) (hθ0 T t).le
  refine (h5 T' hT').trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  nlinarith

end FarTopology.InstantonClosed

end
