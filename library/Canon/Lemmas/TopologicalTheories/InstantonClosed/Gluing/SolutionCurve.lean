/-
The curve of solutions of an equation on the cylinder through a solution of index one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CorrectedFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ReadingChart

/-!
# The curve of solutions through a solution

Let the linearisation of an equation on the cylinder at a solution, bordered by one functional,
have a bounded solution operator, let small solutions nearby map to a space with a reading which
is the functional to first order, and let a point near the image of the solution be the image of a
small solution as soon as their readings agree.  Then the small solutions form a curve in the
space: continuous, injective, with small pieces neighbourhoods, moving along the bordered kernel
vector, and with bordered linearisations which are again uniquely solvable.

* `FarTopology.InstantonClosed.exists_borderedInverse_near`: nearby bordered equations.
* `FarTopology.InstantonClosed.exists_solutionCurve`: the curve.
* `FarTopology.InstantonClosed.exists_solutionCurve_slice`: the curve in a subspace of paths, as
  for a kernel of higher dimension bordered by further functionals held at zero.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- **Nearby bordered equations**: a uniquely solvable bordered equation stays so when the term
of order zero changes by less than half the inverse of the bound of its solution operator, also
on a subspace of paths. -/
theorem exists_borderedInverse_near_slice {B B' : ℝ →ᵇ (H →L[ℝ] H)} {Q : (ℝ →ᵇ H) →L[ℝ] Y}
    {K : Submodule ℝ (ℝ →ᵇ H)} {R : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H)}
    (hR : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ v ∈ K ∧ Q v = w.2) ↔ v = R w)
    (hsmall : ‖B' - B‖ * ‖R‖ ≤ 1 / 2) :
    ∃ R' : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H),
      ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B' w.1 v ∧ v ∈ K ∧ Q v = w.2) ↔ v = R' w := by
  set E : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × Y :=
    ContinuousLinearMap.inl ℝ (ℝ →ᵇ H) Y ∘L mulOp (B' - B) ∘L R
  have hlt : ‖-E‖ < 1 := by
    rw [ContinuousLinearMap.opNorm_neg]
    refine (E.opNorm_le_bound (by positivity) fun w => ?_).trans_lt
      (hsmall.trans_lt (by norm_num))
    show ‖((mulOp (B' - B) (R w), 0) : (ℝ →ᵇ H) × Y)‖ ≤ _
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), mul_assoc]
    exact ((mulOp (B' - B)).le_opNorm _).trans
      (mul_le_mul (norm_mulOp_le _) (R.le_opNorm _) (norm_nonneg _) (norm_nonneg (B' - B)))
  set U := Units.oneSub (-E) hlt
  have hU : ∀ z, (U : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × Y) z = z + E z := fun z => by simp [U]
  set V : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × Y := ↑U⁻¹
  have hV : ∀ w, V w + E (V w) = w := fun w => by
    rw [← hU, ← mul_apply_eq_comp, U.mul_inv, one_apply_eq_self]
  refine ⟨R ∘L V, fun w v => ⟨fun ⟨hv, hK, hQ⟩ => ?_, ?_⟩⟩
  · have h : IsWeakPath i A B ⇑(w.1 - mulOp (B' - B) v) v := by
      convert hv.change (⇑B) using 1
      funext t
      simp
      abel
    have h' := (hR (w.1 - mulOp (B' - B) v, w.2) v).1 ⟨h, hK, hQ⟩
    set z : (ℝ →ᵇ H) × Y := (w.1 - mulOp (B' - B) v, w.2)
    have hz : (U : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × Y) z = w := by
      rw [hU]
      refine Prod.ext ?_ ?_
      · show w.1 - mulOp (B' - B) v + mulOp (B' - B) (R z) = w.1
        rw [← h', sub_add_cancel]
      · show w.2 + 0 = w.2
        rw [add_zero]
    show v = R (V w)
    rw [← hz, ← mul_apply_eq_comp, U.inv_mul, one_apply_eq_self]
    exact h'
  · rintro rfl
    obtain ⟨h1, hK, h2⟩ := (hR (V w) _).2 rfl
    have hw := hV w
    refine ⟨?_, hK, h2.trans ?_⟩
    · show IsWeakPath i A B' w.1 (R (V w))
      convert h1.change (⇑B') using 1
      funext t
      have h := congrArg (fun z : (ℝ →ᵇ H) × Y => z.1 t) hw
      simpa [E] using h.symm
    · simpa [E] using congrArg Prod.snd hw

/-- **Nearby bordered equations**: a uniquely solvable bordered equation stays so when the term
of order zero changes by less than half the inverse of the bound of its solution operator. -/
theorem exists_borderedInverse_near {B B' : ℝ →ᵇ (H →L[ℝ] H)} {Q : (ℝ →ᵇ H) →L[ℝ] Y}
    {R : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H)}
    (hR : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = R w)
    (hsmall : ‖B' - B‖ * ‖R‖ ≤ 1 / 2) :
    ∃ R' : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H),
      ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B' w.1 v ∧ Q v = w.2) ↔ v = R' w := by
  simpa using exists_borderedInverse_near_slice (K := ⊤) (by simpa using hR) hsmall

variable {X : Type*} [TopologicalSpace X]

/-- **The curve of solutions** through a solution with uniquely solvable bordered linearisation,
in a space to which nearby solutions map with a reading that is the functional to first order,
within a subspace of paths. -/
theorem exists_solutionCurve_slice {G : ℝ → H → H} (p : ℝ →ᵇ H) (B : ℝ →ᵇ (H →L[ℝ] H))
    (Q : (ℝ →ᵇ H) →L[ℝ] ℝ) (S₀ : Submodule ℝ (ℝ →ᵇ H))
    {R : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)} {K r ρ₀ : ℝ} (hK0 : 0 ≤ K)
    (hρ₀ : 0 < ρ₀) (hp : IsWeakPath i A 0 (fun t => -G t (p t)) p)
    (hB : ∀ t, B t = fderiv ℝ (G t) (p t)) (hGd : ∀ t, Differentiable ℝ (G t))
    (hGc : Continuous (Function.uncurry G))
    (hfc : Continuous (Function.uncurry fun t x => fderiv ℝ (G t) x))
    (hGK : ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K * ‖x - y‖)
    (hr : ‖p‖ + 1 ≤ r)
    (hR : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ v ∈ S₀ ∧ Q v = w.2) ↔ v = R w)
    (Θ : (ℝ →ᵇ H) → X)
    (hΘ : ContinuousOn Θ
      {v | ‖v‖ ≤ ρ₀ ∧ v ∈ S₀ ∧ IsWeakPath i A 0 (fun t => -G t (p t + v t)) fun t => p t + v t})
    (g : X → ℝ) (hg : ContinuousAt g (Θ 0))
    (hread : ∀ η > 0, ∃ ρ > 0, ∀ v v' : ℝ →ᵇ H, ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ → v ∈ S₀ → v' ∈ S₀ →
      IsWeakPath i A 0 (fun t => -G t (p t + v t)) (fun t => p t + v t) →
      IsWeakPath i A 0 (fun t => -G t (p t + v' t)) (fun t => p t + v' t) →
      |g (Θ v) - g (Θ v') - Q (v - v')| ≤ η * ‖v - v'‖)
    (hiso : ∀ᶠ y in 𝓝 (Θ 0), ∀ v : ℝ →ᵇ H, ‖v‖ ≤ ρ₀ → v ∈ S₀ →
      IsWeakPath i A 0 (fun t => -G t (p t + v t)) (fun t => p t + v t) → g y = g (Θ v) →
        y = Θ v) :
    ∃ (v : ℝ → ℝ →ᵇ H) (σ C : ℝ), 0 < σ ∧ 0 ≤ C ∧
      ContinuousOn (fun t => Θ (v (σ * t))) (Icc (-1) 1) ∧
      InjOn (fun t => Θ (v (σ * t))) (Icc (-1) 1) ∧ v 0 = 0 ∧
      (∀ ε > 0, (fun t => Θ (v (σ * t))) '' Ioo (-ε) ε ∈ 𝓝 (Θ 0)) ∧
      ∀ s, |s| ≤ σ → ‖v s‖ ≤ ρ₀ ∧ v s ∈ S₀ ∧
        IsWeakPath i A 0 (fun t => -G t (p t + v s t)) (fun t => p t + v s t) ∧ Q (v s) = s ∧
        (∃ (B' : ℝ →ᵇ (H →L[ℝ] H)) (R' : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)),
          (∀ t, B' t = fderiv ℝ (G t) (p t + v s t)) ∧
          ∀ w (u : ℝ →ᵇ H), (IsWeakPath i A B' w.1 u ∧ u ∈ S₀ ∧ Q u = w.2) ↔ u = R' w) ∧
        ∀ s', |s'| ≤ σ → ‖v s' - v s‖ ≤ C * |s' - s| ∧
          ‖v s' - v s - (s' - s) • R (0, 1)‖ ≤ C * (|s| + |s'|) * |s' - s| := by
  obtain ⟨ρ₁, hρ₁, hread⟩ := hread (1 / (4 * (‖R‖ + 1))) (by positivity)
  set c := ‖R‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  have hRw : ∀ w, ‖R w‖ ≤ c * ‖w‖ := fun w => (R.le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg w))
  set ρ := min (min 1 ρ₀) (min ρ₁ (1 / (4 * c ^ 2 * (K + 1)))) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min one_pos hρ₀) (lt_min hρ₁ (by positivity))
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρK : K * ρ * c ^ 2 * 4 ≤ 1 := by
    have h : ρ ≤ 1 / (4 * c ^ 2 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [mul_nonneg (mul_nonneg hρ0.le (sq_nonneg c)) hK0]
  have hcK : c * (K * ρ) ≤ 1 / 2 := by
    have h1 : K * ρ * c ≤ K * ρ * c ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg R]) (by positivity)
    linarith
  have hin : ∀ t {x : H}, ‖x‖ ≤ 1 → ‖p t + x‖ ≤ r := fun t {x} hx =>
    ((norm_add_le _ _).trans (add_le_add (p.norm_coe_le_norm t) hx)).trans hr
  let g₀ : (ℝ →ᵇ H) → ℝ → H := fun y t =>
    G t (p t + y t) - G t (p t) - fderiv ℝ (G t) (p t) (y t)
  have hquad : ∀ {y z : ℝ →ᵇ H}, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ∀ t,
      ‖g₀ y t - g₀ z t‖ ≤ K * ρ * ‖y - z‖ := fun {y z} hy hz t => by
    refine (norm_taylorTerm_sub_le (hGd t) hK0 (ρ := ρ) (fun x hx => hGK t x _ ?_ ?_)
      ((y.norm_coe_le_norm t).trans hy) ((z.norm_coe_le_norm t).trans hz)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (max_le ((y.norm_coe_le_norm t).trans hy)
        ((z.norm_coe_le_norm t).trans hz)) hK0) ((y - z).norm_coe_le_norm t) (norm_nonneg _)
        (mul_nonneg hK0 hρ0.le))
    · simpa using hin t (hx.trans hρ1)
    · simpa using hin t (x := 0) (by simp)
  have hN : ∀ y : ℝ →ᵇ H, ∃ n : ℝ →ᵇ H, ‖y‖ ≤ ρ → ∀ t, n t = g₀ y t := fun y => by
    by_cases h : ‖y‖ ≤ ρ
    · have hcont : Continuous (g₀ y) :=
        ((hGc.comp (continuous_id.prodMk (p.continuous.add y.continuous))).sub
          (hGc.comp (continuous_id.prodMk p.continuous))).sub
            ((hfc.comp (continuous_id.prodMk p.continuous)).clm_apply y.continuous)
      refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (K * ρ * ‖y‖) fun t => ?_,
        fun _ t => rfl⟩
      simpa [g₀] using hquad h (z := 0) (by simpa using hρ0.le) t
    · exact ⟨0, fun hy => absurd hy h⟩
  choose N₀ hN₀ using hN
  have hN₀0 : N₀ 0 = 0 := BoundedContinuousFunction.ext fun t => by
    rw [hN₀ 0 (by simpa using hρ0.le) t]
    simp [g₀]
  -- the equation in the unknowns `(f, s)`
  set D := ContinuousLinearMap.fst ℝ (ℝ →ᵇ H) ℝ
  set q := ContinuousLinearMap.snd ℝ (ℝ →ᵇ H) ℝ
  set I := ContinuousLinearMap.id ℝ ((ℝ →ᵇ H) × ℝ)
  set N : (ℝ →ᵇ H) × ℝ → ℝ →ᵇ H := fun z => N₀ (R z)
  have hRρ : ∀ z : (ℝ →ᵇ H) × ℝ, ‖z‖ ≤ ρ / c → ‖R z‖ ≤ ρ := fun z hz => by
    have h := (hRw z).trans (mul_le_mul_of_nonneg_left hz hc0.le)
    rwa [mul_div_cancel₀ _ hc0.ne'] at h
  have hsol : ∀ z : (ℝ →ᵇ H) × ℝ, ‖z‖ ≤ ρ / c → D z + N z = 0 →
      IsWeakPath i A 0 (fun t => -G t (p t + R z t)) (fun t => p t + R z t) ∧ R z ∈ S₀ ∧
        Q (R z) = z.2 := by
    intro z hz hz0
    obtain ⟨h1, hS, h2⟩ := (hR z _).2 rfl
    refine ⟨?_, hS, h2⟩
    convert hp.add (h1.change 0) using 1
    · funext t
      have h := congrArg (fun n : ℝ →ᵇ H => n t) hz0
      simp only [D, N, ContinuousLinearMap.coe_fst', BoundedContinuousFunction.coe_add,
        Pi.add_apply, BoundedContinuousFunction.coe_zero, Pi.zero_apply,
        hN₀ _ (hRρ z hz) t, g₀] at h
      simp only [Pi.add_apply, Pi.zero_apply, zero_sub, neg_apply, hB t]
      rw [eq_neg_of_add_eq_zero_left h]
      abel
    · rfl
  obtain ⟨w, σ, hσ, hw1, hw2, hw3, hw4, hw5⟩ := exists_localCurve_of_reading (c := 1)
    (L := K * ρ * c) (η := c * (1 / (4 * c))) D q I N (ρ := ρ / c) zero_le_one (by positivity)
    (fun z => rfl) (fun z => rfl) (fun z => by simp [I])
    (by simp [N, hN₀0]) (fun y z hy hz => by
      refine ((BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_)
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hN₀ _ (hRρ y hy) t,
        hN₀ _ (hRρ z hz) t, mul_assoc (K * ρ)]
      refine (hquad (hRρ y hy) (hRρ z hz) t).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← map_sub]
      exact hRw _)
    (by nlinarith)
    (fun z => Θ (R z)) (hΘ.comp R.continuous.continuousOn fun z hz =>
      ⟨(hRρ z hz.1).trans ((min_le_left _ _).trans (min_le_right _ _)), (hsol z hz.1 hz.2).2.1,
        (hsol z hz.1 hz.2).1⟩)
    g (by simpa using hg) (by positivity) (by field_simp; norm_num)
    (fun z z' hz hz0 hz' hz0' => by
      obtain ⟨h1, hS, h2⟩ := hsol z hz hz0
      obtain ⟨h3, hS', h4⟩ := hsol z' hz' hz0'
      have hle : ρ ≤ ρ₁ := (min_le_right _ _).trans (min_le_left _ _)
      have h := hread _ _ ((hRρ z hz).trans hle) ((hRρ z' hz').trans hle) hS hS' h1 h3
      rw [map_sub Q, h2, h4] at h
      refine h.trans ?_
      rw [← map_sub R, mul_comm c, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hRw _) (by positivity))
    (by
      simp only [map_zero]
      exact hiso.mono fun y hy z hz hz0 => hy _
        ((hRρ z hz).trans ((min_le_left _ _).trans (min_le_right _ _))) (hsol z hz hz0).2.1
        (hsol z hz hz0).1)
  refine ⟨fun s => R (w s), σ, 2 * c + 4 * (c * (K * ρ * c)) + 4 * (c ^ 3 * K), hσ, by positivity,
    hw1, hw2, by simp [hw3], fun ε hε => by simpa [hw3] using hw4 ε hε, fun s hs => ?_⟩
  obtain ⟨hz, hz0, hq, hlip⟩ := hw5 s hs
  obtain ⟨h1, hS, h2⟩ := hsol _ hz hz0
  refine ⟨(hRρ _ hz).trans ((min_le_left _ _).trans (min_le_right _ _)), hS, h1, h2.trans hq, ?_,
    fun s' hs' => ⟨?_, ?_⟩⟩
  · set B' : ℝ →ᵇ (H →L[ℝ] H) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => fderiv ℝ (G t) (p t + R (w s) t))
      (hfc.comp (continuous_id.prodMk (p.continuous.add (R (w s)).continuous)))
      (‖B‖ + K) fun t => by
        have h' := hGK t (p t + R (w s) t) (p t)
          (hin t (((R (w s)).norm_coe_le_norm t).trans ((hRρ _ hz).trans hρ1)))
          (by simpa using hin t (x := 0) (by simp))
        rw [add_sub_cancel_left] at h'
        refine (norm_le_norm_sub_add _ (fderiv ℝ (G t) (p t))).trans ?_
        rw [← hB t, add_comm ‖B‖]
        refine add_le_add ?_ (B.norm_coe_le_norm t)
        rw [hB t]
        exact h'.trans (mul_le_of_le_one_right hK0
          (((R (w s)).norm_coe_le_norm t).trans ((hRρ _ hz).trans hρ1)))
    obtain ⟨R', hR'⟩ := exists_borderedInverse_near_slice (B' := B') hR (by
      have hd : ‖B' - B‖ ≤ K * ρ :=
        (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => by
        rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hB t]
        show ‖fderiv ℝ (G t) (p t + R (w s) t) - _‖ ≤ _
        refine (hGK t _ _ (hin t (((R (w s)).norm_coe_le_norm t).trans ((hRρ _ hz).trans hρ1)))
          (by simpa using hin t (x := 0) (by simp))).trans ?_
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (((R (w s)).norm_coe_le_norm t).trans (hRρ _ hz)) hK0
      nlinarith [norm_nonneg R, norm_nonneg (B' - B),
        mul_le_mul_of_nonneg_right hd (norm_nonneg R),
        mul_le_mul_of_nonneg_left (show ‖R‖ ≤ c by simp [hc]) (mul_nonneg hK0 hρ0.le)])
    exact ⟨B', R', fun t => rfl, hR'⟩
  · rw [← map_sub R]
    refine (hRw _).trans ((mul_le_mul_of_nonneg_left (hlip s' hs').1 hc0.le).trans ?_)
    rw [mul_one, show c * (2 * |s' - s|) = 2 * c * |s' - s| by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (abs_nonneg _)
  · obtain ⟨hz', hz0', hq', hlip'⟩ := hw5 s' hs'
    have hs0 : |(0 : ℝ)| ≤ σ := by simpa using hσ.le
    have hsize : ∀ u, |u| ≤ σ → ‖w u‖ ≤ 2 * |u| := fun u hu => by
      simpa [hw3] using ((hw5 0 hs0).2.2.2 u hu).1
    have hdiff : w s' - w s - (s' - s) • ((0 : ℝ →ᵇ H), (1 : ℝ)) =
        (-(N₀ (R (w s')) - N₀ (R (w s))), 0) := by
      refine Prod.ext ?_ ?_
      · show (w s').1 - (w s).1 - (s' - s) • (0 : ℝ →ᵇ H) = _
        rw [smul_zero, sub_zero, show (w s').1 = _ from eq_neg_of_add_eq_zero_left hz0',
          show (w s).1 = _ from eq_neg_of_add_eq_zero_left hz0]
        show -N₀ (R (w s')) - -N₀ (R (w s)) = _
        abel_nf
      · show (w s').2 - (w s).2 - (s' - s) • (1 : ℝ) = 0
        rw [show (w s').2 = s' from hq', show (w s).2 = s from hq, smul_eq_mul, mul_one, sub_self]
    have hN' : ‖N₀ (R (w s')) - N₀ (R (w s))‖ ≤
        K * (2 * c * (|s| + |s'|)) * (2 * c * |s' - s|) := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hN₀ _ (hRρ _ hz') t,
        hN₀ _ (hRρ _ hz) t]
      have hsmall : ∀ {u}, |u| ≤ σ → ‖R (w u) t‖ ≤ 2 * c * |u| := fun {u} hu =>
        ((R (w u)).norm_coe_le_norm t).trans ((hRw _).trans
          ((mul_le_mul_of_nonneg_left (hsize u hu) hc0.le).trans_eq (by ring)))
      refine (norm_taylorTerm_sub_le (hGd t) hK0 (ρ := ρ) (fun x hx => hGK t x _ ?_ ?_)
        (((R (w s')).norm_coe_le_norm t).trans (hRρ _ hz'))
        (((R (w s)).norm_coe_le_norm t).trans (hRρ _ hz))).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hK0) ?_ (norm_nonneg _) (by positivity))
      · simpa using hin t (hx.trans hρ1)
      · simpa using hin t (x := 0) (by simp)
      · exact (hsmall hs').trans (by nlinarith [abs_nonneg s])
      · exact (hsmall hs).trans (by nlinarith [abs_nonneg s'])
      · refine (le_of_eq (by rw [← Pi.sub_apply, ← BoundedContinuousFunction.coe_sub,
          ← map_sub R])).trans (((R (w s' - w s)).norm_coe_le_norm t).trans ((hRw _).trans ?_))
        refine (mul_le_mul_of_nonneg_left (hlip s' hs').1 hc0.le).trans_eq ?_
        ring
    show ‖R (w s') - R (w s) - (s' - s) • R (0, 1)‖ ≤ _
    rw [← map_smul R, ← map_sub R, ← map_sub R, hdiff]
    refine (hRw _).trans ?_
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_neg]
    refine (mul_le_mul_of_nonneg_left hN' hc0.le).trans ?_
    have h0 : 0 ≤ (2 * c + 4 * (c * (K * ρ * c))) * ((|s| + |s'|) * |s' - s|) := by positivity
    linarith

/-- **The curve of solutions** through a solution with uniquely solvable bordered linearisation,
in a space to which nearby solutions map with a reading that is the functional to first order. -/
theorem exists_solutionCurve {G : ℝ → H → H} (p : ℝ →ᵇ H) (B : ℝ →ᵇ (H →L[ℝ] H))
    (Q : (ℝ →ᵇ H) →L[ℝ] ℝ) {R : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)} {K r ρ₀ : ℝ} (hK0 : 0 ≤ K)
    (hρ₀ : 0 < ρ₀) (hp : IsWeakPath i A 0 (fun t => -G t (p t)) p)
    (hB : ∀ t, B t = fderiv ℝ (G t) (p t)) (hGd : ∀ t, Differentiable ℝ (G t))
    (hGc : Continuous (Function.uncurry G))
    (hfc : Continuous (Function.uncurry fun t x => fderiv ℝ (G t) x))
    (hGK : ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K * ‖x - y‖)
    (hr : ‖p‖ + 1 ≤ r)
    (hR : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = R w)
    (Θ : (ℝ →ᵇ H) → X)
    (hΘ : ContinuousOn Θ
      {v | ‖v‖ ≤ ρ₀ ∧ IsWeakPath i A 0 (fun t => -G t (p t + v t)) fun t => p t + v t})
    (g : X → ℝ) (hg : ContinuousAt g (Θ 0))
    (hread : ∀ η > 0, ∃ ρ > 0, ∀ v v' : ℝ →ᵇ H, ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ →
      IsWeakPath i A 0 (fun t => -G t (p t + v t)) (fun t => p t + v t) →
      IsWeakPath i A 0 (fun t => -G t (p t + v' t)) (fun t => p t + v' t) →
      |g (Θ v) - g (Θ v') - Q (v - v')| ≤ η * ‖v - v'‖)
    (hiso : ∀ᶠ y in 𝓝 (Θ 0), ∀ v : ℝ →ᵇ H, ‖v‖ ≤ ρ₀ →
      IsWeakPath i A 0 (fun t => -G t (p t + v t)) (fun t => p t + v t) → g y = g (Θ v) →
        y = Θ v) :
    ∃ (v : ℝ → ℝ →ᵇ H) (σ C : ℝ), 0 < σ ∧ 0 ≤ C ∧
      ContinuousOn (fun t => Θ (v (σ * t))) (Icc (-1) 1) ∧
      InjOn (fun t => Θ (v (σ * t))) (Icc (-1) 1) ∧ v 0 = 0 ∧
      (∀ ε > 0, (fun t => Θ (v (σ * t))) '' Ioo (-ε) ε ∈ 𝓝 (Θ 0)) ∧
      ∀ s, |s| ≤ σ → ‖v s‖ ≤ ρ₀ ∧
        IsWeakPath i A 0 (fun t => -G t (p t + v s t)) (fun t => p t + v s t) ∧ Q (v s) = s ∧
        (∃ (B' : ℝ →ᵇ (H →L[ℝ] H)) (R' : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)),
          (∀ t, B' t = fderiv ℝ (G t) (p t + v s t)) ∧
          ∀ w (u : ℝ →ᵇ H), (IsWeakPath i A B' w.1 u ∧ Q u = w.2) ↔ u = R' w) ∧
        ∀ s', |s'| ≤ σ → ‖v s' - v s‖ ≤ C * |s' - s| ∧
          ‖v s' - v s - (s' - s) • R (0, 1)‖ ≤ C * (|s| + |s'|) * |s' - s| := by
  obtain ⟨v, σ, C, hσ, hC, h1, h2, h3, h4, h5⟩ := exists_solutionCurve_slice p B Q ⊤ hK0 hρ₀ hp
    hB hGd hGc hfc hGK hr (by simpa using hR) Θ (by simpa using hΘ) g hg (by simpa using hread)
    (by simpa using hiso)
  exact ⟨v, σ, C, hσ, hC, h1, h2, h3, h4, by simpa using h5⟩

end FarTopology.InstantonClosed

end
