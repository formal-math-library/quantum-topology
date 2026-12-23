/-
Bordered equations on the cylinder, glued.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedGreen

/-!
# Glueing bordered equations

A border adds unknowns `p`, which enter the equation through a map `Ψ`, and equations
`Q v + M p = y`.  Two bordered pieces whose vectors are small beyond the middle of the neck, and
whose functions look only at their own side, give a bordered glued equation.  If the solutions of
the pieces are controlled by their data then so are the glued ones, and the glued solution for the
data of one piece is close to the solution of that piece cut off.

* `FarTopology.InstantonClosed.exists_norm_le_of_gluedBorder`: the glued bound.
* `FarTopology.InstantonClosed.norm_sub_step_le`: the glued solution near that of one piece.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H P P' Y Y' : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A A₀ : ℝ → S →ₗ[ℝ] H}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  {B B₀ : ℝ →ᵇ (H →L[ℝ] H)} {χ d : ℝ → ℝ} {κ η : ℝ}
  {Ψ : P →L[ℝ] (ℝ →ᵇ H)} {Ψ' : P' →L[ℝ] (ℝ →ᵇ H)} {Q : (ℝ →ᵇ H) →L[ℝ] Y} {M : P →L[ℝ] Y}

/-- A path times a step, as a bounded continuous path. -/
theorem exists_smul_step (hχ : ∀ t, HasDerivAt χ (d t) t) (hI : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (v : ℝ →ᵇ H) : ∃ w : ℝ →ᵇ H, (∀ t, w t = χ t • v t) ∧ ‖w‖ ≤ ‖v‖ := by
  have hb : ∀ t, ‖χ t • v t‖ ≤ ‖v‖ := fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hI t).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hI t).2).trans (v.norm_coe_le_norm t)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
      ((continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt).smul v.continuous) ‖v‖ hb,
    fun t => rfl, BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg v) hb⟩

/-- On the side of one piece a glued solution is controlled by the data and by small multiples of
itself. -/
theorem norm_step_le {c : ℝ} (hc : 0 ≤ c)
    (hpiece : ∀ (f v : ℝ →ᵇ H) (p : P), IsWeakPath i A₀ B₀ ⇑(f - Ψ p) v →
      ‖v‖ + ‖p‖ ≤ c * (‖f‖ + ‖Q v + M p‖))
    (hχ : ∀ t, HasDerivAt χ (d t) t) (hdc : Continuous d) (hI : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hA : ∀ t, χ t ≠ 0 → A₀ t = A t) (hκ : ∀ t, |d t| + χ t * ‖B₀ t - B t‖ ≤ κ) (hη : 0 ≤ η)
    (hΨ : ∀ p t, χ t ≠ 1 → ‖Ψ p t‖ ≤ η * ‖p‖) (hΨ' : ∀ p t, χ t ≠ 0 → ‖Ψ' p t‖ ≤ η * ‖p‖)
    (hQ : ∀ v w : ℝ →ᵇ H, (∀ t, χ t = 1 → v t = w t) → Q v = Q w)
    {f v : ℝ →ᵇ H} {p : P} {p' : P'} (hv : IsWeakPath i A B ⇑(f - Ψ p - Ψ' p') v) :
    ∃ w : ℝ →ᵇ H, (∀ t, w t = χ t • v t) ∧
      ‖w‖ + ‖p‖ ≤ c * (‖f‖ + ‖Q v + M p‖ + η * (‖p‖ + ‖p'‖) + κ * ‖v‖) := by
  obtain ⟨w, hw, -⟩ := exists_smul_step hχ hI v
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  let g : ℝ → H := fun t => χ t • f t + (1 - χ t) • Ψ p t - χ t • Ψ' p' t +
    (d t • v t + χ t • ((B₀ t - B t) (v t)))
  have hgc : Continuous g := by fun_prop
  have hgb : ∀ t, ‖g t‖ ≤ ‖f‖ + η * (‖p‖ + ‖p'‖) + κ * ‖v‖ := fun t => by
    have h1 : ‖(1 - χ t) • Ψ p t‖ ≤ η * ‖p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hI t).2)]
      rcases eq_or_ne (χ t) 1 with h | h
      · rw [h, sub_self, zero_mul]
        positivity
      · exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hI t).1)).trans (hΨ p t h)
    have h2 : ‖χ t • Ψ' p' t‖ ≤ η * ‖p'‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hI t).1]
      rcases eq_or_ne (χ t) 0 with h | h
      · rw [h, zero_mul]
        positivity
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hI t).2).trans (hΨ' p' t h)
    have h3 : ‖d t • v t + χ t • ((B₀ t - B t) (v t))‖ ≤ κ * ‖v‖ := by
      refine (norm_add_le _ _).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (hκ t) (norm_nonneg v)))
      rw [add_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hI t).1, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ((B₀ t - B t).le_of_opNorm_le_of_le le_rfl
          (v.norm_coe_le_norm t)) (hI t).1)
    have h0 : ‖χ t • f t‖ ≤ ‖f‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hI t).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hI t).2).trans (f.norm_coe_le_norm t)
    exact (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le h0 h1) h2) h3).trans_eq
      (by ring)
  let G := BoundedContinuousFunction.ofNormedAddCommGroup g hgc _ hgb
  have hweak : IsWeakPath i A₀ B₀ ⇑(G - Ψ p) w := by
    convert IsWeakPath.congr_operator ((hv.timeSmul hχ).change (⇑B₀)) (A := A₀)
      (fun t => (eq_or_ne (χ t) 0).imp (fun h0 => by rw [h0, zero_smul]) (hA t)) using 1
    · funext t
      show g t - Ψ p t = _
      simp only [g, BoundedContinuousFunction.coe_sub, Pi.sub_apply, map_smul, smul_sub, sub_smul,
        one_smul]
      abel
    · funext t
      exact hw t
  refine ⟨w, hw, (hpiece G w p hweak).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  rw [hQ w v fun t ht => by rw [hw t, ht, one_smul]]
  have hG : ‖G‖ ≤ ‖f‖ + η * (‖p‖ + ‖p'‖) + κ * ‖v‖ :=
    (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hgb 0))).2 hgb
  linarith

/-- **The glued bordered equation is bounded below.**  The constant depends only on that of the
pieces. -/
theorem exists_norm_le_of_gluedBorder {c : ℝ} (hc : 0 ≤ c) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧ ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
      (Q' : (ℝ →ᵇ H) →L[ℝ] Y') (M : P →L[ℝ] Y) (M' : P' →L[ℝ] Y'),
      (∀ (f v : ℝ →ᵇ H) p, IsWeakPath i A₀ B₀ ⇑(f - Ψ p) v → ‖v‖ + ‖p‖ ≤ c * (‖f‖ + ‖Q v + M p‖)) →
      (∀ (f v : ℝ →ᵇ H) p, IsWeakPath i A₁ B₁ ⇑(f - Ψ' p) v →
        ‖v‖ + ‖p‖ ≤ c * (‖f‖ + ‖Q' v + M' p‖)) →
      (∀ t, t ≤ L → A t = A₀ t) → (∀ t, -L ≤ t → A t = A₁ t) →
      (∀ t, t ≤ L → ‖B t - B₀ t‖ ≤ ε) → (∀ t, -L ≤ t → ‖B t - B₁ t‖ ≤ ε) →
      (∀ p t, -L ≤ t → ‖Ψ p t‖ ≤ η * ‖p‖) → (∀ p t, t ≤ L → ‖Ψ' p t‖ ≤ η * ‖p‖) →
      (∀ v w : ℝ →ᵇ H, (∀ t, t ≤ -L → v t = w t) → Q v = Q w) →
      (∀ v w : ℝ →ᵇ H, (∀ t, L ≤ t → v t = w t) → Q' v = Q' w) →
      ∀ (f v : ℝ →ᵇ H) p p', IsWeakPath i A B ⇑(f - Ψ p - Ψ' p') v →
        ‖v‖ + ‖p‖ + ‖p'‖ ≤ 4 * c * (‖f‖ + ‖Q v + M p‖ + ‖Q' v + M' p'‖) := by
  obtain ⟨C, hC, hsteps⟩ := exists_slowSteps
  set L₀ := 16 * c * C + 1 with hL₀
  have hL₀0 : 0 < L₀ := by positivity
  set ε := 1 / (16 * c + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hk : c * (C / L₀) ≤ 1 / 16 := by
    rw [mul_div_assoc', div_le_iff₀ hL₀0]
    linarith
  have hkε : c * ε ≤ 1 / 16 := by
    rw [hε, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨L₀ + 1, ε, ε, by linarith, hε0, hε0,
    fun A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' h₀ h₁ hA₀ hA₁ hn₀ hn₁ hΨ hΨ' hQ hQ' f v p p' hv => ?_⟩
  obtain ⟨χ, d, hχ, hdc, hI, hd, hone₀, hzero₀, hone₁, hzero₁⟩ := hsteps L₀ hL₀0
  have hκ : ∀ j t (X : H →L[ℝ] H), (χ j t ≠ 0 → ‖X‖ ≤ ε) →
      |d j t| + χ j t * ‖X‖ ≤ C / L₀ + ε := fun j t X hX => by
    refine add_le_add (hd j t) ?_
    rcases eq_or_ne (χ j t) 0 with h | h
    · rw [h, zero_mul]
      exact hε0.le
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hI j t).2).trans (hX h)
  obtain ⟨w₀, hw₀, hb₀⟩ := norm_step_le (M := M) hc h₀ (hχ 0) (hdc 0) (hI 0)
    (fun t h => (hA₀ t (not_lt.1 fun hlt => h (hzero₀ t hlt.le))).symm)
    (fun t => hκ 0 t _ fun h => (norm_sub_rev _ _).trans_le
      (hn₀ t (not_lt.1 fun hlt => h (hzero₀ t hlt.le)))) hε0.le
    (fun q t h => hΨ q t (le_trans (by linarith) (not_le.1 fun hle => h (hone₀ t hle)).le))
    (fun q t h => hΨ' q t (not_lt.1 fun hlt => h (hzero₀ t hlt.le)))
    (fun u w h => hQ u w fun t ht => h t (hone₀ t (by linarith))) hv
  have hv' : IsWeakPath i A B ⇑(f - Ψ' p' - Ψ p) v := by rwa [sub_right_comm]
  obtain ⟨w₁, hw₁, hb₁⟩ := norm_step_le (M := M') hc h₁ (hχ 1) (hdc 1) (hI 1)
    (fun t h => (hA₁ t (not_lt.1 fun hlt => h (hzero₁ t hlt.le))).symm)
    (fun t => hκ 1 t _ fun h => (norm_sub_rev _ _).trans_le
      (hn₁ t (not_lt.1 fun hlt => h (hzero₁ t hlt.le)))) hε0.le
    (fun q t h => hΨ' q t (le_trans (not_le.1 fun hle => h (hone₁ t hle)).le (by linarith)))
    (fun q t h => hΨ q t (not_lt.1 fun hlt => h (hzero₁ t hlt.le)))
    (fun u w h => hQ' u w fun t ht => h t (hone₁ t (by linarith))) hv'
  have hvb : ‖v‖ ≤ ‖w₀‖ + ‖w₁‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => by
      rcases le_total t 0 with ht | ht
      · have h := w₀.norm_coe_le_norm t
        rw [hw₀, hone₀ t (by linarith), one_smul] at h
        linarith [norm_nonneg w₁]
      · have h := w₁.norm_coe_le_norm t
        rw [hw₁, hone₁ t (by linarith), one_smul] at h
        linarith [norm_nonneg w₀]
  nlinarith [norm_nonneg v, norm_nonneg p, norm_nonneg p', norm_nonneg f,
    norm_nonneg (Q v + M p), norm_nonneg (Q' v + M' p')]

/-- **The glued solution for the data of one piece.**  Where the glued equation is bounded below
it differs little from the solution of the piece cut off by a step. -/
theorem norm_sub_step_le {Q' : (ℝ →ᵇ H) →L[ℝ] Y'} {M' : P' →L[ℝ] Y'} {K ζ : ℝ} (hK : 0 ≤ K)
    (hglued : ∀ (f v : ℝ →ᵇ H) p p', IsWeakPath i A B ⇑(f - Ψ p - Ψ' p') v →
      ‖v‖ + ‖p‖ + ‖p'‖ ≤ K * (‖f‖ + ‖Q v + M p‖ + ‖Q' v + M' p'‖))
    (hχ : ∀ t, HasDerivAt χ (d t) t) (hdc : Continuous d) (hI : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hA : ∀ t, χ t ≠ 0 → A t = A₀ t) (hκ : ∀ t, |d t| + χ t * ‖B t - B₀ t‖ ≤ κ)
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hΨ : ∀ p t, χ t ≠ 1 → ‖Ψ p t‖ ≤ η * ‖p‖)
    (hQ : ∀ v w : ℝ →ᵇ H, (∀ t, χ t = 1 → v t = w t) → Q v = Q w)
    (hQ' : ∀ w : ℝ →ᵇ H, (∀ t, χ t = 0 → w t = 0) → Q' w = 0)
    {f v v₀ : ℝ →ᵇ H} {p p₀ : P} {p' : P'} (hf : ∀ t, χ t ≠ 1 → ‖f t‖ ≤ ζ)
    (hv₀ : IsWeakPath i A₀ B₀ ⇑(f - Ψ p₀) v₀) (hv : IsWeakPath i A B ⇑(f - Ψ p - Ψ' p') v)
    (hp : Q v + M p = Q v₀ + M p₀) (hp' : Q' v + M' p' = 0) :
    ∃ w : ℝ →ᵇ H, (∀ t, w t = χ t • v₀ t) ∧ Q w = Q v₀ ∧
      ‖v - w‖ + ‖p - p₀‖ + ‖p'‖ ≤ K * (ζ + η * ‖p₀‖ + κ * ‖v₀‖) := by
  obtain ⟨w, hw, -⟩ := exists_smul_step hχ hI v₀
  have hQw : Q w = Q v₀ := hQ w v₀ fun t ht => by rw [hw t, ht, one_smul]
  have hQ'w : Q' w = 0 := hQ' w fun t ht => by rw [hw t, ht, zero_smul]
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  let g : ℝ → H := fun t => (1 - χ t) • f t - (1 - χ t) • Ψ p₀ t -
    (d t • v₀ t + χ t • ((B t - B₀ t) (v₀ t)))
  have hgc : Continuous g := by fun_prop
  have hgb : ∀ t, ‖g t‖ ≤ ζ + η * ‖p₀‖ + κ * ‖v₀‖ := fun t => by
    have hcut : ∀ {u : H} {r : ℝ}, 0 ≤ r → (χ t ≠ 1 → ‖u‖ ≤ r) → ‖(1 - χ t) • u‖ ≤ r :=
      fun {u r} hr hu => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hI t).2)]
        rcases eq_or_ne (χ t) 1 with h | h
        · rw [h, sub_self, zero_mul]
          exact hr
        · exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hI t).1)).trans (hu h)
    have h3 : ‖d t • v₀ t + χ t • ((B t - B₀ t) (v₀ t))‖ ≤ κ * ‖v₀‖ := by
      refine (norm_add_le _ _).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (hκ t) (norm_nonneg v₀)))
      rw [add_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hI t).1, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (v₀.norm_coe_le_norm t) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ((B t - B₀ t).le_of_opNorm_le_of_le le_rfl
          (v₀.norm_coe_le_norm t)) (hI t).1)
    exact (norm_sub_le_of_le (norm_sub_le_of_le (hcut hζ (hf t))
      (hcut (by positivity) (hΨ p₀ t))) h3).trans_eq (by ring)
  let G := BoundedContinuousFunction.ofNormedAddCommGroup g hgc _ hgb
  have hweak : IsWeakPath i A B ⇑(G - Ψ (p - p₀) - Ψ' p') ⇑(v - w) := by
    convert hv.sub (IsWeakPath.congr_operator ((hv₀.timeSmul hχ).change (⇑B)) (A := A)
      (fun t => (eq_or_ne (χ t) 0).imp (fun h0 => by rw [h0, zero_smul]) (hA t))) using 1
    · funext t
      simp only [G, g, BoundedContinuousFunction.coe_sub, Pi.sub_apply, map_sub, map_smul,
        smul_sub, sub_smul, one_smul, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      abel
    · funext t
      simp [hw t]
  refine ⟨w, hw, hQw,
    (hglued G (v - w) (p - p₀) p' hweak).trans (mul_le_mul_of_nonneg_left ?_ hK)⟩
  have h1 : Q (v - w) + M (p - p₀) = 0 := by
    rw [map_sub, map_sub, hQw, sub_add_sub_comm, hp, sub_self]
  have h2 : Q' (v - w) + M' p' = 0 := by
    rw [map_sub, hQ'w, sub_zero, hp']
  rw [h1, h2, norm_zero, norm_zero, add_zero, add_zero]
  exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hgb 0))).2 hgb

end FarTopology.InstantonClosed

end
