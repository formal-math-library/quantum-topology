/-
The spinors of monopoles near a generator are large off its lines, for a path of exact fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathVacuum
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# Monopoles near a generator are large off its lines

For large perturbations along the fields of a path the spinor of a monopole near a generator is
large off the lines of the generator, and it is nearly parallel there. So it works like a mass in
the linearised equations, with one bound for the whole path.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_add_norm_spinorDeriv_le_of_isMildPath`
-/

open HeegaardFloer Set SymmetricProductSpace
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The derivatives of a spinor along a frame, for the trivial connection on the frame. -/
private theorem norm_spinorDeriv_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {A : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]} {y : Y} {S D : ℝ}
    (hS : ∀ k, ‖spinCoeff he k y‖ ≤ S) (hD : ∀ k, ‖baseConnection he u k y‖ ≤ D) :
    ∑ k, ‖VortexSurface.spinorDeriv he u (fun _ p => imQ (A p)) (fun _ => φ) 0 y
      (VortexSurface.unit k)‖ ≤ 3 * (gradientNorm he u (fun _ => A) (fun _ => φ) 0 y +
        (S + D) * ‖φ y‖) := by
  have h0 : VortexSurface.spinorDeriv he u (fun _ p => imQ (A p)) (fun _ => φ) 0 y
      (VortexSurface.unit 0) = 0 := by
    rw [VortexSurface.spinorDeriv, VortexSurface.pathDeriv_unit_zero, deriv_const,
      real_inner_comm, (VortexSurface.inner_unit_left _).1, imQ_re]
    simp
  have h1 (k : Fin 3) : VortexSurface.spinorDeriv he u (fun _ p => imQ (A p)) (fun _ => φ) 0 y
      (VortexSurface.unit k.succ) = covariantPath he u (fun _ => A) (some k) (fun _ => φ) 0 y -
        ((1 / 2 : ℝ) • spinCoeff he k y * φ y + φ y * baseConnection he u k y) := by
    have h2 : ⟪imQ (A y), VortexSurface.unit k.succ⟫ = A y k := by
      rw [real_inner_comm]
      obtain ⟨-, h3, h4, h5⟩ := VortexSurface.inner_unit_left (imQ (A y))
      fin_cases k
      exacts [h3, h4, h5]
    rw [VortexSurface.spinorDeriv, VortexSurface.pathDeriv_unit_succ, h2, covariantPath, leftForm,
      rightForm, mul_sub, mul_smul_comm]
    simp only [FurtherProofs.MonopoleKnot.pathDeriv]
    module
  have h2 (k : Fin 3) : ‖VortexSurface.spinorDeriv he u (fun _ p => imQ (A p)) (fun _ => φ) 0 y
      (VortexSurface.unit k.succ)‖ ≤ gradientNorm he u (fun _ => A) (fun _ => φ) 0 y +
        (S + D) * ‖φ y‖ := by
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add (norm_covariantPath_le _ _ _)
      ((norm_add_le _ _).trans ?_))
    rw [smul_mul_assoc, norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num), add_mul,
      mul_comm ‖φ y‖]
    have h3 := mul_le_mul_of_nonneg_right (hS k) (norm_nonneg (φ y))
    have h4 : 0 ≤ ‖spinCoeff he k y‖ * ‖φ y‖ := by positivity
    exact add_le_add (by linarith) (mul_le_mul_of_nonneg_right (hD k) (norm_nonneg _))
  rw [Fin.sum_univ_succ, h0, norm_zero, zero_add]
  exact (Finset.sum_le_card_nsmul _ _ _ fun k _ => h2 k).trans_eq (by simp [mul_add])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n : M → Fin 3 → ℝ} {G : ℝ → ExactField o} {S : Type*}
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L E μ ε C : ℝ} {F : PlugField o ι a b c thin T L} {A K : Set M} {W : ℝ → M → Fin 3 → ℝ}
  {τ : ℝ → M → Fin 3 → Fin 3 → ℝ} {y : SymmetricProductSpace S g} {k : ℕ} {σ : M → ℍ[ℝ]}

/-- **Off the lines of a generator** the spinor of a solution near it is large and nearly parallel,
with one bound for all fields of a path. -/
theorem PlugField.exists_add_norm_spinorDeriv_le_of_isMildPath (hD : IsPlugDiagram a b c T)
    (hG : IsMildPath G) (h : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (G s) E μ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))
    (hε : F.IsFine ε) (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hσ : Continuous σ) (hσ0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ γ, (G s).IsTrajectory γ →
      (∃ p ∈ points y, F.page (p, 3 / 2) ∈ range γ) ∨ k ≠ 0 ∧ F.winding (γ 0) = 0 → σ (γ 0) = 0)
    (hK : IsCompact K) (hK0 : ∀ z ∈ K, σ z ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, (G s).field z ≠ 0) :
    ∃ c D R, 0 < c ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ R, ∀ x,
      IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
      VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ C → F.HasLabel n ε y k x →
          ∀ z ∈ K, ‖x.2 z‖ ≤ D ∧ c * r + ∑ k, ‖VortexSurface.spinorDeriv (G s).isFrame
            (fun y => (G s).vector (n y) y) (fun _ p => imQ (x.1 p)) (fun _ => √r • x.2) 0 z
              (VortexSurface.unit k)‖ ≤ r * ‖x.2 z‖ ^ 2 := by
  have hv := hG.isSmoothFunctionFamily_field
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hn1
  have hd (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction (G s).isFrame fun y => (G s).vector (n y) y) := by rwa [hdir]
  have hd1 (s : ℝ) (y : M) : direction (G s).isFrame (fun y => (G s).vector (n y) y) y ⬝ᵥ
      direction (G s).isFrame (fun y => (G s).vector (n y) y) y = 1 := by rw [hdir, hn1]
  -- the bounds for the path
  obtain ⟨κ, hκ, h1⟩ := exists_norm_sq_spinor_le_sqrt_family (he := fun s => (G s).isFrame)
    (u := fun s y => (G s).vector (n y) y) (b := 0) hG.isFrameFamily hd hd1
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hv (isSmoothFunctionFamily_const contMDiff_const)
  obtain ⟨V, hV, hvV⟩ := exists_norm_le_of_isCompact (ι := Unit)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun _ =>
      (show IsSmoothFunctionFamily fun s y => imQ ((G s).field y) from imQCLM.contMDiff.comp hv)
  obtain ⟨S, hS0, hS⟩ := exists_norm_le_of_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (hG.isFrameFamily.spinCoeff fun s => (G s).isFrame)
  have hN : IsSmoothFunctionFamily fun s y =>
      imQ (direction (G s).isFrame (fun y => (G s).vector (n y) y) y) := by
    simp only [hdir]
    exact isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn)
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_le_of_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (f := fun k s => baseConnection (G s).isFrame (fun y => (G s).vector (n y) y) k) fun k =>
      (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (hG.isFrameFamily.frameDeriv hN k) hN).const_smul (-(1 / 2))
  obtain ⟨c₁, hc₁, hc⟩ := (isCompact_Icc.prod hK).exists_forall_le' (a := 0)
    (f := fun q : ℝ × M => √((G q.1).field q.2 ⬝ᵥ (G q.1).field q.2))
    (hv.continuous.dotProduct hv.continuous).sqrt.continuousOn fun q hq =>
      Real.sqrt_pos.2 (Matrix.dotProduct_self_star_pos_iff.2 ((hK0 _ hq.2).2 _ hq.1))
  obtain ⟨ρ, hρ, hρσ⟩ := hK.exists_forall_le' (a := 0) hσ.norm.continuousOn
    fun z hz => norm_pos_iff.2 (hK0 z hz).1
  obtain ⟨R₁, hR₁⟩ := exists_le_norm_sq_add_of_isMildPath (C := C) hD hG h hn hn1 hW hε hy hσ hσ0
    (lt_min hρ (by positivity : 0 < c₁ / 4))
  obtain ⟨R₂, hR₂⟩ := exists_gradientNorm_sq_le_of_isMildPath (C := C) hD hG h hn hn1 hW hε hy hσ
    hσ0 (by positivity : 0 < (c₁ / 24) ^ 2) hK hK0
  set D := V + κ + 1
  refine ⟨c₁ / 4, D, max (max R₁ R₂) (max 1 ((24 * ((S + Q) * D) / c₁) ^ 2)), by positivity,
    fun s hs r hr x hx hE hl z hz => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨⟨hr1, hr2⟩, hr3, hr4⟩ := hr
  have hr0 : 0 < r := by linarith
  have hrr := Real.mul_self_sqrt hr0.le
  have hφ : IsSmoothFunctionFamily fun _ : ℝ => x.2 := hx.smooth.2
  -- the size of the spinor
  have h2 : ‖x.2 z‖ ≤ D := by
    obtain ⟨B, -, hB⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
      (hφ.contMDiff 0).continuous
    have h3 := h1 s hs r hr3 _ B hx (fun _ => hB ()) 0 z
    have h4 := hvV () s hs z
    rw [norm_imQ_eq] at h4
    have h5 := mul_le_of_le_one_right hκ.le
      (Real.rpow_le_one_of_one_le_of_nonpos hr3 (by norm_num : -(1 / 3) ≤ (0 : ℝ)))
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith
  have h3 : c₁ ≤ ‖x.2 z‖ ^ 2 + c₁ / 4 := (hc (s, z) ⟨hs, hz⟩).trans
    ((hR₁ s hs r hr1 x hx hE hl z ((min_le_left _ _).trans (hρσ z hz))).trans
      (add_le_add_right (min_le_right _ _) _))
  -- the derivative
  have h4 : gradientNorm (G s).isFrame (fun y => (G s).vector (n y) y) (fun _ => x.1)
      (fun _ => x.2) 0 z ≤ c₁ / 24 * √r := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hr0.le]
    exact hR₂ s hs r hr2 x hx hE hl z hz
  have h5 : (S + Q) * D ≤ c₁ / 24 * √r := by
    have := Real.abs_le_sqrt hr4
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hc₁] at this
    linarith
  refine ⟨h2, ?_⟩
  have h6 := norm_spinorDeriv_le (A := x.1) (φ := √r • x.2) (fun k => hS k s hs z)
    fun k => hQ k s hs z
  have h7 : gradientNorm (G s).isFrame (fun y => (G s).vector (n y) y) (fun _ => x.1)
      (fun _ => √r • x.2) 0 z = √r * gradientNorm (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun _ => x.1) (fun _ => x.2) 0 z := by
    have h8 (i : Option (Fin 3)) : covariantPath (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun _ => x.1) i (fun _ => √r • x.2) 0 z = √r • covariantPath (G s).isFrame
          (fun y => (G s).vector (n y) y) (fun _ => x.1) i (fun _ => x.2) 0 z :=
      congrFun₂ (covariantPath_const_smul (√r) i hφ) 0 z
    simp only [gradientNorm, h8, norm_smul, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg (by simp)]
  rw [h7, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by simp), mul_left_comm (S + Q)] at h6
  have h8 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg r)
  have h9 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2
    (add_nonneg hS0 hQ0)).trans h5) (Real.sqrt_nonneg r)
  have h10 : √r * (c₁ / 24 * √r) = c₁ / 24 * r := by
    rw [mul_left_comm, hrr]
  have h11 := mul_le_mul_of_nonneg_left h3 hr0.le
  rw [h10] at h8 h9
  linarith [mul_pos hc₁ hr0]

end SeibergWitten.HeegaardPlug
