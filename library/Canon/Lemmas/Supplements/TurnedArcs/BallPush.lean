/-
Pushes in a coordinate ball, and the existence of positive pushes.
-/
import Canon.Lemmas.Supplements.TurnedArcs.Basic
import Canon.Lemmas.Manifold.ImplantMapOn
import Canon.Lemmas.Skein.Relative.FlatBall

/-!
# Pushes in a coordinate ball

The translations of a coordinate ball along its third axis, cut off far out, are a push of the
manifold.  In a long flat ball along a rectangle of a relative framed link this push moves the
rectangle to its positive side.

## Main results

* `Supplements.TurnedArcs.exists_isPush_of_ball`: the translations of a coordinate ball.
* `Supplements.TurnedArcs.isPositiveAt_of_flat`: they move a flat rectangle to its positive side.
* `Supplements.TurnedArcs.exists_isPush_isPositiveAt`: the existence of positive pushes.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A push whose times are scaled is a push. -/
theorem IsPush.scale {D : ℝ × ℝ × W → W} (h : IsPush I D) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) :
    IsPush I fun p : ℝ × ℝ × W => D (p.1, p.2.1 * l p.1, p.2.2) where
  contMDiff := h.contMDiff.comp (contMDiff_fst.prodMk
    (((contMDiff_fst.comp contMDiff_snd).mul (hl.contMDiff.comp contMDiff_fst)).prodMk
      (contMDiff_snd.comp contMDiff_snd)))
  zero s x := by rw [zero_mul, h.zero]

variable [IsManifold I ∞ W] {o : Manifold.Orientation I W} {φ : EuclideanSpace ℝ (Fin 3) → W}

/-- **The translations of a coordinate ball** along its third axis, cut off far out, are a push. -/
theorem exists_isPush_of_ball [T2Space W] (hφ : ContMDiff (𝓡 3) I ∞ φ) (hinj : Function.Injective φ)
    (hpres : (Manifold.Orientation.euclidean 3).Preserves o φ) (r : ℝ) :
    ∃ D : ℝ × ℝ × W → W, IsPush I D ∧ ∀ (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)), ‖q‖ ≤ r →
      ∀ τ, D (s, τ, φ q) = φ (q + !₂[0, 0, τ]) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  let v : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  let G : ℝ × EuclideanSpace ℝ (Fin 3) → W := fun p => φ (p.2 + (χ p.2 * p.1) • v)
  have hG : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I ∞ G :=
    hφ.comp (contDiff_snd.add (((χ.contDiff.comp contDiff_snd).mul contDiff_fst).smul
      contDiff_const)).contMDiff
  have hF := Manifold.contMDiff_implantMapOn isOpen_univ
    (fun z _ => isLocalDiffeomorph_of_preserves hφ hpres z) hinj.injOn (W := univ)
    χ.hasCompactSupport (subset_univ _) (G := G) (fun v z _ => hG (v, z)) (fun τ z _ hz => by
      simp only [G, image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_smul, add_zero])
  refine ⟨fun p => Manifold.implantMapOn φ univ (fun z => G (p.2.1, z)) p.2.2,
    ⟨hF.comp contMDiff_snd, fun s x => ?_⟩, fun s q hq τ => ?_⟩
  · simp only [G, mul_zero, zero_smul, add_zero]
    exact Manifold.implantMapOn_self hinj.injOn x
  · have h1 : χ q = 1 := χ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 (hq.trans ((le_abs_self r).trans (by simp [χ]))))
    have h2 : τ • v = !₂[0, 0, τ] := by
      ext i
      fin_cases i <;> simp [v]
    simp only [Manifold.implantMapOn_apply hinj.injOn _ (mem_univ q), G, h1, one_mul, h2]

/-- The translations of a coordinate ball move a rectangle which lies flat in it to its positive
side. -/
theorem isPositiveAt_of_flat (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hpres : (Manifold.Orientation.euclidean 3).Preserves o φ) {D : ℝ × ℝ × W → W}
    (hD : ∀ (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)), ‖q‖ ≤ 5 →
      ∀ τ, D (s, τ, φ q) = φ (q + !₂[0, 0, τ])) {a : ℝ × ℝ → W} {t₀ c ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) (hflat : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3,
      φ !₂[t, y, 0] = a (t₀ + c * t, 4 * ε * y)) {s : ℝ} (hs : s ∈ Ioo (t₀ - 3 * c) (t₀ + 3 * c)) :
    IsPositiveAt o (fun p => D (p.1, p.2.1 * (4 * ε)⁻¹, p.2.2)) a s := by
  let B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => tubeScale c⁻¹ (16 * ε)⁻¹ q + !₂[-(t₀ / c), 0, 0]
  have hB : ∀ q : EuclideanSpace ℝ (Fin 3),
      B q = !₂[(q 0 - t₀) / c, q 1 / (4 * ε), q 2 / (4 * ε)] := fun q => by
    ext i
    fin_cases i
    · simp [B, tubeScale_apply]
      ring
    · simp [B, tubeScale_apply]
      ring
    · simp [B, tubeScale_apply]
      ring
  have hBs : ContDiff ℝ ∞ B := (tubeScale c⁻¹ (16 * ε)⁻¹).contDiff.add contDiff_const
  have hBo : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) B
      !₂[s, 0, 0] :=
    preservesAt_comp_tubeScale
      (F := fun q : EuclideanSpace ℝ (Fin 3) => q + !₂[-(t₀ / c), 0, 0])
      (contDiff_id.add contDiff_const) (inv_pos.2 hc) (by positivity)
      (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1
        (CoreTube.preservesAt_add_const _ _))
  refine (Manifold.Orientation.PreservesAt.comp (g := φ) (hpres _) hBo
    (hφ.mdifferentiable (by simp) _)
    (hBs.contMDiff.mdifferentiable (by simp) _)).congr_of_eventuallyEq ?_
  have hcont : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => B q i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hBs.continuous)
  have h0 : B !₂[s, 0, 0] 0 ∈ Ioo (-3 : ℝ) 3 := by
    rw [hB]
    simp only [Matrix.cons_val_zero]
    exact ⟨by rw [lt_div_iff₀ hc]; linarith [hs.1], by rw [div_lt_iff₀ hc]; linarith [hs.2]⟩
  have h1 : B !₂[s, 0, 0] 1 ∈ Ioo (-3 : ℝ) 3 := by
    rw [hB]
    simp
  filter_upwards [(hcont 0).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h0),
    (hcont 1).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h1)] with q h0 h1
  have e0 : t₀ + c * B q 0 = q 0 := by
    rw [hB]
    simp only [Matrix.cons_val_zero]
    field_simp
    ring
  have e1 : 4 * ε * B q 1 = q 1 := by
    rw [hB]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  have e2 : q 2 * (4 * ε)⁻¹ = B q 2 := by
    rw [hB]
    rfl
  have hn : ‖(!₂[B q 0, B q 1, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 5 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  simp only [Function.comp_apply, thicken]
  rw [← e0, ← e1, ← hflat _ ⟨h0.1.le, h0.2.le⟩ _ ⟨h1.1.le, h1.2.le⟩, hD _ _ hn, e2]
  congr 1
  ext i
  fin_cases i <;> simp

variable [T2Space W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-- **The existence of positive pushes.**  For a rectangle of a relative framed link of an oriented
three-manifold there is a push which moves it to its positive side along the centre line, off the
two ends. -/
theorem exists_isPush_isPositiveAt (o : Manifold.Orientation I W) (hE : Module.finrank ℝ E = 3)
    (h : IsRelLinkParam I N ξ b a) (j : Fin m) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ × ℝ × W → W, IsPush I D ∧ ∀ s ∈ Icc η (1 - η), IsPositiveAt o D (a j) s := by
  have h1 := lt_min hη (show (0 : ℝ) < 1 / 4 by norm_num)
  have h2 := min_le_left η (1 / 4)
  have h3 := min_le_right η (1 / 4)
  obtain ⟨ε, φ, hε, -, hφ, hinj, -, hflat, -⟩ := h.exists_flatBall o hE j (t₀ := 1 / 2)
    (c := (1 / 2 - min η (1 / 4) / 2) / 3) (by linarith) (by linarith) (by linarith)
  obtain ⟨D, hD, hDφ⟩ := exists_isPush_of_ball hφ.1 hinj hφ.2.1 5
  exact ⟨_, hD.scale (l := fun _ => (4 * ε)⁻¹) contDiff_const, fun s hs =>
    isPositiveAt_of_flat hφ.1 hφ.2.1 hDφ (by linarith) hε hflat
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

end Supplements.TurnedArcs
