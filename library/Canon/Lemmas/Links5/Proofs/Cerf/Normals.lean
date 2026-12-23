/-
Tubes read in star-shaped embeddings of the normal plane.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.ShrinkTubes

/-!
# Tubes in other normal coordinates

Tubes read in an embedding `w ↦ k w • w` of the normal plane with a positive factor at the origin
are isotopic to the given tubes: the embedding is blown up at the origin until it is linear.

## Main results

* `Links5.Cerf.areIsotopicTubes_comp_family`, `Links5.Cerf.areIsotopicTubes_comp_smul`.
* `Links5.Cerf.areIsotopicTubes_comp_affine`, `Links5.Cerf.areIsotopicTubes_turn`: the normal
  planes may be stretched, moved and turned.
-/

open Set Filter Function HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {m : ℕ}
  {S : Set M} {T : Fin m → ℝ × ℂ → M}

/-- The end of an isotopy of tubes is a system of tubes. -/
theorem _root_.HandleCalculus.Cerf.AreIsotopicTubes.right {T' : Fin m → ℝ × ℂ → M}
    (h : AreIsotopicTubes S T T') : IsTubeSystem S T' :=
  let ⟨_, _, hH, _, h1⟩ := h
  h1 ▸ hH 1

/-- Smooth families of embeddings of the normal planes move tubes. -/
theorem areIsotopicTubes_comp_family (hT : IsTubeSystem S T) {g : Fin m → ℝ → ℂ → ℂ}
    (hg : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℂ => g i q.1 q.2)
    (hinj : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, Injective (g i u))
    (hd : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ w, Injective (fderiv ℝ (g i u) w)) :
    AreIsotopicTubes S (fun i p => T i (p.1, g i 0 p.2)) fun i p => T i (p.1, g i 1 p.2) := by
  have hχ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u i p => T i (p.1, g i (Real.smoothTransition u) p.2), fun i => ?_, fun u => ?_,
    by simp, by simp⟩
  · have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.2.1, g i (Real.smoothTransition q.1) q.2.2) :=
      contDiff_snd.fst.prodMk ((hg i).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd.snd))
    exact (hT.contMDiff i).comp (contMDiff_triple_of_contDiff h)
  · have h := hT.comp_normals (fun _ => 0) (ε := fun _ => 1) (fun _ => .inl rfl)
      (fun i => (hg i).comp (contDiff_const.prodMk contDiff_id)) (fun i => hinj i _ (hχ u))
      fun i => hd i _ (hχ u)
    simp only [zero_add, one_mul] at h
    exact h

/-- Tubes are isotopic to those read in an embedding `w ↦ k w • w` of the normal plane. -/
theorem areIsotopicTubes_comp_smul (hT : IsTubeSystem S T) {k : ℂ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hk0 : 0 < k 0) (hinj : Injective fun w => k w • w)
    (hd : ∀ w, Injective (fderiv ℝ (fun w => k w • w) w)) :
    AreIsotopicTubes S T fun i p => T i (p.1, k p.2 • p.2) := by
  have hc : ∀ c : ℝ, 0 < c → Injective (fun w : ℂ => c • w) ∧
      ∀ w, Injective (fderiv ℝ (fun w : ℂ => c • w) w) := fun c hc =>
    ⟨smul_right_injective ℂ hc.ne', fun w => by
      have h : HasFDerivAt (fun w : ℂ => c • w) (c • ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_id w).const_smul c
      rw [h.fderiv]
      exact smul_right_injective ℂ hc.ne'⟩
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) + u * k 0 := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · simp
    · linarith [mul_pos h hk0, hu.2]
  set G : ℂ → ℂ := fun w => k w • w
  have hG : ContDiff ℝ ∞ G := hk.smul contDiff_id
  -- away from the origin of the parameter the embedding is scaled
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, Injective (fun w : ℂ => k (u • w) • w) ∧
      ∀ w, Injective (fderiv ℝ (fun w : ℂ => k (u • w) • w) w) := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · simpa only [zero_smul] using hc _ hk0
    have e : (fun w : ℂ => k (u • w) • w) = fun w => u⁻¹ • G (u • w) := funext fun w => by
      simp only [G, smul_smul]
      rw [mul_comm (k _) u, inv_mul_cancel_left₀ h.ne']
    rw [e]
    refine ⟨(smul_right_injective ℂ (inv_pos.2 h).ne').comp
      (hinj.comp (smul_right_injective ℂ h.ne')), fun w => ?_⟩
    have hs : HasFDerivAt (fun w : ℂ => u • w) (u • ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id w).const_smul u
    have hf : HasFDerivAt (fun w : ℂ => u⁻¹ • G (u • w))
        (u⁻¹ • (fderiv ℝ G (u • w)).comp (u • ContinuousLinearMap.id ℝ ℂ)) w :=
      ((hG.differentiable (by simp) (u • w)).hasFDerivAt.comp w hs).const_smul u⁻¹
    rw [hf.fderiv]
    exact (smul_right_injective ℂ (inv_pos.2 h).ne').comp
      ((hd (u • w)).comp (smul_right_injective ℂ h.ne'))
  have h1 := areIsotopicTubes_comp_family hT (g := fun _ u w => ((1 - u) + u * k 0) • w)
    (fun _ => (((contDiff_const.sub contDiff_fst)).add
      (contDiff_fst.mul contDiff_const)).smul contDiff_snd)
    (fun _ u hu => (hc _ (hpos u hu)).1) fun _ u hu => (hc _ (hpos u hu)).2
  have h2 := areIsotopicTubes_comp_family hT (g := fun _ u w => k (u • w) • w)
    (fun _ => (hk.comp (contDiff_fst.smul contDiff_snd)).smul contDiff_snd)
    (fun _ u h => (hu u h).1) fun _ u h => (hu u h).2
  simp only [zero_smul, one_smul] at h2
  simp only [sub_zero, zero_mul, one_mul, add_zero, one_smul, sub_self, zero_add] at h1
  exact h1.trans h2

/-- Tubes are isotopic to those read in affine coordinates `w ↦ a * w + b` of the normal planes. -/
theorem areIsotopicTubes_comp_affine (hT : IsTubeSystem S T) {a : Fin m → ℂ} (ha : ∀ i, a i ≠ 0)
    (b : Fin m → ℂ) : AreIsotopicTubes S T fun i p => T i (p.1, a i * p.2 + b i) := by
  have key := areIsotopicTubes_comp_family hT
    (g := fun i u w => Complex.exp (u * Complex.log (a i)) * w + u * b i)
    (fun i => by
      have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1 : ℂ) :=
        Complex.ofRealCLM.contDiff.comp contDiff_fst
      exact ((h.mul contDiff_const).cexp.mul contDiff_snd).add (h.mul contDiff_const))
    (fun i u _ => (add_left_injective _).comp (mul_right_injective₀ (Complex.exp_ne_zero _)))
    fun i u _ w => by
      rw [fderiv_add_const, show fderiv ℝ (fun w : ℂ => Complex.exp (u * Complex.log (a i)) * w) w =
        ContinuousLinearMap.mul ℝ ℂ (Complex.exp (u * Complex.log (a i))) from
          (ContinuousLinearMap.mul ℝ ℂ _).fderiv]
      exact mul_right_injective₀ (Complex.exp_ne_zero _)
  simpa [Complex.exp_log (ha _)] using key

/-- Turning the normal planes of the tubes by given angles is an isotopy. -/
theorem areIsotopicTubes_turn (hT : IsTubeSystem S T) (α : Fin m → ℝ) :
    AreIsotopicTubes S T fun i p => T i (p.1, Circle.exp (α i) * p.2) := by
  simpa using areIsotopicTubes_comp_affine hT (fun i => (Circle.exp (α i)).coe_ne_zero) 0

/-- Half a turn of the normal plane of one of the tubes is an isotopy. -/
theorem areIsotopicTubes_neg (hT : IsTubeSystem S T) (i₀ : Fin m) :
    AreIsotopicTubes S T fun i p => T i (p.1, if i = i₀ then -p.2 else p.2) := by
  have key := areIsotopicTubes_turn hT fun i => if i = i₀ then Real.pi else 0
  have e : ∀ i (w : ℂ), Circle.exp (if i = i₀ then Real.pi else 0) * w =
      if i = i₀ then -w else w := fun i w => by
    split_ifs <;> simp [Circle.coe_exp]
  simpa only [e] using key

end Links5.Cerf
