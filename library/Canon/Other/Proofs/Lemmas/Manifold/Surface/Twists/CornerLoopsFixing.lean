import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopyFixing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint

/-!
# Loops through a crossing, keeping a curve

Loops of corner paths, all of which cross a curve once and at one point, are carried to one another
by maps isotopic to the identity which fix every point of that curve.

## Main results

* `Canon.IsFibredBand.exists_isIsotopicToIdIn_cornerLoops_fixing`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- If the loop of every corner path between two crosses `y` only at the parameter `t₀`, at the
point `y 0` and transversely, the two loops differ by an isotopy fixing every point of `y`. -/
theorem IsFibredBand.exists_isIsotopicToIdIn_cornerLoops_fixing {e : ℝ × ℝ → F}
    {a : SimpleClosedCurve (𝓡 2) F} {w r : ℝ} (hb : IsFibredBand e a w)
    (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U) (hbU : e '' strip w ⊆ U)
    (haU : a.range ⊆ U) {Φ Ψ : ℝ → ℝ} (hΦ : IsCornerPath r Φ) (hΨ : IsCornerPath r Ψ) (hr : r < w)
    {y : SimpleClosedCurve (𝓡 2) F} {t₀ : ℝ} (ht₀ : t₀ ∈ Ico (-(1 / 4) : ℝ) (3 / 4))
    (hy : ∀ θ ∈ Icc (0 : ℝ) 1,
      cornerCurve e a w (fun v => (1 - θ) * Φ v + θ * Ψ v) t₀ = y 0 ∧
      (∀ t ∈ Ico (-(1 / 4) : ℝ) (3 / 4),
        cornerCurve e a w (fun v => (1 - θ) * Φ v + θ * Ψ v) t ∈ y.range → t = t₀) ∧
      Submodule.span ℝ {y.velocity 0, (mfderiv 𝓘(ℝ) (𝓡 2)
        (cornerCurve e a w fun v => (1 - θ) * Φ v + θ * Ψ v) t₀ (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2))} = ⊤) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' cornerRange e a w Φ = cornerRange e a w Ψ ∧
      EqOn h id y.range := by
  obtain ⟨L, hL, hLper, hfam⟩ := hb.exists_cornerLoopFamily hΦ hΨ hr
  have hθ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hclosed : Ico (-(1 / 4) : ℝ) (3 / 4) ⊆ Icc (-(1 / 4) : ℝ) (3 / 4) := Ico_subset_Icc_self
  have hH0 : ∀ u, L (u, 0 + t₀) = y 0 := fun u => by
    obtain ⟨γ, hγu, -, hev⟩ := hfam u
    rw [zero_add, ← hγu, (hev t₀ (hclosed ht₀)).self_of_nhds, (hy _ (hθ u)).1]
  obtain ⟨h, hh, hmove, hfix⟩ := exists_isIsotopicToIdIn_of_family_fixing o
    (H := fun z : ℝ × ℝ => L (z.1, z.2 + t₀))
    (hL.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff)
    (fun u t => by
      change L (u, t + 1 + t₀) = L (u, t + t₀)
      rw [add_right_comm, hLper])
    hU (y := y) (fun u _ => hH0 u) fun u _ => by
      obtain ⟨γ, hγu, hγr, hev⟩ := hfam u
      obtain ⟨γ', hγ', hr', hvel⟩ := γ.exists_shift t₀
      have hmix := hΦ.combination hΨ (hθ u).1 (hθ u).2
      -- the only meeting is at parameter zero
      have hone : ∀ s t, y s = γ' t → (∃ m : ℤ, s = m) ∧ ∃ k : ℤ, t = k := fun s t hst => by
        obtain ⟨t', ht', e'⟩ := γ.periodic.exists_mem_Ico one_pos (t + t₀) (-(1 / 4))
        rw [show (-(1 / 4) : ℝ) + 1 = 3 / 4 by norm_num] at ht'
        have hyt : γ t' = y s := by rw [← e', hst, hγ']
        have heq : t' = t₀ := (hy _ (hθ u)).2.1 t' ht'
          ((hev t' (hclosed ht')).self_of_nhds ▸ hyt ▸ ⟨s, rfl⟩)
        subst heq
        obtain ⟨m, hm⟩ := y.injective_mod 0 s (by
          rw [← hyt, hγu]; simpa using (hH0 u).symm)
        obtain ⟨k, hk⟩ := γ.injective_mod t' (t + t') e'.symm
        exact ⟨⟨m, by rw [hm, zero_add]⟩, k, by linarith⟩
      refine ⟨γ', fun t => (hγ' t).trans (hγu _), ?_, fun s t hst => ?_,
        fun s t hst => (hone s t hst).1⟩
      · rw [hr', hγr]
        exact cornerRange_subset hbU haU hmix hr
      · obtain ⟨⟨m, rfl⟩, k, rfl⟩ := hone s t hst
        have hv : γ.velocity t₀ = mfderiv 𝓘(ℝ) (𝓡 2) (cornerCurve e a w fun v =>
            (1 - Real.smoothTransition u) * Φ v + Real.smoothTransition u * Ψ v) t₀ (1 : ℝ) := by
          rw [SimpleClosedCurve.velocity,
            Filter.EventuallyEq.mfderiv_eq (f₁ := γ.toFun) (hev t₀ (hclosed ht₀))]
          rfl
        rw [hvel, ← zero_add (m : ℝ), y.velocity_add_int, add_comm (k : ℝ), γ.velocity_add_int, hv]
        exact (hy _ (hθ u)).2.2
  obtain ⟨γ, hγ0, hr0, -⟩ := hfam 0
  obtain ⟨δ, hδ1, hr1, -⟩ := hfam 1
  refine ⟨h, hh, ?_, hfix⟩
  rw [show cornerRange e a w Φ = γ.range by simpa using hr0.symm,
    show cornerRange e a w Ψ = δ.range by simpa using hr1.symm, SimpleClosedCurve.range,
    SimpleClosedCurve.range, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  have := hmove (t - t₀)
  simp only [sub_add_cancel] at this
  rw [comp_apply, hγ0, hδ1, this]

end Canon
