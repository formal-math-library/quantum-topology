import Canon.Bridge.Proofs.Skein.Marked.PushFamilies
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Push

/-!
# Pushing isotopies of tangles

An isotopy of tangles of bands is moved, by a small inward push of the surface, to an isotopy of
tangles which leave the boundary transversally.

## Main result

* `Published3.Links.Tangles.exists_pushFamilies`
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {X : Set F} {n m : ℕ}

/-- **A smooth family of tangles is pushed**, from time `0` to time `1`, to a smooth family of
tangles which leave the boundary transversally.  Heights are kept, and so are transversal ends. -/
theorem exists_pushFamilies {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hd : Skein.IsSmoothBandDeformation thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsTangleParam (𝓡∂ 2) X (C u) (A u)) :
    ∃ P : ℝ → ℝ → Fin m → ℝ × ℝ → F × ℝ,
      (∀ u, Skein.IsSmoothBandDeformation thickeningModel (fun _ => C u) fun δ => P δ u) ∧
      Skein.IsSmoothBandDeformation thickeningModel C (P 1) ∧
      (∀ δ, ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsTangleParam (𝓡∂ 2) X (C u) (P δ u)) ∧
      (∀ u j, P 0 u j = A u j) ∧ (∀ δ u j p, (P δ u j p).2 = (A u j p).2) ∧
      ∀ δ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ Skein.bandRect, p.1 = 0 ∨ p.1 = 1 →
        0 < δ ∨ (bandVel (A u j) p).1 0 ≠ 0 → (bandVel (P δ u j) p).1 0 ≠ 0 := by
  set K : Set F := ⋃ j, (fun z : ℝ × ℝ × ℝ => (A z.1 j z.2).1) '' (Icc 0 1 ×ˢ Skein.bandRect)
  have hK : IsCompact K := isCompact_iUnion fun j =>
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
      (continuous_fst.comp_continuousOn ((hd.2 j).continuousOn.mono
        (prod_mono_left (subset_univ _))))
  obtain ⟨V, Ψ, -, hKV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 2) hK
  obtain ⟨κ, hκ, hpar⟩ := exists_pos_forall_isTangleParam_timedPush hΨ hd h
    (T := fun _ e p => pushTime e.1 p.1)
    (fun _ => by
      refine ContDiff.contDiffOn ?_
      unfold pushTime
      fun_prop)
    (fun _ e p hp => ⟨pushTime_nonneg _ hp.1, pushTime_end _⟩)
    (fun _ _ p _ => pushTime_zero_left _)
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hb : ∀ δ, |κ * σ δ| ≤ κ := fun δ => by
    rw [abs_mul, abs_of_pos hκ, abs_of_nonneg (Real.smoothTransition.nonneg δ)]
    exact mul_le_of_le_one_right hκ.le (Real.smoothTransition.le_one δ)
  refine ⟨fun δ u j => pushBand Ψ (κ * σ δ) (A u j), fun u => ⟨fun i => ?_, fun j => ?_⟩,
    ⟨hd.1, fun j => ?_⟩, fun δ u hu => hpar _ (hb δ) u hu, fun u j => ?_, fun _ _ _ _ => rfl,
    fun δ u hu j p hp he hor => ?_⟩
  · exact (hd.1 i).comp (contDiff_const.prodMk contDiff_snd).contMDiff
  · exact contMDiffOn_pushBand (X := ℝ × ℝ × ℝ) hΨ.contMDiff (e := fun z => κ * σ z.1)
      (q := Prod.snd) (g := fun _ => A u j)
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).contDiffOn
      contDiffOn_snd (fun z hz => hz.2) ((hd.2 j).comp (f := fun z : ℝ × ℝ × ℝ => (u, z.2))
        (contDiff_const.prodMk contDiff_snd).contMDiff.contMDiffOn fun z hz => ⟨trivial, hz.2⟩)
  · exact contMDiffOn_pushBand (X := ℝ × ℝ × ℝ) hΨ.contMDiff (e := fun _ => κ * σ 1)
      (q := Prod.snd) (g := fun z => A z.1 j) contDiffOn_const contDiffOn_snd (fun z hz => hz.2)
      (hd.2 j)
  · show pushBand Ψ (κ * σ 0) (A u j) = A u j
    rw [hσ, Real.smoothTransition.zero, mul_zero, pushBand_zero hΨ.zero]
  · set ε := κ * σ δ with hε
    have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => pushTime ε q.1 := by
      unfold pushTime
      fun_prop
    show (bandVel (timedPush Ψ (fun q => pushTime ε q.1) (A u j)) p).1 0 ≠ 0
    rw [bandVel_timedPush_normal hΨ.contMDiff hΨ.zero ((h u hu).1.2.1 j) hc.contDiffOn
      (fun q hq => pushTime_nonneg _ hq.1) hp (pushTime_end _ he), fderivWithin_pushTime _ hp]
    have hbd : (𝓡∂ 2).IsBoundaryPoint (A u j p).1 := by
      have := ((h u hu).1.2.2.2.2.1 j p hp).2 he
      rw [ModelWithCorners.boundary_of_boundaryless_right] at this
      exact this.1
    have hn := bandVel_normal_sign ((h u hu).1.2.1 j) hp hbd
    have hs : 0 < Manifold.normalSpeed 2 Ψ (A u j p).1 :=
      hΨ.normalSpeed_pos _ hbd (hKV (mem_iUnion.2 ⟨j, (u, p), ⟨hu, hp⟩, rfl⟩))
    rcases hor with hδ | hgood
    · have hε0 : 0 < ε ^ 2 * Manifold.normalSpeed 2 Ψ (A u j p).1 :=
        mul_pos (pow_pos (mul_pos hκ (Real.smoothTransition.pos_of_pos hδ)) 2) hs
      rcases he with he | he <;> rw [he] at hn ⊢ <;> intro hc <;> linarith
    · have hε0 : 0 ≤ ε ^ 2 * Manifold.normalSpeed 2 Ψ (A u j p).1 :=
        mul_nonneg (sq_nonneg _) hs.le
      rcases he with he | he <;> rw [he] at hn ⊢ <;> intro hc <;> exact hgood (by linarith)

end Published3.Links.Tangles
