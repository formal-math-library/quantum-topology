/-
Diffeomorphisms of a standard marked sphere that rest on the last block of a row.
-/
import Canon.Lemmas.RefinedNotions.InvariantStates.RestingDisc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordSphere

/-!
# The last block of a row

The letters of a word lie in a row on the sphere.  The block behind the first `n` letters holds the
letter `n` and misses the others.  A diffeomorphism that fixes the place of this letter is isotopic
to one that rests on the whole block.

## Main definitions and results

* `RefinedNotions.InvariantStates.lastBlock`: the block behind the first `n` letters.
* `RefinedNotions.InvariantStates.exists_isotopic_resting_lastBlock`
-/

open BordismB BordismB.MarkedSurface BordismPresentation.ModularFunctor Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.InvariantStates

/-- The block of the square behind the first `n` letters of a row. -/
def lastBlock (n : ℕ) : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (1 - (1 / 2) ^ n) 1

/-- A chart around the letter `n` that covers this block and misses the letters before it. -/
def blockChart (n : ℕ) (z : ℂ) : ℝ × ℝ :=
  (1 / 2 + z.re, 1 - 5 / 4 * (1 / 2) ^ n + 1 / 2 * (1 / 2) ^ n * Real.exp z.im)

theorem contDiff_blockChart (n : ℕ) : ContDiff ℝ ∞ (blockChart n) :=
  (contDiff_const.add Complex.reCLM.contDiff).prodMk
    (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff.exp))

theorem injective_blockChart (n : ℕ) : Injective (blockChart n) := fun z w h => by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have hn : (1 / 2 : ℝ) * (1 / 2) ^ n ≠ 0 := by positivity
  exact Complex.ext (add_left_cancel h₁)
    (Real.exp_injective (mul_left_cancel₀ hn (add_left_cancel h₂)))

theorem injective_fderiv_blockChart (n : ℕ) (z : ℂ) : Injective (fderiv ℝ (blockChart n) z) := by
  have h : HasFDerivAt (blockChart n) (Complex.reCLM.prod
      ((1 / 2 * (1 / 2) ^ n * Real.exp z.im) • Complex.imCLM)) z := by
    refine (Complex.reCLM.hasFDerivAt.const_add (1 / 2)).prodMk ?_
    have h := ((Complex.imCLM.hasFDerivAt (x := z)).exp.const_mul
      (1 / 2 * (1 / 2 : ℝ) ^ n)).const_add (1 - 5 / 4 * (1 / 2 : ℝ) ^ n)
    rwa [smul_smul] at h
  rw [h.fderiv]
  intro v w hvw
  have h₁ := congrArg Prod.fst hvw
  have h₂ := congrArg Prod.snd hvw
  have hn : 1 / 2 * (1 / 2) ^ n * Real.exp z.im ≠ 0 := by positivity
  exact Complex.ext h₁ (mul_left_cancel₀ hn h₂)

variable {m : ℕ}

/-- **A diffeomorphism that fixes the place of the last letter can be made to rest on its
block.** -/
theorem exists_isotopic_resting_lastBlock
    (g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSphere (m + 1)).surface.carrier)
    (h0 : g (facePoint (1 / 2, wordPos m + 1 / 2)) = standardPoint (m + 1) 0)
    (hne : ∀ l : Fin m, ∃ k < m,
      standardPoint (m + 1) l.succ = g (facePoint (1 / 2, wordPos k + 1 / 2)))
    (φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)))
    (hφ : φ.1 (standardPoint (m + 1) 0) = standardPoint (m + 1) 0) :
    ∃ ψ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      Morphism.Isotopic φ ψ ∧ ∀ q ∈ lastBlock m, ψ.1 (g (facePoint q)) = g (facePoint q) := by
  set e : ℂ → (ClosedOrientedManifold.sphere 2).carrier := fun z => g (facePoint (blockChart m z))
  have he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e :=
    g.contMDiff.comp (contMDiff_facePoint.comp (contDiff_blockChart m).contMDiff)
  have hinj : Injective e :=
    g.injective.comp (injective_facePoint.comp (injective_blockChart m))
  have hd (z) : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z) := by
    let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z
    have h : Injective D := by
      have h₁ : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z =
          (mfderiv (𝓡 2) (𝓡 2) g (facePoint (blockChart m z))).comp
            ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) facePoint (blockChart m z)).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (blockChart m) z)) := by
        refine (mfderiv_comp z (g.contMDiff.mdifferentiableAt (by simp))
          ((contMDiff_facePoint.comp (contDiff_blockChart m).contMDiff).mdifferentiableAt
            (by simp))).trans (congrArg _ ?_)
        exact mfderiv_comp z (contMDiff_facePoint.mdifferentiableAt (by simp))
          ((contDiff_blockChart m).contMDiff.mdifferentiableAt (by simp))
      let G := g.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero (facePoint (blockChart m z))
      have h₂ : ⇑D = G ∘ mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) facePoint (blockChart m z) ∘
          fderiv ℝ (blockChart m) z := by
        rw [← mfderiv_eq_fderiv]
        exact funext fun v => DFunLike.congr_fun h₁ v
      rw [h₂]
      exact G.injective.comp
        ((injective_mfderiv_facePoint _).comp (injective_fderiv_blockChart m z))
    exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 h⟩
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e := fun z =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => he y) (hd z)
  have hemb : IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap he.continuous hinj hloc.isOpenMap
  have he0 : e 0 = standardPoint (m + 1) 0 := by
    rw [← h0]
    refine congrArg (fun q => g (facePoint q)) (Prod.ext ?_ ?_)
    · simp [blockChart]
    · simp only [blockChart, wordPos, Complex.zero_im, Real.exp_zero]
      ring
  have hmiss (l : Fin m) : standardPoint (m + 1) l.succ ∉ range e := by
    rintro ⟨z, hz⟩
    obtain ⟨k, hk, hl⟩ := hne l
    have h := congrArg Prod.snd (injective_facePoint (g.injective (hz.trans hl)))
    simp only [blockChart, wordPos] at h
    have h₁ : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ k * (1 / 2) := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h₂ : 0 < 1 / 2 * (1 / 2 : ℝ) ^ m * Real.exp z.im := by positivity
    have h₃ : 0 < (1 / 2 : ℝ) ^ m := by positivity
    nlinarith
  obtain ⟨ψ, hψ, hrest⟩ := exists_isotopic_resting he hemb hd he0 hmiss 2 φ hφ
  refine ⟨ψ, hψ, fun q hq => ?_⟩
  obtain ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ := hq
  have hu : 0 < (1 / 2 : ℝ) ^ m := by positivity
  set u : ℝ := (1 / 2) ^ m with hu'
  set s : ℝ := (q.2 - (1 - 5 / 4 * u)) / (1 / 2 * u)
  have hs₀ : 1 / 2 ≤ s := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hs₁ : s ≤ 5 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hs : 0 < s := by linarith
  have hz : blockChart m ⟨q.1 - 1 / 2, Real.log s⟩ = q := by
    refine Prod.ext ?_ ?_
    · simp [blockChart]
    · simp only [blockChart, Real.exp_log hs, ← hu', s]
      field_simp
      ring
  have h := hrest ⟨q.1 - 1 / 2, Real.log s⟩ ?_
  · simp only [e, hz] at h
    exact h
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h₁ : |q.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h₂ : |Real.log s| ≤ 3 / 2 := abs_le.2 ⟨by
      have h := Real.one_sub_inv_le_log_of_pos hs
      have h' : s⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hs two_pos]
        linarith
      linarith, by
      have h := Real.log_le_sub_one_of_pos hs
      linarith⟩
    exact (add_le_add h₁ h₂).trans (by norm_num)

end RefinedNotions.InvariantStates
