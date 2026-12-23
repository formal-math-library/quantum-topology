/-
Homotopies that start with one map are joined by such homotopies.
-/
import Canon.Lemmas.Manifold.OpenRetraction

/-!
# Interpolation of homotopies

Two smooth homotopies of a compact manifold that start with one map are joined, for short times, by
smooth homotopies that start with it.  Their initial velocities are the convex combinations of those
of the two.

## Main results

* `Manifold.exists_interpolation`: the homotopies between the two.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  [SigmaCompactSpace X]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [CompactSpace S]

/-- **Interpolation of homotopies.** -/
theorem exists_interpolation {Φ Ψ : ℝ × S → X} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) ∞ Φ)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) ∞ Ψ) (h0 : ∀ p, Ψ (0, p) = Φ (0, p)) :
    ∃ Θ : ℝ × ℝ × S → X,
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc (0 : ℝ) 1, ∀ p,
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, E) ∞ Θ (l, t, p)) ∧
      (∀ q, Θ (0, q) = Φ q) ∧ (∀ q, Θ (1, q) = Ψ q) ∧ (∀ l p, Θ (l, 0, p) = Φ (0, p)) ∧
      ∀ l p v, (show ℝ × ℝ × E' →L[ℝ] E from
          mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, E) Θ (l, 0, p)) (0, v) =
        (1 - l) • (show ℝ × E' →L[ℝ] E from mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) Φ (0, p)) v +
          l • (show ℝ × E' →L[ℝ] E from mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) Ψ (0, p)) v := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun q => Φ q.2, .of_forall fun t l _ p => isEmptyElim (Φ (t, p)), fun _ => rfl,
      fun q => isEmptyElim (Φ q), fun _ _ => rfl, fun _ p => isEmptyElim (Φ (0, p))⟩
  obtain ⟨N, e, O, ρ, he, -, -, hO, hρ, heO, hρe⟩ := exists_retraction_of_sigmaCompact (E := E) X
  let V := EuclideanSpace ℝ (Fin N)
  let c (q : ℝ × ℝ × S) : V := (1 - q.1) • e (Φ q.2) + q.1 • e (Ψ q.2)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, V) ∞ c :=
    ((contMDiff_const.sub contMDiff_fst).smul (he.comp (hΦ.comp contMDiff_snd))).add
      (contMDiff_fst.smul (he.comp (hΨ.comp contMDiff_snd)))
  have hc0 (l : ℝ) (p : S) : c (l, 0, p) = e (Φ (0, p)) := by
    simp only [c, h0, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨fun q => ρ (c q), ?_, fun q => ?_, fun q => ?_, fun l p => ?_, fun l p v => ?_⟩
  · have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set S), c (x.1, t, x.2) ∈ O := by
      have h2 : Continuous fun y : ℝ × ℝ × S => c (y.2.1, y.1, y.2.2) :=
        hc.continuous.comp (by fun_prop)
      refine (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
        fun x _ => ?_
      exact h2.continuousAt.preimage_mem_nhds (hO.mem_nhds (by rw [hc0]; exact heO _))
    filter_upwards [h1] with t ht l hl p
    exact (hρ.contMDiffAt (hO.mem_nhds (ht (l, p) ⟨hl, mem_univ p⟩))).comp _ (hc _)
  · simp [c, hρe]
  · simp [c, hρe]
  · exact (congrArg ρ (hc0 l p)).trans (hρe _)
  · set x := Φ (0, p) with hx
    let A : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x
    let R : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e x)
    have hA : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) e x A := (he.mdifferentiableAt (by simp)).hasMFDerivAt
    have hR : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e x) R :=
      ((hρ.contMDiffAt (hO.mem_nhds (heO x))).mdifferentiableAt (by simp)).hasMFDerivAt
    have hRA (v : E) : R (A v) = v := by
      have h1 := (hR.comp x hA).mfderiv
      rw [show ρ ∘ e = id from funext hρe, mfderiv_id] at h1
      exact (DFunLike.congr_fun h1 v).symm
    let DΦ : ℝ × E' →L[ℝ] E := mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) Φ (0, p)
    let DΨ : ℝ × E' →L[ℝ] E := mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) Ψ (0, p)
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, V) (e ∘ Φ) (0, p) (A.comp DΦ) :=
      hA.comp _ (hΦ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, V) (e ∘ Ψ) (0, p) (A.comp DΨ) :=
      HasMFDerivAt.comp (0, p) (by rw [h0]; exact hA) (hΨ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, V) (fun q => c (l, q)) (0, p)
        ((1 - l) • A.comp DΦ + l • A.comp DΨ) := (h1.const_smul (1 - l)).add (h2.const_smul l)
    have h4 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) (fun q => ρ (c (l, q))) (0, p)
        (R.comp ((1 - l) • A.comp DΦ + l • A.comp DΨ)) :=
      HasMFDerivAt.comp (0, p) (by rw [hc0]; exact hR) h3
    have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, E) ∞ (fun q => ρ (c q)) (l, 0, p) :=
      ContMDiffAt.comp _ (hρ.contMDiffAt (hO.mem_nhds (by rw [hc0]; exact heO x))) (hc _)
    have h6 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J))
        (fun q : ℝ × S => (l, q)) (0, p) ((0 : ℝ × E' →L[ℝ] ℝ).prod (.id ℝ (ℝ × E'))) :=
      (hasMFDerivAt_const l _).prodMk (hasMFDerivAt_id _)
    refine (DFunLike.congr_fun (((h5.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0, p)
      h6).mfderiv.symm.trans h4.mfderiv) v).trans ?_
    show R ((1 - l) • A (DΦ v) + l • A (DΨ v)) = _
    rw [map_add, map_smul, map_smul, hRA, hRA]

end Manifold
