/-
The collar of a given regular fibre of a map to the circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar

/-!
# Collars of embedded fibres

A regular fibre of a map of a closed three-manifold to the circle has a collar.  When the fibre is
given as the image of an injective immersion, the collar can be written over the source of this
immersion.

## Main results

* `RefinedNotions.exists_isCollar_of_fibre`
-/

noncomputable section

open Set Filter Function Topology Complex FurtherProofs.PropertyP
open scoped Manifold ContDiff

namespace RefinedNotions

/-- **The collar of an embedded fibre.** The regular fibre over one of a map of a closed
three-manifold to the circle, when it is embedded by `j`, has a collar which is `j` on the fibre. -/
theorem exists_isCollar_of_fibre {Y S : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {θ : Y → ℂ} {j : S → Y}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1)
    (hreg : ∀ y, θ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0) (hj : ContMDiff (𝓡 2) (𝓡 3) ∞ j)
    (hi : Injective j) (hd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) j x))
    (hr : range j = θ ⁻¹' {1}) :
    ∃ (J : S × ℝ → Y) (ρ : ℝ), IsCollar θ J ρ ∧ ρ < Real.pi ∧ ∀ s, J (s, 0) = j s := by
  obtain ⟨S₀, _, _, _, _, _, J, ρ, hρ, hρπ, hJ, hJi, hJl, hJθ, hJs⟩ := exists_fibreTube hθ h1 hreg
  have hJ' : IsCollar θ J ρ := ⟨hρ, hJ, hJi, hJl, hJθ, hJs⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hρ, hρ⟩
  have hj1 : ∀ x, θ (j x) = 1 := fun x => hr.le ⟨x, rfl⟩
  -- the fibre in the collar
  obtain ⟨φ, hφs, hφ⟩ : ∃ φ : S → S₀, ContMDiff (𝓡 2) (𝓡 2) ∞ φ ∧ ∀ x, J (φ x, 0) = j x := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
    · exact ⟨isEmptyElim, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    · have ha : ∀ x, |arg (θ (j x))| < ρ := fun x => by simpa [hj1] using hρ
      have : Nonempty S₀ := ⟨(hJs _ (ha x)).choose⟩
      obtain ⟨r, -, hr⟩ := hJ'.exists_projection hρπ.le
      exact ⟨r ∘ j, fun x => (hr _ (ha x)).2.comp x hj.contMDiffAt,
        fun x => by simpa [hj1] using (hr _ (ha x)).1⟩
  have hφl : ∀ x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ x := fun x => by
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) φ x
    have hD : Injective D := fun v w hvw => hd x <| by
      have h2 := (hJ.mdifferentiable (by simp) (φ x, 0)).hasMFDerivAt.comp x
        ((hφs.mdifferentiable (by simp) x).hasMFDerivAt.prodMk (hasMFDerivAt_const (0 : ℝ) x))
      rw [show J ∘ (fun y => (φ y, (0 : ℝ))) = j from funext hφ] at h2
      rw [h2.mfderiv]
      exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) =>
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (φ x, 0) (u, (0 : ℝ))) hvw
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => hφs.contMDiffAt)
      ⟨hD, LinearMap.surjective_of_injective (f := D.toLinearMap) hD⟩
  refine ⟨fun p => J (φ p.1, p.2), ρ, ⟨hρ, hJ.comp (hφs.prodMap contMDiff_id), ?_, fun s t ht =>
    ((hφl s).prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞ |>.isLocalDiffeomorph t)).comp _ _
      (hJl (φ s) t ht), fun s => hJθ (φ s), fun y hy => ?_⟩, hρπ, hφ⟩
  · rintro ⟨x, t⟩ ⟨-, ht⟩ ⟨x', t'⟩ ⟨-, ht'⟩ h
    obtain ⟨h2, rfl⟩ := Prod.mk.inj (hJi ⟨mem_univ _, ht⟩ ⟨mem_univ _, ht'⟩ h)
    exact congrArg (·, t) (hi ((hφ x).symm.trans ((congrArg (fun s => J (s, 0)) h2).trans (hφ x'))))
  · obtain ⟨s, hs⟩ := hJs y hy
    obtain ⟨x, hx⟩ : J (s, 0) ∈ range j := by
      rw [hr, mem_preimage, hJθ s 0 h0]
      simp
    obtain rfl : φ x = s :=
      congrArg Prod.fst (hJi ⟨mem_univ _, h0⟩ ⟨mem_univ _, h0⟩ ((hφ x).trans hx))
    exact ⟨x, hs⟩

end RefinedNotions

end
