/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Fibred.GermDiffeo

/-!
# Germs of tangles under diffeomorphisms of the thickened surface

A diffeomorphism of the thickened surface `S × ℝ` which fixes the points over the boundary of
`S` carries germs of tangles to germs of tangles: the closed components are band germs in the
interior, which every diffeomorphism preserves, and the ends of the arcs are boundary points,
which do not move.  A smooth family of such diffeomorphisms moves a germ of a tangle through a
smooth family of germs of tangles.

## Main results

* `Skein.KRel.mem_boundary_diffeomorph_iff`: a diffeomorphism preserves the boundary.
* `Skein.KRel.IsTangleGerm.comp_diffeomorph`: the image of a germ of a tangle under a
  diffeomorphism of the thickened surface fixing the points over the boundary.
* `Skein.KRel.IsTangleGerm.isTangleGermFamily_diffeomorph`: the family of the images of a germ of
  a tangle under a smooth family of such diffeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A diffeomorphism of a manifold maps the boundary onto the boundary. -/
theorem mem_boundary_diffeomorph_iff {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (Θ : M ≃ₘ⟮I, I⟯ M) (x : M) : Θ x ∈ I.boundary M ↔ x ∈ I.boundary M := by
  have hΘ : MDifferentiable I I Θ := Θ.contMDiff.mdifferentiable (by simp)
  have hΘ' : MDifferentiable I I Θ.symm := Θ.symm.contMDiff.mdifferentiable (by simp)
  change I.IsBoundaryPoint (Θ x) ↔ I.IsBoundaryPoint x
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint, I.isBoundaryPoint_iff_not_isInteriorPoint,
    not_iff_not]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := isInteriorPoint_of_rightInverse hΘ' hΘ Θ.apply_symm_apply Θ.symm_apply_apply h
    rwa [Θ.symm_apply_apply] at h2
  · exact isInteriorPoint_of_rightInverse hΘ hΘ' Θ.symm_apply_apply Θ.apply_symm_apply h

/-- A diffeomorphism of the thickened surface which fixes the points over the boundary carries
germs of tangles to germs of tangles. -/
theorem IsTangleGerm.comp_diffeomorph {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (Θ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Θ x = x) :
    IsTangleGerm I X (fun i q => Θ (c i q)) (fun j q => Θ (a j q)) := by
  have hΘ : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Θ :=
    Θ.contMDiff.mdifferentiable (by simp)
  have hΘ' : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Θ.symm :=
    Θ.symm.contMDiff.mdifferentiable (by simp)
  -- the ends do not move
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, Θ (a j (t, s)) = a j (t, s) := by
    intro j t ht s
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact left_mem_Icc.2 zero_le_one
      · exact right_mem_Icc.2 zero_le_one
    have hb : a j (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
      (hg.mem_boundary_iff j t ht' s).2 ht
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
    exact hfix _ hb.1
  refine ⟨hg.closed.comp_diffeomorph Θ, fun j => Θ.contMDiff.comp_contMDiffOn (hg.contMDiffOn j),
    fun j t ht => ?_, fun j j' t ht t' ht' h => hg.arc_injective j j' t ht t' ht' (Θ.injective h),
    fun i s j t ht h => hg.closed_ne_arc i s j t ht (Θ.injective h), fun j t ht s => ?_,
    fun j t ht s => ?_, fun j t ht => ?_, fun j j' t ht t' ht' => ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) :=
      (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) (t, 0)
        ⟨ht, mem_univ _⟩).uniqueMDiffWithinAt
    have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j)
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) :=
      (hg.contMDiffOn j (t, 0) ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp)
    have h3 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q => Θ (a j q))
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) =
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Θ (a j (t, 0))).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) :=
      mfderiv_comp_mfderivWithin (t, 0) (hΘ _) hd hu
    rw [h3]
    exact (injective_mfderiv_of_leftInverse (hΘ _) (hΘ' _) Θ.symm_apply_apply).comp
      (hg.injective_mfderivWithin j t ht)
  · rw [mem_boundary_diffeomorph_iff]
    exact hg.mem_boundary_iff j t ht s
  · rw [hend j t ht s, hend j t ht 0]
    exact hg.end_vertical j t ht s
  · have h : (fun s => (Θ (a j (t, s))).2) = fun s => (a j (t, s)).2 :=
      funext fun s => by rw [hend j t ht s]
    rw [h]
    exact hg.end_upward j t ht
  · rw [hend j t ht 0, hend j' t' ht' 0]
    exact hg.end_height j j' t ht t' ht'

/-- A smooth family of diffeomorphisms of the thickened surface which fix the points
over the boundary carries a germ of a tangle to a family of germs of tangles. -/
theorem IsTangleGerm.isTangleGermFamily_diffeomorph {X : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    {Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ q.1 q.2)
    (hfix : ∀ v x, x.1 ∈ I.boundary S → Ψ v x = x) :
    IsTangleGermFamily I X (fun v i q => Ψ v (c i q)) (fun v j q => Ψ v (a j q)) := by
  refine ⟨fun i => ?_, fun j => ?_, fun u _ => hg.comp_diffeomorph (Ψ u) (hfix u)⟩
  · have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, c i q.2)) :=
      contDiff_fst.contMDiff.prodMk ((hg.closed.1 i).comp contDiff_snd.contMDiff)
    exact hΨ.comp h2
  · have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, a j q.2)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((hg.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    exact hΨ.comp_contMDiffOn h2

end Skein.KRel
