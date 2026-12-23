/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.TangleStack

/-!
# Parametrisations of boundary tangles under diffeomorphisms of the thickened surface

A diffeomorphism of the thickened surface `S × ℝ` which fixes the points over the boundary of
`S` carries a parametrisation of a boundary tangle to a parametrisation of a boundary tangle:
the closed components are bands in the interior, which every diffeomorphism preserves, the
rectangles stay embedded and meet the boundary in the same points, and the ends are boundary
points, which do not move.  The set of points of the image is the image of the set of points
(`Skein.TangleStack.bandSystemSet_comp`), and the ends keep their labels.

## Main results

* `Skein.bandEnds_comp_of_eq`: a map which fixes the points of the ends does not change the sets
  of the ends with a given label.
* `Skein.IsBandSystem.comp_diffeomorph`: the image of a system of bands under a diffeomorphism.
* `Skein.IsTangleParam.comp_diffeomorph`: the image of a parametrisation of a boundary tangle
  under a diffeomorphism of the thickened surface fixing the points over the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A map which fixes the points of the ends of the bands with ends does not change the sets of
the ends with a given label. -/
theorem bandEnds_comp_of_eq {M : Type*} {m : ℕ} {L : Type*} (Θ : M → M)
    (a : Fin m → ℝ × ℝ → M) (σ : Fin m → Bool → L)
    (hfix : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, Θ (a j (t, s)) = a j (t, s)) :
    bandEnds (fun j q => Θ (a j q)) σ = bandEnds a σ := by
  funext l
  ext p
  simp only [bandEnds, mem_ofPred_eq]
  refine exists_congr fun j => exists_congr fun s => and_congr_right fun hs => ?_
  rw [hfix j 0 (Or.inl rfl) s hs, hfix j 1 (Or.inr rfl) s hs]

/-- A diffeomorphism of a manifold carries a system of bands to a system of bands. -/
theorem IsBandSystem.comp_diffeomorph {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M} (h : IsBandSystem I c a)
    (Θ : M ≃ₘ⟮I, I⟯ M) : IsBandSystem I (fun i q => Θ (c i q)) fun j q => Θ (a j q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hΘ : MDifferentiable I I Θ := Θ.contMDiff.mdifferentiable (by simp)
  have hΘ' : MDifferentiable I I Θ.symm := Θ.symm.contMDiff.mdifferentiable (by simp)
  have hd : ∀ x, Injective (mfderiv I I Θ x) := fun x =>
    injective_mfderiv_of_leftInverse (hΘ _) (hΘ' _) Θ.symm_apply_apply
  refine ⟨h1.comp_of_injOn Θ.contMDiff Θ.injective.injOn (fun x _ => hd x) fun x hx => ?_,
    fun j => Θ.contMDiff.comp_contMDiffOn (h2 j), fun j p hp => ?_,
    fun j j' p hp p' hp' heq => h4 j j' p hp p' hp' (Θ.injective heq),
    fun j p hp => (KRel.mem_boundary_diffeomorph_iff Θ _).trans (h5 j p hp), ?_⟩
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact isInteriorPoint_of_rightInverse hΘ hΘ' Θ.symm_apply_apply Θ.apply_symm_apply
      (h1.2.2.2.2 i s t ht)
  · have h7 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun q => Θ (a j q)) bandRect p =
        (mfderiv I I Θ (a j p)).comp (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect p) :=
      mfderiv_comp_mfderivWithin p (hΘ _) ((h2 j).mdifferentiableOn (by simp) p hp)
        (TangleStack.uniqueMDiffOn_bandRect p hp)
    rw [h7]
    exact (hd _).comp (h3 j p hp)
  · have h8 := TangleStack.bandSet_comp Θ c
    have h9 := TangleStack.arcBandSet_comp Θ a
    simp only [Function.comp_def] at h8 h9
    rw [h8, h9]
    exact (disjoint_image_iff Θ.injective).2 h6

/-- A diffeomorphism of the thickened surface which fixes the points over the boundary carries
a parametrisation of a boundary tangle to a parametrisation of a boundary tangle: the ends are
points over the boundary and do not move. -/
theorem IsTangleParam.comp_diffeomorph {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a)
    (Θ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Θ x = x) :
    IsTangleParam I X (fun i q => Θ (c i q)) fun j q => Θ (a j q) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- boundary points do not move
  have hb : ∀ x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ), Θ x = x := by
    intro x hx
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hx
    exact hfix x hx.1
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      Θ (a j (t, s)) = a j (t, s) := by
    intro j t ht s hs
    have hp : (t, s) ∈ bandRect := by
      rcases ht with rfl | rfl
      · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
    exact hb _ ((h1.2.2.2.2.1 j (t, s) hp).2 ht)
  refine ⟨h1.comp_diffeomorph Θ, fun j t ht s hs => ?_, fun j t ht => ?_, ?_⟩
  · show (Θ (a j (t, s))).1 ∈ X ∧ (Θ (a j (t, s))).1 = (Θ (a j (t, 0))).1
    rw [hend j t ht s hs, hend j t ht 0 h0]
    exact h2 j t ht s hs
  · refine (h3 j t ht).congr fun s hs => ?_
    show (a j (t, s)).2 = (Θ (a j (t, s))).2
    rw [hend j t ht s hs]
  · have h5 : bandSystemSet (fun i q => Θ (c i q)) (fun j q => Θ (a j q)) =
        Θ '' bandSystemSet c a := TangleStack.bandSystemSet_comp Θ c a
    rw [h5]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hheight
    have hpb' := (KRel.mem_boundary_diffeomorph_iff Θ p).1 hpb
    have hqb' := (KRel.mem_boundary_diffeomorph_iff Θ q).1 hqb
    rw [hb p hpb'] at hpq hheight ⊢
    rw [hb q hqb'] at hpq hheight ⊢
    exact h4 p hp q hq hpb' hqb' hpq hheight

end Skein
