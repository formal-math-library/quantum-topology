/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.StepStandard
import Canon.Lemmas.Skein.RelKauffman.StepChange
import Canon.Lemmas.Skein.RelKauffman.StepQuad
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The crossing step for gated families

At a crossing of the regular projection of the cores of a gated family of bands, the family is
moved, without changing the isotopy class of its cut, to a gated family which is the `L₊` of a
Kauffman quadruple of cuts of gated families: the `L₋` has the same window data and the
projection with that crossing changed, and the two smoothings have regular projections with
fewer crossings.

## Main results

* `Skein.RelKauffmanCylinder.exists_crossing_step`: the crossing step.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink boxChart crossBox IsStandardCrossing FaceUp)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- A point lies in the image of a set under a chart followed by the lift of the inverse of a
diffeomorphism of the plane exactly if its image under the lift of the diffeomorphism lies in
the image of the set under the chart. -/
theorem mem_image_liftPlane_symm_iff
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) (A : E3 → E3) (S : Set E3)
    (q : E3) : q ∈ (fun p => liftPlane g.symm (A p)) '' S ↔ liftPlane g q ∈ A '' S := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (KauffmanSphere.liftPlane_liftPlane_symm g _).symm⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, (congrArg (liftPlane g.symm) h).trans
      (KauffmanSphere.liftPlane_symm_liftPlane g q)⟩

/-- A point is swept out by a family of bands exactly if its image under the lift of a
diffeomorphism of the plane is swept out by the lifted family. -/
theorem liftPlane_mem_bandSet_iff
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) {k : ℕ}
    (Ψ : Fin k → ℝ × ℝ → E3) (q : E3) :
    liftPlane g q ∈ bandSet (fun i p => liftPlane g (Ψ i p)) ↔ q ∈ bandSet Ψ := by
  constructor
  · rintro ⟨i, s, t, ht, h⟩
    refine ⟨i, s, t, ht, ?_⟩
    have h' := congrArg (liftPlane g.symm) h
    rwa [KauffmanSphere.liftPlane_symm_liftPlane, KauffmanSphere.liftPlane_symm_liftPlane] at h'
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩

/-- A band of a standard picture which is a lengthwise piece of a band of the lifted family,
seen through a chart, is a lengthwise piece of a band of the family, seen through the chart
followed by the lift of the inverse. -/
theorem isCrossStrip_liftPlane_symm
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {A : E3 → E3} {τ : ℝ × ℝ → E3}
    (h : IsCrossStrip (fun i p => liftPlane g (Ψ i p)) A τ) :
    IsCrossStrip Ψ (fun p => liftPlane g.symm (A p)) τ := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := h
  refine ⟨i, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  exact (KauffmanSphere.liftPlane_symm_liftPlane g _).symm.trans
    (congrArg (liftPlane g.symm) (h t ht s hs))

/-- **The crossing step.**  At a crossing of the regular projection `D` of the cores of a
gated family `Ψ`, with upper branch `(i₁, s₁)`: there is a gated family `Ψp` with the same
window data and the same isotopy class of the cut, which is the `L₊` of a Kauffman quadruple of
cuts of gated families; the `L₋` has the same window data and projects onto the diagram with
the curves of `D` and that crossing changed; the two smoothings have regular projections with
fewer crossings than `D`. -/
theorem exists_crossing_step (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink Ψ hg.band)) {i₁ i₂ : Fin k} {s₁ s₂ : ℝ}
    (hx : D i₁ s₁ = D i₂ s₂) (hne : ¬ SameParam i₁ i₂ s₁ s₂) (hov : D.IsOver i₁ s₁) :
    ∃ (Ψp Ψm : Fin k → ℝ × ℝ → E3) (hp : IsGated σ Ψp iW tW cW eW)
      (hm : IsGated σ Ψm iW tW cW eW) (D' : PlaneDiagram k)
      (k0 : ℕ) (Ψ0 : Fin k0 → ℝ × ℝ → E3) (iW0 : Fin n → Fin k0) (tW0 cW0 eW0 : Fin n → ℝ)
      (h0 : IsGated σ Ψ0 iW0 tW0 cW0 eW0) (D0 : PlaneDiagram k0)
      (ki : ℕ) (Ψi : Fin ki → ℝ × ℝ → E3) (iWi : Fin n → Fin ki) (tWi cWi eWi : Fin n → ℝ)
      (hi : IsGated σ Ψi iWi tWi cWi eWi) (Di : PlaneDiagram ki),
      hg.cutClass hσ = hp.cutClass hσ ∧
      Directed.IsRelKauffmanQuadruple (Manifold.Orientation.euclidean 3) cyl (stdPts θ w)
        (bandSet Ψp ∩ cyl) (bandSet Ψm ∩ cyl) (bandSet Ψ0 ∩ cyl) (bandSet Ψi ∩ cyl) ∧
      (∀ i t, D' i t = D i t) ∧
      (∀ i t, D'.IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ D i₁ s₁)) ∧
      D'.IsProjectionOf (coreLink Ψm hm.band) ∧
      D0.IsProjectionOf (coreLink Ψ0 h0.band) ∧ D0.crossingNumber < D.crossingNumber ∧
      Di.IsProjectionOf (coreLink Ψi hi.band) ∧ Di.crossingNumber < D.crossingNumber := by
  -- the crossing is straightened by a diffeomorphism of the plane
  obtain ⟨ψ, D₁, x₀, ρ, v₁, v₂, σ', r₀, hψ, hψ0, hD₁, -, hcen, hρ, hv₁, hv₂, hσ', hr₀, hr1, hr2,
    hfst, hsnd, hsep⟩ := D.exists_straighten_crossing hx hne
  have hstr : IsStraightCrossing D (ψ 1) i₁ i₂ s₁ s₂ x₀ ρ v₁ v₂ σ' r₀ :=
    ⟨⟨hρ, hv₁, hv₂, hr₀⟩, hσ', ⟨hr1, hr2⟩, fun ϑ hϑ => by rw [← hD₁]; exact hfst ϑ hϑ,
      fun ϑ hϑ => by rw [← hD₁]; exact hsnd ϑ hϑ,
      fun i ϑ' h0 h1 => hsep i ϑ' (by rwa [hD₁]) (by rwa [hD₁])⟩
  -- the plateau and the standard position
  obtain ⟨Ψ₁, hg₁, ρ', w', z₀, η₀, hcl₁, hD1, hpl⟩ :=
    exists_isPlateauCrossing hθ hσ hg hD hne hov hstr
  obtain ⟨Ψp, hgp, hb, hclp, hDp, hs, ⟨t₁, c₁, e₁, hce₁, he₁, hover⟩,
    ⟨t₂, c₂, e₂, hce₂, he₂, hunder⟩, hballeq, hroom⟩ :=
    exists_isStandardCrossing_of_isPlateauCrossing hσ hg₁ hD1 hv₁ hv₂ hσ' hpl
  have hup : FaceUp (fun i p => liftPlane (ψ 1) (Ψp i p))
      (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀) :=
    KauffmanSphere.faceUp_of_witness hb he₁ he₂ hover hunder hce₁ hce₂
  have hroomc : ∀ p ∈ crossBox,
      liftPlane (ψ 1).symm (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p) ∈ arena ∧
        liftPlane (ψ 1).symm (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p) 0 ^ 2 +
          liftPlane (ψ 1).symm (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p) 1 ^ 2 < (5 / 8) ^ 2 :=
    fun p hp => hroom p (KauffmanSphere.crossBox_subset_standardBall hp)
  -- the crossing change and the two smoothings
  obtain ⟨Ψm, hgm, Dm, hDm, hDmf, hDmo, hmo, hmu, hM⟩ :=
    exists_isGated_crossingChange hσ hgp hDp hs hroomc
  obtain ⟨k0, Ψ0, iW0, tW0, cW0, eW0, hg0, D0, hD0, hlt0, h0'⟩ :=
    exists_isGated_smoothing hσ hgp hDp hs hup hroomc (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨ki, Ψi, iWi, tWi, cWi, eWi, hgi, Di, hDi, hlti, hi'⟩ :=
    exists_isGated_smoothing hσ hgp hDp hs hup hroomc (Or.inr ⟨rfl, rfl⟩)
  -- the chart
  have hφ : IsOrientedBall (Manifold.Orientation.euclidean 3)
      (fun p => liftPlane (ψ 1).symm (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p)) := by
    have hc1 : ContDiff ℝ ∞ (liftPlane (ψ 1).symm) :=
      KauffmanSphere.contDiff_liftPlane (ψ 1).symm.contDiff
    have hc2 := KauffmanSphere.contDiff_boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀
    refine ⟨(hc1.comp hc2).contMDiff, ?_, ?_⟩
    · exact (KauffmanSphere.preserves_liftPlane_of_isotopy ψ hψ hψ0).2.comp
        (KauffmanSphere.preserves_boxChart _ hs.pos_fst hs.pos_snd)
        (hc1.contMDiff.mdifferentiable (by simp)) (hc2.contMDiff.mdifferentiable (by simp))
    · intro p _ p' _ h
      have h' := congrArg (liftPlane (ψ 1)) h
      simp only [KauffmanSphere.liftPlane_liftPlane_symm] at h'
      exact KauffmanSphere.boxChart_injective hs.pos_fst.ne' hs.pos_snd.ne' h'
  have hP : bandSet Ψp ∩
      (fun p => liftPlane (ψ 1).symm (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p)) '' standardBall =
      (fun p => liftPlane (ψ 1).symm (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p)) ''
        (crossingTangle ∩ standardBall) := by
    ext q
    rw [mem_inter_iff, ← liftPlane_mem_bandSet_iff (ψ 1), mem_image_liftPlane_symm_iff,
      mem_image_liftPlane_symm_iff, ← mem_inter_iff, hballeq]
  have hquad := isRelKauffmanQuadruple_of_isGated hσ hgp hgm hg0 hgi hφ
    (by rintro _ ⟨p, hp, rfl⟩; exact (hroom p hp).1)
    (isCrossStrip_liftPlane_symm (ψ 1) hs.cross_over)
    (isCrossStrip_liftPlane_symm (ψ 1) hs.cross_under) hmo hmu hP hM h0' hi'
  refine ⟨Ψp, Ψm, hgp, hgm, Dm, k0, Ψ0, iW0, tW0, cW0, eW0, hg0, D0, ki, Ψi, iWi, tWi, cWi, eWi,
    hgi, Di, hcl₁.trans hclp, hquad, hDmf, fun i t => ?_, hDm, hD0, hlt0, hDi, hlti⟩
  rw [hDmo]
  have hv : vertProj (!₂[x₀ 0, x₀ 1, z₀] : E3) = ψ 1 (D i₁ s₁) := by
    rw [hcen]
    ext j
    fin_cases j
    · exact PlaneDiagram.vertProj_apply_zero _
    · exact PlaneDiagram.vertProj_apply_one _
  rw [hv]
  exact iff_congr Iff.rfl (ψ 1).injective.ne_iff

end RelKauffmanCylinder

end Skein
