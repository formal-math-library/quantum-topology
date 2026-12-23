/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonGridLink
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Lemmas.Skein.VerticalAnnulus
import Canon.Lemmas.Skein.Wall.Basic

/-!
# The class of a vertical annulus in a chart of a surface

A vertical band of constant height over a simple closed curve that lies in a chart of an oriented
surface is a trivial loop of the thickened surface: its class in the skein module of tangles is
`-(A² + A⁻²)` times the class of the empty tangle.

## Main statements

* `Skein.mk_ofParam_verticalAnnulus`: the class of the vertical annulus over a closed curve in
  the image of a smooth injective orientation-preserving map from the plane.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {R : Type*} [CommRing R]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **The class of a vertical annulus in a chart.**  Let `ψ` be a smooth injective
orientation-preserving map from the plane to the surface `S` and `γ` a smooth regular closed
curve of the plane, of period `1`.  If the vertical band of constant height `c₀` and half-width
`r` over the curve `ψ ∘ γ` is, alone, a stated tangle, then its class in the skein module of
tangles is `-(A² + A⁻²)` times the class of the empty tangle. -/
theorem mk_ofParam_verticalAnnulus [T2Space S] (X : Set S) (L : Type*) (A : Rˣ)
    {ψ : EuclideanSpace ℝ (Fin 2) → S}
    (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ) (hinj : Function.Injective ψ)
    (ho : (Manifold.Orientation.euclidean 2).Preserves o ψ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ) (hper : ∀ τ, γ (τ + 1) = γ τ)
    (hγ' : ∀ τ, deriv γ τ ≠ 0) {c₀ r : ℝ} (hr : 0 < r) {a : Fin 0 → ℝ × ℝ → S × ℝ}
    (hca : IsTangleParam (𝓡∂ 2) X
      (fun _ : Fin 1 => verticalBand (fun τ => ψ (γ τ)) (fun _ => c₀) r) a)
    (σ : Fin 0 → Bool → L) :
    TangleSkein.mk o X L R A (StatedTangle.ofParam hca σ) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        TangleSkein.mk o X L R A (StatedTangle.empty (𝓡∂ 2) X L)) := by
  have hb : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand (fun τ => ψ (γ τ)) (fun _ => c₀) r) := hca.1.1
  -- the curve is simple
  have hγinj : ∀ τ τ', γ τ = γ τ' → ∃ k : ℤ, τ' = τ + k := by
    intro τ τ' h
    have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
    exact (hb.2.2.2.1 0 0 τ 0 τ' 0 h0 h0 (by simp [verticalBand, h])).2.2
  -- the vertical annulus of `ℝ³` over the curve
  have hlo : ContDiff ℝ ∞ (fun _ : ℝ => c₀ - r) := contDiff_const
  have hhi : ContDiff ℝ ∞ (fun _ : ℝ => c₀ + r) := contDiff_const
  have hlt : ∀ _ : ℝ, c₀ - r < c₀ + r := fun _ => by linarith
  have hband := VerticalAnnulus.isBandFamily_bandOfWidth_framedKnot hγ hper hγ' hγinj hlo hhi hlt
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨φ₀, L', hφ₀, hL', hiso⟩ := exists_isotopicB_standardAnnulus_of_vertical hγ hper hγ'
    hγinj hlo hhi hlt (fun _ => rfl) (fun _ => rfl)
    ((VerticalAnnulus.framedKnot hγ hper hγ' hγinj hlo hhi hlt (fun _ => rfl)
      (fun _ => rfl)).bandLink 1 hband)
    ((Knot.FramedLink.coe_bandLink _ _ _).trans
      (VerticalAnnulus.bandSet_bandOfWidth_framedKnot hγ hper hγ' hγinj hlo hhi hlt
        (fun _ => rfl) (fun _ => rfl)))
  set L₃ := (VerticalAnnulus.framedKnot hγ hper hγ' hγinj hlo hhi hlt (fun _ => rfl)
    (fun _ => rfl)).bandLink 1 hband with hL₃def
  have hL₃ : (L₃ : Set (EuclideanSpace ℝ (Fin 3))) =
      {p | ∃ τ, p 0 = γ τ 0 ∧ p 1 = γ τ 1 ∧ c₀ - r ≤ p 2 ∧ p 2 ≤ c₀ + r} :=
    (Knot.FramedLink.coe_bandLink _ _ _).trans
      (VerticalAnnulus.bandSet_bandOfWidth_framedKnot hγ hper hγ' hγinj hlo hhi hlt
        (fun _ => rfl) (fun _ => rfl))
  -- the thickened chart
  set Θ : EuclideanSpace ℝ (Fin 3) → S × ℝ := fun p => (ψ !₂[p 0, p 1], p 2) with hΘdef
  have hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Θ :=
    (hψ.comp planeCoordinates.contDiff.contMDiff).prodMk
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  have hΘinj : Function.Injective Θ := by
    intro p q hpq
    have h1 : (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = !₂[q 0, q 1] :=
      hinj (congrArg Prod.fst hpq)
    have h2 : p 2 = q 2 := congrArg Prod.snd hpq
    have h10 : p 0 = q 0 := by simpa using congrFun (congrArg (⇑) h1) 0
    have h11 : p 1 = q 1 := by simpa using congrFun (congrArg (⇑) h1) 1
    ext k
    fin_cases k
    · exact h10
    · exact h11
    · exact h2
  have hΘo : (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation o) Θ :=
    preserves_surfaceChart (hψ.mdifferentiable (by simp)) ho
  -- the framed link of the annulus in the thickened surface
  have hc0 : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ)) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hc0set : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ)) = ∅ := by
    ext x
    simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0
  have hdisj : Disjoint (range Θ) (bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ))) := by
    rw [hc0set]
    exact disjoint_empty _
  set K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
    ⟨bandSet (fun _ : Fin 1 => verticalBand (fun τ => ψ (γ τ)) (fun _ => c₀) r), 1, _, hb, rfl⟩
    with hKdef
  have hK : (K : Set (S × ℝ)) =
      Θ '' (L₃ : Set (EuclideanSpace ℝ (Fin 3))) ∪
        bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ)) := by
    rw [hc0set, union_empty, hL₃]
    show bandSet (fun _ : Fin 1 => verticalBand (fun τ => ψ (γ τ)) (fun _ => c₀) r) = _
    rw [bandSet_verticalBand_fin_one, abs_of_pos hr]
    ext p
    constructor
    · rintro ⟨τ, h1, h2⟩
      obtain ⟨h3, h4⟩ := abs_le.1 h2
      refine ⟨!₂[γ τ 0, γ τ 1, p.2], ⟨τ, by simp, by simp, by simp; linarith, by simp; linarith⟩,
        ?_⟩
      refine Prod.ext ?_ (by simp [hΘdef])
      show ψ !₂[(!₂[γ τ 0, γ τ 1, p.2] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[γ τ 0, γ τ 1, p.2] : EuclideanSpace ℝ (Fin 3)) 1] = p.1
      rw [h1]
      congr 1
      ext k
      fin_cases k <;> simp
    · rintro ⟨q, ⟨τ, h0, h1, h3, h4⟩, rfl⟩
      refine ⟨τ, ?_, abs_le.2 ⟨by simp [hΘdef]; linarith, by simp [hΘdef]; linarith⟩⟩
      show ψ !₂[q 0, q 1] = ψ (γ τ)
      congr 1
      ext k
      fin_cases k
      · simpa using h0
      · simpa using h1
  obtain ⟨n₁, b₁, hb₁, hK₁set⟩ := L'.exists_coe_eq_image_union hΘ hΘinj hΘo hc0 hdisj
  set K₁ : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := ⟨bandSet b₁, n₁, b₁, hb₁, rfl⟩ with hK₁def
  have hK₁ : (K₁ : Set (S × ℝ)) =
      Θ '' (L' : Set (EuclideanSpace ℝ (Fin 3))) ∪
        bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ)) := hK₁set.symm
  have hKK₁ : K.IsotopicB K₁ :=
    FramedLink.IsotopicB.of_image_union hΘ hΘinj hΘo hc0 hdisj hiso K K₁ hK hK₁
  -- the tangle is the tangle of the framed link
  have hof : StatedTangle.ofParam hca σ = RibbonCurl.ofLink X L K := by
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · exact bandSystemSet_fin_zero_right _ _
    · exact bandEnds_fin_zero _ _ l
  have hcl : TangleSkein.mk o X L R A (StatedTangle.ofParam hca σ) =
      TangleSkein.mk o X L R A (RibbonCurl.ofLink X L K₁) := by
    rw [hof]
    unfold TangleSkein.mk
    rw [RibbonCurl.class_ofLink_eq X L hKK₁]
  -- the trivial loop
  have hloop : StatedTangle.IsTrivialLoopUnion o (StatedTangle.empty (𝓡∂ 2) X L)
      (RibbonCurl.ofLink X L K₁) := by
    refine ⟨Θ ∘ φ₀, hφ₀.comp hΘ hΘinj hΘo, ?_, ?_, rfl⟩
    · show Disjoint _ (∅ : Set (S × ℝ))
      exact disjoint_empty _
    · show (K₁ : Set (S × ℝ)) = ∅ ∪ _
      rw [hK₁, hc0set, union_empty, empty_union, hL', image_image]
      rfl
  rw [hcl]
  exact TangleSkein.mk_of_isTrivialLoopUnion o X L R A hloop

end Skein
