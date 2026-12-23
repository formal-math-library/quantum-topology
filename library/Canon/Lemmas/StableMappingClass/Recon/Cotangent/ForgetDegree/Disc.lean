/-
The integral on a surface of a cocycle supported at finitely many points.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Orientation
import Canon.Lemmas.StableMappingClass.Recon.Comparison.SurfaceFibre
import Canon.Lemmas.StableMappingClass.Recon.Detection.Germ

/-!
# Points counted on a surface

The integral over a compact Riemann surface counts the centre of every holomorphic disc once.  A
cocycle of degree two vanishing off finitely many points and with the value one on a positive
triangle of a disc at each of them therefore has as integral the number of these points.

## Main definitions

* `StableMappingClass.Recon.CountsDiscs J`: the functional counts every holomorphic disc once.

## Main results

* `exists_countsDiscs`: the integral of a compact surface.
* `CountsDiscs.apply_eq_card`: the count of finitely many points.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Metric Topology
open ModuliIntersectionData StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The functional `J` on the cohomology of a surface counts every holomorphic disc once. -/
def CountsDiscs (J : ComplexCohomology S →ₗ[ℂ] ℂ) : Prop :=
  ∀ φ : (Fin 1 → ℂ) → S, MDifferentiableOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) φ (ball 0 1) →
    IsOpenEmbedding (fun b : ball (0 : Fin 1 → ℂ) 1 => φ b) →
      CountsPoint (fun b : ball (0 : Fin 1 → ℂ) 1 => φ b) 1 J

/-- **The integral of a compact surface counts discs.** -/
theorem exists_countsDiscs [RiemannSurface S] [CompactSpace S] :
    ∃ J : ComplexCohomology S →ₗ[ℂ] ℂ, CountsDiscs J := by
  obtain ⟨chart, h, hlift⟩ := exists_isOrbifoldAtlas_lifts (Homeomorph.refl S)
  refine ⟨h.integral, fun φ hφ hemb => ?_⟩
  obtain ⟨U, f, hU, h0, hUb, hf, hfs, hfe⟩ := hlift φ hφ
  exact h.countsPoint_integral hemb hU h0 hUb hf hfs fun b hb => hfe b hb

/-- **Counting finitely many points.** -/
theorem CountsDiscs.apply_eq_card [T1Space S] {J : ComplexCohomology S →ₗ[ℂ] ℂ}
    (hJ : CountsDiscs J) (P : Finset S) {q : Fin (2 * 1 + 1) → (Fin 1 → ℂ)}
    (hq : IsPositiveSimplexAtZero q) :
    ∀ w : singularCocyclesB ℂ S ℂ 2, IsVanishingOn w.1 (↑P : Set S)ᶜ →
      (∀ x ∈ P, ∃ φ : (Fin 1 → ℂ) → S,
        MDifferentiableOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) φ (ball 0 1) ∧
        IsOpenEmbedding (fun b : ball (0 : Fin 1 → ℂ) 1 => φ b) ∧ φ 0 = x ∧
        (∀ b ∈ ball (0 : Fin 1 → ℂ) 1, φ b ∈ P → b = 0) ∧
        ∃ s, IsAffineSimplex (fun b : ball (0 : Fin 1 → ℂ) 1 => φ b) q s ∧ w.1 s = 1) →
      J (ComplexCohomology.of 2 (Submodule.Quotient.mk w)) = P.card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro w hw _
    obtain rfl : w = 0 := Subtype.ext (isVanishingOn_univ_iff.1 (hw.mono (by simp)))
    show J (ComplexCohomology.of 2 0) = (0 : ℕ)
    rw [(ComplexCohomology.of 2).map_zero, J.map_zero, Nat.cast_zero]
  | insert p Q hp ih =>
    intro w hw hdiscs
    obtain ⟨φ, hφ, hemb, hφ0, hφP, s, hs, hws⟩ := hdiscs p (Finset.mem_insert_self p Q)
    set W := range fun b : ball (0 : Fin 1 → ℂ) 1 => φ b with hWdef
    have hWP : ∀ x ∈ W, x ≠ p → x ∈ (↑(insert p Q) : Set S)ᶜ := by
      rintro _ ⟨b, rfl⟩ hne hbP
      exact hne ((congrArg φ (hφP b b.2 hbP)).trans hφ0)
    obtain ⟨w₁, hw₁, hw₁W, hw₁p⟩ := exists_glue_of_eq hemb.isOpen_range
      (isClosed_singleton (x := p)).isOpen_compl (c := w.1) (c' := 0)
      (by rw [mem_singularCocycles_iff.1 w.2]; exact isVanishingOn_zero _ _)
      (by rw [map_zero]; exact isVanishingOn_zero _ _)
      (by rw [sub_zero]; exact hw.mono fun x hx => hWP x hx.1 hx.2)
    rw [sub_zero] at hw₁p
    have huniv : W ∪ {p}ᶜ = univ := eq_univ_of_forall fun x =>
      (em (x = p)).imp (fun h => ⟨⟨0, mem_ball_self one_pos⟩, hφ0.trans h.symm⟩) id
    let v : singularCocyclesB ℂ S ℂ 2 :=
      ⟨w₁, mem_singularCocycles_iff.2 (isVanishingOn_univ_iff.1 (huniv ▸ hw₁))⟩
    have hv : J (ComplexCohomology.of 2 (Submodule.Quotient.mk v)) = 1 := by
      have h1 := hJ φ hφ hemb q hq s hs v (mem_relativeCochains_iff_isVanishingOn.2
        (hw₁p.mono fun x hx => fun hxp => hx (hxp.trans hφ0.symm)))
      rw [Nat.cast_one, mul_one] at h1
      refine h1.trans ?_
      have h2 := hw₁W s fun t => ?_
      · rw [Pi.sub_apply, sub_eq_zero] at h2
        exact h2.trans hws
      · exact ⟨⟨_, affine_mem_ball hq.1 id t⟩, (toMap_eq_of_isAffineSimplex hs
          (fun t => ⟨_, affine_mem_ball hq.1 id t⟩) (fun _ => rfl) t).symm⟩
    have hQP : (↑(insert p Q) : Set S)ᶜ ⊆ {p}ᶜ := fun x hx hxp =>
      hx (Finset.mem_coe.2 (Finset.mem_insert.2 (Or.inl hxp)))
    have hvP : IsVanishingOn (w.1 - w₁) (↑(insert p Q) : Set S)ᶜ := hw.sub (hw₁p.mono hQP)
    have hvW : IsVanishingOn (w.1 - w₁) W := fun σ hσ => by
      have h := hw₁W σ hσ
      rw [Pi.sub_apply, sub_eq_zero] at h ⊢
      exact h.symm
    obtain ⟨ζ, hζW, hζP, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℂ)
      hemb.isOpen_range (insert p Q).finite_toSet.isClosed.isOpen_compl (w.1 - w₁) hvW hvP
      (by rw [map_sub, mem_singularCocycles_iff.1 w.2, mem_singularCocycles_iff.1 v.2, sub_zero]
          exact isVanishingOn_zero _ _)
    let r : singularCocyclesB ℂ S ℂ 2 := ⟨w.1 - w₁ - singularCoboundary ℂ S ℂ 1 ζ,
      mem_singularCocycles_iff.2 (by
        rw [map_sub, map_sub, mem_singularCocycles_iff.1 w.2, mem_singularCocycles_iff.1 v.2,
          singularCoboundary_singularCoboundary, sub_zero, sub_zero])⟩
    have hr : J (ComplexCohomology.of 2 (Submodule.Quotient.mk r)) = Q.card := by
      refine ih r (hζ.mono fun x hx => ?_) fun x hx => ?_
      · by_cases hxp : x = p
        · exact Or.inl ⟨⟨0, mem_ball_self one_pos⟩, hφ0.trans hxp.symm⟩
        · exact Or.inr fun hxP => (Finset.mem_insert.1 hxP).elim hxp hx
      obtain ⟨ψ, hψ, hψemb, hψ0, hψP, t, ht, hwt⟩ := hdiscs x (Finset.mem_insert_of_mem hx)
      refine ⟨ψ, hψ, hψemb, hψ0, fun b hb hbQ => hψP b hb (Finset.mem_insert_of_mem hbQ), t, ht,
        ?_⟩
      have htψ : ∀ u, ∃ b : ball (0 : Fin 1 → ℂ) 1, (b : Fin 1 → ℂ) = SingularSimplex.affine q u ∧
          SingularSimplex.toMap t u = ψ b := fun u => ⟨⟨_, affine_mem_ball hq.1 id u⟩, rfl,
        toMap_eq_of_isAffineSimplex ht (fun u => ⟨_, affine_mem_ball hq.1 id u⟩) (fun _ => rfl) u⟩
      have hxp : x ≠ p := fun h => hp (h ▸ hx)
      have h1 : w₁ t = 0 := hw₁p t fun u hu => by
        obtain ⟨b, -, hb⟩ := htψ u
        have h' : ψ b = p := hb.symm.trans hu
        exact hxp (hψ0.symm.trans ((congrArg ψ (hψP b b.2 (h' ▸
          Finset.mem_insert_self p Q)).symm).trans h'))
      have h2 : singularCoboundary ℂ S ℂ 1 ζ t = 0 := by
        obtain ⟨σ, hσ⟩ := exists_isAffineSimplex
          (continuous_id (X := ball (0 : Fin 1 → ℂ) 1)) hq
        rw [singularCoboundary_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hζP _ fun u => ?_, smul_zero]
        rw [SingularSimplex.δ_eq_reindex, SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
        intro hmem
        set u' := stdSimplex.map (S := ℝ) k.succAbove u
        obtain ⟨b, hb, hbu⟩ := htψ u'
        refine toMap_ne_ballZero hq hσ u' ⟨k, by
          simp [u', stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]⟩ ?_
        refine Subtype.ext (Eq.trans ?_ (hψP b b.2 (hbu ▸ hmem)))
        exact (congrArg Subtype.val (toMap_eq_of_isAffineSimplex hσ
          (fun u => ⟨_, affine_mem_ball hq.1 id u⟩) (fun _ => rfl) u')).trans hb.symm
      show (w.1 - w₁ - singularCoboundary ℂ S ℂ 1 ζ) t = 1
      rw [Pi.sub_apply, Pi.sub_apply, hwt, h1, h2, sub_zero, sub_zero]
    have hclass : (Submodule.Quotient.mk w : singularCohomologyB ℂ S ℂ 2) =
        Submodule.Quotient.mk v + Submodule.Quotient.mk r :=
      (singularCohomologyB.mk_eq_mk_iff (ψ := v + r)).2
        (mem_singularCoboundaries_succ_iff.2 ⟨ζ, by
          show singularCoboundary ℂ S ℂ 1 ζ =
            w.1 - (w₁ + (w.1 - w₁ - singularCoboundary ℂ S ℂ 1 ζ))
          abel⟩)
    rw [hclass, Finset.card_insert_of_notMem hp, Nat.cast_succ, add_comm (Q.card : ℂ), ← hv, ← hr]
    exact (congrArg J ((ComplexCohomology.of 2).map_add _ _)).trans (J.map_add _ _)

end StableMappingClass.Recon
