import Canon.Other.Proofs.Lemmas.Analysis.PlaneCurveSheets.Comparison
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.Variation

/-!
# The volume on a curve of representations

On an irreducible plane curve of representations in which the meridian has a fixed eigenvector, the
volume on a peripheral chain depends only on the two eigenvalues, off finitely many values of the
meridian eigenvalue.

## Main results

* `Canon.exists_finset_chainVolume_eq`
-/

noncomputable section

open Matrix Filter Topology Polynomial
open scoped MatrixGroups

namespace Canon

open IdealTetrahedron

variable {G : Type*} [Group G] {μ lam : G} {c : (Fin 4 → G) →₀ ℤ} {N : ℕ}

/-- Points of a curve of representations with equal eigenvalues of the peripheral pair have equal
volumes, off finitely many values of the first eigenvalue. -/
theorem exists_finset_chainVolume_eq (hc : IsPeripheralChain μ lam c N) {P : ℂ[X][X]}
    (hP : Irreducible P) (hd : 0 < P.natDegree) {S : Finset ℂ} {ρ : ℂ × ℂ → G →* SL(2, ℂ)}
    {ell : ℂ × ℂ → ℂ}
    (hreg : ∀ g i j, ∃ (q : ℂ[X][X]) (r : ℂ[X]), ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      r.eval x.2 ≠ 0 ∧ (ρ x g).1 i j = q.evalEval x.2 x.1 / r.eval x.2)
    (hμ : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      (ρ x μ).1 *ᵥ ![1, 0] = x.2 • ![1, 0])
    (hlam : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      (ρ x lam).1 *ᵥ ![1, 0] = ell x • ![1, 0])
    (hsep : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → ∀ w ∈ c.support, ∀ i j,
      (w i)⁻¹ * w j ∉ Subgroup.closure {μ, lam} → (ρ x ((w i)⁻¹ * w j)).1 1 0 ≠ 0) :
    ∃ S₁ : Finset ℂ, S ⊆ S₁ ∧ ∀ x y : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → P.evalEval y.2 y.1 = 0 →
      x.2 ∉ S₁ → x.2 = y.2 → ell x = ell y →
        chainVolume c (ρ x) ![1, 0] = chainVolume c (ρ y) ![1, 0] := by
  classical
  obtain ⟨q, r, hqr⟩ := hreg lam 0 0
  obtain ⟨S₀, hS₀⟩ := PlaneCurve.exists_finset_eq_of_hasDerivAt hP hd q (C r)
  refine ⟨S ∪ S₀, Finset.subset_union_left, fun x y hx hy hxS hxy hell => ?_⟩
  have hmem : ∀ {m : ℂ}, m ∉ S ∪ S₀ → m ∉ S := fun h h' => h (Finset.mem_union_left _ h')
  refine hS₀ (S ∪ S₀) Finset.subset_union_right ell (fun x => chainVolume c (ρ x) ![1, 0])
    (fun m l m' l' => N * peripheralForm m l m' l') (fun x hx hxS => ?_) ?_ x y hx hy hxS hxy hell
  · obtain ⟨hr, hentry⟩ := hqr x hx (hmem hxS)
    have he : (ρ x lam).1 0 0 = ell x := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hlam x hx (hmem hxS)) 0
    rw [evalEval_C, ← he, hentry, mul_div_cancel₀ _ hr]
    exact ⟨hr, rfl⟩
  · intro γ t γ' l' hev hγ hl
    have hev' : ∀ᶠ s in 𝓝 t, P.evalEval (γ s).2 (γ s).1 = 0 ∧ (γ s).2 ∉ S :=
      hev.mono fun s h => ⟨h.1, hmem h.2⟩
    change HasDerivAt (fun s => chainVolume c (ρ (γ s)) ![1, 0]) _ t
    refine hasDerivAt_chainVolume (t := t) hc (v := ![1, 0]) (ρ := fun s => ρ (γ s))
      (M := fun s => (γ s).2) (L := fun s => ell (γ s))
      (fun h => one_ne_zero (congrFun h 0)) (fun g i j => ?_)
      (hev'.mono fun s h => hμ _ h.1 h.2) (hev'.mono fun s h => hlam _ h.1 h.2) hγ.snd hl ?_
    · obtain ⟨q, r, hqr⟩ := hreg g i j
      obtain ⟨ht, ht'⟩ := hev'.self_of_nhds
      have hpair : DifferentiableAt ℝ (fun s => ((γ s).2, (γ s).1)) t :=
        hγ.differentiableAt.snd.prodMk hγ.differentiableAt.fst
      have hq₀ : DifferentiableAt ℝ (fun x : ℂ × ℂ => q.evalEval x.1 x.2) ((γ t).2, (γ t).1) :=
        ((PlaneCurve.contDiff_evalEval (n := 1) q).differentiable one_ne_zero _).restrictScalars ℝ
      have hr₀ : DifferentiableAt ℝ (fun x : ℂ => r.eval x) (γ t).2 :=
        r.differentiableAt.restrictScalars ℝ
      have hq : DifferentiableAt ℝ (fun s => q.evalEval (γ s).2 (γ s).1) t :=
        DifferentiableAt.comp (g := fun x : ℂ × ℂ => q.evalEval x.1 x.2) t hq₀ hpair
      have hr : DifferentiableAt ℝ (fun s => r.eval (γ s).2) t :=
        DifferentiableAt.comp (g := fun x : ℂ => r.eval x) t hr₀ hγ.differentiableAt.snd
      exact (hq.fun_div hr (hqr _ ht ht').1).congr_of_eventuallyEq
        (hev'.mono fun s h => (hqr _ h.1 h.2).2)
    · obtain ⟨ht, ht'⟩ := hev'.self_of_nhds
      intro w hw i j h
      by_contra hn
      refine hsep _ ht ht' w hw i j hn ?_
      simpa [vecDet, mulVec, dotProduct, Fin.sum_univ_two] using h

end Canon

end
