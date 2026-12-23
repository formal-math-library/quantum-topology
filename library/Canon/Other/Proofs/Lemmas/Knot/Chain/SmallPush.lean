import Canon.Other.Proofs.Lemmas.Knot.Chain.Linking
import Canon.Other.Proofs.Lemmas.Knot.Chain.Motion

/-!
# Small pushes of disjoint cycles

The pairing of two disjoint cycles is symmetric and does not change when one of them is moved a
little; a curve that rests at its ends pairs as the curve itself.

## Main statements

* `Canon.ChainLinking.pairing_family_comm`
* `Canon.ChainLinking.eventually_pairing_push`
* `Canon.ChainLinking.gauss_comp_flat`
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace Canon.ChainLinking

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ι → ℤ} {n : κ → ℤ} {γ : ι → ℝ → V}
  {δ : κ → ℝ → V}

/-- The pairing of disjoint families of curves is symmetric. -/
lemma pairing_family_comm (hc : ∀ i, ContDiff ℝ 1 (γ i)) (hd : ∀ j, ContDiff ℝ 1 (δ j))
    (hne : ∀ i j s t, γ i s ≠ δ j t) :
    pairing (family n δ) (family m γ) = pairing (family m γ) (family n δ) := by
  rw [pairing_family, pairing_family, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gauss_comm (hd j) (hc i) fun s t e => hne i j t s e.symm]
  ring

/-- **A small push of one of two disjoint cycles does not change their pairing.** -/
theorem eventually_pairing_push {A B : Set V} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : Disjoint A B) (hγ : ∀ i s, γ i s ∈ A) (hδ : ∀ j t, δ j t ∈ B)
    (hm : boundary (family m γ) = 0) (hn : boundary (family n δ) = 0)
    (hc : ∀ i, ContDiff ℝ 1 (γ i)) (hd : ∀ j, ContDiff ℝ 1 (δ j))
    {Ψ : ℝ → V → V} (hΨ : ContDiff ℝ 1 (uncurry Ψ)) (h0 : ∀ x, Ψ 0 x = x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), pairing (mapChain (Ψ ε) (family m γ)) (family n δ) =
      pairing (family m γ) (family n δ) := by
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ A, Ψ ε x ∉ B :=
    hA.eventually_forall_of_forall_eventually fun x hx =>
      hΨ.continuous.continuousAt.eventually_mem (hB.isClosed.isOpen_compl.mem_nhds
        (by simpa [h0] using Set.disjoint_left.1 hAB hx))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
  have : PreconnectedSpace (Icc (0 : ℝ) ε) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hΨx : ∀ x, ContDiff ℝ 1 (Ψ x) := fun x => hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hstep : ∀ (x : Icc (0 : ℝ) ε) i t, HasDerivAt (fun s => Ψ x.1 (γ i s))
      (fderiv ℝ (uncurry Ψ) (x.1, γ i t) (0, deriv (γ i) t)) t := fun x i t =>
    (hΨ.differentiable one_ne_zero (x.1, γ i t)).hasFDerivAt.comp_hasDerivAt
      (f := fun s => (x.1, γ i s)) t
      ((hasDerivAt_const t x.1).prodMk ((hc i).differentiable one_ne_zero t).hasDerivAt)
  have key := pairing_eq_of_homotopy (X := Icc (0 : ℝ) ε) (m := m) (n := n)
    (Γ := fun x i => Ψ x.1 ∘ γ i) (Δ := fun _ => δ)
    (fun i => hΨ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk ((hc i).continuous.comp continuous_snd)))
    (fun i => by
      simp only [comp_def, fun x t => (hstep x i t).deriv]
      exact ((hΨ.continuous_fderiv one_ne_zero).comp ((continuous_subtype_val.comp
        continuous_fst).prodMk ((hc i).continuous.comp continuous_snd))).clm_apply
          (continuous_const.prodMk (((hc i).continuous_deriv le_rfl).comp continuous_snd)))
    (fun j => (hd j).continuous.comp continuous_snd)
    (fun j => ((hd j).continuous_deriv le_rfl).comp continuous_snd)
    (fun x i => (hΨx x).comp (hc i)) (fun _ => hd)
    (fun x => by rw [← mapChain_family, boundary_mapChain, hm, Finsupp.mapDomain_zero])
    (fun _ => hn)
    (fun x i j s t e => hball (y := x.1) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg x.2.1]
        exact x.2.2.trans_lt hε.2) (γ i s) (hγ i s)
      (by rw [show Ψ x.1 (γ i s) = δ j t from e]; exact hδ j t))
    ⟨ε, hε.1.le, le_rfl⟩ ⟨0, le_rfl, hε.1.le⟩
  rw [mapChain_family]
  exact key.trans (by simp [comp_def, h0])

/-- A curve that rests at its ends pairs as the curve itself. -/
lemma gauss_comp_flat {γ δ : ℝ → V} (hγ : ContDiff ℝ 1 γ) (hδ : ContDiff ℝ 1 δ)
    (hne : ∀ s t, γ s ≠ δ t) :
    gaussLinkingIntegral (γ ∘ flat) δ = gaussLinkingIntegral γ δ := by
  simp only [gaussLinkingIntegral_eq_density]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hr : ∀ s, GaussIntegral.density (γ ∘ flat) δ s t =
      ((fun x => GaussIntegral.density γ δ x t) ∘ flat) s * deriv flat s := fun s => by
    rw [Function.comp_apply, mul_comm]
    exact density_of_eq rfl (deriv.scomp s (hγ.differentiable one_ne_zero _)
      (contDiff_flat.differentiable one_ne_zero _))
  simp only [hr]
  rw [intervalIntegral.integral_comp_mul_deriv
    (g := fun x => GaussIntegral.density γ δ x t)
    (fun s _ => (contDiff_flat.differentiable one_ne_zero s).hasDerivAt)
    (contDiff_flat.continuous_deriv le_rfl).continuousOn
    (continuous_density_left hγ hδ hne t), flat_of_le (by norm_num), flat_of_ge (by norm_num)]

end Canon.ChainLinking

end
